/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Rewrite.Proofs2a
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# `Bitblast.Rewrite.Proofs3a`: WP Proofs for `rw_opt_shift_un` & `rw_opt_slice`

Proves `Func.wp` (`<= std3`, `0` `sorry`) for:
- `rw_opt_shift_un` (unary rotate/ashrc/reverse/clz/cpop + variable shifts `shl`/`ushr`/`ashr`)
- `rw_opt_slice` (`extract`, `append`, `replicate`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Rewrite

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T FC.Head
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

/-! ## 2. Pure Context Box, Arithmetic, & `FC.Head` Micro-Kit -/

private def OptBvTargetCtx (cfg : RwCfg) (s : RwState) (w : BitVec 32)
    (eT : BVExpr w.toNat) (R : Mem 64 → Prop) (Q : Post [i32]) : Prop :=
  RwCfgWf cfg ∧ OutDagInv cfg s ∧
    ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
      OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
      (res ≠ rwErr → res.toNat < s'.nn ∧
        ∃ e' : BVExpr w.toNat, s'.ndMap.get? res.toNat = some (.bv w.toNat e') ∧
          ∀ env, e'.eval env = eT.eval env) →
      Q (res, ()) mem'

private theorem ndW_eq_of_getElem {nd : List (BitVec 32)} {k : Nat} {hk : k < nd.length}
    {c : BitVec 32} (h : nd[k]'hk = c) : ndW nd k = c.toNat := by
  rw [ndW_of_getElem hk, h]

private theorem outDag_ok_bounds {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {x : Nat} (hx : x < s.nn) : x < s.ok0.length ∧ x < s.ok1.length := by
  rw [hInv.ok0Len, hInv.ok1Len]
  exact ⟨Nat.lt_of_lt_of_le hx hInv.nnLe, Nat.lt_of_lt_of_le hx hInv.nnLe⟩

private theorem outDag_nd_off_lt {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {x d : Nat} (hx : x < s.nn) (hd : d < 5) : 5 * x + d < s.outNd.length := by
  have h5 : 5 * x + 5 ≤ 5 * cfg.ndCap := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 5 (Nat.lt_of_lt_of_le hx hInv.nnLe)
  rw [hInv.outNdLen]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd _) h5

private theorem outDag_nd0_lt {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {x : Nat} (hx : x < s.nn) : 5 * x < s.outNd.length :=
  outDag_nd_off_lt hInv hx (d := 0) (by decide)

private theorem bv32_zext64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem bv32_zext64_eq_ofNat (x : BitVec 32) :
    x.setWidth 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem bv32_zext64_add_toNat (a b : BitVec 32) :
    (a.setWidth 64 + b.setWidth 64).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, bv32_zext64_toNat, bv32_zext64_toNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add a.isLt b.isLt) (by decide))]

private theorem bv32_sub_toNat {a b : BitVec 32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]
  have h1 : 2 ^ 32 - b.toNat + a.toNat = 2 ^ 32 + (a.toNat - b.toNat) := by
    rw [← Nat.sub_add_comm (Nat.le_of_lt b.isLt), Nat.add_sub_assoc h]
  rw [h1, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt)

private theorem op_shift_cases {n : Nat} (h1 : opShl ≤ n) (h2 : n ≤ opAshr) :
    n = opShl ∨ n = opUshr ∨ n = opAshr := by
  rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
  · exact .inl rfl
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1') with rfl | h2'
    · exact .inr (.inl rfl)
    · exact .inr (.inr (Nat.le_antisymm h2 (Nat.succ_le_of_lt h2')))

section MicroKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem rwMem_st {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop}
    (hm : (RwMem cfg s ⋆ R) m) :
    ∃ R', (array (t := i64) cfg.stPtr (rwStWords cfg s) ⋆ R') m := by
  unfold RwMem at hm
  rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc] at hm
  exact ⟨_, hm⟩

private theorem rwMem_nd {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop}
    (hm : (RwMem cfg s ⋆ R) m) :
    ∃ R', (array (t := i32) cfg.outNdPtr s.outNd ⋆ R') m := by
  unfold RwMem at hm
  rw [sep_assoc, sep_assoc, sep_assoc, sep_comm (_ ⋆ _) (array (t := i32) cfg.outNdPtr s.outNd),
    sep_assoc] at hm; exact ⟨_, hm⟩

private theorem rwMem_ok0 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop}
    (hm : (RwMem cfg s ⋆ R) m) :
    ∃ R', (array (t := i64) cfg.ok0Ptr s.ok0 ⋆ R') m := by
  unfold RwMem at hm
  rw [sep_assoc, sep_assoc, sep_comm _ (array (t := i64) cfg.ok0Ptr s.ok0), sep_assoc] at hm
  exact ⟨_, hm⟩

private theorem rwMem_ok1 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop}
    (hm : (RwMem cfg s ⋆ R) m) :
    ∃ R', (array (t := i64) cfg.ok1Ptr s.ok1 ⋆ R') m := by
  unfold RwMem at hm
  rw [sep_assoc, sep_comm _ (array (t := i64) cfg.ok1Ptr s.ok1), sep_assoc] at hm; exact ⟨_, hm⟩

private theorem wp_ld_st {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {idx : BitVec 64}
    {k : Val i64 → Expr Val Cont rs} (hlt : idx.toNat < 16) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k ((rwStWords cfg s)[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm idx, .imm 8, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var cfg.stPtr, .var p1.1, ())) fun p2 =>
        .load i64 (.var p2.1) k) m := by
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl ?_ hk
  obtain ⟨R', hst⟩ := rwMem_st hm
  have haddr : cfg.stPtr + idx * 8#64 = cfg.stPtr + BitVec.ofNat 64 (i64.bytes * idx.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
      Nat.mul_comm]; rfl
  exact haddr ▸ loadVal_array (t := i64) (by decide) hlt hst

private theorem wp_ld_ok0 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {k : Val i64 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.ok0[x.toNat]'(outDag_ok_bounds hInv hx).1)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 8, ())) fun p1 =>
        .let_ (Op.mk (.add i64) (.var cfg.ok0Ptr, .var p1.1, ())) fun p2 =>
          .load i64 (.var p2.1) k) m := by
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl ?_ hk
  obtain ⟨R', hok⟩ := rwMem_ok0 hm
  have haddr : cfg.ok0Ptr + x.setWidth 64 * 8#64 =
      cfg.ok0Ptr + BitVec.ofNat 64 (i64.bytes * x.toNat) := by
    congr 1; rw [bv32_zext64_eq_ofNat, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_mul, Nat.mul_comm]; rfl
  exact haddr ▸ loadVal_array (t := i64) (by decide) (outDag_ok_bounds hInv hx).1 hok

private theorem wp_ld_ok1 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {k : Val i64 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.ok1[x.toNat]'(outDag_ok_bounds hInv hx).2)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 8, ())) fun p1 =>
        .let_ (Op.mk (.add i64) (.var cfg.ok1Ptr, .var p1.1, ())) fun p2 =>
          .load i64 (.var p2.1) k) m := by
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl ?_ hk
  obtain ⟨R', hok⟩ := rwMem_ok1 hm
  have haddr : cfg.ok1Ptr + x.setWidth 64 * 8#64 =
      cfg.ok1Ptr + BitVec.ofNat 64 (i64.bytes * x.toNat) := by
    congr 1; rw [bv32_zext64_eq_ofNat, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_mul, Nat.mul_comm]; rfl
  exact haddr ▸ loadVal_array (t := i64) (by decide) (outDag_ok_bounds hInv hx).2 hok

private theorem wp_ld_bb0 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.outNd[5 * x.toNat]'(outDag_nd0_lt hInv hx))) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var (x.setWidth 64 * 5#64), .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p1.1, ())) fun p2 =>
        .load i32 (.var p2.1) k) m := by
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl ?_ hk
  obtain ⟨R', hnd⟩ := rwMem_nd hm
  have haddr : cfg.outNdPtr + x.setWidth 64 * 5#64 * 4#64 =
      cfg.outNdPtr + BitVec.ofNat 64 (i32.bytes * (5 * x.toNat)) := by
    congr 1; rw [bv32_zext64_eq_ofNat, show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl,
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul,
      ← BitVec.ofNat_mul, Nat.mul_comm x.toNat 5, Nat.mul_comm _ 4]; rfl
  exact haddr ▸ loadVal_array (t := i32) (by decide) (outDag_nd0_lt hInv hx) hnd

private theorem wp_ld_bb_off {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    (d : Nat) {k : Val i32 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hd : d < 5) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.outNd[5 * x.toNat + d]'(outDag_nd_off_lt hInv hx hd))) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var (x.setWidth 64 * 5#64), .imm (BitVec.ofNat 64 d), ()))
      fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
        .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p2.1, ())) fun p3 =>
          .load i32 (.var p3.1) k) m := by
  refine head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl ?_ hk
  obtain ⟨R', hnd⟩ := rwMem_nd hm
  have haddr : cfg.outNdPtr + (x.setWidth 64 * 5#64 + BitVec.ofNat 64 d) * 4#64 =
      cfg.outNdPtr + BitVec.ofNat 64 (i32.bytes * (5 * x.toNat + d)) := by
    congr 1; rw [bv32_zext64_eq_ofNat, show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl,
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
      ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul,
      Nat.mul_comm x.toNat 5, Nat.mul_comm _ 4]; rfl
  exact haddr ▸ loadVal_array (t := i32) (by decide) (outDag_nd_off_lt hInv hx hd) hnd

private theorem wp_ld_nd0 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.outNd[5 * x.toNat]'(outDag_nd0_lt hInv hx))) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 5, ())) fun p1 =>
        .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
          .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p2.1, ())) fun p3 =>
            .load i32 (.var p3.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| wp_ld_bb0 hInv hx hm hk

private theorem wp_ld_nd_off {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    (d : Nat) {k : Val i32 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hd : d < 5) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.outNd[5 * x.toNat + d]'(outDag_nd_off_lt hInv hx hd))) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 5, ())) fun p1 =>
        .let_ (Op.mk (.add i64) (.var p1.1, .imm (BitVec.ofNat 64 d), ())) fun p2 =>
          .let_ (Op.mk (.mul i64) (.var p2.1, .imm 4, ())) fun p3 =>
            .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p3.1, ())) fun p4 =>
              .load i32 (.var p4.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| wp_ld_bb_off d hInv hx hd hm hk

private theorem wp_join0_eq {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (hbody : ∀ (J : Cont []), wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m)
    (hentry : ∀ (J : Cont []), J () m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join0 (· = m) (fun J _ hm => hm ▸ hbody J) (fun J hJ => hentry J (hJ m rfl))

private theorem wp_jnz_b {b : Bool} {e₁ e₂ : Expr Val Cont rs}
    (ht : b = true → wp Γ Q X e₁ m) (hf : b = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.jnz (.var b) e₁ e₂) m := head_wp_jnz rfl ht hf

private theorem wp_jnz_eq_vv {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va = vb → wp Γ Q X e₁ m) (hf : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .var vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| wp_jnz_iff (va = vb) beq_iff_eq ht hf

private theorem wp_jnz_eq_vi {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va = vb → wp Γ Q X e₁ m) (hf : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| wp_jnz_iff (va = vb) beq_iff_eq ht hf

private theorem wp_jnz_ult_vv {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hf : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <|
    wp_jnz_decide (va.toNat < vb.toNat) rfl ht fun h => hf (Nat.le_of_not_lt h)

private theorem wp_jnz_ult_vi {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hf : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <|
    wp_jnz_decide (va.toNat < vb.toNat) rfl ht fun h => hf (Nat.le_of_not_lt h)

private theorem wp_jnz_ule_vv {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hf : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (.var va, .var vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <|
    wp_jnz_decide (va.toNat ≤ vb.toNat) rfl ht fun h => hf (Nat.lt_of_not_le h)

private theorem wp_jnz_ule_vi {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hf : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <|
    wp_jnz_decide (va.toNat ≤ vb.toNat) rfl ht fun h => hf (Nat.lt_of_not_le h)

private theorem wp_jnz_uge_vv {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hf : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, .var vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <|
    wp_jnz_decide (vb.toNat ≤ va.toNat) rfl ht fun h => hf (Nat.lt_of_not_le h)

private theorem wp_and_vv {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va &&& vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and (.bits n)) (.var va, .var vb, ())) k) m := head_wp_and rfl rfl h

private theorem wp_or_vv {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va ||| vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or (.bits n)) (.var va, .var vb, ())) k) m := head_wp_or rfl rfl h

private theorem wp_add_vv {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va + vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add (.bits n)) (.var va, .var vb, ())) k) m := head_wp_add rfl rfl h

private theorem wp_sub_vv {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va - vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub (.bits n)) (.var va, .var vb, ())) k) m := head_wp_sub rfl rfl h

private theorem wp_mul_vi {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va * vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul (.bits n)) (.var va, .imm vb, ())) k) m := head_wp_mul rfl rfl h

private theorem wp_not_v {n : Nat} {va : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (~~~va, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.not (.bits n)) (.var va, ())) k) m := head_wp_not_bits rfl h

private theorem wp_shl_vv {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va <<< (vb.toNat % n), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl (.bits n)) (.var va, .var vb, ())) k) m := head_wp_shl rfl rfl h

private theorem wp_lshr_vv {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (h : wp Γ Q X (k (va >>> (vb.toNat % n), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr (.bits n)) (.var va, .var vb, ())) k) m := head_wp_lshr rfl rfl h

private theorem wp_zext_v {n w : Nat} {va : BitVec n} {k : K1 rs (.bits w)} (hle : n ≤ w)
    (h : wp Γ Q X (k (va.setWidth w, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext n w) (.var va, ())) k) m := head_wp_zext rfl hle h

private theorem wp_trunc_v {n w : Nat} {va : BitVec n} {k : K1 rs (.bits w)} (hle : w ≤ n)
    (h : wp Γ Q X (k (va.setWidth w, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.trunc n w) (.var va, ())) k) m := head_wp_trunc rfl hle h

private theorem wp_urem_vv {n : Nat} {va vb : BitVec n} {k : K1 rs (.bits n)} (hne : vb ≠ 0)
    (h : wp Γ Q X (k (va % vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.urem n) (.var va, .var vb, ())) k) m := head_wp_urem rfl rfl hne h

private theorem wp_call_mask64 {w : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hMask : Γ.Has "rw_mask64" rwMask64Spec) (hk : wp Γ Q X (k (mask64 w.toNat, ())) m) :
    wp Γ Q X (.call (as := [i32]) (bs := [i64]) "rw_mask64" (.var w, ()) k) m :=
  head_wp_call rfl (hMask (w, ()) m _ X hk)

private theorem wp_call_isConst {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {idx w : BitVec 32}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hCfg : RwCfgWf cfg) (hInv : OutDagInv cfg s) (hm : (RwMem cfg s ⋆ R) m)
    (hidx : idx.toNat < s.nn)
    (hk : ∀ b : Bool,
      (b = true → w.toNat ≤ 64 ∧
        ((s.ok0.getD idx.toNat 0#64 ||| s.ok1.getD idx.toNat 0#64) &&& mask64 w.toNat) =
          mask64 w.toNat) →
      wp Γ Q X (k (b, ())) m) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool]) "rw_is_const"
      (.var cfg.stPtr, .var idx, .var w, ()) k) m :=
  head_wp_call rfl (hIsC (cfg.stPtr, idx, w, ()) m _ X ⟨cfg, s, R, rfl, hCfg, hInv, hm, hidx, hk⟩)

end MicroKit

private theorem ret_c64_t {Γ : Env} {cfg : RwCfg} {s : RwState} {w : BitVec 32}
    {eT : BVExpr w.toNat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    {av : Arg Val i64} (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) m) (v : BitVec 64)
    (hav : av.val = v) (hev : ∀ env, eT.eval env = BitVec.ofNat w.toNat v.toNat) :
    wp Γ Q X (emitC64RetExpr cfg.stPtr (.var w) av) m := by
  refine head_wp_call_ret (by subst hav; rfl) rfl
    (hConst (cfg.stPtr, w, v, ()) m _ X ⟨cfg, s, R, rfl, hBox.1, hBox.2.1, hm, ?_⟩)
  intro res s' m' hInv' hExt' hm' hres
  refine hBox.2.2 res s' m' hInv' hExt' hm' fun hne => ?_
  obtain ⟨_, hlt, e', hget, he⟩ := hres hne
  exact ⟨hlt, e', hget, fun env => by rw [he env, hev env]⟩

private theorem ret_finish_bv_t {Γ : Env} {cfg : RwCfg} {s s0 : RwState} {w idx : BitVec 32}
    {eNode eT : BVExpr w.toNat} {k0 k1 : BitVec 64} {ak1 : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hBox : OptBvTargetCtx cfg s0 w eT R Q) (hInv : OutDagInv cfg s)
    (hExt : OutDagExt s0 s) (hm : (RwMem cfg s ⋆ R) m) (hak1 : ak1.val = k1)
    (hraw : idx ≠ rwErr → idx.toNat < s.nn ∧ s.ndMap.get? idx.toNat = some (.bv w.toNat eNode))
    (hev : ∀ env, eNode.eval env = eT.eval env)
    (hkb : ∀ env, KnownBitsSound w.toNat k0 k1 (eT.eval env)) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i64, i64]) (bs := [i32]) "rw_finish_bv"
      (.var cfg.stPtr, .var idx, .var w, .var k0, ak1, ())
      fun r => Expr.ret (.var r.fst, ())) m := by
  refine head_wp_call_ret (by subst hak1; rfl) rfl
    (hFin (cfg.stPtr, idx, w, k0, k1, ()) m _ X ⟨cfg, s, R, rfl, hBox.1, hInv, hm, ?_, ?_⟩)
  · intro hne; obtain ⟨hlt, hget⟩ := hraw hne
    exact ⟨hlt, eNode, hget, fun env => by rw [hev env]; exact hkb env⟩
  · intro res s' m' hInv' hExt' hm' hres
    refine hBox.2.2 res s' m' hInv' (hExt.trans hExt') hm' fun hner => ?_
    obtain ⟨hnei, hltr, e0, er, hg0, hgr, hevr⟩ := hres hner
    obtain ⟨_, hgi⟩ := hraw hnei; rw [hgi] at hg0; cases hg0
    exact ⟨hltr, er, hgr, fun env => by rw [hevr env, hev env]⟩

private theorem ret_raw_t {Γ : Env} {cfg : RwCfg} {s : RwState}
    {op w a b : BitVec 32} {eT : BVExpr w.toNat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) m)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd op.toNat w.toNat a.toNat b.toNat 0)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap op.toNat w.toNat a.toNat b.toNat 0 =
      some (.bv w.toNat eT)) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
      (.var cfg.stPtr, .var op, .var w, .var a, .var b, .imm 0, ())
      fun r => Expr.ret (.var r.fst, ())) m := by
  refine head_wp_call_ret rfl rfl (hRaw (cfg.stPtr, op, w, a, b, 0#32, ()) m _ X
    ⟨cfg, s, .bv w.toNat eT, R, rfl, hBox.1, hBox.2.1, hm, hwf, hdec, ?_⟩)
  intro res s' m' hInv' hExt' hm' hres
  refine hBox.2.2 res s' m' hInv' hExt' hm' fun hne => ?_
  obtain ⟨hlt, hgr⟩ := hres hne; exact ⟨hlt, eT, hgr, fun _ => rfl⟩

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
  intro env; rw [heT]; simp only [BVExpr.eval, hcva env]
  rw [hveq, hf64, ofNat64_of_ev_eq hw64]

/-! ## 3. WP Proof for `rw_opt_shift_un` -/

private def shiftConstConstExpr (stPtr : BitVec 64) (w : BitVec 32) (va sv m : BitVec 64)
    (code : OpCode [i64, i64] [i64]) : Expr Val Cont [i32] :=
  eGrp1 [i64] (fun p => emitC64RetExpr stPtr (.var w) (.var p.fst)) fun Js =>
  eLet1 (OpCode.zext 32 64) (.var w) fun pw =>
  eLet2 (cmp64 .uge) (.var sv) (.var pw.fst) fun pc =>
  Expr.jnz (.var pc.fst) (Expr.jump Js.fst (.imm 0, ()))
    (eLet2 code (.var va) (.var sv) fun ps =>
    eLet2 (OpCode.and i64) (.var ps.fst) (.var m) fun pa => Expr.jump Js.fst (.var pa.fst, ()))

private theorem shift_const_const_wp (isShl : Bool) {Γ : Env} {cfg : RwCfg} {s : RwState}
    {w a : BitVec 32} {bw : Nat} {ea eT : BVExpr w.toNat} {eb : BVExpr bw}
    {sv : BitVec 64} {R : Mem 64 → Prop} {m7 : Mem 64} {Q : Post [i32]} {X : XPost}
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) m7)
    (hw64 : w.toNat ≤ 64) (ha : a.toNat < s.nn) (ha_ok1 : a.toNat < s.ok1.length)
    (hga : s.ndMap.get? a.toNat = some (.bv w.toNat ea))
    (hfa : ((s.ok0.getD a.toNat 0#64 ||| s.ok1.getD a.toNat 0#64) &&&
      mask64 w.toNat) = mask64 w.toNat)
    (hsh : ∀ env, eT.eval env =
      if isShl then ea.eval env <<< eb.eval env else ea.eval env >>> eb.eval env)
    (hsv_ev : ∀ env, (eb.eval env).toNat = sv.toNat) :
    wp Γ Q X
      (shiftConstConstExpr cfg.stPtr w (s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat)
        sv (mask64 w.toNat) (if isShl then OpCode.shl i64 else OpCode.lshr i64)) m7 := by
  dsimp only [shiftConstConstExpr]
  have hcva := outDag_const_val hBox.2.1 ha hw64 hga hfa
  cases isShl <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsh ⊢
  · refine wp_join_state (ts := [i64]) (fun rv : BitVec 64 => (rv, ()))
      (fun rv mC => mC = m7 ∧ ∀ env, eT.eval env = BitVec.ofNat w.toNat rv.toNat)
      (fun _ rv _ ⟨rfl, hev⟩ => ret_c64_t hConst hBox hm rv rfl hev) fun JC hJC => ?_
    refine wp_zext_v (by decide) <| wp_jnz_uge_vv
      (fun hge => head_wp_jump rfl rfl <| hJC 0#64 m7 ⟨rfl, fun env => by
        rw [hsh env]
        exact bv_shiftRight_ge _ _ (by rw [hsv_ev env, ← bv32_zext64_toNat w]; exact hge)⟩)
      (fun hlt => wp_lshr_vv <| wp_and_vv <| head_wp_jump rfl rfl <|
        hJC (((s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat) >>> (sv.toNat % 64)) &&& mask64 w.toNat)
          m7 ⟨rfl, fun env => by
            have hltw : sv.toNat < w.toNat := by rwa [bv32_zext64_toNat] at hlt
            rw [hsh env, hcva env, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hltw hw64)]
            simpa only [ok_getElem_eq_getD ha_ok1] using
              bv_shiftRight_const_lt hw64 _ (eb.eval env) sv (hsv_ev env) hltw⟩)
  · refine wp_join_state (ts := [i64]) (fun rv : BitVec 64 => (rv, ()))
      (fun rv mC => mC = m7 ∧ ∀ env, eT.eval env = BitVec.ofNat w.toNat rv.toNat)
      (fun _ rv _ ⟨rfl, hev⟩ => ret_c64_t hConst hBox hm rv rfl hev) fun JC hJC => ?_
    refine wp_zext_v (by decide) <| wp_jnz_uge_vv
      (fun hge => head_wp_jump rfl rfl <| hJC 0#64 m7 ⟨rfl, fun env => by
        rw [hsh env]
        exact bv_shiftLeft_ge _ _ (by rw [hsv_ev env, ← bv32_zext64_toNat w]; exact hge)⟩)
      (fun hlt => wp_shl_vv <| wp_and_vv <| head_wp_jump rfl rfl <|
        hJC (((s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat) <<< (sv.toNat % 64)) &&& mask64 w.toNat)
          m7 ⟨rfl, fun env => by
            have hltw : sv.toNat < w.toNat := by rwa [bv32_zext64_toNat] at hlt
            rw [hsh env, hcva env, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hltw hw64)]
            simpa only [ok_getElem_eq_getD ha_ok1] using
              bv_shiftLeft_const_lt hw64 _ (eb.eval env) sv (hsv_ev env) hltw⟩)

private def optShiftBconstExpr (cfg : RwCfg) (op w a b bw32 : BitVec 32) (ac bc : Bool)
    (J : Cont []) : Expr Val Cont [i32] :=
  Expr.jnz (.var bc)
    (ldArr64Expr cfg.ok1Ptr b fun ld =>
    Expr.call (as := [i32]) (bs := [i64]) "rw_mask64" (.var bw32, ()) fun p =>
    eLet2 (OpCode.and i64) (.var ld) (.var p.fst) fun ps =>
    eLet2 (cmp64 .eq) (.var ps.fst) (.imm 0) fun p1 =>
    Expr.jnz (.var p1.fst) (Expr.ret (.var a, ()))
      (Expr.jnz (.var ac)
        (ldArr64Expr cfg.ok1Ptr a fun lda =>
        eLet2 (OpCode.and i64) (.var lda) (.var (mask64 w.toNat)) fun p5 =>
        eLet2 (cmp32 .eq) (.var op) (.imm 19) fun p6 =>
        Expr.jnz (.var p6.fst)
          (shiftConstConstExpr cfg.stPtr w p5.fst ps.fst (mask64 w.toNat) (OpCode.shl i64))
          (eLet2 (cmp32 .eq) (.var op) (.imm 20) fun p7 =>
          Expr.jnz (.var p7.fst)
            (shiftConstConstExpr cfg.stPtr w p5.fst ps.fst (mask64 w.toNat) (OpCode.lshr i64))
            (Expr.call (as := [i64, i32, i64]) (bs := [i64]) "rw_ashr64"
              (.var p5.fst, .var w, .var ps.fst, ()) fun r =>
              emitC64RetExpr cfg.stPtr (.var w) (.var r.fst))))
        (eLet2 (cmp32 .eq) (.var op) (.imm 19) fun p2 =>
        Expr.jnz (.var p2.fst)
          (eLet1 (OpCode.zext 32 64) (.var w) fun p3 =>
          eLet2 (cmp64 .uge) (.var ps.fst) (.var p3.fst) fun p4 =>
          Expr.jnz (.var p4.fst) (emitC64RetExpr cfg.stPtr (.var w) (.imm 0))
            (eLet1 (OpCode.trunc 64 32) (.var ps.fst) fun pk =>
            eLet2 (OpCode.sub i32) (.var w) (.var pk.fst) fun pwk =>
            Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
              (.var cfg.stPtr, .imm 2, .var pwk.fst, .imm 0, .var a, .imm 0, ()) fun p32 =>
            Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
              (.var cfg.stPtr, .var pk.fst, .imm 0, ()) fun p33 =>
            eLet2 (cmp32 .eq) (.var p32.fst) (.imm 4294967295) fun p34 =>
            Expr.jnz (.var p34.fst) (Expr.ret (.imm 4294967295, ()))
              (eLet2 (cmp32 .eq) (.var p33.fst) (.imm 4294967295) fun p35 =>
              Expr.jnz (.var p35.fst) (Expr.ret (.imm 4294967295, ()))
                (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
                  (.var cfg.stPtr, .imm 17, .var w, .var p32.fst, .var p33.fst, .imm 0, ())
                  fun p36 =>
                Expr.call (as := [i32]) (bs := [i64]) "rw_mask64" (.var pk.fst, ()) fun p37 =>
                callRet [i64, i32, i32, i64, i64] "rw_finish_bv"
                  (.var cfg.stPtr, .var p36.fst, .var w, .var p37.fst, .imm 0, ())))))
          (eLet2 (cmp32 .eq) (.var op) (.imm 20) fun p3 =>
          Expr.jnz (.var p3.fst)
            (eLet1 (OpCode.zext 32 64) (.var w) fun p4 =>
            eLet2 (cmp64 .uge) (.var ps.fst) (.var p4.fst) fun p5 =>
            Expr.jnz (.var p5.fst) (emitC64RetExpr cfg.stPtr (.var w) (.imm 0))
              (eLet1 (OpCode.trunc 64 32) (.var ps.fst) fun pk =>
              Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
                (.var cfg.stPtr, .var pk.fst, .imm 0, ()) fun p32 =>
              eLet2 (OpCode.sub i32) (.var w) (.var pk.fst) fun p33 =>
              Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
                (.var cfg.stPtr, .imm 2, .var p33.fst, .var pk.fst, .var a, .imm 0, ()) fun p34 =>
              eLet2 (cmp32 .eq) (.var p32.fst) (.imm 4294967295) fun p35 =>
              Expr.jnz (.var p35.fst) (Expr.ret (.imm 4294967295, ()))
                (eLet2 (cmp32 .eq) (.var p34.fst) (.imm 4294967295) fun p36 =>
                Expr.jnz (.var p36.fst) (Expr.ret (.imm 4294967295, ()))
                  (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
                    (.var cfg.stPtr, .imm 17, .var w, .var p32.fst, .var p34.fst, .imm 0, ())
                    fun p37 =>
                  eLet2 (OpCode.sub i32) (.var w) (.var pk.fst) fun p38 =>
                  Expr.call (as := [i32]) (bs := [i64]) "rw_mask64" (.var p38.fst, ()) fun p39 =>
                  eLet1 (OpCode.not i64) (.var p39.fst) fun p40 =>
                  eLet2 (OpCode.and i64) (.var p40.fst) (.var (mask64 w.toNat)) fun p41 =>
                  callRet [i64, i32, i32, i64, i64] "rw_finish_bv"
                    (.var cfg.stPtr, .var p37.fst, .var w, .var p41.fst, .imm 0, ())))))
            (Expr.jump J ())))))
    (Expr.jump J ())

private theorem opt_shift_bconst_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {op w a b bw32 : BitVec 32} {ac bc : Bool} {bw : Nat}
    {ea eT : BVExpr w.toNat} {eb : BVExpr bw}
    {R : Mem 64 → Prop} {m7 : Mem 64} {Q : Post [i32]} {X : XPost}
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hAshr : Γ.Has "rw_ashr64" rwAshr64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) m7)
    (hw64 : w.toNat ≤ 64) (hsh_rng : opShl ≤ op.toNat ∧ op.toNat ≤ opAshr)
    (ha : a.toNat < s.nn) (hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv w.toNat ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv bw eb))
    (hbw_nat : bw32.toNat = bw)
    (hshl : op.toNat = opShl → ∀ env, eT.eval env = ea.eval env <<< eb.eval env)
    (hushr : op.toNat = opUshr → ∀ env, eT.eval env = ea.eval env >>> eb.eval env)
    (hashr : op.toNat = opAshr → ∀ env, eT.eval env = (ea.eval env).sshiftRight' (eb.eval env))
    (hac : ac = true → w.toNat ≤ 64 ∧
      ((s.ok0.getD a.toNat 0#64 ||| s.ok1.getD a.toNat 0#64) &&& mask64 w.toNat) =
        mask64 w.toNat)
    (hbc : bc = true → bw ≤ 64 ∧
      ((s.ok0.getD b.toNat 0#64 ||| s.ok1.getD b.toNat 0#64) &&& mask64 bw) = mask64 bw)
    (J : Cont []) (hJ : J () m7) :
    wp Γ Q X (optShiftBconstExpr cfg op w a b bw32 ac bc J) m7 := by
  dsimp only [optShiftBconstExpr]
  have ha_ok1 := (outDag_ok_bounds hBox.2.1 ha).2
  have hb_ok1 := (outDag_ok_bounds hBox.2.1 hb).2
  refine wp_jnz_b (fun hbct => ?_) (fun _ => head_wp_jump rfl rfl hJ)
  obtain ⟨hbw64, hfb⟩ := hbc hbct
  have hcvb := outDag_const_val hBox.2.1 hb hbw64 hgb hfb
  refine wp_ld_ok1 hBox.2.1 hb hm <| wp_call_mask64 hMask <| wp_and_vv ?_
  dsimp only; rw [hbw_nat]
  let sv := s.ok1[b.toNat]'hb_ok1 &&& mask64 bw
  have hsv_ev : ∀ env, (eb.eval env).toNat = sv.toNat := by
    intro env; rw [hcvb env]
    simp only [sv, ok_getElem_eq_getD hb_ok1, BitVec.toNat_ofNat,
      toNat_and_mask64 hbw64, Nat.mod_mod]
  refine wp_jnz_eq_vi (fun hz => head_wp_ret rfl ?_) (fun hsne => ?_)
  · have hz' : sv = 0#64 := hz
    have hsv0 : ∀ env, (eb.eval env).toNat = 0 := fun env => by rw [hsv_ev env, hz']; rfl
    refine hBox.2.2 a s m7 hBox.2.1 (OutDagExt.refl s) hm fun _ => ⟨ha, ea, hga, fun env => ?_⟩
    rcases op_shift_cases hsh_rng.1 hsh_rng.2 with h | h | h
    · rw [hshl h env, bv_shiftLeft_zero _ _ (hsv0 env)]
    · rw [hushr h env, bv_shiftRight_zero _ _ (hsv0 env)]
    · rw [hashr h env, bv_sshiftRight'_zero _ _ (hsv0 env)]
  have hpos : 0 < sv.toNat :=
    Nat.pos_of_ne_zero fun hz => hsne (BitVec.eq_of_toNat_eq hz)
  refine wp_jnz_b (fun hact => ?_) (fun _ => ?_)
  · refine wp_ld_ok1 hBox.2.1 ha hm <| wp_and_vv ?_; dsimp only
    refine wp_jnz_eq_vi
      (fun hop19 => shift_const_const_wp true hConst hBox hm hw64 ha ha_ok1 hga
        (hac hact).2 (hshl (by rw [hop19]; rfl)) hsv_ev) fun hne19 =>
      wp_jnz_eq_vi
      (fun hop20 => shift_const_const_wp false hConst hBox hm hw64 ha ha_ok1 hga
        (hac hact).2 (hushr (by rw [hop20]; rfl)) hsv_ev) fun hne20 => ?_
    have hop21 : op.toNat = opAshr := by
      rcases op_shift_cases hsh_rng.1 hsh_rng.2 with h | h | h
      · exact absurd (BitVec.eq_of_toNat_eq h) hne19
      · exact absurd (BitVec.eq_of_toNat_eq h) hne20
      · exact h
    have ⟨hcva, hveq⟩ := unary_const_val_eq hBox.2.1 hw64 ha ha_ok1 hga (hac hact).2
    let va := s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat
    refine head_wp_call rfl (hAshr (va, w, sv, ()) m7 _ X ⟨hw64, ?_⟩)
    exact ret_c64_t hConst hBox hm (evAshr64 va w.toNat sv.toNat) rfl fun env => by
      rw [hashr hop21 env, hcva env]
      change _ = BitVec.ofNat w.toNat
        (evAshr64 (s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat) w.toNat sv.toNat).toNat
      rw [hveq, evAshr64_eq hw64, ofNat64_of_ev_eq hw64, ← hsv_ev env]; rfl
  · refine wp_jnz_eq_vi (fun hop19 => ?_) (fun _ => ?_)
    · refine wp_zext_v (by decide) <| wp_jnz_uge_vv
        (fun hge => ret_c64_t hConst hBox hm 0#64 rfl fun env => by
          rw [hshl (by rw [hop19]; rfl) env]
          exact bv_shiftLeft_ge _ _ (by rw [hsv_ev env, ← bv32_zext64_toNat w]; exact hge))
        (fun hlt => wp_trunc_v (by decide) <| wp_sub_vv ?_)
      have hltw : sv.toNat < w.toNat := by rwa [bv32_zext64_toNat] at hlt
      let k32 : BitVec 32 := BitVec.setWidth 32 sv
      have hk_nat : k32.toNat = sv.toNat := by
        rw [BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hltw (Nat.le_trans hw64 (by decide)))]
      have hwk_nat : (w - k32).toNat = w.toNat - sv.toNat := by
        rw [bv32_sub_toNat (hk_nat ▸ Nat.le_of_lt hltw), hk_nat]
      have ⟨hta, _, _⟩ := outDag_bv_info hBox.2.1 ha hga
      have hwf_hi := nodeArgsOk_extract (inBs := cfg.inBs) (nc := s.nc)
        (w := (w - k32).toNat) (a := 0) ha hta
      have hdec_hi : decodeNode cfg.vars s.cwMap s.ndMap 2 (w - k32).toNat 0 a.toNat 0 =
          some (.bv (w - k32).toNat (.extract 0 (w - k32).toNat ea)) := by
        rw [decodeNode_extract, hga]
      refine head_wp_call rfl (hRaw (cfg.stPtr, 2#32, w - k32, 0#32, a, 0#32, ()) m7 _ X
        ⟨cfg, s, .bv (w - k32).toNat (.extract 0 (w - k32).toNat ea),
          R, rfl, hBox.1, hBox.2.1, hm, hwf_hi, hdec_hi, ?_⟩)
      intro hi s1 m1a hInv1 hExt1 hm1a hres_hi
      refine head_wp_call rfl (hConst (cfg.stPtr, k32, 0#64, ()) m1a _ X
        ⟨cfg, s1, R, rfl, hBox.1, hInv1, hm1a, ?_⟩)
      intro lo s2 m2a hInv2 hExt2 hm2a hres_lo
      refine wp_jnz_eq_vi
        (fun _ => head_wp_ret rfl <|
          hBox.2.2 rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a fun h => (h rfl).elim)
        (fun hne_hi => wp_jnz_eq_vi
          (fun _ => head_wp_ret rfl <|
            hBox.2.2 rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a fun h => (h rfl).elim)
          (fun hne_lo => ?_))
      obtain ⟨hhi_lt1, hghi1⟩ := hres_hi hne_hi
      obtain ⟨_, hlo_lt2, elo, hglo, hevlo⟩ := hres_lo hne_lo
      have hhi_lt2 : hi.toNat < s2.nn := Nat.lt_of_lt_of_le hhi_lt1 hExt2.nnLe
      have hghi2 : s2.ndMap.get? hi.toNat =
          some (.bv (w - k32).toNat (.extract 0 (w - k32).toNat ea)) := by
        rw [(hExt2.ndEq hi.toNat hhi_lt1).2]; exact hghi1
      have ⟨ht_hi, hw_hi, _⟩ := outDag_bv_info hInv2 hhi_lt2 hghi2
      have ⟨ht_lo, hw_lo, _⟩ := outDag_bv_info hInv2 hlo_lt2 hglo
      have hsum : w.toNat = (w - k32).toNat + k32.toNat := by
        rw [hwk_nat, hk_nat, Nat.sub_add_cancel (Nat.le_of_lt hltw)]
      have hwf_app := nodeArgsOk_append (inBs := cfg.inBs) (nc := s2.nc) (w := w.toNat)
        hhi_lt2 hlo_lt2 ht_hi ht_lo (by rw [hw_hi, hw_lo]; exact hsum.symm)
      have hdec_app : decodeNode cfg.vars s2.cwMap s2.ndMap 17 w.toNat hi.toNat lo.toNat 0 =
          some (.bv w.toNat (.append (.extract 0 (w - k32).toNat ea) elo hsum)) := by
        rw [decodeNode_append, hghi2, hglo]; simp only [hsum, ↓reduceDIte]
      refine head_wp_call rfl (hRaw (cfg.stPtr, 17#32, w, hi, lo, 0#32, ()) m2a _ X
        ⟨cfg, s2, .bv w.toNat (.append (.extract 0 (w - k32).toNat ea) elo hsum),
          R, rfl, hBox.1, hInv2, hm2a, hwf_app, hdec_app, ?_⟩)
      intro idx s3 m3a hInv3 hExt3 hm3a hres_app
      refine wp_call_mask64 hMask ?_
      have happ_ev : ∀ env,
          (BVExpr.append (.extract 0 (w - k32).toNat ea) elo hsum).eval env = eT.eval env :=
        fun env => by
          rw [hshl (by rw [hop19]; rfl) env,
            rw_shl_const_append hpos hltw (ea.eval env) (eb.eval env) (hsv_ev env)]
          simp only [BVExpr.eval, hevlo env]
          apply BitVec.eq_of_getLsbD_eq; intro j _
          rw [bv_cast_getLsbD hsum, bv_cast_getLsbD (Nat.sub_add_cancel (Nat.le_of_lt hltw)).symm,
            BitVec.getLsbD_append, BitVec.getLsbD_append]
          simp only [hk_nat, hwk_nat, BitVec.getLsbD_extractLsb',
            show BitVec.ofNat k32.toNat (0#64).toNat = 0#k32.toNat from rfl, BitVec.getLsbD_zero]
      exact ret_finish_bv_t hFin hBox hInv3 ((hExt1.trans hExt2).trans hExt3) hm3a rfl hres_app
        happ_ev fun env => kb_low_zeros fun j hjk => by
          rw [← happ_ev env, bv_eval_append_getLsbD,
            ite_eq_left_of_eq_true _ _ (eq_true hjk), hevlo env]; exact BitVec.getLsbD_zero
    · refine wp_jnz_eq_vi (fun hop20 => ?_) (fun _ => head_wp_jump rfl rfl hJ)
      refine wp_zext_v (by decide) <| wp_jnz_uge_vv
        (fun hge => ret_c64_t hConst hBox hm 0#64 rfl fun env => by
          rw [hushr (by rw [hop20]; rfl) env]
          exact bv_shiftRight_ge _ _ (by rw [hsv_ev env, ← bv32_zext64_toNat w]; exact hge))
        (fun hlt => wp_trunc_v (by decide) ?_)
      have hltw : sv.toNat < w.toNat := by rwa [bv32_zext64_toNat] at hlt
      let k32 : BitVec 32 := BitVec.setWidth 32 sv
      have hk_nat : k32.toNat = sv.toNat := by
        rw [BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hltw (Nat.le_trans hw64 (by decide)))]
      have hwk_nat : (w - k32).toNat = w.toNat - sv.toNat := by
        rw [bv32_sub_toNat (hk_nat ▸ Nat.le_of_lt hltw), hk_nat]
      refine head_wp_call rfl (hConst (cfg.stPtr, k32, 0#64, ()) m7 _ X
        ⟨cfg, s, R, rfl, hBox.1, hBox.2.1, hm, ?_⟩)
      intro hi s1 m1a hInv1 hExt1 hm1a hres_hi
      refine wp_sub_vv ?_
      have ha1 : a.toNat < s1.nn := Nat.lt_of_lt_of_le ha hExt1.nnLe
      have hga1 : s1.ndMap.get? a.toNat = some (.bv w.toNat ea) := by
        rw [(hExt1.ndEq a.toNat ha).2]; exact hga
      have ⟨hta1, _, _⟩ := outDag_bv_info hInv1 ha1 hga1
      have hwf_lo := nodeArgsOk_extract (inBs := cfg.inBs) (nc := s1.nc)
        (w := (w - k32).toNat) (a := k32.toNat) ha1 hta1
      have hdec_lo : decodeNode cfg.vars s1.cwMap s1.ndMap 2 (w - k32).toNat k32.toNat a.toNat 0 =
          some (.bv (w - k32).toNat (.extract k32.toNat (w - k32).toNat ea)) := by
        rw [decodeNode_extract, hga1]
      refine head_wp_call rfl (hRaw (cfg.stPtr, 2#32, w - k32, k32, a, 0#32, ()) m1a _ X
        ⟨cfg, s1, .bv (w - k32).toNat (.extract k32.toNat (w - k32).toNat ea),
          R, rfl, hBox.1, hInv1, hm1a, hwf_lo, hdec_lo, ?_⟩)
      intro lo s2 m2a hInv2 hExt2 hm2a hres_lo
      refine wp_jnz_eq_vi
        (fun _ => head_wp_ret rfl <|
          hBox.2.2 rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a fun h => (h rfl).elim)
        (fun hne_hi => wp_jnz_eq_vi
          (fun _ => head_wp_ret rfl <|
            hBox.2.2 rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a fun h => (h rfl).elim)
          (fun hne_lo => ?_))
      obtain ⟨_, hhi_lt1, ehi, hghi1, hevhi⟩ := hres_hi hne_hi
      obtain ⟨hlo_lt2, hglo⟩ := hres_lo hne_lo
      have hhi_lt2 : hi.toNat < s2.nn := Nat.lt_of_lt_of_le hhi_lt1 hExt2.nnLe
      have hghi2 : s2.ndMap.get? hi.toNat = some (.bv k32.toNat ehi) := by
        rw [(hExt2.ndEq hi.toNat hhi_lt1).2]; exact hghi1
      have ⟨ht_hi, hw_hi, _⟩ := outDag_bv_info hInv2 hhi_lt2 hghi2
      have ⟨ht_lo, hw_lo, _⟩ := outDag_bv_info hInv2 hlo_lt2 hglo
      have hsum : w.toNat = k32.toNat + (w - k32).toNat := by
        rw [hwk_nat, hk_nat, Nat.add_sub_of_le (Nat.le_of_lt hltw)]
      have hwf_app := nodeArgsOk_append (inBs := cfg.inBs) (nc := s2.nc) (w := w.toNat)
        hhi_lt2 hlo_lt2 ht_hi ht_lo (by rw [hw_hi, hw_lo]; exact hsum.symm)
      have hdec_app : decodeNode cfg.vars s2.cwMap s2.ndMap 17 w.toNat hi.toNat lo.toNat 0 =
          some (.bv w.toNat (.append ehi (.extract k32.toNat (w - k32).toNat ea) hsum)) := by
        rw [decodeNode_append, hghi2, hglo]; simp only [hsum, ↓reduceDIte]
      refine head_wp_call rfl (hRaw (cfg.stPtr, 17#32, w, hi, lo, 0#32, ()) m2a _ X
        ⟨cfg, s2, .bv w.toNat (.append ehi (.extract k32.toNat (w - k32).toNat ea) hsum),
          R, rfl, hBox.1, hInv2, hm2a, hwf_app, hdec_app, ?_⟩)
      intro idx s3 m3a hInv3 hExt3 hm3a hres_app
      refine wp_sub_vv <| wp_call_mask64 hMask <| wp_not_v <| wp_and_vv ?_
      have happ_ev : ∀ env,
          (BVExpr.append ehi (.extract k32.toNat (w - k32).toNat ea) hsum).eval env = eT.eval env :=
        fun env => by
          rw [hushr (by rw [hop20]; rfl) env,
            rw_ushr_const_append hpos hltw (ea.eval env) (eb.eval env) (hsv_ev env)]
          simp only [BVExpr.eval, hevhi env]
          apply BitVec.eq_of_getLsbD_eq; intro j _
          rw [bv_cast_getLsbD hsum, bv_cast_getLsbD (Nat.add_sub_of_le (Nat.le_of_lt hltw)).symm,
            BitVec.getLsbD_append, BitVec.getLsbD_append]
          simp only [hk_nat, hwk_nat, BitVec.getLsbD_extractLsb',
            show BitVec.ofNat k32.toNat (0#64).toNat = 0#k32.toNat from rfl, BitVec.getLsbD_zero]
      exact ret_finish_bv_t hFin hBox hInv3 ((hExt1.trans hExt2).trans hExt3) hm3a rfl hres_app
        happ_ev fun env => kb_high_zeros fun j hjge _ => by
          rw [← happ_ev env, bv_eval_append_getLsbD,
            ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.mpr hjge)), hevhi env]
          exact BitVec.getLsbD_zero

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
    ⟨cfg, s, ea, eT, R, rfl, hCfg, hInv, hm, _hop, ha, hga, hwf, hdec, hQ⟩
  dsimp only [Func.wp, rw_opt_shift_un_body]
  have hBox : OptBvTargetCtx cfg s w eT R Q := ⟨hCfg, hInv, hQ⟩
  have ha_ok1 := (outDag_ok_bounds hInv ha).2
  have ha_nd2 := outDag_nd_off_lt hInv ha (d := 2) (by decide)
  clear hCfg hInv hQ
  refine wp_ld_st (by decide) hm <| wp_ld_st (by decide) hm ?_
  refine wp_join0_eq (fun _ => ?_) (fun J0 hJ0 => ?_); rotate_left
  · refine wp_jnz_eq_vi (fun hop14 => ?_) (fun _ => head_wp_jump rfl rfl hJ0)
    refine wp_ld_nd0 hBox.2.1 ha hm <|
      wp_jnz_eq_vi (fun hrev => ?_) (fun _ => head_wp_jump rfl rfl hJ0)
    refine wp_ld_nd_off 2 hBox.2.1 ha (by decide) hm ?_
    have h14 : op.toNat = opReverse := by rw [hop14]; rfl
    have hrev_a : ndW s.outNd (5 * a.toNat) = opReverse := ndW_eq_of_getElem hrev
    have he := (decode_bvUn_eq hga hdec).2.2.2.1 h14
    obtain ⟨hx_lt, ex, hgx, rfl⟩ :=
      outDag_inv_un hBox.2.1 ha hga hrev_a (by decide) (by decide)
    refine head_wp_ret rfl <| hBox.2.2 (s.outNd[5 * a.toNat + 2]'ha_nd2) s mem hBox.2.1
      (OutDagExt.refl s) hm fun _ => ?_
    rw [← ndW_of_getElem ha_nd2]
    exact ⟨Nat.lt_trans hx_lt ha, ex, hgx, fun env => by
      rw [he]; exact (rw_reverse_reverse (ex.eval env)).symm⟩
  refine wp_join0_eq (fun _ => ?_) (fun J1 hJ1 => ?_); rotate_left
  · refine wp_join_state (ts := []) (fun _ : Unit => ())
      (fun _ mR => mR = mem ∧ (op.toNat = opRotL ∨ op.toNat = opRotR)) ?_ ?_
    · intro _JR _ mR ⟨rfl, hrot⟩
      have hret_a : (w.toNat = 0 ∨ b.toNat % w.toNat = 0) → Q (a, ()) mR := fun hmod => by
        have hU := decode_bvUn_eq hga hdec
        exact hBox.2.2 a s mR hBox.2.1 (OutDagExt.refl s) hm fun _ => ⟨ha, ea, hga, fun env => by
          rcases hrot with h | h
          · rw [hU.1 h]; dsimp (config := { zeta := false }) only [BVExpr.eval, BVUnOp.eval]
            exact (bv_rotl_mod_zero _ hmod).symm
          · rw [hU.2.1 h]; dsimp (config := { zeta := false }) only [BVExpr.eval, BVUnOp.eval]
            exact (bv_rotr_mod_zero _ hmod).symm⟩
      refine wp_jnz_eq_vi
        (fun hw0 => head_wp_ret rfl <| hret_a (.inl (by rw [hw0]; rfl)))
        (fun hwnz => wp_urem_vv hwnz <| wp_jnz_eq_vi
          (fun hmod0 => head_wp_ret rfl <| hret_a (.inr (by
            have h2 := congrArg BitVec.toNat hmod0; rwa [BitVec.toNat_umod] at h2)))
          (fun _ => head_wp_jump rfl rfl hJ1))
    · intro JR hJR
      refine wp_jnz_eq_vi
        (fun h11 => head_wp_jump rfl rfl <| hJR () mem ⟨rfl, .inl (by rw [h11]; rfl)⟩)
        (fun _ => wp_jnz_eq_vi
          (fun h12 => head_wp_jump rfl rfl <| hJR () mem ⟨rfl, .inr (by rw [h12]; rfl)⟩)
          (fun _ => head_wp_jump rfl rfl hJ1))
  refine wp_join0_eq (fun _ => ?_) (fun J2 hJ2 => ?_); rotate_left
  · refine wp_jnz_eq_vi
      (fun h13 => wp_jnz_eq_vi (fun hb0 => head_wp_ret rfl ?_)
        (fun _ => head_wp_jump rfl rfl hJ2))
      (fun _ => head_wp_jump rfl rfl hJ2)
    have he := (decode_bvUn_eq hga hdec).2.2.1 (by rw [h13]; rfl)
    have hb0' : b.toNat = 0 := by rw [hb0]; rfl
    exact hBox.2.2 a s mem hBox.2.1 (OutDagExt.refl s) hm fun _ => ⟨ha, ea, hga, fun env => by
      rw [he, hb0']; dsimp (config := { zeta := false }) only [BVExpr.eval, BVUnOp.eval]
      exact (rw_ashrc_zero _).symm⟩
  refine wp_join0_eq (fun _ => ret_raw_t hRaw hBox hm hwf hdec) fun JF hJF => ?_
  refine wp_jnz_ule_vi (fun hw64 => ?_) (fun _ => head_wp_jump rfl rfl hJF)
  have hw64 : w.toNat ≤ 64 := hw64
  refine wp_call_mask64 hMask ?_
  let m := mask64 w.toNat
  refine wp_call_isConst hIsC hBox.1 hBox.2.1 hm ha fun ac hac => ?_
  refine wp_join0_eq (fun _ => ?_) (fun J3 hJ3 => ?_); rotate_left
  · let va := s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat
    have hdecU := decode_bvUn_eq hga hdec
    have hRet : ∀ (f64 : BitVec 64 → BitVec 64) {uop : BVUnOp}, ac = true → eT = .un uop ea →
        (∀ x : BitVec w.toNat, f64 (BitVec.ofNat 64 x.toNat) = BitVec.ofNat 64 (uop.eval x).toNat) →
        wp Γ Q X (emitC64RetExpr cfg.stPtr (.var w) (.var (f64 va))) mem :=
      fun f64 {_} hact he hf64 => ret_c64_t hConst hBox hm (f64 va) rfl
        (unary_const_op_ev f64 hBox.2.1 hw64 ha ha_ok1 hga (hac hact).2 he hf64)
    refine wp_jnz_ule_vi (fun _ => wp_jnz_b (fun hact => ?_) (fun _ => head_wp_jump rfl rfl hJ3))
      (fun _ => head_wp_jump rfl rfl hJ3)
    refine wp_ld_ok1 hBox.2.1 ha hm <| wp_and_vv ?_
    refine wp_jnz_eq_vi
      (fun hop => head_wp_call rfl (hRotl (va, w, b, ()) mem _ X ⟨hw64,
        hRet (evRotl64 · w.toNat b.toNat) hact
          (hdecU.1 (by rw [hop]; rfl)) (evRotl64_eq hw64 · b.toNat)⟩)) fun _ =>
      wp_jnz_eq_vi
      (fun hop => head_wp_call rfl (hRotr (va, w, b, ()) mem _ X ⟨hw64,
        hRet (evRotr64 · w.toNat b.toNat) hact
          (hdecU.2.1 (by rw [hop]; rfl)) (evRotr64_eq hw64 · b.toNat)⟩)) fun _ =>
      wp_jnz_eq_vi
      (fun hop => wp_zext_v (by decide) <| head_wp_call rfl
        (hAshr (va, w, b.setWidth 64, ()) mem _ X ⟨hw64, by
          rw [bv32_zext64_toNat]
          exact hRet (evAshr64 · w.toNat b.toNat) hact
            (hdecU.2.2.1 (by rw [hop]; rfl)) (evAshr64_eq hw64 · b.toNat)⟩)) fun _ =>
      wp_jnz_eq_vi
      (fun hop => head_wp_call rfl (hRev (va, w, ()) mem _ X ⟨hw64,
        hRet (evRev64 · w.toNat) hact
          (hdecU.2.2.2.1 (by rw [hop]; rfl)) (evRev64_eq hw64)⟩)) fun _ =>
      wp_jnz_eq_vi
      (fun hop => head_wp_call rfl (hClz (va, w, ()) mem _ X ⟨hw64,
        hRet (evClz64 · w.toNat) hact
          (hdecU.2.2.2.2.1 (by rw [hop]; rfl)) (evClz64_eq hw64)⟩)) fun _ =>
      wp_jnz_eq_vi
      (fun hop => head_wp_call rfl (hCpop (va, w, ()) mem _ X ⟨hw64,
        hRet (evCpop64 · w.toNat) hact
          (hdecU.2.2.2.2.2 (by rw [hop]; rfl)) (evCpop64_eq hw64)⟩))
      (fun _ => head_wp_jump rfl rfl hJ3)
  refine wp_join0_eq (fun _ => head_wp_jump rfl rfl hJF) fun J4 hJ4 => ?_
  refine wp_join_state (ts := []) (fun _ : Unit => ())
    (fun _ mS => mS = mem ∧ (opShl ≤ op.toNat ∧ op.toNat ≤ opAshr)) ?_ ?_
  · intro _JS _ mS ⟨rfl, hsh_rng⟩
    obtain ⟨hb, bw, eb, hgb, hwb, hshl, hushr, hashr⟩ :=
      decode_shift_eq hBox.2.1 hga hsh_rng.1 hsh_rng.2 hwf hdec
    refine wp_ld_nd_off 1 hBox.2.1 hb (by decide) hm ?_
    generalize hbw_eq : s.outNd[5 * b.toNat + 1]'_ = bw32
    have hbw_nat : bw32.toNat = bw := by rw [← hwb, ← ndW_eq_of_getElem hbw_eq]
    clear hbw_eq
    refine wp_join_state (ts := [Ty.bool]) (fun bc : Bool => (bc, ()))
      (fun bc m5 => m5 = mS ∧
        (bc = true → bw ≤ 64 ∧
          ((s.ok0.getD b.toNat 0#64 ||| s.ok1.getD b.toNat 0#64) &&& mask64 bw) = mask64 bw))
      ?_ ?_; rotate_left
    · intro Jbc hJbc
      refine wp_jnz_ule_vi (fun hbw64 => ?_)
        (fun _ => head_wp_jump rfl rfl <| hJbc false mS ⟨rfl, fun h => by cases h⟩)
      refine wp_call_isConst hIsC hBox.1 hBox.2.1 hm hb fun iscb hiscb =>
        wp_jnz_b
          (fun ht => head_wp_jump rfl rfl <| hJbc true mS ⟨rfl, fun _ => by
            rw [← hbw_nat]; exact hiscb ht⟩)
          (fun _ => head_wp_jump rfl rfl <| hJbc false mS ⟨rfl, fun h => by cases h⟩)
    intro _Jbc bc m5 ⟨rfl, hbc⟩
    refine wp_join0_eq (fun _ => ?_) (fun J5 hJ5 => ?_); rotate_left
    · refine wp_jnz_b (fun hact => ?_) (fun _ => head_wp_jump rfl rfl hJ5)
      refine wp_ld_ok1 hBox.2.1 ha hm <| wp_and_vv ?_; dsimp only
      refine wp_jnz_eq_vi (fun hz => ?_) (fun _ => head_wp_jump rfl rfl hJ5)
      have hcva := outDag_const_val hBox.2.1 ha hw64 hga (hac hact).2
      exact ret_c64_t hConst hBox hm 0#64 rfl fun env => by
        have hva0 : ea.eval env = 0#w.toNat := by
          rw [hcva env, ← ok_getElem_eq_getD ha_ok1,
            show s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat = 0#64 from hz]; rfl
        rcases op_shift_cases hsh_rng.1 hsh_rng.2 with h | h | h
        · rw [hshl h env, hva0]; exact bv_zero_shiftLeft _
        · rw [hushr h env, hva0]; exact bv_zero_shiftRight _
        · rw [hashr h env, hva0]; exact bv_zero_sshiftRight' _
    refine wp_join0_eq (fun _ => ?_) (fun J6 hJ6 => ?_); rotate_left
    · refine wp_jnz_eq_vi (fun hop21 => wp_jnz_b (fun hact => ?_)
        (fun _ => head_wp_jump rfl rfl hJ6)) (fun _ => head_wp_jump rfl rfl hJ6)
      refine wp_ld_ok1 hBox.2.1 ha hm <| wp_and_vv ?_; dsimp only
      refine wp_jnz_eq_vv (fun hall => ?_) (fun _ => head_wp_jump rfl rfl hJ6)
      have hcva := outDag_const_val hBox.2.1 ha hw64 hga (hac hact).2
      exact ret_c64_t hConst hBox hm m rfl fun env => by
        rw [hashr (by rw [hop21]; rfl) env, hcva env, ← ok_getElem_eq_getD ha_ok1,
          show s.ok1[a.toNat]'ha_ok1 &&& mask64 w.toNat = m from hall,
          ofNat_mask64_eq_allOnes hw64]
        exact bv_allOnes_sshiftRight' _
    refine wp_join0_eq (fun _ => head_wp_jump rfl rfl hJ4) fun J7 hJ7 =>
      opt_shift_bconst_wp hMask hAshr hRaw hConst hFin hBox hm hw64 hsh_rng ha hb hga hgb hbw_nat
        hshl hushr hashr hac hbc J7 hJ7
  · intro JS hJS
    refine wp_jnz_eq_vi
      (fun h19 => head_wp_jump rfl rfl <|
        hJS () mem ⟨rfl, by rw [h19]; decide, by rw [h19]; decide⟩)
      fun _ => wp_jnz_eq_vi
      (fun h20 => head_wp_jump rfl rfl <|
        hJS () mem ⟨rfl, by rw [h20]; decide, by rw [h20]; decide⟩)
      fun _ => wp_jnz_eq_vi
      (fun h21 => head_wp_jump rfl rfl <|
        hJS () mem ⟨rfl, by rw [h21]; decide, by rw [h21]; decide⟩)
      (fun _ => head_wp_jump rfl rfl hJ4)

/-! ## 4. WP Proof for `rw_opt_slice` -/

private theorem slice_emit_finish_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {w x y : BitVec 32} {eNode eT : BVExpr w.toNat} {k0 k1 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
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
        (.var cfg.stPtr, .imm opImm, .var w, .var x, .var y, .imm 0, ())
        fun idx =>
          Expr.call (as := [i64, i32, i32, i64, i64]) (bs := [i32]) "rw_finish_bv"
            (.var cfg.stPtr, .var idx.fst, .var w, .var k0, .var k1, ())
            fun r => Expr.ret (.var r.fst, ())) m := by
  refine head_wp_call rfl (hRaw (cfg.stPtr, opImm, w, x, y, 0#32, ()) m _ X
    ⟨cfg, s, .bv w.toNat eNode, R, rfl, hBox.1, hBox.2.1, hm, hwf, hdec, ?_⟩)
  intro idx s1 m1a hInv1 hExt1 hm1a hres_raw
  exact ret_finish_bv_t hFin hBox hInv1 hExt1 hm1a rfl hres_raw hev hkb

private def extractShiftOkExpr (okPtr : BitVec 64) (a2 b2 : BitVec 32)
    (J : Cont [i64]) : Expr Val Cont [i32] :=
  eLet2 (cmp32 .ult) (.var a2) (.imm 64) fun q =>
  Expr.jnz (.var q.fst)
    (ldArr64Expr okPtr b2 fun ld =>
    eLet1 (OpCode.zext 32 64) (.var a2) fun qa =>
    eLet2 (OpCode.lshr i64) (.var ld) (.var qa.fst) fun qs => Expr.jump J (.var qs.fst, ()))
    (Expr.jump J (.imm 0, ()))

private theorem slice_extract_tail_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {w a2 b2 bw2 : BitVec 32} {eb2 : BVExpr bw2.toNat} {eT : BVExpr w.toNat}
    {R : Mem 64 → Prop} {m4 : Mem 64} {Q : Post [i32]} {X : XPost}
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) m4)
    (hb2 : b2.toNat < s.nn) (hgb2 : s.ndMap.get? b2.toNat = some (.bv bw2.toNat eb2))
    (hev2 : ∀ env, BitVec.extractLsb' a2.toNat w.toNat (eb2.eval env) = eT.eval env) :
    wp Γ Q X
      (eGrp1 [i64, i64]
        (fun p20 =>
          Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
            (.var cfg.stPtr, .imm 2, .var w, .var a2, .var b2, .imm 0, ()) fun p21 =>
          callRet [i64, i32, i32, i64, i64] "rw_finish_bv"
            (.var cfg.stPtr, .var p21.fst, .var w, .var p20.fst, .var p20.snd.fst, ()))
        (fun JE5 =>
          eLet2 (cmp32 .ule) (.var w) (.imm 64) fun p20 =>
          Expr.jnz (.var p20.fst)
            (eLet2 (cmp32 .ule) (.var bw2) (.imm 64) fun p21 =>
            Expr.jnz (.var p21.fst)
              (Expr.call (as := [i32]) (bs := [i64]) "rw_mask64" (.var w, ()) fun p22 =>
              eLet2 (cmp32 .uge) (.var a2) (.var bw2) fun p23 =>
              Expr.jnz (.var p23.fst) (emitC64RetExpr cfg.stPtr (.var w) (.imm 0))
                (eGrp1 [i64]
                  (fun p24 =>
                    eGrp1 [i64]
                      (fun p25 =>
                        eLet2 (OpCode.sub i32) (.var bw2) (.var a2) fun p26 =>
                        eGrp1 [i64, i64]
                          (fun p27 =>
                            eLet2 (OpCode.and i64) (.var p27.fst) (.var p22.fst) fun p28 =>
                            eLet2 (OpCode.and i64) (.var p27.snd.fst) (.var p22.fst) fun p29 =>
                            eLet2 (OpCode.or i64) (.var p28.fst) (.var p29.fst) fun p30 =>
                            eLet2 (OpCode.and i64) (.var p30.fst) (.var p22.fst) fun p31 =>
                            eLet2 (cmp64 .eq) (.var p31.fst) (.var p22.fst) fun p32 =>
                            Expr.jnz (.var p32.fst)
                              (emitC64RetExpr cfg.stPtr (.var w) (.var p29.fst))
                              (Expr.jump JE5.fst (.var p28.fst, .var p29.fst, ())))
                          (fun Jav =>
                            eLet2 (cmp32 .ult) (.var p26.fst) (.var w) fun q =>
                            Expr.jnz (.var q.fst)
                              (Expr.call (as := [i32]) (bs := [i64]) "rw_mask64"
                                (.var p26.fst, ()) fun am =>
                              eLet1 (OpCode.not i64) (.var am.fst) fun nam =>
                              eLet2 (OpCode.or i64) (.var p24.fst) (.var nam.fst) fun n0 =>
                              eLet2 (OpCode.and i64) (.var p25.fst) (.var am.fst) fun n1 =>
                              Expr.jump Jav.fst (.var n0.fst, .var n1.fst, ()))
                              (Expr.jump Jav.fst (.var p24.fst, .var p25.fst, ()))))
                      (fun Jbo => extractShiftOkExpr cfg.ok1Ptr a2 b2 Jbo.fst))
                  (fun Jbz => extractShiftOkExpr cfg.ok0Ptr a2 b2 Jbz.fst)))
              (Expr.jump JE5.fst (.imm 0, .imm 0, ())))
            (Expr.jump JE5.fst (.imm 0, .imm 0, ())))) m4 := by
  have ⟨hb2_ok0, hb2_ok1⟩ := outDag_ok_bounds hBox.2.1 hb2
  refine wp_join_state (ts := [i64, i64])
    (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
    (fun p m5 => m5 = m4 ∧ ∀ env, KnownBitsSound w.toNat p.1 p.2 (eT.eval env)) ?_ ?_
  · intro _JE5 ⟨k0, k1⟩ m5 ⟨rfl, hkb⟩
    dsimp only at hkb ⊢
    have ⟨htb2, _, _⟩ := outDag_bv_info hBox.2.1 hb2 hgb2
    have hwf_ex := nodeArgsOk_extract (inBs := cfg.inBs) (nc := s.nc)
      (w := w.toNat) (a := a2.toNat) hb2 htb2
    have hdec_ex : decodeNode cfg.vars s.cwMap s.ndMap 2 w.toNat a2.toNat b2.toNat 0 =
        some (.bv w.toNat (.extract a2.toNat w.toNat eb2)) := by rw [decodeNode_extract, hgb2]
    exact slice_emit_finish_wp hRaw hFin hBox hm 2 hwf_ex hdec_ex hev2 hkb
  · intro JE5 hJE5
    refine wp_jnz_ule_vi (fun hw64 => ?_)
      (fun _ => head_wp_jump rfl rfl <| hJE5 (0#64, 0#64) m4 ⟨rfl, fun _ => kb_top _ _⟩)
    refine wp_jnz_ule_vi (fun hbw64 => ?_)
      (fun _ => head_wp_jump rfl rfl <| hJE5 (0#64, 0#64) m4 ⟨rfl, fun _ => kb_top _ _⟩)
    have hw64 : w.toNat ≤ 64 := hw64
    have hbw64 : bw2.toNat ≤ 64 := hbw64
    refine wp_call_mask64 hMask ?_
    let m := mask64 w.toNat
    refine wp_jnz_uge_vv
      (fun hge => ret_c64_t hConst hBox hm 0#64 rfl fun env => by
        rw [← hev2 env]; exact rw_extract_ge hge _)
      (fun halt => ?_)
    have ha64 : a2.toNat < 64 := Nat.lt_of_lt_of_le halt hbw64
    have hav_nat : (bw2 - a2).toNat = bw2.toNat - a2.toNat := bv32_sub_toNat (Nat.le_of_lt halt)
    have ⟨_, _, hkbb2⟩ := outDag_bv_info hBox.2.1 hb2 hgb2
    refine wp_join_state (ts := [i64]) (fun bz : BitVec 64 => (bz, ()))
      (fun bz m6 => m6 = m4 ∧ bz = s.ok0.getD b2.toNat 0#64 >>> a2.toNat) ?_ ?_; rotate_left
    · intro Jbz hJbz; dsimp only [extractShiftOkExpr]
      refine wp_jnz_ult_vi
        (fun _ => wp_ld_ok0 hBox.2.1 hb2 hm <| wp_zext_v (by decide) <| wp_lshr_vv <|
          head_wp_jump rfl rfl <|
            hJbz (s.ok0[b2.toNat]'hb2_ok0 >>> ((a2.setWidth 64).toNat % 64)) m4 ⟨rfl, by
              rw [ok_getElem_eq_getD hb2_ok0, bv32_zext64_toNat, Nat.mod_eq_of_lt ha64]⟩)
        (fun hge => absurd ha64 (Nat.not_lt.mpr hge))
    intro _Jbz bz m6 ⟨rfl, hbz⟩
    refine wp_join_state (ts := [i64]) (fun bo : BitVec 64 => (bo, ()))
      (fun bo m7 => m7 = m6 ∧ bo = s.ok1.getD b2.toNat 0#64 >>> a2.toNat) ?_ ?_; rotate_left
    · intro Jbo hJbo; dsimp only [extractShiftOkExpr]
      refine wp_jnz_ult_vi
        (fun _ => wp_ld_ok1 hBox.2.1 hb2 hm <| wp_zext_v (by decide) <| wp_lshr_vv <|
          head_wp_jump rfl rfl <|
            hJbo (s.ok1[b2.toNat]'hb2_ok1 >>> ((a2.setWidth 64).toNat % 64)) m6 ⟨rfl, by
              rw [ok_getElem_eq_getD hb2_ok1, bv32_zext64_toNat, Nat.mod_eq_of_lt ha64]⟩)
        (fun hge => absurd ha64 (Nat.not_lt.mpr hge))
    intro _Jbo bo m7 ⟨rfl, hbo⟩
    refine wp_sub_vv ?_
    refine wp_join_state (ts := [i64, i64])
      (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
      (fun p m8 => m8 = m7 ∧
        ∀ env, KnownBitsSound w.toNat (p.1 &&& m) (p.2 &&& m) (eT.eval env)) ?_ ?_
    · intro _Jav ⟨bz1, bo1⟩ m8 ⟨rfl, hkb1⟩
      dsimp only at hkb1 ⊢
      refine wp_and_vv <| wp_and_vv <| wp_or_vv <| wp_and_vv ?_; dsimp only
      refine wp_jnz_eq_vv
        (fun hfull => ret_c64_t hConst hBox hm (bo1 &&& m) rfl
          fun env => kb_is_const hw64 (hkb1 env) hfull)
        (fun _ => head_wp_jump rfl rfl <| hJE5 (bz1 &&& m, bo1 &&& m) m8 ⟨rfl, hkb1⟩)
    · intro Jav hJav; dsimp only
      refine wp_jnz_ult_vv (fun hav_lt0 => ?_) (fun hav_ge0 => ?_)
      · have hav_lt : bw2.toNat - a2.toNat < w.toNat := hav_nat ▸ hav_lt0
        refine wp_call_mask64 hMask <| wp_not_v <| wp_or_vv <| wp_and_vv ?_
        dsimp only; rw [hav_nat]
        refine head_wp_jump rfl rfl <| hJav (bz ||| ~~~mask64 (bw2.toNat - a2.toNat),
          bo &&& mask64 (bw2.toNat - a2.toNat)) m7 ⟨rfl, fun env => ?_⟩
        have hke := kb_extract (len := w.toNat) (start := a2.toNat) hbw64 (hkbb2 env)
        simp only [Nat.not_le.mpr halt, ha64, hav_lt, ↓reduceIte] at hke
        rwa [← hev2 env, hbz, hbo]
      · have hav_ge : ¬ (bw2.toNat - a2.toNat < w.toNat) := Nat.not_lt.mpr (hav_nat ▸ hav_ge0)
        refine head_wp_jump rfl rfl <| hJav (bz, bo) m7 ⟨rfl, fun env => ?_⟩
        have hke := kb_extract (len := w.toNat) (start := a2.toNat) hbw64 (hkbb2 env)
        simp only [Nat.not_le.mpr halt, ha64, hav_ge, ↓reduceIte] at hke
        rwa [← hev2 env, hbz, hbo]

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
  subst hlow_w
  exact hBox.2.2 lo s m2 hBox.2.1 (OutDagExt.refl s) hm fun _ =>
    ⟨hlo_nn, elo, hglo, fun env => by
      rw [← hev1 env, hevapp env, rw_extract_append_lo hsum1 (Nat.le_of_eq (Nat.zero_add _)),
        rw_extract_full]⟩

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
  subst hhiw_w
  exact hBox.2.2 hi s m2 hBox.2.1 (OutDagExt.refl s) hm fun _ =>
    ⟨hhi_nn, ehi, hghi, fun env => by
      rw [← hev1 env, hevapp env, rw_extract_append_hi hsum1 hge, hns0, rw_extract_full]⟩

private theorem slice_replicate_zero_wp {Γ : Env} {cfg : RwCfg} {s : RwState}
    {w a0 b0 : BitVec 32} {eT : BVExpr w.toNat} {R : Mem 64 → Prop} {mem : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) mem)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd opReplicate w.toNat a0.toNat b0.toNat 0)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap opReplicate w.toNat a0.toNat b0.toNat 0 =
      some (.bv w.toNat eT))
    (hb0_0 : b0.toNat = 0) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
        (.var cfg.stPtr, .imm 0, .imm 0, ()) fun r => Expr.ret (.var r.fst, ())) mem := by
  obtain ⟨_, _, hmul, _, _, _⟩ := decode_replicate_eq hBox.2.1 hwf hdec
  have hw0 : w.toNat = 0 := by rw [hmul, hb0_0, Nat.mul_zero]
  refine head_wp_call_ret rfl rfl (hConst (cfg.stPtr, 0#32, 0#64, ()) mem _ X
    ⟨cfg, s, R, rfl, hBox.1, hBox.2.1, hm, ?_⟩)
  intro res s' m' hInv' hExt' hm' hres
  refine hBox.2.2 res s' m' hInv' hExt' hm' fun hne => ?_
  obtain ⟨_, hlt, e', hgr, _⟩ := hres hne
  have h0 : ∃ e0 : BVExpr w.toNat, s'.ndMap.get? res.toNat = some (.bv w.toNat e0) := by
    generalize w.toNat = wn at hw0 ⊢; subst hw0; exact ⟨e', hgr⟩
  obtain ⟨e0, hgr0⟩ := h0
  refine ⟨hlt, e0, hgr0, fun _ => ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro j hj; rw [hw0] at hj; exact absurd hj (Nat.not_lt_zero _)

private theorem slice_replicate_one_ret {cfg : RwCfg} {s : RwState}
    {w a0 b0 : BitVec 32} {eT : BVExpr w.toNat} {R : Mem 64 → Prop} {mem : Mem 64}
    {Q : Post [i32]}
    (hBox : OptBvTargetCtx cfg s w eT R Q) (hm : (RwMem cfg s ⋆ R) mem)
    (hwf : NodeArgsOk cfg.inBs s.nc s.nn s.outNd opReplicate w.toNat a0.toNat b0.toNat 0)
    (hdec : decodeNode cfg.vars s.cwMap s.ndMap opReplicate w.toNat a0.toNat b0.toNat 0 =
      some (.bv w.toNat eT))
    (hb0_1 : b0.toNat = 1) : Q (a0, ()) mem := by
  obtain ⟨ha0, aw, hmul, ea, hga, hevrep⟩ := decode_replicate_eq hBox.2.1 hwf hdec
  have hwaw : w.toNat = aw := by rw [hmul, hb0_1, Nat.mul_one]
  subst hwaw
  exact hBox.2.2 a0 s mem hBox.2.1 (OutDagExt.refl s) hm fun _ =>
    ⟨ha0, ea, hga, fun env => by
      rw [← hevrep env]
      have h1 : (BVExpr.replicate b0.toNat ea hmul).eval env =
          (BVExpr.replicate 1 ea (Nat.mul_one _).symm).eval env := by
        generalize hmul = hm1; generalize b0.toNat = n at hm1 hb0_1 ⊢; subst hb0_1; rfl
      rw [h1, bv_replicate_one]⟩

private theorem slice_op_rep_of_ne {op : BitVec 32}
    (hop : op.toNat = opExtract ∨ op.toNat = opAppend ∨ op.toNat = opReplicate)
    (h1 : op ≠ 2#32) (h2 : op ≠ 17#32) : op.toNat = opReplicate := by
  rcases hop with h | h | h
  · exact absurd (BitVec.eq_of_toNat_eq h) h1
  · exact absurd (BitVec.eq_of_toNat_eq h) h2
  · exact h

private def sliceE3P (s : RwState) (w : BitVec 32) (eT : BVExpr w.toNat) (m2 : Mem 64) :
    BitVec 32 × BitVec 32 × BitVec 32 → Mem 64 → Prop :=
  fun p m3 => m3 = m2 ∧ p.2.1.toNat < s.nn ∧
    p.2.2.toNat = ndW s.outNd (5 * p.2.1.toNat + 1) ∧
    ∃ (bw' : Nat) (eb : BVExpr bw'), bw' = p.2.2.toNat ∧
      s.ndMap.get? p.2.1.toNat = some (.bv bw' eb) ∧
      ∀ env, BitVec.extractLsb' p.1.toNat w.toNat (eb.eval env) = eT.eval env

private def sliceE2P (s : RwState) (w : BitVec 32) (eT : BVExpr w.toNat) (m1 : Mem 64) :
    BitVec 32 × BitVec 32 × BitVec 64 × BitVec 32 × BitVec 32 → Mem 64 → Prop :=
  fun p m2 => m2 = m1 ∧ p.2.1.toNat < s.nn ∧
    p.2.2.1 = BitVec.setWidth 64 p.2.1 * 5#64 ∧
    p.2.2.2.1.toNat = ndW s.outNd (5 * p.2.1.toNat) ∧
    p.2.2.2.2.toNat = ndW s.outNd (5 * p.2.1.toNat + 1) ∧
    ∃ (bw' : Nat) (eb : BVExpr bw'), bw' = p.2.2.2.2.toNat ∧
      s.ndMap.get? p.2.1.toNat = some (.bv bw' eb) ∧
      ∀ env, BitVec.extractLsb' p.1.toNat w.toNat (eb.eval env) = eT.eval env

public theorem rw_opt_slice_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hMul : Γ.Has "rw_opt_mul" rwOptMulSpec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec) :
    ∀ xs m Q X, rwOptSliceSpec xs m Q X → Func.wp Γ rw_opt_slice_body xs m Q X := by
  rintro ⟨stPtr, op, w, a0, b0, ⟨⟩⟩ mem Q X
    ⟨cfg, s, eT, R, rfl, hCfg, hInv, hm, hop, hwf, hdec, hQ⟩
  dsimp only [Func.wp, rw_opt_slice_body]
  have hBox : OptBvTargetCtx cfg s w eT R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ
  refine wp_ld_st (by decide) hm <| wp_ld_st (by decide) hm <| wp_ld_st (by decide) hm ?_
  refine wp_jnz_eq_vi (fun hop2 => ?_) (fun hne2 => ?_)
  · have hop2' : op.toNat = opExtract := by rw [hop2]; rfl
    rw [hop2'] at hwf hdec
    obtain ⟨hb0, bw0, eb0, hgb0, hwb0, hev0⟩ :=
      decode_extract_eq hBox.2.1 (Nat.le_refl _) hwf hdec
    refine wp_zext_v (by decide) <| wp_mul_vi <|
      wp_ld_bb0 hBox.2.1 hb0 hm <| wp_ld_bb_off 1 hBox.2.1 hb0 (by decide) hm ?_
    generalize hbop0_eq : s.outNd[5 * b0.toNat]'_ = bop0
    generalize hbw0_eq : s.outNd[5 * b0.toNat + 1]'_ = bw0_32
    have hbop0_nat : bop0.toNat = ndW s.outNd (5 * b0.toNat) := (ndW_eq_of_getElem hbop0_eq).symm
    have hbw0_nat : bw0_32.toNat = bw0 := by rw [← hwb0, ← ndW_eq_of_getElem hbw0_eq]
    clear hbop0_eq hbw0_eq
    refine wp_join0_eq (fun _ => ?_) (fun JE0 hJE0 => ?_); rotate_left
    · refine wp_jnz_eq_vi
        (fun ha0z => wp_jnz_eq_vv
          (fun hwbw => head_wp_ret rfl <| by
            have ha0_0 : a0.toNat = 0 := by rw [ha0z]; rfl
            have hw_eq : w.toNat = bw0 := by rw [hwbw, hbw0_nat]
            subst hw_eq
            exact hBox.2.2 b0 s mem hBox.2.1 (OutDagExt.refl s) hm fun _ =>
              ⟨hb0, eb0, hgb0, fun env => by rw [← hev0 env, ha0_0, rw_extract_full]⟩)
          (fun _ => head_wp_jump rfl rfl hJE0))
        (fun _ => head_wp_jump rfl rfl hJE0)
    refine wp_join0_eq (fun _ => ?_) (fun JE1 hJE1 => ?_); rotate_left
    · refine wp_jnz_uge_vv
        (fun hge0 => wp_jnz_ule_vi
          (fun _ => ret_c64_t hConst hBox hm 0#64 rfl fun env => by
            rw [← hev0 env]; exact rw_extract_ge (hbw0_nat ▸ hge0) _)
          (fun _ => head_wp_jump rfl rfl hJE1))
        (fun _ => head_wp_jump rfl rfl hJE1)
    refine wp_join_state (ts := [i32, i32, i64, i32, i32])
      (fun p : BitVec 32 × BitVec 32 × BitVec 64 × BitVec 32 × BitVec 32 =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, ()))
      (sliceE2P s w eT mem) ?_ ?_; rotate_left
    · intro JE2 hJE2
      have hDef : sliceE2P s w eT mem (a0, b0, b0.setWidth 64 * 5#64, bop0, bw0_32) mem :=
        ⟨rfl, hb0, rfl, hbop0_nat, by rw [hbw0_nat, hwb0], bw0, eb0, hbw0_nat.symm, hgb0, hev0⟩
      refine wp_jnz_eq_vi (fun hbop2 => ?_) (fun _ => head_wp_jump rfl rfl <| hJE2 _ mem hDef)
      refine wp_zext_v (by decide) <| wp_zext_v (by decide) <| wp_add_vv <|
        wp_zext_v (by decide) ?_; dsimp only
      refine wp_jnz_ule_vv (fun hle0 => ?_) (fun _ => head_wp_jump rfl rfl <| hJE2 _ mem hDef)
      have hex_b : ndW s.outNd (5 * b0.toNat) = opExtract := by rw [← hbop0_nat, hbop2]; rfl
      have hle : a0.toNat + w.toNat ≤ bw0 := by
        rw [bv32_zext64_add_toNat, bv32_zext64_toNat, hbw0_nat] at hle0; exact hle0
      obtain ⟨hwf_b0, hdec_b0⟩ := outDag_inv_node_of hBox.2.1 hb0 hgb0
      dsimp only at hwf_b0 hdec_b0; rw [hex_b] at hwf_b0 hdec_b0
      obtain ⟨hnb_lt, _, enb, hgnb, rfl, hevex0⟩ :=
        decode_extract_eq hBox.2.1 (Nat.le_of_lt hb0) hwf_b0 hdec_b0
      have hevex := fun env => (hevex0 env).symm
      refine wp_zext_v (by decide) <| wp_ld_bb_off 2 hBox.2.1 hb0 (by decide) hm <|
        wp_zext_v (by decide) <| wp_add_vv ?_; dsimp only
      generalize hst_eq : s.outNd[5 * b0.toNat + 2]'_ = st32
      have hst_nat : st32.toNat = ndW s.outNd (5 * b0.toNat + 2) := (ndW_eq_of_getElem hst_eq).symm
      clear hst_eq
      refine wp_join_state (ts := [i32, i32, i64, i32, i32])
        (fun p : BitVec 32 × BitVec 32 × BitVec 64 × BitVec 32 × BitVec 32 =>
          (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, ()))
        (sliceE2P s w eT mem) (fun _ p m' h => head_wp_jump rfl rfl (hJE2 p m' h))
        fun JE2' hJE2' => ?_
      refine wp_jnz_ult_vi (fun hns_lt0 => ?_) (fun _ => head_wp_jump rfl rfl <| hJE2' _ mem hDef)
      have hns_lt : a0.toNat + st32.toNat < 2 ^ 32 := by rwa [bv32_zext64_add_toNat] at hns_lt0
      have hns_nat : (BitVec.setWidth 32 (a0.setWidth 64 + st32.setWidth 64)).toNat =
          a0.toNat + st32.toNat := by
        rw [BitVec.toNat_setWidth, bv32_zext64_add_toNat, Nat.mod_eq_of_lt hns_lt]
      refine wp_trunc_v (by decide) <| wp_ld_bb_off 3 hBox.2.1 hb0 (by decide) hm ?_
      generalize hnb_eq : s.outNd[5 * b0.toNat + 3]'_ = nb
      have hnb_nat : nb.toNat = ndW s.outNd (5 * b0.toNat + 3) := (ndW_eq_of_getElem hnb_eq).symm
      have hnb_nn : nb.toNat < s.nn := by rw [hnb_nat]; exact Nat.lt_trans hnb_lt hb0
      have hnb_nd0 := outDag_nd0_lt hBox.2.1 hnb_nn
      have hnb_nd1 := outDag_nd_off_lt hBox.2.1 hnb_nn (d := 1) (by decide)
      clear hnb_eq
      refine wp_zext_v (by decide) <| wp_mul_vi <| wp_ld_bb0 hBox.2.1 hnb_nn hm <|
        wp_ld_bb_off 1 hBox.2.1 hnb_nn (by decide) hm ?_
      have hnb0_nat := (ndW_of_getElem hnb_nd0).symm
      have hnb1_nat := (ndW_of_getElem hnb_nd1).symm
      have hgnb' : s.ndMap.get? nb.toNat = some (.bv _ enb) := by rwa [hnb_nat]
      exact head_wp_jump rfl rfl <| hJE2' (BitVec.setWidth 32 (a0.setWidth 64 + st32.setWidth 64),
        nb, nb.setWidth 64 * 5#64, _, _) mem
        ⟨rfl, hnb_nn, rfl, hnb0_nat, hnb1_nat, _, enb, by rw [hnb1_nat, hnb_nat], hgnb',
          fun env => by rw [← hev0 env, hevex env, hns_nat, hst_nat, rw_extract_extract hle]⟩
    intro _JE2 ⟨a1, b1, bb1, bop1, bw1⟩ m2 hE2
    obtain ⟨rfl, hb1, hbb1, hbop1, hbw1, bw1', eb1, hbw1', hgb1, hev1⟩ := hE2
    dsimp only at hb1 hbb1 hbop1 hbw1 hbw1' hgb1 hev1 ⊢
    subst hbb1; subst hbw1'
    refine wp_join_state (ts := [i32, i32, i32])
      (fun p : BitVec 32 × BitVec 32 × BitVec 32 => (p.1, p.2.1, p.2.2, ()))
      (sliceE3P s w eT m2) ?_ ?_; rotate_left
    · intro JE3 hJE3; dsimp only
      refine wp_jnz_eq_vi (fun hbop17 => ?_)
        (fun _ => head_wp_jump rfl rfl <|
          hJE3 (a1, b1, bw1) m2 ⟨rfl, hb1, hbw1, _, eb1, rfl, hgb1, hev1⟩)
      refine wp_ld_bb_off 2 hBox.2.1 hb1 (by decide) hm <|
        wp_ld_bb_off 3 hBox.2.1 hb1 (by decide) hm ?_
      have happ_b : ndW s.outNd (5 * b1.toNat) = opAppend := by rw [← hbop1, hbop17]; rfl
      obtain ⟨hwf_b1, hdec_b1⟩ := outDag_inv_node_of hBox.2.1 hb1 hgb1
      dsimp only at hwf_b1 hdec_b1; rw [happ_b] at hwf_b1 hdec_b1
      obtain ⟨hhi_lt, hlo_lt, _, _, hsum1, ehi, elo, hghi, hglo, rfl, rfl, hevapp0⟩ :=
        decode_append_eq hBox.2.1 (Nat.le_of_lt hb1) hwf_b1 hdec_b1
      have hevapp := fun env => (hevapp0 env).symm
      generalize hhi_eq : s.outNd[5 * b1.toNat + 2]'_ = hi
      generalize hlo_eq : s.outNd[5 * b1.toNat + 3]'_ = lo
      have hhi_nat : hi.toNat = ndW s.outNd (5 * b1.toNat + 2) := (ndW_eq_of_getElem hhi_eq).symm
      have hlo_nat : lo.toNat = ndW s.outNd (5 * b1.toNat + 3) := (ndW_eq_of_getElem hlo_eq).symm
      have hhi_nn : hi.toNat < s.nn := by rw [hhi_nat]; exact Nat.lt_trans hhi_lt hb1
      have hlo_nn : lo.toNat < s.nn := by rw [hlo_nat]; exact Nat.lt_trans hlo_lt hb1
      have hghi' : s.ndMap.get? hi.toNat = some (.bv _ ehi) := by rwa [hhi_nat]
      have hglo' : s.ndMap.get? lo.toNat = some (.bv _ elo) := by rwa [hlo_nat]
      clear hhi_eq hlo_eq
      refine wp_ld_nd_off 1 hBox.2.1 hlo_nn (by decide) hm ?_
      generalize hlow_eq' : s.outNd[5 * lo.toNat + 1]'_ = low32
      have hlow_nat : low32.toNat = ndW s.outNd (5 * lo.toNat + 1) :=
        (ndW_eq_of_getElem hlow_eq').symm
      clear hlow_eq'
      refine wp_join_state (ts := [i32, i32, i32])
        (fun p : BitVec 32 × BitVec 32 × BitVec 32 => (p.1, p.2.1, p.2.2, ()))
        (sliceE3P s w eT m2) (fun _ p m' h => head_wp_jump rfl rfl (hJE3 p m' h))
        fun JE3' hJE3' => ?_
      have hLoStep : a1.toNat + w.toNat ≤ ndW s.outNd (5 * lo.toNat + 1) →
          sliceE3P s w eT m2 (a1, lo, low32) m2 := fun hle =>
        ⟨rfl, hlo_nn, hlow_nat, _, elo, by rw [hlow_nat, hlo_nat], hglo', fun env => by
          rw [← hev1 env, hevapp env, rw_extract_append_lo hsum1 (by rw [← hlo_nat]; exact hle)]⟩
      refine wp_zext_v (by decide) <| wp_zext_v (by decide) <| wp_add_vv <|
        wp_zext_v (by decide) ?_; dsimp only
      refine wp_jnz_ule_vv (fun hle0 => ?_) (fun _ => ?_)
      · have hle : a1.toNat + w.toNat ≤ ndW s.outNd (5 * lo.toNat + 1) := by
          rw [bv32_zext64_add_toNat, bv32_zext64_toNat, hlow_nat] at hle0; exact hle0
        refine wp_jnz_eq_vi
          (fun ha1z => wp_jnz_eq_vv
            (fun hwl => head_wp_ret rfl <| by
              have ha1_0 : a1.toNat = 0 := by rw [ha1z]; rfl
              rw [ha1_0] at hev1
              exact extract_append_ret_lo (hsum1 := hsum1) hBox hm hlo_nn hglo'
                (by rw [← hlo_nat, ← hlow_nat, hwl]) hev1 hevapp)
            (fun _ => head_wp_jump rfl rfl <| hJE3' (a1, lo, low32) m2 (hLoStep hle)))
          (fun _ => head_wp_jump rfl rfl <| hJE3' (a1, lo, low32) m2 (hLoStep hle))
      · have hhi_nd1 := outDag_nd_off_lt hBox.2.1 hhi_nn (d := 1) (by decide)
        refine wp_join_state (ts := [i32, i32, i32])
          (fun p : BitVec 32 × BitVec 32 × BitVec 32 => (p.1, p.2.1, p.2.2, ()))
          (sliceE3P s w eT m2) (fun _ p m' h => head_wp_jump rfl rfl (hJE3' p m' h))
          fun JE3'' hJE3'' => ?_
        let hiw32 := s.outNd[5 * hi.toNat + 1]'hhi_nd1
        have hhiw_nat : hiw32.toNat = ndW s.outNd (5 * hi.toNat + 1) :=
          (ndW_of_getElem hhi_nd1).symm
        have hHiStep : ndW s.outNd (5 * lo.toNat + 1) ≤ a1.toNat →
            sliceE3P s w eT m2 (a1 - low32, hi, hiw32) m2 := fun hge => by
          have hns_nat : (a1 - low32).toNat = a1.toNat - ndW s.outNd (5 * lo.toNat + 1) := by
            rw [bv32_sub_toNat (hlow_nat.symm ▸ hge), hlow_nat]
          exact ⟨rfl, hhi_nn, hhiw_nat, _, ehi, by rw [hhiw_nat, hhi_nat], hghi', fun env => by
            rw [← hev1 env, hevapp env, rw_extract_append_hi hsum1 (by rwa [← hlo_nat])]
            dsimp only; rw [← hlo_nat, hns_nat]⟩
        refine wp_jnz_uge_vv (fun hge0 => ?_)
          (fun _ => head_wp_jump rfl rfl <|
            hJE3'' (a1, b1, bw1) m2 ⟨rfl, hb1, hbw1, _, eb1, rfl, hgb1, hev1⟩)
        have hge_low : ndW s.outNd (5 * lo.toNat + 1) ≤ a1.toNat := hlow_nat ▸ hge0
        refine wp_sub_vv <| wp_ld_nd_off 1 hBox.2.1 hhi_nn (by decide) hm ?_; dsimp only
        refine wp_jnz_eq_vi
          (fun hnsz => wp_jnz_eq_vv
            (fun hwh => head_wp_ret rfl <| extract_append_ret_hi (hsum1 := hsum1) hBox hm hhi_nn
              hghi' (by rw [← hhi_nat, ← hhiw_nat]; dsimp only [hiw32]; rw [← hwh])
              (by rwa [← hlo_nat])
              (by
                have h0 : (a1 - low32).toNat = 0 := by rw [hnsz]; rfl
                rw [bv32_sub_toNat hge0, hlow_nat] at h0; rwa [← hlo_nat])
              hev1 hevapp)
            (fun _ => head_wp_jump rfl rfl <| hJE3'' (a1 - low32, hi, hiw32) m2 (hHiStep hge_low)))
          (fun _ => head_wp_jump rfl rfl <| hJE3'' (a1 - low32, hi, hiw32) m2 (hHiStep hge_low))
    intro _JE3 ⟨a2, b2, bw2⟩ m3 hE3
    obtain ⟨rfl, hb2, hbw2, bw2', eb2, hbw2', hgb2, hev2⟩ := hE3
    dsimp only at hb2 hbw2 hbw2' hgb2 hev2 ⊢
    subst hbw2'
    refine wp_join0_eq
      (fun _ => slice_extract_tail_wp hMask hRaw hConst hFin hBox hm hb2 hgb2 hev2)
      fun JE4 hJE4 => ?_
    dsimp only
    refine wp_jnz_eq_vi (fun ha2 => ?_) (fun _ => head_wp_jump rfl rfl hJE4)
    refine wp_jnz_ult_vv (fun hw_lt => ?_) (fun _ => head_wp_jump rfl rfl hJE4)
    refine wp_ld_nd0 hBox.2.1 hb2 hm <|
      wp_jnz_eq_vi (fun hc => ?_) (fun _ => head_wp_jump rfl rfl hJE4)
    refine wp_ld_nd_off 2 hBox.2.1 hb2 (by decide) hm <|
      wp_ld_nd_off 3 hBox.2.1 hb2 (by decide) hm ?_
    have ha2_0 : a2.toNat = 0 := by rw [ha2]; rfl
    have hmul_b : ndW s.outNd (5 * b2.toNat) = opMul := ndW_eq_of_getElem hc
    obtain ⟨hmx_lt, hmy_lt, emx, emy, hgmx, hgmy, _, _, _, _, hevmul⟩ :=
      outDag_inv_bin hBox.2.1 hb2 hgb2 hmul_b (by decide) (by decide)
    generalize hmx_eq : s.outNd[5 * b2.toNat + 2]'_ = mx
    generalize hmy_eq : s.outNd[5 * b2.toNat + 3]'_ = my
    have hmx_nat : mx.toNat = ndW s.outNd (5 * b2.toNat + 2) := (ndW_eq_of_getElem hmx_eq).symm
    have hmy_nat : my.toNat = ndW s.outNd (5 * b2.toNat + 3) := (ndW_eq_of_getElem hmy_eq).symm
    have hmx_nn : mx.toNat < s.nn := by rw [hmx_nat]; exact Nat.lt_trans hmx_lt hb2
    have hmy_nn : my.toNat < s.nn := by rw [hmy_nat]; exact Nat.lt_trans hmy_lt hb2
    rw [← hmx_nat] at hgmx; rw [← hmy_nat] at hgmy; rw [ha2_0] at hev2
    have ⟨htmx, _, _⟩ := outDag_bv_info hBox.2.1 hmx_nn hgmx
    have hwf_ex := nodeArgsOk_extract (inBs := cfg.inBs) (nc := s.nc) (w := w.toNat) (a := 0)
      hmx_nn htmx
    have hdec_ex : decodeNode cfg.vars s.cwMap s.ndMap 2 w.toNat 0 mx.toNat 0 =
        some (.bv w.toNat (.extract 0 w.toNat emx)) := by rw [decodeNode_extract, hgmx]
    refine head_wp_call rfl (hRaw (cfg.stPtr, 2#32, w, 0#32, mx, 0#32, ()) m3 _ X
      ⟨cfg, s, .bv w.toNat (.extract 0 w.toNat emx), R, rfl, hBox.1, hBox.2.1, hm, hwf_ex,
        hdec_ex, ?_⟩)
    intro ex s1 m1a hInv1 hExt1 hm1a hres_ex
    have hmy1 : my.toNat < s1.nn := Nat.lt_of_lt_of_le hmy_nn hExt1.nnLe
    have hgmy1 : s1.ndMap.get? my.toNat = some (.bv bw2.toNat emy) := by
      rw [(hExt1.ndEq my.toNat hmy_nn).2]; exact hgmy
    have ⟨htmy1, _, _⟩ := outDag_bv_info hInv1 hmy1 hgmy1
    have hwf_ey := nodeArgsOk_extract (inBs := cfg.inBs) (nc := s1.nc) (w := w.toNat) (a := 0)
      hmy1 htmy1
    have hdec_ey : decodeNode cfg.vars s1.cwMap s1.ndMap 2 w.toNat 0 my.toNat 0 =
        some (.bv w.toNat (.extract 0 w.toNat emy)) := by rw [decodeNode_extract, hgmy1]
    refine head_wp_call rfl (hRaw (cfg.stPtr, 2#32, w, 0#32, my, 0#32, ()) m1a _ X
      ⟨cfg, s1, .bv w.toNat (.extract 0 w.toNat emy), R, rfl, hBox.1, hInv1, hm1a, hwf_ey,
        hdec_ey, ?_⟩)
    intro ey s2 m2a hInv2 hExt2 hm2a hres_ey
    refine wp_jnz_eq_vi
      (fun _ => head_wp_ret rfl <|
        hBox.2.2 rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a fun h => (h rfl).elim)
      (fun hne_ex => wp_jnz_eq_vi
        (fun _ => head_wp_ret rfl <|
          hBox.2.2 rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a fun h => (h rfl).elim)
        (fun hne_ey => ?_))
    obtain ⟨hex_lt1, hgex1⟩ := hres_ex hne_ex
    obtain ⟨hey_lt2, hgey2⟩ := hres_ey hne_ey
    have hex_lt2 : ex.toNat < s2.nn := Nat.lt_of_lt_of_le hex_lt1 hExt2.nnLe
    have hgex2 : s2.ndMap.get? ex.toNat = some (.bv w.toNat (.extract 0 w.toNat emx)) := by
      rw [(hExt2.ndEq ex.toNat hex_lt1).2]; exact hgex1
    refine head_wp_call_ret rfl rfl (hMul (cfg.stPtr, w, ex, ey, ()) m2a _ X
      ⟨cfg, s2, .extract 0 w.toNat emx, .extract 0 w.toNat emy,
        R, rfl, hBox.1, hInv2, hm2a, hex_lt2, hey_lt2, hgex2, hgey2, ?_⟩)
    intro res s3 m3a hInv3 hExt3 hm3a hres_mul
    refine hBox.2.2 res s3 m3a hInv3 ((hExt1.trans hExt2).trans hExt3) hm3a fun hner => ?_
    obtain ⟨hltr, er, hgr, hevr⟩ := hres_mul hner
    refine ⟨hltr, er, hgr, fun env => ?_⟩
    rw [hevr env, ← hev2 env, hevmul rfl env]
    exact (rw_extract_mul_lo (Nat.le_of_lt hw_lt) _ _).symm
  · refine wp_jnz_eq_vi (fun hop17 => ?_) (fun hne17 => ?_)
    · have hop17' : op.toNat = opAppend := by rw [hop17]; rfl
      rw [hop17'] at hwf hdec
      obtain ⟨ha0, hb0, aw, bw, hsum, ea, eb, hga, hgb, hwa, hwb, hevapp⟩ :=
        decode_append_eq hBox.2.1 (Nat.le_refl _) hwf hdec
      refine wp_ld_nd_off 1 hBox.2.1 ha0 (by decide) hm <|
        wp_ld_nd_off 1 hBox.2.1 hb0 (by decide) hm ?_
      refine wp_jnz_eq_vi (fun hawz => head_wp_ret rfl <| by
        have haw0 : aw = 0 := by rw [← hwa]; exact ndW_eq_of_getElem hawz
        have hwbw : w.toNat = bw := by rw [hsum, haw0, Nat.zero_add]
        subst haw0; subst hwbw
        exact hBox.2.2 b0 s mem hBox.2.1 (OutDagExt.refl s) hm fun _ => ⟨hb0, eb, hgb, fun env => by
          rw [← hevapp env]; apply BitVec.eq_of_getLsbD_eq; intro j hj
          rw [bv_cast_getLsbD hsum, BitVec.getLsbD_append]; simp only [hj, ↓reduceIte]⟩)
        fun _ => wp_jnz_eq_vi (fun hbwz => head_wp_ret rfl <| by
          have hbw0 : bw = 0 := by rw [← hwb]; exact ndW_eq_of_getElem hbwz
          have hwaw : w.toNat = aw := by rw [hsum, hbw0, Nat.add_zero]
          subst hbw0; subst hwaw
          exact hBox.2.2 a0 s mem hBox.2.1 (OutDagExt.refl s) hm fun _ =>
            ⟨ha0, ea, hga, fun env => by
              rw [← hevapp env]; apply BitVec.eq_of_getLsbD_eq; intro j _
              rw [bv_cast_getLsbD hsum, BitVec.getLsbD_append]
              simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]⟩)
        fun _ => ?_
      generalize haw_eq : s.outNd[5 * a0.toNat + 1]'_ = aw32
      generalize hbw_eq : s.outNd[5 * b0.toNat + 1]'_ = bw32
      have haw_nat : aw32.toNat = aw := by rw [← hwa, ← ndW_eq_of_getElem haw_eq]
      have hbw_nat : bw32.toNat = bw := by rw [← hwb, ← ndW_eq_of_getElem hbw_eq]
      have ⟨ha_ok0, ha_ok1⟩ := outDag_ok_bounds hBox.2.1 ha0
      have ⟨hb_ok0, hb_ok1⟩ := outDag_ok_bounds hBox.2.1 hb0
      refine wp_join_state (ts := [i64, i64])
        (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
        (fun p m1 => m1 = mem ∧ ∀ env, KnownBitsSound w.toNat p.1 p.2 (eT.eval env)) ?_ ?_
      · intro _JA0 ⟨k0, k1⟩ m1 ⟨rfl, hkb⟩
        dsimp only at hkb ⊢
        exact slice_emit_finish_wp hRaw hFin hBox hm 17 hwf hdec (fun _ => rfl) hkb
      · intro JA0 hJA0
        refine wp_jnz_ule_vi (fun hw64 => ?_)
          (fun _ => head_wp_jump rfl rfl <| hJA0 (0#64, 0#64) mem ⟨rfl, fun _ => kb_top _ _⟩)
        have hw64 : w.toNat ≤ 64 := hw64
        refine wp_call_mask64 hMask <| wp_call_mask64 hMask <| wp_call_mask64 hMask ?_
        dsimp only; rw [haw_nat, hbw_nat]
        have ⟨_, _, hkba⟩ := outDag_bv_info hBox.2.1 ha0 hga
        have ⟨_, _, hkbb⟩ := outDag_bv_info hBox.2.1 hb0 hgb
        have hbw64_eq : (bw32.setWidth 64).toNat = bw := by rw [bv32_zext64_toNat, hbw_nat]
        refine wp_join_state (ts := [i64]) (fun hz : BitVec 64 => (hz, ()))
          (fun hz m2 => m2 = mem ∧
            hz = if bw < 64 then (s.ok0.getD a0.toNat 0#64 &&& mask64 aw) <<< bw else 0#64)
          ?_ ?_; rotate_left
        · intro Jhz hJhz
          refine wp_jnz_ult_vi
            (fun hlt0 => wp_ld_ok0 hBox.2.1 ha0 hm <| wp_and_vv <| wp_zext_v (by decide) <|
              wp_shl_vv <| head_wp_jump rfl rfl <|
                hJhz ((s.ok0[a0.toNat]'ha_ok0 &&& mask64 aw) <<< ((bw32.setWidth 64).toNat % 64))
                  mem ⟨rfl, by
                    have hlt : bw < 64 := hbw_nat ▸ hlt0
                    simp only [hlt, ↓reduceIte, ok_getElem_eq_getD ha_ok0, hbw64_eq,
                      Nat.mod_eq_of_lt hlt]⟩)
            (fun hge0 => head_wp_jump rfl rfl <| hJhz 0#64 mem ⟨rfl, by
              have hge : ¬ bw < 64 := Nat.not_lt.mpr (hbw_nat ▸ hge0)
              simp only [hge, ↓reduceIte]⟩)
        intro _Jhz hz m2 ⟨rfl, hhz⟩
        refine wp_join_state (ts := [i64]) (fun ho : BitVec 64 => (ho, ()))
          (fun ho m3 => m3 = m2 ∧
            ho = if bw < 64 then (s.ok1.getD a0.toNat 0#64 &&& mask64 aw) <<< bw else 0#64)
          ?_ ?_; rotate_left
        · intro Jho hJho
          refine wp_jnz_ult_vi
            (fun hlt0 => wp_ld_ok1 hBox.2.1 ha0 hm <| wp_and_vv <| wp_zext_v (by decide) <|
              wp_shl_vv <| head_wp_jump rfl rfl <|
                hJho ((s.ok1[a0.toNat]'ha_ok1 &&& mask64 aw) <<< ((bw32.setWidth 64).toNat % 64))
                  m2 ⟨rfl, by
                    have hlt : bw < 64 := hbw_nat ▸ hlt0
                    simp only [hlt, ↓reduceIte, ok_getElem_eq_getD ha_ok1, hbw64_eq,
                      Nat.mod_eq_of_lt hlt]⟩)
            (fun hge0 => head_wp_jump rfl rfl <| hJho 0#64 m2 ⟨rfl, by
              have hge : ¬ bw < 64 := Nat.not_lt.mpr (hbw_nat ▸ hge0)
              simp only [hge, ↓reduceIte]⟩)
        intro _Jho ho m3 ⟨rfl, hho⟩
        have hkb_app : ∀ env,
            KnownBitsSound w.toNat
              ((hz ||| (s.ok0[b0.toNat]'hb_ok0 &&& mask64 bw)) &&& mask64 w.toNat)
              ((ho ||| (s.ok1[b0.toNat]'hb_ok1 &&& mask64 bw)) &&& mask64 w.toNat)
              (eT.eval env) := fun env => by
          rw [← hevapp env, hhz, hho, ok_getElem_eq_getD hb_ok0, ok_getElem_eq_getD hb_ok1]
          exact kb_append hsum (hkba env) (hkbb env)
        refine wp_ld_ok0 hBox.2.1 hb0 hm <| wp_and_vv <| wp_or_vv <| wp_and_vv <|
          wp_ld_ok1 hBox.2.1 hb0 hm <| wp_and_vv <| wp_or_vv <| wp_and_vv <|
          wp_or_vv <| wp_and_vv ?_; dsimp only
        refine wp_jnz_eq_vv
          (fun hfull => ret_c64_t hConst hBox hm
            ((ho ||| (s.ok1[b0.toNat]'hb_ok1 &&& mask64 bw)) &&& mask64 w.toNat) rfl
            fun env => kb_is_const hw64 (hkb_app env) hfull)
          (fun _ => head_wp_jump rfl rfl <| hJA0 (_, _) m3 ⟨rfl, hkb_app⟩)
    · rw [slice_op_rep_of_ne hop hne2 hne17] at hwf hdec
      refine wp_jnz_eq_vi
        (fun hb0z => slice_replicate_zero_wp hConst hBox hm hwf hdec (by rw [hb0z]; rfl))
        fun _ => wp_jnz_eq_vi
        (fun hb01 => head_wp_ret rfl <|
          slice_replicate_one_ret hBox hm hwf hdec (by rw [hb01]; rfl))
        fun _ => ret_raw_t hRaw hBox hm hwf hdec

end LeanQbe.T.Examples.Bitblast.Rewrite
