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
# `Bitblast.Rewrite.Proofs2b`: WP Proofs for `rw_opt_add`, `rw_opt_mul`, `rw_opt_divmod`

Proves `Func.wp` (`<= std3`, `0` `sorry`) for `rw_opt_add`, `rw_opt_mul`, and `rw_opt_divmod`,
covering exact monotone-carry KnownBits addition, double-negation elimination, pow2
`mul`/`udiv`/`umod` -> `append`/`extract` strength reduction, and trailing-zero KnownBits
propagation for multiplication.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Rewrite

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T FC.Head
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Rewrite.Program

public section

/-- Contract for `rw_opt_divmod(st, op, w, a, b)` (`op ∈ {opUdiv, opUmod}`). -/
@[expose] def rwOptDivmodSpec : Spec [i64, i32, i32, i32, i32] [i32] :=
  fun ⟨stPtr, op, w, a, b, ⟨⟩⟩ mem Q _ =>
    ∃ (cfg : RwCfg) (s : RwState) (ea eb : BVExpr w.toNat) (R : Mem 64 → Prop),
      stPtr = cfg.stPtr ∧ RwCfgWf cfg ∧ OutDagInv cfg s ∧ (RwMem cfg s ⋆ R) mem ∧
      (op.toNat = opUdiv ∨ op.toNat = opUmod) ∧
      a.toNat < s.nn ∧ b.toNat < s.nn ∧
      s.ndMap.get? a.toNat = some (.bv w.toNat ea) ∧
      s.ndMap.get? b.toNat = some (.bv w.toNat eb) ∧
      ∀ (res : BitVec 32) (s' : RwState) (mem' : Mem 64),
        OutDagInv cfg s' → OutDagExt s s' → (RwMem cfg s' ⋆ R) mem' →
        (res ≠ rwErr → res.toNat < s'.nn ∧
          ∃ e' : BVExpr w.toNat, s'.ndMap.get? res.toNat = some (.bv w.toNat e') ∧
            ∀ env, e'.eval env =
              if op.toNat = opUdiv then ea.eval env / eb.eval env
              else ea.eval env % eb.eval env) →
        Q (res, ()) mem'

end

/-! ## 1. Pure Soundness, Arithmetic, & `FC.Head` Micro-Kit -/

private theorem ndW_eq_of_getElem {nd : List (BitVec 32)} {k : Nat} {hk : k < nd.length}
    {c : BitVec 32} (h : nd[k]'hk = c) : ndW nd k = c.toNat := by
  rw [ndW_of_getElem hk, h]

private theorem outDag_ok_bounds {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {x : Nat} (hx : x < s.nn) :
    x < s.ok0.length ∧ x < s.ok1.length := by
  rw [hInv.ok0Len, hInv.ok1Len]
  exact ⟨Nat.lt_of_lt_of_le hx hInv.nnLe, Nat.lt_of_lt_of_le hx hInv.nnLe⟩

private theorem outDag_nd_bounds {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {x : Nat} (hx : x < s.nn) :
    5 * x < s.outNd.length ∧ 5 * x + 2 < s.outNd.length ∧ 5 * x + 3 < s.outNd.length := by
  have hle := Nat.lt_of_lt_of_le hx hInv.nnLe
  have h5 : 5 * x + 5 ≤ 5 * cfg.ndCap := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 5 hle
  rw [hInv.outNdLen]
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h5,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 5) _) h5,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 5) _) h5⟩

private theorem outDag_nd_off_lt {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {x d : Nat} (hx : x < s.nn) (hd : d < 5) : 5 * x + d < s.outNd.length := by
  have h5 : 5 * x + 5 ≤ 5 * cfg.ndCap := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 5 (Nat.lt_of_lt_of_le hx hInv.nnLe)
  rw [hInv.outNdLen]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd _) h5

private theorem bv32_zext64_eq_ofNat (x : BitVec 32) :
    x.setWidth 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem bv32_sub_toNat {a b : BitVec 32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]
  have h1 : 2 ^ 32 - b.toNat + a.toNat = 2 ^ 32 + (a.toNat - b.toNat) := by
    rw [← Nat.sub_add_comm (Nat.le_of_lt b.isLt), Nat.add_sub_assoc h]
  rw [h1, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt)

private theorem ctz64_le64 (x : BitVec 64) : ctz64 x ≤ 64 := by
  unfold ctz64
  by_cases h : x == 0#64
  · simp only [h, ↓reduceIte]; exact Nat.le_refl _
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact ctz64Aux_le 64 x 0

private theorem rwMem_st {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (RwMem cfg s ⋆ R) m) :
    ∃ R', (array (t := i64) cfg.stPtr (rwStWords cfg s) ⋆ R') m := by
  unfold RwMem at hm
  rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc] at hm
  exact ⟨_, hm⟩

private theorem rwMem_nd {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (RwMem cfg s ⋆ R) m) :
    ∃ R', (array (t := i32) cfg.outNdPtr s.outNd ⋆ R') m := by
  unfold RwMem at hm
  rw [sep_assoc, sep_assoc, sep_assoc, sep_comm (_ ⋆ _) (array (t := i32) cfg.outNdPtr s.outNd),
    sep_assoc] at hm
  exact ⟨_, hm⟩

private theorem rwMem_ok0 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (RwMem cfg s ⋆ R) m) :
    ∃ R', (array (t := i64) cfg.ok0Ptr s.ok0 ⋆ R') m := by
  unfold RwMem at hm
  rw [sep_assoc, sep_assoc, sep_comm _ (array (t := i64) cfg.ok0Ptr s.ok0), sep_assoc] at hm
  exact ⟨_, hm⟩

private theorem rwMem_ok1 {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (RwMem cfg s ⋆ R) m) :
    ∃ R', (array (t := i64) cfg.ok1Ptr s.ok1 ⋆ R') m := by
  unfold RwMem at hm
  rw [sep_assoc, sep_comm _ (array (t := i64) cfg.ok1Ptr s.ok1), sep_assoc] at hm
  exact ⟨_, hm⟩

private theorem wp_ld_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {idx : BitVec 64}
    {k : Val i64 → Expr Val Cont rs}
    (hlt : idx.toNat < 16) (hm : (RwMem cfg s ⋆ R) m)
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

private theorem wp_ld_ok0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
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

private theorem wp_ld_ok1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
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

private theorem wp_ld_bb0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.outNd[5 * x.toNat]'(outDag_nd_bounds hInv hx).1)) m) :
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
  exact haddr ▸ loadVal_array (t := i32) (by decide) (outDag_nd_bounds hInv hx).1 hnd

private theorem wp_ld_bb_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32} (d : Nat)
    {k : Val i32 → Expr Val Cont rs}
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

private theorem wp_ld_nd0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.outNd[5 * x.toNat]'(outDag_nd_bounds hInv hx).1)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 5, ())) fun p1 =>
        .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
          .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p2.1, ())) fun p3 =>
            .load i32 (.var p3.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| wp_ld_bb0 hInv hx hm hk

private theorem wp_ld_nd_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {x : BitVec 32} (d : Nat)
    {k : Val i32 → Expr Val Cont rs}
    (hInv : OutDagInv cfg s) (hx : x.toNat < s.nn) (hd : d < 5) (hm : (RwMem cfg s ⋆ R) m)
    (hk : wp Γ Q X (k (s.outNd[5 * x.toNat + d]'(outDag_nd_off_lt hInv hx hd))) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.1, .imm 5, ())) fun p1 =>
        .let_ (Op.mk (.add i64) (.var p1.1, .imm (BitVec.ofNat 64 d), ())) fun p2 =>
          .let_ (Op.mk (.mul i64) (.var p2.1, .imm 4, ())) fun p3 =>
            .let_ (Op.mk (.add i64) (.var cfg.outNdPtr, .var p3.1, ())) fun p4 =>
              .load i32 (.var p4.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| wp_ld_bb_off d hInv hx hd hm hk

private theorem wp_join0_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (hbody : ∀ (J : Cont []), wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m)
    (hentry : ∀ (J : Cont []), J () m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join0 (· = m) (fun J _ hm => hm ▸ hbody J) (fun J hJ => hentry J (hJ m rfl))

private theorem wp_jnz_b {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Bool} {e₁ e₂ : Expr Val Cont rs}
    (ht : b = true → wp Γ Q X e₁ m) (hf : b = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.jnz (.var b) e₁ e₂) m := head_wp_jnz rfl ht hf

private theorem wp_jnz_eq_vv {n : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va = vb → wp Γ Q X e₁ m) (hf : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .var vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| wp_jnz_iff (va = vb) beq_iff_eq ht hf

private theorem wp_jnz_eq_vi {n : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va = vb → wp Γ Q X e₁ m) (hf : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| wp_jnz_iff (va = vb) beq_iff_eq ht hf

private theorem wp_jnz_ult_vv {n : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hf : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <|
    wp_jnz_decide (va.toNat < vb.toNat) rfl ht fun h => hf (Nat.le_of_not_lt h)

private theorem wp_jnz_ule_vi {n : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hf : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <|
    wp_jnz_decide (va.toNat ≤ vb.toNat) rfl ht fun h => hf (Nat.lt_of_not_le h)

private theorem wp_jnz_ugt_vv {n : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hf : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .var vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <|
    wp_jnz_decide (vb.toNat < va.toNat) rfl ht fun h => hf (Nat.le_of_not_lt h)

private theorem wp_jnz_ugt_vi {n : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hf : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <|
    wp_jnz_decide (vb.toNat < va.toNat) rfl ht fun h => hf (Nat.le_of_not_lt h)

private theorem wp_jnz_uge_vi {n : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (ht : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hf : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, .imm vb, ()))
      fun p => .jnz (.var p.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <|
    wp_jnz_decide (vb.toNat ≤ va.toNat) rfl ht fun h => hf (Nat.lt_of_not_le h)

private theorem wp_and_vv {n : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va vb : BitVec n} {k : K1 rs (.bits n)} (h : wp Γ Q X (k (va &&& vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and (.bits n)) (.var va, .var vb, ())) k) m := head_wp_and rfl rfl h

private theorem wp_and_iv {n : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va vb : BitVec n} {k : K1 rs (.bits n)} (h : wp Γ Q X (k (va &&& vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and (.bits n)) (.imm va, .var vb, ())) k) m := head_wp_and rfl rfl h

private theorem wp_or_vv {n : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va vb : BitVec n} {k : K1 rs (.bits n)} (h : wp Γ Q X (k (va ||| vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or (.bits n)) (.var va, .var vb, ())) k) m := head_wp_or rfl rfl h

private theorem wp_add_vv {n : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va vb : BitVec n} {k : K1 rs (.bits n)} (h : wp Γ Q X (k (va + vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add (.bits n)) (.var va, .var vb, ())) k) m := head_wp_add rfl rfl h

private theorem wp_sub_vv {n : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va vb : BitVec n} {k : K1 rs (.bits n)} (h : wp Γ Q X (k (va - vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub (.bits n)) (.var va, .var vb, ())) k) m := head_wp_sub rfl rfl h

private theorem wp_mul_vv {n : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va vb : BitVec n} {k : K1 rs (.bits n)} (h : wp Γ Q X (k (va * vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul (.bits n)) (.var va, .var vb, ())) k) m := head_wp_mul rfl rfl h

private theorem wp_mul_vi {n : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va vb : BitVec n} {k : K1 rs (.bits n)} (h : wp Γ Q X (k (va * vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul (.bits n)) (.var va, .imm vb, ())) k) m := head_wp_mul rfl rfl h

private theorem wp_not_v {n : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va : BitVec n} {k : K1 rs (.bits n)} (h : wp Γ Q X (k (~~~va, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.not (.bits n)) (.var va, ())) k) m := head_wp_not_bits rfl h

private theorem wp_zext_v {n w : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va : BitVec n} {k : K1 rs (.bits w)} (hle : n ≤ w)
    (h : wp Γ Q X (k (va.setWidth w, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext n w) (.var va, ())) k) m := head_wp_zext rfl hle h

private theorem wp_udiv_vv {n : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va vb : BitVec n} {k : K1 rs (.bits n)} (hne : vb ≠ 0)
    (h : wp Γ Q X (k (va / vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.udiv n) (.var va, .var vb, ())) k) m := head_wp_udiv rfl rfl hne h

private theorem wp_urem_vv {n : Nat} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {va vb : BitVec n} {k : K1 rs (.bits n)} (hne : vb ≠ 0)
    (h : wp Γ Q X (k (va % vb, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.urem n) (.var va, .var vb, ())) k) m := head_wp_urem rfl rfl hne h

private theorem wp_call_mask64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {w : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hk : wp Γ Q X (k (mask64 w.toNat, ())) m) :
    wp Γ Q X (.call (as := [i32]) (bs := [i64]) "rw_mask64" (.var w, ()) k) m :=
  head_wp_call rfl (hMask (w, ()) m _ X hk)

private theorem wp_call_isPow2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x : BitVec 64} {k : Tup Val [.bool] → Expr Val Cont rs}
    (hPow2 : Γ.Has "rw_is_pow2" rwIsPow2Spec)
    (hk : wp Γ Q X (k (isPow2_64 x, ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [.bool]) "rw_is_pow2" (.var x, ()) k) m :=
  head_wp_call rfl (hPow2 (x, ()) m _ X hk)

private theorem wp_call_ctz64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x : BitVec 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hCtz : Γ.Has "rw_ctz64" rwCtz64Spec)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (ctz64 x), ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "rw_ctz64" (.var x, ()) k) m :=
  head_wp_call rfl (hCtz (x, ()) m _ X hk)

private theorem wp_call_isConst {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cfg : RwCfg} {s : RwState} {R : Mem 64 → Prop} {idx w : BitVec 32}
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

private theorem opt_add_not_pair {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {w : Nat} {a b : BitVec 32} {ea eb : BVExpr w} (ha : a.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv w ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv w eb))
    (hop : ndW s.outNd (5 * a.toNat) = opNot) (harg : ndW s.outNd (5 * a.toNat + 2) = b.toNat) :
    ∀ env, ea.eval env + eb.eval env = BitVec.allOnes w := by
  obtain ⟨_, eb', hgb', hev⟩ := outDag_inv_not hInv ha hga hop
  rw [harg, hgb] at hgb'; cases hgb'
  intro env; rw [hev env, BitVec.add_comm, rw_add_not_self]

private theorem opt_add_double_neg {cfg : RwCfg} {s : RwState} (hInv : OutDagInv cfg s)
    {w : Nat} (hw64 : w ≤ 64) {a b : BitVec 32} {ea eb : BVExpr w}
    (ha : a.toNat < s.nn) (hb : b.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv w ea))
    (hgb : s.ndMap.get? b.toNat = some (.bv w eb))
    (hnot_a : ndW s.outNd (5 * a.toNat) = opNot)
    (hfull_b : ((s.ok0.getD b.toNat 0#64 ||| s.ok1.getD b.toNat 0#64) &&& mask64 w) = mask64 w)
    (hone_b : (s.ok1.getD b.toNat 0#64 &&& mask64 w) = 1#64 &&& mask64 w)
    (hadd_in : ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2)) = opAdd)
    {ia ib : Nat}
    (hia_ib : (ia = ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2) + 2) ∧
               ib = ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2) + 3)) ∨
              (ia = ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2) + 3) ∧
               ib = ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2) + 2)))
    (hnot_ia : ndW s.outNd (5 * ia) = opNot)
    (hfull_ib : ((s.ok0.getD ib 0#64 ||| s.ok1.getD ib 0#64) &&& mask64 w) = mask64 w)
    (hone_ib : (s.ok1.getD ib 0#64 &&& mask64 w) = 1#64 &&& mask64 w) :
    let x := ndW s.outNd (5 * ia + 2)
    x < s.nn ∧ ∃ ex : BVExpr w, s.ndMap.get? x = some (.bv w ex) ∧
      ∀ env, ex.eval env = ea.eval env + eb.eval env := by
  obtain ⟨hin_lt, ein, hgin, hev_a⟩ := outDag_inv_not hInv ha hga hnot_a
  have hin_nn : ndW s.outNd (5 * a.toNat + 2) < s.nn := Nat.lt_trans hin_lt ha
  obtain ⟨h2lt, h3lt, e2, e3, hg2, hg3, _, _, _, hadd_ev, _⟩ :=
    outDag_inv_bin hInv hin_nn hgin hadd_in (by decide) (by decide)
  have hcb := outDag_const_val hInv hb hw64 hgb hfull_b
  rcases hia_ib with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hia_nn : ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2) + 2) < s.nn :=
      Nat.lt_trans h2lt hin_nn
    have hib_nn : ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2) + 3) < s.nn :=
      Nat.lt_trans h3lt hin_nn
    obtain ⟨hx_lt, ex, hgx, hev_ia⟩ := outDag_inv_not hInv hia_nn hg2 hnot_ia
    have hcib := outDag_const_val hInv hib_nn hw64 hg3 hfull_ib
    refine ⟨Nat.lt_trans hx_lt hia_nn, ex, hgx, fun env => ?_⟩
    rw [hev_a env, hcb env, hone_b, ofNat_and_mask64 hw64, hadd_ev rfl env, hev_ia env,
      hcib env, hone_ib, ofNat_and_mask64 hw64]
    change ex.eval env = ~~~(~~~(ex.eval env) + 1#w) + 1#w
    exact (rw_neg_neg (ex.eval env)).symm
  · have hia_nn : ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2) + 3) < s.nn :=
      Nat.lt_trans h3lt hin_nn
    have hib_nn : ndW s.outNd (5 * ndW s.outNd (5 * a.toNat + 2) + 2) < s.nn :=
      Nat.lt_trans h2lt hin_nn
    obtain ⟨hx_lt, ex, hgx, hev_ia⟩ := outDag_inv_not hInv hia_nn hg3 hnot_ia
    have hcib := outDag_const_val hInv hib_nn hw64 hg2 hfull_ib
    refine ⟨Nat.lt_trans hx_lt hia_nn, ex, hgx, fun env => ?_⟩
    rw [hev_a env, hcb env, hone_b, ofNat_and_mask64 hw64, hadd_ev rfl env, BitVec.add_comm,
      hev_ia env, hcib env, hone_ib, ofNat_and_mask64 hw64]
    change ex.eval env = 1#w + ~~~(1#w + ~~~(ex.eval env))
    rw [BitVec.add_comm 1#w (~~~(ex.eval env)), BitVec.add_comm 1#w]
    exact (rw_neg_neg (ex.eval env)).symm

private theorem dvd_two_pow_testBit_false {k j n : Nat} (hk : 2 ^ k ∣ n) (hj : j < k) :
    n.testBit j = false := by
  obtain ⟨q, rfl⟩ := hk
  have hp : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hj)]
  have hs : k - j = (k - j - 1) + 1 := (Nat.sub_add_cancel (Nat.sub_pos_of_lt hj)).symm
  rw [hp, Nat.mul_assoc, Nat.testBit, Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos j), hs, Nat.pow_succ, Nat.mul_comm _ 2,
    Nat.mul_assoc]
  simp [Nat.and_comm 1, Nat.and_one_is_mod]

private theorem ctz64_lt_known0 {w : Nat} (hw : w ≤ 64) {k0 k1 : BitVec 64} {v : BitVec w}
    (hkb : KnownBitsSound w k0 k1 v) :
    v.toNat % 2 ^ min (ctz64 (~~~k0 &&& mask64 w)) w = 0 := by
  let x := ~~~k0 &&& mask64 w
  have hbit0 : ∀ j < min (ctz64 x) w, v.getLsbD j = false := by
    intro j hj
    have hjw : j < w := Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
    have hj64 : j < 64 := Nat.lt_of_lt_of_le hjw hw
    have hxj : x.getLsbD j = false := by
      by_cases hx0 : x = 0#64
      · simp [hx0]
      · have hctz : ctz64 x = ctz64Aux 64 x 0 := by unfold ctz64; simp [hx0]
        have hsp := ctz64Aux_spec 64 x 0 x.isLt hx0
        have hmod : x.toNat % 2 ^ ctz64 x = 0 := by simpa [hctz] using hsp.2.1
        rw [← BitVec.testBit_toNat]
        exact dvd_two_pow_testBit_false (Nat.dvd_of_mod_eq_zero hmod)
          (Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _))
    have hk0j : k0.getLsbD j = true := by
      simp only [x, BitVec.getLsbD_and, BitVec.getLsbD_not, mask64_getLsbD, hjw, hj64,
        and_self, decide_true, Bool.and_true, Bool.true_and] at hxj
      cases h : k0.getLsbD j <;> simp [h] at hxj; rfl
    exact (hkb hw j hjw).1 hk0j
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hi : i < min (ctz64 x) w
  · simp [BitVec.testBit_toNat, hbit0 i hi]
  · simp [x, hi]

private theorem min_add_le_add_min (a b w : Nat) : min (a + b) w ≤ min a w + min b w := by
  rcases Nat.le_total a w with ha | ha
  · rcases Nat.le_total b w with hb | hb
    · rw [Nat.min_eq_left ha, Nat.min_eq_left hb]; exact Nat.min_le_left _ _
    · rw [Nat.min_eq_right hb]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_add_left _ _)
  · rw [Nat.min_eq_right ha]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_add_right _ _)

private theorem kb_mul_tz {w : Nat} (hw : w ≤ 64) {k0a k1a k0b k1b : BitVec 64}
    {va vb : BitVec w} (ha : KnownBitsSound w k0a k1a va) (hb : KnownBitsSound w k0b k1b vb) :
    let tz := min (ctz64 (~~~k0a &&& mask64 w) + ctz64 (~~~k0b &&& mask64 w)) w
    KnownBitsSound w (mask64 tz) 0#64 (va * vb) := by
  intro tz _ j hj
  refine ⟨fun htz => ?_, fun h => by simp at h⟩
  simp only [mask64_getLsbD, decide_eq_true_eq] at htz
  have hjtz : j < tz := htz.1
  have hda : 2 ^ min (ctz64 (~~~k0a &&& mask64 w)) w ∣ va.toNat :=
    Nat.dvd_of_mod_eq_zero (ctz64_lt_known0 hw ha)
  have hdb : 2 ^ min (ctz64 (~~~k0b &&& mask64 w)) w ∣ vb.toNat :=
    Nat.dvd_of_mod_eq_zero (ctz64_lt_known0 hw hb)
  have hmul_dvd : 2 ^ tz ∣ (va * vb).toNat := by
    rw [BitVec.toNat_mul]
    have hpow_le :
        tz ≤ min (ctz64 (~~~k0a &&& mask64 w)) w + min (ctz64 (~~~k0b &&& mask64 w)) w :=
      min_add_le_add_min _ _ _
    have hprod : 2 ^ (min (ctz64 (~~~k0a &&& mask64 w)) w + min (ctz64 (~~~k0b &&& mask64 w)) w) ∣
        va.toNat * vb.toNat := by rw [Nat.pow_add]; exact Nat.mul_dvd_mul hda hdb
    exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (Nat.min_le_right _ _))).mpr
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 hpow_le) hprod)
  rw [← BitVec.testBit_toNat, dvd_two_pow_testBit_false hmul_dvd hjtz]

private theorem opt_add_dneg_ret {cfg : RwCfg} {s : RwState} {w : BitVec 32}
    {ea0 eb0 : BVExpr w.toNat} {R : Mem 64 → Prop} {Q : Post [i32]} {mem : Mem 64}
    (hBox : OptBinCtx (· + ·) cfg s w ea0 eb0 R Q) (hw64 : w.toNat ≤ 64)
    (hm : (RwMem cfg s ⋆ R) mem) {x y : BitVec 32} {ex0 ey0 : BVExpr w.toNat}
    (hx : x.toNat < s.nn) (hy : y.toNat < s.nn)
    (hgx0 : s.ndMap.get? x.toNat = some (.bv w.toNat ex0))
    (hgy0 : s.ndMap.get? y.toNat = some (.bv w.toNat ey0))
    (hcomm' : ∀ env, ex0.eval env + ey0.eval env = ea0.eval env + eb0.eval env)
    (hnot_x : ndW s.outNd (5 * x.toNat) = opNot) (hy_ok1 : y.toNat < s.ok1.length)
    (hfull_y : ((s.ok0.getD y.toNat 0#64 ||| s.ok1.getD y.toNat 0#64) &&& mask64 w.toNat) =
      mask64 w.toNat)
    (hone_y : (s.ok1[y.toNat]'hy_ok1 &&& mask64 w.toNat) = 1#64 &&& mask64 w.toNat)
    (hadd_in : ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2)) = opAdd) (u v : BitVec 32)
    (hia_ib : (u.toNat = ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2) + 2) ∧
               v.toNat = ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2) + 3)) ∨
              (u.toNat = ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2) + 3) ∧
               v.toNat = ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2) + 2)))
    (hnot_u : ndW s.outNd (5 * u.toNat) = opNot) (hv_ok1 : v.toNat < s.ok1.length)
    (hfull_v : ((s.ok0.getD v.toNat 0#64 ||| s.ok1.getD v.toNat 0#64) &&& mask64 w.toNat) =
      mask64 w.toNat)
    (hone_v : (s.ok1[v.toNat]'hv_ok1 &&& mask64 w.toNat) = 1#64 &&& mask64 w.toNat)
    {hidx : 5 * u.toNat + 2 < s.outNd.length} :
    Q (s.outNd[5 * u.toNat + 2]'hidx, ()) mem := by
  obtain ⟨hx_nn, ex, hgx, hev_dn⟩ := opt_add_double_neg hBox.hInv hw64 hx hy hgx0 hgy0
    hnot_x hfull_y (by rwa [← ok_getElem_eq_getD hy_ok1]) hadd_in hia_ib
    hnot_u hfull_v (by rwa [← ok_getElem_eq_getD hv_ok1])
  refine hBox.hQ (s.outNd[5 * u.toNat + 2]'hidx) s mem hBox.hInv (OutDagExt.refl s) hm fun _ => ?_
  rw [← ndW_of_getElem hidx]; exact ⟨hx_nn, ex, hgx, fun env => by rw [hev_dn env, hcomm' env]⟩

private def dnegLeafExpr (cfg : RwCfg) (w u v : BitVec 32) (J : Cont []) :
    Expr Val Cont [i32] :=
  ldNd0Expr cfg.outNdPtr u fun ld0 =>
  eLet2 (cmp32 .eq) (.var ld0) (.imm 10) fun p5 =>
  Expr.jnz (.var p5.fst)
    (Expr.call (as := [i64, i32, i32]) (bs := [Ty.bool]) "rw_is_const"
      (.var cfg.stPtr, .var v, .var w, ()) fun pc =>
    Expr.jnz (.var pc.fst)
      (ldArr64Expr cfg.ok1Ptr v fun ldv =>
      eLet2 (OpCode.and i64) (.var ldv) (.var (mask64 w.toNat)) fun pv4 =>
      eLet2 (cmp64 .eq) (.var pv4.fst) (.var (1#64 &&& mask64 w.toNat)) fun pv5 =>
      Expr.jnz (.var pv5.fst)
        (ldNdOffExpr cfg.outNdPtr u 2 fun ldu2 => Expr.ret (.var ldu2, ()))
        (Expr.jump J ()))
      (Expr.jump J ()))
    (Expr.jump J ())

private theorem wp_add_dneg_leaf {cfg : RwCfg} {s : RwState} {w x y u v : BitVec 32}
    {ea0 eb0 ex0 ey0 : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64} {J : Cont []}
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hBox : OptBinCtx (· + ·) cfg s w ea0 eb0 R Q) (hw64 : w.toNat ≤ 64)
    (hm : (RwMem cfg s ⋆ R) mem)
    (hx : x.toNat < s.nn) (hy : y.toNat < s.nn)
    (hgx0 : s.ndMap.get? x.toNat = some (.bv w.toNat ex0))
    (hgy0 : s.ndMap.get? y.toNat = some (.bv w.toNat ey0))
    (hcomm' : ∀ env, ex0.eval env + ey0.eval env = ea0.eval env + eb0.eval env)
    (hnot_x : ndW s.outNd (5 * x.toNat) = opNot) (hy_ok1 : y.toNat < s.ok1.length)
    (hfull_y : ((s.ok0.getD y.toNat 0#64 ||| s.ok1.getD y.toNat 0#64) &&& mask64 w.toNat) =
      mask64 w.toNat)
    (hone_y : (s.ok1[y.toNat]'hy_ok1 &&& mask64 w.toNat) = 1#64 &&& mask64 w.toNat)
    (hadd_in : ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2)) = opAdd)
    (hu_nn : u.toNat < s.nn) (hv_nn : v.toNat < s.nn)
    (hia_ib : (u.toNat = ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2) + 2) ∧
               v.toNat = ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2) + 3)) ∨
              (u.toNat = ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2) + 3) ∧
               v.toNat = ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2) + 2)))
    (hJ : J () mem) :
    wp Γ Q X (dnegLeafExpr cfg w u v J) mem := by
  dsimp only [dnegLeafExpr]
  refine wp_ld_nd0 hBox.hInv hu_nn hm <|
    wp_jnz_eq_vi (fun hc => ?_) (fun _ => head_wp_jump rfl rfl hJ)
  have hnot_u : ndW s.outNd (5 * u.toNat) = opNot := ndW_eq_of_getElem hc
  refine wp_call_isConst hIsC hBox.hCfg hBox.hInv hm hv_nn fun iscv hiscv =>
    wp_jnz_b (fun htv => ?_) (fun _ => head_wp_jump rfl rfl hJ)
  refine wp_ld_ok1 hBox.hInv hv_nn hm <| wp_and_vv <|
    wp_jnz_eq_vv (fun hone_v => ?_) (fun _ => head_wp_jump rfl rfl hJ)
  refine wp_ld_nd_off 2 hBox.hInv hu_nn (by decide) hm <| head_wp_ret rfl ?_
  exact opt_add_dneg_ret hBox hw64 hm hx hy hgx0 hgy0 hcomm' hnot_x hy_ok1 hfull_y hone_y
    hadd_in u v hia_ib hnot_u (outDag_ok_bounds hBox.hInv hv_nn).2 (hiscv htv).2 hone_v

private def dnegInnerExpr (cfg : RwCfg) (w inner : BitVec 32) (J7 : Cont []) :
    Expr Val Cont [i32] :=
  ldNd0Expr cfg.outNdPtr inner fun ld0 =>
  eLet2 (cmp32 .eq) (.var ld0) (.imm 6) fun p5 =>
  Expr.jnz (.var p5.fst)
    (ldNdOffExpr cfg.outNdPtr inner 2 fun ia =>
    ldNdOffExpr cfg.outNdPtr inner 3 fun ib =>
    eGrp1 [] (fun _ => dnegLeafExpr cfg w ib ia J7) fun Js8 => dnegLeafExpr cfg w ia ib Js8.fst)
    (Expr.jump J7 ())

private theorem wp_add_dneg_inner {cfg : RwCfg} {s : RwState} {w x y inner : BitVec 32}
    {ea0 eb0 ex0 ey0 : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64} {J7 : Cont []}
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hBox : OptBinCtx (· + ·) cfg s w ea0 eb0 R Q) (hw64 : w.toNat ≤ 64)
    (hm : (RwMem cfg s ⋆ R) mem)
    (hx : x.toNat < s.nn) (hy : y.toNat < s.nn)
    (hgx0 : s.ndMap.get? x.toNat = some (.bv w.toNat ex0))
    (hgy0 : s.ndMap.get? y.toNat = some (.bv w.toNat ey0))
    (hcomm' : ∀ env, ex0.eval env + ey0.eval env = ea0.eval env + eb0.eval env)
    (hnot_x : ndW s.outNd (5 * x.toNat) = opNot) (hy_ok1 : y.toNat < s.ok1.length)
    (hfull_y : ((s.ok0.getD y.toNat 0#64 ||| s.ok1.getD y.toNat 0#64) &&& mask64 w.toNat) =
      mask64 w.toNat)
    (hone_y : (s.ok1[y.toNat]'hy_ok1 &&& mask64 w.toNat) = 1#64 &&& mask64 w.toNat)
    (hin_nat : inner.toNat = ndW s.outNd (5 * x.toNat + 2))
    (hin_nn : inner.toNat < s.nn)
    (hJ7 : J7 () mem) :
    wp Γ Q X (dnegInnerExpr cfg w inner J7) mem := by
  dsimp only [dnegInnerExpr]
  refine wp_ld_nd0 hBox.hInv hin_nn hm <|
    wp_jnz_eq_vi (fun hc => ?_) (fun _ => head_wp_jump rfl rfl hJ7)
  refine wp_ld_nd_off 2 hBox.hInv hin_nn (by decide) hm <|
    wp_ld_nd_off 3 hBox.hInv hin_nn (by decide) hm ?_
  have hadd_in : ndW s.outNd (5 * ndW s.outNd (5 * x.toNat + 2)) = opAdd := by
    rw [← hin_nat]; exact ndW_eq_of_getElem hc
  have hwf_in := (hBox.hInv.nodeWf inner.toNat hin_nn).2.2.2.2.1
    ⟨by rw [← hin_nat] at hadd_in; rw [hadd_in]; decide,
     by rw [← hin_nat] at hadd_in; rw [hadd_in]; decide⟩
  generalize hia_eq : s.outNd[5 * inner.toNat + 2]'_ = ia
  generalize hib_eq : s.outNd[5 * inner.toNat + 3]'_ = ib
  have hia_nat : ia.toNat = ndW s.outNd (5 * inner.toNat + 2) := (ndW_eq_of_getElem hia_eq).symm
  have hib_nat : ib.toNat = ndW s.outNd (5 * inner.toNat + 3) := (ndW_eq_of_getElem hib_eq).symm
  have hia_nn : ia.toNat < s.nn := by rw [hia_nat]; exact Nat.lt_trans hwf_in.1 hin_nn
  have hib_nn : ib.toNat < s.nn := by rw [hib_nat]; exact Nat.lt_trans hwf_in.2.1 hin_nn
  refine wp_join0_eq (fun _ => ?_) (fun J8 hJ8 => ?_)
  · exact wp_add_dneg_leaf hIsC hBox hw64 hm hx hy hgx0 hgy0 hcomm' hnot_x hy_ok1 hfull_y
      hone_y hadd_in hib_nn hia_nn
      (.inr ⟨by rw [← hin_nat, hib_nat], by rw [← hin_nat, hia_nat]⟩) hJ7
  · exact wp_add_dneg_leaf hIsC hBox hw64 hm hx hy hgx0 hgy0 hcomm' hnot_x hy_ok1 hfull_y
      hone_y hadd_in hia_nn hib_nn
      (.inl ⟨by rw [← hin_nat, hia_nat], by rw [← hin_nat, hib_nat]⟩) hJ8

private theorem wp_add_dneg_outer {cfg : RwCfg} {s : RwState} {w x y : BitVec 32}
    {ea0 eb0 ex0 ey0 : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mem : Mem 64} {J : Cont []}
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hBox : OptBinCtx (· + ·) cfg s w ea0 eb0 R Q) (hw64 : w.toNat ≤ 64)
    (hm : (RwMem cfg s ⋆ R) mem)
    (hx : x.toNat < s.nn) (hy : y.toNat < s.nn)
    (hgx0 : s.ndMap.get? x.toNat = some (.bv w.toNat ex0))
    (hgy0 : s.ndMap.get? y.toNat = some (.bv w.toNat ey0))
    (hcomm' : ∀ env, ex0.eval env + ey0.eval env = ea0.eval env + eb0.eval env)
    (hJ : J () mem) :
    wp Γ Q X
      (eLet2 (OpCode.mul i64) (.var (x.setWidth 64 * 5#64)) (.imm 4) fun p1 =>
      eLet2 (OpCode.add i64) (.var cfg.outNdPtr) (.var p1.fst) fun p2 =>
      Expr.load i32 (.var p2.fst) fun ld0 =>
      eLet2 (cmp32 .eq) (.var ld0) (.imm 10) fun p3 =>
      Expr.jnz (.var p3.fst)
        (Expr.call (as := [i64, i32, i32]) (bs := [Ty.bool]) "rw_is_const"
          (.var cfg.stPtr, .var y, .var w, ()) fun pc =>
        Expr.jnz (.var pc.fst)
          (ldArr64Expr cfg.ok1Ptr y fun ldy =>
          eLet2 (OpCode.and i64) (.var ldy) (.var (mask64 w.toNat)) fun py4 =>
          eLet2 (cmp64 .eq) (.var py4.fst) (.var (1#64 &&& mask64 w.toNat)) fun py5 =>
          Expr.jnz (.var py5.fst)
            (ldBbOffExpr cfg.outNdPtr (x.setWidth 64 * 5#64) 2 fun inner =>
            eGrp1 [] (fun _ => Expr.jump J ()) fun Js7 => dnegInnerExpr cfg w inner Js7.fst)
            (Expr.jump J ()))
          (Expr.jump J ()))
        (Expr.jump J ())) mem := by
  refine wp_ld_bb0 hBox.hInv hx hm <|
    wp_jnz_eq_vi (fun hc => ?_) (fun _ => head_wp_jump rfl rfl hJ)
  have hnot_x : ndW s.outNd (5 * x.toNat) = opNot := ndW_eq_of_getElem hc
  refine wp_call_isConst hIsC hBox.hCfg hBox.hInv hm hy fun iscy hiscy =>
    wp_jnz_b (fun hty => ?_) (fun _ => head_wp_jump rfl rfl hJ)
  refine wp_ld_ok1 hBox.hInv hy hm <| wp_and_vv <|
    wp_jnz_eq_vv (fun hone_y => ?_) (fun _ => head_wp_jump rfl rfl hJ)
  refine wp_ld_bb_off 2 hBox.hInv hx (by decide) hm ?_
  have ⟨_, hfully⟩ := hiscy hty
  obtain ⟨hin_lt, _, _, _⟩ := outDag_inv_not hBox.hInv hx hgx0 hnot_x
  generalize hin_eq : s.outNd[5 * x.toNat + 2]'_ = inner
  have hin_nat : inner.toNat = ndW s.outNd (5 * x.toNat + 2) := (ndW_eq_of_getElem hin_eq).symm
  have hin_nn : inner.toNat < s.nn := by rw [hin_nat]; exact Nat.lt_trans hin_lt hx
  refine wp_join0_eq (fun _ => head_wp_jump rfl rfl hJ) fun J7 hJ7 => ?_
  exact wp_add_dneg_inner hIsC hBox hw64 hm hx hy hgx0 hgy0 hcomm'
    hnot_x (outDag_ok_bounds hBox.hInv hy).2 hfully hone_y hin_nat hin_nn hJ7

private theorem wp_mul_allOnes_branch {cfg : RwCfg} {s : RwState} {w a1 : BitVec 32}
    {cb : BitVec 64} {ea0 eb0 ea1 eb1 : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {m1 : Mem 64} {JP : Cont []}
    (hNot : Γ.Has "rw_opt_not" rwOptNotSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hAdd : Γ.Has "rw_opt_add" rwOptAddSpec)
    (hBox : OptBinCtx (· * ·) cfg s w ea0 eb0 R Q)
    (hw64 : w.toNat ≤ 64) (hm : (RwMem cfg s ⋆ R) m1)
    (ha1 : a1.toNat < s.nn)
    (hga1 : s.ndMap.get? a1.toNat = some (.bv w.toNat ea1))
    (hcomm1 : ∀ env, ea1.eval env * eb1.eval env = ea0.eval env * eb0.eval env)
    (hcvb1 : ∀ env, eb1.eval env = BitVec.ofNat w.toNat cb.toNat)
    (hJP : JP () m1) :
    wp Γ Q X
      (eLet2 (cmp64 .eq) (.var cb) (.var (mask64 w.toNat)) fun p1 =>
      Expr.jnz (.var p1.fst)
        (eLet2 (cmp32 .uge) (.var w) (.imm 2) fun p2 =>
        Expr.jnz (.var p2.fst)
          (Expr.call (as := [i64, i32, i32]) (bs := [i32]) "rw_opt_not"
            (.var cfg.stPtr, .var w, .var a1, ()) fun pn =>
          Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
            (.var cfg.stPtr, .var w, .imm 1, ()) fun pc1 =>
          eLet2 (cmp32 .eq) (.var pn.fst) (.imm 4294967295) fun pe1 =>
          Expr.jnz (.var pe1.fst) (Expr.ret (.imm 4294967295, ()))
            (eLet2 (cmp32 .eq) (.var pc1.fst) (.imm 4294967295) fun pe2 =>
            Expr.jnz (.var pe2.fst) (Expr.ret (.imm 4294967295, ()))
              (callRet [i64, i32, i32, i32] "rw_opt_add"
                (.var cfg.stPtr, .var w, .var pn.fst, .var pc1.fst, ()))))
          (Expr.jump JP ()))
        (Expr.jump JP ())) m1 := by
  refine wp_jnz_eq_vv (fun hm_eq => ?_) (fun _ => head_wp_jump rfl rfl hJP)
  refine wp_jnz_uge_vi (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hJP)
  refine head_wp_call rfl (hNot (cfg.stPtr, w, a1, ()) m1 _ X
    ⟨cfg, s, ea1, R, rfl, hBox.hCfg, hBox.hInv, hm, ha1, hga1, ?_⟩)
  intro na s1 m1a hInv1 hExt1 hm1a hres1
  refine head_wp_call rfl (hConst (cfg.stPtr, w, 1#64, ()) m1a _ X
    ⟨cfg, s1, R, rfl, hBox.hCfg, hInv1, hm1a, ?_⟩)
  intro c1 s2 m2a hInv2 hExt2 hm2a hres2
  refine wp_jnz_eq_vi
    (fun _ => head_wp_ret rfl <|
      hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a fun h => (h rfl).elim)
    (fun hne1 => wp_jnz_eq_vi
      (fun _ => head_wp_ret rfl <|
        hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a fun h => (h rfl).elim)
      (fun hne2 => ?_))
  obtain ⟨hna_lt1, ena, hgna1, hevna⟩ := hres1 hne1
  obtain ⟨_, hc1_lt2, ec1, hgc1, hevc1⟩ := hres2 hne2
  have hna_lt2 : na.toNat < s2.nn := Nat.lt_of_lt_of_le hna_lt1 hExt2.nnLe
  have hgna2 : s2.ndMap.get? na.toNat = some (.bv w.toNat ena) := by
    rw [(hExt2.ndEq na.toNat hna_lt1).2]; exact hgna1
  refine head_wp_call_ret rfl rfl (hAdd (cfg.stPtr, w, na, c1, ()) m2a _ X
    ⟨cfg, s2, ena, ec1, R, rfl, hBox.hCfg, hInv2, hm2a, hna_lt2, hc1_lt2, hgna2, hgc1, ?_⟩)
  intro res s3 m3a hInv3 hExt3 hm3a hres3
  refine hBox.hQ res s3 m3a hInv3 ((hExt1.trans hExt2).trans hExt3) hm3a fun hner => ?_
  obtain ⟨hltr, er, hgr, hevr⟩ := hres3 hner
  exact ⟨hltr, er, hgr, fun env => by
    rw [hevr env, hevna env, hevc1 env, ← hcomm1 env, hcvb1 env,
      hm_eq, ofNat_mask64_eq_allOnes hw64]
    change ~~~(ea1.eval env) + 1#w.toNat = ea1.eval env * BitVec.allOnes w.toNat
    exact (rw_mul_allOnes _).symm⟩

private theorem wp_mul_pow2_branch {cfg : RwCfg} {s : RwState} {w a1 : BitVec 32}
    {cb : BitVec 64} {ea0 eb0 ea1 eb1 : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {mP : Mem 64} {JP2 : Cont []}
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hPow2 : Γ.Has "rw_is_pow2" rwIsPow2Spec)
    (hCtz : Γ.Has "rw_ctz64" rwCtz64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hBox : OptBinCtx (· * ·) cfg s w ea0 eb0 R Q)
    (hm : (RwMem cfg s ⋆ R) mP)
    (ha1 : a1.toNat < s.nn)
    (hga1 : s.ndMap.get? a1.toNat = some (.bv w.toNat ea1))
    (hcomm1 : ∀ env, ea1.eval env * eb1.eval env = ea0.eval env * eb0.eval env)
    (hcvb1 : ∀ env, eb1.eval env = BitVec.ofNat w.toNat cb.toNat)
    (hJP2 : JP2 () mP) :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := [Ty.bool]) "rw_is_pow2" (.var cb, ()) fun p =>
      Expr.jnz (.var p.fst)
        (Expr.call (as := [i64]) (bs := [i32]) "rw_ctz64" (.var cb, ()) fun pk =>
        eLet2 (cmp32 .ugt) (.var pk.fst) (.imm 0) fun p1 =>
        Expr.jnz (.var p1.fst)
          (eLet2 (cmp32 .ult) (.var pk.fst) (.var w) fun p2 =>
          Expr.jnz (.var p2.fst)
            (eLet2 (OpCode.sub i32) (.var w) (.var pk.fst) fun p3 =>
            Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
              (.var cfg.stPtr, .imm 2, .var p3.fst, .imm 0, .var a1, .imm 0, ()) fun p4 =>
            Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
              (.var cfg.stPtr, .var pk.fst, .imm 0, ()) fun p5 =>
            eLet2 (cmp32 .eq) (.var p4.fst) (.imm 4294967295) fun p6 =>
            Expr.jnz (.var p6.fst) (Expr.ret (.imm 4294967295, ()))
              (eLet2 (cmp32 .eq) (.var p5.fst) (.imm 4294967295) fun p7 =>
              Expr.jnz (.var p7.fst) (Expr.ret (.imm 4294967295, ()))
                (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
                  (.var cfg.stPtr, .imm 17, .var w, .var p4.fst, .var p5.fst, .imm 0, ()) fun p8 =>
                Expr.call (as := [i32]) (bs := [i64]) "rw_mask64" (.var pk.fst, ()) fun pm =>
                callRet [i64, i32, i32, i64, i64] "rw_finish_bv"
                  (.var cfg.stPtr, .var p8.fst, .var w, .var pm.fst, .imm 0, ()))))
            (Expr.jump JP2 ()))
          (Expr.jump JP2 ()))
        (Expr.jump JP2 ())) mP := by
  refine wp_call_isPow2 hPow2 <|
    wp_jnz_b (fun hpow => ?_) (fun _ => head_wp_jump rfl rfl hJP2)
  obtain ⟨hctz_lt, hcb_pow⟩ := isPow2_64_eq_shl hpow
  refine wp_call_ctz64 hCtz ?_
  let k32 : BitVec 32 := BitVec.ofNat 32 (ctz64 cb)
  have hk32_nat : k32.toNat = ctz64 cb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hctz_lt (by decide))]
  refine wp_jnz_ugt_vi (fun hk_pos0 => ?_) (fun _ => head_wp_jump rfl rfl hJP2)
  refine wp_jnz_ult_vv (fun hk_lt0 => ?_) (fun _ => head_wp_jump rfl rfl hJP2)
  refine wp_sub_vv ?_
  have hk_pos : 0 < ctz64 cb := hk32_nat ▸ hk_pos0
  have hk_lt : ctz64 cb < w.toNat := hk32_nat ▸ hk_lt0
  have hwk_nat : (w - k32).toNat = w.toNat - ctz64 cb := by
    rw [bv32_sub_toNat (Nat.le_of_lt hk_lt0), hk32_nat]
  have ⟨hta1, _, _⟩ := outDag_bv_info hBox.hInv ha1 hga1
  have hwf_hi := nodeArgsOk_extract (inBs := cfg.inBs) (nc := s.nc)
    (w := (w - k32).toNat) (a := 0) ha1 hta1
  have hdec_hi : decodeNode cfg.vars s.cwMap s.ndMap 2 (w - k32).toNat 0 a1.toNat 0 =
      some (.bv (w - k32).toNat (.extract 0 (w - k32).toNat ea1)) := by
    rw [decodeNode_extract, hga1]
  refine head_wp_call rfl (hRaw (cfg.stPtr, 2#32, w - k32, 0#32, a1, 0#32, ()) mP _ X
    ⟨cfg, s, .bv (w - k32).toNat (.extract 0 (w - k32).toNat ea1), R, rfl,
      hBox.hCfg, hBox.hInv, hm, hwf_hi, hdec_hi, ?_⟩)
  intro hi s1 m1a hInv1 hExt1 hm1a hres_hi
  refine head_wp_call rfl (hConst (cfg.stPtr, k32, 0#64, ()) m1a _ X
    ⟨cfg, s1, R, rfl, hBox.hCfg, hInv1, hm1a, ?_⟩)
  intro lo s2 m2a hInv2 hExt2 hm2a hres_lo
  refine wp_jnz_eq_vi
    (fun _ => head_wp_ret rfl <|
      hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a fun h => (h rfl).elim)
    (fun hne_hi => wp_jnz_eq_vi
      (fun _ => head_wp_ret rfl <|
        hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a fun h => (h rfl).elim)
      (fun hne_lo => ?_))
  obtain ⟨hhi_lt1, hghi1⟩ := hres_hi hne_hi
  obtain ⟨_, hlo_lt2, elo, hglo, hevlo⟩ := hres_lo hne_lo
  have hhi_lt2 : hi.toNat < s2.nn := Nat.lt_of_lt_of_le hhi_lt1 hExt2.nnLe
  have hghi2 : s2.ndMap.get? hi.toNat =
      some (.bv (w - k32).toNat (.extract 0 (w - k32).toNat ea1)) := by
    rw [(hExt2.ndEq hi.toNat hhi_lt1).2]; exact hghi1
  have ⟨ht_hi, hw_hi, _⟩ := outDag_bv_info hInv2 hhi_lt2 hghi2
  have ⟨ht_lo, hw_lo, _⟩ := outDag_bv_info hInv2 hlo_lt2 hglo
  have hsum : w.toNat = (w - k32).toNat + k32.toNat := by
    rw [hwk_nat, hk32_nat, Nat.sub_add_cancel (Nat.le_of_lt hk_lt)]
  have hwf_app := nodeArgsOk_append (inBs := cfg.inBs) (nc := s2.nc)
    (w := w.toNat) hhi_lt2 hlo_lt2 ht_hi ht_lo (by rw [hw_hi, hw_lo]; exact hsum.symm)
  have hdec_app : decodeNode cfg.vars s2.cwMap s2.ndMap 17 w.toNat hi.toNat lo.toNat 0 =
      some (.bv w.toNat (.append (.extract 0 (w - k32).toNat ea1) elo hsum)) := by
    rw [decodeNode_append, hghi2, hglo]; simp only [hsum, ↓reduceDIte]
  refine head_wp_call rfl (hRaw (cfg.stPtr, 17#32, w, hi, lo, 0#32, ()) m2a _ X
    ⟨cfg, s2, .bv w.toNat (.append (.extract 0 (w - k32).toNat ea1) elo hsum), R,
      rfl, hBox.hCfg, hInv2, hm2a, hwf_app, hdec_app, ?_⟩)
  intro idx s3 m3a hInv3 hExt3 hm3a hres_app
  refine wp_call_mask64 hMask ?_
  have happ_ev : ∀ env,
      (BVExpr.append (.extract 0 (w - k32).toNat ea1) elo hsum).eval env =
        ea0.eval env * eb0.eval env := fun env => by
    rw [← hcomm1 env, hcvb1 env, hcb_pow, rw_mul_pow2_append hk_pos hk_lt (ea1.eval env)]
    simp only [BVExpr.eval, hevlo env]
    apply BitVec.eq_of_getLsbD_eq; intro j _
    rw [bv_cast_getLsbD hsum, bv_cast_getLsbD (Nat.sub_add_cancel (Nat.le_of_lt hk_lt)).symm,
      BitVec.getLsbD_append, BitVec.getLsbD_append]
    simp only [hk32_nat, hwk_nat, BitVec.getLsbD_extractLsb',
      show BitVec.ofNat k32.toNat (0#64).toNat = 0#k32.toNat from rfl, BitVec.getLsbD_zero]
  refine head_wp_call_ret rfl rfl (hFin (cfg.stPtr, idx, w, mask64 k32.toNat, 0#64, ()) m3a _ X
    ⟨cfg, s3, R, rfl, hBox.hCfg, hInv3, hm3a, ?_, ?_⟩)
  · intro hne_idx
    obtain ⟨hidx_lt, hgidx⟩ := hres_app hne_idx
    refine ⟨hidx_lt, .append (.extract 0 (w - k32).toNat ea1) elo hsum, hgidx, fun env => ?_⟩
    apply kb_low_zeros; intro j hjk
    rw [bv_eval_append_getLsbD]; simp only [hjk, ↓reduceIte, hevlo env]; exact BitVec.getLsbD_zero
  · intro res s4 m4a hInv4 hExt4 hm4a hres_fin
    refine hBox.hQ res s4 m4a hInv4 (((hExt1.trans hExt2).trans hExt3).trans hExt4) hm4a fun hner =>
      ?_
    obtain ⟨hnei, hltr, e0, er, hg0, hgr, hevr⟩ := hres_fin hner
    obtain ⟨_, hgi⟩ := hres_app hnei; rw [hgi] at hg0; cases hg0
    exact ⟨hltr, er, hgr, fun env => by rw [hevr env, happ_ev env]⟩

private theorem udiv_pow2_append_ev {w k lw : Nat} (hsum : w = k + lw)
    (hk_pos : 0 < k) (hk_lt : k < w) (ehi : BVExpr k) (ea : BVExpr w)
    (hhi0 : ∀ env, ehi.eval env = 0#k) (env : BVExpr.Assignment) :
    (BVExpr.append ehi (.extract k lw ea) hsum).eval env =
      ea.eval env / BitVec.ofNat w (2 ^ k) := by
  have hlw : lw = w - k := Nat.eq_sub_of_add_eq' hsum.symm
  rw [rw_udiv_pow2_append hk_pos hk_lt (ea.eval env)]
  simp only [BVExpr.eval, hhi0 env]
  apply BitVec.eq_of_getLsbD_eq; intro j _
  rw [bv_cast_getLsbD hsum, bv_cast_getLsbD (Nat.add_sub_of_le (Nat.le_of_lt hk_lt)).symm,
    BitVec.getLsbD_append, BitVec.getLsbD_append]
  simp only [hlw, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]

private theorem umod_pow2_append_ev {w hw_ k : Nat} (hsum : w = hw_ + k)
    (hk_pos : 0 < k) (hk_lt : k < w) (ehi : BVExpr hw_) (ea : BVExpr w)
    (hhi0 : ∀ env, ehi.eval env = 0#hw_) (env : BVExpr.Assignment) :
    (BVExpr.append ehi (.extract 0 k ea) hsum).eval env =
      ea.eval env % BitVec.ofNat w (2 ^ k) := by
  rw [rw_umod_pow2_append hk_pos hk_lt (ea.eval env)]
  simp only [BVExpr.eval, hhi0 env]
  apply BitVec.eq_of_getLsbD_eq; intro j _
  rw [bv_cast_getLsbD hsum, bv_cast_getLsbD (Nat.sub_add_cancel (Nat.le_of_lt hk_lt)).symm,
    BitVec.getLsbD_append, BitVec.getLsbD_append]
  simp only [BitVec.getLsbD_zero]

private theorem wp_divmod_pow2_branch
    {evalOp : ∀ {n : Nat}, BitVec n → BitVec n → BitVec n}
    {cfg : RwCfg} {s : RwState} {op w a : BitVec 32} {cb : BitVec 64}
    {ea eb : BVExpr w.toNat}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {Γ : Env} {m2 : Mem 64} {JP : Cont []}
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hPow2 : Γ.Has "rw_is_pow2" rwIsPow2Spec)
    (hCtz : Γ.Has "rw_ctz64" rwCtz64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hBox : OptBinCtx evalOp cfg s w ea eb R Q) (hm : (RwMem cfg s ⋆ R) m2)
    (heval : ∀ {n : Nat} (x y : BitVec n),
      evalOp x y = if op.toNat = opUdiv then x / y else x % y)
    (ha : a.toNat < s.nn)
    (hga : s.ndMap.get? a.toNat = some (.bv w.toNat ea))
    (hcvb : ∀ env, eb.eval env = BitVec.ofNat w.toNat cb.toNat)
    (hJP : JP () m2) :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := [Ty.bool]) "rw_is_pow2" (.var cb, ()) fun p =>
      Expr.jnz (.var p.fst)
        (Expr.call (as := [i64]) (bs := [i32]) "rw_ctz64" (.var cb, ()) fun pk =>
        eLet2 (cmp32 .ugt) (.var pk.fst) (.imm 0) fun p1 =>
        Expr.jnz (.var p1.fst)
          (eLet2 (cmp32 .ult) (.var pk.fst) (.var w) fun p2 =>
          Expr.jnz (.var p2.fst)
            (eLet2 (cmp32 .eq) (.var op) (.imm 8) fun p3 =>
            Expr.jnz (.var p3.fst)
              (Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
                (.var cfg.stPtr, .var pk.fst, .imm 0, ()) fun p4 =>
              eLet2 (OpCode.sub i32) (.var w) (.var pk.fst) fun p5 =>
              Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
                (.var cfg.stPtr, .imm 2, .var p5.fst, .var pk.fst, .var a, .imm 0, ()) fun p6 =>
              eLet2 (cmp32 .eq) (.var p4.fst) (.imm 4294967295) fun p7 =>
              Expr.jnz (.var p7.fst) (Expr.ret (.imm 4294967295, ()))
                (eLet2 (cmp32 .eq) (.var p6.fst) (.imm 4294967295) fun p8 =>
                Expr.jnz (.var p8.fst) (Expr.ret (.imm 4294967295, ()))
                  (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
                    (.var cfg.stPtr, .imm 17, .var w, .var p4.fst, .var p6.fst, .imm 0, ())
                    fun p9 =>
                  eLet2 (OpCode.sub i32) (.var w) (.var pk.fst) fun ps =>
                  Expr.call (as := [i32]) (bs := [i64]) "rw_mask64" (.var ps.fst, ()) fun pm =>
                  eLet1 (OpCode.not i64) (.var pm.fst) fun pn =>
                  eLet2 (OpCode.and i64) (.var pn.fst) (.var (mask64 w.toNat)) fun pa =>
                  callRet [i64, i32, i32, i64, i64] "rw_finish_bv"
                    (.var cfg.stPtr, .var p9.fst, .var w, .var pa.fst, .imm 0, ()))))
              (eLet2 (OpCode.sub i32) (.var w) (.var pk.fst) fun p4 =>
              Expr.call (as := [i64, i32, i64]) (bs := [i32]) "rw_emit_const64"
                (.var cfg.stPtr, .var p4.fst, .imm 0, ()) fun p5 =>
              Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
                (.var cfg.stPtr, .imm 2, .var pk.fst, .imm 0, .var a, .imm 0, ()) fun p6 =>
              eLet2 (cmp32 .eq) (.var p5.fst) (.imm 4294967295) fun p7 =>
              Expr.jnz (.var p7.fst) (Expr.ret (.imm 4294967295, ()))
                (eLet2 (cmp32 .eq) (.var p6.fst) (.imm 4294967295) fun p8 =>
                Expr.jnz (.var p8.fst) (Expr.ret (.imm 4294967295, ()))
                  (Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32]) "rw_emit_raw"
                    (.var cfg.stPtr, .imm 17, .var w, .var p5.fst, .var p6.fst, .imm 0, ())
                    fun p9 =>
                  Expr.call (as := [i32]) (bs := [i64]) "rw_mask64" (.var pk.fst, ()) fun pm =>
                  eLet1 (OpCode.not i64) (.var pm.fst) fun pn =>
                  eLet2 (OpCode.and i64) (.var pn.fst) (.var (mask64 w.toNat)) fun pa =>
                  callRet [i64, i32, i32, i64, i64] "rw_finish_bv"
                    (.var cfg.stPtr, .var p9.fst, .var w, .var pa.fst, .imm 0, ())))))
            (Expr.jump JP ()))
          (Expr.jump JP ()))
        (Expr.jump JP ())) m2 := by
  let m := mask64 w.toNat
  refine wp_call_isPow2 hPow2 <|
    wp_jnz_b (fun hpow => ?_) (fun _ => head_wp_jump rfl rfl hJP)
  obtain ⟨hctz_lt, hcb_pow⟩ := isPow2_64_eq_shl hpow
  refine wp_call_ctz64 hCtz ?_
  let k32 : BitVec 32 := BitVec.ofNat 32 (ctz64 cb)
  have hk32_nat : k32.toNat = ctz64 cb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hctz_lt (by decide))]
  refine wp_jnz_ugt_vi (fun hk_pos0 => ?_) (fun _ => head_wp_jump rfl rfl hJP)
  refine wp_jnz_ult_vv (fun hk_lt0 => ?_) (fun _ => head_wp_jump rfl rfl hJP)
  have hwk_nat : (w - k32).toNat = w.toNat - k32.toNat := bv32_sub_toNat (Nat.le_of_lt hk_lt0)
  refine wp_jnz_eq_vi (fun hop8 => ?_) (fun hopne8 => ?_)
  · have hu : op.toNat = opUdiv := by rw [hop8]; rfl
    refine head_wp_call rfl (hConst (cfg.stPtr, k32, 0#64, ()) m2 _ X
      ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩)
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
      ⟨cfg, s1, .bv (w - k32).toNat (.extract k32.toNat (w - k32).toNat ea), R,
        rfl, hBox.hCfg, hInv1, hm1a, hwf_lo, hdec_lo, ?_⟩)
    intro lo s2 m2a hInv2 hExt2 hm2a hres_lo
    refine wp_jnz_eq_vi
      (fun _ => head_wp_ret rfl <|
        hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a fun h => (h rfl).elim)
      (fun hne_hi => wp_jnz_eq_vi
        (fun _ => head_wp_ret rfl <|
          hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a fun h => (h rfl).elim)
        (fun hne_lo => ?_))
    obtain ⟨_, hhi_lt1, ehi, hghi1, hevhi⟩ := hres_hi hne_hi
    obtain ⟨hlo_lt2, hglo⟩ := hres_lo hne_lo
    have hhi_lt2 : hi.toNat < s2.nn := Nat.lt_of_lt_of_le hhi_lt1 hExt2.nnLe
    have hghi2 : s2.ndMap.get? hi.toNat = some (.bv k32.toNat ehi) := by
      rw [(hExt2.ndEq hi.toNat hhi_lt1).2]; exact hghi1
    have ⟨ht_hi, hw_hi, _⟩ := outDag_bv_info hInv2 hhi_lt2 hghi2
    have ⟨ht_lo, hw_lo, _⟩ := outDag_bv_info hInv2 hlo_lt2 hglo
    have hsum : w.toNat = k32.toNat + (w - k32).toNat := by
      rw [hwk_nat, Nat.add_sub_of_le (Nat.le_of_lt hk_lt0)]
    have hwf_app := nodeArgsOk_append (inBs := cfg.inBs) (nc := s2.nc)
      (w := w.toNat) hhi_lt2 hlo_lt2 ht_hi ht_lo (by rw [hw_hi, hw_lo]; exact hsum.symm)
    have hdec_app : decodeNode cfg.vars s2.cwMap s2.ndMap 17 w.toNat hi.toNat lo.toNat 0 =
        some (.bv w.toNat (.append ehi (.extract k32.toNat (w - k32).toNat ea) hsum)) := by
      rw [decodeNode_append, hghi2, hglo]; simp only [hsum, ↓reduceDIte]
    refine head_wp_call rfl (hRaw (cfg.stPtr, 17#32, w, hi, lo, 0#32, ()) m2a _ X
      ⟨cfg, s2, .bv w.toNat (.append ehi (.extract k32.toNat (w - k32).toNat ea) hsum), R,
        rfl, hBox.hCfg, hInv2, hm2a, hwf_app, hdec_app, ?_⟩)
    intro idx s3 m3a hInv3 hExt3 hm3a hres_app
    refine wp_sub_vv <| wp_call_mask64 hMask <| wp_not_v <| wp_and_vv ?_
    have happ_ev : ∀ env,
        (BVExpr.append ehi (.extract k32.toNat (w - k32).toNat ea) hsum).eval env =
          evalOp (ea.eval env) (eb.eval env) := fun env => by
      rw [heval]; simp only [hu, ↓reduceIte, hcvb env, hcb_pow, ← hk32_nat]
      exact udiv_pow2_append_ev hsum hk_pos0 hk_lt0 ehi ea hevhi env
    refine head_wp_call_ret rfl rfl (hFin (cfg.stPtr, idx, w,
      ~~~(mask64 (w - k32).toNat) &&& m, 0#64, ()) m3a _ X
      ⟨cfg, s3, R, rfl, hBox.hCfg, hInv3, hm3a, ?_, ?_⟩)
    · intro hne_idx; obtain ⟨hidx_lt, hgidx⟩ := hres_app hne_idx
      refine ⟨hidx_lt, .append ehi (.extract k32.toNat (w - k32).toNat ea) hsum,
        hgidx, fun env => kb_high_zeros fun j hjge _ => ?_⟩
      rw [bv_eval_append_getLsbD, ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.mpr hjge)),
        hevhi env]
      exact BitVec.getLsbD_zero
    · intro res s4 m4a hInv4 hExt4 hm4a hres_fin
      refine hBox.hQ res s4 m4a hInv4 (((hExt1.trans hExt2).trans hExt3).trans hExt4) hm4a
        fun hner => ?_
      obtain ⟨hnei, hltr, e0, er, hg0, hgr, hevr⟩ := hres_fin hner
      obtain ⟨_, hgi⟩ := hres_app hnei; rw [hgi] at hg0; cases hg0
      exact ⟨hltr, er, hgr, fun env => by rw [hevr env, happ_ev env]⟩
  · have hnu : op.toNat ≠ opUdiv := fun h => hopne8 (BitVec.eq_of_toNat_eq h)
    refine wp_sub_vv ?_
    refine head_wp_call rfl (hConst (cfg.stPtr, w - k32, 0#64, ()) m2 _ X
      ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩)
    intro hi s1 m1a hInv1 hExt1 hm1a hres_hi
    have ha1 : a.toNat < s1.nn := Nat.lt_of_lt_of_le ha hExt1.nnLe
    have hga1 : s1.ndMap.get? a.toNat = some (.bv w.toNat ea) := by
      rw [(hExt1.ndEq a.toNat ha).2]; exact hga
    have ⟨hta1, _, _⟩ := outDag_bv_info hInv1 ha1 hga1
    have hwf_lo := nodeArgsOk_extract (inBs := cfg.inBs) (nc := s1.nc)
      (w := k32.toNat) (a := 0) ha1 hta1
    have hdec_lo : decodeNode cfg.vars s1.cwMap s1.ndMap 2 k32.toNat 0 a.toNat 0 =
        some (.bv k32.toNat (.extract 0 k32.toNat ea)) := by
      rw [decodeNode_extract, hga1]
    refine head_wp_call rfl (hRaw (cfg.stPtr, 2#32, k32, 0#32, a, 0#32, ()) m1a _ X
      ⟨cfg, s1, .bv k32.toNat (.extract 0 k32.toNat ea), R,
        rfl, hBox.hCfg, hInv1, hm1a, hwf_lo, hdec_lo, ?_⟩)
    intro lo s2 m2a hInv2 hExt2 hm2a hres_lo
    refine wp_jnz_eq_vi
      (fun _ => head_wp_ret rfl <|
        hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a fun h => (h rfl).elim)
      (fun hne_hi => wp_jnz_eq_vi
        (fun _ => head_wp_ret rfl <|
          hBox.hQ rwErr s2 m2a hInv2 (hExt1.trans hExt2) hm2a fun h => (h rfl).elim)
        (fun hne_lo => ?_))
    obtain ⟨_, hhi_lt1, ehi, hghi1, hevhi⟩ := hres_hi hne_hi
    obtain ⟨hlo_lt2, hglo⟩ := hres_lo hne_lo
    have hhi_lt2 : hi.toNat < s2.nn := Nat.lt_of_lt_of_le hhi_lt1 hExt2.nnLe
    have hghi2 : s2.ndMap.get? hi.toNat = some (.bv (w - k32).toNat ehi) := by
      rw [(hExt2.ndEq hi.toNat hhi_lt1).2]; exact hghi1
    have ⟨ht_hi, hw_hi, _⟩ := outDag_bv_info hInv2 hhi_lt2 hghi2
    have ⟨ht_lo, hw_lo, _⟩ := outDag_bv_info hInv2 hlo_lt2 hglo
    have hsum : w.toNat = (w - k32).toNat + k32.toNat := by
      rw [hwk_nat, Nat.sub_add_cancel (Nat.le_of_lt hk_lt0)]
    have hwf_app := nodeArgsOk_append (inBs := cfg.inBs) (nc := s2.nc)
      (w := w.toNat) hhi_lt2 hlo_lt2 ht_hi ht_lo (by rw [hw_hi, hw_lo]; exact hsum.symm)
    have hdec_app : decodeNode cfg.vars s2.cwMap s2.ndMap 17 w.toNat hi.toNat lo.toNat 0 =
        some (.bv w.toNat (.append ehi (.extract 0 k32.toNat ea) hsum)) := by
      rw [decodeNode_append, hghi2, hglo]; simp only [hsum, ↓reduceDIte]
    refine head_wp_call rfl (hRaw (cfg.stPtr, 17#32, w, hi, lo, 0#32, ()) m2a _ X
      ⟨cfg, s2, .bv w.toNat (.append ehi (.extract 0 k32.toNat ea) hsum), R,
        rfl, hBox.hCfg, hInv2, hm2a, hwf_app, hdec_app, ?_⟩)
    intro idx s3 m3a hInv3 hExt3 hm3a hres_app
    refine wp_call_mask64 hMask <| wp_not_v <| wp_and_vv ?_
    have happ_ev : ∀ env,
        (BVExpr.append ehi (.extract 0 k32.toNat ea) hsum).eval env =
          evalOp (ea.eval env) (eb.eval env) := fun env => by
      rw [heval]; simp only [hnu, ↓reduceIte, hcvb env, hcb_pow, ← hk32_nat]
      exact umod_pow2_append_ev hsum hk_pos0 hk_lt0 ehi ea hevhi env
    refine head_wp_call_ret rfl rfl (hFin (cfg.stPtr, idx, w,
      ~~~(mask64 k32.toNat) &&& m, 0#64, ()) m3a _ X
      ⟨cfg, s3, R, rfl, hBox.hCfg, hInv3, hm3a, ?_, ?_⟩)
    · intro hne_idx; obtain ⟨hidx_lt, hgidx⟩ := hres_app hne_idx
      refine ⟨hidx_lt, .append ehi (.extract 0 k32.toNat ea) hsum,
        hgidx, fun env => kb_high_zeros fun j hjge _ => ?_⟩
      rw [bv_eval_append_getLsbD, ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.mpr hjge)),
        hevhi env]
      exact BitVec.getLsbD_zero
    · intro res s4 m4a hInv4 hExt4 hm4a hres_fin
      refine hBox.hQ res s4 m4a hInv4 (((hExt1.trans hExt2).trans hExt3).trans hExt4) hm4a
        fun hner => ?_
      obtain ⟨hnei, hltr, e0, er, hg0, hgr, hevr⟩ := hres_fin hner
      obtain ⟨_, hgi⟩ := hres_app hnei; rw [hgi] at hg0; cases hg0
      exact ⟨hltr, er, hgr, fun env => by rw [hevr env, happ_ev env]⟩

private theorem bv_ofNat_udiv_mask64 {w : Nat} (hw : w ≤ 64) (a b : BitVec 64) :
    BitVec.ofNat w (a &&& mask64 w).toNat / BitVec.ofNat w (b &&& mask64 w).toNat =
      BitVec.ofNat w (if (b &&& mask64 w) = 0#64 then 0#64 else
        (a &&& mask64 w) / (b &&& mask64 w)).toNat := by
  have ha_lt : (a &&& mask64 w).toNat < 2 ^ w := by
    rw [toNat_and_mask64 hw]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hb_lt : (b &&& mask64 w).toNat < 2 ^ w := by
    rw [toNat_and_mask64 hw]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases h : (b &&& mask64 w) = 0#64
  · simp only [h, ↓reduceIte]; change _ / 0#w = 0#w; exact rw_udiv_zero _
  · simp only [h, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt,
      Nat.mod_eq_of_lt hb_lt]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha_lt)).symm

private theorem bv_ofNat_umod_mask64 {w : Nat} (hw : w ≤ 64) (a b : BitVec 64) :
    BitVec.ofNat w (a &&& mask64 w).toNat % BitVec.ofNat w (b &&& mask64 w).toNat =
      BitVec.ofNat w (if (b &&& mask64 w) = 0#64 then a &&& mask64 w else
        (a &&& mask64 w) % (b &&& mask64 w)).toNat := by
  have ha_lt : (a &&& mask64 w).toNat < 2 ^ w := by
    rw [toNat_and_mask64 hw]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hb_lt : (b &&& mask64 w).toNat < 2 ^ w := by
    rw [toNat_and_mask64 hw]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases h : (b &&& mask64 w) = 0#64
  · simp only [h, ↓reduceIte]; change _ % 0#w = _; exact rw_umod_zero _
  · simp only [h, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt,
      Nat.mod_eq_of_lt hb_lt]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha_lt)).symm

/-! ## 2. WP Proof for `rw_opt_add` -/

public theorem rw_opt_add_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hKb0 : Γ.Has "rw_kb_add_k0" rwKbAddK0Spec)
    (hKb1 : Γ.Has "rw_kb_add_k1" rwKbAddK1Spec)
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hIsNeg : Γ.Has "rw_is_neg_of" rwIsNegOfSpec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec) :
    ∀ xs m Q X, rwOptAddSpec xs m Q X → Func.wp Γ rw_opt_add_body xs m Q X := by
  rintro ⟨stPtr, w, a0, b0, ⟨⟩⟩ mem Q X
    ⟨cfg, s, ea0, eb0, R, rfl, hCfg, hInv, hm, ha0, hb0, hga0, hgb0, hQ⟩
  dsimp only [Func.wp, rw_opt_add_body]
  have hBox : OptBinCtx (· + ·) cfg s w ea0 eb0 R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ
  refine wp_join_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
    (fun p mJ => mJ = mem ∧ p.1.toNat < s.nn ∧ p.2.toNat < s.nn ∧
      ∃ ea eb : BVExpr w.toNat,
        s.ndMap.get? p.1.toNat = some (.bv w.toNat ea) ∧
        s.ndMap.get? p.2.toNat = some (.bv w.toNat eb) ∧
        ∀ env, ea.eval env + eb.eval env = ea0.eval env + eb0.eval env) ?_ ?_; rotate_left
  · intro J hJ
    exact wp_jnz_ugt_vv
      (fun _ => head_wp_jump rfl rfl <|
        hJ (b0, a0) mem ⟨rfl, hb0, ha0, eb0, ea0, hgb0, hga0, fun _ => BitVec.add_comm _ _⟩)
      (fun _ => head_wp_jump rfl rfl <|
        hJ (a0, b0) mem ⟨rfl, ha0, hb0, ea0, eb0, hga0, hgb0, fun _ => rfl⟩)
  intro _J ⟨a, b⟩ mJ ⟨rfl, ha, hb, ea, eb, hga, hgb, hcomm⟩; dsimp only at ha hb hga hgb ⊢
  clear ha0 hb0 hga0 hgb0
  refine wp_ld_st (by decide) hm <|
    wp_zext_v (by decide) <| wp_mul_vi <| wp_zext_v (by decide) <| wp_mul_vi <|
    wp_ld_st (by decide) hm <| wp_ld_st (by decide) hm ?_
  refine wp_join_state (ts := [i64, i64])
    (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
    (fun p mJ4 => mJ4 = mJ ∧
      ∀ env, KnownBitsSound w.toNat p.1 p.2 (ea0.eval env + eb0.eval env)) ?_ ?_
  · intro _J4 ⟨k0, k1⟩ mJ4 ⟨rfl, hkb⟩
    exact emit_bin_finish_wp hRaw hFin hBox hm 6#32 .add k0 k1
      (by decide) (by decide) ha hb hga hgb
      (mkBvBin_eq_some.mpr ⟨_, _, hga, hgb, rfl⟩) hcomm hkb
  intro J4 hJ4
  refine wp_jnz_ule_vi (fun hw64 => ?_)
    (fun _ => head_wp_jump rfl rfl <| hJ4 (0#64, 0#64) mJ ⟨rfl, fun _ => kb_top _ _⟩)
  have ⟨ha_ok0, ha_ok1⟩ := outDag_ok_bounds hBox.hInv ha
  have ⟨hb_ok0, hb_ok1⟩ := outDag_ok_bounds hBox.hInv hb
  refine wp_call_mask64 hMask <|
    wp_ld_ok0 hBox.hInv ha hm <| wp_ld_ok1 hBox.hInv ha hm <|
    wp_ld_ok0 hBox.hInv hb hm <| wp_ld_ok1 hBox.hInv hb hm <|
    head_wp_call rfl (hKb0 (w, s.ok0[a.toNat]'ha_ok0, s.ok1[a.toNat]'ha_ok1,
      s.ok0[b.toNat]'hb_ok0, s.ok1[b.toNat]'hb_ok1, ()) mJ _ X ?_)
  refine wp_ld_ok0 hBox.hInv ha hm <| wp_ld_ok1 hBox.hInv ha hm <|
    wp_ld_ok0 hBox.hInv hb hm <| wp_ld_ok1 hBox.hInv hb hm <|
    head_wp_call rfl (hKb1 (w, s.ok0[a.toNat]'ha_ok0, s.ok1[a.toNat]'ha_ok1,
      s.ok0[b.toNat]'hb_ok0, s.ok1[b.toNat]'hb_ok1, ()) mJ _ X ?_)
  have ⟨_, _, hkba⟩ := outDag_bv_info hBox.hInv ha hga
  have ⟨_, _, hkbb⟩ := outDag_bv_info hBox.hInv hb hgb; let m := mask64 w.toNat
  let k0 := kbAddK0 w.toNat (s.ok0[a.toNat]'ha_ok0)
    (s.ok1[a.toNat]'ha_ok1) (s.ok0[b.toNat]'hb_ok0) (s.ok1[b.toNat]'hb_ok1)
  let k1 := kbAddK1 w.toNat (s.ok0[a.toNat]'ha_ok0)
    (s.ok1[a.toNat]'ha_ok1) (s.ok0[b.toNat]'hb_ok0) (s.ok1[b.toNat]'hb_ok1)
  have hkb_ab : ∀ env, KnownBitsSound w.toNat k0 k1 (ea0.eval env + eb0.eval env) := fun env => by
    rw [← hcomm env]
    simp only [k0, k1, ok_getElem_eq_getD ha_ok0, ok_getElem_eq_getD ha_ok1,
      ok_getElem_eq_getD hb_ok0, ok_getElem_eq_getD hb_ok1]
    exact kb_add (hkba env) (hkbb env)
  clear hkba hkbb
  refine wp_or_vv <| wp_and_vv <| wp_jnz_eq_vv
    (fun hc => ret_const64_wp hConst hBox hm k1 fun env => kb_is_const hw64 (hkb_ab env) hc)
    (fun _ => ?_)
  refine wp_join0_eq (fun _ => ?_) (fun J1 hJ1 => ?_); rotate_left
  · refine wp_call_isConst hIsC hBox.hCfg hBox.hInv hm ha fun isca hisca =>
      wp_jnz_b (fun hta => ?_) (fun _ => head_wp_jump rfl rfl hJ1)
    refine wp_ld_ok1 hBox.hInv ha hm <| wp_and_vv <|
      wp_jnz_eq_vi (fun hz => head_wp_ret rfl ?_) (fun _ => head_wp_jump rfl rfl hJ1)
    have hcva := outDag_const_val hBox.hInv ha hw64 hga (hisca hta).2
    have hz' : (s.ok1.getD a.toNat 0#64 &&& m) = 0#64 := by rwa [← ok_getElem_eq_getD ha_ok1]
    exact hBox.hQ b s mJ hBox.hInv (OutDagExt.refl s) hm fun _ => ⟨hb, eb, hgb, fun env => by
      rw [← hcomm env, hcva env, hz']
      change eb.eval env = 0#w.toNat + eb.eval env; rw [BitVec.zero_add]⟩
  refine wp_join0_eq (fun _ => ?_) (fun J2 hJ2 => ?_); rotate_left
  · refine wp_call_isConst hIsC hBox.hCfg hBox.hInv hm hb fun iscb hiscb =>
      wp_jnz_b (fun htb => ?_) (fun _ => head_wp_jump rfl rfl hJ2)
    refine wp_ld_ok1 hBox.hInv hb hm <| wp_and_vv <|
      wp_jnz_eq_vi (fun hz => head_wp_ret rfl ?_) (fun _ => head_wp_jump rfl rfl hJ2)
    have hcvb := outDag_const_val hBox.hInv hb hw64 hgb (hiscb htb).2
    have hz' : (s.ok1.getD b.toNat 0#64 &&& m) = 0#64 := by rwa [← ok_getElem_eq_getD hb_ok1]
    exact hBox.hQ a s mJ hBox.hInv (OutDagExt.refl s) hm fun _ => ⟨ha, ea, hga, fun env => by
      rw [← hcomm env, hcvb env, hz']
      change ea.eval env = ea.eval env + 0#w.toNat; rw [rw_add_zero]⟩
  refine wp_join_state (ts := []) (fun _ : Unit => ())
    (fun _ mZ => mZ = mJ ∧ ∀ env, ea0.eval env + eb0.eval env = BitVec.allOnes w.toNat) ?_ ?_
  · intro _JZ _ mZ ⟨rfl, hall⟩
    exact ret_const64_wp hConst hBox hm m fun env => by
      rw [hall env, ofNat_mask64_eq_allOnes hw64]
  intro JZ hJZ
  refine wp_join0_eq (fun _ => ?_) (fun JN hJN => ?_); rotate_left
  · refine wp_ld_bb0 hBox.hInv ha hm <|
      wp_jnz_eq_vi (fun hop_a => ?_) (fun _ => head_wp_jump rfl rfl hJN)
    refine wp_ld_bb_off 2 hBox.hInv ha (by decide) hm <|
      wp_jnz_eq_vv (fun hc => head_wp_jump rfl rfl <| hJZ () mJ ⟨rfl, fun env => by
        rw [← hcomm env]
        exact opt_add_not_pair hBox.hInv ha hga hgb
          (ndW_eq_of_getElem hop_a) (ndW_eq_of_getElem hc) env⟩)
      (fun _ => head_wp_jump rfl rfl hJN)
  refine wp_join0_eq (fun _ => ?_) (fun J3 hJ3 => ?_); rotate_left
  · refine wp_ld_bb0 hBox.hInv hb hm <|
      wp_jnz_eq_vi (fun hop_b => ?_) (fun _ => head_wp_jump rfl rfl hJ3)
    refine wp_ld_bb_off 2 hBox.hInv hb (by decide) hm <|
      wp_jnz_eq_vv (fun hc => head_wp_jump rfl rfl <| hJZ () mJ ⟨rfl, fun env => by
        rw [← hcomm env, BitVec.add_comm]
        exact opt_add_not_pair hBox.hInv hb hgb hga
          (ndW_eq_of_getElem hop_b) (ndW_eq_of_getElem hc) env⟩)
      (fun _ => head_wp_jump rfl rfl hJ3)
  refine wp_join_state (ts := []) (fun _ : Unit => ())
    (fun _ mZ0 => mZ0 = mJ ∧ ∀ env, ea0.eval env + eb0.eval env = 0#w.toNat) ?_ ?_
  · intro _JZ0 _ mZ0 ⟨rfl, hzero⟩
    exact ret_const64_wp hConst hBox hm 0#64 fun env => by rw [hzero env]; rfl
  intro JZ0 hJZ0
  refine head_wp_call rfl (hIsNeg (cfg.stPtr, a, b, w, ()) mJ _ X
    ⟨cfg, s, ea, eb, R, rfl, hBox.hCfg, hBox.hInv, hm, ha, hb, hga, hgb, ?_⟩)
  intro r1 hr1
  refine wp_jnz_b
    (fun htr1 => head_wp_jump rfl rfl <| hJZ0 () mJ ⟨rfl, fun env => by
      rw [← hcomm env, (hr1 htr1).2 env, BitVec.add_comm,
        ← BitVec.sub_eq_add_neg, BitVec.sub_self]⟩)
    (fun _ => ?_)
  refine head_wp_call rfl (hIsNeg (cfg.stPtr, b, a, w, ()) mJ _ X
    ⟨cfg, s, eb, ea, R, rfl, hBox.hCfg, hBox.hInv, hm, hb, ha, hgb, hga, ?_⟩)
  intro r2 hr2
  refine wp_jnz_b
    (fun htr2 => head_wp_jump rfl rfl <| hJZ0 () mJ ⟨rfl, fun env => by
      rw [← hcomm env, (hr2 htr2).2 env, ← BitVec.sub_eq_add_neg, BitVec.sub_self]⟩)
    (fun _ => wp_and_iv ?_)
  refine wp_join0_eq (fun _ => ?_) (fun J5 hJ5 =>
    wp_add_dneg_outer hIsC hBox hw64 hm ha hb hga hgb hcomm hJ5)
  refine wp_join0_eq (fun _ => head_wp_jump rfl rfl <| hJ4 (k0, k1) mJ ⟨rfl, hkb_ab⟩)
    fun J6 hJ6 => wp_add_dneg_outer hIsC hBox hw64 hm hb ha hgb hga
      (fun env => by rw [BitVec.add_comm, hcomm env]) hJ6

/-! ## 3. WP Proof for `rw_opt_mul` -/

public theorem rw_opt_mul_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hPow2 : Γ.Has "rw_is_pow2" rwIsPow2Spec)
    (hCtz : Γ.Has "rw_ctz64" rwCtz64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec)
    (hNot : Γ.Has "rw_opt_not" rwOptNotSpec)
    (hAdd : Γ.Has "rw_opt_add" rwOptAddSpec) :
    ∀ xs m Q X, rwOptMulSpec xs m Q X → Func.wp Γ rw_opt_mul_body xs m Q X := by
  rintro ⟨stPtr, w, a0, b0, ⟨⟩⟩ mem Q X
    ⟨cfg, s, ea0, eb0, R, rfl, hCfg, hInv, hm, ha0, hb0, hga0, hgb0, hQ⟩
  dsimp only [Func.wp, rw_opt_mul_body]
  have hBox : OptBinCtx (· * ·) cfg s w ea0 eb0 R Q := ⟨hCfg, hInv, hQ⟩
  clear hCfg hInv hQ
  refine wp_join_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
    (fun p mJ => mJ = mem ∧ p.1.toNat < s.nn ∧ p.2.toNat < s.nn ∧
      ∃ ea eb : BVExpr w.toNat,
        s.ndMap.get? p.1.toNat = some (.bv w.toNat ea) ∧
        s.ndMap.get? p.2.toNat = some (.bv w.toNat eb) ∧
        ∀ env, ea.eval env * eb.eval env = ea0.eval env * eb0.eval env) ?_ ?_; rotate_left
  · intro J hJ
    exact wp_jnz_ugt_vv
      (fun _ => head_wp_jump rfl rfl <|
        hJ (b0, a0) mem ⟨rfl, hb0, ha0, eb0, ea0, hgb0, hga0, fun _ => BitVec.mul_comm _ _⟩)
      (fun _ => head_wp_jump rfl rfl <|
        hJ (a0, b0) mem ⟨rfl, ha0, hb0, ea0, eb0, hga0, hgb0, fun _ => rfl⟩)
  intro _J ⟨a, b⟩ mJ ⟨rfl, ha, hb, ea, eb, hga, hgb, hcomm⟩; dsimp only at ha hb hga hgb ⊢
  clear ha0 hb0 hga0 hgb0
  refine wp_ld_st (by decide) hm <| wp_ld_st (by decide) hm ?_
  refine wp_join_state (ts := [i32, i32, i64])
    (fun p : BitVec 32 × BitVec 32 × BitVec 64 => (p.1, p.2.1, p.2.2, ()))
    (fun p mF => mF = mJ ∧ p.1.toNat < s.nn ∧ p.2.1.toNat < s.nn ∧
      ∃ ea' eb' : BVExpr w.toNat,
        s.ndMap.get? p.1.toNat = some (.bv w.toNat ea') ∧
        s.ndMap.get? p.2.1.toNat = some (.bv w.toNat eb') ∧
        (∀ env, ea'.eval env * eb'.eval env = ea0.eval env * eb0.eval env) ∧
        (∀ env, KnownBitsSound w.toNat p.2.2 0#64 (ea0.eval env * eb0.eval env))) ?_ ?_
  · intro _JF ⟨af, bf, k0⟩ mF ⟨rfl, haf, hbf, eaf, ebf, hgaf, hgbf, hcf, hkbf⟩
    dsimp only at haf hbf hgaf hgbf hcf hkbf ⊢
    exact emit_bin_finish_wp hRaw hFin hBox hm 7#32 .mul k0 0#64
      (by decide) (by decide) haf hbf hgaf hgbf
      (mkBvBin_eq_some.mpr ⟨_, _, hgaf, hgbf, rfl⟩) hcf hkbf
  intro JF hJF
  refine wp_jnz_ule_vi (fun hw64 => ?_)
    (fun _ => head_wp_jump rfl rfl <|
      hJF (a, b, 0#64) mJ ⟨rfl, ha, hb, ea, eb, hga, hgb, hcomm, fun _ => kb_top _ _⟩)
  have hw64 : w.toNat ≤ 64 := hw64
  refine wp_call_mask64 hMask ?_
  let m := mask64 w.toNat
  refine wp_call_isConst hIsC hBox.hCfg hBox.hInv hm ha fun ac hac =>
    wp_call_isConst hIsC hBox.hCfg hBox.hInv hm hb fun bc hbc => ?_
  have ha_ok1 := (outDag_ok_bounds hBox.hInv ha).2
  have hb_ok1 := (outDag_ok_bounds hBox.hInv hb).2
  refine wp_join0_eq (fun _ => ?_) (fun J0 hJ0 => ?_); rotate_left
  · refine wp_jnz_b (fun hta => wp_jnz_b (fun htb => ?_)
      (fun _ => head_wp_jump rfl rfl hJ0)) (fun _ => head_wp_jump rfl rfl hJ0)
    refine wp_ld_ok1 hBox.hInv ha hm <| wp_and_vv <|
      wp_ld_ok1 hBox.hInv hb hm <| wp_and_vv <| wp_mul_vv <| wp_and_vv ?_
    have hcva := outDag_const_val hBox.hInv ha hw64 hga (hac hta).2
    have hcvb := outDag_const_val hBox.hInv hb hw64 hgb (hbc htb).2
    exact ret_const64_wp hConst hBox hm
      (((s.ok1[a.toNat]'ha_ok1 &&& m) * (s.ok1[b.toNat]'hb_ok1 &&& m)) &&& m) fun env => by
        rw [← hcomm env, hcva env, hcvb env, ofNat_and_mask64 hw64]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, toNat_and_mask64 hw64,
          m, ok_getElem_eq_getD ha_ok1, ok_getElem_eq_getD hb_ok1]
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw64), Nat.mul_mod]
        simp only [Nat.mod_mod]
  refine wp_join_state (ts := [i32, i32, Ty.bool])
    (fun p : BitVec 32 × BitVec 32 × Bool => (p.1, p.2.1, p.2.2, ()))
    (fun p m1 => m1 = mJ ∧ p.1.toNat < s.nn ∧ p.2.1.toNat < s.nn ∧
      ∃ ea1 eb1 : BVExpr w.toNat,
        s.ndMap.get? p.1.toNat = some (.bv w.toNat ea1) ∧
        s.ndMap.get? p.2.1.toNat = some (.bv w.toNat eb1) ∧
        (∀ env, ea1.eval env * eb1.eval env = ea0.eval env * eb0.eval env) ∧
        (p.2.2 = true →
          ((s.ok0.getD p.2.1.toNat 0#64 ||| s.ok1.getD p.2.1.toNat 0#64) &&& m) = m))
    ?_ ?_; rotate_left
  · intro J1 hJ1
    exact wp_jnz_b
      (fun hta => head_wp_jump rfl rfl <| hJ1 (b, a, true) mJ ⟨rfl, hb, ha, eb, ea, hgb, hga,
        fun env => by rw [BitVec.mul_comm, hcomm env], fun _ => (hac hta).2⟩)
      (fun _ => head_wp_jump rfl rfl <| hJ1 (a, b, bc) mJ ⟨rfl, ha, hb, ea, eb, hga, hgb, hcomm,
        fun htb => (hbc htb).2⟩)
  intro _J1 ⟨a1, b1, bc1⟩ m1 ⟨rfl, ha1, hb1, ea1, eb1, hga1, hgb1, hcomm1, hbc1⟩
  dsimp only at ha1 hb1 hga1 hgb1 hcomm1 hbc1 ⊢
  clear ha_ok1 hb_ok1
  have ha1_ok0 := (outDag_ok_bounds hBox.hInv ha1).1
  have ⟨hb1_ok0, hb1_ok1⟩ := outDag_ok_bounds hBox.hInv hb1
  refine wp_join0_eq (fun _ => ?_) (fun J2 hJ2 => ?_)
  · refine wp_ld_ok0 hBox.hInv ha1 hm <| wp_not_v <| wp_and_vv <|
      wp_call_ctz64 hCtz <|
      wp_ld_ok0 hBox.hInv hb1 hm <| wp_not_v <| wp_and_vv <|
      wp_call_ctz64 hCtz <| wp_add_vv ?_
    dsimp only
    let tza := ctz64 (~~~(s.ok0[a1.toNat]'ha1_ok0) &&& m)
    let tzb := ctz64 (~~~(s.ok0[b1.toNat]'hb1_ok0) &&& m)
    have htza_le : tza ≤ 64 := ctz64_le64 _
    have htzb_le : tzb ≤ 64 := ctz64_le64 _
    have hsum32 : (BitVec.ofNat 32 tza + BitVec.ofNat 32 tzb).toNat = tza + tzb := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt htza_le (by decide)),
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt htzb_le (by decide)),
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add htza_le htzb_le) (by decide))]
    refine wp_join_state (ts := [i32]) (fun tz : BitVec 32 => (tz, ()))
      (fun tz m3 => m3 = m1 ∧ tz.toNat = min (tza + tzb) w.toNat) ?_ ?_; rotate_left
    · intro J3 hJ3
      refine wp_jnz_ugt_vv
        (fun hgt => head_wp_jump rfl rfl <| hJ3 w m1
          ⟨rfl, (Nat.min_eq_right (Nat.le_of_lt (hsum32 ▸ hgt))).symm⟩)
        (fun hle => head_wp_jump rfl rfl <| hJ3 (BitVec.ofNat 32 tza + BitVec.ofNat 32 tzb) m1
          ⟨rfl, by rw [hsum32, Nat.min_eq_left (hsum32 ▸ hle)]⟩)
    intro _J3 tz m3 ⟨rfl, htz⟩
    refine wp_join_state (ts := [i64]) (fun k0 : BitVec 64 => (k0, ()))
      (fun k0 m4 => m4 = m3 ∧
        ∀ env, KnownBitsSound w.toNat k0 0#64 (ea0.eval env * eb0.eval env)) ?_ ?_
    · intro _J4 k0 m4 ⟨rfl, hk0⟩
      exact head_wp_jump rfl rfl <|
        hJF (a1, b1, k0) m4 ⟨rfl, ha1, hb1, ea1, eb1, hga1, hgb1, hcomm1, hk0⟩
    intro J4 hJ4
    refine wp_jnz_ugt_vi (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl <| hJ4 0#64 m3 ⟨rfl, fun _ => kb_top _ _⟩)
    refine wp_call_mask64 hMask <| head_wp_jump rfl rfl <| hJ4 (mask64 tz.toNat) m3
      ⟨rfl, fun env => ?_⟩
    have ⟨_, _, hkba1⟩ := outDag_bv_info hBox.hInv ha1 hga1
    have ⟨_, _, hkbb1⟩ := outDag_bv_info hBox.hInv hb1 hgb1
    rw [← hcomm1 env, htz]
    simp only [tza, tzb, m, ok_getElem_eq_getD ha1_ok0, ok_getElem_eq_getD hb1_ok0]
    exact kb_mul_tz hw64 (hkba1 env) (hkbb1 env)
  · refine wp_jnz_b (fun htb1 => ?_) (fun _ => head_wp_jump rfl rfl hJ2)
    refine wp_ld_ok1 hBox.hInv hb1 hm <| wp_and_vv ?_
    dsimp only
    have hcvb1 := outDag_const_val hBox.hInv hb1 hw64 hgb1 (hbc1 htb1)
    let cb := s.ok1[b1.toNat]'hb1_ok1 &&& m
    have hcb_gd : cb = s.ok1.getD b1.toNat 0#64 &&& m := by
      simp only [cb, ok_getElem_eq_getD hb1_ok1]
    refine wp_jnz_eq_vi
      (fun hz => ret_const64_wp hConst hBox hm 0#64 fun env => by
        rw [← hcomm1 env, hcvb1 env, ← hcb_gd]; dsimp only [cb]; rw [hz]; exact rw_mul_zero _)
      (fun _ => wp_jnz_eq_vi
        (fun h1 => head_wp_ret rfl <| hBox.hQ a1 s m1 hBox.hInv (OutDagExt.refl s) hm fun _ =>
          ⟨ha1, ea1, hga1, fun env => by
            rw [← hcomm1 env, hcvb1 env, ← hcb_gd]; dsimp only [cb]; rw [h1]
            change ea1.eval env = ea1.eval env * 1#w.toNat; exact (rw_mul_one _).symm⟩)
        (fun _ => ?_))
    refine wp_join0_eq (fun _ => ?_) fun JP hJP =>
      wp_mul_allOnes_branch hNot hConst hAdd hBox hw64 hm ha1 hga1 hcomm1
        (fun env => by rw [hcvb1 env, ← hcb_gd]) hJP
    refine wp_join0_eq (fun _ => head_wp_jump rfl rfl hJ2) fun JP2 hJP2 =>
      wp_mul_pow2_branch hMask hPow2 hCtz hRaw hConst hFin hBox hm ha1 hga1 hcomm1
        (fun env => by rw [hcvb1 env, ← hcb_gd]) hJP2

/-! ## 4. WP Proof for `rw_opt_divmod` -/

public theorem rw_opt_divmod_wp (Γ : Env)
    (hMask : Γ.Has "rw_mask64" rwMask64Spec)
    (hIsC : Γ.Has "rw_is_const" rwIsConstSpec)
    (hPow2 : Γ.Has "rw_is_pow2" rwIsPow2Spec)
    (hCtz : Γ.Has "rw_ctz64" rwCtz64Spec)
    (hRaw : Γ.Has "rw_emit_raw" rwEmitRawSpec)
    (hConst : Γ.Has "rw_emit_const64" rwEmitConst64Spec)
    (hFin : Γ.Has "rw_finish_bv" rwFinishBvSpec) :
    ∀ xs m Q X, rwOptDivmodSpec xs m Q X → Func.wp Γ rw_opt_divmod_body xs m Q X := by
  rintro ⟨stPtr, op, w, a, b, ⟨⟩⟩ mem Q X
    ⟨cfg, s, ea, eb, R, rfl, hCfg, hInv, hm, hop, ha, hb, hga, hgb, hQ⟩
  dsimp only [Func.wp, rw_opt_divmod_body]
  let evalOp : ∀ {n : Nat}, BitVec n → BitVec n → BitVec n :=
    if op.toNat = opUdiv then (· / ·) else (· % ·)
  have hBox : OptBinCtx evalOp cfg s w ea eb R Q :=
    ⟨hCfg, hInv, fun res s' m' hi he hm' hr => hQ res s' m' hi he hm' (by
      intro hne; obtain ⟨hlt, e', hgr, hev⟩ := hr hne
      refine ⟨hlt, e', hgr, fun env => ?_⟩
      by_cases hu : op.toNat = opUdiv <;> simpa only [evalOp, hu, ↓reduceIte] using hev env)⟩
  have ha_ok1 := (outDag_ok_bounds hInv ha).2
  have hb_ok1 := (outDag_ok_bounds hInv hb).2
  clear hCfg hInv hQ
  refine wp_ld_st (by decide) hm ?_
  refine wp_join0_eq (fun _ => ?_) (fun JF hJF => ?_)
  · have ⟨hta, hwa, _⟩ := outDag_bv_info hBox.hInv ha hga
    have ⟨htb, hwb, _⟩ := outDag_bv_info hBox.hInv hb hgb
    have hlo : opAnd ≤ op.toNat := by rcases hop with h | h <;> rw [h] <;> decide
    have hhi : op.toNat ≤ opUmod := by rcases hop with h | h <;> rw [h] <;> decide
    have hwf := nodeArgsOk_bvBin (inBs := cfg.inBs) (nc := s.nc) hlo hhi ha hb hta htb hwa hwb
    let bop := opToBvBin op.toNat
    have hdec : decodeNode cfg.vars s.cwMap s.ndMap op.toNat w.toNat a.toNat b.toNat 0 =
        some (.bv w.toNat (.bin ea bop eb)) := by
      rw [decodeNode_bvBin _ _ _ hlo hhi]; exact mkBvBin_eq_some.mpr ⟨_, _, hga, hgb, rfl⟩
    refine head_wp_call_ret rfl rfl (hRaw (cfg.stPtr, op, w, a, b, 0#32, ()) mem _ X
      ⟨cfg, s, .bv w.toNat (.bin ea bop eb), R, rfl, hBox.hCfg, hBox.hInv, hm, hwf, hdec, ?_⟩)
    intro res s' m' hInv' hExt' hm' hres
    refine hBox.hQ res s' m' hInv' hExt' hm' fun hne => ?_
    obtain ⟨hlt, hget⟩ := hres hne
    refine ⟨hlt, .bin ea bop eb, hget, fun env => ?_⟩
    rcases hop with h | h <;> (dsimp only [bop, evalOp]; rw [h]; rfl)
  refine wp_jnz_ule_vi (fun hw64 => ?_) (fun _ => head_wp_jump rfl rfl hJF)
  refine wp_call_mask64 hMask ?_
  let m := mask64 w.toNat
  refine wp_call_isConst hIsC hBox.hCfg hBox.hInv hm ha fun ac hac =>
    wp_call_isConst hIsC hBox.hCfg hBox.hInv hm hb fun bc hbc => ?_
  refine wp_join0_eq (fun _ => ?_) (fun J0 hJ0 => ?_); rotate_left
  · refine wp_jnz_b (fun hta => wp_jnz_b (fun htb => ?_)
      (fun _ => head_wp_jump rfl rfl hJ0)) (fun _ => head_wp_jump rfl rfl hJ0)
    refine wp_ld_ok1 hBox.hInv ha hm <| wp_and_vv <|
      wp_ld_ok1 hBox.hInv hb hm <| wp_and_vv ?_
    dsimp only
    have hcva := outDag_const_val hBox.hInv ha hw64 hga (hac hta).2
    have hcvb := outDag_const_val hBox.hInv hb hw64 hgb (hbc htb).2
    refine wp_jnz_eq_vi (fun hop8 => ?_) (fun hopne8 => ?_)
    · have hu : op.toNat = opUdiv := by rw [hop8]; rfl
      refine wp_join_state (ts := [i64]) (fun rv : BitVec 64 => (rv, ()))
        (fun rv mC => mC = mem ∧
          ∀ env, evalOp (ea.eval env) (eb.eval env) = BitVec.ofNat w.toNat rv.toNat)
        (fun _ rv _ ⟨rfl, hev⟩ => ret_const64_wp hConst hBox hm rv hev) fun JC hJC => ?_
      have hev_div := bv_ofNat_udiv_mask64 hw64 (s.ok1[a.toNat]'ha_ok1) (s.ok1[b.toNat]'hb_ok1)
      refine wp_jnz_eq_vi
        (fun hbz => head_wp_jump rfl rfl <| hJC 0#64 mem ⟨rfl, fun env => by
          have hbz : (s.ok1[b.toNat]'hb_ok1 &&& mask64 w.toNat) = 0#64 := hbz
          simp only [evalOp, hu, ↓reduceIte, hcva env, hcvb env,
            ← ok_getElem_eq_getD ha_ok1, ← ok_getElem_eq_getD hb_ok1]
          rw [hev_div]; simp only [hbz, ↓reduceIte]⟩)
        (fun hbnz => wp_udiv_vv hbnz <| head_wp_jump rfl rfl <|
          hJC ((s.ok1[a.toNat]'ha_ok1 &&& m) / (s.ok1[b.toNat]'hb_ok1 &&& m)) mem
          ⟨rfl, fun env => by
            have hbnz : (s.ok1[b.toNat]'hb_ok1 &&& mask64 w.toNat) ≠ 0#64 := hbnz
            simp only [evalOp, hu, ↓reduceIte, hcva env, hcvb env,
              ← ok_getElem_eq_getD ha_ok1, ← ok_getElem_eq_getD hb_ok1]
            rw [hev_div]; simp only [hbnz, ↓reduceIte]; rfl⟩)
    · have hnu : op.toNat ≠ opUdiv := fun h => hopne8 (BitVec.eq_of_toNat_eq h)
      refine wp_join_state (ts := [i64]) (fun rv : BitVec 64 => (rv, ()))
        (fun rv mC => mC = mem ∧
          ∀ env, evalOp (ea.eval env) (eb.eval env) = BitVec.ofNat w.toNat rv.toNat)
        (fun _ rv _ ⟨rfl, hev⟩ => ret_const64_wp hConst hBox hm rv hev) fun JC hJC => ?_
      have hev_mod := bv_ofNat_umod_mask64 hw64 (s.ok1[a.toNat]'ha_ok1) (s.ok1[b.toNat]'hb_ok1)
      refine wp_jnz_eq_vi
        (fun hbz => head_wp_jump rfl rfl <| hJC (s.ok1[a.toNat]'ha_ok1 &&& m) mem
          ⟨rfl, fun env => by
            have hbz : (s.ok1[b.toNat]'hb_ok1 &&& mask64 w.toNat) = 0#64 := hbz
            simp only [evalOp, hnu, ↓reduceIte, hcva env, hcvb env,
              ← ok_getElem_eq_getD ha_ok1, ← ok_getElem_eq_getD hb_ok1]
            rw [hev_mod]; simp only [hbz, ↓reduceIte]; rfl⟩)
        (fun hbnz => wp_urem_vv hbnz <| head_wp_jump rfl rfl <|
          hJC ((s.ok1[a.toNat]'ha_ok1 &&& m) % (s.ok1[b.toNat]'hb_ok1 &&& m)) mem
          ⟨rfl, fun env => by
            have hbnz : (s.ok1[b.toNat]'hb_ok1 &&& mask64 w.toNat) ≠ 0#64 := hbnz
            simp only [evalOp, hnu, ↓reduceIte, hcva env, hcvb env,
              ← ok_getElem_eq_getD ha_ok1, ← ok_getElem_eq_getD hb_ok1]
            rw [hev_mod]; simp only [hbnz, ↓reduceIte]; rfl⟩)
  refine wp_join0_eq (fun _ => ?_) (fun J1 hJ1 => ?_); rotate_left
  · refine wp_jnz_b (fun hta => ?_) (fun _ => head_wp_jump rfl rfl hJ1)
    refine wp_ld_ok1 hBox.hInv ha hm <| wp_and_vv <|
      wp_jnz_eq_vi (fun hz => ?_) (fun _ => head_wp_jump rfl rfl hJ1)
    have hcva := outDag_const_val hBox.hInv ha hw64 hga (hac hta).2
    have hz' : (s.ok1.getD a.toNat 0#64 &&& mask64 w.toNat) = 0#64 := by
      rwa [← ok_getElem_eq_getD ha_ok1]
    exact ret_const64_wp hConst hBox hm 0#64 fun env => by
      by_cases hu : op.toNat = opUdiv <;> simp only [evalOp, hu, ↓reduceIte, hcva env, hz']
      · change 0#w.toNat / eb.eval env = 0#w.toNat; exact rw_zero_udiv _
      · change 0#w.toNat % eb.eval env = 0#w.toNat; exact rw_zero_umod _
  refine wp_join0_eq (fun _ => ?_) (fun J2 hJ2 => ?_); rotate_left
  · refine wp_jnz_eq_vi (fun hop9 => wp_jnz_eq_vv (fun hab => ?_)
      (fun _ => head_wp_jump rfl rfl hJ2)) (fun _ => head_wp_jump rfl rfl hJ2)
    have hnu : op.toNat ≠ opUdiv := by rw [hop9]; decide
    subst hab; rw [hga] at hgb; cases hgb
    exact ret_const64_wp hConst hBox hm 0#64 fun env => by
      simp only [evalOp, hnu, ↓reduceIte]
      change ea.eval env % ea.eval env = 0#w.toNat; exact rw_umod_self _
  refine wp_join0_eq (fun _ => head_wp_jump rfl rfl hJF) fun J3 hJ3 => ?_
  refine wp_jnz_b (fun htb => ?_) (fun _ => head_wp_jump rfl rfl hJ3)
  refine wp_ld_ok1 hBox.hInv hb hm <| wp_and_vv ?_
  dsimp only
  have hcvb := outDag_const_val hBox.hInv hb hw64 hgb (hbc htb).2
  let cb := s.ok1[b.toNat]'hb_ok1 &&& m
  have hcb_gd : cb = s.ok1.getD b.toNat 0#64 &&& mask64 w.toNat := by
    simp only [cb, m, ok_getElem_eq_getD hb_ok1]
  refine wp_jnz_eq_vi (fun hz => ?_) (fun _ => ?_)
  · refine wp_join_state (ts := [i32]) (fun res : BitVec 32 => (res, ()))
      (fun res mR => Q (res, ()) mR) (fun _ _ _ hQR => head_wp_ret rfl hQR) fun JR hJR => ?_
    refine wp_jnz_eq_vi (fun hop8 => ?_) (fun hopne8 => ?_)
    · have hu : op.toNat = opUdiv := by rw [hop8]; rfl
      refine head_wp_call rfl (hConst (cfg.stPtr, w, 0#64, ()) mem _ X
        ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩)
      intro res s' m' hInv' hExt' hm' hres
      refine head_wp_jump rfl rfl <| hJR res m' (hBox.hQ res s' m' hInv' hExt' hm' fun hne => ?_)
      obtain ⟨_, hlt, e', hgr, he'⟩ := hres hne
      refine ⟨hlt, e', hgr, fun env => ?_⟩
      rw [he' env]; simp only [evalOp, hu, ↓reduceIte, hcvb env, ← hcb_gd]
      dsimp only [cb]; rw [hz]
      change 0#w.toNat = ea.eval env / 0#w.toNat; exact (rw_udiv_zero _).symm
    · have hnu : op.toNat ≠ opUdiv := fun h => hopne8 (BitVec.eq_of_toNat_eq h)
      exact head_wp_jump rfl rfl <| hJR a mem (hBox.hQ a s mem hBox.hInv (OutDagExt.refl s) hm
        fun _ => ⟨ha, ea, hga, fun env => by
          simp only [evalOp, hnu, ↓reduceIte, hcvb env, ← hcb_gd]
          dsimp only [cb]; rw [hz]
          change ea.eval env = ea.eval env % 0#w.toNat; exact (rw_umod_zero _).symm⟩)
  refine wp_jnz_eq_vi (fun h1 => ?_) (fun _ => ?_)
  · refine wp_join_state (ts := [i32]) (fun res : BitVec 32 => (res, ()))
      (fun res mR => Q (res, ()) mR) (fun _ _ _ hQR => head_wp_ret rfl hQR) fun JR hJR => ?_
    refine wp_jnz_eq_vi (fun hop8 => ?_) (fun hopne8 => ?_)
    · have hu : op.toNat = opUdiv := by rw [hop8]; rfl
      exact head_wp_jump rfl rfl <| hJR a mem (hBox.hQ a s mem hBox.hInv (OutDagExt.refl s) hm
        fun _ => ⟨ha, ea, hga, fun env => by
          simp only [evalOp, hu, ↓reduceIte, hcvb env, ← hcb_gd]
          dsimp only [cb]; rw [h1]
          change ea.eval env = ea.eval env / 1#w.toNat; exact (rw_udiv_one _).symm⟩)
    · have hnu : op.toNat ≠ opUdiv := fun h => hopne8 (BitVec.eq_of_toNat_eq h)
      refine head_wp_call rfl (hConst (cfg.stPtr, w, 0#64, ()) mem _ X
        ⟨cfg, s, R, rfl, hBox.hCfg, hBox.hInv, hm, ?_⟩)
      intro res s' m' hInv' hExt' hm' hres
      refine head_wp_jump rfl rfl <| hJR res m' (hBox.hQ res s' m' hInv' hExt' hm' fun hne => ?_)
      obtain ⟨_, hlt, e', hgr, he'⟩ := hres hne
      refine ⟨hlt, e', hgr, fun env => ?_⟩
      rw [he' env]; simp only [evalOp, hnu, ↓reduceIte, hcvb env, ← hcb_gd]
      dsimp only [cb]; rw [h1]
      change 0#w.toNat = ea.eval env % 1#w.toNat; exact (rw_umod_one _).symm
  refine wp_join0_eq (fun _ => head_wp_jump rfl rfl hJ3) fun JP hJP => ?_
  exact wp_divmod_pow2_branch hMask hPow2 hCtz hRaw hConst hFin hBox hm
    (fun x y => by by_cases hu : op.toNat = opUdiv <;> simp only [evalOp, hu, ↓reduceIte])
    ha hga (fun env => by rw [hcvb env, ← hcb_gd]) hJP

end LeanQbe.T.Examples.Bitblast.Rewrite
