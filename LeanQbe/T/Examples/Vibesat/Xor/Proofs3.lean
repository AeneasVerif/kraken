/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Xor.ProofsCert
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules

/-!
# `Vibesat.Xor.Proofs3`: WP Proofs for `vxg2_verify_and_apply`, `vxg2_gauss_bytes`
& `ModuleOk vxg2HostEnv vxg2HostMod`

Direct `FC.Head` WP verification (`<= std3`) completing all 15 C0 functions of
`vxg2HostMod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Xor

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.Wasm FC.Head
open LeanQbe.T.Examples.Vibesat.Common
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Vibesat.Ref

/-! ## 0. Pure Bounds, Spatial Focus & `FC.Head` Micro-Kit -/

private theorem p3_lt64 {a b : Nat} (ha : a ≤ b) (hb : b < 2 ^ 64) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt ha hb
private theorem p3_add1_64 {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := bv64_add_x a 1#64 h
private theorem p3_sub_lt {n i : Nat} (hlt : i < n) : n - (i + 1) < n - i :=
  Nat.sub_lt_sub_left hlt (Nat.lt_succ_self i)

private theorem p3_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]

private theorem sep_pull_r {A B C : Mem 64 → Prop} : (A ⋆ B) ⋆ C = B ⋆ (A ⋆ C) := by
  rw [sep_comm A B, sep_assoc]

private theorem sep_cert_front {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) :
    (B ⋆ (A ⋆ C ⋆ D)) m :=
  congrArg (B ⋆ ·) (sep_assoc A C D).symm ▸ sep_pull_r (A := A) (B := B) ▸
    sep_assoc (A ⋆ B) C D ▸ h

private theorem sep_cnf_front {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) :
    (A ⋆ (B ⋆ C ⋆ D)) m :=
  congrArg (A ⋆ ·) (sep_assoc B C D).symm ▸ sep_assoc A B _ ▸ sep_assoc (A ⋆ B) C D ▸ h

private theorem sep_cert_ws {A B C D : Mem 64 → Prop} : (A ⋆ B ⋆ C ⋆ D) = (B ⋆ C ⋆ (A ⋆ D)) := by
  rw [sep_assoc A B C, sep_pull_r (A := A) (B := B ⋆ C)]

section V3Kit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
variable {w : BitVec 64} {s0 s1 s2 s3 s4 s5 s6 : List (BitVec 32)} {P R T : Mem 64 → Prop}

private theorem ws_pull0 :
    Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ T =
      array (t := i32) w s0 ⋆ (array (t := i32) (w + 65536#64) s1 ⋆
        (array (t := i32) (w + 131072#64) s2 ⋆ (array (t := i32) (w + 196608#64) s3 ⋆
          (array (t := i32) (w + 262144#64) s4 ⋆ (array (t := i32) (w + 327680#64) s5 ⋆
            (array (t := i32) (w + 393216#64) s6 ⋆ T)))))) := by
  dsimp only [Vxg2WorkSlices, WasmCnfWorkSlices]; simp only [sep_assoc]

private theorem ws_pull1 :
    Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ T =
      array (t := i32) (w + 65536#64) s1 ⋆ (array (t := i32) w s0 ⋆
        (array (t := i32) (w + 131072#64) s2 ⋆ (array (t := i32) (w + 196608#64) s3 ⋆
          (array (t := i32) (w + 262144#64) s4 ⋆ (array (t := i32) (w + 327680#64) s5 ⋆
            (array (t := i32) (w + 393216#64) s6 ⋆ T)))))) := by
  rw [ws_pull0, ← sep_assoc, sep_comm (array (t := i32) w s0), sep_assoc]

private theorem ws_pull2 :
    Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ T =
      array (t := i32) (w + 131072#64) s2 ⋆
        ((((array (t := i32) w s0 ⋆ array (t := i32) (w + 65536#64) s1) ⋆
          array (t := i32) (w + 196608#64) s3) ⋆ array (t := i32) (w + 262144#64) s4) ⋆
          array (t := i32) (w + 327680#64) s5 ⋆ array (t := i32) (w + 393216#64) s6 ⋆ T) := by
  dsimp only [Vxg2WorkSlices, WasmCnfWorkSlices]
  rw [sep_pull_r (B := array (t := i32) (w + 131072#64) s2),
    sep_assoc (array (t := i32) (w + 131072#64) s2),
    sep_assoc (array (t := i32) (w + 131072#64) s2),
    sep_assoc (array (t := i32) (w + 131072#64) s2),
    sep_assoc (array (t := i32) (w + 131072#64) s2)]

private theorem ws_pull4 :
    Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ T =
      array (t := i32) (w + 262144#64) s4 ⋆
        (((array (t := i32) w s0 ⋆ array (t := i32) (w + 65536#64) s1 ⋆
          array (t := i32) (w + 131072#64) s2 ⋆ array (t := i32) (w + 196608#64) s3) ⋆
          array (t := i32) (w + 327680#64) s5) ⋆ array (t := i32) (w + 393216#64) s6 ⋆ T) := by
  dsimp only [Vxg2WorkSlices, WasmCnfWorkSlices]
  rw [sep_pull_r (B := array (t := i32) (w + 262144#64) s4),
    sep_assoc (array (t := i32) (w + 262144#64) s4),
    sep_assoc (array (t := i32) (w + 262144#64) s4)]

private theorem ws_pull6 :
    Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ T =
      array (t := i32) (w + 393216#64) s6 ⋆
        ((array (t := i32) w s0 ⋆ array (t := i32) (w + 65536#64) s1 ⋆
          array (t := i32) (w + 131072#64) s2 ⋆ array (t := i32) (w + 196608#64) s3 ⋆
          array (t := i32) (w + 262144#64) s4 ⋆ array (t := i32) (w + 327680#64) s5) ⋆ T) := by
  dsimp only [Vxg2WorkSlices, WasmCnfWorkSlices]; exact sep_pull_r

private theorem ws_pull06 :
    Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ T =
      array (t := i32) w s0 ⋆ array (t := i32) (w + 393216#64) s6 ⋆
        (array (t := i32) (w + 65536#64) s1 ⋆ (array (t := i32) (w + 131072#64) s2 ⋆
          (array (t := i32) (w + 196608#64) s3 ⋆ (array (t := i32) (w + 262144#64) s4 ⋆
            (array (t := i32) (w + 327680#64) s5 ⋆ T))))) := by
  rw [ws_pull6]
  have h0 : ((array (t := i32) w s0 ⋆ array (t := i32) (w + 65536#64) s1 ⋆
      array (t := i32) (w + 131072#64) s2 ⋆ array (t := i32) (w + 196608#64) s3 ⋆
      array (t := i32) (w + 262144#64) s4 ⋆ array (t := i32) (w + 327680#64) s5) ⋆ T) =
      array (t := i32) w s0 ⋆ (array (t := i32) (w + 65536#64) s1 ⋆
        (array (t := i32) (w + 131072#64) s2 ⋆ (array (t := i32) (w + 196608#64) s3 ⋆
          (array (t := i32) (w + 262144#64) s4 ⋆ (array (t := i32) (w + 327680#64) s5 ⋆ T))))) := by
    simp only [sep_assoc]
  rw [h0, ← sep_assoc, sep_comm (array (t := i32) (w + 393216#64) s6)]

private theorem sep_pull_copy {C B : Mem 64 → Prop} :
    (C ⋆ B ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) =
      (array (t := i32) w s0 ⋆ C ⋆
        (array (t := i32) (w + 65536#64) s1 ⋆ (array (t := i32) (w + 131072#64) s2 ⋆
          (array (t := i32) (w + 196608#64) s3 ⋆ (array (t := i32) (w + 262144#64) s4 ⋆
            (array (t := i32) (w + 327680#64) s5 ⋆ (array (t := i32) (w + 393216#64) s6 ⋆
              (B ⋆ R)))))))) := by
  rw [sep_assoc (C ⋆ B), sep_assoc C B, ← sep_assoc B (Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6) R,
    sep_comm B (Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6),
    sep_assoc (Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6) B R, ws_pull0,
    ← sep_assoc C (array (t := i32) w s0), sep_comm C (array (t := i32) w s0)]

private theorem sep_pull_bcp {C B : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ B ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m) :
    ∃ Rbcp, (C ⋆ array (t := i32) (w + 131072#64) s2 ⋆ Rbcp) m := by
  have h1 := ws_pull2 (T := (C ⋆ B) ⋆ R) ▸ sep_pull_r ▸ h
  rw [sep_comm _ ((C ⋆ B) ⋆ R), sep_assoc (C ⋆ B), sep_assoc C B,
    ← sep_assoc (array (t := i32) (w + 131072#64) s2) C,
    sep_comm (array (t := i32) (w + 131072#64) s2) C] at h1
  exact ⟨_, h1⟩

private theorem p3_ptr_off {base c off : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hc : c * 4#64 = off) (hk : wp Γ Q X (k (base + off, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.imm c, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl (hc ▸ hk)

private theorem p3_ld {base : BitVec 64} {idx : Arg Val i64} {xs : List (BitVec 32)} {n : Nat}
    {k : Val i32 → Expr Val Cont rs} (hn : idx.val.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (p3_addr4 hn) hlt hm hk

private theorem p3_st {base : BitVec 64} {idx : Arg Val i64} {v : Arg Val i32} {val : BitVec 32}
    {xs : List (BitVec 32)} {n : Nat} {k : Expr Val Cont rs} (hv : v.val = val)
    (hn : idx.val.toNat = n) (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (p3_addr4 hn) hlt hm fun m' hm' => hk m' (hv ▸ hm')

private theorem p3_ld_ws1 {idx : Arg Val i64} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.val.toNat = n) (hlt : n < s1.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m) (hk : wp Γ Q X (k (s1[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 65536#64), .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  p3_ld hn hlt (ws_pull1 ▸ sep_pull_r ▸ hm) hk

private theorem p3_ld_ws2 {idx : Arg Val i64} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.val.toNat = n) (hlt : n < s2.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m) (hk : wp Γ Q X (k (s2[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 131072#64), .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  p3_ld hn hlt (ws_pull2 ▸ sep_pull_r ▸ hm) hk

private theorem p3_st_ws2 {idx : Arg Val i64} {v : Arg Val i32} {val : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} (hv : v.val = val) (hn : idx.val.toNat = n) (hlt : n < s2.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hk : ∀ m', (P ⋆ Vxg2WorkSlices w s0 s1 (s2.set n val) s3 s4 s5 s6 ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 131072#64), .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  p3_st hv hn hlt (ws_pull2 ▸ sep_pull_r ▸ hm) fun m' hm' =>
    hk m' (sep_pull_r.symm ▸ ws_pull2.symm ▸ hm')

private theorem p3_st_ws6 {idx : Arg Val i64} {v : Arg Val i32} {val : BitVec 32} {n : Nat}
    {k : Expr Val Cont rs} (hv : v.val = val) (hn : idx.val.toNat = n) (hlt : n < s6.length)
    (hm : (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 s6 ⋆ R) m)
    (hk : ∀ m', (P ⋆ Vxg2WorkSlices w s0 s1 s2 s3 s4 s5 (s6.set n val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (w + 393216#64), .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  p3_st hv hn hlt (ws_pull6 ▸ sep_pull_r ▸ hm) fun m' hm' =>
    hk m' (sep_pull_r.symm ▸ ws_pull6.symm ▸ hm')

private theorem p3_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem p3_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem p3_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem p3_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem p3_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont rs} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem p3_st_dispatch {st : BitVec 64} {k : Expr Val Cont [i64]} {Q : Post [i64]}
    (hst : st = 0#64 ∨ st = 1#64 ∨ st = 2#64) (hret1 : Q (1#64, ()) m)
    (hret20 : st = 2#64 → Q (20#64, ()) m) (hok : st = 1#64 → wp Γ Q X k m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var st, .imm 0#64, ())) fun p1 =>
      .jnz (.var p1.1) (.ret (.imm 1#64, ()))
        (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var st, .imm 2#64, ())) fun p2 =>
          .jnz (.var p2.1) (.ret (.imm 20#64, ())) k)) m :=
  p3_jnz_eq rfl rfl (fun _ => head_wp_ret rfl hret1) fun hne0 =>
    p3_jnz_eq rfl rfl (fun h2 => head_wp_ret rfl (hret20 h2)) fun hne2 =>
      hok (hst.elim (fun h => absurd h hne0) fun h => h.elim id (fun h => absurd h hne2))

end V3Kit

/-! ## 1. Pure Helpers for `vxg2_verify_and_apply` -/

private theorem v3_rem_fit {cwords cpos : BitVec 64} {len need : Nat}
    (hcw : cwords.toNat = len) (hcposLt : cpos.toNat < len)
    (h : need ≤ (cwords - cpos).toNat) : cpos.toNat + need ≤ len := by
  rw [bv64_sub_x cwords cpos (hcw.symm ▸ Nat.le_of_lt hcposLt), hcw] at h
  exact Nat.add_comm need cpos.toNat ▸ Nat.add_le_of_le_sub (Nat.le_of_lt hcposLt) h

private theorem v3_base_need {k32 : BitVec 32} (hk1 : 1 ≤ k32.toNat) (hk6 : k32.toNat ≤ 6) :
    (3#64 + k32.setWidth 64 + (1#64 <<< (((k32 - 1#32).setWidth 64).toNat % 64))).toNat =
      3 + k32.toNat + 2 ^ (k32.toNat - 1) := by
  have hksub : (k32 - 1#32).toNat = k32.toNat - 1 := BitVec.toNat_sub_of_le hk1
  have hshAmt : ((k32 - 1#32).setWidth 64).toNat % 64 = k32.toNat - 1 := by
    rw [bv_setWidth64_toNat, hksub,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hk6 (by decide)))]
  have h2pLe : 2 ^ (k32.toNat - 1) ≤ 32 :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hk6 1)
  have h1sh : (1#64 <<< (k32.toNat - 1)).toNat = 2 ^ (k32.toNat - 1) := by
    rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2pLe (by decide))]
  have h3k : (3#64 + k32.setWidth 64).toNat = 3 + k32.toNat := by
    rw [bv64_add_x _ _ (by
      rw [bv_setWidth64_toNat]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hk6 3) (by decide)), bv_setWidth64_toNat]; rfl
  rw [hshAmt, bv64_add_x _ _ (by
    rw [h3k, h1sh]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left hk6 3) h2pLe) (by decide)),
    h3k, h1sh]

private theorem v3_bcp_lookup {cs offsWs : List (BitVec 32)} {nv0 : Nat} {F0 : List (List Nat)}
    (hcs4 : 4 ≤ cs.length)
    (hscan : ScanClausesRel cs (2 * nv0) 4 (cs.getD 3 0#32).toNat
      (offsWs.take (cs.getD 2 0#32).toNat) F0)
    (hnClsTkL : (offsWs.take (cs.getD 2 0#32).toNat).length = (cs.getD 2 0#32).toNat)
    (ci32 : BitVec 32) (hciLt : ci32.toNat < (cs.getD 2 0#32).toNat) :
    ∃ hciOffs : ci32.toNat < offsWs.length,
      (offsWs[ci32.toNat]'hciOffs).toNat < cs.length ∧
      (offsWs[ci32.toNat]'hciOffs).toNat + 1 +
        (cs.getD (offsWs[ci32.toNat]'hciOffs).toNat 0#32).toNat ≤ cs.length ∧
      decodeClauseAt cs (offsWs[ci32.toNat]'hciOffs).toNat ∈ F0 ∧
      ∀ l ∈ decodeClauseAt cs (offsWs[ci32.toNat]'hciOffs).toNat, l < 2 * nv0 := by
  have hciTk : ci32.toNat < (offsWs.take (cs.getD 2 0#32).toNat).length := hnClsTkL.symm ▸ hciLt
  have hciOffs : ci32.toNat < offsWs.length :=
    Nat.lt_of_lt_of_le hciTk (by rw [List.length_take]; exact Nat.min_le_right _ _)
  have hlk := scanClausesRel_lookup hscan hciTk
  dsimp only at hlk; rw [List.getElem_take] at hlk
  exact ⟨hciOffs, hlk.2.2.1, hlk.2.2.2.2.1, hlk.2.2.2.2.2.1,
    (scanClausesRel_bounds hcs4 hscan).2.2.2 _ hlk.2.2.2.2.2.1⟩

/-! ## 2. `vxg2_verify_and_apply` WP Proof -/

public theorem vxg2_verify_and_apply_wp (Γ : Env)
    (hCopy : Γ.Has "vxg2_copy_u32" vxg2CopySpec)
    (hZero : Γ.Has "vxg2_zero_u32" vxg2ZeroSpec)
    (hBcp : Γ.Has "vxg2_check_bcp_clause" vxg2CheckBcpClauseSpec)
    (hApp : Γ.Has "vxg2_append_clause" vxg2AppendClauseSpec)
    (hBase : Γ.Has "vxg2_step_base_xor" vxg2StepBaseXorSpec)
    (hComb : Γ.Has "vxg2_step_xor_comb" vxg2StepXorCombSpec)
    (hCert : Γ.Has "vxg2_cert_gauss_clause" vxg2CertGaussClauseSpec) :
    ∀ xs m Q X, vxg2VerifyAndApplySpec xs m Q X →
      Func.wp Γ vxg2_verify_and_apply_body xs m Q X := by
  rintro ⟨(cnf : BitVec 64), (cert : BitVec 64), (cwords : BitVec 64), (work : BitVec 64), ⟨⟩⟩
    mem Q X
    ⟨cs, certs, outWs, offsWs, valsWs, poolWs, mrkWs, tqWs, tmpWs,
      nv0, F0, R, hm, hlens, hcwords, hcert32, hcs16384, hnv8192, hdec, hscan, hQ⟩
  obtain ⟨hcs4, hnv0Eq, _, htotCs, _, hnClsTkL, hnvBvNat, hnClsBvNat, htotWBvNat⟩ :=
    Common.cnf1_hdr_bvs hlens.2.1 hdec hscan
  have hldCs1 : 1 < cs.length := Nat.lt_of_lt_of_le (by decide) hcs4
  have hldCs2 : 2 < cs.length := Nat.lt_of_lt_of_le (by decide) hcs4
  have hldCs3 : 3 < cs.length := Nat.lt_of_lt_of_le (by decide) hcs4
  have hcs60 : cs.length < 2 ^ 60 := Nat.lt_of_le_of_lt hcs16384 (by decide)
  have hcert60 : certs.length < 2 ^ 60 := Nat.lt_trans hcert32 (by decide)
  dsimp only [Func.wp, vxg2_verify_and_apply_body, Prod.fst, Prod.snd]
  refine p3_ld rfl hldCs1 (sep_cnf_front hm) <| head_wp_zext rfl (by decide) <|
    p3_ld rfl hldCs2 (sep_cnf_front hm) <| head_wp_zext rfl (by decide) <|
    p3_ld rfl hldCs3 (sep_cnf_front hm) <| head_wp_zext rfl (by decide) ?_
  let nvBv := (cs[1]'hldCs1).setWidth 64
  let nClsBv := (cs[2]'hldCs2).setWidth 64
  let totWBv := (cs[3]'hldCs3).setWidth 64
  have hnvBvEq : nvBv.toNat = nv0 := hnvBvNat
  have hnClsBvEq : nClsBv.toNat = (cs.getD 2 0#32).toNat := hnClsBvNat
  have htotWBvEq : totWBv.toNat = (cs.getD 3 0#32).toNat := htotWBvNat
  refine head_wp_call rfl (hCopy (work, cnf, totWBv, ()) mem _ X
    ⟨outWs, cs, _, sep_pull_copy ▸ hm,
      by rw [htotWBvEq, hlens.1]; exact Nat.le_trans htotCs hcs16384,
      htotWBvEq.symm ▸ htotCs, hlens.1.symm ▸ by decide, hcs60, ?_⟩)
  intro out0 m0 hout0L htk0 _ hm0
  have hout0L16 : out0.length = 16384 := hout0L.trans hlens.1
  have hdec0 := cnf1Decoded_of_copy hdec hout0L16 hcs16384 (htotWBvEq ▸ htk0)
  have hm0w : (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
      Vxg2WorkSlices work out0 offsWs valsWs poolWs mrkWs tqWs tmpWs ⋆ R) m0 :=
    sep_pull_copy.symm ▸ hm0
  have hretInit1 : Q (1#64, ()) m0 :=
    hQ 1#64 out0 valsWs poolWs mrkWs tqWs tmpWs m0 ⟨hout0L16, hlens.2⟩ (Or.inl rfl) hm0w
      (fun h => absurd h (by decide)) (fun _ => ⟨F0, hdec0, Iff.rfl⟩)
  refine p3_jnz_ult rfl rfl (fun _ => head_wp_ret rfl hretInit1) fun hc4 => ?_
  change 4 ≤ cwords.toNat at hc4; rw [hcwords] at hc4
  have hldCert0 : 0 < certs.length := Nat.lt_of_lt_of_le (by decide) hc4
  have hldCert1 : 1 < certs.length := Nat.lt_of_lt_of_le (by decide) hc4
  have hldCert2 : 2 < certs.length := Nat.lt_of_lt_of_le (by decide) hc4
  have hldCert3 : 3 < certs.length := Nat.lt_of_lt_of_le (by decide) hc4
  refine p3_ld rfl hldCert0 (sep_cert_front hm0w) <|
    p3_jnz_ne rfl rfl (fun _ => head_wp_ret rfl hretInit1) fun _ =>
    p3_ld rfl hldCert1 (sep_cert_front hm0w) <|
    p3_ld rfl hldCert2 (sep_cert_front hm0w) <| head_wp_zext rfl (by decide) <|
    p3_ld rfl hldCert3 (sep_cert_front hm0w) <| head_wp_zext rfl (by decide) <|
    p3_jnz_ne rfl rfl (fun _ => head_wp_ret rfl hretInit1) fun _ => ?_
  let nStepsBv := (certs[2]'hldCert2).setWidth 64
  have h2nvNat : (nvBv * 2#64).toNat = 2 * nv0 := by
    rw [bv64_mul2_x nvBv (by
      rw [hnvBvEq]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnv8192) (by decide)), hnvBvEq]
  refine p3_ptr_off rfl <| p3_ptr_off rfl <| p3_ptr_off rfl <| p3_ptr_off rfl <|
    head_wp_mul rfl rfl ?_
  refine head_wp_call rfl (hZero (work + 131072#64, nvBv * 2#64, ()) m0 _ X
    ⟨valsWs, _, ws_pull2 ▸ sep_pull_r ▸ hm0w,
      by rw [h2nvNat, hlens.2.2.1]; exact Nat.mul_le_mul_left 2 hnv8192,
      hlens.2.2.1.symm ▸ by decide, ?_⟩)
  intro vals0 m1 hvals0L hvals0Z hm1
  have hm1w := sep_pull_r.symm ▸ ws_pull2.symm ▸ hm1
  refine head_wp_call rfl (hZero (work + 262144#64, nvBv, ()) m1 _ X
    ⟨mrkWs, _, ws_pull4 ▸ sep_pull_r ▸ hm1w,
      by rw [hnvBvEq, hlens.2.2.2.2.1]; exact Nat.le_trans hnv8192 (by decide),
      hlens.2.2.2.2.1.symm ▸ by decide, ?_⟩)
  intro mrk0 m2 hmrk0L hmrk0Z hm2
  have hm2w := sep_pull_r.symm ▸ ws_pull4.symm ▸ hm2
  rw [h2nvNat] at hvals0Z; rw [hnvBvEq] at hmrk0Z
  have hlInit : Vxg2SliceLens out0 offsWs vals0 poolWs mrk0 tqWs tmpWs :=
    ⟨hout0L16, hlens.2.1, hvals0L.trans hlens.2.2.1, hlens.2.2.2.1,
      hmrk0L.trans hlens.2.2.2.2.1, hlens.2.2.2.2.2⟩
  -- Main step loop `while (s < n_steps)`
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun st ml =>
      ∃ (outL valsL poolL mrkL tqL tmpL : List (BitVec 32)) (Facc : List (List Nat)),
        Vxg2SliceLens outL offsWs valsL poolL mrkL tqL tmpL ∧ st.2.2.1.toNat ≤ nStepsBv.toNat ∧
        Cnf1Decoded outL nv0 Facc ∧ Vxg2StreamInv nv0 F0 Facc ∧
        ValsSound F0 (2 * nv0) valsL ∧ PoolRowsOk F0 nv0 st.1.toNat poolL ∧
        (∀ v < nv0, mrkL.getD v 0#32 = 0#32) ∧
        (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
          Vxg2WorkSlices work outL offsWs valsL poolL mrkL tqL tmpL ⋆ R) ml)
    (fun st _ => nStepsBv.toNat - st.2.2.1.toNat)
    (fun Jloop hJloop => head_wp_jump rfl rfl <| hJloop (0#64, 4#64, 0#64, ()) m2
      ⟨out0, vals0, poolWs, mrk0, tqWs, tmpWs, F0, hlInit, Nat.zero_le _, hdec0,
        vxg2StreamInv_init (scanClausesRel_varsBounded hcs4 hscan),
        valsSound_zero F0 (2 * nv0) vals0 hvals0Z,
        ⟨by decide, fun _ h => absurd h (Nat.not_lt_zero _)⟩, hmrk0Z, hm2w⟩)
    (fun Jloop ⟨nXors, cpos, s, ⟨⟩⟩ ml hLoopInv ihLoop => ?_)
  rcases hLoopInv with ⟨outL, valsL, poolL, mrkL, tqL, tmpL, Facc,
    hlL, hsLe, hdecL, hinvL, hvalsL, hpoolL, hmrkLZ, hml⟩
  have hret1Cur : Q (1#64, ()) ml :=
    hQ 1#64 outL valsL poolL mrkL tqL tmpL ml hlL (Or.inl rfl) hml
      (fun h => absurd h (by decide)) (fun _ => ⟨Facc, hdecL, vxg2StreamInv_equisat hinvL⟩)
  dsimp only [Blocks.get]
  refine p3_jnz_ult rfl rfl (fun hsLt => ?_) (fun _ => head_wp_ret rfl hret1Cur)
  change s.toNat < nStepsBv.toNat at hsLt
  have hs1 : (s + 1#64).toNat = s.toNat + 1 :=
    p3_add1_64 (Nat.lt_of_le_of_lt hsLt (Nat.lt_of_le_of_lt
      (by rw [bv_setWidth64_toNat]; exact Nat.le_of_lt (certs[2]'hldCert2).isLt) (by decide)))
  refine p3_jnz_uge rfl rfl (fun _ => head_wp_ret rfl hret1Cur) fun hcposLt => ?_
  change cpos.toNat < cwords.toNat at hcposLt; rw [hcwords] at hcposLt
  refine p3_ld rfl hcposLt (sep_cert_front hml) ?_
  -- Step join `Jstep (nXors', cpos')`
  refine wp_join_group (ts := [i64, i64])
    (fun st ml' =>
      ∃ (outN valsN poolN mrkN tqN tmpN : List (BitVec 32)) (FaccN : List (List Nat)),
        Vxg2SliceLens outN offsWs valsN poolN mrkN tqN tmpN ∧
        Cnf1Decoded outN nv0 FaccN ∧ Vxg2StreamInv nv0 F0 FaccN ∧
        ValsSound F0 (2 * nv0) valsN ∧ PoolRowsOk F0 nv0 st.1.toNat poolN ∧
        (∀ v < nv0, mrkN.getD v 0#32 = 0#32) ∧
        (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
          Vxg2WorkSlices work outN offsWs valsN poolN mrkN tqN tmpN ⋆ R) ml')
    (fun _ ⟨nXors', cpos', ⟨⟩⟩ ml' ⟨outN, valsN, poolN, mrkN, tqN, tmpN, FaccN,
        hlN, hdecN, hinvN, hvalsN, hpoolN, hmrkNZ, hml'⟩ => by
      dsimp only [Blocks.get]
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ihLoop (nXors', cpos', s + 1#64, ()) ml' (hs1 ▸ p3_sub_lt hsLt)
          ⟨outN, valsN, poolN, mrkN, tqN, tmpN, FaccN, hlN, hs1 ▸ hsLt, hdecN, hinvN,
            hvalsN, hpoolN, hmrkNZ, hml'⟩)
    fun Jstep hJstep => ?_
  refine p3_jnz_eq rfl rfl (fun _ => ?_) fun _ => ?_
  · -- `kind == 1`: BCP unit/conflict step
    refine head_wp_sub rfl rfl <|
      p3_jnz_ult rfl rfl (fun _ => head_wp_ret rfl hret1Cur) fun h3 => ?_
    have hrem3 : cpos.toNat + 3 ≤ certs.length := v3_rem_fit hcwords hcposLt h3
    have hld1 : cpos.toNat + 1 < certs.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) _) hrem3
    have hld2 : cpos.toNat + 2 < certs.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hrem3
    have hc1 : (cpos + 1#64).toNat = cpos.toNat + 1 :=
      p3_add1_64 (p3_lt64 (Nat.le_of_lt hld1) (Nat.lt_trans hcert60 (by decide)))
    have hc2 : (cpos + 2#64).toNat = cpos.toNat + 2 :=
      bv64_add_x cpos 2#64 (p3_lt64 (Nat.le_of_lt hld2) (Nat.lt_trans hcert60 (by decide)))
    refine head_wp_add rfl rfl <| p3_ld hc1 hld1 (sep_cert_front hml) <|
      head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| p3_ld hc2 hld2 (sep_cert_front hml) <|
      p3_jnz_uge rfl rfl (fun _ => head_wp_ret rfl hret1Cur) fun hciLt => ?_
    let ci32 := certs[cpos.toNat + 1]'hld1; let ulitBv := certs[cpos.toNat + 2]'hld2
    change (ci32.setWidth 64).toNat < nClsBv.toNat at hciLt
    rw [bv_setWidth64_toNat, hnClsBvEq] at hciLt
    refine wp_join_group (ts := [])
      (fun _ m' => ml = m' ∧ (ulitBv = 0xFFFFFFFF#32 ∨ ulitBv.toNat < 2 * nv0))
      (fun _ () m' ⟨hmEq, hulitCase⟩ => ?_)
      (fun Jul hJul => p3_jnz_ne rfl rfl
        (fun _ => head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
          p3_jnz_uge rfl rfl (fun _ => head_wp_ret rfl hret1Cur) fun hulLt => by
            change (ulitBv.setWidth 64).toNat < (nvBv * 2#64).toNat at hulLt
            rw [bv_setWidth64_toNat, h2nvNat] at hulLt
            exact head_wp_jump rfl rfl (hJul () ml ⟨rfl, Or.inr hulLt⟩))
        (fun hF => head_wp_jump rfl rfl (hJul () ml ⟨rfl, Or.inl hF⟩)))
    subst hmEq; dsimp only [Blocks.get]
    obtain ⟨hciOffs, hcLtCs, hcPlus, hcMem, hcBnd⟩ := v3_bcp_lookup hcs4 hscan hnClsTkL ci32 hciLt
    refine p3_ld_ws1 (bv_setWidth64_toNat ci32) hciOffs hml <| head_wp_zext rfl (by decide) ?_
    let cOff32 := offsWs[ci32.toNat]'hciOffs
    obtain ⟨Rbcp, hmBcp⟩ := sep_pull_bcp hml
    refine head_wp_call rfl (hBcp (cnf, cOff32.setWidth 64, ulitBv, work + 131072#64, ()) ml _ X
      ⟨cs, valsL, nv0, Rbcp, hmBcp, by rw [bv_setWidth64_toNat]; exact hcLtCs,
        by rw [bv_setWidth64_toNat]; exact hcPlus, by rw [bv_setWidth64_toNat]; exact hcBnd,
        by rw [hlL.2.2.1]; exact Nat.mul_le_mul_left 2 hnv8192, hcs60,
        hlL.2.2.1.symm ▸ by decide, ?_⟩)
    intro rBcp hrBcp01 hrBcpOk
    refine p3_jnz_eq rfl rfl (fun _ => head_wp_ret rfl hret1Cur) fun hrNe0 => ?_
    have hother := hrBcpOk (hrBcp01.elim (fun h => absurd h hrNe0) id)
    rw [bv_setWidth64_toNat] at hother
    refine p3_jnz_eq rfl rfl (fun hulF => head_wp_ret rfl <|
      hQ 20#64 outL valsL poolL mrkL tqL tmpL ml hlL (Or.inr rfl) hml
        (fun _ => unsat_of_bcp_conflict hvalsL hcMem hcBnd fun l hl =>
          (hother l hl).elim (fun heqU => absurd (heqU ▸ hcBnd l hl) (by
            change ulitBv = 0xFFFFFFFF#32 at hulF; rw [hulF]
            exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left 2 hnv8192)
              (by decide)))) id)
        (fun h => absurd h (by decide))) fun hulNeF => ?_
    have hulLt : ulitBv.toNat < 2 * nv0 := hulitCase.elim (fun h => absurd h hulNeF) id
    have huEnt := bcp_unit_entailed hvalsL hcMem hcBnd hother
    have hulNegLt : (ulitBv ^^^ 1#32).toNat < 2 * nv0 := by
      rw [bv32_xor1_toNat]; exact xor1_lt_even hulLt (Nat.mul_mod_right 2 nv0)
    have hldNeg : (ulitBv ^^^ 1#32).toNat < valsL.length :=
      hlL.2.2.1.symm ▸ Nat.lt_of_lt_of_le hulNegLt (Nat.mul_le_mul_left 2 hnv8192)
    have hstUl : ulitBv.toNat < valsL.length :=
      hlL.2.2.1.symm ▸ Nat.lt_of_lt_of_le hulLt (Nat.mul_le_mul_left 2 hnv8192)
    have hstTmp0 : 0 < tmpL.length := hlL.2.2.2.2.2.2.symm ▸ by decide
    refine head_wp_xor rfl rfl <| head_wp_zext rfl (by decide) <|
      p3_ld_ws2 (bv_setWidth64_toNat (ulitBv ^^^ 1#32)) hldNeg hml <|
      p3_jnz_ne rfl rfl (fun hnegNz => head_wp_ret rfl <| by
        rw [getElem_eq_getD_u32 valsL _ hldNeg, bv32_xor1_toNat] at hnegNz
        exact hQ 20#64 outL valsL poolL mrkL tqL tmpL ml hlL (Or.inr rfl) hml
          (fun _ => unsat_of_conflicting_vals hvalsL hulLt huEnt hnegNz)
          (fun h => absurd h (by decide))) fun _ => ?_
    refine head_wp_zext rfl (by decide) <|
      p3_st_ws2 (val := 1#32) rfl (bv_setWidth64_toNat ulitBv) hstUl hml fun mB1 hmB1 =>
      p3_st_ws6 (val := ulitBv) (n := 0) rfl rfl hstTmp0 hmB1 fun mB2 hmB2 => ?_
    have hvals1L : (valsL.set ulitBv.toNat 1#32).length = 16384 := by
      rw [List.length_set, hlL.2.2.1]
    have htmp1L : (tmpL.set 0 ulitBv).length = 16384 := by rw [List.length_set, hlL.2.2.2.2.2.2]
    have htmp1Tk : ((tmpL.set 0 ulitBv).take 1).map BitVec.toNat = [ulitBv.toNat] := by
      cases htw : tmpL with
      | nil => rw [htw] at hstTmp0; nomatch hstTmp0
      | cons _ _ => rfl
    refine head_wp_call rfl (hApp (work, work + 393216#64, 1#64, ()) mB2 _ X
      ⟨outL, tmpL.set 0 ulitBv, nv0, F0, Facc, _, ws_pull06 ▸ sep_pull_r ▸ hmB2, hlL.1,
        htmp1L.symm ▸ by decide, htmp1L.symm ▸ by decide, hdecL, hinvL,
        by rw [show (1#64).toNat = 1 from rfl, htmp1Tk]
           intro l hl; rcases List.mem_singleton.mp hl with rfl; exact hulLt,
        by intro α hα; rw [show (1#64).toNat = 1 from rfl, htmp1Tk]
           exact ⟨ulitBv.toNat, List.mem_singleton_self _, huEnt α hα⟩, ?_⟩)
    intro _ out1 mB3 hout1L _ ⟨Facc1, hdec1, hinv1⟩ hmB3
    exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| hJstep (nXors, cpos + 3#64, ()) mB3
      ⟨out1, valsL.set ulitBv.toNat 1#32, poolL, mrkL, tqL, tmpL.set 0 ulitBv, Facc1,
        ⟨hout1L, hlL.2.1, hvals1L, hlL.2.2.2.1, hlL.2.2.2.2.1, hlL.2.2.2.2.2.1, htmp1L⟩,
        hdec1, hinv1, valsSound_set hvalsL huEnt, hpoolL, hmrkLZ,
        sep_pull_r.symm ▸ ws_pull06.symm ▸ hmB3⟩
  · -- `kind == 2, 3, 4` branches
    refine wp_join_group (ts := [i64, i64])
      (fun st ml' =>
        ∃ (outN valsN poolN mrkN tqN tmpN : List (BitVec 32)) (FaccN : List (List Nat)),
          Vxg2SliceLens outN offsWs valsN poolN mrkN tqN tmpN ∧
          Cnf1Decoded outN nv0 FaccN ∧ Vxg2StreamInv nv0 F0 FaccN ∧
          ValsSound F0 (2 * nv0) valsN ∧ PoolRowsOk F0 nv0 st.1.toNat poolN ∧
          (∀ v < nv0, mrkN.getD v 0#32 = 0#32) ∧
          (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
            Vxg2WorkSlices work outN offsWs valsN poolN mrkN tqN tmpN ⋆ R) ml')
      (fun _ st ml' h => head_wp_jump rfl rfl (hJstep st ml' h)) fun J234 hJ234 => ?_
    refine p3_jnz_eq rfl rfl (fun _ => ?_) fun _ => ?_
    · -- `kind == 2`: base XOR step
      refine head_wp_sub rfl rfl <|
        p3_jnz_ult rfl rfl (fun _ => head_wp_ret rfl hret1Cur) fun h4 => ?_
      have hrem4 : cpos.toNat + 4 ≤ certs.length := v3_rem_fit hcwords hcposLt h4
      have hld1 : cpos.toNat + 1 < certs.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) _) hrem4
      have hc1 : (cpos + 1#64).toNat = cpos.toNat + 1 :=
        p3_add1_64 (p3_lt64 (Nat.le_of_lt hld1) (Nat.lt_trans hcert60 (by decide)))
      refine head_wp_add rfl rfl <| p3_ld hc1 hld1 (sep_cert_front hml) <|
        p3_jnz_ult rfl rfl (fun _ => head_wp_ret rfl hret1Cur) fun hk1 =>
        p3_jnz_ugt rfl rfl (fun _ => head_wp_ret rfl hret1Cur) fun hk6 => ?_
      let k32 := certs[cpos.toNat + 1]'hld1
      change 1 ≤ k32.toNat at hk1; change k32.toNat ≤ 6 at hk6
      refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_sub rfl rfl <|
        head_wp_zext rfl (by decide) <| head_wp_shl rfl rfl <| head_wp_add rfl rfl <|
        head_wp_sub rfl rfl <| p3_jnz_ult rfl rfl (fun _ => head_wp_ret rfl hret1Cur) fun hnd => ?_
      have hneedFit : cpos.toNat + 3 + (certs.getD (cpos.toNat + 1) 0#32).toNat +
          2 ^ ((certs.getD (cpos.toNat + 1) 0#32).toNat - 1) ≤ certs.length := by
        have hf := v3_rem_fit hcwords hcposLt hnd
        change cpos.toNat +
          (3#64 + k32.setWidth 64 + (1#64 <<< (((k32 - 1#32).setWidth 64).toNat % 64))).toNat ≤
            certs.length at hf
        rw [v3_base_need hk1 hk6, ← Nat.add_assoc, ← Nat.add_assoc] at hf
        dsimp only [k32] at hf; rwa [getElem_eq_getD_u32 certs _ hld1] at hf
      have hk1D : 1 ≤ (certs.getD (cpos.toNat + 1) 0#32).toNat :=
        (getElem_eq_getD_u32 certs _ hld1).symm ▸ hk1
      have hk6D : (certs.getD (cpos.toNat + 1) 0#32).toNat ≤ 6 :=
        (getElem_eq_getD_u32 certs _ hld1).symm ▸ hk6
      refine head_wp_call rfl (hBase (cnf, cert, cpos, work, nXors, ()) ml _ X
        ⟨cs, certs, outL, offsWs, valsL, poolL, mrkL, tqL, tmpL, nv0, F0, Facc, R,
          hml, hlL, hnv0Eq.symm, hnv8192, hcs16384, hdec, hscan, hdecL, hinvL, hvalsL, hpoolL,
          Nat.le_trans (Nat.add_le_add_left (by decide : 3 ≤ 4) _) hrem4, hcert60,
          hk1D, hk6D, hneedFit, ?_⟩)
      intro st out2 vals2 pool2 tmp2 mBase hl2 hst012 hvals2 ⟨Facc2, hdec2, hinv2⟩
        hpool2 hunsat2 hmBase
      refine p3_st_dispatch hst012
        (hQ 1#64 out2 vals2 pool2 mrkL tqL tmp2 mBase hl2 (Or.inl rfl) hmBase
          (fun h => absurd h (by decide)) (fun _ => ⟨Facc2, hdec2, vxg2StreamInv_equisat hinv2⟩))
        (fun hst2 => hQ 20#64 out2 vals2 pool2 mrkL tqL tmp2 mBase hl2 (Or.inr rfl) hmBase
          (fun _ => hunsat2 hst2) (fun h => absurd h (by decide))) fun hst1 => ?_
      have hpoolOk1 := hpool2 hst1
      have hnx1 : (nXors + 1#64).toNat = nXors.toNat + 1 :=
        p3_add1_64 (Nat.lt_of_le_of_lt hpoolOk1.1 (by decide))
      exact head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hJ234 _ mBase ⟨out2, vals2, pool2, mrkL, tqL, tmp2, Facc2, hl2, hdec2, hinv2, hvals2,
          hnx1.symm ▸ hpoolOk1, hmrkLZ, hmBase⟩
    · refine wp_join_group (ts := [i64, i64])
        (fun st ml' =>
          ∃ (outN valsN poolN mrkN tqN tmpN : List (BitVec 32)) (FaccN : List (List Nat)),
            Vxg2SliceLens outN offsWs valsN poolN mrkN tqN tmpN ∧
            Cnf1Decoded outN nv0 FaccN ∧ Vxg2StreamInv nv0 F0 FaccN ∧
            ValsSound F0 (2 * nv0) valsN ∧ PoolRowsOk F0 nv0 st.1.toNat poolN ∧
            (∀ v < nv0, mrkN.getD v 0#32 = 0#32) ∧
            (array (t := i32) cnf cs ⋆ array (t := i32) cert certs ⋆
              Vxg2WorkSlices work outN offsWs valsN poolN mrkN tqN tmpN ⋆ R) ml')
        (fun _ st ml' h => head_wp_jump rfl rfl (hJ234 st ml' h)) fun J34 hJ34 => ?_
      refine p3_jnz_eq rfl rfl (fun _ => ?_) fun _ => ?_
      · -- `kind == 3`: XOR comb step
        refine head_wp_sub rfl rfl <|
          p3_jnz_ult rfl rfl (fun _ => head_wp_ret rfl hret1Cur) fun h5 => ?_
        have hrem5 : cpos.toNat + 5 ≤ certs.length := v3_rem_fit hcwords hcposLt h5
        have hld1 : cpos.toNat + 1 < certs.length :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 5) _) hrem5
        have hld2 : cpos.toNat + 2 < certs.length :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 5) _) hrem5
        have hc1 : (cpos + 1#64).toNat = cpos.toNat + 1 :=
          p3_add1_64 (p3_lt64 (Nat.le_of_lt hld1) (Nat.lt_trans hcert60 (by decide)))
        have hc2 : (cpos + 2#64).toNat = cpos.toNat + 2 :=
          bv64_add_x cpos 2#64 (p3_lt64 (Nat.le_of_lt hld2) (Nat.lt_trans hcert60 (by decide)))
        refine head_wp_add rfl rfl <| p3_ld hc1 hld1 (sep_cert_front hml) <|
          head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
          p3_ld hc2 hld2 (sep_cert_front hml) <| head_wp_zext rfl (by decide) <|
          p3_jnz_ugt rfl rfl (fun _ => head_wp_ret rfl hret1Cur) fun _ =>
          p3_jnz_ugt rfl rfl (fun _ => head_wp_ret rfl hret1Cur) fun hok6 =>
          head_wp_sub rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
          p3_jnz_ult rfl rfl (fun _ => head_wp_ret rfl hret1Cur) fun hfit => ?_
        let nSrcs32 := certs[cpos.toNat + 1]'hld1; let outK32 := certs[cpos.toNat + 2]'hld2
        change (outK32.setWidth 64).toNat ≤ 6 at hok6; rw [bv_setWidth64_toNat] at hok6
        have h5s : (5#64 + nSrcs32.setWidth 64).toNat = 5 + nSrcs32.toNat := by
          rw [bv64_add_x _ _ (by
            rw [bv_setWidth64_toNat]
            exact Nat.lt_trans (Nat.add_lt_add_left nSrcs32.isLt 5) (by decide)),
            bv_setWidth64_toNat]; rfl
        have h5so : (5#64 + nSrcs32.setWidth 64 + outK32.setWidth 64).toNat =
            5 + nSrcs32.toNat + outK32.toNat := by
          rw [bv64_add_x _ _ (by
            rw [h5s, bv_setWidth64_toNat]
            exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_left nSrcs32.isLt 5)
              (Nat.lt_of_le_of_lt hok6 (by decide : 6 < 7))) (by decide)), h5s, bv_setWidth64_toNat]
        have hcombFit : cpos.toNat + 5 + (certs.getD (cpos.toNat + 1) 0#32).toNat +
            (certs.getD (cpos.toNat + 2) 0#32).toNat ≤ certs.length := by
          have hf := v3_rem_fit hcwords hcposLt hfit
          change cpos.toNat + (5#64 + nSrcs32.setWidth 64 + outK32.setWidth 64).toNat ≤
            certs.length at hf
          rw [h5so, ← Nat.add_assoc, ← Nat.add_assoc] at hf
          dsimp only [nSrcs32, outK32] at hf
          rwa [getElem_eq_getD_u32 certs _ hld1, getElem_eq_getD_u32 certs _ hld2] at hf
        refine head_wp_call rfl (hComb (cert, cpos, work, nXors, nvBv, ()) ml _ X
          ⟨certs, outL, offsWs, valsL, poolL, mrkL, tqL, tmpL, F0, Facc,
            array (t := i32) cnf cs ⋆ R,
            sep_cert_ws ▸ hml, hlL, hnvBvEq.symm ▸ hnv8192, hrem5, hcert60, hcombFit,
            hnvBvEq.symm ▸ hdecL, hnvBvEq.symm ▸ hinvL, hnvBvEq.symm ▸ hvalsL,
            hnvBvEq.symm ▸ hpoolL, hnvBvEq.symm ▸ hmrkLZ, ?_⟩)
        intro st out3 vals3 pool3 mrk3 tq3 tmp3 mComb hl3 hst012 hmrk3Z hvals3
          ⟨Facc3, hdec3, hinv3⟩ hpool3 hunsat3 hmComb
        rw [hnvBvEq] at hmrk3Z hvals3 hdec3 hinv3 hpool3
        have hmCombF := sep_cert_ws.symm ▸ hmComb
        refine p3_st_dispatch hst012
          (hQ 1#64 out3 vals3 pool3 mrk3 tq3 tmp3 mComb hl3 (Or.inl rfl) hmCombF
            (fun h => absurd h (by decide)) (fun _ => ⟨Facc3, hdec3, vxg2StreamInv_equisat hinv3⟩))
          (fun hst2 => hQ 20#64 out3 vals3 pool3 mrk3 tq3 tmp3 mComb hl3 (Or.inr rfl) hmCombF
            (fun _ => hunsat3 hst2) (fun h => absurd h (by decide))) fun hst1 => ?_
        have hpoolOk1 := hpool3 hst1
        have hnx1 : (nXors + 1#64).toNat = nXors.toNat + 1 :=
          p3_add1_64 (Nat.lt_of_le_of_lt hpoolOk1.1 (by decide))
        exact head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hJ34 _ mComb ⟨out3, vals3, pool3, mrk3, tq3, tmp3, Facc3, hl3, hdec3, hinv3, hvals3,
            hnx1.symm ▸ hpoolOk1, hmrk3Z, hmCombF⟩
      · -- `kind == 4`: Gauss clause certification step (or invalid kind -> return 1)
        refine p3_jnz_eq rfl rfl (fun _ => ?_) (fun _ => head_wp_ret rfl hret1Cur)
        refine head_wp_sub rfl rfl <|
          p3_jnz_ult rfl rfl (fun _ => head_wp_ret rfl hret1Cur) fun h4 => ?_
        have hrem4 : cpos.toNat + 4 ≤ certs.length := v3_rem_fit hcwords hcposLt h4
        have hld1 : cpos.toNat + 1 < certs.length :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) _) hrem4
        have hld2 : cpos.toNat + 2 < certs.length :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) _) hrem4
        have hc1 : (cpos + 1#64).toNat = cpos.toNat + 1 :=
          p3_add1_64 (p3_lt64 (Nat.le_of_lt hld1) (Nat.lt_trans hcert60 (by decide)))
        have hc2 : (cpos + 2#64).toNat = cpos.toNat + 2 :=
          bv64_add_x cpos 2#64 (p3_lt64 (Nat.le_of_lt hld2) (Nat.lt_trans hcert60 (by decide)))
        refine head_wp_add rfl rfl <| p3_ld hc1 hld1 (sep_cert_front hml) <|
          head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
          p3_ld hc2 hld2 (sep_cert_front hml) <| head_wp_zext rfl (by decide) <|
          p3_jnz_ugt rfl rfl (fun _ => head_wp_ret rfl hret1Cur) fun _ =>
          p3_jnz_ugt rfl rfl (fun _ => head_wp_ret rfl hret1Cur) fun hrv64 =>
          head_wp_sub rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
          head_wp_add rfl rfl <|
          p3_jnz_ult rfl rfl (fun _ => head_wp_ret rfl hret1Cur) fun hfit => ?_
        let nSrcs32 := certs[cpos.toNat + 1]'hld1; let nRv32 := certs[cpos.toNat + 2]'hld2
        change (nRv32.setWidth 64).toNat ≤ 64 at hrv64; rw [bv_setWidth64_toNat] at hrv64
        have h4s : (4#64 + nSrcs32.setWidth 64).toNat = 4 + nSrcs32.toNat := by
          rw [bv64_add_x _ _ (by
            rw [bv_setWidth64_toNat]
            exact Nat.lt_trans (Nat.add_lt_add_left nSrcs32.isLt 4) (by decide)),
            bv_setWidth64_toNat]; rfl
        have h2rv : (nRv32.setWidth 64 * 2#64).toNat = 2 * nRv32.toNat := by
          rw [bv64_mul2_x _ (by
            rw [bv_setWidth64_toNat]
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hrv64) (by decide)),
            bv_setWidth64_toNat]
        have h4sr : (4#64 + nSrcs32.setWidth 64 + nRv32.setWidth 64 * 2#64).toNat =
            4 + nSrcs32.toNat + 2 * nRv32.toNat := by
          rw [bv64_add_x _ _ (by
            rw [h4s, h2rv]
            exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_left nSrcs32.isLt 4)
              (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hrv64) (by decide : 2 * 64 < 129)))
              (by decide)), h4s, h2rv]
        have hcertFit : cpos.toNat + 4 + (certs.getD (cpos.toNat + 1) 0#32).toNat +
            2 * (certs.getD (cpos.toNat + 2) 0#32).toNat ≤ certs.length := by
          have hf := v3_rem_fit hcwords hcposLt hfit
          change cpos.toNat + (4#64 + nSrcs32.setWidth 64 + nRv32.setWidth 64 * 2#64).toNat ≤
            certs.length at hf
          rw [h4sr, ← Nat.add_assoc, ← Nat.add_assoc] at hf
          dsimp only [nSrcs32, nRv32] at hf
          rwa [getElem_eq_getD_u32 certs _ hld1, getElem_eq_getD_u32 certs _ hld2] at hf
        refine head_wp_call rfl (hCert (cert, cpos, work, nXors, nvBv, ()) ml _ X
          ⟨certs, outL, offsWs, valsL, poolL, mrkL, tqL, tmpL, F0, Facc,
            array (t := i32) cnf cs ⋆ R,
            sep_cert_ws ▸ hml, hlL, hnvBvEq.symm ▸ hnv8192, hrem4, hcert60, hcertFit,
            hnvBvEq.symm ▸ hdecL, hnvBvEq.symm ▸ hinvL, hnvBvEq.symm ▸ hvalsL,
            hnvBvEq.symm ▸ hpoolL, hnvBvEq.symm ▸ hmrkLZ, ?_⟩)
        intro st out4 vals4 mrk4 tq4 tmp4 mCert hl4 hst012 hmrk4Z hvals4
          ⟨Facc4, hdec4, hinv4⟩ hunsat4 hmCert
        rw [hnvBvEq] at hmrk4Z hvals4 hdec4 hinv4
        have hmCertF := sep_cert_ws.symm ▸ hmCert
        exact p3_st_dispatch hst012
          (hQ 1#64 out4 vals4 poolL mrk4 tq4 tmp4 mCert hl4 (Or.inl rfl) hmCertF
            (fun h => absurd h (by decide)) (fun _ => ⟨Facc4, hdec4, vxg2StreamInv_equisat hinv4⟩))
          (fun hst2 => hQ 20#64 out4 vals4 poolL mrk4 tq4 tmp4 mCert hl4 (Or.inr rfl) hmCertF
            (fun _ => hunsat4 hst2) (fun h => absurd h (by decide))) fun _ =>
          head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hJ34 _ mCert ⟨out4, vals4, poolL, mrk4, tq4, tmp4, Facc4, hl4, hdec4, hinv4, hvals4,
            hpoolL, hmrk4Z, hmCertF⟩

/-! ## 3. `vxg2_gauss_bytes` WP Proof & `ModuleOk vxg2HostEnv vxg2HostMod` -/

public theorem vxg2_gauss_bytes_wp (Γ : Env)
    (hScan : Γ.Has "vxg2_scan_clauses" vxg2ScanClausesSpec)
    (hCopy : Γ.Has "vxg2_copy_u32" vxg2CopySpec)
    (hWasm : Γ.Has "vibesat_wasm_vxg2" vxg2WasmExternSpec)
    (hVer : Γ.Has "vxg2_verify_and_apply" vxg2VerifyAndApplySpec) :
    ∀ xs m Q X, vxg2GaussBytesSpec xs m Q X →
      Func.wp Γ vxg2_gauss_bytes_body xs m Q X := by
  rintro xs mem Q X ⟨bs1, bs2, R, hm, hlen1, _, hfit1, _, hfitW, hQ⟩
  refine wasm_cnf_bytes_driver_wp
    (TailAt := fun (ic, crt, cw, ow, ()) e₂ =>
      e₂ = .call (as := [i64, i64, i64, i64]) (bs := [i64]) "vxg2_verify_and_apply"
        (Arg.var ic, Arg.var crt, Arg.var cw, Arg.var ow, ()) fun r => .ret (Arg.var r.fst, ()))
    (fun hxs => by
      subst hxs; unfold vxg2_gauss_bytes_body wasm_cnf_bytes_driver_body
      prove_wasm_cnf_driver_rel; rfl)
    hScan hCopy hWasm hm hlen1 hfit1 hfitW
    (fun m' hm' => hQ 0#64 m' (Or.inl rfl) (fun _ => hm')
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)))
    (fun mF inWs out1 inNv inCls hn1M hinBytes hout1L hinDec hout1Dec hmTail =>
      hQ 1#64 mF (Or.inr (Or.inl rfl))
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun _ => ⟨hn1M, inWs, out1, inNv, inCls, inCls,
          hinBytes, hout1L, hinDec, hout1Dec, Iff.rfl, hmTail⟩))
    (fun htail ctx => by
      subst htail
      refine wp_call_of_spec _ _ (hVer _ _ _ X
        ⟨ctx.inWs, ctx.certWs, ctx.out1, ctx.offs1, ctx.s2, ctx.s3, ctx.s4, ctx.s5, ctx.s6,
          ctx.inNv, ctx.inCls, ctx.R_tail, ctx.hm4, ctx.hlens2, ctx.hcwords, ctx.hcert32,
          ctx.hinWsLe, ctx.hnv8192, ctx.hinDec, ctx.hscanRel, ?_⟩)
      intro rVer outF valsF poolF mrkF tqF tmpF m5 hlensF hrVer hm5 hunsat20 hequisat1
      rcases hrVer with rfl | rfl
      · obtain ⟨outCls, houtDecF, heqF⟩ := hequisat1 rfl
        exact hQ 1#64 m5 (Or.inr (Or.inl rfl))
          (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          (fun _ => ⟨ctx.hn1M, ctx.inWs, outF, ctx.inNv, ctx.inCls, outCls,
            ctx.hinBytes, hlensF.1, ctx.hinDec, houtDecF, heqF, ctx.finishOut hlensF hm5⟩)
      · exact hQ 20#64 m5 (Or.inr (Or.inr rfl)) (fun h => absurd h (by decide))
          (fun _ => ⟨ctx.hn1M, ctx.inWs, ctx.inNv, ctx.inCls,
            ctx.hinBytes, ctx.hinDec, hunsat20 rfl, ctx.finishFull hlensF hm5⟩)
          (fun h => absurd h (by decide)))

@[expose] public def vxg2HostEnv : Env
  | "vibesat_wasm_vxg2",
      [.bits 64, .bits 64, .bits 32, .bits 32, .bits 32], [.bits 32, .bits 64, .bits 32] =>
      vxg2WasmExternSpec
  | "vxg2_popcnt32", [.bits 32], [.bits 32] => vxg2Popcnt32Spec
  | "vxg2_expected_mask64", [.bits 32, .bits 32], [.bits 64] => vxg2ExpectedMask64Spec
  | "vxg2_copy_u32", [.bits 64, .bits 64, .bits 64], [.bits 64] => vxg2CopySpec
  | "vxg2_zero_u32", [.bits 64, .bits 64], [.bits 64] => vxg2ZeroSpec
  | "vxg2_clear_marks", [.bits 64, .bits 64, .bits 64], [.bits 64] => vxg2ClearMarksSpec
  | "vxg2_append_clause", [.bits 64, .bits 64, .bits 64], [.bits 64] => vxg2AppendClauseSpec
  | "vxg2_scan_clauses", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => vxg2ScanClausesSpec
  | "vxg2_check_bcp_clause", [.bits 64, .bits 64, .bits 32, .bits 64], [.bits 64] =>
      vxg2CheckBcpClauseSpec
  | "vxg2_check_subsumed_slot",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      vxg2CheckSubsumedSlotSpec
  | "vxg2_step_base_xor", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2StepBaseXorSpec
  | "vxg2_toggle_sources", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2ToggleSourcesSpec
  | "vxg2_step_xor_comb", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2StepXorCombSpec
  | "vxg2_cert_gauss_clause", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2CertGaussClauseSpec
  | "vxg2_verify_and_apply", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2VerifyAndApplySpec
  | "vxg2_gauss_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      vxg2GaussBytesSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem vxg2HostMod_acyclic : vxg2HostMod.checkAcyclic = true := by t_kernel_rfl

public theorem vxg2HostMod_ok : ModuleOk vxg2HostEnv vxg2HostMod := by
  have idHas : ∀ {f : Sym} {as bs : List Ty}, Env.Has vxg2HostEnv f (vxg2HostEnv f as bs) :=
    fun _ _ _ _ h => h
  refine Module.moduleOk_of_checkAcyclic vxg2HostMod_acyclic (fun fn hfn => ?_) (fun fn hfn => ?_)
  · simp only [vxg2HostMod, vxg2_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact vxg2_popcnt32_wf
    · exact vxg2_expected_mask64_wf
    · exact vxg2_copy_u32_wf
    · exact vxg2_zero_u32_wf
    · exact vxg2_clear_marks_wf
    · exact vxg2_append_clause_wf
    · exact vxg2_scan_clauses_wf
    · exact vxg2_check_bcp_clause_wf
    · exact vxg2_check_subsumed_slot_wf
    · exact vxg2_step_base_xor_wf
    · exact vxg2_toggle_sources_wf
    · exact vxg2_step_xor_comb_wf
    · exact vxg2_cert_gauss_clause_wf
    · exact vxg2_verify_and_apply_wf
    · exact vxg2_gauss_bytes_wf
  · simp only [vxg2HostMod, vxg2_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact vxg2_popcnt32_wp vxg2HostEnv
    · exact vxg2_expected_mask64_wp vxg2HostEnv
    · exact vxg2_copy_u32_wp vxg2HostEnv
    · exact vxg2_zero_u32_wp vxg2HostEnv
    · exact vxg2_clear_marks_wp vxg2HostEnv
    · exact vxg2_append_clause_wp vxg2HostEnv
    · exact vxg2_scan_clauses_wp vxg2HostEnv
    · exact vxg2_check_bcp_clause_wp vxg2HostEnv
    · exact vxg2_check_subsumed_slot_wp vxg2HostEnv
    · exact vxg2_step_base_xor_wp vxg2HostEnv idHas idHas idHas idHas
    · exact vxg2_toggle_sources_wp vxg2HostEnv idHas
    · exact vxg2_step_xor_comb_wp vxg2HostEnv idHas idHas idHas idHas
    · exact vxg2_cert_gauss_clause_wp vxg2HostEnv idHas idHas idHas
    · exact vxg2_verify_and_apply_wp vxg2HostEnv idHas idHas idHas idHas idHas idHas idHas
    · exact vxg2_gauss_bytes_wp vxg2HostEnv idHas idHas idHas idHas

end LeanQbe.T.Examples.Vibesat.Xor
