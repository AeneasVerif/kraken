/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvLookup
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvVerify
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Read-Only Proof-Gate & `DispatchWp` `WP` Proofs (`Accel/Hook/ProofGateCoreProofs`)

Proves all `10` read-only functions of `Hook/ProofGate` (`7` fns) and `Hook/DispatchWp` (`3` fns)
against their `ProofGateSpec` contracts (`0` `sorry`/`admit`/`native_decide`, `<= std3`,
preserving `Eq m_ro` identically), plus:
- Pure & `Func.wp` hostile rejection theorems (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
  custom axioms, `unsafeDef`/`partialDef`, `opaqueInfo`, non-ground expressions, unforced thunks).
- Explicit contradictory-context mutation test (`False.elim (fvar x)`): proves that an axioms-only
  gate accepts `False.elim (fvar x)` even on trapping `progOobLoad` (`¬ CallSafe`), whereas BOTH
  our groundness gate AND our structural DFS walk provably reject it (`return 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvLookup
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvVerify

/-! ## 1. Pure Helpers, `RoExpr`/`RoConstInfo` Unpackers, & DFS Loop Invariant -/

private theorem packedBytes_length (sz : Nat) (w0 w1 : BitVec 64) :
    (packedBytes sz w0 w1).length = sz := by
  simp [packedBytes]

private theorem packedBytes_getElem (sz : Nat) (w0 w1 : BitVec 64) {i : Nat} (hi : i < sz) :
    (packedBytes sz w0 w1)[i]'(by rw [packedBytes_length]; exact hi) =
      let w := if i < 8 then w0 else w1
      let sh := if i < 8 then i * 8 else (i - 8) * 8
      UInt8.ofNat (((w >>> (BitVec.ofNat 64 sh)) &&& 255#64).toNat) := by
  simp [packedBytes]

private theorem packedBytes_propext :
    packedBytes (8 : BitVec 64).toNat (0x00747865706F7270 : BitVec 64) (0 : BitVec 64) =
      std3PropextBytes := rfl

private theorem packedBytes_quot :
    packedBytes (5 : BitVec 64).toNat (0x00000000746F7551 : BitVec 64) (0 : BitVec 64) =
      std3QuotBytes := rfl

private theorem packedBytes_sound :
    packedBytes (6 : BitVec 64).toNat (0x000000646E756F73 : BitVec 64) (0 : BitVec 64) =
      std3SoundBytes := rfl

private theorem packedBytes_classical :
    packedBytes (10 : BitVec 64).toNat (0x6163697373616C43 : BitVec 64)
      (0x000000000000006C : BitVec 64) = std3ClassicalBytes := rfl

private theorem packedBytes_choice :
    packedBytes (7 : BitVec 64).toNat (0x00006563696F6863 : BitVec 64) (0 : BitVec 64) =
      std3ChoiceBytes := rfl

private theorem packedBytes_mk :
    packedBytes (3 : BitVec 64).toNat (0x0000000000006B6D : BitVec 64) (0 : BitVec 64) =
      stdQuotMkBytes := rfl

private theorem packedBytes_lift :
    packedBytes (5 : BitVec 64).toNat (0x000000007466696C : BitVec 64) (0 : BitVec 64) =
      stdQuotLiftBytes := rfl

private theorem packedBytes_ind :
    packedBytes (4 : BitVec 64).toNat (0x0000000000646E69 : BitVec 64) (0 : BitVec 64) =
      stdQuotIndBytes := rfl

private theorem bv64_and_255_eq_u8_widen (v : BitVec 64) :
    (v &&& 255#64) = (UInt8.ofNat (v &&& 255#64).toNat).toBitVec.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have hlt : (v &&& 255#64).toNat < 256 := by
    rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
  change (v &&& 255#64).toNat = ((v &&& 255#64).toNat % 256) % 2 ^ 64
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_shl3_eq (i : BitVec 64) (hi : i.toNat < 8) :
    i <<< (3 : BitVec 64) = BitVec.ofNat 64 (i.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (3 : BitVec 64).toNat = 3 from rfl,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_sub8_shl3_eq (i : BitVec 64) (hlo : 8 ≤ i.toNat) (hhi : i.toNat < 16) :
    (i - 8#64) <<< (3 : BitVec 64) = BitVec.ofNat 64 ((i.toNat - 8) * 8) := by
  have hsub : (i - 8#64).toNat = i.toNat - 8 := by bv_omega
  rw [bv64_shl3_eq (i - 8#64) (by omega), hsub]

public section

theorem bv64_mul8_eq (i : BitVec 64) (hi : i.toNat * 8 < 2 ^ 64) :
    i * 8#64 = BitVec.ofNat 64 (8 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

theorem roCell64_off {m_ro : Mem 64} {o k v : BitVec 64}
    (h : RoCell64 m_ro (o + (8#64 + k)) v) : RoCell64 m_ro (o + 8#64 + k) v := by
  rw [BitVec.add_assoc]; exact h

theorem roCell8_off {m_ro : Mem 64} {o k : BitVec 64} {v : BitVec 8}
    (h : RoCell8 m_ro (o + (8#64 + k)) v) : RoCell8 m_ro (o + 8#64 + k) v := by
  rw [BitVec.add_assoc]; exact h

theorem wp_cmp_eq_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : BitVec n} {eT eF : Expr Val Cont rs} {ok}
    (hT : a = b → wp Γ Q X eT m) (hF : a ≠ b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [Ty.bits n, Ty.bits n], code := OpCode.cmp .eq (Ty.bits n) Ty.bool ok,
        args := (Arg.var (t := Ty.bits n) a, Arg.imm (t := Ty.bits n) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change ((a == b) = true → wp Γ Q X eT m) ∧ ((a == b) = false → wp Γ Q X eF m)
  exact ⟨fun h => hT (beq_iff_eq.mp h), fun h => hF (by simpa using h)⟩

theorem wp_cmp_ne_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : BitVec n} {eT eF : Expr Val Cont rs} {ok}
    (hT : a ≠ b → wp Γ Q X eT m) (hF : a = b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [Ty.bits n, Ty.bits n], code := OpCode.cmp .ne (Ty.bits n) Ty.bool ok,
        args := (Arg.var (t := Ty.bits n) a, Arg.imm (t := Ty.bits n) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change ((a != b) = true → wp Γ Q X eT m) ∧ ((a != b) = false → wp Γ Q X eF m)
  exact ⟨fun h => hT (bne_iff_ne.mp h), fun h => hF (by simpa using h)⟩

theorem wp_cmp_ugt_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : BitVec n} {eT eF : Expr Val Cont rs} {ok}
    (hT : b.toNat < a.toNat → wp Γ Q X eT m) (hF : a.toNat ≤ b.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [Ty.bits n, Ty.bits n], code := OpCode.cmp .ugt (Ty.bits n) Ty.bool ok,
        args := (Arg.var (t := Ty.bits n) a, Arg.imm (t := Ty.bits n) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change (b.ult a = true → wp Γ Q X eT m) ∧ (b.ult a = false → wp Γ Q X eF m)
  refine ⟨fun h => hT (by simpa [BitVec.ult] using h), fun h => hF ?_⟩
  have h' : ¬(b.toNat < a.toNat) := by simpa [BitVec.ult] using h
  omega

theorem wp_cmp_uge_vv_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : BitVec n} {eT eF : Expr Val Cont rs} {ok}
    (hT : b.toNat ≤ a.toNat → wp Γ Q X eT m) (hF : a.toNat < b.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [Ty.bits n, Ty.bits n], code := OpCode.cmp .uge (Ty.bits n) Ty.bool ok,
        args := (Arg.var (t := Ty.bits n) a, Arg.var (t := Ty.bits n) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change (b.ule a = true → wp Γ Q X eT m) ∧ (b.ule a = false → wp Γ Q X eF m)
  refine ⟨fun h => hT (by simpa [BitVec.ule] using h), fun h => hF ?_⟩
  have h' : ¬(b.toNat ≤ a.toNat) := by simpa [BitVec.ule] using h
  omega

theorem wp_cmp_ult_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : BitVec n} {eT eF : Expr Val Cont rs} {ok}
    (hT : a.toNat < b.toNat → wp Γ Q X eT m) (hF : b.toNat ≤ a.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [Ty.bits n, Ty.bits n], code := OpCode.cmp .ult (Ty.bits n) Ty.bool ok,
        args := (Arg.var (t := Ty.bits n) a, Arg.imm (t := Ty.bits n) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change (a.ult b = true → wp Γ Q X eT m) ∧ (a.ult b = false → wp Γ Q X eF m)
  refine ⟨fun h => hT (by simpa [BitVec.ult] using h), fun h => hF ?_⟩
  have h' : ¬(a.toNat < b.toNat) := by simpa [BitVec.ult] using h
  omega

theorem wp_load_array64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F : Mem 64 → Prop} {p idx : BitVec 64} {ws : List (BitVec 64)}
    {k : BitVec 64 → Expr Val Cont rs}
    (hi : idx.toNat < ws.length) (hfit : ws.length * 8 < 2 ^ 64)
    (hm : (array64 p ws ⋆ F) m) (hk : wp Γ Q X (k (ws[idx.toNat]'hi)) m) :
    wp Γ Q X (.load i64 (Arg.var (t := i64) (p + idx * 8#64)) k) m := by
  have hmul : idx * 8#64 = BitVec.ofNat 64 (8 * idx.toNat) := bv64_mul8_eq idx (by omega)
  rw [hmul]
  rw [array64_slice_focus p ws (off := idx.toNat) (len := 1) (by omega)] at hm
  rw [List.take_succ_eq_append_getElem (i := 0) (by simp; omega)] at hm
  simp only [List.take_zero, List.nil_append, List.getElem_drop, Nat.add_zero] at hm
  have hmid : array64 (p + BitVec.ofNat 64 (8 * idx.toNat)) [ws[idx.toNat]'hi] =
      (cell64 (p + BitVec.ofNat 64 (8 * idx.toNat)) (ws[idx.toNat]'hi) ⋆ emp) := rfl
  rw [hmid, sep_emp] at hm
  have hmCell : (cell64 (p + BitVec.ofNat 64 (8 * idx.toNat)) (ws[idx.toNat]'hi) ⋆
      (array64 p (ws.take idx.toNat) ⋆
        array64 (p + BitVec.ofNat 64 (8 * (idx.toNat + 1))) (ws.drop (idx.toNat + 1)) ⋆ F)) m := by
    sep_ac hm
  exact wp_load_cell64 hmCell hk

@[expose] def pgExprTag : RoExprVal → BitVec 32
  | .bvar _ _ => 0#32
  | .fvar _ _ => 1#32
  | .mvar _ _ => 2#32
  | .sort _ _ => 3#32
  | .const _ _ _ => 4#32
  | .app _ _ _ => 5#32
  | .lam _ _ _ _ _ => 6#32
  | .forallE _ _ _ _ _ => 7#32
  | .letE _ _ _ _ _ _ => 8#32
  | .lit _ _ => 9#32
  | .mdata _ _ => 10#32
  | .proj _ _ _ _ => 11#32

theorem pgExpr_hdr_props {m_ro : Mem 64} {o : BitVec 64} {e : RoExprVal}
    (he : RoExpr m_ro o e) :
    ∃ numObjs : BitVec 32,
      (pgExprTag e).toNat ≤ 11 ∧ RoExprHdr m_ro o (pgExprTag e) numObjs e.data := by
  cases e with
  | bvar _ _ => rcases he with ⟨_, hh, _⟩; exact ⟨1#32, by simp [pgExprTag], hh⟩
  | fvar _ _ => rcases he with ⟨_, hh, _⟩; exact ⟨1#32, by simp [pgExprTag], hh⟩
  | mvar _ _ => rcases he with ⟨_, hh, _⟩; exact ⟨1#32, by simp [pgExprTag], hh⟩
  | sort _ _ => rcases he with ⟨_, hh, _⟩; exact ⟨1#32, by simp [pgExprTag], hh⟩
  | const _ _ _ => rcases he with ⟨_, _, hh, _⟩; exact ⟨2#32, by simp [pgExprTag], hh⟩
  | app _ _ _ => rcases he with ⟨_, _, hh, _⟩; exact ⟨2#32, by simp [pgExprTag], hh⟩
  | lam _ _ _ _ _ => rcases he with ⟨_, _, _, hh, _⟩; exact ⟨3#32, by simp [pgExprTag], hh⟩
  | forallE _ _ _ _ _ => rcases he with ⟨_, _, _, hh, _⟩; exact ⟨3#32, by simp [pgExprTag], hh⟩
  | letE _ _ _ _ _ _ => rcases he with ⟨_, _, _, _, hh, _⟩; exact ⟨4#32, by simp [pgExprTag], hh⟩
  | lit _ _ => rcases he with ⟨_, hh, _⟩; exact ⟨1#32, by simp [pgExprTag], hh⟩
  | mdata _ _ => rcases he with ⟨_, _, hh, _⟩; exact ⟨2#32, by simp [pgExprTag], hh⟩
  | proj _ _ _ _ => rcases he with ⟨_, _, _, hh, _⟩; exact ⟨3#32, by simp [pgExprTag], hh⟩

theorem wp_call_pg_expr_is_ground {Γ : Env}
    (h : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a : Arg Val i64} {e : RoExprVal} {k : Tup Val [i32] → Expr Val Cont rs}
    (he : RoExpr m_ro a.val e) (hm : (Eq m_ro ⋆ F) m)
    (hk : wp Γ Q X (k (if exprDataIsGround e.data then 1#32 else 0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_expr_is_ground" (as := [i64]) (bs := [i32]) (a, ()) k) m := by
  obtain ⟨numObjs, hle11, hh⟩ := pgExpr_hdr_props he
  obtain ⟨hdr, hne, hev, htag, hno, hc1, hc2⟩ := hh
  let off : BitVec 64 := 8#64 + (numObjs.setWidth 64 <<< (3 : BitVec 64))
  have hsh : (numObjs.setWidth 64 <<< (3 : BitVec 64)).toNat = numObjs.toNat * 8 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
    have := numObjs.isLt
    rw [show (3 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega : numObjs.toNat < 2 ^ 64), Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hoffNat : off.toNat = 8 + numObjs.toNat * 8 := by
    change (8#64 + (numObjs.setWidth 64 <<< (3 : BitVec 64))).toNat = _
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, hsh]
    have := numObjs.isLt; exact Nat.mod_eq_of_lt (by omega)
  have hc2' : RoCell64 m_ro (a.val + off) e.data := by
    change RoCell64 m_ro (a.val + (8#64 + (numObjs.setWidth 64 <<< (3 : BitVec 64)))) e.data
    rwa [← BitVec.add_assoc]
  obtain ⟨R0, hR0⟩ := roCell64_disjoint_pair hc1 hc2' (by omega) (by have := numObjs.isLt; omega)
  have hR0' : (cell64 a.val hdr ⋆
      cell64 (a.val + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))) e.data ⋆ R0) m_ro
    := by rw [hno, BitVec.add_assoc]; exact hR0
  have hlift := ro_lift hR0' hm
  have hult11 : (11#32 : BitVec 32).ult (hdrTag hdr) = false := by
    rw [htag]; unfold BitVec.ult; simp; omega
  apply wp_call_of_spec; apply h
  exact .inr (.inr ⟨hdr, e.data, R0 ⋆ F, hne, hev, by sep_ac hlift, hult11, hk⟩)

theorem roConstInfo_tag_cval {m_ro : Mem 64} {o : BitVec 64} {ci : RoConstInfoVal}
    (h : RoConstInfo m_ro o ci) :
    ∃ (hdr v cvP : BitVec 64) (cv : RoConstVal),
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧
      v ≠ 0#64 ∧ (v &&& 1#64) = 0#64 ∧
      cvP ≠ 0#64 ∧ (cvP &&& 1#64) = 0#64 ∧
      RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) v ∧ RoCell64 m_ro (v + 8#64) cvP ∧
      RoConstValRep m_ro cvP cv ∧
      (match ci with
       | .axInfo c _ => hdrTag hdr = 0#32 ∧ cv = c
       | .defnInfo c _ _ _ _ => hdrTag hdr = 1#32 ∧ cv = c
       | .thmInfo c => hdrTag hdr = 2#32 ∧ cv = c
       | .opaqueInfo c => hdrTag hdr = 3#32 ∧ cv = c
       | .quotInfo c _ => hdrTag hdr = 4#32 ∧ cv = c
       | .inductInfo c _ _ _ _ _ _ _ _ => hdrTag hdr = 5#32 ∧ cv = c
       | .ctorInfo c _ _ _ _ _ => hdrTag hdr = 6#32 ∧ cv = c
       | .recInfo c _ _ _ _ _ _ _ _ => hdrTag hdr = 7#32 ∧ cv = c) := by
  cases ci with
  | axInfo cv _ =>
    rcases h with ⟨hdr, v, cvP, h0, he, ht, v0, ve, hc0, hcv, hcvP, _, hrep⟩
    have ⟨_, _, _, cv0, cve, _⟩ := hrep
    exact ⟨hdr, v, cvP, cv, h0, he, v0, ve, cv0, cve, hc0, hcv, hcvP, hrep, ht, rfl⟩
  | defnInfo cv _ _ _ _ =>
    rcases h with ⟨hdr, v, cvP, _, _, _, h0, he, ht, v0, ve, hc0, hcv, hcvP, _, _, _, _, hrep, _⟩
    have ⟨_, _, _, cv0, cve, _⟩ := hrep
    exact ⟨hdr, v, cvP, cv, h0, he, v0, ve, cv0, cve, hc0, hcv, hcvP, hrep, ht, rfl⟩
  | thmInfo cv =>
    rcases h with ⟨hdr, v, cvP, h0, he, ht, v0, ve, hc0, hcv, hcvP, hrep⟩
    have ⟨_, _, _, cv0, cve, _⟩ := hrep
    exact ⟨hdr, v, cvP, cv, h0, he, v0, ve, cv0, cve, hc0, hcv, hcvP, hrep, ht, rfl⟩
  | opaqueInfo cv =>
    rcases h with ⟨hdr, v, cvP, h0, he, ht, v0, ve, hc0, hcv, hcvP, hrep⟩
    have ⟨_, _, _, cv0, cve, _⟩ := hrep
    exact ⟨hdr, v, cvP, cv, h0, he, v0, ve, cv0, cve, hc0, hcv, hcvP, hrep, ht, rfl⟩
  | quotInfo cv _ =>
    rcases h with ⟨hdr, v, cvP, h0, he, ht, v0, ve, hc0, hcv, hcvP, _, hrep⟩
    have ⟨_, _, _, cv0, cve, _⟩ := hrep
    exact ⟨hdr, v, cvP, cv, h0, he, v0, ve, cv0, cve, hc0, hcv, hcvP, hrep, ht, rfl⟩
  | inductInfo cv _ _ _ _ _ _ _ _ =>
    rcases h with ⟨hdr, v, cvP, _, _, _, _, _, h0, he, ht, v0, ve, hc0, hcv, hcvP,
      _, _, _, _, _, _, _, _, hrep, _⟩
    have ⟨_, _, _, cv0, cve, _⟩ := hrep
    exact ⟨hdr, v, cvP, cv, h0, he, v0, ve, cv0, cve, hc0, hcv, hcvP, hrep, ht, rfl⟩
  | ctorInfo cv _ _ _ _ _ =>
    rcases h with ⟨hdr, v, cvP, _, _, _, _, h0, he, ht, v0, ve, hc0, hcv, hcvP,
      _, _, _, _, _, hrep, _⟩
    have ⟨_, _, _, cv0, cve, _⟩ := hrep
    exact ⟨hdr, v, cvP, cv, h0, he, v0, ve, cv0, cve, hc0, hcv, hcvP, hrep, ht, rfl⟩
  | recInfo cv _ _ _ _ _ _ _ _ =>
    rcases h with ⟨hdr, v, cvP, _, _, _, _, _, _, h0, he, ht, v0, ve, hc0, hcv, hcvP,
      _, _, _, _, _, _, _, _, hrep, _⟩
    have ⟨_, _, _, cv0, cve, _⟩ := hrep
    exact ⟨hdr, v, cvP, cv, h0, he, v0, ve, cv0, cve, hc0, hcv, hcvP, hrep, ht, rfl⟩

private theorem bv64_shr_mod64 (w : BitVec 64) {n : Nat} (hn : n < 64) :
    w >>> (n % 64) = w >>> (BitVec.ofNat 64 n) := by
  rw [Nat.mod_eq_of_lt hn, BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

end

/-! ## 2. `lk_ro_str_eq_packed_wp` & `lk_ro_name_is_std3_axiom_wp` -/

public section

theorem lk_ro_str_eq_packed_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) :
    ∀ xs m Q X, lkRoStrEqPackedSpec xs m Q X → Func.wp Γ lk_ro_str_eq_packed.body xs m Q X := by
  dsimp [lk_ro_str_eq_packed]
  rintro ⟨sPtr, sz, w0, w1, ⟨⟩⟩ m Q X ⟨m_ro, bs, R, hs, hm, hQ⟩
  unfold Func.wp lk_ro_str_eq_packed_body; dsimp only
  obtain ⟨hdr, hne, hev, htag, hlt, hcH, hcSz, hbytes⟩ := hs
  by_cases hsz0 : sz = 0#64
  · subst hsz0
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.not_le_of_lt Nat.zero_lt_one,
      false_and, ↓reduceIte] at hQ
    sym => fsteps
  have hszPos : 1 ≤ sz.toNat := by
    have : sz.toNat ≠ 0 := fun h => hsz0 (BitVec.eq_of_toNat_eq h)
    omega
  by_cases hszGt : 16 < sz.toNat
  · have hcond : ¬ (1 ≤ sz.toNat ∧ sz.toNat ≤ 16 ∧ bs == packedBytes sz.toNat w0 w1) := by omega
    simp only [hcond, ↓reduceIte] at hQ
    have hugt : (16#64 : BitVec 64).ult sz = true := by unfold BitVec.ult; simpa using hszGt
    sym => fsteps
  have hszLe : sz.toNat ≤ 16 := by omega
  have hugt : (16#64 : BitVec 64).ult sz = false := by unfold BitVec.ult; simp; omega
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    fsteps_nogrp
    ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm ?_; rw [htag]
    fsteps_nogrp
    ftactic => refine wp_load_ro64 hcSz hm ?_
    ftactic =>
      by_cases hlenEq : bs.length = sz.toNat
      · have hbvEq : BitVec.ofNat 64 bs.length = sz := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hlenEq]
        rw [hbvEq]
        sym =>
          fsteps_nogrp
          ftactic =>
            let target := packedBytes sz.toNat w0 w1
            have htLen : target.length = sz.toNat := packedBytes_length sz.toNat w0 w1
            let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
              i.toNat ≤ sz.toNat ∧ (∀ k, k < i.toNat → bs[k]? = target[k]?) ∧ m' = m
            refine wp_loop_inv Inv (fun (i, ()) _ => sz.toNat - i.toNat)
              (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
            · exact hJ (0#64, ()) m ⟨Nat.zero_le _, fun _ hk => absurd hk (by simp), rfl⟩
            rcases hInv with ⟨hiLe, hpref, rfl⟩
            by_cases hiLt : i.toNat < sz.toNat
            · have hultI : i.ult sz = true := by unfold BitVec.ult; simpa using hiLt
              have hiLtBs : i.toNat < bs.length := by omega
              have hiLtT : i.toNat < target.length := by omega
              have hci : RoCell8 m_ro (sPtr + 32#64 + i) (bs[i.toNat]'hiLtBs).toBitVec := by
                have hiBv : sPtr + 32#64 + i = sPtr + 32#64 + BitVec.ofNat 64 i.toNat := by
                  congr 1; exact (BitVec.eq_of_toNat_eq
                    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt])).symm
                rw [hiBv]; exact roBytes_cell8 hbytes hiLtBs (Nat.le_of_lt hlt)
              have hwant8 : i.toNat < 8 →
                  (w0 >>> ((i <<< (3 : BitVec 64)).toNat % 64) &&& (255 : BitVec 64)) =
                    (target[i.toNat]'hiLtT).toBitVec.setWidth 64 := by
                intro h8
                dsimp only [target]
                rw [packedBytes_getElem sz.toNat w0 w1 hiLt]
                simp only [h8, ↓reduceIte]
                have hsh : (i <<< (3 : BitVec 64)).toNat = i.toNat * 8 := by
                  rw [bv64_shl3_eq i h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                rw [hsh, bv64_shr_mod64 w0 (by omega)]
                exact bv64_and_255_eq_u8_widen _
              have hwant16 : ¬ i.toNat < 8 →
                  (w1 >>> (((i - (8 : BitVec 64)) <<< (3 : BitVec 64)).toNat % 64) &&&
                      (255 : BitVec 64)) =
                    (target[i.toNat]'hiLtT).toBitVec.setWidth 64 := by
                intro h8
                dsimp only [target]
                rw [packedBytes_getElem sz.toNat w0 w1 hiLt]
                simp only [h8, ↓reduceIte]
                have hsh :
                    ((i - (8 : BitVec 64)) <<< (3 : BitVec 64)).toNat = (i.toNat - 8) * 8 := by
                  rw [show (8 : BitVec 64) = 8#64 from rfl,
                    bv64_sub8_shl3_eq i (by omega) (by omega), BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega)]
                rw [hsh, bv64_shr_mod64 w1 (by omega)]
                exact bv64_and_255_eq_u8_widen _
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group
                    (fun (want, ()) mJ => mJ = m' ∧
                      want = (target[i.toNat]'hiLtT).toBitVec.setWidth 64)
                    (fun _ (want, ()) mJ hJ => ?_) (fun _ hJ => ?_)
                  · rcases hJ with ⟨rfl, rfl⟩
                    sym =>
                      fsteps_nogrp
                      ftactic => refine wp_load_ro8 hci hm ?_
                      ftactic =>
                        by_cases hbEq :
                          (bs[i.toNat]'hiLtBs).toBitVec = (target[i.toNat]'hiLtT).toBitVec
                        · have huEq : bs[i.toNat]'hiLtBs = target[i.toNat]'hiLtT :=
                            UInt8.eq_of_toBitVec_eq hbEq
                          rw [hbEq]
                          sym =>
                            fsteps_nogrp
                            · tactic => bv_omega
                            · tactic =>
                                have hnext : (i + 1).toNat = i.toNat + 1 := by bv_omega
                                refine ⟨by omega, fun k hk => ?_, rfl⟩
                                by_cases hki : k = i.toNat
                                · subst k
                                  simp [List.getElem?_eq_getElem hiLtBs,
                                    List.getElem?_eq_getElem hiLtT, huEq]
                                · exact hpref k (by omega)
                        · have hwNe :
                              (bs[i.toNat]'hiLtBs).toBitVec.setWidth 64 ≠
                                (target[i.toNat]'hiLtT).toBitVec.setWidth 64 := by
                            intro h; apply hbEq; bv_omega
                          have hneL : bs ≠ packedBytes sz.toNat w0 w1 := by
                            intro h; apply hbEq; subst h; rfl
                          have hcond :
                              ¬ (1 ≤ sz.toNat ∧ sz.toNat ≤ 16 ∧
                                (bs == packedBytes sz.toNat w0 w1) = true) := by
                            simp [beq_false_of_ne hneL]
                          simp only [hcond, ↓reduceIte] at hQ
                          sym => fsteps
                  · by_cases h8 : i.toNat < 8
                    · have hult8 : i.ult 8#64 = true := by unfold BitVec.ult; simpa using h8
                      sym =>
                        fsteps_nogrp
                        tactic => exact ⟨rfl, hwant8 h8⟩
                    · have hult8 : i.ult 8#64 = false := by unfold BitVec.ult; simp [h8]
                      sym =>
                        fsteps_nogrp
                        tactic => exact ⟨rfl, hwant16 h8⟩
            · have hultI : i.ult sz = false := by unfold BitVec.ult; simp [hiLt]
              have hEq : bs = packedBytes sz.toNat w0 w1 := by
                apply List.ext_getElem (by rw [packedBytes_length]; omega)
                intro k hk1 hk2
                have hget := hpref k (by omega)
                rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hget
                exact Option.some.inj hget
              have hcond :
                  1 ≤ sz.toNat ∧ sz.toNat ≤ 16 ∧ (bs == packedBytes sz.toNat w0 w1) = true :=
                ⟨hszPos, hszLe, by rw [hEq]; exact beq_self_eq_true _⟩
              have hq1 :
                  (if 1 ≤ sz.toNat ∧ sz.toNat ≤ 16 ∧ (bs == packedBytes sz.toNat w0 w1) = true
                  then (1#32 : BitVec 32) else 0#32) = 1#32 := by
                simp [hcond]
              rw [hq1] at hQ
              sym => fsteps
      · have hbvNe : BitVec.ofNat 64 bs.length ≠ sz := by
          intro h; apply hlenEq
          have ht := congrArg BitVec.toNat h
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
        have hneL : bs ≠ packedBytes sz.toNat w0 w1 := by
          intro h; apply hlenEq; rw [h, packedBytes_length]
        have hcond : ¬ (1 ≤ sz.toNat ∧ sz.toNat ≤ 16 ∧ bs == packedBytes sz.toNat w0 w1) := by
          simp [beq_false_of_ne hneL]
        simp only [hcond, ↓reduceIte] at hQ
        sym => fsteps

private theorem packed_ite_eq {bs target : List UInt8} {sz w0 w1 : BitVec 64}
    (h1 : 1 ≤ sz.toNat) (h2 : sz.toNat ≤ 16) (hp : packedBytes sz.toNat w0 w1 = target) :
    (if 1 ≤ sz.toNat ∧ sz.toNat ≤ 16 ∧ (bs == packedBytes sz.toNat w0 w1) = true
     then (1#32 : BitVec 32) else 0#32) =
    (if bs == target then 1#32 else 0#32) := by
  subst hp
  by_cases h : bs = packedBytes sz.toNat w0 w1
  · subst h; simp [h1, h2]
  · simp [beq_false_of_ne h]

private theorem wp_call_ro_str_eq_packed {Γ : Env}
    (h : Γ.Has "lk_ro_str_eq_packed" lkRoStrEqPackedSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {sPtr sz w0 w1 : Arg Val i64} {bs target : List UInt8}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hs : RoString m_ro sPtr.val bs) (hm : (Eq m_ro ⋆ F) m)
    (h1 : 1 ≤ sz.val.toNat) (h2 : sz.val.toNat ≤ 16)
    (ht : packedBytes sz.val.toNat w0.val w1.val = target)
    (hk : wp Γ Q X (k (if bs == target then 1#32 else 0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_str_eq_packed" (as := [i64, i64, i64, i64]) (bs := [i32])
      (sPtr, sz, w0, w1, ()) k) m := by
  apply wp_call_of_spec; apply h
  refine ⟨m_ro, bs, F, hs, hm, ?_⟩
  rw [packed_ite_eq h1 h2 ht]
  exact hk

theorem lk_ro_name_is_std3_axiom_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hStrP : Γ.Has "lk_ro_str_eq_packed" lkRoStrEqPackedSpec) :
    ∀ xs m Q X, lkRoNameIsStd3AxiomSpec xs m Q X →
      Func.wp Γ lk_ro_name_is_std3_axiom.body xs m Q X := by
  dsimp [lk_ro_name_is_std3_axiom]
  rintro ⟨nmPtr, ⟨⟩⟩ m Q X ⟨m_ro, nm, R, hnm, hm, hQ⟩
  unfold Func.wp lk_ro_name_is_std3_axiom_body; dsimp only
  cases nm with
  | anon =>
    have h1 : nmPtr = 1#64 := hnm; subst h1
    simp only [roNameIsStd3AxiomPure, Bool.false_eq_true, ↓reduceIte] at hQ
    sym =>
      ftactic =>
        apply wp_call_ro_is_ptr hIsPtr
        simp only [Arg.val, show (1#64 != 0#64 && (1#64 &&& 1#64) == 0#64) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
      fsteps
  | num pre k h =>
    rcases hnm with ⟨hdr, _, _, hne, hev, htag, hcH, _⟩
    simp only [roNameIsStd3AxiomPure, Bool.false_eq_true, ↓reduceIte] at hQ
    sym =>
      ftactic =>
        apply wp_call_ro_is_ptr hIsPtr
        simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      fsteps_nogrp
      ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm ?_; rw [htag]
      fsteps
  | str pre s h =>
    rcases hnm with ⟨hdr, prePtr, strPtr, hne, hev, htag, hcH, hcPre, hcStr, _, hPre, hStr⟩
    sym =>
      ftactic =>
        apply wp_call_ro_is_ptr hIsPtr
        simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      fsteps_nogrp
      ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm ?_; rw [htag]
      fsteps_nogrp
      ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcPre) hm ?_
      fsteps_nogrp
      ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcStr) hm ?_
      ftactic =>
        cases pre with
        | anon =>
          have hp1 : prePtr = 1#64 := hPre; subst hp1
          sym =>
            fsteps_nogrp
            ftactic =>
              exact wp_call_ro_str_eq_packed hStrP hStr hm (by decide) (by decide)
                packedBytes_propext hQ
        | num pre2 k2 h2 =>
          rcases hPre with ⟨phdr, _, _, hpne, hpev, hptag, hpcH, _⟩
          have hpNe1 : prePtr ≠ 1#64 := fun he => by rw [he] at hpev; cases hpev
          simp only [roNameIsStd3AxiomPure, Bool.false_eq_true, ↓reduceIte] at hQ
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_ro_is_ptr hIsPtr
              simp only [Arg.val, bne_iff_ne.mpr hpne, hpev, beq_self_eq_true, Bool.and_self,
                ↓reduceIte]
            fsteps_nogrp
            ftactic => refine wp_call_ro_obj_tag_ptr hTag hpne hpev hpcH hm ?_; rw [hptag]
            fsteps
        | str pre2 pseg h2 =>
          rcases hPre with
            ⟨phdr, p2Ptr, psegPtr, hpne, hpev, hptag, hpcH, hpc0, hpc1, _, hP2, hPseg⟩
          have hpNe1 : prePtr ≠ 1#64 := fun he => by rw [he] at hpev; cases hpev
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_ro_is_ptr hIsPtr
              simp only [Arg.val, bne_iff_ne.mpr hpne, hpev, beq_self_eq_true, Bool.and_self,
                ↓reduceIte]
            fsteps_nogrp
            ftactic => refine wp_call_ro_obj_tag_ptr hTag hpne hpev hpcH hm ?_; rw [hptag]
            fsteps_nogrp
            ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hpc0) hm ?_
            ftactic =>
              cases pre2 with
              | anon =>
                have hp21 : p2Ptr = 1#64 := hP2; subst hp21
                sym =>
                  fsteps_nogrp
                  ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hpc1) hm ?_
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_ro_str_eq_packed hStrP hPseg hm (by decide) (by decide)
                      packedBytes_quot ?_
                    by_cases hQut : pseg = std3QuotBytes
                    · subst hQut
                      simp only [beq_self_eq_true, ↓reduceIte]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_call_ro_str_eq_packed hStrP hStr hm (by decide) (by decide)
                            packedBytes_sound ?_
                          have hneC : (std3QuotBytes == std3ClassicalBytes) = false := by decide
                          simp only [roNameIsStd3AxiomPure, beq_self_eq_true, Bool.true_and, hneC,
                            Bool.false_and, Bool.or_false] at hQ
                          exact hQ
                    · simp only [beq_false_of_ne hQut, Bool.false_eq_true, ↓reduceIte]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_call_ro_str_eq_packed hStrP hPseg hm (by decide) (by decide)
                            packedBytes_classical ?_
                          by_cases hCls : pseg = std3ClassicalBytes
                          · subst hCls
                            simp only [beq_self_eq_true, ↓reduceIte]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_call_ro_str_eq_packed hStrP hStr hm (by decide)
                                  (by decide) packedBytes_choice ?_
                                simp only [roNameIsStd3AxiomPure, beq_false_of_ne hQut,
                                  beq_self_eq_true, Bool.false_and, Bool.true_and,
                                  Bool.false_or] at hQ
                                exact hQ
                          · simp only [beq_false_of_ne hCls, Bool.false_eq_true, ↓reduceIte]
                            simp only [roNameIsStd3AxiomPure, beq_false_of_ne hQut,
                              beq_false_of_ne hCls, Bool.false_and, Bool.or_self,
                              Bool.false_eq_true, ↓reduceIte] at hQ
                            sym => fsteps
              | str _ _ _ =>
                rcases hP2 with ⟨_, _, _, _, h2ev, _⟩
                have h2Ne1 : p2Ptr ≠ 1#64 := fun he => by rw [he] at h2ev; cases h2ev
                simp only [roNameIsStd3AxiomPure, Bool.false_eq_true, ↓reduceIte] at hQ
                sym => fsteps
              | num _ _ _ =>
                rcases hP2 with ⟨_, _, _, _, h2ev, _⟩
                have h2Ne1 : p2Ptr ≠ 1#64 := fun he => by rw [he] at h2ev; cases h2ev
                simp only [roNameIsStd3AxiomPure, Bool.false_eq_true, ↓reduceIte] at hQ
                sym => fsteps

/-! ## 3. `lk_ro_std_quot_tag_wp`, `lk_ro_name_is_std_quot_wp`, & `lk_ro_cinfo_is_safe_decl_wp` -/

theorem lk_ro_std_quot_tag_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hStrP : Γ.Has "lk_ro_str_eq_packed" lkRoStrEqPackedSpec) :
    ∀ xs m Q X, lkRoStdQuotTagSpec xs m Q X → Func.wp Γ lk_ro_std_quot_tag.body xs m Q X := by
  dsimp [lk_ro_std_quot_tag]
  rintro ⟨nmPtr, ⟨⟩⟩ m Q X ⟨m_ro, nm, R, hnm, hm, hQ⟩
  unfold Func.wp lk_ro_std_quot_tag_body; dsimp only
  cases nm with
  | anon =>
    have h1 : nmPtr = 1#64 := hnm; subst h1
    simp only [roStdQuotTagPure] at hQ
    sym =>
      ftactic =>
        apply wp_call_ro_is_ptr hIsPtr
        simp only [Arg.val, show (1#64 != 0#64 && (1#64 &&& 1#64) == 0#64) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
      fsteps
  | num pre k h =>
    rcases hnm with ⟨hdr, _, _, hne, hev, htag, hcH, _⟩
    simp only [roStdQuotTagPure] at hQ
    sym =>
      ftactic =>
        apply wp_call_ro_is_ptr hIsPtr
        simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      fsteps_nogrp
      ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm ?_; rw [htag]
      fsteps
  | str pre s h =>
    rcases hnm with ⟨hdr, prePtr, strPtr, hne, hev, htag, hcH, hcPre, hcStr, _, hPre, hStr⟩
    sym =>
      ftactic =>
        apply wp_call_ro_is_ptr hIsPtr
        simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      fsteps_nogrp
      ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm ?_; rw [htag]
      fsteps_nogrp
      ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcPre) hm ?_
      fsteps_nogrp
      ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcStr) hm ?_
      ftactic =>
        cases pre with
        | anon =>
          have hp1 : prePtr = 1#64 := hPre; subst hp1
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_call_ro_str_eq_packed hStrP hStr hm (by decide) (by decide)
                packedBytes_quot ?_
              by_cases hsQ : s = std3QuotBytes
              · subst hsQ
                simp only [roStdQuotTagPure, beq_self_eq_true, ↓reduceIte] at hQ
                simp only [beq_self_eq_true, ↓reduceIte]
                sym => fsteps
              · simp only [roStdQuotTagPure, beq_false_of_ne hsQ, Bool.false_eq_true,
                  ↓reduceIte] at hQ
                simp only [beq_false_of_ne hsQ, Bool.false_eq_true, ↓reduceIte]
                sym => fsteps
        | num pre2 k2 h2 =>
          rcases hPre with ⟨phdr, _, _, hpne, hpev, hptag, hpcH, _⟩
          have hpNe1 : prePtr ≠ 1#64 := fun he => by rw [he] at hpev; cases hpev
          simp only [roStdQuotTagPure] at hQ
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_ro_is_ptr hIsPtr
              simp only [Arg.val, bne_iff_ne.mpr hpne, hpev, beq_self_eq_true, Bool.and_self,
                ↓reduceIte]
            fsteps_nogrp
            ftactic => refine wp_call_ro_obj_tag_ptr hTag hpne hpev hpcH hm ?_; rw [hptag]
            fsteps
        | str pre2 pseg h2 =>
          rcases hPre with
            ⟨phdr, p2Ptr, psegPtr, hpne, hpev, hptag, hpcH, hpc0, hpc1, _, hP2, hPseg⟩
          have hpNe1 : prePtr ≠ 1#64 := fun he => by rw [he] at hpev; cases hpev
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_ro_is_ptr hIsPtr
              simp only [Arg.val, bne_iff_ne.mpr hpne, hpev, beq_self_eq_true, Bool.and_self,
                ↓reduceIte]
            fsteps_nogrp
            ftactic => refine wp_call_ro_obj_tag_ptr hTag hpne hpev hpcH hm ?_; rw [hptag]
            fsteps_nogrp
            ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hpc0) hm ?_
            ftactic =>
              cases pre2 with
              | anon =>
                have hp21 : p2Ptr = 1#64 := hP2; subst hp21
                sym =>
                  fsteps_nogrp
                  ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hpc1) hm ?_
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_ro_str_eq_packed hStrP hPseg hm (by decide) (by decide)
                      packedBytes_quot ?_
                    by_cases hQut : pseg = std3QuotBytes
                    · subst hQut
                      simp only [beq_self_eq_true, ↓reduceIte]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_call_ro_str_eq_packed hStrP hStr hm (by decide) (by decide)
                            packedBytes_mk ?_
                          by_cases hMk : s = stdQuotMkBytes
                          · subst hMk
                            simp only [roStdQuotTagPure, beq_self_eq_true, ↓reduceIte] at hQ
                            simp only [beq_self_eq_true, ↓reduceIte]
                            sym => fsteps
                          · simp only [beq_false_of_ne hMk, Bool.false_eq_true, ↓reduceIte]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_call_ro_str_eq_packed hStrP hStr hm (by decide)
                                  (by decide) packedBytes_lift ?_
                                by_cases hLf : s = stdQuotLiftBytes
                                · subst hLf
                                  simp only [roStdQuotTagPure, beq_self_eq_true,
                                    beq_false_of_ne hMk, Bool.false_eq_true, ↓reduceIte] at hQ
                                  simp only [beq_self_eq_true, ↓reduceIte]
                                  sym => fsteps
                                · simp only [beq_false_of_ne hLf, Bool.false_eq_true, ↓reduceIte]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_call_ro_str_eq_packed hStrP hStr hm (by decide)
                                        (by decide) packedBytes_ind ?_
                                      by_cases hIn : s = stdQuotIndBytes
                                      · subst hIn
                                        simp only [roStdQuotTagPure, beq_self_eq_true,
                                          beq_false_of_ne hMk, beq_false_of_ne hLf,
                                          Bool.false_eq_true, ↓reduceIte] at hQ
                                        simp only [beq_self_eq_true, ↓reduceIte]
                                        sym => fsteps
                                      · simp only [roStdQuotTagPure, beq_self_eq_true,
                                          beq_false_of_ne hMk, beq_false_of_ne hLf,
                                          beq_false_of_ne hIn, Bool.false_eq_true, ↓reduceIte] at hQ
                                        simp only [beq_false_of_ne hIn, Bool.false_eq_true,
                                          ↓reduceIte]
                                        sym => fsteps
                    · simp only [roStdQuotTagPure, beq_false_of_ne hQut, Bool.false_eq_true,
                        ↓reduceIte] at hQ
                      simp only [beq_false_of_ne hQut, Bool.false_eq_true, ↓reduceIte]
                      sym => fsteps
              | str _ _ _ =>
                rcases hP2 with ⟨_, _, _, _, h2ev, _⟩
                have h2Ne1 : p2Ptr ≠ 1#64 := fun he => by rw [he] at h2ev; cases h2ev
                simp only [roStdQuotTagPure] at hQ
                sym => fsteps
              | num _ _ _ =>
                rcases hP2 with ⟨_, _, _, _, h2ev, _⟩
                have h2Ne1 : p2Ptr ≠ 1#64 := fun he => by rw [he] at h2ev; cases h2ev
                simp only [roStdQuotTagPure] at hQ
                sym => fsteps

theorem wp_call_ro_std_quot_tag {Γ : Env}
    (h : Γ.Has "lk_ro_std_quot_tag" lkRoStdQuotTagSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a : Arg Val i64} {nm : RoNameVal} {k : Tup Val [i32] → Expr Val Cont rs}
    (hnm : RoName m_ro a.val nm) (hm : (Eq m_ro ⋆ F) m)
    (hk : wp Γ Q X (k (roStdQuotTagPure nm, ())) m) :
    wp Γ Q X (.call "lk_ro_std_quot_tag" (as := [i64]) (bs := [i32]) (a, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, nm, F, hnm, hm, hk⟩

theorem lk_ro_name_is_std_quot_wp (Γ : Env)
    (hQuotTag : Γ.Has "lk_ro_std_quot_tag" lkRoStdQuotTagSpec) :
    ∀ xs m Q X, lkRoNameIsStdQuotSpec xs m Q X →
      Func.wp Γ lk_ro_name_is_std_quot.body xs m Q X := by
  dsimp [lk_ro_name_is_std_quot]
  rintro ⟨nmPtr, ⟨⟩⟩ m Q X ⟨m_ro, nm, R, hnm, hm, hQ⟩
  unfold Func.wp lk_ro_name_is_std_quot_body; dsimp only
  sym =>
    ftactic => refine wp_call_ro_std_quot_tag hQuotTag hnm hm ?_
    ftactic =>
      by_cases h0 : roStdQuotTagPure nm = 0#32
      · rw [h0]
        simp only [roNameIsStdQuotPure, h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hQ
        sym => fsteps
      · have hne : (roStdQuotTagPure nm != 0#32) = true := bne_iff_ne.mpr h0
        simp only [roNameIsStdQuotPure, hne, ↓reduceIte] at hQ
        sym => fsteps

theorem wp_call_ro_name_is_std_quot {Γ : Env}
    (h : Γ.Has "lk_ro_name_is_std_quot" lkRoNameIsStdQuotSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a : Arg Val i64} {nm : RoNameVal} {k : Tup Val [i32] → Expr Val Cont rs}
    (hnm : RoName m_ro a.val nm) (hm : (Eq m_ro ⋆ F) m)
    (hk : wp Γ Q X (k (if roNameIsStdQuotPure nm then 1#32 else 0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_name_is_std_quot" (as := [i64]) (bs := [i32]) (a, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, nm, F, hnm, hm, hk⟩

theorem wp_call_ro_name_is_std3_axiom {Γ : Env}
    (h : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a : Arg Val i64} {nm : RoNameVal} {k : Tup Val [i32] → Expr Val Cont rs}
    (hnm : RoName m_ro a.val nm) (hm : (Eq m_ro ⋆ F) m)
    (hk : wp Γ Q X (k (if roNameIsStd3AxiomPure nm then 1#32 else 0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_name_is_std3_axiom" (as := [i64]) (bs := [i32]) (a, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, nm, F, hnm, hm, hk⟩

theorem lk_ro_cinfo_is_safe_decl_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGet8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    (hStd3 : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec)
    (hQuotTag : Γ.Has "lk_ro_std_quot_tag" lkRoStdQuotTagSpec) :
    ∀ xs m Q X, lkRoCinfoIsSafeDeclSpec xs m Q X →
      Func.wp Γ lk_ro_cinfo_is_safe_decl.body xs m Q X := by
  dsimp [lk_ro_cinfo_is_safe_decl]
  rintro ⟨ciPtr, ⟨⟩⟩ m Q X ⟨m_ro, ci, quotKindOpt, R, hci, hquot, hm, hQ⟩
  unfold Func.wp lk_ro_cinfo_is_safe_decl_body; dsimp only
  obtain ⟨hdr, v, cvP, cv, h0, he, v0, ve, cv0, cve, hc0, hcv, hcvP, hrep, htagMatch⟩ :=
    roConstInfo_tag_cval hci
  rcases hrep with ⟨nmP, _, _, _, _, hcnm, _, _, hNm, _⟩
  have htagLe7 : hdrTag hdr ≤ 7#32 := by
    cases ci <;> rcases htagMatch with ⟨htag, _⟩ <;> rw [htag] <;> decide
  sym =>
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr h0, he, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    fsteps_nogrp
    ftactic => refine wp_call_ro_obj_tag_ptr hTag h0 he hc0 hm ?_
    ftactic =>
      have hult7 : (7#32 : BitVec 32).ult (hdrTag hdr) = false := by
        cases ci <;> rcases htagMatch with ⟨htag, _⟩ <;> rw [htag] <;> decide
      sym =>
        fsteps_nogrp
        ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcv) hm ?_
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr v0, ve, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        fsteps_nogrp
        ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcvP) hm ?_
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr cv0, cve, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        fsteps_nogrp
        ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcnm) hm ?_
        fsteps_nogrp
        ftactic =>
          refine wp_call_ro_std_quot_tag hQuotTag hNm hm ?_
          cases ci with
          | quotInfo c qk =>
            rcases htagMatch with ⟨htag, rfl⟩
            have hqopt : quotKindOpt = some qk := hquot cv qk rfl
            rcases hci with ⟨_, v', _, _, _, _, _, _, _, hcv', _, hqk, _⟩
            rw [roCell64_det hcv' hcv] at hqk
            rw [htag]
            sym =>
              fsteps_nogrp
              ftactic => refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off hqk) hm ?_
              ftactic =>
                by_cases hqt0 : roStdQuotTagPure cv.name = 0#32
                · have hsafe : roConstInfoIsSafeDecl (.quotInfo cv qk) quotKindOpt = false := by
                    simp [roConstInfoIsSafeDecl, hqopt, hqt0]
                  rw [hsafe] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                  rw [hqt0]; sym => fsteps
                · by_cases hqeq : roStdQuotTagPure cv.name = qk.setWidth 32 + 1#32
                  · have hsafe : roConstInfoIsSafeDecl (.quotInfo cv qk) quotKindOpt = true := by
                      simp [roConstInfoIsSafeDecl, hqopt, hqeq]; exact hqeq ▸ hqt0
                    rw [hsafe] at hQ; simp only [↓reduceIte] at hQ
                    have hqeq' : roStdQuotTagPure cv.name = qk.setWidth 32 + (1 : BitVec 32) := hqeq
                    have hne' : qk.setWidth 32 + (1 : BitVec 32) ≠ 0#32 := hqeq' ▸ hqt0
                    rw [hqeq']; sym => fsteps
                  · have hsafe : roConstInfoIsSafeDecl (.quotInfo cv qk) quotKindOpt = false := by
                      simp [roConstInfoIsSafeDecl, hqopt, beq_false_of_ne hqeq]
                    rw [hsafe] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                    have hqne' : roStdQuotTagPure cv.name ≠ qk.setWidth 32 + (1 : BitVec 32) := hqeq
                    sym => fsteps
          | axInfo c isU =>
            rcases htagMatch with ⟨htag, rfl⟩
            rcases hci with ⟨_, v', _, _, _, _, _, _, _, hcv', _, hisU, _⟩
            rw [roCell64_det hcv' hcv] at hisU
            rw [htag]
            by_cases hqt0 : roStdQuotTagPure cv.name = 0#32
            · have hnotQ : roNameIsStdQuotPure cv.name = false := by
                simp [roNameIsStdQuotPure, hqt0]
              rw [hqt0]
              sym =>
                fsteps_nogrp
                ftactic => refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off hisU) hm ?_
                ftactic =>
                  by_cases hu0 : isU = 0#8
                  · subst hu0
                    simp only [roConstInfoIsSafeDecl, hnotQ, Bool.not_false, beq_self_eq_true,
                      Bool.true_and] at hQ
                    sym =>
                      fsteps_nogrp
                      ftactic => exact wp_call_ro_name_is_std3_axiom hStd3 hNm hm hQ
                  · have hne32 : isU.setWidth 32 ≠ 0#32 := fun h => hu0 (by bv_omega)
                    simp only [roConstInfoIsSafeDecl, hnotQ, Bool.not_false, beq_false_of_ne hu0,
                      Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hQ
                    sym => fsteps
            · have hQis : roNameIsStdQuotPure cv.name = true := by
                simp [roNameIsStdQuotPure, bne_iff_ne.mpr hqt0]
              simp only [roConstInfoIsSafeDecl, hQis, Bool.not_true, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte] at hQ
              sym => fsteps
          | defnInfo c val hints saf all =>
            rcases htagMatch with ⟨htag, rfl⟩
            rcases hci with ⟨_, v', _, _, _, _, _, _, _, _, _, _, hcv', _, _, _, _, hsaf, _⟩
            rw [roCell64_det hcv' hcv] at hsaf
            rw [htag]
            by_cases hqt0 : roStdQuotTagPure cv.name = 0#32
            · have hnotQ : roNameIsStdQuotPure cv.name = false := by
                simp [roNameIsStdQuotPure, hqt0]
              rw [hqt0]
              sym =>
                fsteps_nogrp
                ftactic => refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off hsaf) hm ?_
                ftactic =>
                  by_cases hs1 : saf = 1#8
                  · subst hs1
                    simp only [roConstInfoIsSafeDecl, hnotQ, Bool.not_false, beq_self_eq_true,
                      Bool.true_and, ↓reduceIte] at hQ
                    sym => fsteps
                  · have hne32 : saf.setWidth 32 ≠ 1#32 := fun h => hs1 (by bv_omega)
                    simp only [roConstInfoIsSafeDecl, hnotQ, Bool.not_false, beq_false_of_ne hs1,
                      Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hQ
                    sym => fsteps
            · have hQis : roNameIsStdQuotPure cv.name = true := by
                simp [roNameIsStdQuotPure, bne_iff_ne.mpr hqt0]
              simp only [roConstInfoIsSafeDecl, hQis, Bool.not_true, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte] at hQ
              sym => fsteps
          | thmInfo c =>
            rcases htagMatch with ⟨htag, rfl⟩
            rw [htag]
            by_cases hqt0 : roStdQuotTagPure cv.name = 0#32
            · have hnotQ : roNameIsStdQuotPure cv.name = false := by
                simp [roNameIsStdQuotPure, hqt0]
              rw [hqt0]
              simp only [roConstInfoIsSafeDecl, hnotQ, Bool.not_false, ↓reduceIte] at hQ
              sym => fsteps
            · have hQis : roNameIsStdQuotPure cv.name = true := by
                simp [roNameIsStdQuotPure, bne_iff_ne.mpr hqt0]
              simp only [roConstInfoIsSafeDecl, hQis, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte] at hQ
              sym => fsteps
          | opaqueInfo c =>
            rcases htagMatch with ⟨htag, rfl⟩
            rw [htag]; simp only [roConstInfoIsSafeDecl, Bool.false_eq_true, ↓reduceIte] at hQ
            by_cases hqt0 : roStdQuotTagPure cv.name = 0#32
            · rw [hqt0]; sym => fsteps
            · sym => fsteps
          | inductInfo c _ _ _ _ _ _ isU _ =>
            rcases htagMatch with ⟨htag, rfl⟩
            rcases hci with ⟨_, v', _, _, _, _, _, _, _, _, _, _, _, _, hcv',
              _, _, _, _, _, _, _, hisU, _⟩
            rw [roCell64_det hcv' hcv] at hisU
            rw [htag]
            by_cases hqt0 : roStdQuotTagPure cv.name = 0#32
            · have hnotQ : roNameIsStdQuotPure cv.name = false := by
                simp [roNameIsStdQuotPure, hqt0]
              rw [hqt0]
              sym =>
                fsteps_nogrp
                ftactic => refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off hisU) hm ?_
                ftactic =>
                  by_cases hu0 : isU = 0#8
                  · subst hu0
                    simp only [roConstInfoIsSafeDecl, hnotQ, Bool.not_false, beq_self_eq_true,
                      Bool.true_and, ↓reduceIte] at hQ
                    sym => fsteps
                  · have hne32 : isU.setWidth 32 ≠ 0#32 := fun h => hu0 (by bv_omega)
                    simp only [roConstInfoIsSafeDecl, hnotQ, Bool.not_false, beq_false_of_ne hu0,
                      Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hQ
                    sym => fsteps
            · have hQis : roNameIsStdQuotPure cv.name = true := by
                simp [roNameIsStdQuotPure, bne_iff_ne.mpr hqt0]
              simp only [roConstInfoIsSafeDecl, hQis, Bool.not_true, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte] at hQ
              sym => fsteps
          | ctorInfo c _ _ _ _ isU =>
            rcases htagMatch with ⟨htag, rfl⟩
            rcases hci with ⟨_, v', _, _, _, _, _, _, _, _, _, _, _, hcv', _, _, _, _, _, hisU, _⟩
            rw [roCell64_det hcv' hcv] at hisU
            rw [htag]
            by_cases hqt0 : roStdQuotTagPure cv.name = 0#32
            · have hnotQ : roNameIsStdQuotPure cv.name = false := by
                simp [roNameIsStdQuotPure, hqt0]
              rw [hqt0]
              sym =>
                fsteps_nogrp
                ftactic => refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off hisU) hm ?_
                ftactic =>
                  by_cases hu0 : isU = 0#8
                  · subst hu0
                    simp only [roConstInfoIsSafeDecl, hnotQ, Bool.not_false, beq_self_eq_true,
                      Bool.true_and, ↓reduceIte] at hQ
                    sym => fsteps
                  · have hne32 : isU.setWidth 32 ≠ 0#32 := fun h => hu0 (by bv_omega)
                    simp only [roConstInfoIsSafeDecl, hnotQ, Bool.not_false, beq_false_of_ne hu0,
                      Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hQ
                    sym => fsteps
            · have hQis : roNameIsStdQuotPure cv.name = true := by
                simp [roNameIsStdQuotPure, bne_iff_ne.mpr hqt0]
              simp only [roConstInfoIsSafeDecl, hQis, Bool.not_true, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte] at hQ
              sym => fsteps
          | recInfo c _ _ _ _ _ _ _ isU =>
            rcases htagMatch with ⟨htag, rfl⟩
            rcases hci with ⟨_, v', _, _, _, _, _, _, _, _, _, _, _, _, _, hcv',
              _, _, _, _, _, _, _, _, hisU, _⟩
            rw [roCell64_det hcv' hcv] at hisU
            rw [htag]
            by_cases hqt0 : roStdQuotTagPure cv.name = 0#32
            · have hnotQ : roNameIsStdQuotPure cv.name = false := by
                simp [roNameIsStdQuotPure, hqt0]
              rw [hqt0]
              sym =>
                fsteps_nogrp
                ftactic => refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off hisU) hm ?_
                ftactic =>
                  by_cases hu0 : isU = 0#8
                  · subst hu0
                    simp only [roConstInfoIsSafeDecl, hnotQ, Bool.not_false, beq_self_eq_true,
                      Bool.true_and, ↓reduceIte] at hQ
                    sym => fsteps
                  · have hne32 : isU.setWidth 32 ≠ 0#32 := fun h => hu0 (by bv_omega)
                    simp only [roConstInfoIsSafeDecl, hnotQ, Bool.not_false, beq_false_of_ne hu0,
                      Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hQ
                    sym => fsteps
            · have hQis : roNameIsStdQuotPure cv.name = true := by
                simp [roNameIsStdQuotPure, bne_iff_ne.mpr hqt0]
              simp only [roConstInfoIsSafeDecl, hQis, Bool.not_true, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte] at hQ
              sym => fsteps

theorem lk_ro_vis_contains_wp (Γ : Env)
    (hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec) :
    ∀ xs m Q X, lkRoVisContainsSpec xs m Q X → Func.wp Γ lk_ro_vis_contains.body xs m Q X := by
  dsimp [lk_ro_vis_contains]
  rintro ⟨visPtr, visLen, nmPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, visWs, visNms, nm, R, hle, hfit, hlenEq, hvisRo, hnmRo, hm, hQ⟩
  unfold Func.wp lk_ro_vis_contains_body; dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
        i.toNat ≤ visLen.toNat ∧ m = m'
      refine wp_loop_inv Inv (fun (i, ()) _ => visLen.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
      · exact hJ (0#64, ()) m ⟨Nat.zero_le _, rfl⟩
      rcases hInv with ⟨hiLe, hmEq⟩
      subst hmEq
      by_cases hiLt : i.toNat < visLen.toNat
      · have hult : i.ult visLen = true := by unfold BitVec.ult; simpa using hiLt
        have hiWs : i.toNat < visWs.length := by omega
        have hiNms : i.toNat < visNms.length := by omega
        have hRoI : RoName m_ro (visWs[i.toNat]'hiWs) (visNms[i.toNat]'hiNms) :=
          hvisRo i.toNat (visWs[i.toNat]'hiWs) (visNms[i.toNat]'hiNms) hiLt
            (List.getElem?_eq_getElem hiWs) (List.getElem?_eq_getElem hiNms)
        have hmArr : (array64 visPtr visWs ⋆ (Eq m_ro ⋆ R)) m := by sep_ac hm
        have hmRo : (Eq m_ro ⋆ (array64 visPtr visWs ⋆ R)) m := by sep_ac hm
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_load_array64 hiWs hfit hmArr ?_
          fsteps_nogrp
          ftactic =>
            refine wp_call_ro_name_eq hNameEq hRoI hnmRo hmRo ?_
            intro r hrEq _ hr01
            rcases hr01 with rfl | rfl
            · sym =>
                fsteps_nogrp
                · tactic => bv_omega
                · tactic => exact ⟨by bv_omega, rfl⟩
            · have hEq : visNms[i.toNat]'hiNms = nm := hrEq rfl
              have hMem : nm ∈ visNms := hEq ▸ List.getElem_mem hiNms
              sym =>
                fsteps
                · tactic => exact fun _ => hMem
                · tactic => exact Or.inr rfl
      · have hult : i.ult visLen = false := by unfold BitVec.ult; simp [hiLt]
        sym =>
          fsteps
          · tactic => intro h; cases h
          · tactic => exact Or.inl rfl

/-! ## 4. `lk_ro_push_rec_rules_wp` & `lk_ro_push_cinfo_exprs_wp` -/

theorem lk_ro_push_rec_rules_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec) :
    ∀ xs m Q X, lkRoPushRecRulesSpec xs m Q X → Func.wp Γ lk_ro_push_rec_rules.body xs m Q X := by
  dsimp [lk_ro_push_rec_rules]
  rintro ⟨rules0, stkPtr, cap, spOutPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, rList0, ws0, sp0, R, hr0, hws0L, hcap8, hsp0Le, hm, hQ⟩
  unfold Func.wp lk_ro_push_rec_rules_body; dsimp only
  have hmS : (cell64 spOutPtr sp0 ⋆ (Eq m_ro ⋆ array64 stkPtr ws0 ⋆ R)) m := by sep_ac hm
  sym =>
    ftactic => refine wp_load_cell64 hmS ?_
    fsteps_nogrp
    ftactic =>
      let Inv : Tup Val [i64, i64, i32] → Mem 64 → Prop := fun (rules, sp, steps, ()) m' =>
        steps.toNat ≤ 256 ∧
        sp.toNat ≤ cap.toNat ∧
        ∃ (done rem : List RoRecRuleVal) (ws : List (BitVec 64)),
          rList0 = done ++ rem ∧
          ws.length = ws0.length ∧
          sp.toNat = sp0.toNat + done.length ∧
          RoRecRulesRep m_ro rules rem ∧
          (∀ k, k < sp0.toNat → ws[k]? = ws0[k]?) ∧
          (∀ (j : Nat) (p : BitVec 64) (rr : RoRecRuleVal),
            ws[sp0.toNat + j]? = some p → done[j]? = some rr → RoExpr m_ro p rr.rhs) ∧
          (Eq m_ro ⋆ array64 stkPtr ws ⋆ cell64 spOutPtr sp0 ⋆ R) m'
      refine wp_loop_inv Inv (fun (_, _, steps, ()) _ => 256 - steps.toNat)
        (fun J hJ => ?_) (fun J (rules, sp, steps, ()) m' hInv ih => ?_)
      · exact hJ (rules0, sp0, 0#32, ()) m
          ⟨Nat.zero_le _, hsp0Le, [], rList0, ws0, rfl, rfl, by simp, hr0,
           fun _ _ => rfl, (fun _ _ _ _ h => nomatch h), hm⟩
      rcases hInv with ⟨hstLe, hspLe, done, rem, ws, hsplit, hwsL, hspEq, hrem, hpref, hdoneRo, hm'⟩
      clear hm hmS hr0
      by_cases hstGe : 256 ≤ steps.toNat
      · have hult : steps.ult 256#32 = false := by unfold BitVec.ult; simp; omega
        cases rem with
        | nil =>
          have hr1 : rules = 1#64 := hrem; subst hr1
          have hdoneEq : done = rList0 := by simpa using hsplit.symm
          subst hdoneEq
          have hm'S : (cell64 spOutPtr sp0 ⋆ (Eq m_ro ⋆ array64 stkPtr ws ⋆ R)) m' := by sep_ac hm'
          sym =>
            fsteps
            tactic =>
              rename_i hm1
              exact hQ 1#32 ws sp _ hwsL (Or.inr rfl)
                (fun _ => ⟨hspEq, hspLe, hpref, hdoneRo⟩) (by sep_ac hm1)
        | cons rr rest =>
          rcases hrem with ⟨_, _, _, _, hev, _⟩
          have hne1 : rules ≠ 1#64 := fun h => by rw [h] at hev; cases hev
          sym =>
            fsteps
            tactic => exact hQ 0#32 ws sp0 m' hwsL (Or.inl rfl) (fun h => by cases h) hm'
      have hstLt : steps.toNat < 256 := by omega
      have hult : steps.ult 256#32 = true := by unfold BitVec.ult; simpa using hstLt
      cases rem with
      | nil =>
        have hr1 : rules = 1#64 := hrem; subst hr1
        have hdoneEq : done = rList0 := by simpa using hsplit.symm
        subst hdoneEq
        have hm'S : (cell64 spOutPtr sp0 ⋆ (Eq m_ro ⋆ array64 stkPtr ws ⋆ R)) m' := by sep_ac hm'
        sym =>
          fsteps
          tactic =>
            rename_i hm1
            exact hQ 1#32 ws sp _ hwsL (Or.inr rfl)
              (fun _ => ⟨hspEq, hspLe, hpref, hdoneRo⟩) (by sep_ac hm1)
      | cons rr rest =>
        rcases hrem with ⟨hdr, hdPtr, tlPtr, hne, hev, htag, hcH, hcHd, hcTl, hrr, hrest⟩
        have hne1 : rules ≠ 1#64 := fun h => by rw [h] at hev; cases hev
        rcases hrr with ⟨_, _, rhsPtr, hhdNe, hhdEv, _, _, hcRhs, _, _, hRhs⟩
        have hm'R : (Eq m_ro ⋆ (array64 stkPtr ws ⋆ cell64 spOutPtr sp0 ⋆ R)) m' := by sep_ac hm'
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm'R ?_; rw [htag]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcHd) hm'R ?_
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hhdNe, hhdEv, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          · tactic => exact hQ 0#32 ws sp0 m' hwsL (Or.inl rfl) (fun h => by cases h) hm'
          · ftactic =>
              have hspLt : sp.toNat < cap.toNat := by bv_omega
              sym =>
                fsteps_nogrp
                ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcRhs) hm'R ?_
                ftactic =>
                  dsimp only [Arg.val]
                  have ha : stkPtr + sp * (8 : BitVec 64) =
                      stkPtr + BitVec.ofNat 64 (8 * sp.toNat) := by
                    rw [show (8 : BitVec 64) = 8#64 from rfl, bv64_mul8_eq sp (by omega)]
                  have ⟨hokS, hm1⟩ := store_array64 (i := sp.toNat) rhsPtr (by omega)
                    (by sep_ac hm' : (array64 stkPtr ws ⋆ (Eq m_ro ⋆ cell64 spOutPtr sp0 ⋆ R)) m')
                  refine ⟨by rw [ha]; exact hokS, ?_⟩
                  rw [ha]
                  let m1 := storeMem m' i64 (stkPtr + BitVec.ofNat 64 (8 * sp.toNat)) rhsPtr
                  have hm1' : (Eq m_ro ⋆ array64 stkPtr (ws.set sp.toNat rhsPtr) ⋆
                      cell64 spOutPtr sp0 ⋆ R) m1 := by sep_ac hm1
                  have hm1R : (Eq m_ro ⋆ (array64 stkPtr (ws.set sp.toNat rhsPtr) ⋆
                      cell64 spOutPtr sp0 ⋆ R)) m1 := by sep_ac hm1'
                  sym =>
                    fsteps_nogrp
                    ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcTl) hm1R ?_
                    fsteps_nogrp
                    · tactic => bv_omega
                    · tactic =>
                        have hsp1 : (sp + (1 : BitVec 64)).toNat = sp.toNat + 1 := by bv_omega
                        have hst1 : (steps + (1 : BitVec 32)).toNat = steps.toNat + 1 := by bv_omega
                        refine ⟨by omega, by omega, done ++ [rr], rest, ws.set sp.toNat rhsPtr,
                          by simp [hsplit], by simp [hwsL], by simp [hspEq]; omega, hrest,
                          fun k hk => by
                            rw [List.getElem?_set_ne (by omega)]; exact hpref k hk,
                          fun j p r hp hr => ?_, hm1'⟩
                        by_cases hj : j < done.length
                        · rw [List.getElem?_append_left hj] at hr
                          rw [List.getElem?_set_ne (by omega)] at hp
                          exact hdoneRo j p r hp hr
                        · have hjEq : j = done.length := by
                            have := (List.getElem?_eq_some_iff.mp hr).1
                            simp at this; omega
                          subst j
                          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hr
                          cases Option.some.inj hr
                          rw [← hspEq, List.getElem?_set_self (by omega)] at hp
                          cases Option.some.inj hp
                          exact hRhs

private theorem wp_call_ro_push_rec_rules {Γ : Env}
    (h : Γ.Has "lk_ro_push_rec_rules" lkRoPushRecRulesSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {rulesPtr stkPtr cap spOutPtr : Arg Val i64} {rules : List RoRecRuleVal}
    {ws : List (BitVec 64)} {sp0 : BitVec 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hr : RoRecRulesRep m_ro rulesPtr.val rules) (hwsL : ws.length = cap.val.toNat)
    (hcap8 : cap.val.toNat * 8 < 2 ^ 64) (hspLe : sp0.toNat ≤ cap.val.toNat)
    (hm : (Eq m_ro ⋆ array64 stkPtr.val ws ⋆ cell64 spOutPtr.val sp0 ⋆ F) m)
    (hk : ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (sp1 : BitVec 64) (m' : Mem 64),
      ws'.length = ws.length → (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → sp1.toNat = sp0.toNat + rules.length ∧ sp1.toNat ≤ cap.val.toNat ∧
        (∀ k, k < sp0.toNat → ws'[k]? = ws[k]?) ∧
        (∀ (j : Nat) (p : BitVec 64) (rr : RoRecRuleVal),
          ws'[sp0.toNat + j]? = some p → rules[j]? = some rr → RoExpr m_ro p rr.rhs)) →
      (Eq m_ro ⋆ array64 stkPtr.val ws' ⋆ cell64 spOutPtr.val sp1 ⋆ F) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "lk_ro_push_rec_rules" (as := [i64, i64, i64, i64]) (bs := [i32])
      (rulesPtr, stkPtr, cap, spOutPtr, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, rules, ws, sp0, F, hr, hwsL, hcap8, hspLe, hm, hk⟩

theorem lk_ro_push_cinfo_exprs_wp (Γ : Env)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hPushRec : Γ.Has "lk_ro_push_rec_rules" lkRoPushRecRulesSpec) :
    ∀ xs m Q X, lkRoPushCinfoExprsSpec xs m Q X →
      Func.wp Γ lk_ro_push_cinfo_exprs.body xs m Q X := by
  dsimp [lk_ro_push_cinfo_exprs]
  rintro ⟨ciPtr, stkPtr, cap, spOutPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, ci, thmValOpt, ws0, sp0, R, hci, hthm, hws0L, hcap8, hsp0Le, hm, hQ⟩
  unfold Func.wp lk_ro_push_cinfo_exprs_body; dsimp only
  obtain ⟨hdr, v, cvP, cv, h0, he, v0, ve, cv0, cve, hc0, hcv, hcvP, hrep, htagMatch⟩ :=
    roConstInfo_tag_cval hci
  rcases hrep with ⟨_, _, tyPtr, _, _, _, _, hcTy, _, _, hTy⟩
  have hmR : (Eq m_ro ⋆ (array64 stkPtr ws0 ⋆ cell64 spOutPtr sp0 ⋆ R)) m := by sep_ac hm
  have hmSp : (cell64 spOutPtr sp0 ⋆ (Eq m_ro ⋆ array64 stkPtr ws0 ⋆ R)) m := by sep_ac hm
  sym =>
    ftactic => refine wp_call_ro_obj_tag_ptr hTag h0 he hc0 hmR ?_
    fsteps_nogrp
    ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcv) hmR ?_
    fsteps_nogrp
    ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcvP) hmR ?_
    fsteps_nogrp
    ftactic => refine wp_load_cell64 hmSp ?_
    fsteps_nogrp
    · tactic => exact hQ 0#32 ws0 sp0 m rfl (Or.inl rfl) (fun h => by cases h) hm
    · ftactic =>
        have hspLt : sp0.toNat < cap.toNat := by bv_omega
        sym =>
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcTy) hmR ?_
          ftactic =>
            dsimp only [Arg.val]
            have ha0 : stkPtr + sp0 * (8 : BitVec 64) =
                stkPtr + BitVec.ofNat 64 (8 * sp0.toNat) := by
              rw [show (8 : BitVec 64) = 8#64 from rfl, bv64_mul8_eq sp0 (by omega)]
            have ⟨hok0, hm1⟩ := store_array64 (i := sp0.toNat) tyPtr (by omega)
              (by sep_ac hm : (array64 stkPtr ws0 ⋆ (Eq m_ro ⋆ cell64 spOutPtr sp0 ⋆ R)) m)
            refine ⟨by rw [ha0]; exact hok0, ?_⟩
            rw [ha0]
            let ws1 := ws0.set sp0.toNat tyPtr
            let m1 := storeMem m i64 (stkPtr + BitVec.ofNat 64 (8 * sp0.toNat)) tyPtr
            have hws1L : ws1.length = ws0.length := by simp [ws1]
            have hsp1Nat : (sp0 + 1#64).toNat = sp0.toNat + 1 := by bv_omega
            have hm1' : (Eq m_ro ⋆ array64 stkPtr ws1 ⋆ cell64 spOutPtr sp0 ⋆ R) m1 := by sep_ac hm1
            have hm1R : (Eq m_ro ⋆ (array64 stkPtr ws1 ⋆ cell64 spOutPtr sp0 ⋆ R)) m1 := by
              sep_ac hm1'
            have hsingleDone : ∀ (hsingle : roConstInfoDeclExprs ci thmValOpt = [cv.type]),
                ∀ m2, (Eq m_ro ⋆ array64 stkPtr ws1 ⋆ cell64 spOutPtr (sp0 + 1#64) ⋆ R) m2 →
                  Q (1#32, ()) m2 := by
              intro hs m2 hm2
              refine hQ 1#32 ws1 (sp0 + 1#64) m2 hws1L (Or.inr rfl) (fun _ => ?_) hm2
              rw [hs]; refine ⟨by simp [hsp1Nat], by omega, fun k hk => ?_, fun j p ex hp hex => ?_⟩
              · exact List.getElem?_set_ne (by omega)
              · have hj0 : j = 0 := by
                  have := (List.getElem?_eq_some_iff.mp hex).1; simp at this; omega
                subst j; simp only [List.getElem?_cons_zero, Option.some.injEq] at hex; subst hex
                rw [Nat.add_zero] at hp
                have hp' : ws1[sp0.toNat]? = some tyPtr :=
                  List.getElem?_set_self (by rw [hws0L]; exact hspLt)
                rw [hp'] at hp; cases Option.some.inj hp
                exact hTy
            cases ci with
            | defnInfo c val hints saf all =>
              rcases htagMatch with ⟨htag, rfl⟩
              rcases hci with ⟨_, v', _, valP, _, _, _, _, _, _, _, _, hcv', _, hcVal,
                _, _, _, _, hVal, _⟩
              rw [roCell64_det hcv' hcv] at hcVal
              rw [htag]
              sym =>
                fsteps_nogrp
                · tactic => exact hQ 0#32 ws1 sp0 m1 hws1L (Or.inl rfl) (fun h => by cases h) hm1'
                · ftactic =>
                    have hsp1Lt : (sp0 + 1#64).toNat < cap.toNat := by bv_omega
                    sym =>
                      fsteps_nogrp
                      ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcVal) hm1R ?_
                      ftactic =>
                        dsimp only [Arg.val]
                        have ha1 : stkPtr + (sp0 + (1 : BitVec 64)) * (8 : BitVec 64) =
                            stkPtr + BitVec.ofNat 64 (8 * (sp0 + 1#64).toNat) := by
                          rw [show (1 : BitVec 64) = 1#64 from rfl,
                            show (8 : BitVec 64) = 8#64 from rfl,
                            bv64_mul8_eq (sp0 + 1#64) (by omega)]
                        have ⟨hok1, hm2⟩ := store_array64 (i := (sp0 + 1#64).toNat) valP (by omega)
                          (by sep_ac hm1' :
                            (array64 stkPtr ws1 ⋆ (Eq m_ro ⋆ cell64 spOutPtr sp0 ⋆ R)) m1)
                        refine ⟨by rw [ha1]; exact hok1, ?_⟩
                        rw [ha1]
                        let ws2 := ws1.set (sp0 + 1#64).toNat valP
                        let m2 := storeMem m1 i64
                          (stkPtr + BitVec.ofNat 64 (8 * (sp0 + 1#64).toNat)) valP
                        have hm2S :
                            (cell64 spOutPtr sp0 ⋆ (Eq m_ro ⋆ array64 stkPtr ws2 ⋆ R)) m2 := by
                          sep_ac hm2
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_store_cell64 hm2S fun m3 hm3 => ?_
                            have hsp2Nat : (sp0 + 1#64 + 1#64).toNat = sp0.toNat + 2 := by bv_omega
                            refine hQ 1#32 ws2 (sp0 + 1#64 + 1#64) m3 (by simp [ws2, hws1L])
                              (Or.inr rfl) (fun _ => ?_) (by sep_ac hm3)
                            refine ⟨by simp [roConstInfoDeclExprs, hsp2Nat], by omega,
                              fun k hk => ?_, fun j p ex hp hex => ?_⟩
                            · dsimp only [ws2, ws1]
                              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                            · dsimp only [roConstInfoDeclExprs] at hex
                              rcases j with _ | _ | j'
                              · simp only [List.getElem?_cons_zero, Option.some.injEq] at hex
                                subst hex; dsimp only [ws2, ws1] at hp
                                rw [Nat.add_zero, List.getElem?_set_ne (by omega),
                                  List.getElem?_set_self (by omega)] at hp
                                cases Option.some.inj hp; exact hTy
                              · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                                  Option.some.injEq] at hex; subst hex
                                dsimp only [ws2] at hp
                                rw [← hsp1Nat, List.getElem?_set_self (by omega)] at hp
                                cases Option.some.inj hp; exact hVal
                              · simp at hex
            | thmInfo c =>
              rcases htagMatch with ⟨htag, rfl⟩
              obtain ⟨val, hopt, v', valP, hcv', hcVal, hVal⟩ := hthm cv rfl
              rw [roCell64_det hcv' hcv] at hcVal
              rw [htag]
              sym =>
                fsteps_nogrp
                · tactic => exact hQ 0#32 ws1 sp0 m1 hws1L (Or.inl rfl) (fun h => by cases h) hm1'
                · ftactic =>
                    have hsp1Lt : (sp0 + 1#64).toNat < cap.toNat := by bv_omega
                    sym =>
                      fsteps_nogrp
                      ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcVal) hm1R ?_
                      ftactic =>
                        dsimp only [Arg.val]
                        have ha1 : stkPtr + (sp0 + (1 : BitVec 64)) * (8 : BitVec 64) =
                            stkPtr + BitVec.ofNat 64 (8 * (sp0 + 1#64).toNat) := by
                          rw [show (1 : BitVec 64) = 1#64 from rfl,
                            show (8 : BitVec 64) = 8#64 from rfl,
                            bv64_mul8_eq (sp0 + 1#64) (by omega)]
                        have ⟨hok1, hm2⟩ := store_array64 (i := (sp0 + 1#64).toNat) valP (by omega)
                          (by sep_ac hm1' :
                            (array64 stkPtr ws1 ⋆ (Eq m_ro ⋆ cell64 spOutPtr sp0 ⋆ R)) m1)
                        refine ⟨by rw [ha1]; exact hok1, ?_⟩
                        rw [ha1]
                        let ws2 := ws1.set (sp0 + 1#64).toNat valP
                        let m2 := storeMem m1 i64
                          (stkPtr + BitVec.ofNat 64 (8 * (sp0 + 1#64).toNat)) valP
                        have hm2S :
                            (cell64 spOutPtr sp0 ⋆ (Eq m_ro ⋆ array64 stkPtr ws2 ⋆ R)) m2 := by
                          sep_ac hm2
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_store_cell64 hm2S fun m3 hm3 => ?_
                            have hsp2Nat : (sp0 + 1#64 + 1#64).toNat = sp0.toNat + 2 := by bv_omega
                            refine hQ 1#32 ws2 (sp0 + 1#64 + 1#64) m3 (by simp [ws2, hws1L])
                              (Or.inr rfl) (fun _ => ?_) (by sep_ac hm3)
                            refine ⟨by simp [roConstInfoDeclExprs, hopt, hsp2Nat], by omega,
                              fun k hk => ?_, fun j p ex hp hex => ?_⟩
                            · dsimp only [ws2, ws1]
                              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                            · simp only [roConstInfoDeclExprs, hopt] at hex
                              rcases j with _ | _ | j'
                              · simp only [List.getElem?_cons_zero, Option.some.injEq] at hex
                                subst hex; dsimp only [ws2, ws1] at hp
                                rw [Nat.add_zero, List.getElem?_set_ne (by omega),
                                  List.getElem?_set_self (by omega)] at hp
                                cases Option.some.inj hp; exact hTy
                              · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                                  Option.some.injEq] at hex; subst hex
                                dsimp only [ws2] at hp
                                rw [← hsp1Nat, List.getElem?_set_self (by omega)] at hp
                                cases Option.some.inj hp; exact hVal
                              · simp at hex
            | recInfo c all np ni nmo nmi rules k isU =>
              rcases htagMatch with ⟨htag, rfl⟩
              rcases hci with ⟨_, v', _, _, _, _, _, _, rulesP, _, _, _, _, _, _, hcv',
                _, _, _, _, _, _, hcRules, _, _, _, _, _, _, _, _, hRules⟩
              rw [roCell64_det hcv' hcv] at hcRules
              rw [htag]
              sym =>
                fsteps_nogrp
                ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcRules) (by fperm) ?_
                fsteps_nogrp
                ftactic =>
                  refine wp_call_ro_push_rec_rules (cap := Arg.var cap) (ws := ws1)
                    (sp0 := sp0 + 1#64) (F := R)
                    hPushRec hRules (by dsimp only [Arg.val]; omega)
                    (by dsimp only [Arg.val]; exact hcap8)
                    (by dsimp only [Arg.val]; omega)
                    (by subst_vars; fperm) ?_
                  intro r ws2 sp2 m3 hws2L hr01 hOk hm3
                  refine hQ r ws2 sp2 m3 (hws2L.trans hws1L) hr01 (fun hr1 => ?_) hm3
                  obtain ⟨hsp2Eq, hsp2Le, hpref2, hrrRo⟩ := hOk hr1
                  refine ⟨by simp [roConstInfoDeclExprs]; omega, hsp2Le, fun k hk => ?_,
                    fun j p ex hp hex => ?_⟩
                  · rw [hpref2 k (by omega)]; exact List.getElem?_set_ne (by omega)
                  · dsimp only [roConstInfoDeclExprs] at hex
                    rcases j with _ | j'
                    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hex; subst hex
                      rw [Nat.add_zero, hpref2 sp0.toNat (by omega)] at hp
                      have hp' : ws1[sp0.toNat]? = some tyPtr :=
                        List.getElem?_set_self (by rw [hws0L]; exact hspLt)
                      rw [hp'] at hp; cases Option.some.inj hp; exact hTy
                    · simp only [List.getElem?_cons_succ, List.getElem?_map] at hex
                      cases hrrG : rules[j']? with
                      | none => rw [hrrG] at hex; cases hex
                      | some rr =>
                        rw [hrrG] at hex; cases Option.some.inj hex
                        have hidx : sp0.toNat + (j' + 1) = (sp0 + 1#64).toNat + j' := by omega
                        rw [hidx] at hp
                        exact hrrRo j' p rr hp hrrG
            | axInfo c _ =>
              rcases htagMatch with ⟨htag, rfl⟩; rw [htag]
              sym => fsteps_nogrp; tactic => exact hsingleDone rfl _ (by subst_vars; fperm)
            | opaqueInfo c =>
              rcases htagMatch with ⟨htag, rfl⟩; rw [htag]
              sym => fsteps_nogrp; tactic => exact hsingleDone rfl _ (by subst_vars; fperm)
            | quotInfo c _ =>
              rcases htagMatch with ⟨htag, rfl⟩; rw [htag]
              sym => fsteps_nogrp; tactic => exact hsingleDone rfl _ (by subst_vars; fperm)
            | inductInfo c _ _ _ _ _ _ _ _ =>
              rcases htagMatch with ⟨htag, rfl⟩; rw [htag]
              sym => fsteps_nogrp; tactic => exact hsingleDone rfl _ (by subst_vars; fperm)
            | ctorInfo c _ _ _ _ _ =>
              rcases htagMatch with ⟨htag, rfl⟩; rw [htag]
              sym => fsteps_nogrp; tactic => exact hsingleDone rfl _ (by subst_vars; fperm)

end


/-! ## 5. Visited-Queue & `ConstantInfo` Metadata Name-Enqueuing `WP` Proofs -/

private theorem pgVisOk_append_one {m_ro : Mem 64} {visWs : List (BitVec 64)}
    {visLen : Nat} {visNms : List RoNameVal} {nmPtr : BitVec 64} {nm : RoNameVal}
    (h : PgVisOk m_ro visWs visLen visNms) (hlt : visLen < visWs.length)
    (hnmRo : RoName m_ro nmPtr nm) (hnmDep : nm.depth ≤ 64) :
    PgVisOk m_ro (visWs.set visLen nmPtr) (visLen + 1) (visNms ++ [nm]) := by
  rcases h with ⟨_, hLen, hRo⟩
  refine ⟨by simp; omega, by simp [hLen], fun k p y hk hp hy => ?_⟩
  by_cases hkl : k < visLen
  · rw [List.getElem?_set_ne (by omega)] at hp
    rw [List.getElem?_append_left (by omega)] at hy
    exact hRo k p y hkl hp hy
  · have hke : k = visLen := by omega
    subst k
    rw [List.getElem?_set_self hlt] at hp; cases Option.some.inj hp
    rw [List.getElem?_append_right (by omega), hLen, Nat.sub_self] at hy
    cases Option.some.inj hy
    exact ⟨hnmRo, hnmDep⟩

public section

theorem lk_ro_vis_enqueue_wp (Γ : Env)
    (hVisCont : Γ.Has "lk_ro_vis_contains" lkRoVisContainsSpec) :
    ∀ xs m Q X, lkRoVisEnqueueSpec xs m Q X → Func.wp Γ lk_ro_vis_enqueue.body xs m Q X := by
  dsimp [lk_ro_vis_enqueue]
  rintro ⟨visPtr, visCap, visLenOutPtr, nmPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, visWs, visLen0, visNms0, nm, R, hvisL, hvis8, hvisOk, hnmRo, hnmDep, hm, hQ⟩
  unfold Func.wp lk_ro_vis_enqueue_body; dsimp only
  have hmVl : (cell64 visLenOutPtr visLen0 ⋆ (Eq m_ro ⋆ array64 visPtr visWs ⋆ R)) m := by
    sep_ac hm
  sym =>
    ftactic => refine wp_load_cell64 hmVl ?_
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hVisCont
      dsimp only [lkRoVisContainsSpec, vals, Arg.val]
      refine ⟨m_ro, visWs, visNms0, nm, (cell64 visLenOutPtr visLen0 ⋆ R),
        hvisOk.1, by omega, hvisOk.2.1,
        fun k p knm hk hp hkn => (hvisOk.2.2 k p knm hk hp hkn).1,
        hnmRo, by sep_ac hm, ?_⟩
      intro r hrMem hr01
      rcases hr01 with rfl | rfl
      · refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
        refine wp_cmp_uge_vv_jnz
          (fun _ => hQ 0#32 visWs visLen0 visNms0 m rfl (Or.inl rfl) hvisOk
            ⟨[], by simp⟩ (fun h => by cases h) hm)
          (fun hvlLt => ?_)
        change wp Γ Q X (.store (rs := [i32]) (t := i64) (Arg.var nmPtr)
          (Arg.var (visPtr + visLen0 * (8 : BitVec 64))) _) m
        have ha : visPtr + visLen0 * (8 : BitVec 64) =
            visPtr + BitVec.ofNat 64 (8 * visLen0.toNat) := by
          rw [show (8 : BitVec 64) = 8#64 from rfl, bv64_mul8_eq visLen0 (by omega)]
        have ⟨hokS, hm1⟩ := store_array64 (i := visLen0.toNat) nmPtr (by omega)
          (by sep_ac hm :
            (array64 visPtr visWs ⋆ (Eq m_ro ⋆ cell64 visLenOutPtr visLen0 ⋆ R)) m)
        refine ⟨by rw [ha]; exact hokS, ?_⟩
        rw [ha]
        let visWs1 := visWs.set visLen0.toNat nmPtr
        let m1 := storeMem m i64 (visPtr + BitVec.ofNat 64 (8 * visLen0.toNat)) nmPtr
        have hm1Vl : (cell64 visLenOutPtr visLen0 ⋆
            (Eq m_ro ⋆ array64 visPtr visWs1 ⋆ R)) m1 := by sep_ac hm1
        change wp Γ Q X (.store (rs := [i32]) (t := i64) (Arg.var (visLen0 + 1#64))
          (Arg.var visLenOutPtr) (.ret (Arg.imm (t := i32) 1, ()))) m1
        refine wp_store_cell64 hm1Vl fun m2 hm2 => ?_
        have hvl1 : (visLen0 + 1#64).toNat = visLen0.toNat + 1 := by bv_omega
        exact hQ 1#32 visWs1 (visLen0 + 1#64) (visNms0 ++ [nm]) m2
          (by simp [visWs1]) (Or.inr rfl)
          (hvl1 ▸ pgVisOk_append_one hvisOk (by omega) hnmRo hnmDep)
          ⟨[nm], rfl⟩ (fun _ => by simp) (by sep_ac hm2)
      · sym =>
          fsteps
          tactic =>
            exact hQ 1#32 visWs visLen0 visNms0 m rfl (Or.inr rfl) hvisOk
              ⟨[], by simp⟩ (fun _ => hrMem rfl) hm

theorem wp_call_ro_vis_enqueue {Γ : Env}
    (h : Γ.Has "lk_ro_vis_enqueue" lkRoVisEnqueueSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {visPtr visCap visLenOutPtr nmPtr : Arg Val i64}
    {visWs : List (BitVec 64)} {visLen0 : BitVec 64}
    {visNms0 : List RoNameVal} {nm : RoNameVal} {k : Tup Val [i32] → Expr Val Cont rs}
    (hvisL : visWs.length = visCap.val.toNat) (hvis8 : visCap.val.toNat * 8 < 2 ^ 64)
    (hvisOk : PgVisOk m_ro visWs visLen0.toNat visNms0)
    (hnmRo : RoName m_ro nmPtr.val nm) (hnmDep : nm.depth ≤ 64)
    (hm : (Eq m_ro ⋆ array64 visPtr.val visWs ⋆ cell64 visLenOutPtr.val visLen0 ⋆ F) m)
    (hk : ∀ (r : BitVec 32) (visWs' : List (BitVec 64)) (visLen1 : BitVec 64)
      (visNms1 : List RoNameVal) (m' : Mem 64),
      visWs'.length = visWs.length → (r = 0#32 ∨ r = 1#32) →
      PgVisOk m_ro visWs' visLen1.toNat visNms1 →
      (∃ extra, visNms1 = visNms0 ++ extra) → (r = 1#32 → nm ∈ visNms1) →
      (Eq m_ro ⋆ array64 visPtr.val visWs' ⋆ cell64 visLenOutPtr.val visLen1 ⋆ F) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "lk_ro_vis_enqueue" (as := [i64, i64, i64, i64]) (bs := [i32])
      (visPtr, visCap, visLenOutPtr, nmPtr, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, visWs, visLen0, visNms0, nm, F, hvisL, hvis8, hvisOk, hnmRo, hnmDep, hm, hk⟩

theorem lk_ro_enqueue_name_list_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hEnq : Γ.Has "lk_ro_vis_enqueue" lkRoVisEnqueueSpec) :
    ∀ xs m Q X, lkRoEnqueueNameListSpec xs m Q X →
      Func.wp Γ lk_ro_enqueue_name_list.body xs m Q X := by
  dsimp [lk_ro_enqueue_name_list]
  rintro ⟨nms0, visPtr, visCap, visLenOutPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, nmList0, visWs0, visLen0, visNms0, R, hn0, hdep0, hvisL0, hvis8, hvisOk0, hm0, hQ⟩
  unfold Func.wp lk_ro_enqueue_name_list_body; dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      let Inv : Tup Val [i64, i32] → Mem 64 → Prop := fun (nms, steps, ()) m' =>
        steps.toNat ≤ 256 ∧
        ∃ (done rem : List RoNameVal) (visWs : List (BitVec 64)) (visLen : BitVec 64)
          (visNms : List RoNameVal),
          nmList0 = done ++ rem ∧
          visWs.length = visWs0.length ∧
          RoListName m_ro nms rem ∧
          PgVisOk m_ro visWs visLen.toNat visNms ∧
          (∃ extra, visNms = visNms0 ++ extra) ∧
          (∀ x ∈ done, x ∈ visNms) ∧
          (Eq m_ro ⋆ array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen ⋆ R) m'
      refine wp_loop_inv Inv (fun (_, steps, ()) _ => 256 - steps.toNat)
        (fun J hJ => ?_) (fun J (nms, steps, ()) m' hInv ih => ?_)
      · exact hJ (nms0, 0#32, ()) m
          ⟨Nat.zero_le _, [], nmList0, visWs0, visLen0, visNms0, rfl, rfl, hn0, hvisOk0,
           ⟨[], by simp⟩, (fun _ h => nomatch h), hm0⟩
      rcases hInv with
        ⟨hstLe, done, rem, visWs, visLen, visNms, hsplit, hvisL, hrem, hvisOk, hextra, hdone, hm'⟩
      clear hm0 hn0
      by_cases hstGe : 256 ≤ steps.toNat
      · have hult : steps.ult 256#32 = false := by unfold BitVec.ult; simp; omega
        cases rem with
        | nil =>
          have hn1 : nms = 1#64 := hrem; subst hn1
          have hdoneEq : done = nmList0 := by simpa using hsplit.symm
          subst hdoneEq
          sym =>
            fsteps
            tactic =>
              exact hQ 1#32 visWs visLen visNms m' hvisL (Or.inr rfl) hvisOk hextra
                (fun _ => hdone) hm'
        | cons x rest =>
          rcases hrem with ⟨_, _, _, _, hev, _⟩
          have hne1 : nms ≠ 1#64 := fun h => by rw [h] at hev; cases hev
          sym =>
            fsteps
            tactic =>
              exact hQ 0#32 visWs visLen visNms m' hvisL (Or.inl rfl) hvisOk hextra
                (fun h => by cases h) hm'
      have hstLt : steps.toNat < 256 := by omega
      have hult : steps.ult 256#32 = true := by unfold BitVec.ult; simpa using hstLt
      cases rem with
      | nil =>
        have hn1 : nms = 1#64 := hrem; subst hn1
        have hdoneEq : done = nmList0 := by simpa using hsplit.symm
        subst hdoneEq
        sym =>
          fsteps
          tactic =>
            exact hQ 1#32 visWs visLen visNms m' hvisL (Or.inr rfl) hvisOk hextra
              (fun _ => hdone) hm'
      | cons x rest =>
        rcases hrem with ⟨hdr, hdPtr, tlPtr, hne, hev, htag, hcH, hcHd, hcTl, hxRo, hrest⟩
        have hne1 : nms ≠ 1#64 := fun h => by rw [h] at hev; cases hev
        have hxDep : x.depth ≤ 64 := hdep0 x (by rw [hsplit]; simp)
        have hm'R : (Eq m_ro ⋆ (array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen ⋆ R)) m' := by
          sep_ac hm'
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm'R ?_; rw [htag]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcHd) hm'R ?_
          fsteps_nogrp
          ftactic =>
            refine wp_call_ro_vis_enqueue (visCap := Arg.var visCap) hEnq
              (by dsimp only [Arg.val]; omega) hvis8
              hvisOk hxRo hxDep hm' ?_
            intro r visWs1 visLen1 visNms1 m1 hvisL1 hr01 hvisOk1 hextra1 hxMem hm1
            have hextraC : ∃ extra, visNms1 = visNms0 ++ extra := by
              rcases hextra with ⟨e1, rfl⟩; rcases hextra1 with ⟨e2, rfl⟩
              exact ⟨e1 ++ e2, by simp [List.append_assoc]⟩
            rcases hr01 with rfl | rfl
            · sym =>
                fsteps
                tactic =>
                  exact hQ 0#32 visWs1 visLen1 visNms1 m1 (hvisL1.trans hvisL) (Or.inl rfl)
                    hvisOk1 hextraC (fun h => by cases h) hm1
            · have hm1R :
                  (Eq m_ro ⋆ (array64 visPtr visWs1 ⋆ cell64 visLenOutPtr visLen1 ⋆ R)) m1 := by
                sep_ac hm1
              sym =>
                fsteps_nogrp
                ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcTl) hm1R ?_
                fsteps_nogrp
                · tactic => bv_omega
                · tactic =>
                    have hst1 : (steps + (1 : BitVec 32)).toNat = steps.toNat + 1 := by bv_omega
                    refine ⟨by omega, done ++ [x], rest, visWs1, visLen1, visNms1,
                      by simp [hsplit], hvisL1.trans hvisL, hrest, hvisOk1, hextraC, ?_, hm1⟩
                    intro y hy
                    rcases List.mem_append.mp hy with hd | hx
                    · rcases hextra1 with ⟨e2, rfl⟩
                      exact List.mem_append_left _ (hdone y hd)
                    · rcases List.mem_singleton.mp hx with rfl
                      exact hxMem rfl

theorem wp_call_ro_enqueue_name_list {Γ : Env}
    (h : Γ.Has "lk_ro_enqueue_name_list" lkRoEnqueueNameListSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {nmsPtr visPtr visCap visLenOutPtr : Arg Val i64} {nms : List RoNameVal}
    {visWs : List (BitVec 64)} {visLen0 : BitVec 64} {visNms0 : List RoNameVal}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hn : RoListName m_ro nmsPtr.val nms) (hdep : ∀ nm ∈ nms, nm.depth ≤ 64)
    (hvisL : visWs.length = visCap.val.toNat) (hvis8 : visCap.val.toNat * 8 < 2 ^ 64)
    (hvisOk : PgVisOk m_ro visWs visLen0.toNat visNms0)
    (hm : (Eq m_ro ⋆ array64 visPtr.val visWs ⋆ cell64 visLenOutPtr.val visLen0 ⋆ F) m)
    (hk : ∀ (r : BitVec 32) (visWs' : List (BitVec 64)) (visLen1 : BitVec 64)
      (visNms1 : List RoNameVal) (m' : Mem 64),
      visWs'.length = visWs.length → (r = 0#32 ∨ r = 1#32) →
      PgVisOk m_ro visWs' visLen1.toNat visNms1 →
      (∃ extra, visNms1 = visNms0 ++ extra) → (r = 1#32 → ∀ nm ∈ nms, nm ∈ visNms1) →
      (Eq m_ro ⋆ array64 visPtr.val visWs' ⋆ cell64 visLenOutPtr.val visLen1 ⋆ F) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "lk_ro_enqueue_name_list" (as := [i64, i64, i64, i64]) (bs := [i32])
      (nmsPtr, visPtr, visCap, visLenOutPtr, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, nms, visWs, visLen0, visNms0, F, hn, hdep, hvisL, hvis8, hvisOk, hm, hk⟩

theorem lk_ro_enqueue_rec_ctors_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hEnq : Γ.Has "lk_ro_vis_enqueue" lkRoVisEnqueueSpec) :
    ∀ xs m Q X, lkRoEnqueueRecCtorsSpec xs m Q X →
      Func.wp Γ lk_ro_enqueue_rec_ctors.body xs m Q X := by
  dsimp [lk_ro_enqueue_rec_ctors]
  rintro ⟨rules0, visPtr, visCap, visLenOutPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, rList0, visWs0, visLen0, visNms0, R, hr0, hdep0, hvisL0, hvis8, hvisOk0, hm0, hQ⟩
  unfold Func.wp lk_ro_enqueue_rec_ctors_body; dsimp only
  sym =>
    fsteps_nogrp
    ftactic =>
      let Inv : Tup Val [i64, i32] → Mem 64 → Prop := fun (rules, steps, ()) m' =>
        steps.toNat ≤ 256 ∧
        ∃ (done rem : List RoRecRuleVal) (visWs : List (BitVec 64)) (visLen : BitVec 64)
          (visNms : List RoNameVal),
          rList0 = done ++ rem ∧
          visWs.length = visWs0.length ∧
          RoRecRulesRep m_ro rules rem ∧
          PgVisOk m_ro visWs visLen.toNat visNms ∧
          (∃ extra, visNms = visNms0 ++ extra) ∧
          (∀ rr ∈ done, rr.ctor ∈ visNms) ∧
          (Eq m_ro ⋆ array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen ⋆ R) m'
      refine wp_loop_inv Inv (fun (_, steps, ()) _ => 256 - steps.toNat)
        (fun J hJ => ?_) (fun J (rules, steps, ()) m' hInv ih => ?_)
      · exact hJ (rules0, 0#32, ()) m
          ⟨Nat.zero_le _, [], rList0, visWs0, visLen0, visNms0, rfl, rfl, hr0, hvisOk0,
           ⟨[], by simp⟩, (fun _ h => nomatch h), hm0⟩
      rcases hInv with
        ⟨hstLe, done, rem, visWs, visLen, visNms, hsplit, hvisL, hrem, hvisOk, hextra, hdone, hm'⟩
      clear hm0 hr0
      by_cases hstGe : 256 ≤ steps.toNat
      · have hult : steps.ult 256#32 = false := by unfold BitVec.ult; simp; omega
        cases rem with
        | nil =>
          have hr1 : rules = 1#64 := hrem; subst hr1
          have hdoneEq : done = rList0 := by simpa using hsplit.symm
          subst hdoneEq
          sym =>
            fsteps
            tactic =>
              exact hQ 1#32 visWs visLen visNms m' hvisL (Or.inr rfl) hvisOk hextra
                (fun _ => hdone) hm'
        | cons rr rest =>
          rcases hrem with ⟨_, _, _, _, hev, _⟩
          have hne1 : rules ≠ 1#64 := fun h => by rw [h] at hev; cases hev
          sym =>
            fsteps
            tactic =>
              exact hQ 0#32 visWs visLen visNms m' hvisL (Or.inl rfl) hvisOk hextra
                (fun h => by cases h) hm'
      have hstLt : steps.toNat < 256 := by omega
      have hult : steps.ult 256#32 = true := by unfold BitVec.ult; simpa using hstLt
      cases rem with
      | nil =>
        have hr1 : rules = 1#64 := hrem; subst hr1
        have hdoneEq : done = rList0 := by simpa using hsplit.symm
        subst hdoneEq
        sym =>
          fsteps
          tactic =>
            exact hQ 1#32 visWs visLen visNms m' hvisL (Or.inr rfl) hvisOk hextra
              (fun _ => hdone) hm'
      | cons rr rest =>
        rcases hrem with ⟨hdr, hdPtr, tlPtr, hne, hev, htag, hcH, hcHd, hcTl, hrr, hrest⟩
        have hne1 : rules ≠ 1#64 := fun h => by rw [h] at hev; cases hev
        rcases hrr with ⟨ctorPtr, _, _, hhdNe, hhdEv, hcCtor, _, _, hCtor, _⟩
        have hrrDep : rr.ctor.depth ≤ 64 := hdep0 rr (by rw [hsplit]; simp)
        have hm'R : (Eq m_ro ⋆ (array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen ⋆ R)) m' := by
          sep_ac hm'
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm'R ?_; rw [htag]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcHd) hm'R ?_
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hhdNe, hhdEv, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcCtor) hm'R ?_
          fsteps_nogrp
          ftactic =>
            refine wp_call_ro_vis_enqueue (visCap := Arg.var visCap) hEnq
              (by dsimp only [Arg.val]; omega) hvis8
              hvisOk hCtor hrrDep hm' ?_
            intro r visWs1 visLen1 visNms1 m1 hvisL1 hr01 hvisOk1 hextra1 hctMem hm1
            have hextraC : ∃ extra, visNms1 = visNms0 ++ extra := by
              rcases hextra with ⟨e1, rfl⟩; rcases hextra1 with ⟨e2, rfl⟩
              exact ⟨e1 ++ e2, by simp [List.append_assoc]⟩
            rcases hr01 with rfl | rfl
            · sym =>
                fsteps
                tactic =>
                  exact hQ 0#32 visWs1 visLen1 visNms1 m1 (hvisL1.trans hvisL) (Or.inl rfl)
                    hvisOk1 hextraC (fun h => by cases h) hm1
            · have hm1R :
                  (Eq m_ro ⋆ (array64 visPtr visWs1 ⋆ cell64 visLenOutPtr visLen1 ⋆ R)) m1 := by
                sep_ac hm1
              sym =>
                fsteps_nogrp
                ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcTl) hm1R ?_
                fsteps_nogrp
                · tactic => bv_omega
                · tactic =>
                    have hst1 : (steps + (1 : BitVec 32)).toNat = steps.toNat + 1 := by bv_omega
                    refine ⟨by omega, done ++ [rr], rest, visWs1, visLen1, visNms1,
                      by simp [hsplit], hvisL1.trans hvisL, hrest, hvisOk1, hextraC, ?_, hm1⟩
                    intro y hy
                    rcases List.mem_append.mp hy with hd | hx
                    · rcases hextra1 with ⟨e2, rfl⟩
                      exact List.mem_append_left _ (hdone y hd)
                    · rcases List.mem_singleton.mp hx with rfl
                      exact hctMem rfl

theorem wp_call_ro_enqueue_rec_ctors {Γ : Env}
    (h : Γ.Has "lk_ro_enqueue_rec_ctors" lkRoEnqueueRecCtorsSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {rulesPtr visPtr visCap visLenOutPtr : Arg Val i64} {rules : List RoRecRuleVal}
    {visWs : List (BitVec 64)} {visLen0 : BitVec 64} {visNms0 : List RoNameVal}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hr : RoRecRulesRep m_ro rulesPtr.val rules) (hdep : ∀ rr ∈ rules, rr.ctor.depth ≤ 64)
    (hvisL : visWs.length = visCap.val.toNat) (hvis8 : visCap.val.toNat * 8 < 2 ^ 64)
    (hvisOk : PgVisOk m_ro visWs visLen0.toNat visNms0)
    (hm : (Eq m_ro ⋆ array64 visPtr.val visWs ⋆ cell64 visLenOutPtr.val visLen0 ⋆ F) m)
    (hk : ∀ (r : BitVec 32) (visWs' : List (BitVec 64)) (visLen1 : BitVec 64)
      (visNms1 : List RoNameVal) (m' : Mem 64),
      visWs'.length = visWs.length → (r = 0#32 ∨ r = 1#32) →
      PgVisOk m_ro visWs' visLen1.toNat visNms1 →
      (∃ extra, visNms1 = visNms0 ++ extra) → (r = 1#32 → ∀ rr ∈ rules, rr.ctor ∈ visNms1) →
      (Eq m_ro ⋆ array64 visPtr.val visWs' ⋆ cell64 visLenOutPtr.val visLen1 ⋆ F) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "lk_ro_enqueue_rec_ctors" (as := [i64, i64, i64, i64]) (bs := [i32])
      (rulesPtr, visPtr, visCap, visLenOutPtr, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, rules, visWs, visLen0, visNms0, F, hr, hdep, hvisL, hvis8, hvisOk, hm, hk⟩

theorem lk_ro_enqueue_cinfo_names_wp (Γ : Env)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hEnq : Γ.Has "lk_ro_vis_enqueue" lkRoVisEnqueueSpec)
    (hEnqNms : Γ.Has "lk_ro_enqueue_name_list" lkRoEnqueueNameListSpec)
    (hEnqRec : Γ.Has "lk_ro_enqueue_rec_ctors" lkRoEnqueueRecCtorsSpec) :
    ∀ xs m Q X, lkRoEnqueueCinfoNamesSpec xs m Q X →
      Func.wp Γ lk_ro_enqueue_cinfo_names.body xs m Q X := by
  dsimp [lk_ro_enqueue_cinfo_names]
  rintro ⟨ciPtr, visPtr, visCap, visLenOutPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, ci, visWs, visLen0, visNms0, R, hci, hdep, hvisL, hvis8, hvisOk, hm, hQ⟩
  unfold Func.wp lk_ro_enqueue_cinfo_names_body; dsimp only
  obtain ⟨hdr, v, _, _, h0, he, _, _, _, _, hc0, hcv, _, _, htagMatch⟩ := roConstInfo_tag_cval hci
  have hmR : (Eq m_ro ⋆ (array64 visPtr visWs ⋆ cell64 visLenOutPtr visLen0 ⋆ R)) m := by sep_ac hm
  sym =>
    ftactic => refine wp_call_ro_obj_tag_ptr hTag h0 he hc0 hmR ?_
    fsteps_nogrp
    ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcv) hmR ?_
    ftactic =>
      cases ci with
      | inductInfo c np ni nn all ctors isRec isU isRefl =>
        rcases htagMatch with ⟨htag, rfl⟩
        rcases hci with ⟨_, v', _, _, _, allP, ctP, _, _, _, _, _, _, _, hcv',
          _, _, _, hcAll, hcCt, _, _, _, _, _, _, _, hAll, hCt, _⟩
        rw [roCell64_det hcv' hcv] at hcAll hcCt
        rw [htag]
        have hdepAll : ∀ nm ∈ all, nm.depth ≤ 64 :=
          fun nm h => hdep nm (List.mem_append_left _ h)
        have hdepCt : ∀ nm ∈ ctors, nm.depth ≤ 64 :=
          fun nm h => hdep nm (List.mem_append_right _ h)
        sym =>
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcAll) hmR ?_
          fsteps_nogrp
          ftactic =>
            refine wp_call_ro_enqueue_name_list (visCap := Arg.var visCap) hEnqNms hAll hdepAll
              hvisL hvis8 hvisOk hm ?_
            intro r1 visWs1 visLen1 visNms1 m1 hvisL1 hr101 hvisOk1 hex1 hallMem hm1
            rcases hr101 with rfl | rfl
            · sym =>
                fsteps
                tactic =>
                  exact hQ 0#32 visWs1 visLen1 visNms1 m1 hvisL1 (Or.inl rfl) hvisOk1 hex1
                    (fun h => by cases h) hm1
            · have hm1R :
                  (Eq m_ro ⋆ (array64 visPtr visWs1 ⋆ cell64 visLenOutPtr visLen1 ⋆ R)) m1 := by
                sep_ac hm1
              sym =>
                fsteps_nogrp
                ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcCt) hm1R ?_
                fsteps_nogrp
                ftactic =>
                  refine wp_call_ro_enqueue_name_list (visCap := Arg.var visCap) hEnqNms hCt hdepCt
                    (by dsimp only [Arg.val]; omega) hvis8 hvisOk1 hm1 ?_
                  intro r2 visWs2 visLen2 visNms2 m2 hvisL2 hr201 hvisOk2 hex2 hctMem hm2
                  have hexC : ∃ extra, visNms2 = visNms0 ++ extra := by
                    rcases hex1 with ⟨e1, rfl⟩; rcases hex2 with ⟨e2, rfl⟩
                    exact ⟨e1 ++ e2, by simp [List.append_assoc]⟩
                  exact hQ r2 visWs2 visLen2 visNms2 m2 (hvisL2.trans hvisL1) hr201 hvisOk2 hexC
                    (fun hr2 nm hnm => by
                      rcases List.mem_append.mp hnm with ha | hc
                      · rcases hex2 with ⟨e2, rfl⟩
                        exact List.mem_append_left _ (hallMem rfl nm ha)
                      · exact hctMem hr2 nm hc) hm2
      | ctorInfo c ind cidx np nf isU =>
        rcases htagMatch with ⟨htag, rfl⟩
        rcases hci with ⟨_, v', _, indP, _, _, _, _, _, _, _, _, _, hcv', _, hcInd,
          _, _, _, _, _, hInd, _⟩
        rw [roCell64_det hcv' hcv] at hcInd
        rw [htag]
        have hdepInd : ind.depth ≤ 64 := hdep ind List.mem_cons_self
        sym =>
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcInd) hmR ?_
          fsteps_nogrp
          ftactic =>
            refine wp_call_ro_vis_enqueue (visCap := Arg.var visCap) hEnq hvisL hvis8
              hvisOk hInd hdepInd hm ?_
            intro r visWs1 visLen1 visNms1 m1 hvisL1 hr01 hvisOk1 hex1 hindMem hm1
            exact hQ r visWs1 visLen1 visNms1 m1 hvisL1 hr01 hvisOk1 hex1
              (fun hr nm hnm => by
                rcases List.mem_singleton.mp hnm with rfl; exact hindMem hr) hm1
      | recInfo c all np ni nmo nmi rules k isU =>
        rcases htagMatch with ⟨htag, rfl⟩
        rcases hci with ⟨_, v', _, allP, _, _, _, _, rulesP, _, _, _, _, _, _, hcv',
          _, hcAll, _, _, _, _, hcRules, _, _, _, hAll, _, _, _, _, hRules⟩
        rw [roCell64_det hcv' hcv] at hcAll hcRules
        rw [htag]
        have hdepAll : ∀ nm ∈ all, nm.depth ≤ 64 :=
          fun nm h => hdep nm (List.mem_append_left _ h)
        have hdepRules : ∀ rr ∈ rules, rr.ctor.depth ≤ 64 :=
          fun rr h => hdep rr.ctor (List.mem_append_right _ (List.mem_map_of_mem h))
        sym =>
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcAll) hmR ?_
          fsteps_nogrp
          ftactic =>
            refine wp_call_ro_enqueue_name_list (visCap := Arg.var visCap) hEnqNms hAll hdepAll
              hvisL hvis8 hvisOk hm ?_
            intro r1 visWs1 visLen1 visNms1 m1 hvisL1 hr101 hvisOk1 hex1 hallMem hm1
            rcases hr101 with rfl | rfl
            · sym =>
                fsteps
                tactic =>
                  exact hQ 0#32 visWs1 visLen1 visNms1 m1 hvisL1 (Or.inl rfl) hvisOk1 hex1
                    (fun h => by cases h) hm1
            · have hm1R :
                  (Eq m_ro ⋆ (array64 visPtr visWs1 ⋆ cell64 visLenOutPtr visLen1 ⋆ R)) m1 := by
                sep_ac hm1
              sym =>
                fsteps_nogrp
                ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcRules) hm1R ?_
                fsteps_nogrp
                ftactic =>
                  refine wp_call_ro_enqueue_rec_ctors (visCap := Arg.var visCap) hEnqRec hRules
                    hdepRules (by dsimp only [Arg.val]; omega) hvis8 hvisOk1 hm1 ?_
                  intro r2 visWs2 visLen2 visNms2 m2 hvisL2 hr201 hvisOk2 hex2 hctMem hm2
                  have hexC : ∃ extra, visNms2 = visNms0 ++ extra := by
                    rcases hex1 with ⟨e1, rfl⟩; rcases hex2 with ⟨e2, rfl⟩
                    exact ⟨e1 ++ e2, by simp [List.append_assoc]⟩
                  exact hQ r2 visWs2 visLen2 visNms2 m2 (hvisL2.trans hvisL1) hr201 hvisOk2 hexC
                    (fun hr2 nm hnm => by
                      rcases List.mem_append.mp hnm with ha | hc
                      · rcases hex2 with ⟨e2, rfl⟩
                        exact List.mem_append_left _ (hallMem rfl nm ha)
                      · rcases List.mem_map.mp hc with ⟨rr, hrr, rfl⟩
                        exact hctMem hr2 rr hrr) hm2
      | axInfo _ _ | defnInfo _ _ _ _ _ | thmInfo _ | opaqueInfo _ | quotInfo _ _ =>
        rcases htagMatch with ⟨htag, rfl⟩
        rw [htag]
        sym =>
          fsteps
          tactic =>
            exact hQ 1#32 visWs visLen0 visNms0 m rfl (Or.inr rfl) hvisOk ⟨[], by simp⟩
              (fun _ _ h => nomatch h) hm

/-! ## 5. Shared Expression-Stack Scanner Helpers (`pg_scan_nonleaf_tail_wp`) -/

theorem roExprNamesDepthOk_app {d : BitVec 64} {a b : RoExprVal}
    (h : roExprNamesDepthOk (.app d a b)) :
    roExprNamesDepthOk a ∧ roExprNamesDepthOk b :=
  ⟨fun nm hm => h nm (List.mem_append_left _ hm), fun nm hm => h nm (List.mem_append_right _ hm)⟩

theorem roExprNamesDepthOk_lam {d : BitVec 64} {bi : BitVec 8} {nm : RoNameVal}
    {a b : RoExprVal} (h : roExprNamesDepthOk (.lam d bi nm a b)) :
    roExprNamesDepthOk a ∧ roExprNamesDepthOk b :=
  ⟨fun x hm => h x (List.mem_append_left _ hm), fun x hm => h x (List.mem_append_right _ hm)⟩

theorem roExprNamesDepthOk_forallE {d : BitVec 64} {bi : BitVec 8} {nm : RoNameVal}
    {a b : RoExprVal} (h : roExprNamesDepthOk (.forallE d bi nm a b)) :
    roExprNamesDepthOk a ∧ roExprNamesDepthOk b :=
  ⟨fun x hm => h x (List.mem_append_left _ hm), fun x hm => h x (List.mem_append_right _ hm)⟩

theorem roExprNamesDepthOk_letE {d : BitVec 64} {nd : BitVec 8} {nm : RoNameVal}
    {a b c : RoExprVal} (h : roExprNamesDepthOk (.letE d nd nm a b c)) :
    roExprNamesDepthOk a ∧ roExprNamesDepthOk b ∧ roExprNamesDepthOk c :=
  ⟨fun x hm => h x (List.mem_append_left _ (List.mem_append_left _ hm)),
   fun x hm => h x (List.mem_append_left _ (List.mem_append_right _ hm)),
   fun x hm => h x (List.mem_append_right _ hm)⟩

theorem roExprNamesDepthOk_proj {d : BitVec 64} {tnm : RoNameVal} {idx : Nat}
    {st : RoExprVal} (h : roExprNamesDepthOk (.proj d tnm idx st)) :
    tnm.depth ≤ 64 ∧ roExprNamesDepthOk st :=
  ⟨h tnm List.mem_cons_self, fun x hm => h x (List.mem_cons_of_mem _ hm)⟩

theorem pg_store_stk1 {Γ : Env} (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {stkPtr sp ePtr v : BitVec 64} {idx : BitVec 32} {stkWs : List (BitVec 64)}
    {k : Expr Val Cont rs}
    (hc : RoCell64 m_ro (ePtr + 8#64 + (idx.setWidth 64 <<< 3)) v)
    (hi : sp.toNat < stkWs.length) (hfit : stkWs.length * 8 < 2 ^ 64)
    (hm : (Eq m_ro ⋆ array64 stkPtr stkWs ⋆ F) m)
    (hk : ∀ m', (Eq m_ro ⋆ array64 stkPtr (stkWs.set sp.toNat v) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X
      (.let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var (t := i64) sp, Arg.imm (t := i64) 8, ()) } fun p0 =>
       .let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (t := i64) stkPtr, Arg.var (t := i64) p0.fst, ()) } fun p1 =>
       .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var (t := i64) ePtr, Arg.imm (t := i32) idx, ()) fun p2 =>
       .store (t := i64) (Arg.var (t := i64) p2.fst) (Arg.var (t := i64) p1.fst) k) m := by
  have hmR : (Eq m_ro ⋆ (array64 stkPtr stkWs ⋆ F)) m := by framecalc using hm
  change wp Γ Q X
    (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
      (Arg.var (t := i64) ePtr, Arg.imm (t := i32) idx, ()) fun p2 =>
     .store (t := i64) (Arg.var (t := i64) p2.fst)
       (Arg.var (t := i64) (stkPtr + sp * (8 : BitVec 64))) k) m
  refine wp_call_ro_ctor_get hGet hc hmR ?_
  have ha : stkPtr + sp * (8 : BitVec 64) = stkPtr + BitVec.ofNat 64 (8 * sp.toNat) := by
    rw [show (8 : BitVec 64) = 8#64 from rfl, bv64_mul8_eq sp (by omega)]
  have ⟨hok, hm1⟩ := store_array64 (i := sp.toNat) v hi
    (show (array64 stkPtr stkWs ⋆ (Eq m_ro ⋆ F)) m by framecalc using hm)
  refine ⟨by dsimp only [Arg.val]; rw [ha]; exact hok, ?_⟩
  dsimp only [Arg.val]; rw [ha]
  exact hk _ (by framecalc using hm1)

theorem pg_store_stk_off {Γ : Env} (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {stkPtr sp off ePtr v : BitVec 64} {idx : BitVec 32} {stkWs : List (BitVec 64)}
    {k : Expr Val Cont rs}
    (hc : RoCell64 m_ro (ePtr + 8#64 + (idx.setWidth 64 <<< 3)) v)
    (hi : (sp + off).toNat < stkWs.length) (hfit : stkWs.length * 8 < 2 ^ 64)
    (hm : (Eq m_ro ⋆ array64 stkPtr stkWs ⋆ F) m)
    (hk : ∀ m', (Eq m_ro ⋆ array64 stkPtr (stkWs.set (sp + off).toNat v) ⋆ F) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (t := i64) sp, Arg.imm (t := i64) off, ()) } fun pa =>
       .let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var (t := i64) pa.fst, Arg.imm (t := i64) 8, ()) } fun p0 =>
       .let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (t := i64) stkPtr, Arg.var (t := i64) p0.fst, ()) } fun p1 =>
       .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var (t := i64) ePtr, Arg.imm (t := i32) idx, ()) fun p2 =>
       .store (t := i64) (Arg.var (t := i64) p2.fst) (Arg.var (t := i64) p1.fst) k) m := by
  exact pg_store_stk1 hGet hc hi hfit hm hk

theorem pg_store_imm_off {Γ : Env}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {stkPtr sp off imm : BitVec 64} {stkWs : List (BitVec 64)} {k : Expr Val Cont rs}
    (hi : (sp + off).toNat < stkWs.length) (hfit : stkWs.length * 8 < 2 ^ 64)
    (hm : (Eq m_ro ⋆ array64 stkPtr stkWs ⋆ F) m)
    (hk : ∀ m', (Eq m_ro ⋆ array64 stkPtr (stkWs.set (sp + off).toNat imm) ⋆ F) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (t := i64) sp, Arg.imm (t := i64) off, ()) } fun pa =>
       .let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var (t := i64) pa.fst, Arg.imm (t := i64) 8, ()) } fun p0 =>
       .let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (t := i64) stkPtr, Arg.var (t := i64) p0.fst, ()) } fun p1 =>
       .store (t := i64) (Arg.imm (t := i64) imm) (Arg.var (t := i64) p1.fst) k) m := by
  have ha : stkPtr + (sp + off) * (8 : BitVec 64) =
      stkPtr + BitVec.ofNat 64 (8 * (sp + off).toNat) := by
    rw [show (8 : BitVec 64) = 8#64 from rfl, bv64_mul8_eq (sp + off) (by omega)]
  have ⟨hok, hm1⟩ := store_array64 (i := (sp + off).toNat) imm hi
    (show (array64 stkPtr stkWs ⋆ (Eq m_ro ⋆ F)) m by framecalc using hm)
  change wp Γ Q X (.store (t := i64) (Arg.imm (t := i64) imm)
    (Arg.var (t := i64) (stkPtr + (sp + off) * (8 : BitVec 64))) k) m
  refine ⟨by dsimp only [Arg.val]; rw [ha]; exact hok, ?_⟩
  dsimp only [Arg.val]; rw [ha]
  exact hk _ (by framecalc using hm1)

theorem wp_sub_ult_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {cap sp imm : BitVec 64} {eT eF : Expr Val Cont rs} {ok}
    (hle : sp.toNat ≤ cap.toNat)
    (hT : cap.toNat - sp.toNat < imm.toNat → wp Γ Q X eT m)
    (hF : sp.toNat + imm.toNat ≤ cap.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [i64])
      { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var cap, Arg.var sp, ()) } fun p =>
     .let_ (ts := [Ty.bool])
      { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool ok,
        args := (Arg.var p.fst, Arg.imm imm, ()) } fun q =>
     .jnz (Arg.var q.fst) eT eF) m := by
  have hsub : (cap - sp).toNat = cap.toNat - sp.toNat := by bv_omega
  change wp Γ Q X (.let_ (ts := [Ty.bool])
    { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool ok,
      args := (Arg.var (t := i64) (cap - sp), Arg.imm imm, ()) } fun q =>
    .jnz (Arg.var q.fst) eT eF) m
  exact wp_cmp_ult_jnz (fun h => hT (by omega)) (fun h => hF (by omega))

theorem wp_and_ne0_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {eT eF : Expr Val Cont rs} {ok}
    (hT : (a &&& b) ≠ 0#64 → wp Γ Q X eT m) (hF : (a &&& b) = 0#64 → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [i64])
      { sig := [i64, i64], code := OpCode.and i64, args := (Arg.var a, Arg.var b, ()) } fun p =>
     .let_ (ts := [Ty.bool])
      { sig := [i64, i64], code := OpCode.cmp .ne i64 Ty.bool ok,
        args := (Arg.var p.fst, Arg.imm 0, ()) } fun q =>
     .jnz (Arg.var q.fst) eT eF) m := by
  change wp Γ Q X (.let_ (ts := [Ty.bool])
    { sig := [i64, i64], code := OpCode.cmp .ne i64 Ty.bool ok,
      args := (Arg.var (t := i64) (a &&& b), Arg.imm 0, ()) } fun q =>
    .jnz (Arg.var q.fst) eT eF) m
  exact wp_cmp_ne_jnz hT hF

/-- Factored `letE`/`mdata`/`proj` tail step for `lk_ro_scan_expr_stk_wp`. -/
theorem pg_scan_nonleaf_tail_wp {Γ : Env}
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hEnq : Γ.Has "lk_ro_vis_enqueue" lkRoVisEnqueueSpec)
    {Q : Post [i64]} {X : XPost} {m_ro m' : Mem 64} {F : Mem 64 → Prop}
    {dataMask scPtr exprStk exprCap visBuf visCap visLen sp1 depth stepsNext ePtr : BitVec 64}
    {sW vW : List (BitVec 64)} {initE : List RoExprVal} {sI rest : List PgStkItem}
    {vN : List RoNameVal} {eVal : RoExprVal} {J : Cont [i64, i64, i64]}
    {ok8 ok8c ok8d ok10 ok10c ok11 ok11e ok11c}
    (hStk : PgStkItemsOk m_ro sW (sp1.toNat + 1) sI)
    (hVis : PgVisOk m_ro vW visLen.toNat vN)
    (hInv : pgScanInv dataMask initE depth.toNat sI vN)
    (hsplit : sI = rest ++ [.expr eVal]) (hrLen : rest.length = sp1.toNat)
    (heRo : RoExpr m_ro ePtr eVal) (heDep : roExprNamesDepthOk eVal)
    (hMaskOk : (eVal.data &&& dataMask) = 0#64)
    (hsL : sW.length = exprCap.toNat) (hs8 : exprCap.toNat * 8 < 2 ^ 64)
    (hvL : vW.length = visCap.toNat) (hv8 : visCap.toNat * 8 < 2 ^ 64)
    (hsp1Le : sp1.toNat ≤ exprCap.toNat)
    (hNotHead : pgExprTag eVal ≠ 0#32 ∧ pgExprTag eVal ≠ 1#32 ∧ pgExprTag eVal ≠ 2#32 ∧
      pgExprTag eVal ≠ 3#32 ∧ pgExprTag eVal ≠ 4#32 ∧ pgExprTag eVal ≠ 5#32 ∧
      pgExprTag eVal ≠ 6#32 ∧ pgExprTag eVal ≠ 7#32 ∧ pgExprTag eVal ≠ 9#32)
    (hm' : (Eq m_ro ⋆ cell64 (scPtr + 40#64) visLen ⋆
      array64 exprStk sW ⋆ array64 visBuf vW ⋆ F) m')
    (hFail : ∀ vLen' vW' vN' m1,
      vW'.length = vW.length → PgVisOk m_ro vW' vLen'.toNat vN' →
      (∃ extra, vN' = vN ++ extra) →
      (Eq m_ro ⋆ cell64 (scPtr + 40#64) vLen' ⋆
        array64 exprStk sW ⋆ array64 visBuf vW' ⋆ F) m1 →
      Q (stepsNext, ()) m1)
    (hJump : ∀ (spN depthN vLen' : BitVec 64) (sW' vW' : List (BitVec 64))
      (sI' : List PgStkItem) (vN' : List RoNameVal) (mN : Mem 64),
      spN.toNat ≤ exprCap.toNat → sW'.length = sW.length → vW'.length = vW.length →
      PgStkItemsOk m_ro sW' spN.toNat sI' → PgVisOk m_ro vW' vLen'.toNat vN' →
      (∃ extra, vN' = vN ++ extra) → pgScanInv dataMask initE depthN.toNat sI' vN' →
      (Eq m_ro ⋆ cell64 (scPtr + 40#64) vLen' ⋆
        array64 exprStk sW' ⋆ array64 visBuf vW' ⋆ F) mN →
      J (stepsNext, spN, depthN, ()) mN) :
    let tag := pgExprTag eVal
    wp Γ Q X
      (.let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok8,
          args := (Arg.var tag, Arg.imm 8, ()) } fun p8 =>
       .jnz (Arg.var p8.fst)
         (.let_ (ts := [i64])
           { sig := [i64, i64], code := OpCode.sub i64,
             args := (Arg.var exprCap, Arg.var sp1, ()) } fun ps =>
          .let_ (ts := [Ty.bool])
           { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool ok8c,
             args := (Arg.var ps.fst, Arg.imm 4, ()) } fun pc =>
          .jnz (Arg.var pc.fst) (.ret (Arg.var stepsNext, ()))
           (.let_ (ts := [Ty.bool])
             { sig := [i64, i64], code := OpCode.cmp .eq i64 Ty.bool ok8d,
               args := (Arg.var depth, Arg.imm 0xFFFFFFFFFFFFFFFF, ()) } fun pd =>
            .jnz (Arg.var pd.fst) (.ret (Arg.var stepsNext, ()))
             (.let_ (ts := [i64])
               { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
              .let_ (ts := [i64])
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
              .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                (Arg.var ePtr, Arg.imm 1, ()) fun v0 =>
              .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
               (.let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var sp1, Arg.imm 1, ()) } fun b0 =>
                .let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var b0.fst, Arg.imm 8, ()) } fun b1 =>
                .let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var exprStk, Arg.var b1.fst, ()) } fun b2 =>
                .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                  (Arg.var ePtr, Arg.imm 2, ()) fun v1 =>
                .store (t := i64) (Arg.var v1.fst) (Arg.var b2.fst)
                 (.let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var sp1, Arg.imm 2, ()) } fun c0 =>
                  .let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var c0.fst, Arg.imm 8, ()) } fun c1 =>
                  .let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var exprStk, Arg.var c1.fst, ()) } fun c2 =>
                  .store (t := i64) (Arg.imm 1) (Arg.var c2.fst)
                   (.let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var sp1, Arg.imm 3, ()) } fun d0 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var d0.fst, Arg.imm 8, ()) } fun d1 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var exprStk, Arg.var d1.fst, ()) } fun d2 =>
                    .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                      (Arg.var ePtr, Arg.imm 3, ()) fun v2 =>
                    .store (t := i64) (Arg.var v2.fst) (Arg.var d2.fst)
                     (.let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var sp1, Arg.imm 4, ()) } fun spN =>
                      .let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var depth, Arg.imm 1, ()) } fun depthN =>
                      .jump J (Arg.var stepsNext, Arg.var spN.fst, Arg.var depthN.fst,
                        ()))))))))
        (.let_ (ts := [Ty.bool])
          { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok10,
            args := (Arg.var tag, Arg.imm 10, ()) } fun p10 =>
         .jnz (Arg.var p10.fst)
           (.let_ (ts := [Ty.bool])
             { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool ok10c,
               args := (Arg.var sp1, Arg.var exprCap, ()) } fun pc =>
            .jnz (Arg.var pc.fst) (.ret (Arg.var stepsNext, ()))
             (.let_ (ts := [i64])
               { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
              .let_ (ts := [i64])
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
              .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                (Arg.var ePtr, Arg.imm 1, ()) fun v0 =>
              .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
               (.let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var sp1, Arg.imm 1, ()) } fun spN =>
                .jump J (Arg.var stepsNext, Arg.var spN.fst, Arg.var depth, ()))))
           (.let_ (ts := [Ty.bool])
             { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok11,
               args := (Arg.var tag, Arg.imm 11, ()) } fun p11 =>
            .jnz (Arg.var p11.fst)
              (.let_ (ts := [i64])
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var scPtr, Arg.imm 40, ()) } fun pvl =>
               .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                 (Arg.var ePtr, Arg.imm 0, ()) fun ptnm =>
               .call "lk_ro_vis_enqueue" (as := [i64, i64, i64, i64]) (bs := [i32])
                 (Arg.var visBuf, Arg.var visCap, Arg.var pvl.fst, Arg.var ptnm.fst, ())
                 fun pr =>
               .let_ (ts := [Ty.bool])
                { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok11e,
                  args := (Arg.var pr.fst, Arg.imm 0, ()) } fun pq =>
               .jnz (Arg.var pq.fst) (.ret (Arg.var stepsNext, ()))
                (.let_ (ts := [Ty.bool])
                  { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool ok11c,
                    args := (Arg.var sp1, Arg.var exprCap, ()) } fun pc =>
                 .jnz (Arg.var pc.fst) (.ret (Arg.var stepsNext, ()))
                  (.let_ (ts := [i64])
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
                   .let_ (ts := [i64])
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
                   .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                     (Arg.var ePtr, Arg.imm 2, ()) fun v0 =>
                   .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
                    (.let_ (ts := [i64])
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var sp1, Arg.imm 1, ()) } fun spN =>
                     .jump J (Arg.var stepsNext, Arg.var spN.fst, Arg.var depth, ())))))
              (.ret (Arg.var stepsNext, ()))))) m' := by
  have hFail0 : Q (stepsNext, ()) m' := hFail visLen vW vN m' rfl hVis ⟨[], by simp⟩ hm'
  have hmStk : (Eq m_ro ⋆ array64 exprStk sW ⋆
      (cell64 (scPtr + 40#64) visLen ⋆ array64 visBuf vW ⋆ F)) m' := by framecalc using hm'
  cases eVal with
  | bvar _ _ => exact absurd rfl hNotHead.1
  | fvar _ _ => exact absurd rfl hNotHead.2.1
  | mvar _ _ => exact absurd rfl hNotHead.2.2.1
  | sort _ _ => exact absurd rfl hNotHead.2.2.2.1
  | const _ _ _ => exact absurd rfl hNotHead.2.2.2.2.1
  | app _ _ _ => exact absurd rfl hNotHead.2.2.2.2.2.1
  | lam _ _ _ _ _ => exact absurd rfl hNotHead.2.2.2.2.2.2.1
  | forallE _ _ _ _ _ => exact absurd rfl hNotHead.2.2.2.2.2.2.2.1
  | lit _ _ => exact absurd rfl hNotHead.2.2.2.2.2.2.2.2
  | letE dE nd bnm ty val bd =>
    rcases heRo with ⟨_, p1, p2, p3, _, _, hc1, hc2, hc3, _, _, hty, hval, hbd⟩
    obtain ⟨hd1, hd2, hd3⟩ := roExprNamesDepthOk_letE heDep
    refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
    refine wp_sub_ult_jnz hsp1Le (fun _ => hFail0) (fun hcap4 => ?_)
    refine wp_cmp_eq_jnz (fun _ => hFail0) (fun hdNoOv => ?_)
    have h4n : (4 : BitVec 64).toNat = 4 := rfl
    have hsp1A1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    have hsp1A2 : (sp1 + 2#64).toNat = sp1.toNat + 2 := by bv_omega
    have hsp1A3 : (sp1 + 3#64).toNat = sp1.toNat + 3 := by bv_omega
    have hsp1A4 : (sp1 + 4#64).toNat = sp1.toNat + 4 := by bv_omega
    have hdNext : (depth + 1#64).toNat = depth.toNat + 1 := by
      have hneMax : depth.toNat ≠ 0xFFFFFFFFFFFFFFFF := fun h =>
        hdNoOv (BitVec.eq_of_toNat_eq h)
      bv_omega
    refine pg_store_stk1 hGet (roCell64_off hc1) (by omega) (by omega) hmStk fun m1 hm1 => ?_
    refine pg_store_stk_off (off := 1#64) hGet (roCell64_off hc2)
      (by simp; omega) (by simp; omega) hm1 fun m2 hm2 => ?_
    refine pg_store_imm_off (off := 2#64) (imm := 1#64)
      (by simp; omega) (by simp; omega) hm2 fun m3 hm3 => ?_
    refine pg_store_stk_off (off := 3#64) hGet (roCell64_off hc3)
      (by simp; omega) (by simp; omega) hm3 fun m4 hm4 => ?_
    rw [hsp1A1, hsp1A2, hsp1A3] at hm4
    exact hJump (sp1 + 4#64) (depth + 1#64) visLen _ vW
      (rest ++ [.expr ty, .expr val, .popDepth, .expr bd]) vN m4 (by omega) (by simp) rfl
      (hsp1A4 ▸ pgStkItemsOk_replace_four (c1 := .expr ty) (c2 := .expr val)
        (c3 := .popDepth) (c4 := .expr bd) hStk (by omega) hsplit hrLen
        ⟨hty, hd1⟩ ⟨hval, hd2⟩ rfl ⟨hbd, hd3⟩)
      hVis ⟨[], by simp⟩
      (pgScanInv_replace (hsplit ▸ hInv) ⟨[], by simp⟩ fun S _ hch => by
        rw [hdNext] at hch
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          pgScanItemsOk, Nat.add_sub_cancel] at hch
        obtain ⟨hbdS, hbdC, _, hvalS, hvalC, htyS, htyC, hrest⟩ := hch
        refine ⟨⟨hMaskOk, htyS, hvalS, hbdS⟩, fun x hx => ?_, hrest⟩
        rcases List.mem_append.mp hx with h12 | h3m
        · exact (List.mem_append.mp h12).elim (htyC x) (hvalC x)
        · exact hbdC x h3m)
      (by framecalc using hm4)
  | mdata dM inner =>
    rcases heRo with ⟨p1, _, _, _, hc1, hinner⟩
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h))
    refine wp_cmp_uge_vv_jnz (fun _ => hFail0) (fun hlt => ?_)
    have hsp1A1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    refine pg_store_stk1 hGet (roCell64_off hc1) (by omega) (by omega) hmStk fun m1 hm1 => ?_
    exact hJump (sp1 + 1#64) depth visLen _ vW (rest ++ [.expr inner]) vN m1
      (by omega) (by simp) rfl
      (hsp1A1 ▸ pgStkItemsOk_replace_one (c1 := .expr inner) hStk hsplit hrLen ⟨hinner, heDep⟩)
      hVis ⟨[], by simp⟩
      (pgScanInv_replace (hsplit ▸ hInv) ⟨[], by simp⟩ fun S _ hch => by
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          pgScanItemsOk] at hch
        obtain ⟨hiS, hiC, hrest⟩ := hch
        exact ⟨⟨hMaskOk, hiS⟩, hiC, hrest⟩)
      (by framecalc using hm1)
  | proj dP tnm idx st =>
    rcases heRo with ⟨p0, _, p2, _, hc0, _, hc2, htnm, _, hst⟩
    obtain ⟨htnmDep, hstDep⟩ := roExprNamesDepthOk_proj heDep
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)))
    have hmRo : (Eq m_ro ⋆ (cell64 (scPtr + 40#64) visLen ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ F)) m' := by framecalc using hm'
    change wp Γ Q X (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
      (Arg.var ePtr, Arg.imm 0, ()) _) m'
    refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmRo ?_
    refine wp_call_ro_vis_enqueue (visCap := Arg.var visCap)
      (visLenOutPtr := Arg.var (scPtr + 40#64)) (F := array64 exprStk sW ⋆ F)
      hEnq hvL hv8 hVis htnm htnmDep (by framecalc using hm') ?_
    intro r vW1 vLen1 vN1 m1 hvL1 hr01 hVis1 hex1 htnmMem hm1
    rcases hr01 with rfl | rfl
    · exact wp_cmp_eq_jnz (fun _ => hFail vLen1 vW1 vN1 m1 hvL1 hVis1 hex1 (by framecalc using hm1))
        (fun h => absurd rfl h)
    · refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
      refine wp_cmp_uge_vv_jnz
        (fun _ => hFail vLen1 vW1 vN1 m1 hvL1 hVis1 hex1 (by framecalc using hm1)) (fun hlt => ?_)
      have hsp1A1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
      have hm1Stk : (Eq m_ro ⋆ array64 exprStk sW ⋆
          (cell64 (scPtr + 40#64) vLen1 ⋆ array64 visBuf vW1 ⋆ F)) m1 := by framecalc using hm1
      refine pg_store_stk1 hGet (roCell64_off hc2) (by omega) (by omega) hm1Stk fun m2 hm2 => ?_
      exact hJump (sp1 + 1#64) depth vLen1 _ vW1 (rest ++ [.expr st]) vN1 m2
        (by omega) (by simp) hvL1
        (hsp1A1 ▸ pgStkItemsOk_replace_one (c1 := .expr st) hStk hsplit hrLen ⟨hst, hstDep⟩)
        hVis1 hex1
        (pgScanInv_replace (hsplit ▸ hInv) hex1 fun S hsub hch => by
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            pgScanItemsOk] at hch
          obtain ⟨hsS, hsC, hrest⟩ := hch
          refine ⟨⟨hMaskOk, hsS⟩, fun x hx => ?_, hrest⟩
          rcases List.mem_cons.mp hx with rfl | hstM
          · exact hsub _ (htnmMem rfl)
          · exact hsC x hstM)
        (by framecalc using hm2)

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
