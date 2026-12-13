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
       | .quotInfo c => hdrTag hdr = 4#32 ∧ cv = c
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
  | quotInfo cv =>
    rcases h with ⟨hdr, v, cvP, h0, he, ht, v0, ve, hc0, hcv, hcvP, hrep⟩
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

/-! ### Pure Continuation-Style DFS Invariant for `RoExprClosedStd3` -/

@[expose] def pgAllOkOn (S : List RoNameVal) (e : RoExprVal) : Prop :=
  roExprNoFVarMVar e ∧ ∀ nm ∈ roExprConsts e, nm ∈ S

structure pgInvPure (pe : RoProofEnv) (proofVal : RoExprVal)
    (visNms : List RoNameVal) (stkExprs : List RoExprVal) : Prop where
  visHead : ∀ nm ∈ visNms,
    ∃ ci, roEnvFindPure pe.base nm = some ci ∧
      roConstInfoIsSafeDecl ci = true ∧
      (∀ cv isU, ci = .axInfo cv isU → roNameIsStd3AxiomPure nm = true)
  close : ∀ (S : List RoNameVal),
    (∀ nm ∈ visNms, nm ∈ S) →
    (∀ e ∈ stkExprs, pgAllOkOn S e) →
    pgAllOkOn S proofVal ∧
    ∀ nm ∈ visNms, ∀ ci, roEnvFindPure pe.base nm = some ci →
      ∀ e ∈ roProofEnvDeclExprs pe nm ci, pgAllOkOn S e

private theorem bv64_shr_mod64 (w : BitVec 64) {n : Nat} (hn : n < 64) :
    w >>> (n % 64) = w >>> (BitVec.ofNat 64 n) := by
  rw [Nat.mod_eq_of_lt hn, BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

theorem pgInvPure_init (pe : RoProofEnv) (proofVal : RoExprVal) :
    pgInvPure pe proofVal [] [proofVal] :=
  { visHead := fun _ h => nomatch h
    close := fun _ _ hstk =>
      ⟨hstk proofVal List.mem_cons_self, fun _ h => nomatch h⟩ }

theorem pgInvPure_finish {pe : RoProofEnv} {proofVal : RoExprVal}
    {visNms : List RoNameVal} (h : pgInvPure pe proofVal visNms []) :
    RoExprClosedStd3 pe proofVal := by
  obtain ⟨hProof, hVisExprs⟩ := h.close visNms (fun _ hx => hx) (fun _ hx => nomatch hx)
  have hReachMem : ∀ a b, RoConstReach pe a b → a ∈ visNms → b ∈ visNms := by
    intro a b hr
    induction hr with
    | refl _ => exact id
    | step hstep _ ih =>
      intro ha
      rcases hstep with ⟨ci, hfind, e, heMem, hbMem⟩
      exact ih ((hVisExprs _ ha ci hfind e heMem).2 _ hbMem)
  refine ⟨hProof.1, fun nm hreach => ?_⟩
  rcases hreach with ⟨nm0, hnm0Mem, hr⟩
  have hnmVis : nm ∈ visNms := hReachMem nm0 nm hr (hProof.2 nm0 hnm0Mem)
  obtain ⟨ci, hfind, hsafe, hax⟩ := h.visHead nm hnmVis
  exact ⟨ci, hfind, hsafe, hax, fun e he => (hVisExprs nm hnmVis ci hfind e he).1⟩

theorem pgInvPure_pop_ok {pe : RoProofEnv} {proofVal : RoExprVal}
    {visNms : List RoNameVal} {rest : List RoExprVal} {e : RoExprVal}
    (h : pgInvPure pe proofVal visNms (rest ++ [e]))
    (hok : ∀ S, (∀ nm ∈ visNms, nm ∈ S) → pgAllOkOn S e) :
    pgInvPure pe proofVal visNms rest := by
  refine ⟨h.visHead, fun S hsub hstk => h.close S hsub fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hr | he
  · exact hstk x hr
  · rcases List.mem_singleton.mp he with rfl
    exact hok S hsub

theorem pgInvPure_replace {pe : RoProofEnv} {proofVal : RoExprVal}
    {visNms : List RoNameVal} {rest children : List RoExprVal} {e : RoExprVal}
    (h : pgInvPure pe proofVal visNms (rest ++ [e]))
    (hstep : ∀ S, (∀ c ∈ children, pgAllOkOn S c) → pgAllOkOn S e) :
    pgInvPure pe proofVal visNms (rest ++ children) := by
  refine ⟨h.visHead, fun S hsub hstk => h.close S hsub fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hr | he
  · exact hstk x (List.mem_append_left _ hr)
  · rcases List.mem_singleton.mp he with rfl
    exact hstep S fun c hc => hstk c (List.mem_append_right _ hc)

theorem pgInvPure_expand_const {pe : RoProofEnv} {proofVal : RoExprVal}
    {visNms : List RoNameVal} {rest : List RoExprVal} {d : BitVec 64} {nm : RoNameVal}
    {us : List RoLevelVal} {ci : RoConstInfoVal}
    (h : pgInvPure pe proofVal visNms (rest ++ [.const d nm us]))
    (hfind : roEnvFindPure pe.base nm = some ci)
    (hsafe : roConstInfoIsSafeDecl ci = true)
    (hax : ∀ cv isU, ci = .axInfo cv isU → roNameIsStd3AxiomPure nm = true) :
    pgInvPure pe proofVal (visNms ++ [nm]) (rest ++ roProofEnvDeclExprs pe nm ci) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hv | hnm
    · exact h.visHead x hv
    · rcases List.mem_singleton.mp hnm with rfl
      exact ⟨ci, hfind, hsafe, hax⟩
  · intro S hsub' hstk'
    have hsub : ∀ x ∈ visNms, x ∈ S := fun x hx => hsub' x (List.mem_append_left _ hx)
    have hnmS : nm ∈ S := hsub' nm (List.mem_append_right _ List.mem_cons_self)
    have hprev := h.close S hsub fun x hx => by
      rcases List.mem_append.mp hx with hr | he
      · exact hstk' x (List.mem_append_left _ hr)
      · rcases List.mem_singleton.mp he with rfl
        exact ⟨trivial, fun y hy => by rcases List.mem_singleton.mp hy with rfl; exact hnmS⟩
    refine ⟨hprev.1, fun x hx ci' hfind' e he => ?_⟩
    rcases List.mem_append.mp hx with hv | hnm
    · exact hprev.2 x hv ci' hfind' e he
    · rcases List.mem_singleton.mp hnm with rfl
      rw [hfind] at hfind'; cases Option.some.inj hfind'
      exact hstk' e (List.mem_append_right _ he)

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

/-! ## 3. `lk_ro_cinfo_is_safe_decl_wp` & `lk_ro_vis_contains_wp` -/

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
    (hStd3 : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec) :
    ∀ xs m Q X, lkRoCinfoIsSafeDeclSpec xs m Q X →
      Func.wp Γ lk_ro_cinfo_is_safe_decl.body xs m Q X := by
  dsimp [lk_ro_cinfo_is_safe_decl]
  rintro ⟨ciPtr, ⟨⟩⟩ m Q X ⟨m_ro, ci, R, hci, hm, hQ⟩
  unfold Func.wp lk_ro_cinfo_is_safe_decl_body; dsimp only
  obtain ⟨hdr, v, cvP, cv, h0, he, v0, ve, cv0, cve, hc0, hcv, hcvP, hrep, htagMatch⟩ :=
    roConstInfo_tag_cval hci
  sym =>
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr h0, he, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    fsteps_nogrp
    ftactic => refine wp_call_ro_obj_tag_ptr hTag h0 he hc0 hm ?_
    ftactic =>
      cases ci with
      | axInfo c isU =>
        rcases htagMatch with ⟨htag, rfl⟩
        rcases hci with ⟨_, v', cvP', _, _, _, _, _, _, hcv', hcvP', hisU, hrep'⟩
        rw [roCell64_det hcv' hcv] at hisU hcvP'
        rw [roCell64_det hcvP' hcvP] at hrep'
        rcases hrep' with ⟨nmP, _, _, _, _, hcnm, _, _, hNm, _⟩
        rw [htag]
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
            simp only [Arg.val, bne_iff_ne.mpr cv0, cve, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off hisU) hm ?_
          ftactic =>
            by_cases hu0 : isU = 0#8
            · subst hu0
              simp only [roConstInfoIsSafeDecl, beq_self_eq_true, Bool.true_and] at hQ
              sym =>
                fsteps_nogrp
                ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcnm) hm ?_
                fsteps_nogrp
                ftactic => exact wp_call_ro_name_is_std3_axiom hStd3 hNm hm hQ
            · have hne32 : isU.setWidth 32 ≠ 0#32 := fun h => hu0 (by bv_omega)
              simp only [roConstInfoIsSafeDecl, beq_false_of_ne hu0, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte] at hQ
              sym => fsteps
      | defnInfo c val hints saf all =>
        rcases htagMatch with ⟨htag, rfl⟩
        rcases hci with ⟨_, v', _, _, _, _, _, _, _, _, _, _, hcv', _, _, _, _, hsaf, _⟩
        rw [roCell64_det hcv' hcv] at hsaf
        rw [htag]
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
            simp only [Arg.val, bne_iff_ne.mpr cv0, cve, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off hsaf) hm ?_
          ftactic =>
            by_cases hs1 : saf = 1#8
            · subst hs1
              simp only [roConstInfoIsSafeDecl, beq_self_eq_true, ↓reduceIte] at hQ
              sym => fsteps
            · have hne32 : saf.setWidth 32 ≠ 1#32 := fun h => hs1 (by bv_omega)
              simp only [roConstInfoIsSafeDecl, beq_false_of_ne hs1, Bool.false_eq_true,
                ↓reduceIte] at hQ
              sym => fsteps
      | thmInfo c =>
        rcases htagMatch with ⟨htag, rfl⟩
        rw [htag]; simp only [roConstInfoIsSafeDecl, ↓reduceIte] at hQ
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
            simp only [Arg.val, bne_iff_ne.mpr cv0, cve, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps
      | opaqueInfo c =>
        rcases htagMatch with ⟨htag, rfl⟩
        rw [htag]; simp only [roConstInfoIsSafeDecl, Bool.false_eq_true, ↓reduceIte] at hQ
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
            simp only [Arg.val, bne_iff_ne.mpr cv0, cve, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps
      | quotInfo c =>
        rcases htagMatch with ⟨htag, rfl⟩
        rw [htag]; simp only [roConstInfoIsSafeDecl, ↓reduceIte] at hQ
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
            simp only [Arg.val, bne_iff_ne.mpr cv0, cve, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps
      | inductInfo c _ _ _ _ _ _ isU _ =>
        rcases htagMatch with ⟨htag, rfl⟩
        rcases hci with ⟨_, v', _, _, _, _, _, _, _, _, _, _, _, _, hcv',
          _, _, _, _, _, _, _, hisU, _⟩
        rw [roCell64_det hcv' hcv] at hisU
        rw [htag]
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
            simp only [Arg.val, bne_iff_ne.mpr cv0, cve, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off hisU) hm ?_
          ftactic =>
            by_cases hu0 : isU = 0#8
            · subst hu0; simp only [roConstInfoIsSafeDecl, beq_self_eq_true, ↓reduceIte] at hQ
              sym => fsteps
            · have hne32 : isU.setWidth 32 ≠ 0#32 := fun h => hu0 (by bv_omega)
              simp only [roConstInfoIsSafeDecl, beq_false_of_ne hu0, Bool.false_eq_true,
                ↓reduceIte] at hQ
              sym => fsteps
      | ctorInfo c _ _ _ _ isU =>
        rcases htagMatch with ⟨htag, rfl⟩
        rcases hci with ⟨_, v', _, _, _, _, _, _, _, _, _, _, _, hcv', _, _, _, _, _, hisU, _⟩
        rw [roCell64_det hcv' hcv] at hisU
        rw [htag]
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
            simp only [Arg.val, bne_iff_ne.mpr cv0, cve, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off hisU) hm ?_
          ftactic =>
            by_cases hu0 : isU = 0#8
            · subst hu0; simp only [roConstInfoIsSafeDecl, beq_self_eq_true, ↓reduceIte] at hQ
              sym => fsteps
            · have hne32 : isU.setWidth 32 ≠ 0#32 := fun h => hu0 (by bv_omega)
              simp only [roConstInfoIsSafeDecl, beq_false_of_ne hu0, Bool.false_eq_true,
                ↓reduceIte] at hQ
              sym => fsteps
      | recInfo c _ _ _ _ _ _ _ isU =>
        rcases htagMatch with ⟨htag, rfl⟩
        rcases hci with ⟨_, v', _, _, _, _, _, _, _, _, _, _, _, _, _, hcv',
          _, _, _, _, _, _, _, _, hisU, _⟩
        rw [roCell64_det hcv' hcv] at hisU
        rw [htag]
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
            simp only [Arg.val, bne_iff_ne.mpr cv0, cve, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off hisU) hm ?_
          ftactic =>
            by_cases hu0 : isU = 0#8
            · subst hu0; simp only [roConstInfoIsSafeDecl, beq_self_eq_true, ↓reduceIte] at hQ
              sym => fsteps
            · have hne32 : isU.setWidth 32 ≠ 0#32 := fun h => hu0 (by bv_omega)
              simp only [roConstInfoIsSafeDecl, beq_false_of_ne hu0, Bool.false_eq_true,
                ↓reduceIte] at hQ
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
              have hm1S : (cell64 spOutPtr sp0 ⋆ (Eq m_ro ⋆ array64 stkPtr ws1 ⋆ R)) m1 := by
                sep_ac hm1'
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_store_cell64 hm1S fun m2 hm2 => ?_
                  have hm2R : (Eq m_ro ⋆ (array64 stkPtr ws1 ⋆
                      cell64 spOutPtr (sp0 + 1#64) ⋆ R)) m2 := by sep_ac hm2
                  sym =>
                    fsteps_nogrp
                    ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcRules) hm2R ?_
                    fsteps_nogrp
                    ftactic =>
                      refine wp_call_ro_push_rec_rules (cap := Arg.var cap) (ws := ws1)
                        (sp0 := sp0 + 1#64) (F := R)
                        hPushRec hRules (by dsimp only [Arg.val]; omega)
                        (by dsimp only [Arg.val]; exact hcap8)
                        (by dsimp only [Arg.val]; omega)
                        (by sep_ac hm2) ?_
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
              have hm1S : (cell64 spOutPtr sp0 ⋆ (Eq m_ro ⋆ array64 stkPtr ws1 ⋆ R)) m1 := by
                sep_ac hm1'
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_store_cell64 hm1S fun m2 hm2 => ?_
                  sym => fsteps; tactic => exact hsingleDone rfl m2 (by sep_ac hm2)
            | opaqueInfo c =>
              rcases htagMatch with ⟨htag, rfl⟩; rw [htag]
              have hm1S : (cell64 spOutPtr sp0 ⋆ (Eq m_ro ⋆ array64 stkPtr ws1 ⋆ R)) m1 := by
                sep_ac hm1'
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_store_cell64 hm1S fun m2 hm2 => ?_
                  sym => fsteps; tactic => exact hsingleDone rfl m2 (by sep_ac hm2)
            | quotInfo c =>
              rcases htagMatch with ⟨htag, rfl⟩; rw [htag]
              have hm1S : (cell64 spOutPtr sp0 ⋆ (Eq m_ro ⋆ array64 stkPtr ws1 ⋆ R)) m1 := by
                sep_ac hm1'
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_store_cell64 hm1S fun m2 hm2 => ?_
                  sym => fsteps; tactic => exact hsingleDone rfl m2 (by sep_ac hm2)
            | inductInfo c _ _ _ _ _ _ _ _ =>
              rcases htagMatch with ⟨htag, rfl⟩; rw [htag]
              have hm1S : (cell64 spOutPtr sp0 ⋆ (Eq m_ro ⋆ array64 stkPtr ws1 ⋆ R)) m1 := by
                sep_ac hm1'
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_store_cell64 hm1S fun m2 hm2 => ?_
                  sym => fsteps; tactic => exact hsingleDone rfl m2 (by sep_ac hm2)
            | ctorInfo c _ _ _ _ _ =>
              rcases htagMatch with ⟨htag, rfl⟩; rw [htag]
              have hm1S : (cell64 spOutPtr sp0 ⋆ (Eq m_ro ⋆ array64 stkPtr ws1 ⋆ R)) m1 := by
                sep_ac hm1'
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_store_cell64 hm1S fun m2 hm2 => ?_
                  sym => fsteps; tactic => exact hsingleDone rfl m2 (by sep_ac hm2)

end


end LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
