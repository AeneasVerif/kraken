/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.SpecEnv
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvLookup
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Read-Only `EnvPinned` Checker `WP` Proofs (`Accel/Hook/ProofsEnvVerify`)

Proves all `4` `lkHookEnvVerify` functions against their `SpecEnv` contracts
(`0` `sorry`/`admit`/`native_decide`, `<= std3`, preserving `Eq m_ro` identically):
- `lk_ro_check_cval_wp`
- `lk_ro_check_rec_rules_wp`
- `lk_ro_check_pin_entry_wp` (all 5 pin kinds `0..4`, including `thmInfo` + safe `axInfo` stub)
- `lk_ro_verify_env_pinned_wp`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvVerify

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvLookup

/-! ## 1. Pure & `RoConstInfo` Field-Unpacking Helpers -/

private theorem roCell64_off {m_ro : Mem 64} {o k v : BitVec 64}
    (h : RoCell64 m_ro (o + (8#64 + k)) v) : RoCell64 m_ro (o + 8#64 + k) v := by
  rw [BitVec.add_assoc]; exact h

private theorem roCell8_off {m_ro : Mem 64} {o k : BitVec 64} {v : BitVec 8}
    (h : RoCell8 m_ro (o + (8#64 + k)) v) : RoCell8 m_ro (o + 8#64 + k) v := by
  rw [BitVec.add_assoc]; exact h

private def roConstInfoTag : RoConstInfoVal → BitVec 32
  | .axInfo _ _ => 0#32
  | .defnInfo _ _ _ _ _ => 1#32
  | .thmInfo _ => 2#32
  | .opaqueInfo _ => 3#32
  | .quotInfo _ _ => 4#32
  | .inductInfo _ _ _ _ _ _ _ _ _ => 5#32
  | .ctorInfo _ _ _ _ _ _ => 6#32
  | .recInfo _ _ _ _ _ _ _ _ _ => 7#32

private theorem roConstInfo_hdr {m_ro : Mem 64} {o : BitVec 64} {ci : RoConstInfoVal}
    (h : RoConstInfo m_ro o ci) :
    ∃ hdr v : BitVec 64,
      o ≠ 0#64 ∧ (o &&& 1#64) = 0#64 ∧ hdrTag hdr = roConstInfoTag ci ∧
      v ≠ 0#64 ∧ (v &&& 1#64) = 0#64 ∧ RoCell64 m_ro o hdr ∧ RoCell64 m_ro (o + 8#64) v := by
  cases ci with
  | axInfo _ _ =>
    rcases h with ⟨hdr, v, _, h0, he, ht, v0, ve, hc0, hcv, _⟩
    exact ⟨hdr, v, h0, he, ht, v0, ve, hc0, hcv⟩
  | defnInfo _ _ _ _ _ =>
    rcases h with ⟨hdr, v, _, _, _, _, h0, he, ht, v0, ve, hc0, hcv, _⟩
    exact ⟨hdr, v, h0, he, ht, v0, ve, hc0, hcv⟩
  | thmInfo _ =>
    rcases h with ⟨hdr, v, _, h0, he, ht, v0, ve, hc0, hcv, _⟩
    exact ⟨hdr, v, h0, he, ht, v0, ve, hc0, hcv⟩
  | opaqueInfo _ =>
    rcases h with ⟨hdr, v, _, h0, he, ht, v0, ve, hc0, hcv, _⟩
    exact ⟨hdr, v, h0, he, ht, v0, ve, hc0, hcv⟩
  | quotInfo _ _ =>
    rcases h with ⟨hdr, v, _, h0, he, ht, v0, ve, hc0, hcv, _⟩
    exact ⟨hdr, v, h0, he, ht, v0, ve, hc0, hcv⟩
  | inductInfo _ _ _ _ _ _ _ _ _ =>
    rcases h with ⟨hdr, v, _, _, _, _, _, _, h0, he, ht, v0, ve, hc0, hcv, _⟩
    exact ⟨hdr, v, h0, he, ht, v0, ve, hc0, hcv⟩
  | ctorInfo _ _ _ _ _ _ =>
    rcases h with ⟨hdr, v, _, _, _, _, _, h0, he, ht, v0, ve, hc0, hcv, _⟩
    exact ⟨hdr, v, h0, he, ht, v0, ve, hc0, hcv⟩
  | recInfo _ _ _ _ _ _ _ _ _ =>
    rcases h with ⟨hdr, v, _, _, _, _, _, _, _, h0, he, ht, v0, ve, hc0, hcv, _⟩
    exact ⟨hdr, v, h0, he, ht, v0, ve, hc0, hcv⟩

private theorem roConstInfo_defn_unpack {m_ro : Mem 64} {o v : BitVec 64} {ci : RoConstInfoVal}
    (h : RoConstInfo m_ro o ci) (hcv : RoCell64 m_ro (o + 8#64) v) (ht : roConstInfoTag ci = 1#32) :
    ∃ (cv : RoConstVal) (val : RoExprVal) (hints : RoHintsVal) (saf : BitVec 8)
      (all : List RoNameVal) (cvP valP hintsP allP : BitVec 64),
      ci = .defnInfo cv val hints saf all ∧
      RoCell64 m_ro (v + 8#64) cvP ∧ RoCell64 m_ro (v + 16#64) valP ∧
      RoCell64 m_ro (v + 24#64) hintsP ∧ RoCell64 m_ro (v + 32#64) allP ∧
      RoCell8 m_ro (v + 40#64) saf ∧
      RoConstValRep m_ro cvP cv ∧ RoExpr m_ro valP val ∧
      RoHints m_ro hintsP hints ∧ RoListName m_ro allP all := by
  cases ci <;> simp [roConstInfoTag] at ht
  rcases h with ⟨_, v', cvP, valP, hintsP, allP, _, _, _, _, _, hcv',
    h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [roCell64_det hcv h1]
  exact ⟨_, _, _, _, _, cvP, valP, hintsP, allP, rfl, h2, h3, h4, h5, h6, h7, h8, h9.1, h9.2⟩

private theorem roHints_det {m_ro : Mem 64} {o : BitVec 64} {h1 h2 : RoHintsVal}
    (r1 : RoHints m_ro o h1) (r2 : RoHints m_ro o h2) : h1 = h2 := by
  cases h1 <;> cases h2
  · rfl
  · rw [r1] at r2; cases r2
  · rcases r2 with ⟨_, _, hev, _⟩; rw [r1] at hev; cases hev
  · rw [r1] at r2; cases r2
  · rfl
  · rcases r2 with ⟨_, _, hev, _⟩; rw [r1] at hev; cases hev
  · rcases r1 with ⟨_, _, hev, _⟩; rw [r2] at hev; cases hev
  · rcases r1 with ⟨_, _, hev, _⟩; rw [r2] at hev; cases hev
  · rcases r1 with ⟨_, _, _, _, _, ha0, ha1, ha2, ha3⟩
    rcases r2 with ⟨_, _, _, _, _, hb0, hb1, hb2, hb3⟩
    rw [roCell8_det ha0 hb0, roCell8_det ha1 hb1, roCell8_det ha2 hb2, roCell8_det ha3 hb3]

private theorem bv8_eq_of_flags5 {a b : BitVec 8}
    (hma : (a &&& 0xe0#8) = 0#8) (hmb : (b &&& 0xe0#8) = 0#8)
    (h0 : (a &&& 1#8) = (b &&& 1#8))
    (h1 : ((a >>> 1#8) &&& 1#8) = ((b >>> 1#8) &&& 1#8))
    (h2 : ((a >>> 2#8) &&& 1#8) = ((b >>> 2#8) &&& 1#8))
    (h3 : ((a >>> 3#8) &&& 1#8) = ((b >>> 3#8) &&& 1#8))
    (h4 : ((a >>> 4#8) &&& 1#8) = ((b >>> 4#8) &&& 1#8)) : a = b := by
  have hbit : ∀ (k : Nat), k < 5 →
      ((a >>> BitVec.ofNat 8 k) &&& 1#8) = ((b >>> BitVec.ofNat 8 k) &&& 1#8) →
      a.getLsbD k = b.getLsbD k := by
    intro k hk heq
    have hlsb := congrArg (fun v : BitVec 8 => v.getLsbD 0) heq
    simpa [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      Nat.mod_eq_of_lt (by omega : k < 256)] using hlsb
  have hhi : ∀ (x : BitVec 8) (k : Nat), 5 ≤ k → k < 8 →
      (x &&& 0xe0#8) = 0#8 → x.getLsbD k = false := by
    intro x k hk1 hk2 hm
    have hlsb := congrArg (fun v : BitVec 8 => v.getLsbD k) hm
    have hmask : (0xe0#8 : BitVec 8).getLsbD k = true := by
      match k with
      | 5 | 6 | 7 => decide
      | 0 | 1 | 2 | 3 | 4 | _ + 8 => omega
    simpa [BitVec.getLsbD_and, hmask] using hlsb
  refine BitVec.eq_of_getLsbD_eq (fun i hi => ?_)
  match i with
  | 0 =>
    have hlsb := congrArg (fun v : BitVec 8 => v.getLsbD 0) h0
    simpa [BitVec.getLsbD_and] using hlsb
  | 1 => exact hbit 1 (by omega) h1
  | 2 => exact hbit 2 (by omega) h2
  | 3 => exact hbit 3 (by omega) h3
  | 4 => exact hbit 4 (by omega) h4
  | 5 => rw [hhi a 5 (by omega) (by omega) hma, hhi b 5 (by omega) (by omega) hmb]
  | 6 => rw [hhi a 6 (by omega) (by omega) hma, hhi b 6 (by omega) (by omega) hmb]
  | 7 => rw [hhi a 7 (by omega) (by omega) hma, hhi b 7 (by omega) (by omega) hmb]
  | _ + 8 => omega

private theorem roConstInfo_induct_unpack {m_ro : Mem 64} {o v : BitVec 64} {ci : RoConstInfoVal}
    (h : RoConstInfo m_ro o ci) (hcv : RoCell64 m_ro (o + 8#64) v) (ht : roConstInfoTag ci = 5#32) :
    ∃ (cv : RoConstVal) (np ni nn : Nat) (all ct : List RoNameVal) (isRec isU fl : BitVec 8)
      (cvP npP niP allP ctP nnP : BitVec 64),
      ci = .inductInfo cv np ni nn all ct isRec isU fl ∧
      RoCell64 m_ro (v + 8#64) cvP ∧ RoCell64 m_ro (v + 16#64) npP ∧
      RoCell64 m_ro (v + 24#64) niP ∧ RoCell64 m_ro (v + 32#64) allP ∧
      RoCell64 m_ro (v + 40#64) ctP ∧ RoCell64 m_ro (v + 48#64) nnP ∧
      RoCell8 m_ro (v + 56#64) isRec ∧ RoCell8 m_ro (v + 57#64) isU ∧
      RoInductFlags5 m_ro v fl ∧
      RoConstValRep m_ro cvP cv ∧ RoNat m_ro npP np ∧ RoNat m_ro niP ni ∧
      RoListName m_ro allP all ∧ RoListName m_ro ctP ct ∧ RoNat m_ro nnP nn := by
  cases ci <;> simp [roConstInfoTag] at ht
  rcases h with ⟨_, v', cvP, npP, niP, allP, ctP, nnP, _, _, _, _, _, _, hcv',
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  rw [roCell64_det hcv hcv']
  exact ⟨_, _, _, _, _, _, _, _, _, cvP, npP, niP, allP, ctP, nnP, rfl,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

private theorem roConstInfo_ctor_unpack {m_ro : Mem 64} {o v : BitVec 64} {ci : RoConstInfoVal}
    (h : RoConstInfo m_ro o ci) (hcv : RoCell64 m_ro (o + 8#64) v) (ht : roConstInfoTag ci = 6#32) :
    ∃ (cv : RoConstVal) (ind : RoNameVal) (cidx np nf : Nat) (isU : BitVec 8)
      (cvP indP cidxP npP nfP : BitVec 64),
      ci = .ctorInfo cv ind cidx np nf isU ∧
      RoCell64 m_ro (v + 8#64) cvP ∧ RoCell64 m_ro (v + 16#64) indP ∧
      RoCell64 m_ro (v + 24#64) cidxP ∧ RoCell64 m_ro (v + 32#64) npP ∧
      RoCell64 m_ro (v + 40#64) nfP ∧ RoCell8 m_ro (v + 48#64) isU ∧
      RoConstValRep m_ro cvP cv ∧ RoName m_ro indP ind ∧
      RoNat m_ro cidxP cidx ∧ RoNat m_ro npP np ∧ RoNat m_ro nfP nf := by
  cases ci <;> simp [roConstInfoTag] at ht
  rcases h with ⟨_, v', cvP, indP, cidxP, npP, nfP, _, _, _, _, _, _, hcv',
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  rw [roCell64_det hcv hcv']
  exact ⟨_, _, _, _, _, _, cvP, indP, cidxP, npP, nfP, rfl,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

private theorem roConstInfo_quot_unpack {m_ro : Mem 64} {o v : BitVec 64} {ci : RoConstInfoVal}
    (h : RoConstInfo m_ro o ci) (hcv : RoCell64 m_ro (o + 8#64) v) (ht : roConstInfoTag ci = 4#32) :
    ∃ (cv : RoConstVal) (qk : BitVec 8) (cvP : BitVec 64),
      ci = .quotInfo cv qk ∧
      RoCell64 m_ro (v + 8#64) cvP ∧ RoCell8 m_ro (v + 16#64) qk ∧
      RoConstValRep m_ro cvP cv := by
  cases ci <;> simp [roConstInfoTag] at ht
  rcases h with ⟨_, v', cvP, _, _, _, _, _, _, hcv', h1, h2, h3⟩
  rw [roCell64_det hcv hcv']
  exact ⟨_, _, cvP, rfl, h1, h2, h3⟩

private theorem roConstInfo_rec_unpack {m_ro : Mem 64} {o v : BitVec 64} {ci : RoConstInfoVal}
    (h : RoConstInfo m_ro o ci) (hcv : RoCell64 m_ro (o + 8#64) v) (ht : roConstInfoTag ci = 7#32) :
    ∃ (cv : RoConstVal) (all : List RoNameVal) (np ni nmo nmi : Nat) (rules : List RoRecRuleVal)
      (k isU : BitVec 8) (cvP allP npP niP nmoP nmiP rulesP : BitVec 64),
      ci = .recInfo cv all np ni nmo nmi rules k isU ∧
      RoCell64 m_ro (v + 8#64) cvP ∧ RoCell64 m_ro (v + 16#64) allP ∧
      RoCell64 m_ro (v + 24#64) npP ∧ RoCell64 m_ro (v + 32#64) niP ∧
      RoCell64 m_ro (v + 40#64) nmoP ∧ RoCell64 m_ro (v + 48#64) nmiP ∧
      RoCell64 m_ro (v + 56#64) rulesP ∧ RoCell8 m_ro (v + 64#64) k ∧
      RoCell8 m_ro (v + 65#64) isU ∧
      RoConstValRep m_ro cvP cv ∧ RoListName m_ro allP all ∧
      RoNat m_ro npP np ∧ RoNat m_ro niP ni ∧
      RoNat m_ro nmoP nmo ∧ RoNat m_ro nmiP nmi ∧ RoRecRulesRep m_ro rulesP rules := by
  cases ci <;> simp [roConstInfoTag] at ht
  rcases h with ⟨_, v', cvP, allP, npP, niP, nmoP, nmiP, rulesP, _, _, _, _, _, _, hcv',
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  rw [roCell64_det hcv hcv']
  exact ⟨_, _, _, _, _, _, _, _, _, cvP, allP, npP, niP, nmoP, nmiP, rulesP, rfl,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

private theorem list_all_of_forall_getElem {α : Type} (xs : List α) (p : α → Bool)
    (h : ∀ i (hi : i < xs.length), p xs[i] = true) : xs.all p = true := by
  rw [List.all_eq_true]; intro x hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact h i hi

private theorem wp_cmp_ne_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : BitVec n} {eT eF : Expr Val Cont rs} {ok}
    (hT : a ≠ b → wp Γ Q X eT m) (hF : a = b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [Ty.bits n, Ty.bits n], code := OpCode.cmp .ne (Ty.bits n) Ty.bool ok,
        args := (Arg.var (t := Ty.bits n) a, Arg.imm (t := Ty.bits n) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change ((a != b) = true → wp Γ Q X eT m) ∧ ((a != b) = false → wp Γ Q X eF m)
  exact ⟨fun h => hT (bne_iff_ne.mp h), fun h => hF (by simpa using h)⟩

private theorem wp_cmp_ne_vv_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : BitVec n} {eT eF : Expr Val Cont rs} {ok}
    (hT : a ≠ b → wp Γ Q X eT m) (hF : a = b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [Ty.bits n, Ty.bits n], code := OpCode.cmp .ne (Ty.bits n) Ty.bool ok,
        args := (Arg.var (t := Ty.bits n) a, Arg.var (t := Ty.bits n) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change ((a != b) = true → wp Γ Q X eT m) ∧ ((a != b) = false → wp Γ Q X eF m)
  exact ⟨fun h => hT (bne_iff_ne.mp h), fun h => hF (by simpa using h)⟩

private theorem wp_cmp_eq_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : BitVec n} {eT eF : Expr Val Cont rs} {ok}
    (hT : a = b → wp Γ Q X eT m) (hF : a ≠ b → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (ts := [Ty.bool])
      { sig := [Ty.bits n, Ty.bits n], code := OpCode.cmp .eq (Ty.bits n) Ty.bool ok,
        args := (Arg.var (t := Ty.bits n) a, Arg.imm (t := Ty.bits n) b, ()) }
      (fun p => .jnz (Arg.var p.fst) eT eF)) m := by
  change ((a == b) = true → wp Γ Q X eT m) ∧ ((a == b) = false → wp Γ Q X eF m)
  exact ⟨fun h => hT (beq_iff_eq.mp h), fun h => hF (by simpa using h)⟩

private theorem wp_cmp_ult_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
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

private theorem wp_cmp_ugt_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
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

private theorem wp_check_u8_ne_imm {Γ : Env} (hGet8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {o k : BitVec 64} (off : BitVec 32) {v : BitVec 8} (imm : BitVec 8)
    {kExpr : Expr Val Cont [i32]} {ok}
    (hc : RoCell8 m_ro (o + k) v) (hm : (Eq m_ro ⋆ F) m) (hFail : Q (0#32, ()) m)
    (hkAddr : 8#64 + off.setWidth 64 = k) (hk : v = imm → wp Γ Q X kExpr m) :
    wp Γ Q X
      (.call "lk_ro_ctor_get_u8" (as := [i64, i32]) (bs := [i32])
        (Arg.var (t := i64) o, Arg.imm (t := i32) off, ()) fun p =>
       .let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool ok,
          args := (Arg.var (t := i32) p.fst, Arg.imm (t := i32) (imm.setWidth 32), ()) } fun q =>
       .jnz (Arg.var q.fst) (.ret (Arg.imm (t := i32) 0, ())) kExpr) m := by
  refine wp_call_ro_ctor_get_u8 hGet8
    (by dsimp only [Arg.val]; rw [BitVec.add_assoc, hkAddr]; exact hc) hm ?_
  refine wp_cmp_ne_jnz (fun _ => hFail) (fun heq => hk (by bv_omega))

private theorem wp_check_u8_ne_pair {Γ : Env} (hGet8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {gv ev k : BitVec 64} (off : BitVec 32) {gb eb : BitVec 8} {kExpr : Expr Val Cont [i32]} {ok}
    (hg : RoCell8 m_ro (gv + k) gb) (he : RoCell8 m_ro (ev + k) eb)
    (hm : (Eq m_ro ⋆ F) m) (hFail : Q (0#32, ()) m) (hkAddr : 8#64 + off.setWidth 64 = k)
    (hk : gb = eb → wp Γ Q X kExpr m) :
    wp Γ Q X
      (.call "lk_ro_ctor_get_u8" (as := [i64, i32]) (bs := [i32])
        (Arg.var (t := i64) gv, Arg.imm (t := i32) off, ()) fun p1 =>
       .call "lk_ro_ctor_get_u8" (as := [i64, i32]) (bs := [i32])
        (Arg.var (t := i64) ev, Arg.imm (t := i32) off, ()) fun p2 =>
       .let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool ok,
          args := (Arg.var (t := i32) p1.fst, Arg.var (t := i32) p2.fst, ()) } fun q =>
       .jnz (Arg.var q.fst) (.ret (Arg.imm (t := i32) 0, ())) kExpr) m := by
  refine wp_call_ro_ctor_get_u8 hGet8
    (by dsimp only [Arg.val]; rw [BitVec.add_assoc, hkAddr]; exact hg) hm ?_
  refine wp_call_ro_ctor_get_u8 hGet8
    (by dsimp only [Arg.val]; rw [BitVec.add_assoc, hkAddr]; exact he) hm ?_
  refine wp_cmp_ne_vv_jnz (fun _ => hFail) (fun heq => hk (by bv_omega))

private theorem wp_check_nat_field {Γ : Env}
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNatEq : Γ.Has "lk_ro_nat_eq" lkRoNatEqSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {gv ev k gp ep : BitVec 64} (idx : BitVec 32) {gn en : Nat} {kExpr : Expr Val Cont [i32]} {ok}
    (hg : RoCell64 m_ro (gv + k) gp) (he : RoCell64 m_ro (ev + k) ep)
    (hgn : RoNat m_ro gp gn) (hen : RoNat m_ro ep en)
    (hm : (Eq m_ro ⋆ F) m) (hFail : Q (0#32, ()) m)
    (hkAddr : 8#64 + (idx.setWidth 64 <<< (3 : BitVec 64)) = k)
    (hk : gn = en → wp Γ Q X kExpr m) :
    wp Γ Q X
      (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
        (Arg.var (t := i64) gv, Arg.imm (t := i32) idx, ()) fun p1 =>
       .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
        (Arg.var (t := i64) ev, Arg.imm (t := i32) idx, ()) fun p2 =>
       .call "lk_ro_nat_eq" (as := [i64, i64]) (bs := [i32])
        (Arg.var (t := i64) p1.fst, Arg.var (t := i64) p2.fst, ()) fun p3 =>
       .let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok,
          args := (Arg.var (t := i32) p3.fst, Arg.imm (t := i32) 0, ()) } fun q =>
       .jnz (Arg.var q.fst) (.ret (Arg.imm (t := i32) 0, ())) kExpr) m := by
  refine wp_call_ro_ctor_get hGet
    (by dsimp only [Arg.val]; rw [BitVec.add_assoc, hkAddr]; exact hg) hm ?_
  refine wp_call_ro_ctor_get hGet
    (by dsimp only [Arg.val]; rw [BitVec.add_assoc, hkAddr]; exact he) hm ?_
  refine wp_call_ro_nat_eq hNatEq hgn hen hm ?_
  refine wp_cmp_eq_jnz (fun _ => hFail) (fun hne => hk ?_)
  by_cases h : gn = en
  · exact h
  · simp [beq_false_of_ne h] at hne

private theorem wp_check_name_field {Γ : Env}
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {gv ev k gp ep : BitVec 64} (idx : BitVec 32) {gn en : RoNameVal}
    {kExpr : Expr Val Cont [i32]} {ok}
    (hg : RoCell64 m_ro (gv + k) gp) (he : RoCell64 m_ro (ev + k) ep)
    (hgn : RoName m_ro gp gn) (hen : RoName m_ro ep en)
    (hm : (Eq m_ro ⋆ F) m) (hFail : Q (0#32, ()) m)
    (hkAddr : 8#64 + (idx.setWidth 64 <<< (3 : BitVec 64)) = k)
    (hk : gn = en → wp Γ Q X kExpr m) :
    wp Γ Q X
      (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
        (Arg.var (t := i64) gv, Arg.imm (t := i32) idx, ()) fun p1 =>
       .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
        (Arg.var (t := i64) ev, Arg.imm (t := i32) idx, ()) fun p2 =>
       .call "lk_ro_name_eq" (as := [i64, i64]) (bs := [i32])
        (Arg.var (t := i64) p1.fst, Arg.var (t := i64) p2.fst, ()) fun p3 =>
       .let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok,
          args := (Arg.var (t := i32) p3.fst, Arg.imm (t := i32) 0, ()) } fun q =>
       .jnz (Arg.var q.fst) (.ret (Arg.imm (t := i32) 0, ())) kExpr) m := by
  refine wp_call_ro_ctor_get hGet
    (by dsimp only [Arg.val]; rw [BitVec.add_assoc, hkAddr]; exact hg) hm ?_
  refine wp_call_ro_ctor_get hGet
    (by dsimp only [Arg.val]; rw [BitVec.add_assoc, hkAddr]; exact he) hm ?_
  refine wp_call_ro_name_eq hNameEq hgn hen hm ?_
  intro r hr _ hr01
  refine wp_cmp_eq_jnz (fun _ => hFail) (fun hne => ?_)
  rcases hr01 with rfl | rfl
  · exact absurd rfl hne
  · exact hk (hr rfl)

private theorem wp_check_list_name_field {Γ : Env}
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hListNm : Γ.Has "lk_ro_list_name_eq" lkRoListNameEqSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {gv ev k gp ep : BitVec 64} (idx : BitVec 32) {gl el : List RoNameVal}
    {kExpr : Expr Val Cont [i32]} {ok}
    (hg : RoCell64 m_ro (gv + k) gp) (he : RoCell64 m_ro (ev + k) ep)
    (hgl : RoListName m_ro gp gl) (hel : RoListName m_ro ep el)
    (hm : (Eq m_ro ⋆ F) m) (hFail : Q (0#32, ()) m)
    (hkAddr : 8#64 + (idx.setWidth 64 <<< (3 : BitVec 64)) = k)
    (hk : gl = el → wp Γ Q X kExpr m) :
    wp Γ Q X
      (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
        (Arg.var (t := i64) gv, Arg.imm (t := i32) idx, ()) fun p1 =>
       .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
        (Arg.var (t := i64) ev, Arg.imm (t := i32) idx, ()) fun p2 =>
       .call "lk_ro_list_name_eq" (as := [i64, i64]) (bs := [i32])
        (Arg.var (t := i64) p1.fst, Arg.var (t := i64) p2.fst, ()) fun p3 =>
       .let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok,
          args := (Arg.var (t := i32) p3.fst, Arg.imm (t := i32) 0, ()) } fun q =>
       .jnz (Arg.var q.fst) (.ret (Arg.imm (t := i32) 0, ())) kExpr) m := by
  refine wp_call_ro_ctor_get hGet
    (by dsimp only [Arg.val]; rw [BitVec.add_assoc, hkAddr]; exact hg) hm ?_
  refine wp_call_ro_ctor_get hGet
    (by dsimp only [Arg.val]; rw [BitVec.add_assoc, hkAddr]; exact he) hm ?_
  refine wp_call_ro_list_name_eq hListNm hgl hel hm ?_
  intro r hr hr01
  refine wp_cmp_eq_jnz (fun _ => hFail) (fun hne => ?_)
  rcases hr01 with rfl | rfl
  · exact absurd rfl hne
  · exact hk (hr rfl)

/-! ## 2. `lk_ro_check_cval` & `lk_ro_check_rec_rules` -/

public section

theorem lk_ro_check_cval_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec)
    (hListNm : Γ.Has "lk_ro_list_name_eq" lkRoListNameEqSpec)
    (hExprEq : Γ.Has "lk_ro_expr_eq" lkRoExprEqSpec) :
    ∀ xs m Q X, lkRoCheckCvalSpec xs m Q X → Func.wp Γ lk_ro_check_cval.body xs m Q X := by
  dsimp [lk_ro_check_cval]
  rintro ⟨gotCv, expCv, wlPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, gcv, ecv, pairsPtr, capPairs, maxSteps, ws, R, hgot, hexp, hwl, hwsL, hcap, hm, hQ⟩
  unfold Func.wp lk_ro_check_cval_body
  by_cases heqPtr : gotCv = expCv
  · subst heqPtr; have hEq := roConstVal_det hgot hexp
    sym => fsteps; tactic => exact hQ 1#32 ws m rfl (fun _ => hEq) (Or.inr rfl) hm
  rcases hgot with ⟨gp0, gp1, gp2, gne, gev, hgc0, hgc1, hgc2, hgNm, hgLp, hgTy⟩
  rcases hexp with ⟨ep0, ep1, ep2, ene, eev, hec0, hec1, hec2, heNm, heLp, heTy⟩
  have hmR : (Eq m_ro ⋆ (worklistMem wlPtr pairsPtr capPairs maxSteps ws ⋆ R)) m := by sep_ac hm
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr gne, gev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    fsteps_nogrp
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr ene, eev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    fsteps_nogrp
    ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hgc0) hmR ?_
    fsteps_nogrp
    ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hec0) hmR ?_
    fsteps_nogrp
    ftactic =>
      refine wp_call_ro_name_eq hNameEq hgNm heNm hmR ?_
      intro r1 hr1 _ hr101; rcases hr101 with rfl | rfl
      · sym => fsteps; tactic => exact hQ 0#32 ws m rfl (fun h => by cases h) (Or.inl rfl) hm
      have hnmEq := hr1 rfl
      sym =>
        fsteps_nogrp
        ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hgc1) hmR ?_
        fsteps_nogrp
        ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hec1) hmR ?_
        fsteps_nogrp
        ftactic =>
          refine wp_call_ro_list_name_eq hListNm hgLp heLp hmR ?_
          intro r2 hr2 hr201; rcases hr201 with rfl | rfl
          · sym => fsteps; tactic => exact hQ 0#32 ws m rfl (fun h => by cases h) (Or.inl rfl) hm
          have hlpEq := hr2 rfl
          sym =>
            fsteps_nogrp
            ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hgc2) hmR ?_
            fsteps_nogrp
            ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hec2) hmR ?_
            fsteps_nogrp
            ftactic =>
              refine wp_call_ro_expr_eq hExprEq hgTy heTy hwl hwsL hcap hm ?_
              intro r3 ws1 m1 hws1L hr3 hr301 hm1
              sym =>
                fsteps
                tactic =>
                  refine hQ r3 ws1 m1 hws1L (fun h1 => ?_) hr301 hm1
                  have htyEq := hr3 h1
                  cases gcv; cases ecv; dsimp only at hnmEq hlpEq htyEq; rw [hnmEq, hlpEq, htyEq]

theorem wp_call_ro_check_cval {Γ : Env} (h : Γ.Has "lk_ro_check_cval" lkRoCheckCvalSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a b wl : Arg Val i64} {gcv ecv : RoConstVal}
    {pairsPtr capPairs maxSteps : BitVec 64} {ws : List (BitVec 64)}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (ha : RoConstValRep m_ro a.val gcv) (hb : RoConstValRep m_ro b.val ecv)
    (hwl : wl.val ≠ 0#64) (hwsL : ws.length = 2 * capPairs.toNat)
    (hcap : 16 * capPairs.toNat < 2 ^ 64)
    (hm : (Eq m_ro ⋆ worklistMem wl.val pairsPtr capPairs maxSteps ws ⋆ F) m)
    (hk : ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
      ws'.length = ws.length → (r = 1#32 → gcv = ecv) → (r = 0#32 ∨ r = 1#32) →
      (Eq m_ro ⋆ worklistMem wl.val pairsPtr capPairs maxSteps ws' ⋆ F) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "lk_ro_check_cval" (as := [i64, i64, i64]) (bs := [i32])
      (a, b, wl, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, gcv, ecv, pairsPtr, capPairs, maxSteps, ws, F, ha, hb, hwl, hwsL, hcap, hm, hk⟩

theorem lk_ro_check_rec_rules_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNatEq : Γ.Has "lk_ro_nat_eq" lkRoNatEqSpec)
    (hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec)
    (hExprEq : Γ.Has "lk_ro_expr_eq" lkRoExprEqSpec) :
    ∀ xs m Q X, lkRoCheckRecRulesSpec xs m Q X → Func.wp Γ lk_ro_check_rec_rules.body xs m Q X := by
  dsimp [lk_ro_check_rec_rules]
  rintro ⟨a0, b0, wlPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, ra0, rb0, pairsPtr, capPairs, maxSteps, ws, R, ha0, hb0, hwl, hwsL, hcap, hm, hQ⟩
  unfold Func.wp lk_ro_check_rec_rules_body
  sym =>
    fsteps_nogrp
    ftactic =>
      let Inv : Tup Val [i64, i64, i32] → Mem 64 → Prop := fun (a, b, steps, ()) m' =>
        steps.toNat ≤ 256 ∧
        ∃ (ws' : List (BitVec 64)) (ra rb : List RoRecRuleVal),
          ws'.length = ws.length ∧
          (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws' ⋆ R) m' ∧
          RoRecRulesRep m_ro a ra ∧ RoRecRulesRep m_ro b rb ∧ (ra = rb → ra0 = rb0)
      refine wp_loop_inv Inv (fun (_, _, steps, ()) _ => 256 - steps.toNat)
        (fun J hJ => ?_) (fun J (a, b, steps, ()) m' hInv ih => ?_)
      · exact hJ (a0, b0, 0#32, ()) m ⟨Nat.zero_le _, ws, ra0, rb0, rfl, hm, ha0, hb0, id⟩
      rcases hInv with ⟨hStLe, ws', ra, rb, hws'L, hm', hA, hB, hImp⟩
      clear hm ha0 hb0
      by_cases hStGe : 256 ≤ steps.toNat
      · have hult : steps.ult 256#32 = false := by unfold BitVec.ult; simp; omega
        by_cases hab : a = b
        · subst hab; have hEq := hImp (roRecRules_det hA hB)
          sym => fsteps; tactic => exact hQ 1#32 ws' m' hws'L (fun _ => hEq) (Or.inr rfl) hm'
        · sym => fsteps; tactic => exact hQ 0#32 ws' m' hws'L (fun h => by cases h) (Or.inl rfl) hm'
      have hStLt : steps.toNat < 256 := by omega
      have hult : steps.ult 256#32 = true := by unfold BitVec.ult; simpa using hStLt
      by_cases hab : a = b
      · subst hab; have hEq := hImp (roRecRules_det hA hB)
        sym => fsteps; tactic => exact hQ 1#32 ws' m' hws'L (fun _ => hEq) (Or.inr rfl) hm'
      cases ra with
      | nil =>
        have ha1 : a = 1#64 := hA; subst ha1
        sym => fsteps; tactic => exact hQ 0#32 ws' m' hws'L (fun h => by cases h) (Or.inl rfl) hm'
      | cons rha ta =>
        rcases hA with ⟨hdra, pHa, pTa, hnea, heva, htaga, hcaH, hcHa, hcTa, hHa, hTa⟩
        have hneA1 : a ≠ 1#64 := by intro h; rw [h] at heva; cases heva
        cases rb with
        | nil =>
          have hb1 : b = 1#64 := hB; subst hb1
          sym =>
            fsteps
            tactic => exact hQ 0#32 ws' m' hws'L (fun h => by cases h) (Or.inl rfl) hm'
        | cons rhb tb =>
          rcases hB with ⟨hdrb, pHb, pTb, hneb, hevb, htagb, hcbH, hcHb, hcTb, hHb, hTb⟩
          have hneB1 : b ≠ 1#64 := by intro h; rw [h] at hevb; cases hevb
          rcases hHa with ⟨pa0, pa1, pa2, phane, phaev, hpa0, hpa1, hpa2, haCtor, haNf, haRhs⟩
          rcases hHb with ⟨pb0, pb1, pb2, phbne, phbev, hpb0, hpb1, hpb2, hbCtor, hbNf, hbRhs⟩
          have hmR : (Eq m_ro ⋆ (worklistMem wlPtr pairsPtr capPairs maxSteps ws' ⋆ R)) m' := by
            sep_ac hm'
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_ro_is_ptr hIsPtr
              simp only [Arg.val, bne_iff_ne.mpr hnea, heva, beq_self_eq_true, Bool.and_self,
                ↓reduceIte]
            fsteps_nogrp
            ftactic =>
              apply wp_call_ro_is_ptr hIsPtr
              simp only [Arg.val, bne_iff_ne.mpr hneb, hevb, beq_self_eq_true, Bool.and_self,
                ↓reduceIte]
            fsteps_nogrp
            ftactic => refine wp_call_ro_obj_tag_ptr hTag hnea heva hcaH hmR ?_; rw [htaga]
            fsteps_nogrp
            ftactic => refine wp_call_ro_obj_tag_ptr hTag hneb hevb hcbH hmR ?_; rw [htagb]
            fsteps_nogrp
            ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcHa) hmR ?_
            fsteps_nogrp
            ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcHb) hmR ?_
            fsteps_nogrp
            ftactic =>
              apply wp_call_ro_is_ptr hIsPtr
              simp only [Arg.val, bne_iff_ne.mpr phane, phaev, beq_self_eq_true, Bool.and_self,
                ↓reduceIte]
            fsteps_nogrp
            ftactic =>
              apply wp_call_ro_is_ptr hIsPtr
              simp only [Arg.val, bne_iff_ne.mpr phbne, phbev, beq_self_eq_true, Bool.and_self,
                ↓reduceIte]
            fsteps_nogrp
            ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hpa0) hmR ?_
            fsteps_nogrp
            ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hpb0) hmR ?_
            fsteps_nogrp
            ftactic =>
              refine wp_call_ro_name_eq hNameEq haCtor hbCtor hmR ?_
              intro r1 hr1 _ hr101; rcases hr101 with rfl | rfl
              · sym =>
                  fsteps
                  tactic => exact hQ 0#32 ws' m' hws'L (fun h => by cases h) (Or.inl rfl) hm'
              have hcEq := hr1 rfl
              sym =>
                fsteps_nogrp
                ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hpa1) hmR ?_
                fsteps_nogrp
                ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hpb1) hmR ?_
                fsteps_nogrp
                ftactic => refine wp_call_ro_nat_eq hNatEq haNf hbNf hmR ?_
                ftactic => by_cases hnf : rha.nfields = rhb.nfields
                · ftactic => simp only [hnf, beq_self_eq_true, ↓reduceIte]
                  fsteps_nogrp
                  ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hpa2) hmR ?_
                  fsteps_nogrp
                  ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hpb2) hmR ?_
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_ro_expr_eq hExprEq haRhs hbRhs hwl (by omega) hcap hm' ?_
                    intro r2 ws1 m1 hws1L hr2 hr201 hm1; rcases hr201 with rfl | rfl
                    · sym =>
                        fsteps
                        tactic =>
                          exact hQ 0#32 ws1 m1 (hws1L.trans hws'L) (fun h => by cases h)
                            (Or.inl rfl) hm1
                    have hrhsEq := hr2 rfl
                    have hrhdEq : rha = rhb := by
                      cases rha; cases rhb; dsimp only at hcEq hnf hrhsEq; rw [hcEq, hnf, hrhsEq]
                    subst hrhdEq
                    have hm1R :
                        (Eq m_ro ⋆ (worklistMem wlPtr pairsPtr capPairs maxSteps ws1 ⋆ R)) m1 := by
                      sep_ac hm1
                    sym =>
                      fsteps_nogrp
                      ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcTa) hm1R ?_
                      fsteps_nogrp
                      ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hcTb) hm1R ?_
                      fsteps_nogrp
                      · tactic => bv_omega
                      · tactic =>
                          have hnext : (steps + 1).toNat = steps.toNat + 1 := by bv_omega
                          exact ⟨by omega, ws1, ta, tb, hws1L.trans hws'L, hm1, hTa, hTb,
                            fun ht => hImp (congrArg _ ht)⟩
                · ftactic => simp only [beq_false_of_ne hnf, Bool.false_eq_true, ↓reduceIte]
                  fsteps
                  tactic => exact hQ 0#32 ws' m' hws'L (fun h => by cases h) (Or.inl rfl) hm'

theorem wp_call_ro_check_rec_rules {Γ : Env}
    (h : Γ.Has "lk_ro_check_rec_rules" lkRoCheckRecRulesSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a b wl : Arg Val i64} {ra rb : List RoRecRuleVal}
    {pairsPtr capPairs maxSteps : BitVec 64} {ws : List (BitVec 64)}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (ha : RoRecRulesRep m_ro a.val ra) (hb : RoRecRulesRep m_ro b.val rb)
    (hwl : wl.val ≠ 0#64) (hwsL : ws.length = 2 * capPairs.toNat)
    (hcap : 16 * capPairs.toNat < 2 ^ 64)
    (hm : (Eq m_ro ⋆ worklistMem wl.val pairsPtr capPairs maxSteps ws ⋆ F) m)
    (hk : ∀ (r : BitVec 32) (ws' : List (BitVec 64)) (m' : Mem 64),
      ws'.length = ws.length → (r = 1#32 → ra = rb) → (r = 0#32 ∨ r = 1#32) →
      (Eq m_ro ⋆ worklistMem wl.val pairsPtr capPairs maxSteps ws' ⋆ F) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call "lk_ro_check_rec_rules" (as := [i64, i64, i64]) (bs := [i32])
      (a, b, wl, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact ⟨m_ro, ra, rb, pairsPtr, capPairs, maxSteps, ws, F, ha, hb, hwl, hwsL, hcap, hm, hk⟩

/-! ## 3. `lk_ro_check_pin_entry` (`5` Pin Kinds `0..4`) -/

theorem lk_ro_check_pin_entry_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGet8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    (hNatEq : Γ.Has "lk_ro_nat_eq" lkRoNatEqSpec)
    (hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec)
    (hListNm : Γ.Has "lk_ro_list_name_eq" lkRoListNameEqSpec)
    (hExprEq : Γ.Has "lk_ro_expr_eq" lkRoExprEqSpec)
    (hCval : Γ.Has "lk_ro_check_cval" lkRoCheckCvalSpec)
    (hRecR : Γ.Has "lk_ro_check_rec_rules" lkRoCheckRecRulesSpec) :
    ∀ xs m Q X, lkRoCheckPinEntrySpec xs m Q X → Func.wp Γ lk_ro_check_pin_entry.body xs m Q X := by
  dsimp [lk_ro_check_pin_entry]
  rintro ⟨gotCi, expCi, pinKind, wlPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, gci, eci, pairsPtr, capPairs, maxSteps, ws, R, hgot, hexp, hwl, hwsL, hcap, hm, hQ⟩
  unfold Func.wp lk_ro_check_pin_entry_body
  obtain ⟨ghdr, gv, gne, gev, ghtag, gvne, gvev, hgcH, hgcV⟩ := roConstInfo_hdr hgot
  obtain ⟨ehdr, ev, ene, eev, ehtag, evne, evev, hecH, hecV⟩ := roConstInfo_hdr hexp
  have hmR : (Eq m_ro ⋆ (worklistMem wlPtr pairsPtr capPairs maxSteps ws ⋆ R)) m := by sep_ac hm
  have hFail0 : ∀ (ws' : List (BitVec 64)) (m' : Mem 64), ws'.length = ws.length →
      (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws' ⋆ R) m' → Q (0#32, ()) m' :=
    fun ws' m' hl hm' => hQ 0#32 ws' m' hl (fun h => by cases h) (Or.inl rfl) hm'
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr gne, gev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    fsteps_nogrp
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr ene, eev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    fsteps_nogrp
    ftactic => refine wp_call_ro_obj_tag_ptr hTag gne gev hgcH hmR ?_; rw [ghtag]
    fsteps_nogrp
    ftactic => refine wp_call_ro_obj_tag_ptr hTag ene eev hecH hmR ?_; rw [ehtag]
    fsteps_nogrp
    ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hgcV) hmR ?_
    fsteps_nogrp
    ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hecV) hmR ?_
    fsteps_nogrp
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr gvne, gvev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    fsteps_nogrp
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr evne, evev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    ftactic =>
      refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
      refine wp_cmp_eq_jnz (fun hk0 => ?_) (fun _ => ?_)
      · have hG : (roConstInfoTag gci = 2#32 ∧ ∃ gcv gcvP, gci = .thmInfo gcv ∧
              RoCell64 m_ro (gv + 8#64) gcvP ∧ RoConstValRep m_ro gcvP gcv) ∨
            (roConstInfoTag gci = 0#32 ∧ ∃ gcv gU gcvP, gci = .axInfo gcv gU ∧
              RoCell64 m_ro (gv + 8#64) gcvP ∧ RoCell8 m_ro (gv + 16#64) gU ∧
              RoConstValRep m_ro gcvP gcv) ∨
            (roConstInfoTag gci ≠ 2#32 ∧ roConstInfoTag gci ≠ 0#32) := by
          cases gci with
          | thmInfo gcv =>
            rcases hgot with ⟨_, gv', gcvP, _, _, _, _, _, _, hgv', hgcv, hgcvR⟩
            rw [roCell64_det hgcV hgv']; exact Or.inl ⟨rfl, gcv, gcvP, rfl, hgcv, hgcvR⟩
          | axInfo gcv gU =>
            rcases hgot with ⟨_, gv', gcvP, _, _, _, _, _, _, hgv', hgcv, hgu, hgcvR⟩
            rw [roCell64_det hgcV hgv']
            exact Or.inr (Or.inl ⟨rfl, gcv, gU, gcvP, rfl, hgcv, hgu, hgcvR⟩)
          | defnInfo _ _ _ _ _ | opaqueInfo _ | quotInfo _ | inductInfo _ _ _ _ _ _ _ _ _
          | ctorInfo _ _ _ _ _ _ | recInfo _ _ _ _ _ _ _ _ _ =>
            exact Or.inr (Or.inr (by simp [roConstInfoTag]))
        have hE : (roConstInfoTag eci = 2#32 ∧ ∃ ecv ecvP, eci = .thmInfo ecv ∧
              RoCell64 m_ro (ev + 8#64) ecvP ∧ RoConstValRep m_ro ecvP ecv) ∨
            (roConstInfoTag eci = 0#32 ∧ ∃ ecv eU ecvP, eci = .axInfo ecv eU ∧
              RoCell64 m_ro (ev + 8#64) ecvP ∧ RoCell8 m_ro (ev + 16#64) eU ∧
              RoConstValRep m_ro ecvP ecv) ∨
            (roConstInfoTag eci ≠ 2#32 ∧ roConstInfoTag eci ≠ 0#32) := by
          cases eci with
          | thmInfo ecv =>
            rcases hexp with ⟨_, ev', ecvP, _, _, _, _, _, _, hev', hecv, hecvR⟩
            rw [roCell64_det hecV hev']; exact Or.inl ⟨rfl, ecv, ecvP, rfl, hecv, hecvR⟩
          | axInfo ecv eU =>
            rcases hexp with ⟨_, ev', ecvP, _, _, _, _, _, _, hev', hecv, heu, hecvR⟩
            rw [roCell64_det hecV hev']
            exact Or.inr (Or.inl ⟨rfl, ecv, eU, ecvP, rfl, hecv, heu, hecvR⟩)
          | defnInfo _ _ _ _ _ | opaqueInfo _ | quotInfo _ | inductInfo _ _ _ _ _ _ _ _ _
          | ctorInfo _ _ _ _ _ _ | recInfo _ _ _ _ _ _ _ _ _ =>
            exact Or.inr (Or.inr (by simp [roConstInfoTag]))
        refine wp_join_group
          (fun (gOk, ()) mG => mG = m ∧ (gOk = 0#32 ∨
            (gOk = 1#32 ∧ ∃ gcv gcvP,
              (gci = .thmInfo gcv ∨ gci = .axInfo gcv 0#8) ∧
              RoCell64 m_ro (gv + 8#64) gcvP ∧ RoConstValRep m_ro gcvP gcv)))
          (fun _ (gOk, ()) mG ⟨hmG, hGok⟩ => ?_) (fun _ hJg => ?_)
        · subst mG
          refine wp_join_group
            (fun (eOk, ()) mE => mE = m ∧ (eOk = 0#32 ∨
              (eOk = 1#32 ∧ ∃ ecv ecvP,
                (eci = .thmInfo ecv ∨ eci = .axInfo ecv 0#8) ∧
                RoCell64 m_ro (ev + 8#64) ecvP ∧ RoConstValRep m_ro ecvP ecv)))
            (fun _ (eOk, ()) mE ⟨hmE, hEok⟩ => ?_) (fun _ hJe => ?_)
          · subst mE
            rcases hGok with rfl | ⟨rfl, gcv, gcvP, hgKind, hgcv, hgcvR⟩
            · exact wp_cmp_eq_jnz (fun _ => hFail0 ws m rfl hm) (fun h => absurd rfl h)
            rcases hEok with rfl | ⟨rfl, ecv, ecvP, heKind, hecv, hecvR⟩
            · refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
              exact wp_cmp_eq_jnz (fun _ => hFail0 ws m rfl hm) (fun h => absurd rfl h)
            refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
            refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
            refine wp_call_ro_ctor_get hGet (by simpa using hgcv) hmR ?_
            refine wp_call_ro_ctor_get hGet (by simpa using hecv) hmR ?_
            refine wp_call_ro_check_cval hCval hgcvR hecvR hwl hwsL hcap hm ?_
            intro r ws1 m1 hws1L hr hr01 hm1
            refine hQ r ws1 m1 hws1L (fun h1 => ?_) hr01 hm1
            have hcvEq := hr h1
            rcases hgKind with rfl | rfl <;> rcases heKind with rfl | rfl <;>
              simp [roCheckPinEntryPure, hk0, hcvEq]
          · let Pe : Tup Val [i32] → Mem 64 → Prop := fun (eOk, ()) mE => mE = m ∧
              (eOk = 0#32 ∨ (eOk = 1#32 ∧ ∃ ecv ecvP,
                (eci = .thmInfo ecv ∨ eci = .axInfo ecv 0#8) ∧
                RoCell64 m_ro (ev + 8#64) ecvP ∧ RoConstValRep m_ro ecvP ecv))
            rcases hE with ⟨he2, ecv, ecvP, rfl, hecv, hecvR⟩ |
              ⟨he0, ecv, eU, ecvP, rfl, hecv, heu, hecvR⟩ | ⟨heNe2, heNe0⟩
            · rw [he2]
              refine wp_cmp_eq_jnz
                (fun _ => hJe (1#32, ()) m ⟨rfl, Or.inr ⟨rfl, ecv, ecvP, Or.inl rfl, hecv, hecvR⟩⟩)
                (fun h => absurd rfl h)
            · rw [he0]
              refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
              refine wp_join_group Pe (fun _ p m' hp => hJe p m' hp) (fun _ hJe2 => ?_)
              refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
              refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off heu) hmR ?_
              refine wp_cmp_eq_jnz (fun heu0 => ?_) (fun _ => hJe2 (0#32, ()) m ⟨rfl, Or.inl rfl⟩)
              have h0 : eU = 0#8 := by bv_omega
              exact hJe2 (1#32, ()) m
                ⟨rfl, Or.inr ⟨rfl, ecv, ecvP, Or.inr (by rw [h0]), hecv, hecvR⟩⟩
            · refine wp_cmp_eq_jnz (fun h => absurd h heNe2) (fun _ => ?_)
              refine wp_join_group Pe (fun _ p m' hp => hJe p m' hp) (fun _ hJe2 => ?_)
              refine wp_cmp_eq_jnz (fun h => absurd h heNe0)
                (fun _ => hJe2 (0#32, ()) m ⟨rfl, Or.inl rfl⟩)
        · let Pg : Tup Val [i32] → Mem 64 → Prop := fun (gOk, ()) mG => mG = m ∧
            (gOk = 0#32 ∨ (gOk = 1#32 ∧ ∃ gcv gcvP,
              (gci = .thmInfo gcv ∨ gci = .axInfo gcv 0#8) ∧
              RoCell64 m_ro (gv + 8#64) gcvP ∧ RoConstValRep m_ro gcvP gcv))
          rcases hG with ⟨hg2, gcv, gcvP, rfl, hgcv, hgcvR⟩ |
            ⟨hg0, gcv, gU, gcvP, rfl, hgcv, hgu, hgcvR⟩ | ⟨hgNe2, hgNe0⟩
          · rw [hg2]
            refine wp_cmp_eq_jnz
              (fun _ => hJg (1#32, ()) m ⟨rfl, Or.inr ⟨rfl, gcv, gcvP, Or.inl rfl, hgcv, hgcvR⟩⟩)
              (fun h => absurd rfl h)
          · rw [hg0]
            refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
            refine wp_join_group Pg (fun _ p m' hp => hJg p m' hp) (fun _ hJg2 => ?_)
            refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
            refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off hgu) hmR ?_
            refine wp_cmp_eq_jnz (fun hgu0 => ?_) (fun _ => hJg2 (0#32, ()) m ⟨rfl, Or.inl rfl⟩)
            have h0 : gU = 0#8 := by bv_omega
            exact hJg2 (1#32, ()) m
              ⟨rfl, Or.inr ⟨rfl, gcv, gcvP, Or.inr (by rw [h0]), hgcv, hgcvR⟩⟩
          · refine wp_cmp_eq_jnz (fun h => absurd h hgNe2) (fun _ => ?_)
            refine wp_join_group Pg (fun _ p m' hp => hJg p m' hp) (fun _ hJg2 => ?_)
            refine wp_cmp_eq_jnz (fun h => absurd h hgNe0)
              (fun _ => hJg2 (0#32, ()) m ⟨rfl, Or.inl rfl⟩)
      · refine wp_cmp_ne_vv_jnz (fun _ => hFail0 ws m rfl hm) (fun hteq => ?_)
        refine wp_cmp_eq_jnz (fun hk1 => ?_) (fun _ => ?_)
        · refine wp_cmp_ne_jnz (fun _ => hFail0 ws m rfl hm) (fun ht1 => ?_)
          obtain ⟨gcv, gval, ghints, gsaf, gall, gcvP, gvalP, ghintsP, gallP, rfl, hgcv, hgv1,
            hgh1, hga1, hgs, hgcvR, hgvalR, hghintsR, hgallR⟩ :=
            roConstInfo_defn_unpack hgot hgcV ht1
          obtain ⟨ecv, eval, ehints, esaf, eall, ecvP, evalP, ehintsP, eallP, rfl, hecv, hev1,
            heh1, hea1, hes, hecvR, hevalR, hehintsR, heallR⟩ :=
            roConstInfo_defn_unpack hexp hecV (hteq.symm.trans ht1)
          refine wp_check_u8_ne_imm hGet8 32#32 1#8 hgs hmR (hFail0 ws m rfl hm) rfl fun hgs1 => ?_
          refine wp_check_u8_ne_imm hGet8 32#32 1#8 hes hmR (hFail0 ws m rfl hm) rfl fun hes1 => ?_
          refine wp_call_ro_ctor_get hGet (by simpa using hgcv) hmR ?_
          refine wp_call_ro_ctor_get hGet (by simpa using hecv) hmR ?_
          refine wp_call_ro_check_cval hCval hgcvR hecvR hwl hwsL hcap hm ?_
          intro r1 ws1 m1 hws1L hr1 hr101 hm1
          refine wp_cmp_eq_jnz (fun _ => hFail0 ws1 m1 hws1L hm1) (fun hne1 => ?_)
          have hcvEq : gcv = ecv := hr1 (by rcases hr101 with rfl | rfl; exact absurd rfl hne1; rfl)
          have hm1R : (Eq m_ro ⋆ (worklistMem wlPtr pairsPtr capPairs maxSteps ws1 ⋆ R)) m1 := by
            sep_ac hm1
          refine wp_call_ro_ctor_get hGet (roCell64_off hgv1) hm1R ?_
          refine wp_call_ro_ctor_get hGet (roCell64_off hev1) hm1R ?_
          refine wp_call_ro_expr_eq hExprEq hgvalR hevalR hwl (by omega) hcap hm1 ?_
          intro r2 ws2 m2 hws2L hr2 hr201 hm2
          refine wp_cmp_eq_jnz (fun _ => hFail0 ws2 m2 (hws2L.trans hws1L) hm2) (fun hne2 => ?_)
          have hvalEq : gval = eval :=
            hr2 (by rcases hr201 with rfl | rfl; exact absurd rfl hne2; rfl)
          have hm2R : (Eq m_ro ⋆ (worklistMem wlPtr pairsPtr capPairs maxSteps ws2 ⋆ R)) m2 := by
            sep_ac hm2
          refine wp_call_ro_ctor_get hGet (roCell64_off hgh1) hm2R ?_
          refine wp_call_ro_ctor_get hGet (roCell64_off heh1) hm2R ?_
          refine wp_join_group (fun () mH => mH = m2 ∧ ghints = ehints)
            (fun _ () mH ⟨hmH, hhintsEq⟩ => ?_) (fun _ hJh => ?_)
          · subst mH
            refine wp_call_ro_ctor_get hGet (roCell64_off hga1) hm2R ?_
            refine wp_call_ro_ctor_get hGet (roCell64_off hea1) hm2R ?_
            refine wp_call_ro_list_name_eq hListNm hgallR heallR hm2R ?_
            intro r3 hr3 hr301
            refine hQ r3 ws2 m2 (hws2L.trans hws1L) (fun h1 => ?_) hr301 hm2
            simp [roCheckPinEntryPure, hk1, hgs1, hes1, hcvEq, hvalEq, hhintsEq, hr3 h1]
          · by_cases hgpEq : ghintsP = ehintsP
            · subst hgpEq
              exact wp_cmp_ne_vv_jnz (fun h => absurd rfl h)
                (fun _ => hJh () m2 ⟨rfl, roHints_det hghintsR hehintsR⟩)
            · refine wp_cmp_ne_vv_jnz (fun _ => ?_) (fun h => absurd h hgpEq)
              have hm2Fail : Q (0#32, ()) m2 := hFail0 ws2 m2 (hws2L.trans hws1L) hm2
              cases ghints with
              | opaque_ | abbrev_ =>
                have hgp0 : ghintsP = 1#64 ∨ ghintsP = 3#64 := by
                  first | exact Or.inl hghintsR | exact Or.inr hghintsR
                have hptr0 : (ghintsP != 0#64 && (ghintsP &&& 1#64) == 0#64) = false := by
                  rcases hgp0 with rfl | rfl <;> decide
                refine wp_call_ro_is_ptr hIsPtr ?_
                simp only [Arg.val, hptr0]
                exact wp_cmp_eq_jnz (fun _ => hm2Fail) (fun h => absurd rfl h)
              | regular g0 g1 g2 g3 =>
                rcases hghintsR with ⟨ghHdr, ghNe, ghEv, ghTag, hcGhH, hg0, hg1, hg2, hg3⟩
                refine wp_call_ro_is_ptr hIsPtr ?_
                simp only [Arg.val, bne_iff_ne.mpr ghNe, ghEv, beq_self_eq_true, Bool.and_self,
                  ↓reduceIte]
                refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                cases ehints with
                | opaque_ | abbrev_ =>
                  have hep0 : ehintsP = 1#64 ∨ ehintsP = 3#64 := by
                    first | exact Or.inl hehintsR | exact Or.inr hehintsR
                  have hptr0 : (ehintsP != 0#64 && (ehintsP &&& 1#64) == 0#64) = false := by
                    rcases hep0 with rfl | rfl <;> decide
                  refine wp_call_ro_is_ptr hIsPtr ?_
                  simp only [Arg.val, hptr0]
                  exact wp_cmp_eq_jnz (fun _ => hm2Fail) (fun h => absurd rfl h)
                | regular e0 e1 e2 e3 =>
                  rcases hehintsR with ⟨ehHdr, ehNe, ehEv, ehTag, hcEhH, he0, he1, he2, he3⟩
                  refine wp_call_ro_is_ptr hIsPtr ?_
                  simp only [Arg.val, bne_iff_ne.mpr ehNe, ehEv, beq_self_eq_true, Bool.and_self,
                    ↓reduceIte]
                  refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                  refine wp_call_ro_obj_tag_ptr hTag ghNe ghEv hcGhH hm2R ?_
                  rw [ghTag]
                  refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
                  refine wp_call_ro_obj_tag_ptr hTag ehNe ehEv hcEhH hm2R ?_
                  rw [ehTag]
                  refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
                  refine wp_check_u8_ne_pair hGet8 0#32 hg0 he0
                    hm2R hm2Fail (by decide) fun h0 => ?_
                  refine wp_check_u8_ne_pair hGet8 1#32 hg1 he1
                    hm2R hm2Fail (by decide) fun h1 => ?_
                  refine wp_check_u8_ne_pair hGet8 2#32 hg2 he2
                    hm2R hm2Fail (by decide) fun h2 => ?_
                  refine wp_check_u8_ne_pair hGet8 3#32 hg3 he3
                    hm2R hm2Fail (by decide) fun h3 => ?_
                  exact hJh () m2 ⟨rfl, by rw [h0, h1, h2, h3]⟩
        · refine wp_cmp_eq_jnz (fun hk2 => ?_) (fun _ => ?_)
          · refine wp_cmp_ne_jnz (fun _ => hFail0 ws m rfl hm) (fun ht5 => ?_)
            obtain ⟨gcv, gnp, gni, gnn, gall, gct, grec, gu, gfl,
              gcvP, gnpP, gniP, gallP, gctP, gnnP, rfl, hgcv, hgnp, hgni, hgall, hgct, hgnn,
              hgrec, hgu, hgfl, hgcvR, hgnpR, hgniR, hgallR, hgctR, hgnnR⟩ :=
              roConstInfo_induct_unpack hgot hgcV ht5
            obtain ⟨ecv, enp, eni, enn, eall, ect, erec, eu, efl,
              ecvP, enpP, eniP, eallP, ectP, ennP, rfl, hecv, henp, heni, heall, hect, henn,
              herec, heu, hefl, hecvR, henpR, heniR, heallR, hectR, hennR⟩ :=
              roConstInfo_induct_unpack hexp hecV (hteq.symm.trans ht5)
            rcases hgfl with ⟨hgMask, hg50, hg51, hg52, hg53, hg54⟩
            rcases hefl with ⟨heMask, he50, he51, he52, he53, he54⟩
            refine wp_check_u8_ne_imm hGet8 49#32 0#8 hgu hmR (hFail0 ws m rfl hm) rfl
              fun hgu0 => ?_
            refine wp_check_u8_ne_imm hGet8 49#32 0#8 heu hmR (hFail0 ws m rfl hm) rfl
              fun heu0 => ?_
            refine wp_check_u8_ne_pair hGet8 48#32 hgrec herec hmR (hFail0 ws m rfl hm) rfl
              fun hrecEq => ?_
            refine wp_check_u8_ne_pair hGet8 50#32 hg50 he50 hmR (hFail0 ws m rfl hm) rfl
              fun h50Eq => ?_
            refine wp_check_u8_ne_pair hGet8 51#32 hg51 he51 hmR (hFail0 ws m rfl hm) rfl
              fun h51Eq => ?_
            refine wp_check_u8_ne_pair hGet8 52#32 hg52 he52 hmR (hFail0 ws m rfl hm) rfl
              fun h52Eq => ?_
            refine wp_check_u8_ne_pair hGet8 53#32 hg53 he53 hmR (hFail0 ws m rfl hm) rfl
              fun h53Eq => ?_
            refine wp_check_u8_ne_pair hGet8 54#32 hg54 he54 hmR (hFail0 ws m rfl hm) rfl
              fun h54Eq => ?_
            have hflEq : gfl = efl :=
              bv8_eq_of_flags5 hgMask heMask h50Eq h51Eq h52Eq h53Eq h54Eq
            refine wp_call_ro_ctor_get hGet (by simpa using hgcv) hmR ?_
            refine wp_call_ro_ctor_get hGet (by simpa using hecv) hmR ?_
            refine wp_call_ro_check_cval hCval hgcvR hecvR hwl hwsL hcap hm ?_
            intro r1 ws1 m1 hws1L hr1 hr101 hm1
            refine wp_cmp_eq_jnz (fun _ => hFail0 ws1 m1 hws1L hm1) (fun hne1 => ?_)
            have hcvEq : gcv = ecv :=
              hr1 (by rcases hr101 with rfl | rfl; exact absurd rfl hne1; rfl)
            have hm1R : (Eq m_ro ⋆ (worklistMem wlPtr pairsPtr capPairs maxSteps ws1 ⋆ R)) m1 := by
              sep_ac hm1
            refine wp_check_nat_field hGet hNatEq 1#32 hgnp henp hgnpR henpR hm1R
              (hFail0 ws1 m1 hws1L hm1) rfl fun hnpEq => ?_
            refine wp_check_nat_field hGet hNatEq 2#32 hgni heni hgniR heniR hm1R
              (hFail0 ws1 m1 hws1L hm1) rfl fun hniEq => ?_
            refine wp_check_nat_field hGet hNatEq 5#32 hgnn henn hgnnR hennR hm1R
              (hFail0 ws1 m1 hws1L hm1) rfl fun hnnEq => ?_
            refine wp_check_list_name_field hGet hListNm 3#32 hgall heall hgallR heallR hm1R
              (hFail0 ws1 m1 hws1L hm1) rfl fun hallEq => ?_
            refine wp_call_ro_ctor_get hGet (roCell64_off hgct) hm1R ?_
            refine wp_call_ro_ctor_get hGet (roCell64_off hect) hm1R ?_
            refine wp_call_ro_list_name_eq hListNm hgctR hectR hm1R ?_
            intro r3 hr3 hr301
            refine hQ r3 ws1 m1 hws1L (fun h1 => ?_) hr301 hm1
            simp [roCheckPinEntryPure, hk2, hgu0, heu0, hrecEq, hflEq, hcvEq,
              hnpEq, hniEq, hnnEq, hallEq, hr3 h1]
          · refine wp_cmp_eq_jnz (fun hk3 => ?_) (fun _ => ?_)
            · refine wp_cmp_ne_jnz (fun _ => hFail0 ws m rfl hm) (fun ht6 => ?_)
              obtain ⟨gcv, gind, gcidx, gnp, gnf, gu, gcvP, gindP, gcidxP, gnpP, gnfP, rfl,
                hgcv, hgind, hgcidx, hgnp, hgnf, hgu, hgcvR, hgindR, hgcidxR, hgnpR, hgnfR⟩ :=
                roConstInfo_ctor_unpack hgot hgcV ht6
              obtain ⟨ecv, eind, ecidx, enp, enf, eu, ecvP, eindP, ecidxP, enpP, enfP, rfl,
                hecv, heind, hecidx, henp, henf, heu, hecvR, heindR, hecidxR, henpR, henfR⟩ :=
                roConstInfo_ctor_unpack hexp hecV (hteq.symm.trans ht6)
              refine wp_check_u8_ne_imm hGet8 40#32 0#8 hgu hmR (hFail0 ws m rfl hm) rfl
                fun hgu0 => ?_
              refine wp_check_u8_ne_imm hGet8 40#32 0#8 heu hmR (hFail0 ws m rfl hm) rfl
                fun heu0 => ?_
              refine wp_call_ro_ctor_get hGet (by simpa using hgcv) hmR ?_
              refine wp_call_ro_ctor_get hGet (by simpa using hecv) hmR ?_
              refine wp_call_ro_check_cval hCval hgcvR hecvR hwl hwsL hcap hm ?_
              intro r1 ws1 m1 hws1L hr1 hr101 hm1
              refine wp_cmp_eq_jnz (fun _ => hFail0 ws1 m1 hws1L hm1) (fun hne1 => ?_)
              have hcvEq : gcv = ecv :=
                hr1 (by rcases hr101 with rfl | rfl; exact absurd rfl hne1; rfl)
              have hm1R :
                  (Eq m_ro ⋆ (worklistMem wlPtr pairsPtr capPairs maxSteps ws1 ⋆ R)) m1 := by
                sep_ac hm1
              refine wp_check_name_field hGet hNameEq 1#32 hgind heind hgindR heindR hm1R
                (hFail0 ws1 m1 hws1L hm1) rfl fun hindEq => ?_
              refine wp_check_nat_field hGet hNatEq 2#32 hgcidx hecidx hgcidxR hecidxR hm1R
                (hFail0 ws1 m1 hws1L hm1) rfl fun hcidxEq => ?_
              refine wp_check_nat_field hGet hNatEq 3#32 hgnp henp hgnpR henpR hm1R
                (hFail0 ws1 m1 hws1L hm1) rfl fun hnpEq => ?_
              refine wp_check_nat_field hGet hNatEq 4#32 hgnf henf hgnfR henfR hm1R
                (hFail0 ws1 m1 hws1L hm1) rfl fun hnfEq => ?_
              refine hQ 1#32 ws1 m1 hws1L (fun _ => ?_) (Or.inr rfl) hm1
              simp [roCheckPinEntryPure, hk3, hgu0, heu0, hcvEq, hindEq, hcidxEq, hnpEq, hnfEq]
            · refine wp_cmp_eq_jnz (fun hk4 => ?_) (fun hkNe4 => ?_)
              · refine wp_cmp_ne_jnz (fun _ => hFail0 ws m rfl hm) (fun ht7 => ?_)
                obtain ⟨gcv, gall, gnp, gni, gnmo, gnmi, grules, gk, gu,
                  gcvP, gallP, gnpP, gniP, gnmoP, gnmiP, grP, rfl, hgcv, hgall, hgnp, hgni,
                  hgnmo, hgnmi, hgr, hgk, hgu, hgcvR, hgallR, hgnpR, hgniR, hgnmoR, hgnmiR,
                  hgrR⟩ := roConstInfo_rec_unpack hgot hgcV ht7
                obtain ⟨ecv, eall, enp, eni, enmo, enmi, erules, ek, eu,
                  ecvP, eallP, enpP, eniP, enmoP, enmiP, erP, rfl, hecv, heall, henp, heni,
                  henmo, henmi, her, hek, heu, hecvR, heallR, henpR, heniR, henmoR, henmiR,
                  herR⟩ := roConstInfo_rec_unpack hexp hecV (hteq.symm.trans ht7)
                refine wp_check_u8_ne_imm hGet8 57#32 0#8 hgu hmR (hFail0 ws m rfl hm) rfl
                  fun hgu0 => ?_
                refine wp_check_u8_ne_imm hGet8 57#32 0#8 heu hmR (hFail0 ws m rfl hm) rfl
                  fun heu0 => ?_
                refine wp_check_u8_ne_pair hGet8 56#32 hgk hek hmR (hFail0 ws m rfl hm) rfl
                  fun hkEq => ?_
                refine wp_call_ro_ctor_get hGet (by simpa using hgcv) hmR ?_
                refine wp_call_ro_ctor_get hGet (by simpa using hecv) hmR ?_
                refine wp_call_ro_check_cval hCval hgcvR hecvR hwl hwsL hcap hm ?_
                intro r1 ws1 m1 hws1L hr1 hr101 hm1
                refine wp_cmp_eq_jnz (fun _ => hFail0 ws1 m1 hws1L hm1) (fun hne1 => ?_)
                have hcvEq : gcv = ecv :=
                  hr1 (by rcases hr101 with rfl | rfl; exact absurd rfl hne1; rfl)
                have hm1R :
                    (Eq m_ro ⋆ (worklistMem wlPtr pairsPtr capPairs maxSteps ws1 ⋆ R)) m1 := by
                  framecalc using hm1
                refine wp_check_list_name_field hGet hListNm 1#32 hgall heall hgallR heallR hm1R
                  (hFail0 ws1 m1 hws1L hm1) rfl fun hallEq => ?_
                refine wp_check_nat_field hGet hNatEq 2#32 hgnp henp hgnpR henpR hm1R
                  (hFail0 ws1 m1 hws1L hm1) rfl fun hnpEq => ?_
                refine wp_check_nat_field hGet hNatEq 3#32 hgni heni hgniR heniR hm1R
                  (hFail0 ws1 m1 hws1L hm1) rfl fun hniEq => ?_
                refine wp_check_nat_field hGet hNatEq 4#32 hgnmo henmo hgnmoR henmoR hm1R
                  (hFail0 ws1 m1 hws1L hm1) rfl fun hnmoEq => ?_
                refine wp_check_nat_field hGet hNatEq 5#32 hgnmi henmi hgnmiR henmiR hm1R
                  (hFail0 ws1 m1 hws1L hm1) rfl fun hnmiEq => ?_
                refine wp_call_ro_ctor_get hGet (roCell64_off hgr) hm1R ?_
                refine wp_call_ro_ctor_get hGet (roCell64_off her) hm1R ?_
                refine wp_call_ro_check_rec_rules hRecR hgrR herR hwl (by omega) hcap hm1 ?_
                intro r3 ws2 m2 hws2L hr3 hr301 hm2
                refine hQ r3 ws2 m2 (hws2L.trans hws1L) (fun h1 => ?_) hr301 hm2
                simp [roCheckPinEntryPure, hk4, hgu0, heu0, hkEq, hcvEq, hallEq,
                  hnpEq, hniEq, hnmoEq, hnmiEq, hr3 h1]
              · refine wp_cmp_eq_jnz (fun hk5 => ?_) (fun _ => hFail0 ws m rfl hm)
                refine wp_cmp_ne_jnz (fun _ => hFail0 ws m rfl hm) (fun ht4 => ?_)
                obtain ⟨gcv, gqk, gcvP, rfl, hgcv, hgqk, hgcvR⟩ :=
                  roConstInfo_quot_unpack hgot hgcV ht4
                obtain ⟨ecv, eqk, ecvP, rfl, hecv, heqk, hecvR⟩ :=
                  roConstInfo_quot_unpack hexp hecV (hteq.symm.trans ht4)
                refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off hgqk) hmR ?_
                refine wp_call_ro_ctor_get_u8 hGet8 (roCell8_off heqk) hmR ?_
                refine wp_cmp_ne_vv_jnz (fun _ => hFail0 ws m rfl hm) (fun hqkEq32 => ?_)
                have hqkEq : gqk = eqk := by bv_omega
                refine wp_cmp_ugt_jnz (fun _ => hFail0 ws m rfl hm) (fun hqkLe3 => ?_)
                have hqkLe : gqk.toNat ≤ 3 := by
                  dsimp only at hqkLe3
                  bv_omega
                refine wp_call_ro_ctor_get hGet (by simpa using hgcv) hmR ?_
                refine wp_call_ro_ctor_get hGet (by simpa using hecv) hmR ?_
                refine wp_call_ro_check_cval hCval hgcvR hecvR hwl hwsL hcap hm ?_
                intro r1 ws1 m1 hws1L hr1 hr101 hm1
                refine hQ r1 ws1 m1 hws1L (fun h1 => ?_) hr101 hm1
                simp [roCheckPinEntryPure, hk5, hqkEq, hr1 h1]
                exact hqkEq ▸ hqkLe

/-! ## 4. `lk_ro_verify_env_pinned` -/

theorem lk_ro_verify_env_pinned_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hEnvFind : Γ.Has "lk_ro_env_find" lkRoEnvFindSpec)
    (hCheckPin : Γ.Has "lk_ro_check_pin_entry" lkRoCheckPinEntrySpec) :
    ∀ xs m Q X, lkRoVerifyEnvPinnedSpec xs m Q X →
      Func.wp Γ lk_ro_verify_env_pinned.body xs m Q X := by
  dsimp [lk_ro_verify_env_pinned]
  rintro ⟨env, pinsPtr, numPins, wlPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, em, pins, pairsPtr, capPairs, maxSteps, ws, R,
      henv, hpins, hpinsL, hpinsPtrNe, hwl, hwsL, hcap16, hm, hQ⟩
  unfold Func.wp lk_ro_verify_env_pinned_body
  have henvPtr : env ≠ 0#64 ∧ (env &&& 1#64) = 0#64 := by
    rcases henv with ⟨_, _, _, _, hne, hev, _⟩; exact ⟨hne, hev⟩
  have hmU : (Eq m_ro ⋆ (cell64 wlPtr pairsPtr ⋆ cell64 (wlPtr + 8#64) capPairs ⋆
      cell64 (wlPtr + 16#64) maxSteps ⋆ array64 pairsPtr ws ⋆ R)) m := by
    unfold worklistMem at hm; sep_ac hm
  have hFail0 : ∀ (ws' : List (BitVec 64)) (m' : Mem 64), ws'.length = ws.length →
      (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws' ⋆ R) m' → Q (0#32, ()) m' :=
    fun ws' m' hl hm' => hQ 0#32 ws' m' hl (fun h => by cases h) (Or.inl rfl) hm'
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr henvPtr.1, henvPtr.2, beq_self_eq_true, Bool.and_self,
        ↓reduceIte]
    fsteps_nogrp
    · tactic => exact hFail0 ws m rfl hm
    · tactic => exact hFail0 ws m rfl hm
    · tactic => exact hFail0 ws m rfl hm
    · ftactic =>
        have hcap64 : 64 ≤ capPairs.toNat := by
          have : (64 : BitVec 64).toNat = 64 := rfl
          omega
        have hpinsPos : 0 < pins.length := by
          have hnz : numPins ≠ 0#64 := by assumption
          have hto : numPins.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
          omega
        let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
          i.toNat ≤ pins.length ∧
          ∃ ws' : List (BitVec 64),
            ws'.length = ws.length ∧
            (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws' ⋆ R) m' ∧
            ∀ k (hk : k < pins.length), k < i.toNat →
              let p := pins[k]'hk
              match roEnvFindPure em p.name with
              | none => False
              | some got => roCheckPinEntryPure got p.expected p.kind = true
        refine wp_loop_inv Inv (fun (i, ()) _ => pins.length - i.toNat)
          (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
        · exact hJ (0#64, ()) m
            ⟨Nat.zero_le _, ws, rfl, hm, fun _ _ hk => absurd hk (by simp)⟩
        rcases hInv with ⟨hiLe, ws', hws'L, hm', hpreOk⟩
        clear hm hmU
        by_cases hiGe : pins.length ≤ i.toNat
        · have hultI : i.ult numPins = false := by
            unfold BitVec.ult; rw [← hpinsL]; simp; omega
          have hneEmpty : (!pins.isEmpty) = true := by
            cases pins with
            | nil => simp at hpinsPos
            | cons _ _ => rfl
          have hallPin : roVerifyEnvPinnedPure em pins = true := by
            unfold roVerifyEnvPinnedPure
            rw [hneEmpty, Bool.true_and]
            apply list_all_of_forall_getElem; intro k hk
            have h := hpreOk k hk (by omega)
            dsimp only at h
            cases hf : roEnvFindPure em pins[k].name with
            | none => rw [hf] at h; exact False.elim h
            | some got => rw [hf] at h; exact h
          sym =>
            fsteps
            tactic =>
              exact hQ 1#32 ws' m' hws'L (fun _ => hallPin) (Or.inr rfl) hm'
        have hiLt : i.toNat < pins.length := by omega
        have hultI : i.ult numPins = true := by
          unfold BitVec.ult; rw [← hpinsL]; simpa using hiLt
        rcases hpins with ⟨hpFit, hpAt⟩
        obtain ⟨nmPtr, expPtr, hcNm, hcExp, hcKind, hnmRo, hnmD, hexpRo⟩ :=
          hpAt i.toNat hiLt
        have hmul32 : i * 32#64 = BitVec.ofNat 64 (i.toNat * 32) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hcNm' : RoCell64 m_ro (pinsPtr + i * 32#64) nmPtr := by
          rw [hmul32]; exact hcNm
        have hcExp' : RoCell64 m_ro (pinsPtr + i * 32#64 + 8#64) expPtr := by
          rw [hmul32]; exact hcExp
        have hcKind' :
            RoCell32 m_ro (pinsPtr + i * 32#64 + 16#64) (pins[i.toNat]'hiLt).kind := by
          rw [hmul32]; exact hcKind
        have hm'U : (Eq m_ro ⋆ (cell64 wlPtr pairsPtr ⋆ cell64 (wlPtr + 8#64) capPairs ⋆
            cell64 (wlPtr + 16#64) maxSteps ⋆ array64 pairsPtr ws' ⋆ R)) m' := by
          unfold worklistMem at hm'; framecalc using hm'
        sym =>
          fsteps_nogrp
          ftactic => refine wp_load_ro64 hcNm' hm'U ?_
          fsteps_nogrp
          ftactic =>
            unfold worklistMem at hm'
            have hsplit : array64 pairsPtr ws' =
                (array64 pairsPtr (ws'.take 64) ⋆
                  array64 (pairsPtr + BitVec.ofNat 64 (8 * 64)) (ws'.drop 64)) :=
              array64_split_at (by omega)
            rw [hsplit] at hm'
            apply wp_call_of_spec; apply hEnvFind
            refine ⟨m_ro, em, (pins[i.toNat]'hiLt).name, ws'.take 64,
              (array64 (pairsPtr + BitVec.ofNat 64 (8 * 64)) (ws'.drop 64) ⋆
                cell64 wlPtr pairsPtr ⋆ cell64 (wlPtr + 8#64) capPairs ⋆
                cell64 (wlPtr + 16#64) maxSteps ⋆ R),
              henv, hnmRo, hnmD, by rw [List.length_take_of_le (by omega)]; rfl,
              by rw [List.length_take_of_le (by omega)]; decide, by framecalc using hm', ?_⟩
            intro gotCi pathWs1 m1 hp1L hgotFind hm1
            let ws1 := pathWs1 ++ ws'.drop 64
            have hws1L : ws1.length = ws.length := by
              simp [ws1, hp1L]; omega
            have hm1W :
                (Eq m_ro ⋆ worklistMem wlPtr pairsPtr capPairs maxSteps ws1 ⋆ R) m1 := by
              unfold worklistMem
              rw [array64_append, hp1L, List.length_take_of_le (by omega)]; framecalc using hm1
            by_cases hgot0 : gotCi = 0#64
            · subst hgot0; sym => fsteps; tactic => exact hFail0 ws1 m1 hws1L hm1W
            obtain ⟨gotVal, hfindEq, hgotCiRo⟩ := hgotFind hgot0
            have hm1R :
                (Eq m_ro ⋆ (worklistMem wlPtr pairsPtr capPairs maxSteps ws1 ⋆ R)) m1 := by
              framecalc using hm1W
            sym =>
              fsteps_nogrp
              ftactic => refine wp_load_ro64 hcExp' hm1R ?_
              fsteps_nogrp
              ftactic => refine wp_load_ro32 hcKind' hm1R ?_
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hCheckPin
                refine ⟨m_ro, gotVal, (pins[i.toNat]'hiLt).expected,
                  pairsPtr, capPairs, maxSteps,
                  ws1, R, hgotCiRo, hexpRo, hwl, by omega, hcap16, hm1W, ?_⟩
                intro r ws2 m2 hws2L hr hr01 hm2; rcases hr01 with rfl | rfl
                · sym => fsteps; tactic => exact hFail0 ws2 m2 (hws2L.trans hws1L) hm2
                have hpinOk := hr rfl
                have hnext : (i + 1).toNat = i.toNat + 1 := by bv_omega
                sym =>
                  fsteps_nogrp
                  · tactic => bv_omega
                  · tactic =>
                      refine ⟨by omega, ws2, hws2L.trans hws1L, hm2, fun k hk hkiLt => ?_⟩
                      by_cases hki : k = i.toNat
                      · subst k; dsimp only; rw [hfindEq]; exact hpinOk
                      · exact hpreOk k hk (by omega)

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvVerify
