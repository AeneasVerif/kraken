/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Canonical `<= std3` Axiom Type-Shape Checker WPs & End-to-End `Std3DeclPolicy` WPs
(`SingleFile/UnivCanonAxiomsWp`)

100% architecture-free (`0` ISA imports, `set_option framecalc.check true`, `XPost := False`,
`<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`) verification of ALL `14` canonical
`<= std3` axiom leaf/type-shape checkers in `SingleFile/Decode.lean:206-414` and end-to-end
semantic soundness of `lk_sf_check_canon_std3_axiom` → `Env.DeclCicBridge.Std3DeclPolicy`,
building on `SingleFile/UnivCanonAxiomsWpBase`:

1. **All `14/14` Leaf & Type-Shape FrameCalc WPs (`Decode.lean:206-414`):**
   `lk_sf_name_is_{str1,str2}`, `lk_sf_lvl_is_{one,param,max_one_param}`,
   `lk_sf_expr_is_{bvar,sort_zero,sort_param,const0,const1_lvl,quot_mk_app}`, and
   `lk_sf_check_{propext,choice,quot_sound}_type`.
2. **Inhabited Concrete `LkSfCanonAxSpecs` Instance (`lkSfCanonAxSpecsCanon`):**
   Plugs directly into `SingleFile/WpDecode.lean:lk_sf_check_canon_std3_axiom_wp` to yield
   `lk_sf_check_canon_std3_axiom_ro_wp`, `lk_sf_check_canon_std3_axiom_twoZone_wp`, and
   `lk_sf_check_canon_std3_axiom_heapOnly_wp` → `Std3DeclPolicy env lkenv (.axDecl av)`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivCanonAxiomsWp leaked arch imports: {arch.toList}"

public section

/-! ## 4. All `14/14` Canonical-Axiom Helper Specs & FrameCalc WPs (`Decode.lean:206-414`) -/

private theorem roName_ptr_ne_one {m_ro : Mem 64} {p : BitVec 64} {nm : RoNameVal}
    (h : RoName m_ro p nm) (hne : nm ≠ .anon) : p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ p ≠ 1#64 := by
  cases nm with
  | anon => exact absurd rfl hne
  | str _ _ _ | num _ _ _ =>
    rcases h with ⟨_, _, _, h0, hev, _⟩; exact ⟨h0, hev, fun h1 => by rw [h1] at hev; cases hev⟩

private theorem roLevel_ptr_ne_one {m_ro : Mem 64} {p : BitVec 64} {lv : RoLevelVal}
    (h : RoLevel m_ro p lv) (hne : lv ≠ .zero) : p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ p ≠ 1#64 := by
  cases lv with
  | zero => exact absurd rfl hne
  | succ _ | param _ | mvar _ =>
    rcases h with ⟨_, _, h0, hev, _⟩; exact ⟨h0, hev, fun h1 => by rw [h1] at hev; cases hev⟩
  | max _ _ | imax _ _ =>
    rcases h with ⟨_, _, _, h0, hev, _⟩; exact ⟨h0, hev, fun h1 => by rw [h1] at hev; cases hev⟩

private theorem roListLevel_cons_ne_one {m_ro : Mem 64} {p : BitVec 64} {x : RoLevelVal}
    {xs : List RoLevelVal} (h : RoListLevel m_ro p (x :: xs)) : p ≠ 1#64 := by
  rcases h with ⟨_, _, _, _, hev, _⟩; exact fun h1 => by rw [h1] at hev; cases hev

private theorem roListName_cons_ne_one {m_ro : Mem 64} {p : BitVec 64} {x : RoNameVal}
    {xs : List RoNameVal} (h : RoListName m_ro p (x :: xs)) : p ≠ 1#64 := by
  rcases h with ⟨_, _, _, _, hev, _⟩; exact fun h1 => by rw [h1] at hev; cases hev

private def roLevelTag : RoLevelVal → BitVec 32
  | .zero => 0#32 | .succ _ => 1#32 | .max _ _ => 2#32
  | .imax _ _ => 3#32 | .param _ => 4#32 | .mvar _ => 5#32

private theorem roLevel_hdr_tag {m_ro : Mem 64} {p : BitVec 64} {lv : RoLevelVal}
    (h : RoLevel m_ro p lv) (hne : lv ≠ .zero) :
    ∃ hdr : BitVec 64,
      p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = roLevelTag lv ∧ RoCell64 m_ro p hdr := by
  cases lv with
  | zero => exact absurd rfl hne
  | succ _ | param _ | mvar _ =>
    rcases h with ⟨hdr, _, h0, hv, ht, hcH, _⟩; exact ⟨hdr, h0, hv, ht, hcH⟩
  | max _ _ | imax _ _ =>
    rcases h with ⟨hdr, _, _, h0, hv, ht, hcH, _⟩; exact ⟨hdr, h0, hv, ht, hcH⟩

private def roExprTag : RoExprVal → BitVec 32
  | .bvar _ _ => 0#32 | .fvar _ _ => 1#32 | .mvar _ _ => 2#32 | .sort _ _ => 3#32
  | .const _ _ _ => 4#32 | .app _ _ _ => 5#32 | .lam _ _ _ _ _ => 6#32
  | .forallE _ _ _ _ _ => 7#32 | .letE _ _ _ _ _ _ => 8#32 | .lit _ _ => 9#32
  | .mdata _ _ => 10#32 | .proj _ _ _ _ => 11#32

private theorem roExpr_hdr_tag {m_ro : Mem 64} {p : BitVec 64} {e : RoExprVal}
    (h : RoExpr m_ro p e) :
    ∃ hdr : BitVec 64,
      p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = roExprTag e ∧ RoCell64 m_ro p hdr := by
  cases e with
  | bvar _ _ | fvar _ _ | mvar _ _ | sort _ _ | lit _ _ =>
    rcases h with ⟨_, ⟨hdr, hn, hv, ht, _, hcH, _⟩, _⟩; exact ⟨hdr, hn, hv, ht, hcH⟩
  | const _ _ _ | app _ _ _ | mdata _ _ =>
    rcases h with ⟨_, _, ⟨hdr, hn, hv, ht, _, hcH, _⟩, _⟩; exact ⟨hdr, hn, hv, ht, hcH⟩
  | lam _ _ _ _ _ | forallE _ _ _ _ _ | proj _ _ _ _ =>
    rcases h with ⟨_, _, _, ⟨hdr, hn, hv, ht, _, hcH, _⟩, _⟩; exact ⟨hdr, hn, hv, ht, hcH⟩
  | letE _ _ _ _ _ _ =>
    rcases h with ⟨_, _, _, _, ⟨hdr, hn, hv, ht, _, hcH, _⟩, _⟩; exact ⟨hdr, hn, hv, ht, hcH⟩

private theorem roExpr_eq_app {m_ro : Mem 64} {p : BitVec 64} {e : RoExprVal}
    (h : RoExpr m_ro p e) (ht : roExprTag e = 5#32) :
    ∃ d f a fP aP, e = .app d f a ∧ RoCell64 m_ro (p + 8#64) fP ∧ RoCell64 m_ro (p + 16#64) aP ∧
      RoExpr m_ro fP f ∧ RoExpr m_ro aP a := by
  cases e with
  | app d f a =>
    rcases h with ⟨fP, aP, _, hc0, hc1, hf, ha⟩
    exact ⟨d, f, a, fP, aP, rfl, hc0, hc1, hf, ha⟩
  | _ => simp [roExprTag] at ht

private theorem roExpr_eq_forallE {m_ro : Mem 64} {p : BitVec 64} {e : RoExprVal}
    (h : RoExpr m_ro p e) (ht : roExprTag e = 7#32) :
    ∃ d bi nm ty bd tP bP, e = .forallE d bi nm ty bd ∧ RoCell64 m_ro (p + 16#64) tP ∧
      RoCell64 m_ro (p + 24#64) bP ∧ RoExpr m_ro tP ty ∧ RoExpr m_ro bP bd := by
  cases e with
  | forallE d bi nm ty bd =>
    rcases h with ⟨_, tP, bP, _, _, hc1, hc2, _, _, hty, hbd⟩
    exact ⟨d, bi, nm, ty, bd, tP, bP, rfl, hc1, hc2, hty, hbd⟩
  | _ => simp [roExprTag] at ht

private theorem roExpr_eq_const {m_ro : Mem 64} {p : BitVec 64} {e : RoExprVal}
    (h : RoExpr m_ro p e) (ht : roExprTag e = 4#32) :
    ∃ d nm us nP uP, e = .const d nm us ∧ RoCell64 m_ro (p + 8#64) nP ∧
      RoCell64 m_ro (p + 16#64) uP ∧ RoName m_ro nP nm ∧ RoListLevel m_ro uP us := by
  cases e with
  | const d nm us =>
    rcases h with ⟨nP, uP, _, hc0, hc1, hnm, hus⟩
    exact ⟨d, nm, us, nP, uP, rfl, hc0, hc1, hnm, hus⟩
  | _ => simp [roExprTag] at ht

private theorem limbsVal_pos_of_getLast_ne_zero :
    ∀ {xs : List (BitVec 64)}, xs ≠ [] → xs.getLast? ≠ some 0#64 → 0 < limbsVal xs
  | [], hne, _ => absurd rfl hne
  | [w], _, hlast => by
    simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
    have hw : w.toNat ≠ 0 := fun h0 =>
      hlast (by simp [BitVec.eq_of_toNat_eq (h0.trans (rfl : (0#64 : BitVec 64).toNat = 0).symm)])
    omega
  | w :: y :: ys, _, hlast => by
    simp only [limbsVal_cons]
    have hpos := limbsVal_pos_of_getLast_ne_zero (List.cons_ne_nil y ys) (by simpa using hlast)
    exact Nat.add_pos_right w.toNat (Nat.mul_pos (by decide) hpos)

private theorem roNat_eq_box_iff {m_ro : Mem 64} {p idx : BitVec 64} {n : Nat}
    (hn : RoNat m_ro p n) : p = ((idx <<< 1#64) ||| 1#64) ↔ n = roBvarIdx idx := by
  have hboxOdd : (((idx <<< 1#64) ||| 1#64) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with | zero => simp | succ _ => simp [BitVec.getLsbD_and]
  rcases hn with ⟨hodd, rfl⟩ | ⟨hdr, mpAlloc, mpSize, mpD, limbs, _, hev, _, hpos, _, _, hlen,
      _, hlast, hlen1, _, _, hval⟩
  · refine ⟨fun h => h ▸ rfl, fun heq => ?_⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero =>
      have h1 := congrArg (fun x : BitVec 64 => x.getLsbD 0) hodd
      have h2 := congrArg (fun x : BitVec 64 => x.getLsbD 0) hboxOdd
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_one, show (0 : Nat) < 64 by decide,
        decide_true, Bool.and_true] at h1 h2
      rw [h1, h2]
    | succ k =>
      have hk := congrArg (fun x : BitVec 64 => x.getLsbD k) (BitVec.eq_of_toNat_eq heq)
      simp only [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
        show (1#64 : BitVec 64).toNat = 1 from rfl] at hk
      simpa [Nat.add_comm] using hk
  · have hge : 2 ^ 63 ≤ n := by
      have hge1 : 1 ≤ limbs.length := by have ⟨h1, _, _, _⟩ := mpz_size_pos_props hpos; omega
      cases limbs with
      | nil => simp at hge1
      | cons w rest =>
        cases rest with
        | nil =>
          have hgt := hlen1 rfl
          simp only [List.getElem?_cons_zero, Option.getD_some, BitVec.ule, decide_eq_false_iff_not,
            Nat.not_le] at hgt
          have hmax : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
          simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero] at hval; omega
        | cons y ys =>
          have hp := limbsVal_pos_of_getLast_ne_zero (List.cons_ne_nil y ys) (by simpa using hlast)
          simp only [limbsVal_cons] at hval
          have hmul : 2 ^ 64 ≤ 2 ^ 64 * limbsVal (y :: ys) := Nat.le_mul_of_pos_right _ hp
          have h263 : 2 ^ 63 ≤ 2 ^ 64 := by decide
          rw [hval]; exact Nat.le_trans h263 (Nat.le_trans hmul (Nat.le_add_left _ _))
    have hlt : roBvarIdx idx < 2 ^ 63 := by
      unfold roBvarIdx; rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
      have := ((idx <<< 1#64) ||| 1#64).isLt; show (((idx <<< 1#64) ||| 1#64).toNat >>> 1) < 2 ^ 63
      omega
    exact ⟨(fun heq => by rw [heq] at hev; rw [hboxOdd] at hev; cases hev), fun heq => by omega⟩

private theorem wp_ro_is_ptr1 {Γ : Env} (h : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {p : BitVec 64}
    {k : Tup Val [i32] → Expr Val Cont rs} (hne : p ≠ 0#64) (hev : (p &&& 1#64) = 0#64)
    (hk : wp Γ Q X (k (1#32, ())) m) :
    wp Γ Q X (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (.var p, ()) k) m := by
  apply wp_call_ro_is_ptr h
  simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  exact hk

private theorem wp_ro_is_ptr0 {Γ : Env} (h : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i32] → Expr Val Cont rs} (hk : wp Γ Q X (k (0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (.var 1#64, ()) k) m := by
  apply wp_call_ro_is_ptr h; simpa using hk

private theorem wp_ro_tag {Γ : Env} (h : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {p hdr : BitVec 64} {tag : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hne : p ≠ 0#64) (hev : (p &&& 1#64) = 0#64) (hc : RoCell64 m_ro p hdr)
    (htg : hdrTag hdr = tag) (hm : (Eq m_ro ⋆ F) m) (hk : wp Γ Q X (k (tag, ())) m) :
    wp Γ Q X (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (.var p, ()) k) m :=
  wp_call_ro_obj_tag_ptr h hne hev hc hm (htg ▸ hk)

private theorem wp_ro_get0 {Γ : Env} (h : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {p v : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hc : RoCell64 m_ro (p + 8#64) v) (hm : (Eq m_ro ⋆ F) m) (hk : wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64]) (.var p, .imm 0#32, ()) k) m
    := wp_call_ro_ctor_get h (by simpa using hc) hm hk

private theorem wp_ro_get1 {Γ : Env} (h : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {p v : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hc : RoCell64 m_ro (p + 16#64) v) (hm : (Eq m_ro ⋆ F) m) (hk : wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64]) (.var p, .imm 1#32, ()) k) m
    := wp_call_ro_ctor_get h (by
      dsimp only [Arg.val]
      rw [show ((1#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) = 8#64 from rfl,
        BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]; exact hc) hm hk

private theorem wp_ro_get2 {Γ : Env} (h : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {p v : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hc : RoCell64 m_ro (p + 24#64) v) (hm : (Eq m_ro ⋆ F) m) (hk : wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64]) (.var p, .imm 2#32, ()) k) m
    := wp_call_ro_ctor_get h (by
      dsimp only [Arg.val]
      rw [show ((2#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) = 16#64 from rfl,
        BitVec.add_assoc, show (8#64 : BitVec 64) + 16#64 = 24#64 from rfl]; exact hc) hm hk

private theorem wp_guard_name_str {Γ : Env} (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {p : BitVec 64} {nm : RoNameVal} {rest : Expr Val Cont [i32]}
    (hnm : RoName m_ro p nm) (hm : (Eq m_ro ⋆ F) m)
    (hNot : (∀ pre s hsh, nm ≠ .str pre s hsh) → Q (0#32, ()) m)
    (hOk : ∀ pre s hsh preP strP, nm = .str pre s hsh →
      RoCell64 m_ro (p + 8#64) preP → RoCell64 m_ro (p + 16#64) strP →
      RoName m_ro preP pre → RoString m_ro strP s → wp Γ Q X rest m) :
    wp Γ Q X (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (.var p, ()) fun ip =>
      .let_ ⟨.cmp .eq i32 .bool, (.var ip.1, .imm 0, ())⟩ fun b1 =>
        .jnz (.var b1.1) (.ret (.imm 0, ()))
          (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (.var p, ()) fun tg =>
            .let_ ⟨.cmp .ne i32 .bool, (.var tg.1, .imm 1, ())⟩ fun b2 =>
              .jnz (.var b2.1) (.ret (.imm 0, ())) rest)) m := by
  cases nm with
  | anon =>
    have h1 : p = 1#64 := hnm; subst h1
    exact wp_ro_is_ptr0 hIsPtr (by c0_hsteps; exact hNot (by simp))
  | num _ _ _ =>
    rcases hnm with ⟨_, _, _, hne, hev, htag, hcH, _⟩
    refine wp_ro_is_ptr1 hIsPtr hne hev ?_; c0_hsteps
    exact wp_ro_tag hTag hne hev hcH htag hm (by c0_hsteps; exact hNot (by simp))
  | str pre s hsh =>
    rcases hnm with ⟨_, preP, strP, hne, hev, htag, hcH, hc0, hc1, _, hpre, hstr⟩
    refine wp_ro_is_ptr1 hIsPtr hne hev ?_; c0_hsteps
    refine wp_ro_tag hTag hne hev hcH htag hm ?_; c0_hsteps
    exact hOk pre s hsh preP strP rfl hc0 hc1 hpre hstr

private theorem wp_guard_lvl_tag {Γ : Env} (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {p : BitVec 64} {lv : RoLevelVal} {k : BitVec 32} {rest : Expr Val Cont [i32]}
    (hlv : RoLevel m_ro p lv) (hm : (Eq m_ro ⋆ F) m)
    (hNot : (lv = .zero ∨ roLevelTag lv ≠ k) → Q (0#32, ()) m)
    (hOk : lv ≠ .zero → roLevelTag lv = k → wp Γ Q X rest m) :
    wp Γ Q X (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (.var p, ()) fun ip =>
      .let_ ⟨.cmp .eq i32 .bool, (.var ip.1, .imm 0, ())⟩ fun b1 =>
        .jnz (.var b1.1) (.ret (.imm 0, ()))
          (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (.var p, ()) fun tg =>
            .let_ ⟨.cmp .ne i32 .bool, (.var tg.1, .imm k, ())⟩ fun b2 =>
              .jnz (.var b2.1) (.ret (.imm 0, ())) rest)) m := by
  by_cases hz : lv = .zero
  · subst hz; have h1 : p = 1#64 := hlv; subst h1
    exact wp_ro_is_ptr0 hIsPtr (by c0_hsteps; exact hNot (Or.inl rfl))
  obtain ⟨_, hn, hv, htg, hcH⟩ := roLevel_hdr_tag hlv hz
  refine wp_ro_is_ptr1 hIsPtr hn hv ?_; c0_hsteps
  refine wp_ro_tag hTag hn hv hcH htg hm ?_
  by_cases ht : roLevelTag lv = k
  · rw [ht]; c0_hsteps; exact hOk hz ht
  · c0_hsteps; exact hNot (Or.inr ht)

private theorem wp_guard_expr_tag {Γ : Env} (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {p : BitVec 64} {e : RoExprVal} {k : BitVec 32} {rest : Expr Val Cont [i32]}
    (he : RoExpr m_ro p e) (hm : (Eq m_ro ⋆ F) m) (hNot : roExprTag e ≠ k → Q (0#32, ()) m)
    (hOk : roExprTag e = k → wp Γ Q X rest m) :
    wp Γ Q X (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (.var p, ()) fun ip =>
      .let_ ⟨.cmp .eq i32 .bool, (.var ip.1, .imm 0, ())⟩ fun b1 =>
        .jnz (.var b1.1) (.ret (.imm 0, ()))
          (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (.var p, ()) fun tg =>
            .let_ ⟨.cmp .ne i32 .bool, (.var tg.1, .imm k, ())⟩ fun b2 =>
              .jnz (.var b2.1) (.ret (.imm 0, ())) rest)) m := by
  obtain ⟨_, hn, hv, htg, hcH⟩ := roExpr_hdr_tag he
  refine wp_ro_is_ptr1 hIsPtr hn hv ?_; c0_hsteps
  refine wp_ro_tag hTag hn hv hcH htg hm ?_
  by_cases ht : roExprTag e = k
  · rw [ht]; c0_hsteps; exact hOk ht
  · c0_hsteps; exact hNot ht

private theorem wp_guard_lvl_singleton {Γ : Env} (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {p : BitVec 64} {us : List RoLevelVal} {rest : Expr Val Cont [i32]}
    (hus : RoListLevel m_ro p us) (hm : (Eq m_ro ⋆ F) m)
    (hNot : (∀ lv, us ≠ [lv]) → Q (0#32, ()) m)
    (hOk : ∀ lv lvP, us = [lv] → RoCell64 m_ro (p + 8#64) lvP → RoLevel m_ro lvP lv →
      wp Γ Q X rest m) :
    wp Γ Q X (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (.var p, ()) fun ip =>
      .let_ ⟨.cmp .eq i32 .bool, (.var ip.1, .imm 0, ())⟩ fun b1 =>
        .jnz (.var b1.1) (.ret (.imm 0, ()))
          (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (.var p, ()) fun tg =>
            .let_ ⟨.cmp .ne i32 .bool, (.var tg.1, .imm 1, ())⟩ fun b2 =>
              .jnz (.var b2.1) (.ret (.imm 0, ()))
                (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64]) (.var p, .imm 1#32, ())
                  fun tl => .let_ ⟨.cmp .ne i64 .bool, (.var tl.1, .imm 1, ())⟩ fun b3 =>
                    .jnz (.var b3.1) (.ret (.imm 0, ())) rest))) m := by
  cases us with
  | nil =>
    have hp : p = 1#64 := hus; subst hp
    exact wp_ro_is_ptr0 hIsPtr (by c0_hsteps; exact hNot (by simp))
  | cons lv rest =>
    rcases hus with ⟨_, lvP, tlP, lne, lev, ltg, lcH, lc0, lc1, hlv, hrest⟩
    refine wp_ro_is_ptr1 hIsPtr lne lev ?_; c0_hsteps
    refine wp_ro_tag hTag lne lev lcH ltg hm ?_; c0_hsteps
    refine wp_ro_get1 hGet lc1 hm ?_
    cases rest with
    | cons _ _ =>
      have htl := roListLevel_cons_ne_one hrest
      c0_hsteps; exact hNot (by simp)
    | nil =>
      have htl : tlP = 1#64 := hrest; subst htl; c0_hsteps
      exact hOk lv lvP rfl lc0 hlv

theorem lkRoIsPtrSpec_mono : SpecMono lkRoIsPtrSpec := fun _ _ _ _ _ _ h hQ => hQ _ _ h
theorem lkRoObjTagSpec_mono : SpecMono lkRoObjTagSpec := by
  intro _ _ _ _ _ _ h hQ
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hdr, R, h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, hQ _ _ h2⟩
  · exact Or.inr (Or.inl ⟨h1, hQ _ _ h2⟩)
  · exact Or.inr (Or.inr ⟨hdr, R, h1, h2, h3, hQ _ _ h4⟩)
theorem lkRoCtorGetSpec_mono : SpecMono lkRoCtorGetSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, h⟩ hQ => ⟨v, R, hm, hQ _ _ h⟩
theorem lkRoCtorGetU8Spec_mono : SpecMono lkRoCtorGetU8Spec :=
  fun _ _ _ _ _ _ ⟨b, R, hm, h⟩ hQ => ⟨b, R, hm, hQ _ _ h⟩

/-! ### 4.1 `lk_sf_name_is_str1` & `lk_sf_name_is_str2` -/

@[expose] def lkSfNameIsStr1Spec : Spec [i64, i64, i64, i64] [i32] :=
  fun (nmPtr, sz, w0, w1, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (nm : RoNameVal) (R : Mem 64 → Prop),
      RoName m_ro nmPtr nm ∧ (Eq m_ro ⋆ R) m ∧
      Q (if roNameIsStr1Pure nm sz w0 w1 then 1#32 else 0#32, ()) m

theorem lkSfNameIsStr1Spec_mono : SpecMono lkSfNameIsStr1Spec :=
  fun _ _ _ _ _ _ ⟨m_ro, nm, R, hnm, hm, h⟩ hQ => ⟨m_ro, nm, R, hnm, hm, hQ _ _ h⟩

theorem lk_sf_name_is_str1_wp (Γ : Env) (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hStrP : Γ.Has "lk_ro_str_eq_packed" lkRoStrEqPackedSpec) :
    ∀ xs m Q X, lkSfNameIsStr1Spec xs m Q X → Func.wp Γ lk_sf_name_is_str1.body xs m Q X := by
  dsimp [lk_sf_name_is_str1]; rintro ⟨nmPtr, sz, w0, w1, ⟨⟩⟩ m Q X ⟨m_ro, nm, R, hnm, hm, hQ⟩
  unfold Func.wp lk_sf_name_is_str1_body; dsimp only
  refine wp_guard_name_str hIsPtr hTag hnm hm (fun hn => by
    cases nm with
    | str a b c => exact absurd rfl (hn a b c)
    | _ => simpa [roNameIsStr1Pure] using hQ)
    ?_
  rintro pre s hsh prePtr strPtr rfl hcPre hcStr hPre hStr
  refine wp_ro_get0 hGet hcPre hm ?_
  cases pre with
  | anon =>
    have hp1 : prePtr = 1#64 := hPre; subst hp1; c0_hsteps
    refine wp_ro_get1 hGet hcStr hm ?_; c0_hsteps
    apply wp_call_of_spec; apply hStrP; dsimp only [vals, Arg.val]
    refine ⟨m_ro, s, R, hStr, hm, ?_⟩
    have hEq : (if 1 ≤ sz.toNat ∧ sz.toNat ≤ 16 ∧ (s == packedBytes sz.toNat w0 w1) = true
        then (1#32 : BitVec 32) else 0#32) =
        (if roNameIsStr1Pure (.str .anon s hsh) sz w0 w1 then 1#32 else 0#32) := by
      simp [roNameIsStr1Pure, and_assoc]
    dsimp only; rw [hEq]; c0_hsteps; exact hQ
  | str _ _ _ | num _ _ _ =>
    have hpNe1 := (roName_ptr_ne_one hPre (by simp)).2.2
    simp only [roNameIsStr1Pure, Bool.false_eq_true, ↓reduceIte] at hQ; c0_hsteps; exact hQ

@[expose] def lkSfNameIsStr2Spec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (nmPtr, pSz, pW0, pW1, sSz, sW0, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (nm : RoNameVal) (R : Mem 64 → Prop),
      RoName m_ro nmPtr nm ∧ (Eq m_ro ⋆ R) m ∧
      Q (if roNameIsStr2Pure nm pSz pW0 pW1 sSz sW0 then 1#32 else 0#32, ()) m

theorem lkSfNameIsStr2Spec_mono : SpecMono lkSfNameIsStr2Spec :=
  fun _ _ _ _ _ _ ⟨m_ro, nm, R, hnm, hm, h⟩ hQ => ⟨m_ro, nm, R, hnm, hm, hQ _ _ h⟩

theorem lk_sf_name_is_str2_wp (Γ : Env) (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hStr1 : Γ.Has "lk_sf_name_is_str1" lkSfNameIsStr1Spec)
    (hStrP : Γ.Has "lk_ro_str_eq_packed" lkRoStrEqPackedSpec) :
    ∀ xs m Q X, lkSfNameIsStr2Spec xs m Q X → Func.wp Γ lk_sf_name_is_str2.body xs m Q X := by
  dsimp [lk_sf_name_is_str2]
  rintro ⟨nmPtr, pSz, pW0, pW1, sSz, sW0, ⟨⟩⟩ m Q X ⟨m_ro, nm, R, hnm, hm, hQ⟩
  unfold Func.wp lk_sf_name_is_str2_body; dsimp only
  refine wp_guard_name_str hIsPtr hTag hnm hm (fun hn => by
    cases nm with
    | str a b c => exact absurd rfl (hn a b c)
    | _ => simpa [roNameIsStr2Pure] using hQ)
    ?_
  rintro pre s hsh prePtr strPtr rfl hcPre hcStr hPre hStr
  refine wp_ro_get0 hGet hcPre hm ?_; c0_hsteps
  apply wp_call_of_spec; apply hStr1; dsimp only [vals, Arg.val]
  refine ⟨m_ro, pre, R, hPre, hm, ?_⟩; dsimp only
  by_cases hp : roNameIsStr1Pure pre pSz pW0 pW1 = true
  · rw [ite_eq_left hp]; c0_hsteps; refine wp_ro_get1 hGet hcStr hm ?_; c0_hsteps
    apply wp_call_of_spec; apply hStrP; dsimp only [vals, Arg.val]
    refine ⟨m_ro, s, R, hStr, hm, ?_⟩
    cases pre with
    | str pre2 p phsh =>
      cases pre2 with
      | anon =>
        have hEq : (if 1 ≤ sSz.toNat ∧ sSz.toNat ≤ 16 ∧
            (s == packedBytes sSz.toNat sW0 0) = true then (1#32 : BitVec 32) else 0#32) =
            (if roNameIsStr2Pure (.str (.str .anon p phsh) s hsh) pSz pW0 pW1 sSz sW0
             then 1#32 else 0#32) := by
          simp only [roNameIsStr1Pure, Bool.and_eq_true, decide_eq_true_eq] at hp
          simp [roNameIsStr2Pure, hp.1.1, hp.1.2, hp.2, and_assoc]
        dsimp only; rw [hEq]; c0_hsteps; exact hQ
      | _ => simp [roNameIsStr1Pure] at hp
    | _ => simp [roNameIsStr1Pure] at hp
  · rw [ite_eq_right hp]
    have h2f : roNameIsStr2Pure (.str pre s hsh) pSz pW0 pW1 sSz sW0 = false := by
      cases pre with
      | str pre2 _ _ =>
        cases pre2 with
        | anon =>
          have hpf := Bool.eq_false_iff.mpr hp; simp only [roNameIsStr1Pure] at hpf
          simp only [roNameIsStr2Pure, hpf, Bool.false_and]
        | _ => rfl
      | _ => rfl
    rw [h2f] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ; c0_hsteps; exact hQ

/-! ### 4.2 `lk_sf_lvl_is_one`, `lk_sf_lvl_is_param`, & `lk_sf_lvl_is_max_one_param` -/

@[expose] def lkSfLvlIsOneSpec : Spec [i64] [i32] :=
  fun (lvPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (lv : RoLevelVal) (R : Mem 64 → Prop),
      RoLevel m_ro lvPtr lv ∧ (Eq m_ro ⋆ R) m ∧ Q (if roLvlIsOnePure lv then 1#32 else 0#32, ()) m

theorem lkSfLvlIsOneSpec_mono : SpecMono lkSfLvlIsOneSpec :=
  fun _ _ _ _ _ _ ⟨m_ro, lv, R, hlv, hm, h⟩ hQ => ⟨m_ro, lv, R, hlv, hm, hQ _ _ h⟩

theorem lk_sf_lvl_is_one_wp (Γ : Env) (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec) :
    ∀ xs m Q X, lkSfLvlIsOneSpec xs m Q X → Func.wp Γ lk_sf_lvl_is_one.body xs m Q X := by
  dsimp [lk_sf_lvl_is_one]; rintro ⟨lvPtr, ⟨⟩⟩ m Q X ⟨m_ro, lv, R, hlv, hm, hQ⟩
  unfold Func.wp lk_sf_lvl_is_one_body; dsimp only
  refine wp_guard_lvl_tag hIsPtr hTag hlv hm (fun h => by
    cases lv <;> simp [roLevelTag] at h <;> simpa [roLvlIsOnePure] using hQ) fun _ ht => ?_
  cases lv with
  | succ u =>
    rcases hlv with ⟨_, uPtr, _, _, _, _, hc0, hu⟩
    c0_hsteps; refine wp_ro_get0 hGet hc0 hm ?_
    cases u with
    | zero =>
      have h1 : uPtr = 1#64 := hu; subst h1
      simpa [roLvlIsOnePure] using (by c0_hsteps; exact hQ : _)
    | _ =>
      have hne1 := (roLevel_ptr_ne_one hu (by simp)).2.2
      simp only [roLvlIsOnePure, Bool.false_eq_true, ↓reduceIte] at hQ; c0_hsteps; exact hQ
  | _ => simp [roLevelTag] at ht

@[expose] def lkSfLvlIsParamSpec : Spec [i64, i64] [i32] :=
  fun (lvPtr, uNmPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (lv : RoLevelVal) (uNm : RoNameVal) (R : Mem 64 → Prop),
      RoLevel m_ro lvPtr lv ∧ RoName m_ro uNmPtr uNm ∧ (Eq m_ro ⋆ R) m ∧
      ∀ (r : BitVec 32), (r = 0#32 ∨ r = 1#32) → (r = 1#32 → roLvlIsParamPure lv uNm = true) →
        (uNm.depth ≤ 64 → roLvlIsParamPure lv uNm = true → r = 1#32) → Q (r, ()) m

theorem lkSfLvlIsParamSpec_mono : SpecMono lkSfLvlIsParamSpec :=
  fun _ _ _ _ _ _ ⟨m_ro, lv, uNm, R, hlv, hu, hm, h⟩ hQ =>
    ⟨m_ro, lv, uNm, R, hlv, hu, hm, fun r h01 hs hc => hQ _ _ (h r h01 hs hc)⟩

theorem lk_sf_lvl_is_param_wp (Γ : Env) (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNeq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec) :
    ∀ xs m Q X, lkSfLvlIsParamSpec xs m Q X → Func.wp Γ lk_sf_lvl_is_param.body xs m Q X := by
  dsimp [lk_sf_lvl_is_param]; rintro ⟨lvPtr, uNmPtr, ⟨⟩⟩ m Q X ⟨m_ro, lv, uNm, R, hlv, hu, hm, hQ⟩
  unfold Func.wp lk_sf_lvl_is_param_body; dsimp only
  refine wp_guard_lvl_tag hIsPtr hTag hlv hm (fun h => hQ 0#32 (Or.inl rfl) (fun h0 => by cases h0)
    (fun _ hp => by cases lv <;> simp [roLevelTag] at h <;> simp [roLvlIsParamPure] at hp))
    fun _ ht => ?_
  cases lv with
  | param nm =>
    rcases hlv with ⟨_, nmPtr, _, _, _, _, hc0, hnm⟩
    refine wp_ro_get0 hGet hc0 hm ?_; c0_hsteps
    refine wp_call_ro_name_eq hNeq hnm hu hm fun r hr1 hiff h01 => ?_
    have hqr := hQ r h01 (fun h1 => by rw [hr1 h1]; simp [roLvlIsParamPure]) (fun hd hp => by
      simp only [roLvlIsParamPure, beq_iff_eq, RoLevelVal.param.injEq] at hp
      subst hp; exact (hiff hd hd).mpr rfl)
    c0_hsteps; exact hqr
  | _ => simp [roLevelTag] at ht

@[expose] def lkSfLvlIsMaxOneParamSpec : Spec [i64, i64] [i32] :=
  fun (lvPtr, uNmPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (lv : RoLevelVal) (uNm : RoNameVal) (R : Mem 64 → Prop),
      RoLevel m_ro lvPtr lv ∧ RoName m_ro uNmPtr uNm ∧ (Eq m_ro ⋆ R) m ∧
      ∀ (r : BitVec 32), (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → roLvlIsMaxOneParamPure lv uNm = true) →
        (uNm.depth ≤ 64 → roLvlIsMaxOneParamPure lv uNm = true → r = 1#32) → Q (r, ()) m

theorem lkSfLvlIsMaxOneParamSpec_mono : SpecMono lkSfLvlIsMaxOneParamSpec :=
  fun _ _ _ _ _ _ ⟨m_ro, lv, uNm, R, hlv, hu, hm, h⟩ hQ =>
    ⟨m_ro, lv, uNm, R, hlv, hu, hm, fun r h01 hs hc => hQ _ _ (h r h01 hs hc)⟩

theorem lk_sf_lvl_is_max_one_param_wp (Γ : Env) (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hOne : Γ.Has "lk_sf_lvl_is_one" lkSfLvlIsOneSpec)
    (hPar : Γ.Has "lk_sf_lvl_is_param" lkSfLvlIsParamSpec) :
    ∀ xs m Q X, lkSfLvlIsMaxOneParamSpec xs m Q X →
      Func.wp Γ lk_sf_lvl_is_max_one_param.body xs m Q X := by
  dsimp [lk_sf_lvl_is_max_one_param]
  rintro ⟨lvPtr, uNmPtr, ⟨⟩⟩ m Q X ⟨m_ro, lv, uNm, R, hlv, hu, hm, hQ⟩
  unfold Func.wp lk_sf_lvl_is_max_one_param_body; dsimp only
  refine wp_guard_lvl_tag hIsPtr hTag hlv hm (fun h => hQ 0#32 (Or.inl rfl) (fun h0 => by cases h0)
    (fun _ hp => by cases lv <;> simp [roLevelTag] at h <;> simp [roLvlIsMaxOneParamPure] at hp))
    fun _ ht => ?_
  cases lv with
  | max a b =>
    rcases hlv with ⟨_, _, _, _, _, _, _, hc0, hc1, ha, hb⟩
    refine wp_ro_get0 hGet hc0 hm ?_; c0_hsteps
    apply wp_call_of_spec; apply hOne; dsimp only [vals, Arg.val]
    refine ⟨m_ro, a, R, ha, hm, ?_⟩; dsimp only
    by_cases h1 : roLvlIsOnePure a = true
    · rw [ite_eq_left h1]
      have haEq : a = .succ .zero := by
        cases a with
        | succ x => cases x <;> simp [roLvlIsOnePure] at h1; rfl
        | _ => simp [roLvlIsOnePure] at h1
      subst haEq; c0_hsteps; refine wp_ro_get1 hGet hc1 hm ?_; c0_hsteps
      apply wp_call_of_spec; apply hPar; dsimp only [vals, Arg.val]
      refine ⟨m_ro, b, uNm, R, hb, hu, hm, fun r h01 hs hc => ?_⟩
      have hqr := hQ r h01
        (fun hr => by
          have hp := hs hr; simp only [roLvlIsParamPure, beq_iff_eq] at hp
          rw [hp]; simp [roLvlIsMaxOneParamPure])
        (fun hd hmp => by
          simp only [roLvlIsMaxOneParamPure, beq_iff_eq, RoLevelVal.max.injEq] at hmp
          exact hc hd (by rw [hmp.2]; simp [roLvlIsParamPure]))
      c0_hsteps; exact hqr
    · rw [ite_eq_right h1]
      have h0 := hQ 0#32 (Or.inl rfl) (fun h => by cases h) (fun _ hmp => by
        simp only [roLvlIsMaxOneParamPure, beq_iff_eq, RoLevelVal.max.injEq] at hmp
        exact False.elim (h1 (by rw [hmp.1]; rfl)))
      c0_hsteps; exact h0
  | _ => simp [roLevelTag] at ht

/-! ### 4.3 `lk_sf_expr_is_{bvar,sort_zero,sort_param,const0,const1_lvl}` -/

@[expose] def lkSfExprIsBvarSpec : Spec [i64, i64] [i32] :=
  fun (ePtr, idx, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (e : RoExprVal) (R : Mem 64 → Prop),
      RoExpr m_ro ePtr e ∧ (Eq m_ro ⋆ R) m ∧
      Q (if roExprIsBvarPure e (roBvarIdx idx) then 1#32 else 0#32, ()) m

theorem lkSfExprIsBvarSpec_mono : SpecMono lkSfExprIsBvarSpec :=
  fun _ _ _ _ _ _ ⟨m_ro, e, R, he, hm, h⟩ hQ => ⟨m_ro, e, R, he, hm, hQ _ _ h⟩

theorem lk_sf_expr_is_bvar_wp (Γ : Env) (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec) :
    ∀ xs m Q X, lkSfExprIsBvarSpec xs m Q X → Func.wp Γ lk_sf_expr_is_bvar.body xs m Q X := by
  dsimp [lk_sf_expr_is_bvar]; rintro ⟨ePtr, idx, ⟨⟩⟩ m Q X ⟨m_ro, e, R, he, hm, hQ⟩
  unfold Func.wp lk_sf_expr_is_bvar_body; dsimp only
  refine wp_guard_expr_tag hIsPtr hTag he hm (fun ht => by
    cases e <;> simp [roExprTag] at ht <;> simpa [roExprIsBvarPure] using hQ) fun ht => ?_
  cases e with
  | bvar _ n =>
    rcases he with ⟨p, _, hc0, hnat⟩; c0_hsteps; refine wp_ro_get0 hGet hc0 hm ?_
    by_cases hEq : p = ((idx <<< 1#64) ||| 1#64)
    · have hneq := (roNat_eq_box_iff hnat).mp hEq
      simp only [roExprIsBvarPure, hneq, beq_self_eq_true, ↓reduceIte] at hQ
      subst hEq; sym => fsteps
    · have hnne : n ≠ roBvarIdx idx := fun h => hEq ((roNat_eq_box_iff hnat).mpr h)
      simp only [roExprIsBvarPure, beq_false_of_ne hnne, Bool.false_eq_true, ↓reduceIte] at hQ
      sym => fsteps
  | _ => simp [roExprTag] at ht

@[expose] def lkSfExprIsSortZeroSpec : Spec [i64] [i32] :=
  fun (ePtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (e : RoExprVal) (R : Mem 64 → Prop),
      RoExpr m_ro ePtr e ∧ (Eq m_ro ⋆ R) m ∧
      Q (if roExprIsSortZeroPure e then 1#32 else 0#32, ()) m

theorem lkSfExprIsSortZeroSpec_mono : SpecMono lkSfExprIsSortZeroSpec :=
  fun _ _ _ _ _ _ ⟨m_ro, e, R, he, hm, h⟩ hQ => ⟨m_ro, e, R, he, hm, hQ _ _ h⟩

theorem lk_sf_expr_is_sort_zero_wp (Γ : Env) (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec) :
    ∀ xs m Q X, lkSfExprIsSortZeroSpec xs m Q X →
      Func.wp Γ lk_sf_expr_is_sort_zero.body xs m Q X := by
  dsimp [lk_sf_expr_is_sort_zero]; rintro ⟨ePtr, ⟨⟩⟩ m Q X ⟨m_ro, e, R, he, hm, hQ⟩
  unfold Func.wp lk_sf_expr_is_sort_zero_body; dsimp only
  refine wp_guard_expr_tag hIsPtr hTag he hm (fun ht => by
    cases e <;> simp [roExprTag] at ht <;> simpa [roExprIsSortZeroPure] using hQ) fun ht => ?_
  cases e with
  | sort _ lv =>
    rcases he with ⟨p, _, hc0, hlv⟩; c0_hsteps; refine wp_ro_get0 hGet hc0 hm ?_
    cases lv with
    | zero =>
      have h1 : p = 1#64 := hlv; subst h1
      simp only [roExprIsSortZeroPure, ↓reduceIte] at hQ; c0_hsteps; exact hQ
    | _ =>
      have hne1 := (roLevel_ptr_ne_one hlv (by simp)).2.2
      simp only [roExprIsSortZeroPure, Bool.false_eq_true, ↓reduceIte] at hQ; c0_hsteps; exact hQ
  | _ => simp [roExprTag] at ht

@[expose] def lkSfExprIsSortParamSpec : Spec [i64, i64] [i32] :=
  fun (ePtr, uNmPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (e : RoExprVal) (uNm : RoNameVal) (R : Mem 64 → Prop),
      RoExpr m_ro ePtr e ∧ RoName m_ro uNmPtr uNm ∧ (Eq m_ro ⋆ R) m ∧
      ∀ (r : BitVec 32), (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → roExprIsSortParamPure e uNm = true) →
        (uNm.depth ≤ 64 → roExprIsSortParamPure e uNm = true → r = 1#32) → Q (r, ()) m

theorem lkSfExprIsSortParamSpec_mono : SpecMono lkSfExprIsSortParamSpec :=
  fun _ _ _ _ _ _ ⟨m_ro, e, uNm, R, he, hu, hm, h⟩ hQ =>
    ⟨m_ro, e, uNm, R, he, hu, hm, fun r h01 hs hc => hQ _ _ (h r h01 hs hc)⟩

theorem lk_sf_expr_is_sort_param_wp (Γ : Env) (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hPar : Γ.Has "lk_sf_lvl_is_param" lkSfLvlIsParamSpec) :
    ∀ xs m Q X, lkSfExprIsSortParamSpec xs m Q X →
      Func.wp Γ lk_sf_expr_is_sort_param.body xs m Q X := by
  dsimp [lk_sf_expr_is_sort_param]
  rintro ⟨ePtr, uNmPtr, ⟨⟩⟩ m Q X ⟨m_ro, e, uNm, R, he, hu, hm, hQ⟩
  unfold Func.wp lk_sf_expr_is_sort_param_body; dsimp only
  refine wp_guard_expr_tag hIsPtr hTag he hm (fun ht => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ hp => by cases e <;> simp [roExprTag] at ht <;> simp [roExprIsSortParamPure] at hp))
    fun ht => ?_
  cases e with
  | sort _ lv =>
    rcases he with ⟨_, _, hc0, hlv⟩; refine wp_ro_get0 hGet hc0 hm ?_; c0_hsteps
    apply wp_call_of_spec; apply hPar; dsimp only [vals, Arg.val]
    refine ⟨m_ro, lv, uNm, R, hlv, hu, hm, fun r h01 hs hc => ?_⟩
    have hqr := hQ r h01 hs hc; c0_hsteps; exact hqr
  | _ => simp [roExprTag] at ht

@[expose] def lkSfExprIsConst0Spec : Spec [i64, i64, i64] [i32] :=
  fun (ePtr, sz, w0, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (e : RoExprVal) (R : Mem 64 → Prop),
      RoExpr m_ro ePtr e ∧ (Eq m_ro ⋆ R) m ∧
      Q (if roExprIsConst0Pure e sz w0 then 1#32 else 0#32, ()) m

theorem lkSfExprIsConst0Spec_mono : SpecMono lkSfExprIsConst0Spec :=
  fun _ _ _ _ _ _ ⟨m_ro, e, R, he, hm, h⟩ hQ => ⟨m_ro, e, R, he, hm, hQ _ _ h⟩

theorem lk_sf_expr_is_const0_wp (Γ : Env) (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hStr1 : Γ.Has "lk_sf_name_is_str1" lkSfNameIsStr1Spec) :
    ∀ xs m Q X, lkSfExprIsConst0Spec xs m Q X → Func.wp Γ lk_sf_expr_is_const0.body xs m Q X := by
  dsimp [lk_sf_expr_is_const0]; rintro ⟨ePtr, sz, w0, ⟨⟩⟩ m Q X ⟨m_ro, e, R, he, hm, hQ⟩
  unfold Func.wp lk_sf_expr_is_const0_body; dsimp only
  refine wp_guard_expr_tag hIsPtr hTag he hm (fun ht => by
    cases e <;> simp [roExprTag] at ht <;> simpa [roExprIsConst0Pure] using hQ) fun ht => ?_
  obtain ⟨ed, nm, us, _, uP, rfl, hc0, hc1, hnm, hus⟩ := roExpr_eq_const he ht
  refine wp_ro_get0 hGet hc0 hm ?_; c0_hsteps
  apply wp_call_of_spec; apply hStr1; dsimp only [vals, Arg.val]
  refine ⟨m_ro, nm, R, hnm, hm, ?_⟩; dsimp only
  by_cases h1 : roNameIsStr1Pure nm sz w0 0 = true
  · have h1' : roNameIsStr1Pure nm sz w0 0#64 = true := h1
    rw [ite_eq_left h1]; c0_hsteps; refine wp_ro_get1 hGet hc1 hm ?_
    cases us with
    | nil =>
      have hp : uP = 1#64 := hus; subst hp
      simp only [roExprIsConst0Pure, h1', ↓reduceIte] at hQ; c0_hsteps; exact hQ
    | cons _ _ =>
      have hp := roListLevel_cons_ne_one hus
      simp only [roExprIsConst0Pure, Bool.false_eq_true, ↓reduceIte] at hQ; c0_hsteps; exact hQ
  · have h1f : roNameIsStr1Pure nm sz w0 0#64 = false := Bool.eq_false_iff.mpr h1
    rw [ite_eq_right h1]
    have hf : roExprIsConst0Pure (.const ed nm us) sz w0 = false := by
      cases us <;> simp [roExprIsConst0Pure, h1f]
    rw [hf] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ; c0_hsteps; exact hQ

@[expose] def lkSfExprIsConst1LvlSpec : Spec [i64, i64, i64, i32, i64] [i32] :=
  fun (ePtr, sz, w0, lvlKind, uNmPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (e : RoExprVal) (uOpt : Option RoNameVal) (R : Mem 64 → Prop),
      RoExpr m_ro ePtr e ∧
      (match uOpt with
       | some uNm => RoName m_ro uNmPtr uNm | none => lvlKind ≠ 1#32 ∧ lvlKind ≠ 2#32) ∧
      (Eq m_ro ⋆ R) m ∧
      ∀ (r : BitVec 32), (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → roExprIsConst1LvlPure e sz w0 lvlKind uOpt = true) →
        ((∀ uNm, uOpt = some uNm → uNm.depth ≤ 64) →
          roExprIsConst1LvlPure e sz w0 lvlKind uOpt = true → r = 1#32) → Q (r, ()) m

theorem lkSfExprIsConst1LvlSpec_mono : SpecMono lkSfExprIsConst1LvlSpec :=
  fun _ _ _ _ _ _ ⟨m_ro, e, uOpt, R, he, hu, hm, h⟩ hQ =>
    ⟨m_ro, e, uOpt, R, he, hu, hm, fun r h01 hs hc => hQ _ _ (h r h01 hs hc)⟩

theorem lk_sf_expr_is_const1_lvl_wp (Γ : Env) (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hStr1 : Γ.Has "lk_sf_name_is_str1" lkSfNameIsStr1Spec)
    (hOne : Γ.Has "lk_sf_lvl_is_one" lkSfLvlIsOneSpec)
    (hPar : Γ.Has "lk_sf_lvl_is_param" lkSfLvlIsParamSpec)
    (hMax : Γ.Has "lk_sf_lvl_is_max_one_param" lkSfLvlIsMaxOneParamSpec) :
    ∀ xs m Q X, lkSfExprIsConst1LvlSpec xs m Q X →
      Func.wp Γ lk_sf_expr_is_const1_lvl.body xs m Q X := by
  dsimp [lk_sf_expr_is_const1_lvl]
  rintro ⟨ePtr, sz, w0, lvlKind, uNmPtr, ⟨⟩⟩ m Q X ⟨m_ro, e, uOpt, R, he, hu, hm, hQ⟩
  unfold Func.wp lk_sf_expr_is_const1_lvl_body; dsimp only
  refine wp_guard_expr_tag hIsPtr hTag he hm (fun ht => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ hp => by cases e <;> simp [roExprTag] at ht <;> simp [roExprIsConst1LvlPure] at hp))
    fun ht => ?_
  obtain ⟨ed, nm, us, _, _, rfl, hc0, hc1, hnm, hus⟩ := roExpr_eq_const he ht
  refine wp_ro_get0 hGet hc0 hm ?_; c0_hsteps
  apply wp_call_of_spec; apply hStr1; dsimp only [vals, Arg.val]
  refine ⟨m_ro, nm, R, hnm, hm, ?_⟩; dsimp only
  by_cases h1 : roNameIsStr1Pure nm sz w0 0 ≠ true
  · have h1f : roNameIsStr1Pure nm sz w0 0#64 = false := Bool.eq_false_iff.mpr h1
    rw [ite_eq_right h1]
    have h0 := hQ 0#32 (Or.inl rfl) (fun h => by cases h) (fun _ hp => by
      cases us with
      | nil => cases hp
      | cons _ r => cases r <;> simp [roExprIsConst1LvlPure, h1f] at hp)
    c0_hsteps; exact h0
  have h1T := Classical.not_not.mp h1; have h1T' : roNameIsStr1Pure nm sz w0 0#64 = true := h1T
  rw [ite_eq_left h1T]; c0_hsteps
  refine wp_ro_get1 hGet hc1 hm (wp_guard_lvl_singleton hIsPtr hTag hGet hus hm (fun hn =>
    hQ 0#32 (Or.inl rfl) (fun h => by cases h) (fun _ hp => by
      cases us with | nil => cases hp | cons l r =>
        cases r with | nil => exact absurd rfl (hn l) | cons _ _ => cases hp)) ?_)
  rintro lv _ rfl lc0 hlv
  refine wp_ro_get0 hGet lc0 hm ?_
  by_cases hk0 : lvlKind = 0#32
  · subst hk0; c0_hsteps
    apply wp_call_of_spec; apply hOne; dsimp only [vals, Arg.val]; refine ⟨m_ro, lv, R, hlv, hm, ?_⟩
    have hqr := hQ (if roLvlIsOnePure lv then 1#32 else 0#32) (by split <;> simp)
      (fun hr => by
        cases hlv1 : roLvlIsOnePure lv <;> simp [hlv1] at hr
        simp [roExprIsConst1LvlPure, h1T', hlv1])
      (fun _ hp => by
        simp only [roExprIsConst1LvlPure, h1T', ↓reduceIte, beq_self_eq_true] at hp; simp [hp])
    c0_hsteps; exact hqr
  by_cases hk1 : lvlKind = 1#32
  · subst hk1
    cases uOpt with
    | none => exact absurd rfl hu.1
    | some uNm =>
      c0_hsteps; apply wp_call_of_spec; apply hPar; dsimp only [vals, Arg.val]
      refine ⟨m_ro, lv, uNm, R, hlv, hu, hm, fun r h01 hs hc => ?_⟩
      have hqr := hQ r h01 (fun hr => by simp [roExprIsConst1LvlPure, h1T', hs hr]) (fun hd hp => by
        simp only [roExprIsConst1LvlPure, h1T', ↓reduceIte] at hp
        exact hc (hd uNm rfl) (by simpa using hp))
      c0_hsteps; exact hqr
  by_cases hk2 : lvlKind = 2#32
  · subst hk2
    cases uOpt with
    | none => exact absurd rfl hu.2
    | some uNm =>
      c0_hsteps; apply wp_call_of_spec; apply hMax; dsimp only [vals, Arg.val]
      refine ⟨m_ro, lv, uNm, R, hlv, hu, hm, fun r h01 hs hc => ?_⟩
      have hqr := hQ r h01 (fun hr => by simp [roExprIsConst1LvlPure, h1T', hs hr]) (fun hd hp => by
        simp only [roExprIsConst1LvlPure, h1T', ↓reduceIte] at hp
        exact hc (hd uNm rfl) (by simpa using hp))
      c0_hsteps; exact hqr
  have h0 := hQ 0#32 (Or.inl rfl) (fun h => by cases h) (fun _ hp => by
    simp [roExprIsConst1LvlPure, h1T', beq_false_of_ne hk0, beq_false_of_ne hk1,
      beq_false_of_ne hk2] at hp)
  c0_hsteps; exact h0

/-! ### 4.4 Guard Combinators & `quot_mk_app` / `check_{propext,choice,quot_sound}_type` WPs -/

private theorem wp_guard_forallE {Γ : Env} (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {p : BitVec 64} {e : RoExprVal} {rest : Expr Val Cont [i32]}
    (he : RoExpr m_ro p e) (hm : (Eq m_ro ⋆ F) m) (hNot : roExprTag e ≠ 7#32 → Q (0#32, ()) m)
    (hOk : ∀ d bi nm ty bd tP bP, e = .forallE d bi nm ty bd →
      RoCell64 m_ro (p + 16#64) tP → RoCell64 m_ro (p + 24#64) bP →
      RoExpr m_ro tP ty → RoExpr m_ro bP bd → wp Γ Q X rest m) :
    wp Γ Q X (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (.var p, ()) fun ip =>
      .let_ ⟨.cmp .eq i32 .bool, (.var ip.1, .imm 0, ())⟩ fun b1 =>
        .jnz (.var b1.1) (.ret (.imm 0, ()))
          (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (.var p, ()) fun tg =>
            .let_ ⟨.cmp .ne i32 .bool, (.var tg.1, .imm 7, ())⟩ fun b2 =>
              .jnz (.var b2.1) (.ret (.imm 0, ())) rest)) m := by
  by_cases ht : roExprTag e ≠ 7#32
  · obtain ⟨_, hn, hv, htg, hcH⟩ := roExpr_hdr_tag he
    refine wp_ro_is_ptr1 hIsPtr hn hv ?_; c0_hsteps
    exact wp_ro_tag hTag hn hv hcH htg hm (by c0_hsteps; exact hNot ht)
  obtain ⟨_, hn, hv, htg, hcH⟩ := roExpr_hdr_tag he
  obtain ⟨d, bi, nm, ty, bd, tP, bP, rfl, hc1, hc2, hty, hbd⟩ :=
    roExpr_eq_forallE he (Classical.not_not.mp ht)
  refine wp_ro_is_ptr1 hIsPtr hn hv ?_; c0_hsteps
  refine wp_ro_tag hTag hn hv hcH htg hm ?_; c0_hsteps
  exact hOk d bi nm ty bd tP bP rfl hc1 hc2 hty hbd

private theorem wp_guard_app {Γ : Env} (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {p : BitVec 64} {e : RoExprVal} {rest : Expr Val Cont [i32]}
    (he : RoExpr m_ro p e) (hm : (Eq m_ro ⋆ F) m) (hNot : roExprTag e ≠ 5#32 → Q (0#32, ()) m)
    (hOk : ∀ d f a fP aP, e = .app d f a →
      RoCell64 m_ro (p + 8#64) fP → RoCell64 m_ro (p + 16#64) aP →
      RoExpr m_ro fP f → RoExpr m_ro aP a → wp Γ Q X rest m) :
    wp Γ Q X (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (.var p, ()) fun ip =>
      .let_ ⟨.cmp .eq i32 .bool, (.var ip.1, .imm 0, ())⟩ fun b1 =>
        .jnz (.var b1.1) (.ret (.imm 0, ()))
          (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (.var p, ()) fun tg =>
            .let_ ⟨.cmp .ne i32 .bool, (.var tg.1, .imm 5, ())⟩ fun b2 =>
              .jnz (.var b2.1) (.ret (.imm 0, ())) rest)) m := by
  by_cases ht : roExprTag e ≠ 5#32
  · obtain ⟨_, hn, hv, htg, hcH⟩ := roExpr_hdr_tag he
    refine wp_ro_is_ptr1 hIsPtr hn hv ?_; c0_hsteps
    exact wp_ro_tag hTag hn hv hcH htg hm (by c0_hsteps; exact hNot ht)
  obtain ⟨_, hn, hv, htg, hcH⟩ := roExpr_hdr_tag he
  obtain ⟨d, f, a, fP, aP, rfl, hc0, hc1, hf, ha⟩ :=
    roExpr_eq_app he (Classical.not_not.mp ht)
  refine wp_ro_is_ptr1 hIsPtr hn hv ?_; c0_hsteps
  refine wp_ro_tag hTag hn hv hcH htg hm ?_; c0_hsteps
  exact hOk d f a fP aP rfl hc0 hc1 hf ha

private theorem wp_guard_bvar {Γ : Env} (hBvar : Γ.Has "lk_sf_expr_is_bvar" lkSfExprIsBvarSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {p : BitVec 64} {idx : Arg Val i64} {e : RoExprVal} {rest : Expr Val Cont [i32]}
    (he : RoExpr m_ro p e) (hm : (Eq m_ro ⋆ F) m)
    (hFail : roExprIsBvarPure e (roBvarIdx idx.val) = false → Q (0#32, ()) m)
    (hOk : roExprIsBvarPure e (roBvarIdx idx.val) = true → wp Γ Q X rest m) :
    wp Γ Q X (.call "lk_sf_expr_is_bvar" (as := [i64, i64]) (bs := [i32]) (.var p, idx, ()) fun r =>
      .let_ ⟨.cmp .eq i32 .bool, (.var r.1, .imm 0, ())⟩ fun b =>
        .jnz (.var b.1) (.ret (.imm 0, ())) rest) m := by
  cases idx with
  | var v | imm v =>
    apply wp_call_of_spec; apply hBvar; dsimp only [vals, Arg.val]; refine ⟨m_ro, e, F, he, hm, ?_⟩
    dsimp only
    by_cases hb : roExprIsBvarPure e (roBvarIdx v) = true
    · rw [ite_eq_left hb]; c0_hsteps; exact hOk hb
    · rw [ite_eq_right hb]; c0_hsteps; exact hFail (Bool.eq_false_iff.mpr hb)

private theorem wp_guard_sort0 {Γ : Env}
    (hSort0 : Γ.Has "lk_sf_expr_is_sort_zero" lkSfExprIsSortZeroSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {p : BitVec 64} {e : RoExprVal} {rest : Expr Val Cont [i32]}
    (he : RoExpr m_ro p e) (hm : (Eq m_ro ⋆ F) m)
    (hFail : roExprIsSortZeroPure e = false → Q (0#32, ()) m)
    (hOk : roExprIsSortZeroPure e = true → wp Γ Q X rest m) :
    wp Γ Q X (.call "lk_sf_expr_is_sort_zero" (as := [i64]) (bs := [i32]) (.var p, ()) fun r =>
      .let_ ⟨.cmp .eq i32 .bool, (.var r.1, .imm 0, ())⟩ fun b =>
        .jnz (.var b.1) (.ret (.imm 0, ())) rest) m := by
  apply wp_call_of_spec; apply hSort0; dsimp only [vals, Arg.val]; refine ⟨m_ro, e, F, he, hm, ?_⟩
  dsimp only
  by_cases hs : roExprIsSortZeroPure e = true
  · rw [ite_eq_left hs]; c0_hsteps; exact hOk hs
  · rw [ite_eq_right hs]; c0_hsteps; exact hFail (Bool.eq_false_iff.mpr hs)

private theorem wp_guard_sortP {Γ : Env}
    (hSortP : Γ.Has "lk_sf_expr_is_sort_param" lkSfExprIsSortParamSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {p uP : BitVec 64} {e : RoExprVal} {uNm : RoNameVal} {rest : Expr Val Cont [i32]}
    (he : RoExpr m_ro p e) (hu : RoName m_ro uP uNm) (hm : (Eq m_ro ⋆ F) m)
    (hFail : (uNm.depth ≤ 64 → roExprIsSortParamPure e uNm = false) → Q (0#32, ()) m)
    (hOk : roExprIsSortParamPure e uNm = true → wp Γ Q X rest m) :
    wp Γ Q X (.call "lk_sf_expr_is_sort_param" (as := [i64, i64]) (bs := [i32])
      (.var p, .var uP, ()) fun r =>
      .let_ ⟨.cmp .eq i32 .bool, (.var r.1, .imm 0, ())⟩ fun b =>
        .jnz (.var b.1) (.ret (.imm 0, ())) rest) m := by
  apply wp_call_of_spec; apply hSortP; dsimp only [vals, Arg.val]
  refine ⟨m_ro, e, uNm, F, he, hu, hm, fun r h01 hs hcm => ?_⟩
  rcases h01 with rfl | rfl
  · c0_hsteps; exact hFail fun hd => Bool.eq_false_iff.mpr fun h => by have := hcm hd h; cases this
  · c0_hsteps; exact hOk (hs rfl)

private theorem wp_guard_const0 {Γ : Env}
    (hConst0 : Γ.Has "lk_sf_expr_is_const0" lkSfExprIsConst0Spec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {p sz w0 : BitVec 64} {e : RoExprVal} {rest : Expr Val Cont [i32]}
    (he : RoExpr m_ro p e) (hm : (Eq m_ro ⋆ F) m)
    (hFail : roExprIsConst0Pure e sz w0 = false → Q (0#32, ()) m)
    (hOk : roExprIsConst0Pure e sz w0 = true → wp Γ Q X rest m) :
    wp Γ Q X (.call "lk_sf_expr_is_const0" (as := [i64, i64, i64]) (bs := [i32])
      (.var p, .imm sz, .imm w0, ()) fun r =>
      .let_ ⟨.cmp .eq i32 .bool, (.var r.1, .imm 0, ())⟩ fun b =>
        .jnz (.var b.1) (.ret (.imm 0, ())) rest) m := by
  apply wp_call_of_spec; apply hConst0; dsimp only [vals, Arg.val]; refine ⟨m_ro, e, F, he, hm, ?_⟩
  dsimp only
  by_cases hcm : roExprIsConst0Pure e sz w0 = true
  · rw [ite_eq_left hcm]; c0_hsteps; exact hOk hcm
  · rw [ite_eq_right hcm]; c0_hsteps; exact hFail (Bool.eq_false_iff.mpr hcm)

@[expose] def lkSfExprIsQuotMkAppSpec : Spec [i64, i64, i64] [i32] :=
  fun (ePtr, uNmPtr, aBvar, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (e : RoExprVal) (uNm : RoNameVal) (R : Mem 64 → Prop),
      RoExpr m_ro ePtr e ∧ RoName m_ro uNmPtr uNm ∧ (Eq m_ro ⋆ R) m ∧
      ∀ (r : BitVec 32), (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → roExprIsQuotMkAppPure e uNm (roBvarIdx aBvar) = true) →
        (uNm.depth ≤ 64 → roExprIsQuotMkAppPure e uNm (roBvarIdx aBvar) = true → r = 1#32) →
        Q (r, ()) m

theorem lkSfExprIsQuotMkAppSpec_mono : SpecMono lkSfExprIsQuotMkAppSpec :=
  fun _ _ _ _ _ _ ⟨m_ro, e, uNm, R, he, hu, hm, h⟩ hQ =>
    ⟨m_ro, e, uNm, R, he, hu, hm, fun r h01 hs hc => hQ _ _ (h r h01 hs hc)⟩

theorem lk_sf_expr_is_quot_mk_app_wp (Γ : Env) (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hBvar : Γ.Has "lk_sf_expr_is_bvar" lkSfExprIsBvarSpec)
    (hStr2 : Γ.Has "lk_sf_name_is_str2" lkSfNameIsStr2Spec)
    (hPar : Γ.Has "lk_sf_lvl_is_param" lkSfLvlIsParamSpec) :
    ∀ xs m Q X, lkSfExprIsQuotMkAppSpec xs m Q X →
      Func.wp Γ lk_sf_expr_is_quot_mk_app.body xs m Q X := by
  dsimp [lk_sf_expr_is_quot_mk_app]
  rintro ⟨ePtr, uNmPtr, aBvar, ⟨⟩⟩ m Q X ⟨m_ro, e, uNm, R, he, hu, hm, hQ⟩
  unfold Func.wp lk_sf_expr_is_quot_mk_app_body; dsimp only
  refine wp_guard_app hIsPtr hTag he hm (fun ht => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ hp => by cases e <;> simp [roExprTag] at ht <;> simp [roExprIsQuotMkAppPure] at hp))
    fun _ f1 a1 _ _ hEq hc00 hc01 hf1 ha1 => ?_
  subst hEq
  refine wp_ro_get1 hGet hc01 hm ?_
  refine wp_guard_bvar hBvar ha1 hm (fun hf => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (by simp [roExprIsQuotMkAppPure, show roExprIsBvarPure a1 (roBvarIdx aBvar) = false from hf]))
    fun hb1 => ?_
  have hb1T : roExprIsBvarPure a1 (roBvarIdx aBvar) = true := hb1
  refine wp_ro_get0 hGet hc00 hm ?_
  refine wp_guard_app hIsPtr hTag hf1 hm (fun ht => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ hp => by
      cases f1 <;> simp [roExprTag] at ht <;> simp [roExprIsQuotMkAppPure, hb1T] at hp))
    fun _ f2 a2 _ _ hEq hc10 hc11 hf2 ha2 => ?_
  subst hEq
  refine wp_ro_get1 hGet hc11 hm ?_
  refine wp_guard_bvar hBvar ha2 hm (fun hf => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (by simp [roExprIsQuotMkAppPure, hb1T, show roExprIsBvarPure a2 3 = false from hf]))
    fun hb2 => ?_
  have hb2T : roExprIsBvarPure a2 3 = true := hb2
  refine wp_ro_get0 hGet hc10 hm ?_
  refine wp_guard_app hIsPtr hTag hf2 hm (fun ht => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ hp => by cases f2 <;> simp [roExprTag] at ht <;>
      simp [roExprIsQuotMkAppPure, hb1T, hb2T] at hp)) fun _ hd a3 _ _ hEq hc20 hc21 hhd ha3 => ?_
  subst hEq
  refine wp_ro_get1 hGet hc21 hm ?_
  refine wp_guard_bvar hBvar ha3 hm (fun hf => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (by simp [roExprIsQuotMkAppPure, hb1T, hb2T, show roExprIsBvarPure a3 4 = false from hf]))
    fun hb3 => ?_
  have hb3T : roExprIsBvarPure a3 4 = true := hb3
  refine wp_ro_get0 hGet hc20 hm ?_
  by_cases ht3 : roExprTag hd ≠ 4#32
  · obtain ⟨_, hn, hv, htg, hcH⟩ := roExpr_hdr_tag hhd
    have h0 := hQ 0#32 (Or.inl rfl) (fun h => by cases h) (fun _ hp => by
      cases hd <;> simp [roExprTag] at ht3 <;> simp [roExprIsQuotMkAppPure, hb1T, hb2T, hb3T] at hp)
    refine wp_ro_is_ptr1 hIsPtr hn hv ?_; c0_hsteps
    exact wp_ro_tag hTag hn hv hcH htg hm (by c0_hsteps; exact h0)
  obtain ⟨_, hn3, hv3, ht3', hcH3⟩ := roExpr_hdr_tag hhd
  obtain ⟨_, nm, us, _, usP, rfl, hc30, hc31, hnm, hus⟩ :=
    roExpr_eq_const hhd (Classical.not_not.mp ht3)
  refine wp_ro_is_ptr1 hIsPtr hn3 hv3 ?_; c0_hsteps
  refine wp_ro_tag hTag hn3 hv3 hcH3 ht3' hm ?_; c0_hsteps
  refine wp_ro_get0 hGet hc30 hm ?_; c0_hsteps
  apply wp_call_of_spec; apply hStr2; dsimp only [vals, Arg.val]; refine ⟨m_ro, nm, R, hnm, hm, ?_⟩
  dsimp only
  by_cases hqm : roNameIsStr2Pure nm 5 1953461585 0 3 27501 ≠ true
  · have hqmF : roNameIsStr2Pure nm 5#64 0x00000000746F7551#64 0#64
        3#64 0x0000000000006B6D#64 = false := Bool.eq_false_iff.mpr hqm
    rw [ite_eq_right hqm]
    have h0 := hQ 0#32 (Or.inl rfl) (fun h => by cases h) (fun _ hp => by
      cases us with
      | nil => simp [roExprIsQuotMkAppPure, hb1T, hb2T, hb3T] at hp
      | cons _ r => cases r <;> simp [roExprIsQuotMkAppPure, hb1T, hb2T, hb3T, hqmF] at hp)
    c0_hsteps; exact h0
  have hqmT := Classical.not_not.mp hqm
  have hqmT' : roNameIsStr2Pure nm 5#64 0x00000000746F7551#64 0#64
      3#64 0x0000000000006B6D#64 = true := hqmT
  rw [ite_eq_left hqmT]; c0_hsteps; refine wp_ro_get1 hGet hc31 hm ?_; c0_hsteps
  cases us with
  | nil =>
    have hp : usP = 1#64 := hus; subst hp
    have h0 := hQ 0#32 (Or.inl rfl) (fun h => by cases h)
      (by simp [roExprIsQuotMkAppPure, hb1T, hb2T, hb3T])
    exact wp_ro_is_ptr0 hIsPtr (by c0_hsteps; exact h0)
  | cons lv rest =>
    rcases hus with ⟨_, _, tlP, lne, lev, ltg, lcH, lc0, lc1, hlv, hrest⟩
    refine wp_ro_is_ptr1 hIsPtr lne lev ?_; c0_hsteps
    refine wp_ro_tag hTag lne lev lcH ltg hm ?_; c0_hsteps
    refine wp_ro_get1 hGet lc1 hm ?_
    cases rest with
    | cons _ _ =>
      have htl := roListLevel_cons_ne_one hrest
      have h0 := hQ 0#32 (Or.inl rfl) (fun h => by cases h)
        (by simp [roExprIsQuotMkAppPure, hb1T, hb2T, hb3T])
      c0_hsteps; exact h0
    | nil =>
      have htl : tlP = 1#64 := hrest; subst htl; c0_hsteps
      refine wp_ro_get0 hGet lc0 hm ?_; c0_hsteps
      apply wp_call_of_spec; apply hPar; dsimp only [vals, Arg.val]
      refine ⟨m_ro, lv, uNm, R, hlv, hu, hm, fun r h01 hs hc => ?_⟩
      have hqr := hQ r h01
        (fun hr => by simp [roExprIsQuotMkAppPure, hb1T, hb2T, hb3T, hqmT', hs hr])
        (fun hd' hp => by
          simp only [roExprIsQuotMkAppPure, hb1T, hb2T, hb3T, hqmT', Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hp
          exact hc hd' hp)
      c0_hsteps; exact hqr

private theorem wp_guard_qmk {Γ : Env}
    (hQmk : Γ.Has "lk_sf_expr_is_quot_mk_app" lkSfExprIsQuotMkAppSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {p uP k : BitVec 64} {e : RoExprVal} {uNm : RoNameVal} {rest : Expr Val Cont [i32]}
    (he : RoExpr m_ro p e) (hu : RoName m_ro uP uNm) (hm : (Eq m_ro ⋆ F) m)
    (hFail : (uNm.depth ≤ 64 → roExprIsQuotMkAppPure e uNm (roBvarIdx k) = false) → Q (0#32, ()) m)
    (hOk : roExprIsQuotMkAppPure e uNm (roBvarIdx k) = true → wp Γ Q X rest m) :
    wp Γ Q X (.call "lk_sf_expr_is_quot_mk_app" (as := [i64, i64, i64]) (bs := [i32])
      (.var p, .var uP, .imm k, ()) fun r =>
      .let_ ⟨.cmp .eq i32 .bool, (.var r.1, .imm 0, ())⟩ fun b =>
        .jnz (.var b.1) (.ret (.imm 0, ())) rest) m := by
  apply wp_call_of_spec; apply hQmk; dsimp only [vals, Arg.val]
  refine ⟨m_ro, e, uNm, F, he, hu, hm, fun r h01 hs hcm => ?_⟩
  rcases h01 with rfl | rfl
  · c0_hsteps; exact hFail fun hd => Bool.eq_false_iff.mpr fun h => by have := hcm hd h; cases this
  · c0_hsteps; exact hOk (hs rfl)

@[expose] def lkSfCheckPropextTypeSpec : Spec [i64] [i32] :=
  fun (tyPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (ty : RoExprVal) (R : Mem 64 → Prop),
      RoExpr m_ro tyPtr ty ∧ (Eq m_ro ⋆ R) m ∧
      ∀ (r : BitVec 32), (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 ↔ roCheckPropextTypePure ty = true) → Q (r, ()) m

theorem lkSfCheckPropextTypeSpec_mono : SpecMono lkSfCheckPropextTypeSpec :=
  fun _ _ _ _ _ _ ⟨m_ro, ty, R, hty, hm, h⟩ hQ =>
    ⟨m_ro, ty, R, hty, hm, fun r h01 hiff => hQ _ _ (h r h01 hiff)⟩

theorem lk_sf_check_propext_type_wp (Γ : Env) (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hBvar : Γ.Has "lk_sf_expr_is_bvar" lkSfExprIsBvarSpec)
    (hSort0 : Γ.Has "lk_sf_expr_is_sort_zero" lkSfExprIsSortZeroSpec)
    (hConst0 : Γ.Has "lk_sf_expr_is_const0" lkSfExprIsConst0Spec)
    (hConst1 : Γ.Has "lk_sf_expr_is_const1_lvl" lkSfExprIsConst1LvlSpec) :
    ∀ xs m Q X, lkSfCheckPropextTypeSpec xs m Q X →
      Func.wp Γ lk_sf_check_propext_type.body xs m Q X := by
  dsimp [lk_sf_check_propext_type]; rintro ⟨tyPtr, ⟨⟩⟩ m Q X ⟨m_ro, ty, R, hty, hm, hQ⟩
  unfold Func.wp lk_sf_check_propext_type_body; dsimp only
  refine wp_guard_forallE hIsPtr hTag hty hm (fun ht => hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
    fun h => by cases ty <;> simp [roExprTag] at ht <;> simp [roCheckPropextTypePure] at h⟩)
    fun _ _ _ d0 b1 _ _ hEq hc01 hc02 hd0 hb1 => ?_
  subst hEq
  refine wp_ro_get1 hGet hc01 hm ?_
  refine wp_guard_sort0 hSort0 hd0 hm (fun hf => hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
    by simp [roCheckPropextTypePure, hf]⟩) fun hs0 => ?_
  refine wp_ro_get2 hGet hc02 hm ?_
  refine wp_guard_forallE hIsPtr hTag hb1 hm (fun ht => hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
    fun h => by cases b1 <;> simp [roExprTag] at ht <;> simp [roCheckPropextTypePure, hs0] at h⟩)
    fun _ _ _ d1 b2 _ _ hEq hc11 hc12 hd1 hb2 => ?_
  subst hEq
  refine wp_ro_get1 hGet hc11 hm ?_
  refine wp_guard_sort0 hSort0 hd1 hm (fun hf => hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
    by simp [roCheckPropextTypePure, hs0, hf]⟩) fun hs1 => ?_
  refine wp_ro_get2 hGet hc12 hm ?_
  refine wp_guard_forallE hIsPtr hTag hb2 hm (fun ht => hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
    fun h => by cases b2 <;> simp [roExprTag] at ht <;>
      simp [roCheckPropextTypePure, hs0, hs1] at h⟩)
    fun _ _ _ dIff ret _ _ hEq hc21 hc22 hdIff hret => ?_
  subst hEq
  refine wp_ro_get1 hGet hc21 hm ?_
  refine wp_guard_app hIsPtr hTag hdIff hm (fun ht => hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
    fun h => by cases dIff <;> simp [roExprTag] at ht <;>
      simp [roCheckPropextTypePure, hs0, hs1] at h⟩)
    fun _ iff1 ia0 _ _ hEq hci0 hci1 hiff1 hia0 => ?_
  subst hEq
  refine wp_ro_get1 hGet hci1 hm ?_
  refine wp_guard_bvar hBvar hia0 hm (fun hf => hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
    by simp [roCheckPropextTypePure, hs0, hs1, show roExprIsBvarPure ia0 0 = false from hf]⟩)
    fun hba0 => ?_
  have hba0T : roExprIsBvarPure ia0 0 = true := hba0
  refine wp_ro_get0 hGet hci0 hm ?_
  refine wp_guard_app hIsPtr hTag hiff1 hm (fun ht => hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
    fun h => by cases iff1 <;> simp [roExprTag] at ht <;>
      simp [roCheckPropextTypePure, hs0, hs1, hba0T] at h⟩)
    fun _ iff0 ia1 _ _ hEq hci10 hci11 hiff0 hia1 => ?_
  subst hEq
  refine wp_ro_get1 hGet hci11 hm ?_
  refine wp_guard_bvar hBvar hia1 hm (fun hf => hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
    by simp [roCheckPropextTypePure, hs0, hs1, hba0T, show roExprIsBvarPure ia1 1 = false from hf]⟩)
    fun hba1 => ?_
  have hba1T : roExprIsBvarPure ia1 1 = true := hba1
  refine wp_ro_get0 hGet hci10 hm ?_
  refine wp_guard_const0 hConst0 hiff0 hm (fun hf => hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
    by simp [roCheckPropextTypePure, hs0, hs1, hba0T, hba1T,
      show roExprIsConst0Pure iff0 4#64 0x0000000000666649#64 = false from hf]⟩) fun hic => ?_
  have hicT : roExprIsConst0Pure iff0 4#64 0x0000000000666649#64 = true := hic
  refine wp_ro_get2 hGet hc22 hm ?_
  refine wp_guard_app hIsPtr hTag hret hm (fun ht => hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
    fun h => by cases ret <;> simp [roExprTag] at ht <;>
      simp [roCheckPropextTypePure, hs0, hs1, hba0T, hba1T, hicT] at h⟩)
    fun _ eq2 r1 _ _ hEq hcr0 hcr1 heq2 hr1 => ?_
  subst hEq
  refine wp_ro_get1 hGet hcr1 hm ?_
  refine wp_guard_bvar hBvar hr1 hm (fun hf => hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
    by simp [roCheckPropextTypePure, hs0, hs1, hba0T, hba1T, hicT,
      show roExprIsBvarPure r1 1 = false from hf]⟩) fun hbr1 => ?_
  have hbr1T : roExprIsBvarPure r1 1 = true := hbr1
  refine wp_ro_get0 hGet hcr0 hm ?_
  refine wp_guard_app hIsPtr hTag heq2 hm (fun ht => hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
    fun h => by cases eq2 <;> simp [roExprTag] at ht <;>
      simp [roCheckPropextTypePure, hs0, hs1, hba0T, hba1T, hicT, hbr1T] at h⟩)
    fun _ eq1 r2 _ _ hEq hce20 hce21 heq1 hr2 => ?_
  subst hEq
  refine wp_ro_get1 hGet hce21 hm ?_
  refine wp_guard_bvar hBvar hr2 hm (fun hf => hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
    by simp [roCheckPropextTypePure, hs0, hs1, hba0T, hba1T, hicT, hbr1T,
      show roExprIsBvarPure r2 2 = false from hf]⟩) fun hbr2 => ?_
  have hbr2T : roExprIsBvarPure r2 2 = true := hbr2
  refine wp_ro_get0 hGet hce20 hm ?_
  refine wp_guard_app hIsPtr hTag heq1 hm (fun ht => hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
    fun h => by cases eq1 <;> simp [roExprTag] at ht <;>
      simp [roCheckPropextTypePure, hs0, hs1, hba0T, hba1T, hicT, hbr1T, hbr2T] at h⟩)
    fun _ eq0 r0 _ _ hEq hce10 hce11 heq0 hr0 => ?_
  subst hEq
  refine wp_ro_get1 hGet hce11 hm ?_
  refine wp_guard_sort0 hSort0 hr0 hm (fun hf => hQ 0#32 (Or.inl rfl) ⟨(fun h => by cases h),
    by simp [roCheckPropextTypePure, hs0, hs1, hba0T, hba1T, hicT, hbr1T, hbr2T, hf]⟩)
    fun hsr0 => ?_
  refine wp_ro_get0 hGet hce10 hm ?_
  apply wp_call_of_spec; apply hConst1; dsimp only [vals, Arg.val]
  refine ⟨m_ro, eq0, none, R, heq0, ⟨by decide, by decide⟩, hm, fun r h01 hs hc => ?_⟩
  have hqr := hQ r h01 ⟨fun hr => by
      simp only [roCheckPropextTypePure, hs0, hs1, hba0T, hba1T, hicT, hbr1T, hbr2T, hsr0,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hs hr,
    fun hp => by
      simp only [roCheckPropextTypePure, hs0, hs1, hba0T, hba1T, hicT, hbr1T, hbr2T, hsr0,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      exact hc (fun _ h => by cases h) hp⟩
  c0_hsteps; exact hqr

@[expose] def lkSfCheckChoiceTypeSpec : Spec [i64, i64] [i32] :=
  fun (tyPtr, uNmPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (ty : RoExprVal) (uNm : RoNameVal) (R : Mem 64 → Prop),
      RoExpr m_ro tyPtr ty ∧ RoName m_ro uNmPtr uNm ∧ (Eq m_ro ⋆ R) m ∧
      ∀ (r : BitVec 32), (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → roCheckChoiceTypePure ty uNm = true) →
        (uNm.depth ≤ 64 → roCheckChoiceTypePure ty uNm = true → r = 1#32) → Q (r, ()) m

theorem lkSfCheckChoiceTypeSpec_mono : SpecMono lkSfCheckChoiceTypeSpec :=
  fun _ _ _ _ _ _ ⟨m_ro, ty, uNm, R, hty, hu, hm, h⟩ hQ =>
    ⟨m_ro, ty, uNm, R, hty, hu, hm, fun r h01 hs hc => hQ _ _ (h r h01 hs hc)⟩

theorem lk_sf_check_choice_type_wp (Γ : Env) (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hBvar : Γ.Has "lk_sf_expr_is_bvar" lkSfExprIsBvarSpec)
    (hSortP : Γ.Has "lk_sf_expr_is_sort_param" lkSfExprIsSortParamSpec)
    (hConst1 : Γ.Has "lk_sf_expr_is_const1_lvl" lkSfExprIsConst1LvlSpec) :
    ∀ xs m Q X, lkSfCheckChoiceTypeSpec xs m Q X →
      Func.wp Γ lk_sf_check_choice_type.body xs m Q X := by
  dsimp [lk_sf_check_choice_type]
  rintro ⟨tyPtr, uNmPtr, ⟨⟩⟩ m Q X ⟨m_ro, ty, uNm, R, hty, hu, hm, hQ⟩
  unfold Func.wp lk_sf_check_choice_type_body; dsimp only
  refine wp_guard_forallE hIsPtr hTag hty hm (fun ht => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ h => by cases ty <;> simp [roExprTag] at ht <;> simp [roCheckChoiceTypePure] at h))
    fun _ _ _ d0 b1 _ _ hEq hc01 hc02 hd0 hb1 => ?_
  subst hEq
  refine wp_ro_get1 hGet hc01 hm ?_
  refine wp_guard_sortP hSortP hd0 hu hm (fun hf => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun hd h => by simp [roCheckChoiceTypePure, hf hd] at h)) fun hs0 => ?_
  refine wp_ro_get2 hGet hc02 hm ?_
  refine wp_guard_forallE hIsPtr hTag hb1 hm (fun ht => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ h => by cases b1 <;> simp [roExprTag] at ht <;> simp [roCheckChoiceTypePure, hs0] at h))
    fun _ _ _ dNe ret _ _ hEq hc11 hc12 hdNe hret => ?_
  subst hEq
  refine wp_ro_get2 hGet hc12 hm ?_
  refine wp_guard_bvar hBvar hret hm (fun hf => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (by simp [roCheckChoiceTypePure, hs0, show roExprIsBvarPure ret 1 = false from hf]))
    fun hbr => ?_
  have hbrT : roExprIsBvarPure ret 1 = true := hbr
  refine wp_ro_get1 hGet hc11 hm ?_
  refine wp_guard_app hIsPtr hTag hdNe hm (fun ht => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ h => by cases dNe <;> simp [roExprTag] at ht <;>
      simp [roCheckChoiceTypePure, hs0, hbrT] at h)) fun _ ne0 a0 _ _ hEq hcn0 hcn1 hne0 ha0 => ?_
  subst hEq
  refine wp_ro_get1 hGet hcn1 hm ?_
  refine wp_guard_bvar hBvar ha0 hm (fun hf => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (by simp [roCheckChoiceTypePure, hs0, hbrT, show roExprIsBvarPure a0 0 = false from hf]))
    fun hba => ?_
  have hbaT : roExprIsBvarPure a0 0 = true := hba
  refine wp_ro_get0 hGet hcn0 hm ?_
  apply wp_call_of_spec; apply hConst1; dsimp only [vals, Arg.val]
  refine ⟨m_ro, ne0, some uNm, R, hne0, hu, hm, fun r h01 hs hc => ?_⟩
  have hqr := hQ r h01
    (fun hr => by simp only [roCheckChoiceTypePure, hs0, hbrT, hbaT, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]; exact hs hr)
    (fun hd hp => by
      simp only [roCheckChoiceTypePure, hs0, hbrT, hbaT, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at hp
      exact hc (fun _ hu' => by injection hu' with h'; exact h' ▸ hd) hp)
  c0_hsteps; exact hqr

@[expose] def lkSfCheckQuotSoundTypeSpec : Spec [i64, i64] [i32] :=
  fun (tyPtr, uNmPtr, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (ty : RoExprVal) (uNm : RoNameVal) (R : Mem 64 → Prop),
      RoExpr m_ro tyPtr ty ∧ RoName m_ro uNmPtr uNm ∧ (Eq m_ro ⋆ R) m ∧
      ∀ (r : BitVec 32), (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → roCheckQuotSoundTypePure ty uNm = true) →
        (uNm.depth ≤ 64 → roCheckQuotSoundTypePure ty uNm = true → r = 1#32) → Q (r, ()) m

theorem lkSfCheckQuotSoundTypeSpec_mono : SpecMono lkSfCheckQuotSoundTypeSpec :=
  fun _ _ _ _ _ _ ⟨m_ro, ty, uNm, R, hty, hu, hm, h⟩ hQ =>
    ⟨m_ro, ty, uNm, R, hty, hu, hm, fun r h01 hs hc => hQ _ _ (h r h01 hs hc)⟩

theorem lk_sf_check_quot_sound_type_wp (Γ : Env) (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec) (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hBvar : Γ.Has "lk_sf_expr_is_bvar" lkSfExprIsBvarSpec)
    (hSort0 : Γ.Has "lk_sf_expr_is_sort_zero" lkSfExprIsSortZeroSpec)
    (hSortP : Γ.Has "lk_sf_expr_is_sort_param" lkSfExprIsSortParamSpec)
    (hConst1 : Γ.Has "lk_sf_expr_is_const1_lvl" lkSfExprIsConst1LvlSpec)
    (hQmk : Γ.Has "lk_sf_expr_is_quot_mk_app" lkSfExprIsQuotMkAppSpec) :
    ∀ xs m Q X, lkSfCheckQuotSoundTypeSpec xs m Q X →
      Func.wp Γ lk_sf_check_quot_sound_type.body xs m Q X := by
  dsimp [lk_sf_check_quot_sound_type]
  rintro ⟨tyPtr, uNmPtr, ⟨⟩⟩ m Q X ⟨m_ro, ty, uNm, R, hty, hu, hm, hQ⟩
  unfold Func.wp lk_sf_check_quot_sound_type_body; dsimp only
  refine wp_guard_forallE hIsPtr hTag hty hm (fun ht => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ h => by cases ty <;> simp [roExprTag] at ht <;> simp [roCheckQuotSoundTypePure] at h))
    fun _ _ _ d0 b1 _ _ hEq hc01 hc02 hd0 hb1 => ?_
  subst hEq
  refine wp_ro_get1 hGet hc01 hm ?_
  refine wp_guard_sortP hSortP hd0 hu hm (fun hf => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun hd h => by simp [roCheckQuotSoundTypePure, hf hd] at h)) fun hs0 => ?_
  refine wp_ro_get2 hGet hc02 hm ?_
  refine wp_guard_forallE hIsPtr hTag hb1 hm (fun ht => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ h => by cases b1 <;> simp [roExprTag] at ht <;>
      simp [roCheckQuotSoundTypePure, hs0] at h)) fun _ _ _ r1 b2 _ _ hEq hc11 hc12 hr1 hb2 => ?_
  subst hEq
  refine wp_ro_get1 hGet hc11 hm ?_
  refine wp_guard_forallE hIsPtr hTag hr1 hm (fun ht => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ h => by cases r1 <;> simp [roExprTag] at ht <;>
      simp [roCheckQuotSoundTypePure, hs0] at h))
    fun _ _ _ r1d r2 _ _ hEq hcr11 hcr12 hr1d hr2 => ?_
  subst hEq
  refine wp_ro_get1 hGet hcr11 hm ?_
  refine wp_guard_bvar hBvar hr1d hm (fun hf => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (by simp [roCheckQuotSoundTypePure, hs0, show roExprIsBvarPure r1d 0 = false from hf]))
    fun hbr1 => ?_
  have hbr1T : roExprIsBvarPure r1d 0 = true := hbr1
  refine wp_ro_get2 hGet hcr12 hm ?_
  refine wp_guard_forallE hIsPtr hTag hr2 hm (fun ht => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ h => by cases r2 <;> simp [roExprTag] at ht <;>
      simp [roCheckQuotSoundTypePure, hs0, hbr1T] at h))
    fun _ _ _ r2d r2s _ _ hEq hcr21 hcr22 hr2d hr2s => ?_
  subst hEq
  refine wp_ro_get1 hGet hcr21 hm ?_
  refine wp_guard_bvar hBvar hr2d hm (fun hf => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (by simp [roCheckQuotSoundTypePure, hs0, hbr1T, show roExprIsBvarPure r2d 1 = false from hf]))
    fun hbr2 => ?_
  have hbr2T : roExprIsBvarPure r2d 1 = true := hbr2
  refine wp_ro_get2 hGet hcr22 hm ?_
  refine wp_guard_sort0 hSort0 hr2s hm (fun hf => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (by simp [roCheckQuotSoundTypePure, hs0, hbr1T, hbr2T, hf])) fun hrs0 => ?_
  refine wp_ro_get2 hGet hc12 hm ?_
  refine wp_guard_forallE hIsPtr hTag hb2 hm (fun ht => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ h => by cases b2 <;> simp [roExprTag] at ht <;>
      simp [roCheckQuotSoundTypePure, hs0, hbr1T, hbr2T, hrs0] at h))
    fun _ _ _ d2 b3 _ _ hEq hc21 hc22 hd2 hb3 => ?_
  subst hEq
  refine wp_ro_get1 hGet hc21 hm ?_
  refine wp_guard_bvar hBvar hd2 hm (fun hf => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (by simp [roCheckQuotSoundTypePure, hs0, hbr1T, hbr2T, hrs0,
      show roExprIsBvarPure d2 1 = false from hf])) fun hbd2 => ?_
  have hbd2T : roExprIsBvarPure d2 1 = true := hbd2
  refine wp_ro_get2 hGet hc22 hm ?_
  refine wp_guard_forallE hIsPtr hTag hb3 hm (fun ht => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ h => by cases b3 <;> simp [roExprTag] at ht <;>
      simp [roCheckQuotSoundTypePure, hs0, hbr1T, hbr2T, hrs0, hbd2T] at h))
    fun _ _ _ d3 b4 _ _ hEq hc31 hc32 hd3 hb4 => ?_
  subst hEq
  refine wp_ro_get1 hGet hc31 hm ?_
  refine wp_guard_bvar hBvar hd3 hm (fun hf => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (by simp [roCheckQuotSoundTypePure, hs0, hbr1T, hbr2T, hrs0, hbd2T,
      show roExprIsBvarPure d3 2 = false from hf])) fun hbd3 => ?_
  have hbd3T : roExprIsBvarPure d3 2 = true := hbd3
  refine wp_ro_get2 hGet hc32 hm ?_
  refine wp_guard_forallE hIsPtr hTag hb4 hm (fun ht => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ h => by cases b4 <;> simp [roExprTag] at ht <;>
      simp [roCheckQuotSoundTypePure, hs0, hbr1T, hbr2T, hrs0, hbd2T, hbd3T] at h))
    fun _ _ _ hTy ret _ _ hEq hc41 hc42 hhTy hret => ?_
  subst hEq
  refine wp_ro_get1 hGet hc41 hm ?_
  refine wp_guard_app hIsPtr hTag hhTy hm (fun ht => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ h => by cases hTy <;> simp [roExprTag] at ht <;>
      simp [roCheckQuotSoundTypePure, hs0, hbr1T, hbr2T, hrs0, hbd2T, hbd3T] at h))
    fun _ h1e ha0 _ _ hEq hch0 hch1 hh1e hha0 => ?_
  subst hEq
  refine wp_ro_get1 hGet hch1 hm ?_
  refine wp_guard_bvar hBvar hha0 hm (fun hf => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (by simp [roCheckQuotSoundTypePure, hs0, hbr1T, hbr2T, hrs0, hbd2T, hbd3T,
      show roExprIsBvarPure ha0 0 = false from hf])) fun hbha0 => ?_
  have hbha0T : roExprIsBvarPure ha0 0 = true := hbha0
  refine wp_ro_get0 hGet hch0 hm ?_
  refine wp_guard_app hIsPtr hTag hh1e hm (fun ht => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ h => by cases h1e <;> simp [roExprTag] at ht <;>
      simp [roCheckQuotSoundTypePure, hs0, hbr1T, hbr2T, hrs0, hbd2T, hbd3T, hbha0T] at h))
    fun _ h0e ha1 _ _ hEq hch10 hch11 hh0e hha1 => ?_
  subst hEq
  refine wp_ro_get1 hGet hch11 hm ?_
  refine wp_guard_bvar hBvar hha1 hm (fun hf => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (by simp [roCheckQuotSoundTypePure, hs0, hbr1T, hbr2T, hrs0, hbd2T, hbd3T, hbha0T,
      show roExprIsBvarPure ha1 1 = false from hf])) fun hbha1 => ?_
  have hbha1T : roExprIsBvarPure ha1 1 = true := hbha1
  refine wp_ro_get0 hGet hch10 hm ?_
  refine wp_guard_bvar hBvar hh0e hm (fun hf => hQ 0#32 (Or.inl rfl) (fun h => by cases h)
    (by simp [roCheckQuotSoundTypePure, hs0, hbr1T, hbr2T, hrs0, hbd2T, hbd3T, hbha0T, hbha1T,
      show roExprIsBvarPure h0e 2 = false from hf])) fun hbhh0 => ?_
  have hbhh0T : roExprIsBvarPure h0e 2 = true := hbhh0
  have hQret : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → roCheckQuotSoundRetPure ret uNm = true) →
      (uNm.depth ≤ 64 → roCheckQuotSoundRetPure ret uNm = true → r = 1#32) → Q (r, ()) m := by
    intro r h01 hs hc; refine hQ r h01 (fun hr => ?_) (fun hd h => ?_)
    · simp only [roCheckQuotSoundTypePure, hs0, hbr1T, hbr2T, hrs0, hbd2T, hbd3T, hbha0T, hbha1T,
        hbhh0T, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hs hr
    · simp only [roCheckQuotSoundTypePure, hs0, hbr1T, hbr2T, hrs0, hbd2T, hbd3T, hbha0T, hbha1T,
        hbhh0T, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; exact hc hd h
  clear hQ hs0 hbr1 hbr1T hbr2 hbr2T hrs0 hbd2 hbd2T hbd3 hbd3T
  clear hbha0 hbha0T hbha1 hbha1T hbhh0 hbhh0T
  refine wp_ro_get2 hGet hc42 hm ?_
  refine wp_guard_app hIsPtr hTag hret hm (fun ht => hQret 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ h => by cases ret <;> simp [roExprTag] at ht <;> simp [roCheckQuotSoundRetPure] at h))
    fun _ eq2 mkB _ _ hEq hcr0 hcr1 heq2 hmkB => ?_
  subst hEq
  refine wp_ro_get1 hGet hcr1 hm ?_
  refine wp_guard_qmk hQmk hmkB hu hm (fun hf => hQret 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun hd h => by simp [roCheckQuotSoundRetPure, show roExprIsQuotMkAppPure mkB uNm 1 = false
      from hf hd] at h)) fun hMkB => ?_
  have hMkBOk : roExprIsQuotMkAppPure mkB uNm 1 = true := hMkB
  refine wp_ro_get0 hGet hcr0 hm ?_
  refine wp_guard_app hIsPtr hTag heq2 hm (fun ht => hQret 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ h => by cases eq2 <;> simp [roExprTag] at ht <;>
      simp [roCheckQuotSoundRetPure, hMkBOk] at h))
    fun _ eq1 mkA _ _ hEq hce20 hce21 heq1 hmkA => ?_
  subst hEq
  refine wp_ro_get1 hGet hce21 hm ?_
  refine wp_guard_qmk hQmk hmkA hu hm (fun hf => hQret 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun hd h => by simp [roCheckQuotSoundRetPure, hMkBOk,
      show roExprIsQuotMkAppPure mkA uNm 2 = false from hf hd] at h)) fun hMkA => ?_
  have hMkAOk : roExprIsQuotMkAppPure mkA uNm 2 = true := hMkA
  refine wp_ro_get0 hGet hce20 hm ?_
  refine wp_guard_app hIsPtr hTag heq1 hm (fun ht => hQret 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ h => by cases eq1 <;> simp [roExprTag] at ht <;>
      simp [roCheckQuotSoundRetPure, hMkBOk, hMkAOk] at h))
    fun _ eq0 qt _ _ hEq hce10 hce11 heq0 hqt => ?_
  subst hEq
  refine wp_ro_get1 hGet hce11 hm ?_
  refine wp_guard_app hIsPtr hTag hqt hm (fun ht => hQret 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ h => by cases qt <;> simp [roExprTag] at ht <;>
      simp [roCheckQuotSoundRetPure, hMkBOk, hMkAOk] at h))
    fun _ qt1 qa3 _ _ hEq hcq0 hcq1 hqt1 hqa3 => ?_
  subst hEq
  refine wp_ro_get1 hGet hcq1 hm ?_
  refine wp_guard_bvar hBvar hqa3 hm (fun hf => hQret 0#32 (Or.inl rfl) (fun h => by cases h)
    (by simp [roCheckQuotSoundRetPure, hMkBOk, hMkAOk,
      show roExprIsBvarPure qa3 3 = false from hf]))
    fun hbq3 => ?_
  have hbq3T : roExprIsBvarPure qa3 3 = true := hbq3
  refine wp_ro_get0 hGet hcq0 hm ?_
  refine wp_guard_app hIsPtr hTag hqt1 hm (fun ht => hQret 0#32 (Or.inl rfl) (fun h => by cases h)
    (fun _ h => by cases qt1 <;> simp [roExprTag] at ht <;>
      simp [roCheckQuotSoundRetPure, hMkBOk, hMkAOk, hbq3T] at h))
    fun _ qt0 qa4 _ _ hEq hcq10 hcq11 hqt0 hqa4 => ?_
  subst hEq
  refine wp_ro_get1 hGet hcq11 hm ?_
  refine wp_guard_bvar hBvar hqa4 hm (fun hf => hQret 0#32 (Or.inl rfl) (fun h => by cases h)
    (by simp [roCheckQuotSoundRetPure, hMkBOk, hMkAOk, hbq3T,
      show roExprIsBvarPure qa4 4 = false from hf])) fun hbq4 => ?_
  have hbq4T : roExprIsBvarPure qa4 4 = true := hbq4
  refine wp_ro_get0 hGet hcq10 hm ?_
  apply wp_call_of_spec; apply hConst1; dsimp only [vals, Arg.val]
  refine ⟨m_ro, qt0, some uNm, R, hqt0, hu, hm, fun rq hrq01 hsq hcq => ?_⟩
  rcases hrq01 with rfl | rfl
  · have h0 := hQret 0#32 (Or.inl rfl) (fun h => by cases h) (fun hd h => by
      cases hqtC : roExprIsConst1LvlPure qt0 5#64 0x00000000746F7551#64 1#32 (some uNm)
      · simp [roCheckQuotSoundRetPure, hMkBOk, hMkAOk, hbq3T, hbq4T, hqtC] at h
      · have := hcq (fun _ hu' => by injection hu' with he; exact he ▸ hd) hqtC; cases this)
    c0_hsteps; exact h0
  have hQtOk : roExprIsConst1LvlPure qt0 5#64 0x00000000746F7551#64 1#32 (some uNm) = true :=
    hsq rfl
  c0_hsteps; refine wp_ro_get0 hGet hce10 hm ?_
  apply wp_call_of_spec; apply hConst1; dsimp only [vals, Arg.val]
  refine ⟨m_ro, eq0, some uNm, R, heq0, hu, hm, fun r h01 hs hc => ?_⟩
  have hqr := hQret r h01
    (fun hr => by simp only [roCheckQuotSoundRetPure, hMkBOk, hMkAOk, hbq3T, hbq4T, hQtOk,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hs hr)
    (fun hd hp => by
      simp only [roCheckQuotSoundRetPure, hMkBOk, hMkAOk, hbq3T, hbq4T, hQtOk, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] at hp
      exact hc (fun _ hu' => by injection hu' with he; exact he ▸ hd) hp)
  c0_hsteps; exact hqr

/-! ## 5. Concrete `LkSfCanonAxSpecs` Instance & End-to-End `Std3DeclPolicy` WPs -/

/-- **Inhabited Concrete `LkSfCanonAxSpecs` Instance** ready to plug directly into
`SingleFile/WpDecode.lean:lk_sf_check_canon_std3_axiom_wp`! -/
@[expose] def lkSfCanonAxSpecsCanon : LkSfCanonAxSpecs where
  S_isPtr := lkRoIsPtrSpec
  S_tag := lkRoObjTagSpec
  S_cget := lkRoCtorGetSpec
  S_u8 := lkRoCtorGetU8Spec
  S_str1 := lkSfNameIsStr1Spec
  S_str2 := lkSfNameIsStr2Spec
  S_propext := lkSfCheckPropextTypeSpec
  S_quot := lkSfCheckQuotSoundTypeSpec
  S_choice := lkSfCheckChoiceTypeSpec

/-- High-level `RoConstInfo` spec for `lk_sf_check_canon_std3_axiom(ci_o)`. -/
@[expose] def lkSfCheckCanonStd3AxiomRoSpec : Spec [i64] [i32] :=
  fun (ciO, ()) m Q _ =>
    ((ciO = 0#64 ∨ (ciO &&& 1#64) = 1#64) ∧ Q (0#32, ()) m) ∨
    (∃ (m_ro : Mem 64) (hdr : BitVec 64) (R : Mem 64 → Prop),
      ciO ≠ 0#64 ∧ (ciO &&& 1#64) = 0#64 ∧ hdrTag hdr ≠ 0#32 ∧
      RoCell64 m_ro ciO hdr ∧ (Eq m_ro ⋆ R) m ∧ Q (0#32, ()) m) ∨
    (∃ (m_ro : Mem 64) (cv : RoConstVal) (isU : BitVec 8) (R : Mem 64 → Prop),
      RoConstInfo m_ro ciO (.axInfo cv isU) ∧ (Eq m_ro ⋆ R) m ∧
      ∀ (r : BitVec 32), (r = 0#32 ∨ r = 1#32) →
        (r = 1#32 → roConstInfoIsCanonStd3Axiom (.axInfo cv isU) = true) →
        ((∀ u ∈ cv.levelParams, u.depth ≤ 64) →
          roConstInfoIsCanonStd3Axiom (.axInfo cv isU) = true → r = 1#32) → Q (r, ()) m)

theorem lkSfCheckCanonStd3AxiomRoSpec_implies_cps {ciO : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (h : lkSfCheckCanonStd3AxiomRoSpec (ciO, ()) m Q X) :
    lkSfCheckCanonStd3AxiomSpec lkSfCanonAxSpecsCanon (ciO, ()) m Q X := by
  dsimp only [lkSfCheckCanonStd3AxiomSpec, lkSfCanonAxSpecsCanon, lkCps]
  rcases h with ⟨hns, hQ⟩ | ⟨m_ro, hdr, R, hne, hev, htag, hcH, hm, hQ⟩ |
      ⟨m_ro, cv, isU, R, hci, hm, hQ⟩
  · have hf : (ciO != 0#64 && (ciO &&& 1#64) == 0#64) = false := by
      rcases hns with rfl | h1
      · rfl
      · simp [h1]
    simp [lkRoIsPtrSpec, hf, hQ]
  · simp only [lkRoIsPtrSpec, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
      ↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide]
    obtain ⟨R', hR'⟩ := roCell64_lift hcH hm
    exact Or.inr (Or.inr ⟨hdr, R', hne, hev, hR', by dsimp only; rw [ite_eq_left htag]; exact hQ⟩)
  · rcases hci with ⟨hdr, v, cvP, hne, hev, htag, hneV, hevV, hcH, hcV, hcCvP, hcIu,
      ⟨nmP, lpsP, tyP, hneC, hevC, hcNm, hcLps, hcTy, hnm, hlps, hty⟩⟩
    simp only [lkRoIsPtrSpec, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
      ↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide]
    obtain ⟨R0, hR0⟩ := roCell64_lift hcH hm
    refine Or.inr (Or.inr ⟨hdr, R0, hne, hev, hR0, ?_⟩)
    dsimp only; rw [htag, ite_eq_right (by decide)]
    obtain ⟨R1, hR1⟩ := roCell64_lift hcV hm; refine ⟨v, R1, by simpa using hR1, ?_⟩
    dsimp only
    simp only [ bne_iff_ne.mpr hneV, hevV, beq_self_eq_true, Bool.and_self,
      ↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide]
    obtain ⟨R2, hR2⟩ := roCell8_lift hcIu hm
    refine ⟨isU, R2, by rwa [show v + 8#64 + (8#32 : BitVec 32).setWidth 64 = v + 16#64 by
      bv_omega], ?_⟩
    dsimp only
    by_cases hiu : isU ≠ 0#8
    · have hiu32 : isU.setWidth 32 ≠ 0#32 := fun h0 => hiu (BitVec.eq_of_toNat_eq (by
        have htn := congrArg BitVec.toNat h0
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := isU.isLt; omega)] at htn
        exact htn))
      rw [ite_eq_left hiu32]
      exact hQ 0#32 (Or.inl rfl) (fun h => by cases h) (fun _ h => by
        cases hiu0 : isU == 0#8
        · unfold roConstInfoIsCanonStd3Axiom at h; split at h
          · rename_i hEq; injection hEq with _ h8; rw [h8] at hiu0; cases hiu0
          · cases h
        · exact absurd (eq_of_beq hiu0) hiu)
    have hiu0 : isU = 0#8 := Classical.not_not.mp hiu; subst hiu0; rw [ite_eq_right (by decide)]
    obtain ⟨R3, hR3⟩ := roCell64_lift hcCvP hm; refine ⟨cvP, R3, by simpa using hR3, ?_⟩
    dsimp only
    simp only [ bne_iff_ne.mpr hneC, hevC, beq_self_eq_true, Bool.and_self,
      ↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide]
    obtain ⟨R4, hR4⟩ := roCell64_lift hcNm hm; refine ⟨nmP, R4, by simpa using hR4, ?_⟩
    dsimp only
    obtain ⟨R5, hR5⟩ := roCell64_lift hcLps hm
    refine ⟨lpsP, R5, by
      rw [show ((1#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) = 8#64 from rfl,
        BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]; exact hR5, ?_⟩
    dsimp only
    obtain ⟨R6, hR6⟩ := roCell64_lift hcTy hm
    refine ⟨tyP, R6, by
      rw [show ((2#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) = 16#64 from rfl,
        BitVec.add_assoc, show (8#64 : BitVec 64) + 16#64 = 24#64 from rfl]; exact hR6, ?_⟩
    dsimp only
    refine ⟨m_ro, cv.name, R, hnm, hm, ?_⟩
    dsimp only
    by_cases hP : roNameIsStr1Pure cv.name 8#64 0x00747865706F7270#64 0#64 = true
    · rw [ite_eq_left hP, ite_eq_left (by decide)]
      cases hL : cv.levelParams with
      | nil =>
        rw [hL] at hlps; have hl1 : lpsP = 1#64 := hlps; subst hl1; rw [ite_eq_right (by decide)]
        refine ⟨m_ro, cv.type, R, hty, hm, fun r h01 hiff => hQ r h01
          (fun hr => by simp [roConstInfoIsCanonStd3Axiom, hP, hL, hiff.mp hr])
          (fun _ hc => by
            simp only [roConstInfoIsCanonStd3Axiom, hP, hL, List.isEmpty_nil, Bool.true_and,
              ↓reduceIte] at hc
            exact hiff.mpr hc)⟩
      | cons _ _ =>
        rw [hL] at hlps; rw [ite_eq_left (roListName_cons_ne_one hlps)]
        exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
          (by simp [roConstInfoIsCanonStd3Axiom, hP, hL])
    · rw [ite_eq_right hP, ite_eq_right (by decide)]
      cases hL : cv.levelParams with
      | nil =>
        rw [hL] at hlps; have hl1 : lpsP = 1#64 := hlps; subst hl1
        simp only [ show (1#64 != 0#64 && (1#64 &&& 1#64) == 0#64) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
          (by simp [roConstInfoIsCanonStd3Axiom, hP, hL])
      | cons uNm rest =>
        rw [hL] at hlps; rcases hlps with ⟨lhdr, uP, tlP, lne, lev, ltg, lcH, lc0, lc1, hu, hrest⟩
        simp only [ bne_iff_ne.mpr lne, lev, beq_self_eq_true, Bool.and_self,
          ↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide]
        obtain ⟨Rl, hRl⟩ := roCell64_lift lcH hm
        refine Or.inr (Or.inr ⟨lhdr, Rl, lne, lev, hRl, ?_⟩)
        dsimp only; rw [ltg, ite_eq_right (by decide)]
        obtain ⟨Rt, hRt⟩ := roCell64_lift lc1 hm
        refine ⟨tlP, Rt, by
          rw [show ((1#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) = 8#64 from rfl,
            BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]; exact hRt, ?_⟩
        dsimp only
        cases rest with
        | cons _ _ =>
          rw [ite_eq_left (roListName_cons_ne_one hrest)]
          exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
            (by simp [roConstInfoIsCanonStd3Axiom, hP, hL])
        | nil =>
          have htl1 : tlP = 1#64 := hrest; subst htl1; rw [ite_eq_right (by decide)]
          obtain ⟨Ru, hRu⟩ := roCell64_lift lc0 hm; refine ⟨uP, Ru, by simpa using hRu, ?_⟩
          dsimp only
          by_cases huA : uNm = .anon
          · subst huA; have hu1 : uP = 1#64 := hu; subst hu1
            simp only [
              show (1#64 != 0#64 && (1#64 &&& 1#64) == 0#64) = false from rfl,
              Bool.false_eq_true, ↓reduceIte]
            exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
              (by simp [roConstInfoIsCanonStd3Axiom, hP, hL])
          have ⟨hune, huev, _⟩ := roName_ptr_ne_one hu huA
          have huBeq : (uNm == .anon) = false := beq_false_of_ne huA
          simp only [ bne_iff_ne.mpr hune, huev, beq_self_eq_true, Bool.and_self,
            ↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide]
          refine ⟨m_ro, cv.name, R, hnm, hm, ?_⟩
          dsimp only
          by_cases hQnm : roNameIsStr2Pure cv.name 5#64 0x00000000746F7551#64 0#64
              6#64 0x000000646E756F73#64 = true
          · rw [ite_eq_left hQnm, ite_eq_left (by decide)]
            refine ⟨m_ro, cv.type, uNm, R, hty, hu, hm, fun r h01 hs hc => hQ r h01
              (fun hr => by simp [roConstInfoIsCanonStd3Axiom, hP, hL, huBeq, hQnm, hs hr])
              (fun hd hca => by
                simp only [roConstInfoIsCanonStd3Axiom, hP, hL, huBeq, hQnm, Bool.false_eq_true,
                  ↓reduceIte] at hca
                exact hc (hd uNm (by simp [hL])) hca)⟩
          · rw [ite_eq_right hQnm, ite_eq_right (by decide)]
            refine ⟨m_ro, cv.name, R, hnm, hm, ?_⟩
            dsimp only
            by_cases hCnm : roNameIsStr2Pure cv.name 10#64 0x6163697373616C43#64
                0x000000000000006C#64 7#64 0x00006563696F6863#64 = true
            · rw [ite_eq_left hCnm, ite_eq_left (by decide)]
              refine ⟨m_ro, cv.type, uNm, R, hty, hu, hm, fun r h01 hs hc => hQ r h01
                (fun hr => by simp [roConstInfoIsCanonStd3Axiom, hP, hL, huBeq, hQnm, hCnm, hs hr])
                (fun hd hca => by
                  simp only [roConstInfoIsCanonStd3Axiom, hP, hL, huBeq, hQnm, hCnm,
                    Bool.false_eq_true, ↓reduceIte] at hca
                  exact hc (hd uNm (by simp [hL])) hca)⟩
            · rw [ite_eq_right hCnm, ite_eq_right (by decide)]
              exact hQ 0#32 (Or.inl rfl) (fun h => by cases h)
                (by simp [roConstInfoIsCanonStd3Axiom, hP, hL, huBeq, hQnm, hCnm])

/-- **End-to-End `RoConstInfo` FrameCalc WP of `lk_sf_check_canon_std3_axiom`** plugging
`lkSfCanonAxSpecsCanon` directly into `WpDecode.lk_sf_check_canon_std3_axiom_wp`! -/
theorem lk_sf_check_canon_std3_axiom_ro_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec) (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hCget : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hU8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    (hStr1 : Γ.Has "lk_sf_name_is_str1" lkSfNameIsStr1Spec)
    (hStr2 : Γ.Has "lk_sf_name_is_str2" lkSfNameIsStr2Spec)
    (hProp : Γ.Has "lk_sf_check_propext_type" lkSfCheckPropextTypeSpec)
    (hQuot : Γ.Has "lk_sf_check_quot_sound_type" lkSfCheckQuotSoundTypeSpec)
    (hChoice : Γ.Has "lk_sf_check_choice_type" lkSfCheckChoiceTypeSpec) :
    ∀ xs m Q X, lkSfCheckCanonStd3AxiomRoSpec xs m Q X →
      Func.wp Γ lk_sf_check_canon_std3_axiom.body xs m Q X :=
  fun _ _ _ _ h =>
    lk_sf_check_canon_std3_axiom_wp Γ lkSfCanonAxSpecsCanon
      lkRoIsPtrSpec_mono lkRoObjTagSpec_mono lkRoCtorGetSpec_mono lkRoCtorGetU8Spec_mono
      lkSfNameIsStr1Spec_mono lkSfNameIsStr2Spec_mono lkSfCheckPropextTypeSpec_mono
      lkSfCheckQuotSoundTypeSpec_mono lkSfCheckChoiceTypeSpec_mono
      hIsPtr hTag hCget hU8 hStr1 hStr2 hProp hQuot hChoice
      _ _ _ _ (lkSfCheckCanonStd3AxiomRoSpec_implies_cps h)

/-- **End-to-End Two-Zone C0 WP (`LkTwoZoneInv` + `LkConstInfo.Realizes` → `Std3DeclPolicy`)**. -/
theorem lk_sf_check_canon_std3_axiom_twoZone_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec) (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hCget : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hU8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    (hStr1 : Γ.Has "lk_sf_name_is_str1" lkSfNameIsStr1Spec)
    (hStr2 : Γ.Has "lk_sf_name_is_str2" lkSfNameIsStr2Spec)
    (hProp : Γ.Has "lk_sf_check_propext_type" lkSfCheckPropextTypeSpec)
    (hQuot : Γ.Has "lk_sf_check_quot_sound_type" lkSfCheckQuotSoundTypeSpec)
    (hChoice : Γ.Has "lk_sf_check_choice_type" lkSfCheckChoiceTypeSpec)
    {rt ciO : BitVec 64} {H : LkHeapMap} {P : LkPersistMap} {F : Mem 64 → Prop}
    {ci : LkConstInfo} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hm : (LkTwoZoneInv rt H P ⋆ F) m) (hfits : LkPersistFits P) (hmpz : LkMpzSignedOk H P)
    (hci : ci.Realizes H P ciO)
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → ∃ av : LkAxiomVal, ci = .axInfo av ∧ LkAxiomIsCanonStd3 av ∧
        ∀ (env : Spec.VEnv) (lkenv : LkEnv), Std3DeclPolicy env lkenv (.axDecl av)) →
      (∀ av : LkAxiomVal, ci = .axInfo av → LkAxiomIsCanonStd3 av →
        (∀ u ∈ av.toConstantVal.levelParams, (lkNameToRo u).depth ≤ 64) → r = 1#32) →
      Q (r, ()) m) :
    Func.wp Γ lk_sf_check_canon_std3_axiom.body (ciO, ()) m Q X := by
  obtain ⟨m_ro, mF, hu, hd, hinv, hF⟩ := sep_iff.mp hm
  have hmRo : (Eq m_ro ⋆ F) m := sep_iff.mpr ⟨m_ro, mF, hu, hd, rfl, hF⟩
  apply lk_sf_check_canon_std3_axiom_ro_wp Γ hIsPtr hTag hCget hU8 hStr1 hStr2 hProp hQuot hChoice
  cases ci with
  | axInfo av =>
    refine Or.inr (Or.inr ⟨m_ro, lkConstValToRo av.toConstantVal, if av.isUnsafe then 1#8 else 0#8,
      F, lkConstInfo_axInfo_realizes_to_roConstInfo hinv hfits hmpz hci, hmRo,
      fun r h01 hs hc => hQ r h01
        (fun hr => let hav := (roConstInfoIsCanonStd3Axiom_lkAxiomVal_iff av).mp (hs hr)
          ⟨av, rfl, hav, lkAxiomIsCanonStd3_implies_std3DeclPolicy hav⟩)
        (fun av' hEq hav hdep => by
          injection hEq with hAvEq; subst hAvEq
          refine hc (fun u hu => ?_) ((roConstInfoIsCanonStd3Axiom_lkAxiomVal_iff av).mpr hav)
          obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu; exact hdep u0 hu0)⟩)
  | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
    obtain ⟨hdr, hne, hev, htag, hcH⟩ := lkConstInfo_nonAx_roHdr hinv hfits (by intro _ h; cases h)
      hci
    exact Or.inr (Or.inl ⟨m_ro, hdr, F, hne, hev, htag, hcH, hmRo,
      hQ 0#32 (Or.inl rfl) (fun h => by cases h) (fun _ h _ _ => by cases h)⟩)

/-- **Single-File Heap-Only Corollary (`P = LkPersistMap.empty`)**. -/
theorem lk_sf_check_canon_std3_axiom_heapOnly_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec) (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hCget : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hU8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    (hStr1 : Γ.Has "lk_sf_name_is_str1" lkSfNameIsStr1Spec)
    (hStr2 : Γ.Has "lk_sf_name_is_str2" lkSfNameIsStr2Spec)
    (hProp : Γ.Has "lk_sf_check_propext_type" lkSfCheckPropextTypeSpec)
    (hQuot : Γ.Has "lk_sf_check_quot_sound_type" lkSfCheckQuotSoundTypeSpec)
    (hChoice : Γ.Has "lk_sf_check_choice_type" lkSfCheckChoiceTypeSpec)
    {rt ciO : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop}
    {ci : LkConstInfo} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hm : (LkTwoZoneInv rt H LkPersistMap.empty ⋆ F) m)
    (hmpz : ∀ p e mpAlloc mpSize mpD limbs lcap,
      H p = some e → e.pay = .mpz mpAlloc mpSize mpD limbs lcap →
      limbs.length < 2 ^ 31 ∧ mpAlloc.toNat < 2 ^ 31)
    (hci : ci.Realizes H LkPersistMap.empty ciO)
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) →
      (r = 1#32 → ∃ av : LkAxiomVal, ci = .axInfo av ∧ LkAxiomIsCanonStd3 av ∧
        ∀ (env : Spec.VEnv) (lkenv : LkEnv), Std3DeclPolicy env lkenv (.axDecl av)) →
      (∀ av : LkAxiomVal, ci = .axInfo av → LkAxiomIsCanonStd3 av →
        (∀ u ∈ av.toConstantVal.levelParams, (lkNameToRo u).depth ≤ 64) → r = 1#32) →
      Q (r, ()) m) :
    Func.wp Γ lk_sf_check_canon_std3_axiom.body (ciO, ()) m Q X :=
  lk_sf_check_canon_std3_axiom_twoZone_wp Γ hIsPtr hTag hCget hU8 hStr1 hStr2 hProp hQuot hChoice
    hm lkPersistFits_empty ⟨hmpz, fun _ _ _ _ _ _ _ h => by simp [LkPersistMap.empty] at h⟩ hci hQ

end

/-! ## 6. `#assert_std3` Audit Bundle -/

private theorem univCanonAxiomsWp_std3_bundle : True := by
  let _ := @lkRoIsPtrSpec_mono; let _ := @lkRoObjTagSpec_mono; let _ := @lkRoCtorGetSpec_mono
  let _ := @lkRoCtorGetU8Spec_mono; let _ := @lkSfNameIsStr1Spec; let _ := @lkSfNameIsStr1Spec_mono
  let _ := @lk_sf_name_is_str1_wp; let _ := @lkSfNameIsStr2Spec; let _ := @lkSfNameIsStr2Spec_mono
  let _ := @lk_sf_name_is_str2_wp; let _ := @lkSfLvlIsOneSpec; let _ := @lkSfLvlIsOneSpec_mono
  let _ := @lk_sf_lvl_is_one_wp; let _ := @lkSfLvlIsParamSpec; let _ := @lkSfLvlIsParamSpec_mono
  let _ := @lk_sf_lvl_is_param_wp; let _ := @lkSfLvlIsMaxOneParamSpec
  let _ := @lkSfLvlIsMaxOneParamSpec_mono; let _ := @lk_sf_lvl_is_max_one_param_wp
  let _ := @lkSfExprIsBvarSpec; let _ := @lkSfExprIsBvarSpec_mono; let _ := @lk_sf_expr_is_bvar_wp
  let _ := @lkSfExprIsSortZeroSpec; let _ := @lkSfExprIsSortZeroSpec_mono
  let _ := @lk_sf_expr_is_sort_zero_wp; let _ := @lkSfExprIsSortParamSpec
  let _ := @lkSfExprIsSortParamSpec_mono; let _ := @lk_sf_expr_is_sort_param_wp
  let _ := @lkSfExprIsConst0Spec; let _ := @lkSfExprIsConst0Spec_mono
  let _ := @lk_sf_expr_is_const0_wp; let _ := @lkSfExprIsConst1LvlSpec
  let _ := @lkSfExprIsConst1LvlSpec_mono; let _ := @lk_sf_expr_is_const1_lvl_wp
  let _ := @lkSfExprIsQuotMkAppSpec; let _ := @lkSfExprIsQuotMkAppSpec_mono
  let _ := @lk_sf_expr_is_quot_mk_app_wp; let _ := @lkSfCheckPropextTypeSpec
  let _ := @lkSfCheckPropextTypeSpec_mono; let _ := @lk_sf_check_propext_type_wp
  let _ := @lkSfCheckChoiceTypeSpec; let _ := @lkSfCheckChoiceTypeSpec_mono
  let _ := @lk_sf_check_choice_type_wp; let _ := @lkSfCheckQuotSoundTypeSpec
  let _ := @lkSfCheckQuotSoundTypeSpec_mono; let _ := @lk_sf_check_quot_sound_type_wp
  let _ := @lkSfCanonAxSpecsCanon; let _ := @lkSfCheckCanonStd3AxiomRoSpec
  let _ := @lkSfCheckCanonStd3AxiomRoSpec_implies_cps; let _ := @lk_sf_check_canon_std3_axiom_ro_wp
  let _ := @lk_sf_check_canon_std3_axiom_twoZone_wp
  let _ := @lk_sf_check_canon_std3_axiom_heapOnly_wp
  trivial

#assert_std3 univCanonAxiomsWp_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWp
