/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_arena
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Callees
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.ArenaInv
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.BinsInv
import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# FrameCalc Phase Helpers for `kissat_compact_arena` (`Proofs.Compact.ArenaPhases`)

Exports `@[expose] public` AST sub-expressions (`arenaKeepExpr`, `arenaInnerExpr`), loop-header
helpers (`arenaLoopHdr`, `arenaArrVals`), and their framed WP proofs parameterized over
`F : BitVec 64 → FullHdr → Mem 64 → Prop` (`0` `FullMem`, `0` `Proof.*`, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std Std.Sat Std.ExtHashMap LeanQbe.T
open LeanQbe.T.FC hiding bv32_shr1_toNat
open LeanQbe.T.FC.Ext hiding bv64_mul4_div4
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common
/-! ## 1. Loop-Header, `ArrVals`, Arithmetic & Polymorphic `sep` Helpers -/
private theorem bv64_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem bv32_add1_toNat {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem bv32_sw64_toNat (a : BitVec 32) : (a.setWidth 64).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := a.isLt; omega)]
private theorem bv64_add3_sw_toNat {a : BitVec 64} {b : BitVec 32}
    (h : a.toNat + 3 + b.toNat < 2 ^ 64) :
    (a + 3#64 + b.setWidth 64).toNat = a.toNat + 3 + b.toNat := by
  have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
  have ha3 : (a + 3#64).toNat = a.toNat + 3 := by rw [bv64_add_toNat (by omega), h3]
  rw [bv64_add_toNat (by rw [ha3, bv32_sw64_toNat]; exact h), ha3, bv32_sw64_toNat]
private theorem bv64_sw32_eq_ofNat (a : BitVec 64) : a.setWidth 32 = BitVec.ofNat 32 a.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
private theorem bv32_ge3_of_ne {x : BitVec 32}
    (h0 : x ≠ 0#32) (h1 : x ≠ 1#32) (h2 : x ≠ 2#32) : 3 ≤ x.toNat := by
  have hx0 : x.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
  have hx1 : x.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
  have hx2 : x.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
  omega
private theorem list_getElem_congr {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst h; rfl
private theorem ap_sep_4_assoc {H A Fp R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (A ⋆ (Fp ⋆ R))) m) : (H ⋆ A ⋆ Fp ⋆ R) m := by framecalc
private theorem ap_sep_4_unassoc {H A Fp R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ Fp ⋆ R) m) : (H ⋆ (A ⋆ (Fp ⋆ R))) m := by framecalc
private theorem ap_sep_2_swap {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (B ⋆ (A ⋆ R)) m := by framecalc
private theorem ap_sep_2_unswap {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ R)) m) : (A ⋆ B ⋆ R) m := by framecalc
private theorem ap_sep_2_assoc {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (A ⋆ (B ⋆ R)) m := by framecalc
private theorem ap_sep_2_unassoc {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ R)) m) : (A ⋆ B ⋆ R) m := by framecalc
private theorem ap_sep_focus_ar {H A V L Rsn W1 Wv Ws Ll Wso Fp R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso) ⋆ Fp ⋆ R) m) :
    (A ⋆ (H ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso ⋆ Fp ⋆ R)) m := by framecalc
private theorem ap_sep_focus_hdr_rsn
    {H A V L Rsn W1 Wv Ws Ll Wso Fp R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso) ⋆ Fp ⋆ R) m) :
    (H ⋆ Rsn ⋆ (A ⋆ V ⋆ L ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso ⋆ Fp ⋆ R)) m := by framecalc
private theorem ap_sep_unfocus_hdr_rsn
    {H A V L Rsn W1 Wv Ws Ll Wso Fp R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ Rsn ⋆ (A ⋆ V ⋆ L ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso ⋆ Fp ⋆ R)) m) :
    (H ⋆ ((A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso) ⋆ (Fp ⋆ R))) m := by framecalc
private theorem ap_sep_focus_ar_rsn {H A V L Rsn W1 Wv Ws Ll Wso Fp R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso) ⋆ Fp ⋆ R) m) :
    (A ⋆ Rsn ⋆ (H ⋆ V ⋆ L ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso ⋆ Fp ⋆ R)) m := by framecalc
private theorem ap_sep_unfocus_ar_rsn
    {H A V L Rsn W1 Wv Ws Ll Wso Fp R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ Rsn ⋆ (H ⋆ V ⋆ L ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso ⋆ Fp ⋆ R)) m) :
    (H ⋆ (A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso) ⋆ Fp ⋆ R) m := by framecalc
private theorem ap_sep_focus_inner5 {H A V L Rsn W1 Wv Ws Ll Wso Fp R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso ⋆ Fp ⋆ R) m) :
    (A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ (H ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso ⋆ Fp ⋆ R)) m := by framecalc
private theorem ap_sep_unfocus_inner5
    {H A V L Rsn W1 Wv Ws Ll Wso Fp R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ (H ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso ⋆ Fp ⋆ R)) m) :
    (H ⋆ A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso ⋆ Fp ⋆ R) m := by framecalc
private theorem ap_sep_inner5_to_2 {A V L Rsn W1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ R) m) : (A ⋆ Rsn ⋆ (V ⋆ L ⋆ W1 ⋆ R)) m := by framecalc
private theorem ap_sep_inner2_to_5 {A V L Rsn W1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ Rsn ⋆ (V ⋆ L ⋆ W1 ⋆ R)) m) : (A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ R) m := by framecalc
private theorem ap_sep_inner5_to_3 {A V L Rsn W1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ R) m) : (A ⋆ V ⋆ L ⋆ (Rsn ⋆ W1 ⋆ R)) m := by framecalc
private theorem ap_sep_inner5_to_chk {A V L Rsn W1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ R) m) : (A ⋆ Rsn ⋆ W1 ⋆ (V ⋆ L ⋆ R)) m := by framecalc
private theorem ap_sep_chk_to_inner5 {A V L Rsn W1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ Rsn ⋆ W1 ⋆ (V ⋆ L ⋆ R)) m) : (A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ R) m := by framecalc
private theorem ap_sep_3_to_2 {A Rsn W1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ Rsn ⋆ W1 ⋆ R) m) : (A ⋆ Rsn ⋆ (W1 ⋆ R)) m := by framecalc
private theorem ap_sep_2_to_3 {A Rsn W1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ Rsn ⋆ (W1 ⋆ R)) m) : (A ⋆ Rsn ⋆ W1 ⋆ R) m := by framecalc

/-- Header state tracked inside the outer compaction loop (`wlen`, `wusable`, `num_binary`,
`oom`). -/
@[expose] public def arenaLoopHdr (h : FullHdr) (wl wu nb oom : BitVec 64) : FullHdr :=
  { h with wlen := wl, wusable := wu, num_binary := nb, oom := oom }

public theorem arenaLoopHdr_eq_init (h : FullHdr) :
    arenaLoopHdr h h.wlen h.wusable h.num_binary h.oom = h := rfl
private theorem arenaLoopHdr_set_oom (h : FullHdr) (wl wu nb oom oom' : BitVec 64) :
    (arenaLoopHdr h wl wu nb oom).set_oom oom' = arenaLoopHdr h wl wu nb oom' := rfl
private theorem arenaLoopHdr_set_nb (h : FullHdr) (wl wu nb oom nb' : BitVec 64) :
    (arenaLoopHdr h wl wu nb oom).set_num_binary nb' = arenaLoopHdr h wl wu nb' oom := rfl

/-- `ArrVals` bundle populated on the `9` fields in `compactArenaArrs`. -/
@[expose] public def arenaArrVals (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)) : ArrVals :=
  { ArrVals.empty with
    arena := ar, values := vals, level := lvl, reason := rsns,
    work_stk1 := ws1, watch_vec := wvec, watch_stk := wstk, last_learned := ll, wsort := ws }

public theorem arenaArrSet_loopHdr {h : FullHdr} {wl wu nb oom : BitVec 64}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)} :
    ArrSet (arenaLoopHdr h wl wu nb oom) compactArenaArrs
      (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws) =
    (array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.last_learned ll ⋆
      array (t := i32) h.wsort ws) := by
  simp only [compactArenaArrs, arenaArrVals, arenaLoopHdr, ArrSet.cons, ArrSet.nil,
    arrset_simp, sep_emp, sep_assoc]

public theorem arena_frame_upd {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactFrameOk F) {hp : BitVec 64} {h h1 h2 : FullHdr} (hrel : CompactFrameRel h1 h2)
    {ar lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)} {vals : List (BitVec 8)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h2.toBytes.At hp) ⋆ (array (t := i32) h.arena ar ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.level lvl ⋆ (array (t := i32) h.reason rsns ⋆
      (array (t := i32) h.work_stk1 ws1 ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.last_learned ll ⋆
      (array (t := i32) h.wsort ws ⋆ (F hp h1 ⋆ R))))))))))) m) :
    (Eq (h2.At hp) ⋆ (array (t := i32) h.arena ar ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.level lvl ⋆ (array (t := i32) h.reason rsns ⋆
      (array (t := i32) h.work_stk1 ws1 ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.last_learned ll ⋆
      (array (t := i32) h.wsort ws ⋆ (F hp h2 ⋆ R))))))))))) m :=
  sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ =>
    sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ =>
      sep_mono_r (fun _ => sep_mono_r (fun _ =>
        sep_mono (fun y hy => hF hp h1 h2 y hrel hy))))))))))) hm
private theorem arena_frame_upd_arr {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactFrameOk F) {hp : BitVec 64} {h1 h2 : FullHdr} (hrel : CompactFrameRel h1 h2)
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : ∀ a ∈ compactArenaArrs, ArrayFieldTag.ptr h1 a = ArrayFieldTag.ptr h2 a)
    (hm : (Eq (h2.toBytes.At hp) ⋆ (ArrSet h1 compactArenaArrs vs ⋆ (F hp h1 ⋆ R))) m) :
    (Eq (h2.At hp) ⋆ ArrSet h2 compactArenaArrs vs ⋆ F hp h2 ⋆ R) m := by
  have harr : ArrSet h1 compactArenaArrs vs = ArrSet h2 compactArenaArrs vs := by
    have h0 := hcfg .arena (by decide); have h1' := hcfg .values (by decide)
    have h2' := hcfg .level (by decide); have h3 := hcfg .reason (by decide)
    have h4 := hcfg .work_stk1 (by decide); have h5 := hcfg .watch_vec (by decide)
    have h6 := hcfg .watch_stk (by decide); have h7 := hcfg .last_learned (by decide)
    have h8 := hcfg .wsort (by decide)
    dsimp only [ArrayFieldTag.ptr] at h0 h1' h2' h3 h4 h5 h6 h7 h8
    simp only [compactArenaArrs, ArrSet.cons, ArrSet.nil, arrset_simp,
      h0, h1', h2', h3, h4, h5, h6, h7, h8]
  rw [harr] at hm
  have hm' : (Eq (h2.At hp) ⋆ (ArrSet h2 compactArenaArrs vs ⋆ (F hp h2 ⋆ R))) m :=
    sep_mono_r (fun _ => sep_mono_r (fun _ =>
      sep_mono (fun y hy => hF hp h1 h2 y hrel hy))) hm
  exact ap_sep_4_assoc hm'
private theorem rsns_ne_ff_msb0 {r : BitVec 32} {src : Nat} (hrs : r.toNat = src)
    (hsrc31 : src < 2 ^ 31) : r ≠ 0xFFFFFFFF#32 ∧ (r &&& 0x80000000#32) = 0#32 := by
  subst hrs; constructor <;> c0_bv_bit_grind
/-! ## 2. Extracted Sub-Expressions of `Src.Compact.kissat_compact_arena_body` -/
c0_subexpr! arenaKeepSub from kissat_compact_arena_body at
  [to_group, entry, to_group, body 0, to_jnz, jnzT, to_jnz 4, jnzF, to_group, body 0]

c0_subexpr! arenaInnerSub from kissat_compact_arena_body at
  [to_group, entry, to_group, body 0, to_jnz, jnzT, to_jnz 4, jnzF, to_group, entry]

noncomputable section
private c0_subexpr! arenaKeepBinSub from arenaKeepSub at [jnzF, to_jnz 3, jnzT]
private c0_subexpr! arenaKeepBinBodySub from arenaKeepBinSub at [to_group]
private c0_subexpr! arenaKeepBinOomSub from arenaKeepBinSub at [to_group, body 0]
private c0_subexpr! arenaKeepBinPush2Sub from arenaKeepBinSub at [to_group, entry, to_jnz, jnzT]
private c0_subexpr! arenaKeepBinTailSub from arenaKeepBinSub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT]
private c0_subexpr! arenaKeepBinRsnSub from arenaKeepBinSub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, entry]
private c0_subexpr! arenaKeepLargeSub from arenaKeepSub at [jnzF, to_jnz 3, jnzF]
private c0_subexpr! arenaKeepLargeRsnSub from arenaKeepLargeSub at [to_group, entry]
private c0_subexpr! arenaKeepLargeHdrSub from arenaKeepLargeSub at [to_group, body 0]
private c0_subexpr! arenaKeepLargeCntSub from arenaKeepLargeHdrSub at [to_group]
private c0_subexpr! arenaInnerStepSub from arenaInnerSub at [group, body 0, to_jnz, jnzT]
private c0_subexpr! arenaInnerStepChkSub from arenaInnerStepSub at
  [to_group, entry, to_jnz, jnzT, to_group]
private c0_subexpr! arenaInnerKeptSub from arenaInnerSub at
  [group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, body 0, group, body 0, to_jnz, jnzF]
private c0_subexpr! arenaInnerKeptRsnSub from arenaInnerKeptSub at [to_group, entry]
private c0_subexpr! arenaInnerKeptStoreSub from arenaInnerKeptSub at [to_group, body 0]
end

@[expose, reducible] public noncomputable def arenaKeepExpr (_ : Ty → Type) (_ : List Ty → Type)
    (h src dst fred irred redd nsrc arP rsnsP : Val i64) (hdr : Val i32)
    (sat : Val .bool) (new_sz forced_v other_old : Val i32)
    (J1 : Cont [i64, i64, i64, i64, i64, i64])
    (Jl : Cont [i64, i64, i64, i64, i64]) : Expr Val Cont [i64] :=
  arenaKeepSub h arP rsnsP (J1, ()) (Jl, ()) src dst fred irred redd hdr nsrc
    sat new_sz forced_v other_old

@[expose, reducible] public noncomputable def arenaInnerExpr (_ : Ty → Type) (_ : List Ty → Type)
    (src dst nlits arP valsP lvlP rsnsP mapP : Val i64) (old_sz hdr : Val i32)
    (Ji : Cont [.bool, i32, i32, i32, i32]) : Expr Val Cont [i64] :=
  arenaInnerSub arP valsP lvlP rsnsP mapP nlits src dst hdr old_sz (Ji, ())
/-! ## 3. Public Postcondition Definitions -/
/-- Shared exit-join postcondition `J1` across `kissat_compact_arena` and phase helpers. -/
@[expose] public def ArenaJ1Post (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (ncv : Nat) (inv : List (BitVec 32))
    (hp : BitVec 64) (h : FullHdr) (old_cv : BitVec 64)
    (ar_orig : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns_orig ws1 ll : List (BitVec 32)) (R : Mem 64 → Prop)
    (xs : Tup Val [i64, i64, i64, i64, i64, i64]) (mE : Mem 64) : Prop :=
  xs.2.1.toNat ≤ h.arena_len.toNat ∧
  (xs.2.2.2.2.2.1 = 0#64 ∨ xs.2.2.2.2.2.1 = 2#64 ∨ xs.2.2.2.2.2.1 = 3#64) ∧
  (xs.2.2.2.2.2.1 = 2#64 → F0.Unsat) ∧
  ∃ (arE rsnsE wvecE wstkE wsE : List (BitVec 32)) (wlE wuE nbE oomE : BitVec 64),
    wlE.toNat ≤ h.wcap.toNat ∧ arE.length = h.arena_cap.toNat ∧
    rsnsE.length = h.max_vars.toNat ∧ wvecE.length = 4 * h.max_vars.toNat ∧
    wstkE.length = h.wcap.toNat ∧ wsE.length = 2 * h.max_vars.toNat ∧
    (xs.2.2.2.2.2.1 = 3#64 → oomE = 1#64) ∧ CompactArenaPrefix ncv inv F_cur arE xs.2.1.toNat ∧
    FirstReducibleOk xs.2.1.toNat xs.2.2.1 arE ∧
    CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlE.toNat wvecE wstkE ∧
    (xs.2.2.2.2.2.1 = 0#64 →
      CompactArenaReasonsInv F_cur old_cv.toNat ncv xs.1.toNat xs.2.1.toNat inv
        ar_orig arE vals lvl rsns_orig rsnsE ws1 ∧
      ∀ r ∈ arenaClauseRefs ar_orig h.arena_len.toNat, r < xs.1.toNat) ∧
    (Eq ((arenaLoopHdr h wlE wuE nbE oomE).At hp) ⋆
      ArrSet (arenaLoopHdr h wlE wuE nbE oomE) compactArenaArrs
        (arenaArrVals arE vals lvl rsnsE ws1 wvecE wstkE ll wsE) ⋆
      F hp (arenaLoopHdr h wlE wuE nbE oomE) ⋆ R) mE

/-- Shared outer-loop continuation invariant `Jl` across `kissat_compact_arena` helpers. -/
@[expose] public def ArenaJlPost (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (F_cur : List (List Nat)) (ncv : Nat) (inv : List (BitVec 32))
    (hp : BitVec 64) (h : FullHdr) (old_cv : BitVec 64)
    (ar_orig : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns_orig ws1 ll : List (BitVec 32)) (R : Mem 64 → Prop)
    (xs : Tup Val [i64, i64, i64, i64, i64]) (m' : Mem 64) : Prop :=
  xs.2.1.toNat ≤ xs.1.toNat ∧ xs.1.toNat ≤ h.arena_len.toNat ∧
  (xs.1.toNat = h.arena_len.toNat ∨
    xs.1.toNat ∈ arenaClauseRefs ar_orig h.arena_len.toNat) ∧
  ∃ (arL' rsnsL' wvecL' wstkL' wsL' : List (BitVec 32)) (wlL' wuL' nbL' oomL' : BitVec 64),
    wlL'.toNat ≤ h.wcap.toNat ∧ arL'.length = h.arena_cap.toNat ∧
    rsnsL'.length = h.max_vars.toNat ∧ wvecL'.length = 4 * h.max_vars.toNat ∧
    wstkL'.length = h.wcap.toNat ∧ wsL'.length = 2 * h.max_vars.toNat ∧
    (∀ j, xs.1.toNat ≤ j → j < h.arena_len.toNat → arL'[j]? = ar_orig[j]?) ∧
    CompactArenaPrefix ncv inv F_cur arL' xs.2.1.toNat ∧
    FirstReducibleOk xs.2.1.toNat xs.2.2.1 arL' ∧
    CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlL'.toNat wvecL' wstkL' ∧
    CompactArenaReasonsInv F_cur old_cv.toNat ncv xs.1.toNat xs.2.1.toNat inv
      ar_orig arL' vals lvl rsns_orig rsnsL' ws1 ∧
    (Eq ((arenaLoopHdr h wlL' wuL' nbL' oomL').At hp) ⋆
      ArrSet (arenaLoopHdr h wlL' wuL' nbL' oomL') compactArenaArrs
        (arenaArrVals arL' vals lvl rsnsL' ws1 wvecL' wstkL' ll wsL') ⋆
      F hp (arenaLoopHdr h wlL' wuL' nbL' oomL') ⋆ R) m'

/-- Reason-tracking invariant guaranteed on exit from `arenaInnerExpr`. -/
@[expose] public def ArenaInnerReasonPost (old_cv src : Nat) (_inv : List (BitVec 32))
    (ar_orig : List (BitVec 32)) (vals : List (BitVec 8)) (lvl rsns_orig : List (BitVec 32))
    (sat : Bool) (new_sz : Nat) (keptU : List Nat) (forced_v other_old : BitVec 32) : Prop :=
  (∀ v < old_cv, ∀ s < 2,
    vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
    (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src →
    sat = false ∧ 2 ≤ new_sz ∧ forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat) ∧
  (sat = false → forced_v ≠ 0xFFFFFFFF#32 →
    ∃ s < 2, forced_v.toNat < old_cv ∧
      vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
      0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
      (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src ∧
      (new_sz = 2 →
        other_old ≠ 0xFFFFFFFF#32 ∧ other_old.toNat ∈ arenaClauseLits ar_orig src ∧
        other_old.toNat ≠ 2 * forced_v.toNat + s ∧
        0 < (lvl[other_old.toNat / 2]?.getD 0#32).toNat ∧
        other_old.toNat ∈ keptU ∧ (2 * forced_v.toNat + s) ∈ keptU) ∧
      (2 * forced_v.toNat + s) ∈ keptU ∧
      ∀ nq ∈ keptU, nq ∈ arenaClauseLits ar_orig src ∧
        (nq = 2 * forced_v.toNat + s ∨
          (0 < (lvl[nq / 2]?.getD 0#32).toNat ∧ nq ≠ 2 * forced_v.toNat + s)))
/-! ## 4. Pure-C0 Single-`sym` Stepping Layer for `arenaKeepExpr` -/
private theorem wp_jnz_bool {Γ : Env} {Q : Post [i64]} {X : XPost}
    (b : Bool) (t e : Expr Val Cont [i64]) (m : Mem 64)
    (ht : b = true → wp Γ Q X t m) (hf : b = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.jnz (Arg.var b) t e) m := by
  cases b
  · sym => fsteps_nogrp; ftactic => exact hf rfl
  · sym => fstep; ftactic => exact ht rfl
private theorem sub_lt_sub_of_lt {a b c : Nat} (h1 : b < c) (h2 : c ≤ a) :
    a - c < a - b := by omega
private theorem arena_keep_bin_oom_raw_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp src dst fred irred redd : BitVec 64} {hO : FullHdr} {R_oom : Mem 64 → Prop}
    {mO : Mem 64} {J1 : Cont [i64, i64, i64, i64, i64, i64]} (hmO : (Eq (hO.At hp) ⋆ R_oom) mO)
    (hJ1 : ∀ mO', (Eq ((hO.set_oom 1#64).toBytes.At hp) ⋆ R_oom) mO' →
      J1 (src, dst, fred, irred, redd, 3#64, ()) mO') :
    wp Γ Q X (arenaKeepBinOomSub hp (J1, ()) src dst fred irred redd) mO := by
  unfold arenaKeepBinOomSub; sym =>
    fsteps_nogrp
    ftactic =>
      rename_i mO' hmO'; exact hmO'
private theorem arena_keep_bin_rsn_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {max_vars : Nat} {rsnsP : BitVec 64} {rsnsL : List (BitVec 32)}
    {forced_v other_old : BitVec 32} {R_rsn : Mem 64 → Prop} {m1 : Mem 64} {Js : Cont []}
    (hmax_lt : max_vars < 2 * dimacsBound) (hrsns_len : rsnsL.length = max_vars)
    (hfv_bound : forced_v ≠ 0xFFFFFFFF#32 → other_old ≠ 0xFFFFFFFF#32 → forced_v.toNat < max_vars)
    (hm1 : (array (t := i32) rsnsP rsnsL ⋆ R_rsn) m1)
    (hJs : ∀ (rsnsB : List (BitVec 32)) (mB : Mem 64),
      rsnsB.length = max_vars →
      rsnsB = (if forced_v ≠ 0xFFFFFFFF#32 ∧ other_old ≠ 0xFFFFFFFF#32 then
        rsnsL.set forced_v.toNat ((other_old &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
      else rsnsL) →
      (array (t := i32) rsnsP rsnsB ⋆ R_rsn) mB →
      Js () mB) :
    wp Γ Q X (arenaKeepBinRsnSub rsnsP forced_v other_old (Js, ())) m1 := by
  have hmx := hmax_lt; unfold dimacsBound at hmx
  unfold arenaKeepBinRsnSub; sym =>
    fstep; fstep
    · ftactic => have hfn : forced_v ≠ 0xFFFFFFFF#32 := hc
      fstep; fstep
      · ftactic =>
          have ho_ne : other_old ≠ 0xFFFFFFFF#32 := hc; have hfv_lt := hfv_bound hfn ho_ne
          have hfv_m4 : (forced_v.setWidth 64 * 4#64).toNat / 4 < rsnsL.length := by
            rw [Common.bv64_mul4_div4 (by rw [bv32_sw64_toNat]; omega), bv32_sw64_toNat]
            omega
        fsteps
        ftactic =>
          rename_i pk pk_h _ hmB; subst pk_h
          let rsnsB := rsnsL.set forced_v.toNat
            ((other_old &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
          exact hJs rsnsB _ (by simp [rsnsB, hrsns_len]) (by simp [hfn, ho_ne, rsnsB]) hmB
      · fsteps_nogrp
        ftactic =>
          have hneg : ¬ (forced_v ≠ 0xFFFFFFFF#32 ∧ other_old ≠ 0xFFFFFFFF#32) :=
            fun ⟨_, ho⟩ => ho hc
          exact hJs rsnsL m1 hrsns_len (by simp [hneg]) hm1
    · fsteps_nogrp
      ftactic =>
        have hneg : ¬ (forced_v ≠ 0xFFFFFFFF#32 ∧ other_old ≠ 0xFFFFFFFF#32) :=
          fun ⟨hf, _⟩ => hf hc
        exact hJs rsnsL m1 hrsns_len (by simp [hneg]) hm1
private theorem arena_keep_bin_tail_raw_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {max_vars : Nat} {hp rsnsP dst fred irred redd nsrc : BitVec 64}
    {forced_v other_old : BitVec 32} {h1 : FullHdr} {rsnsL : List (BitVec 32)}
    {R_tail : Mem 64 → Prop} {m1 : Mem 64} {Jl : Cont [i64, i64, i64, i64, i64]}
    (hmax_lt : max_vars < 2 * dimacsBound) (hrsns_len : rsnsL.length = max_vars)
    (hfv_bound : forced_v ≠ 0xFFFFFFFF#32 → other_old ≠ 0xFFFFFFFF#32 → forced_v.toNat < max_vars)
    (hm1 : (Eq (h1.At hp) ⋆ array (t := i32) rsnsP rsnsL ⋆ R_tail) m1)
    (hJl : ∀ (rsnsB : List (BitVec 32)) (m' : Mem 64),
      (rsnsB.length = max_vars ∧
        rsnsB = (if forced_v ≠ 0xFFFFFFFF#32 ∧ other_old ≠ 0xFFFFFFFF#32 then
          rsnsL.set forced_v.toNat ((other_old &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
        else rsnsL) ∧
        (Eq ((h1.set_num_binary (h1.num_binary + 1#64)).toBytes.At hp) ⋆
          (array (t := i32) rsnsP rsnsB ⋆ R_tail)) m') →
      Jl (nsrc, dst, fred, irred, redd, ()) m') :
    wp Γ Q X
      (arenaKeepBinTailSub hp rsnsP (Jl, ()) dst fred irred redd nsrc forced_v other_old) m1 := by
  unfold arenaKeepBinTailSub; sym =>
    fjoin0 (fun mB =>
      ∃ rsnsB : List (BitVec 32), rsnsB.length = max_vars ∧
        rsnsB = (if forced_v ≠ 0xFFFFFFFF#32 ∧ other_old ≠ 0xFFFFFFFF#32 then
          rsnsL.set forced_v.toNat ((other_old &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
        else rsnsL) ∧
        (Eq (h1.At hp) ⋆ (array (t := i32) rsnsP rsnsB ⋆ R_tail)) mB)
    · ftactic => rename_i _ mB rsnsB hrsnsB_len hrsnsB_eq hmB
      fsteps_nogrp
      ftactic =>
        rename_i m' hm'; exact hJl rsnsB m' ⟨hrsnsB_len, hrsnsB_eq, hm'⟩
    · ftactic =>
        rename_i Js_rsn hJs_rsn
        refine arena_keep_bin_rsn_wp hmax_lt hrsns_len hfv_bound (ap_sep_2_swap hm1)
          fun rsnsB mB hrsnsB_len hrsnsB_eq hmB => ?_
        exact hJs_rsn mB ⟨rsnsB, hrsnsB_len, hrsnsB_eq, ap_sep_2_assoc (ap_sep_2_unswap hmB)⟩
private theorem arena_keep_bin_push2_raw_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hpush : Γ.Has "kissat_push_watch" (Dense.pushWatchSpecWith compactArenaArrs F))
    {hp dst fred irred redd nsrc : BitVec 64} {forced_v other_old l1 bw1 : BitVec 32}
    {h : FullHdr} {vals : List (BitVec 8)}
    {arI lvl rsnsL ws1 wvec0 wstk0 ll ws0 : List (BitVec 32)}
    {wl0 wu0 nbL oomL : BitVec 64} {R : Mem 64 → Prop} {m0 : Mem 64}
    {Jl : Cont [i64, i64, i64, i64, i64]} {Jo : Cont []}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound) (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hwl0 : wl0.toNat ≤ h.wcap.toNat)
    (harI_len : arI.length = h.arena_cap.toNat) (hvals_len : vals.length = 2 * h.max_vars.toNat)
    (hlvl_len : lvl.length = h.max_vars.toNat) (hrsns_len : rsnsL.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat) (hwv0 : wvec0.length = 4 * h.max_vars.toNat)
    (hws0 : wstk0.length = h.wcap.toNat) (hll_len : ll.length = 16)
    (hws0' : ws0.length = 2 * h.max_vars.toNat)
    (hlay0 : WatchStackLayout h.cur_vars.toNat wl0.toNat wvec0 wstk0) (hbw1 : bw1 ≠ 0xFFFFFFFF#32)
    (hfv_bound : forced_v ≠ 0xFFFFFFFF#32 → other_old ≠ 0xFFFFFFFF#32 →
      forced_v.toNat < h.max_vars.toNat)
    (hm0 : (Eq ((arenaLoopHdr h wl0 wu0 nbL oomL).At hp) ⋆
      ArrSet (arenaLoopHdr h wl0 wu0 nbL oomL) compactArenaArrs
        (arenaArrVals arI vals lvl rsnsL ws1 wvec0 wstk0 ll ws0) ⋆
      F hp (arenaLoopHdr h wl0 wu0 nbL oomL) ⋆ R) m0)
    (hFail : ∀ wl1 wu1 wvec1 wstk1 ws1_new m1,
      Proofs.Dense.PushWatchPost (arenaLoopHdr h wl0 wu0 nbL oomL) wvec0 wstk0
        l1 bw1 0#32 1#32 false wl1 wvec1 wstk1 ws1_new →
      (Eq ((arenaLoopHdr h wl1 wu1 nbL oomL).At hp) ⋆
        ArrSet (arenaLoopHdr h wl1 wu1 nbL oomL) compactArenaArrs
          (arenaArrVals arI vals lvl rsnsL ws1 wvec1 wstk1 ll ws1_new) ⋆
        F hp (arenaLoopHdr h wl1 wu1 nbL oomL) ⋆ R) m1 →
      Jo () m1)
    (hSucc : ∀ wl1 wu1 wvec1 wstk1 ws1_new rsnsB m',
      Proofs.Dense.PushWatchPost (arenaLoopHdr h wl0 wu0 nbL oomL) wvec0 wstk0
        l1 bw1 0#32 1#32 true wl1 wvec1 wstk1 ws1_new →
      rsnsB.length = h.max_vars.toNat →
      rsnsB = (if forced_v ≠ 0xFFFFFFFF#32 ∧ other_old ≠ 0xFFFFFFFF#32 then
        rsnsL.set forced_v.toNat ((other_old &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
      else rsnsL) →
      (Eq ((arenaLoopHdr h wl1 wu1 (nbL + 1#64) oomL).toBytes.At hp) ⋆
        (ArrSet (arenaLoopHdr h wl1 wu1 nbL oomL) compactArenaArrs
          (arenaArrVals arI vals lvl rsnsB ws1 wvec1 wstk1 ll ws1_new) ⋆
          (F hp (arenaLoopHdr h wl1 wu1 nbL oomL) ⋆ R))) m' →
      Jl (nsrc, dst, fred, irred, redd, ()) m') :
    wp Γ Q X (arenaKeepBinPush2Sub hp h.reason (Jl, ()) dst fred irred redd nsrc
      forced_v other_old l1 bw1 (Jo, ())) m0 := by
  let h0 := arenaLoopHdr h wl0 wu0 nbL oomL
  unfold arenaKeepBinPush2Sub; refine wp_call_of_spec _ _ (hpush _ m0 _ X ?_)
  refine ⟨h0, arenaArrVals arI vals lvl rsnsL ws1 wvec0 wstk0 ll ws0, R,
    hmax_lt, hcap_lt, hwc_lt, hcv_le, hal_le, hwl0, by arr_lens_sub,
    hlay0, fun _ => hbw1, fun hc2 => absurd hc2 (by decide), hm0,
    fun ok1 wl1 wu1 wvec1 wstk1 ws1_new m1 hp1 hm1 => ?_⟩
  dsimp only [Arg.val] at hp1 hm1
  change (Eq ((arenaLoopHdr h wl1 wu1 nbL oomL).At hp) ⋆
    ArrSet (arenaLoopHdr h wl1 wu1 nbL oomL) compactArenaArrs
      (arenaArrVals arI vals lvl rsnsL ws1 wvec1 wstk1 ll ws1_new) ⋆
    F hp (arenaLoopHdr h wl1 wu1 nbL oomL) ⋆ R) m1 at hm1
  change wp Γ Q X (Expr.jnz (Arg.var ok1)
    (arenaKeepBinTailSub hp h.reason (Jl, ()) dst fred irred redd nsrc forced_v other_old)
    (Expr.jump Jo ())) m1
  refine wp_jnz_bool ok1 _ _ m1 (fun hok1 => ?_) (fun hok1 => ?_)
  · subst hok1
    rw [arenaArrSet_loopHdr] at hm1; refine arena_keep_bin_tail_raw_wp hmax_lt hrsns_len hfv_bound
      (ap_sep_focus_hdr_rsn hm1) fun rsnsB m' ⟨hrsnsB_len, hrsnsB_eq, hm'⟩ => ?_
    rw [arenaLoopHdr_set_nb] at hm'
    have hm'' := ap_sep_unfocus_hdr_rsn (ap_sep_2_unassoc hm')
    rw [← arenaArrSet_loopHdr (wl := wl1) (wu := wu1) (nb := nbL) (oom := oomL)] at hm''
    exact hSucc wl1 wu1 wvec1 wstk1 ws1_new rsnsB m' hp1 hrsnsB_len hrsnsB_eq hm''
  · subst hok1
    exact (wp_jump _ _).mpr (hFail wl1 wu1 wvec1 wstk1 ws1_new m1 hp1 hm1)
private theorem arena_keep_bin_loads_raw_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp arP rsnsP src dst fred irred redd nsrc : BitVec 64}
    {forced_v other_old : BitVec 32} {arI : List (BitVec 32)} {R_ar : Mem 64 → Prop}
    {mI : Mem 64} {J1 : Cont [i64, i64, i64, i64, i64, i64]} {Jl : Cont [i64, i64, i64, i64, i64]}
    (hd3_lt : dst.toNat + 3 < arI.length) (hd4_lt : dst.toNat + 4 < arI.length)
    (hmI : (array (t := i32) arP arI ⋆ R_ar) mI)
    (hBody : wp Γ Q X (arenaKeepBinBodySub hp rsnsP (J1, ()) (Jl, ()) src dst fred irred redd
      nsrc forced_v other_old (arI[dst.toNat + 3]'hd3_lt) (arI[dst.toNat + 4]'hd4_lt)
      (((arI[dst.toNat + 4]'hd4_lt) &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
      (((arI[dst.toNat + 3]'hd3_lt) &&& 0x7FFFFFFF#32) ||| 0x80000000#32)) mI) :
    wp Γ Q X (arenaKeepBinSub hp arP rsnsP (J1, ()) (Jl, ()) src dst fred irred redd
      nsrc forced_v other_old) mI := by
  unfold arenaKeepBinSub; sym =>
    fsteps_nogrp
    ftactic => exact hBody
private theorem arena_keep_bin_raw_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hpush : Γ.Has "kissat_push_watch" (Dense.pushWatchSpecWith compactArenaArrs F))
    {POom : BitVec 64 → BitVec 64 → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → Prop}
    {J1 : Cont [i64, i64, i64, i64, i64, i64]} {Jl : Cont [i64, i64, i64, i64, i64]}
    {hp src dst fred irred redd nsrc : BitVec 64} {forced_v other_old : BitVec 32}
    {h : FullHdr} {vals : List (BitVec 8)}
    {arI lvl rsnsL ws1 wvecL wstkL ll wsL : List (BitVec 32)}
    {wlL wuL nbL oomL : BitVec 64} {R : Mem 64 → Prop} {mI : Mem 64}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound) (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hwl_le : wlL.toNat ≤ h.wcap.toNat)
    (harI_len : arI.length = h.arena_cap.toNat) (hvals_len : vals.length = 2 * h.max_vars.toNat)
    (hlvl_len : lvl.length = h.max_vars.toNat) (hrsns_len : rsnsL.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat) (hwv_len : wvecL.length = 4 * h.max_vars.toNat)
    (hws_len : wstkL.length = h.wcap.toNat) (hll_len : ll.length = 16)
    (hwsL_len : wsL.length = 2 * h.max_vars.toNat)
    (hd3_lt : dst.toNat + 3 < arI.length) (hd4_lt : dst.toNat + 4 < arI.length)
    (hlayL : WatchStackLayout h.cur_vars.toNat wlL.toNat wvecL wstkL)
    (hbw0 : (((arI[dst.toNat + 4]'hd4_lt) &&& 0x7FFFFFFF#32) ||| 0x80000000#32) ≠ 0xFFFFFFFF#32)
    (hbw1 : (((arI[dst.toNat + 3]'hd3_lt) &&& 0x7FFFFFFF#32) ||| 0x80000000#32) ≠ 0xFFFFFFFF#32)
    (hfv_bound : forced_v ≠ 0xFFFFFFFF#32 → other_old ≠ 0xFFFFFFFF#32 →
      forced_v.toNat < h.max_vars.toNat)
    (hmI : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      ArrSet (arenaLoopHdr h wlL wuL nbL oomL) compactArenaArrs
        (arenaArrVals arI vals lvl rsnsL ws1 wvecL wstkL ll wsL) ⋆
      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI)
    (hPush0 : ∀ ok0 wl0 wu0 wvec0 wstk0 ws0,
      Proofs.Dense.PushWatchPost (arenaLoopHdr h wlL wuL nbL oomL) wvecL wstkL
        (arI[dst.toNat + 3]'hd3_lt)
        (((arI[dst.toNat + 4]'hd4_lt) &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
        0#32 1#32 ok0 wl0 wvec0 wstk0 ws0 →
      wl0.toNat ≤ h.wcap.toNat ∧ wvec0.length = 4 * h.max_vars.toNat ∧
        wstk0.length = h.wcap.toNat ∧ ws0.length = 2 * h.max_vars.toNat ∧
        WatchStackLayout h.cur_vars.toNat wl0.toNat wvec0 wstk0 ∧
        POom wl0 wu0 wvec0 wstk0 ws0)
    (hPush1 : ∀ ok1 wl0 wu0 wvec0 wstk0 ws0 wl1 wu1 wvec1 wstk1 ws1_new,
      POom wl0 wu0 wvec0 wstk0 ws0 →
      Proofs.Dense.PushWatchPost (arenaLoopHdr h wl0 wu0 nbL oomL) wvec0 wstk0
        (arI[dst.toNat + 4]'hd4_lt)
        (((arI[dst.toNat + 3]'hd3_lt) &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
        0#32 1#32 ok1 wl1 wvec1 wstk1 ws1_new →
      POom wl1 wu1 wvec1 wstk1 ws1_new)
    (hOom : ∀ wlO wuO wvecO wstkO wsO mO',
      POom wlO wuO wvecO wstkO wsO →
      (Eq ((arenaLoopHdr h wlO wuO nbL 1#64).toBytes.At hp) ⋆
        (ArrSet (arenaLoopHdr h wlO wuO nbL oomL) compactArenaArrs
          (arenaArrVals arI vals lvl rsnsL ws1 wvecO wstkO ll wsO) ⋆
          (F hp (arenaLoopHdr h wlO wuO nbL oomL) ⋆ R))) mO' →
      J1 (src, dst, fred, irred, redd, 3#64, ()) mO')
    (hOk : ∀ wl1 wu1 wvec1 wstk1 ws1_new rsnsB m',
      POom wl1 wu1 wvec1 wstk1 ws1_new →
      rsnsB.length = h.max_vars.toNat →
      rsnsB = (if forced_v ≠ 0xFFFFFFFF#32 ∧ other_old ≠ 0xFFFFFFFF#32 then
        rsnsL.set forced_v.toNat ((other_old &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
      else rsnsL) →
      (Eq ((arenaLoopHdr h wl1 wu1 (nbL + 1#64) oomL).toBytes.At hp) ⋆
        (ArrSet (arenaLoopHdr h wl1 wu1 nbL oomL) compactArenaArrs
          (arenaArrVals arI vals lvl rsnsB ws1 wvec1 wstk1 ll ws1_new) ⋆
          (F hp (arenaLoopHdr h wl1 wu1 nbL oomL) ⋆ R))) m' →
      Jl (nsrc, dst, fred, irred, redd, ()) m') :
    wp Γ Q X (arenaKeepBinSub hp h.arena h.reason (J1, ()) (Jl, ()) src dst fred irred redd
      nsrc forced_v other_old) mI := by
  let hL := arenaLoopHdr h wlL wuL nbL oomL
  have hmI_arr := hmI
  rw [arenaArrSet_loopHdr] at hmI
  refine arena_keep_bin_loads_raw_wp hd3_lt hd4_lt (ap_sep_focus_ar hmI) ?_
  clear hmI; unfold arenaKeepBinBodySub
  sym =>
    fjoin0 (fun mO =>
      ∃ (wlO wuO : BitVec 64) (wvecO wstkO wsO : List (BitVec 32)),
        POom wlO wuO wvecO wstkO wsO ∧
        (Eq ((arenaLoopHdr h wlO wuO nbL oomL).At hp) ⋆
          ArrSet (arenaLoopHdr h wlO wuO nbL oomL) compactArenaArrs
            (arenaArrVals arI vals lvl rsnsL ws1 wvecO wstkO ll wsO) ⋆
          F hp (arenaLoopHdr h wlO wuO nbL oomL) ⋆ R) mO)
    · ftactic =>
        rename_i _ mO wlO wuO wvecO wstkO wsO hpO hmO
        refine arena_keep_bin_oom_raw_wp (ap_sep_4_unassoc hmO) fun mO' hmO' => ?_
        rw [arenaLoopHdr_set_oom] at hmO'; exact hOom wlO wuO wvecO wstkO wsO mO' hpO hmO'
    · ftactic =>
        rename_i Jo hJo; refine wp_call_of_spec _ _ (hpush _ _ _ X ?_)
        refine ⟨hL, arenaArrVals arI vals lvl rsnsL ws1 wvecL wstkL ll wsL, R,
          hmax_lt, hcap_lt, hwc_lt, hcv_le, hal_le, hwl_le, by arr_lens_sub,
          hlayL, fun _ => hbw0, fun hc2 => absurd hc2 (by decide),
          hmI_arr, fun ok0 wl0 wu0 wvec0 wstk0 ws0 m0 hp0 hm0 => ?_⟩
        dsimp only [Arg.val] at hp0 hm0
        change (Eq ((arenaLoopHdr h wl0 wu0 nbL oomL).At hp) ⋆
          ArrSet (arenaLoopHdr h wl0 wu0 nbL oomL) compactArenaArrs
            (arenaArrVals arI vals lvl rsnsL ws1 wvec0 wstk0 ll ws0) ⋆
          F hp (arenaLoopHdr h wl0 wu0 nbL oomL) ⋆ R) m0 at hm0
        obtain ⟨hwl0, hwv0, hws0, hws0', hlay0, hpo0⟩ := hPush0 ok0 wl0 wu0 wvec0 wstk0 ws0 hp0
        change wp Γ Q X (Expr.jnz (Arg.var ok0)
          (arenaKeepBinPush2Sub hp h.reason (Jl, ()) dst fred irred redd nsrc
            forced_v other_old (arI[dst.toNat + 4]'hd4_lt)
            (((arI[dst.toNat + 3]'hd3_lt) &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
            (Jo, ()))
          (Expr.jump Jo ())) m0
        refine wp_jnz_bool ok0 _ _ m0 (fun _ => ?_) (fun _ => ?_)
        · exact arena_keep_bin_push2_raw_wp hpush hmax_lt hcap_lt hwc_lt hcv_le hal_le
            hwl0 harI_len hvals_len hlvl_len hrsns_len hws1_len hwv0 hws0 hll_len hws0'
            hlay0 hbw1 hfv_bound hm0
            (fun wl1 wu1 wvec1 wstk1 ws1_new m1 hp1 hm1 =>
              hJo m1 ⟨wl1, wu1, wvec1, wstk1, ws1_new,
                hPush1 false wl0 wu0 wvec0 wstk0 ws0 wl1 wu1 wvec1 wstk1 ws1_new hpo0 hp1, hm1⟩)
            (fun wl1 wu1 wvec1 wstk1 ws1_new rsnsB m' hp1 hrsnsB_len hrsnsB_eq hm' =>
              hOk wl1 wu1 wvec1 wstk1 ws1_new rsnsB m'
                (hPush1 true wl0 wu0 wvec0 wstk0 ws0 wl1 wu1 wvec1 wstk1 ws1_new hpo0 hp1)
                hrsnsB_len hrsnsB_eq hm')
        · exact (wp_jump _ _).mpr (hJo m0 ⟨wl0, wu0, wvec0, wstk0, ws0, hpo0, hm0⟩)
private theorem arena_keep_bin_facts {F_cur : List (List Nat)}
    {ncv max_vars arena_len old_cv src dst : Nat}
    {inv lvl rsns_orig ws1 ar_orig arI : List (BitVec 32)} {vals : List (BitVec 8)}
    {new_sz forced_v other_old : BitVec 32}
    (hmax_lt : max_vars < 2 * dimacsBound) (hal_lt : arena_len < 2 ^ 31)
    (hcv_le : old_cv ≤ max_vars) (hncv_le : ncv ≤ old_cv) (hd4_lt : dst + 4 < arI.length)
    (hsrc_ref : src ∈ arenaClauseRefs ar_orig arena_len)
    (hpre_r : CompactReasonPre old_cv arena_len ar_orig vals lvl rsns_orig ws1)
    (hns2 : new_sz.toNat = 2)
    (hkl_lt : ∀ j < new_sz.toNat, (arI[dst + 3 + j]?.getD 0#32).toNat < 2 * ncv)
    (hkl_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((((arI.drop (dst + 3)).take new_sz.toNat).map BitVec.toNat).map (compactUnmapLit inv))))
    (hreas : ArenaInnerReasonPost old_cv src inv ar_orig vals lvl rsns_orig false new_sz.toNat
      ((((arI.drop (dst + 3)).take new_sz.toNat).map BitVec.toNat).map (compactUnmapLit inv))
      forced_v other_old) :
    let hd3_lt : dst + 3 < arI.length := Nat.lt_of_succ_lt hd4_lt
    let l0 := arI[dst + 3]'hd3_lt
    let l1 := arI[dst + 4]'hd4_lt
    l0.toNat < 2 * ncv ∧ l1.toNat < 2 * ncv ∧ l0.toNat < 0x7FFFFFFF ∧ l1.toNat < 0x7FFFFFFF ∧
    ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32) ≠ 0xFFFFFFFF#32 ∧
    ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32) ≠ 0xFFFFFFFF#32 ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [compactUnmapLit inv l0.toNat, compactUnmapLit inv l1.toNat]) ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [compactUnmapLit inv l1.toNat, compactUnmapLit inv l0.toNat]) ∧
    (forced_v ≠ 0xFFFFFFFF#32 → forced_v.toNat < max_vars) ∧
    (∀ v < old_cv, ∀ s < 2,
      vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
      (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src →
      forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat) ∧
    (forced_v ≠ 0xFFFFFFFF#32 →
      ∃ s < 2, forced_v.toNat < old_cv ∧
        vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
        0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
        (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src ∧
        other_old ≠ 0xFFFFFFFF#32 ∧
        other_old.toNat ∈ arenaClauseLits ar_orig src ∧
        other_old.toNat ≠ 2 * forced_v.toNat + s ∧
        0 < (lvl[other_old.toNat / 2]?.getD 0#32).toNat ∧
        other_old.toNat / 2 < old_cv ∧
        (ws1[other_old.toNat / 2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [2 * forced_v.toNat + s, other_old.toNat])) := by
  have hmx := hmax_lt; unfold dimacsBound at hmx
  have hd3_lt : dst + 3 < arI.length := Nat.lt_of_succ_lt hd4_lt
  let l0 := arI[dst + 3]'hd3_lt
  let l1 := arI[dst + 4]'hd4_lt
  have hl0_lt : l0.toNat < 2 * ncv := by
    have := hkl_lt 0 (by omega); rwa [List.getElem?_eq_getElem hd3_lt, Option.getD_some] at this
  have hl1_lt : l1.toNat < 2 * ncv := by
    have := hkl_lt 1 (by omega); rwa [List.getElem?_eq_getElem hd4_lt, Option.getD_some] at this
  have hkept2 : ((arI.drop (dst + 3)).take new_sz.toNat).map BitVec.toNat =
      [l0.toNat, l1.toNat] := by
    rw [hns2]
    have ha := drop_take_succ hd3_lt (off := dst + 3) (n := 0)
    have hb := drop_take_succ hd4_lt (off := dst + 3) (n := 1)
    simp only [Nat.add_zero, List.take_zero, List.nil_append] at ha
    rw [hb, ha]; rfl
  rw [hkept2] at hkl_ent hreas
  have hkl_ent10 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [compactUnmapLit inv l1.toNat, compactUnmapLit inv l0.toNat]) := by
    refine entails_of_mem_or_false hkl_ent fun x hx => ?_
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨a, rfl | rfl, rfl⟩ := hx <;> exact Or.inl (by simp)
  have hl0_7f : l0.toNat < 0x7FFFFFFF := by omega
  have hl1_7f : l1.toNat < 0x7FFFFFFF := by omega
  have hbw0 := bv32_bin_word_props hl1_7f; have hbw1 := bv32_bin_word_props hl0_7f
  have hno_other : ∀ v < old_cv, ∀ s < 2,
      vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
      (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src →
      forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat := fun v hv s hs hval hlvl hrs => by
    obtain ⟨_, _, h3, h4⟩ := hreas.1 v hv s hs hval hlvl hrs; exact ⟨h3, h4⟩
  have hforced_bin : forced_v ≠ 0xFFFFFFFF#32 →
      ∃ s < 2, forced_v.toNat < old_cv ∧
        vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
        0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
        (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src ∧
        other_old ≠ 0xFFFFFFFF#32 ∧
        other_old.toNat ∈ arenaClauseLits ar_orig src ∧
        other_old.toNat ≠ 2 * forced_v.toNat + s ∧
        0 < (lvl[other_old.toNat / 2]?.getD 0#32).toNat ∧
        other_old.toNat / 2 < old_cv ∧
        (ws1[other_old.toNat / 2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [2 * forced_v.toNat + s, other_old.toNat]) := by
    intro hfn
    obtain ⟨s, hs, hlt, hv, hl, hrs, h2, _⟩ := hreas.2 rfl hfn
    obtain ⟨ho_ne, ho_mem, ho_nep, ho_lvl, ho_in, hp_in⟩ := h2 hns2
    have hsrc_lt31 : src < 2 ^ 31 := by have := Dense.arenaScanRefs_mem_bounds hsrc_ref; omega
    obtain ⟨hne, hbit⟩ := rsns_ne_ff_msb0 hrs hsrc_lt31
    obtain ⟨_, _, _, _, _, _, hqs, _⟩ := hpre_r forced_v.toNat hlt s hs hv hl hne hbit
    rw [hrs] at hqs
    obtain ⟨_, ho_rest⟩ := hqs other_old.toNat ho_mem ho_nep
    have ho_pos : other_old.toNat / 2 < old_cv ∧
        (ws1[other_old.toNat / 2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
      rcases ho_rest with hl0 | ⟨hws, hcv⟩
      · omega
      · exact ⟨hcv, hws⟩
    have ho_ent : (cnfOfClauses F_cur).EntailsClause
        (cnfClause [2 * forced_v.toNat + s, other_old.toNat]) := by
      refine entails_of_mem_or_false hkl_ent fun x hx => ?_
      rw [List.mem_map] at hp_in ho_in hx
      obtain ⟨xp, hxp, hxp_eq⟩ := hp_in
      obtain ⟨xo, hxo, hxo_eq⟩ := ho_in
      obtain ⟨y, hy, hy_eq⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp hxo hy
      rcases hy with rfl | rfl
      · rcases hxp with rfl | rfl
        · exact Or.inl (by simp [hy_eq.symm.trans hxp_eq])
        · rcases hxo with rfl | rfl
          · exact Or.inl (by simp [hy_eq.symm.trans hxo_eq])
          · exact absurd (hxp_eq.symm.trans hxo_eq) ho_nep.symm
      · rcases hxp with rfl | rfl
        · rcases hxo with rfl | rfl
          · exact absurd (hxp_eq.symm.trans hxo_eq) ho_nep.symm
          · exact Or.inl (by simp [hy_eq.symm.trans hxo_eq])
        · exact Or.inl (by simp [hy_eq.symm.trans hxp_eq])
    exact ⟨s, hs, hlt, hv, hl, hrs, ho_ne, ho_mem, ho_nep, ho_lvl, ho_pos.1, ho_pos.2, ho_ent⟩
  exact ⟨hl0_lt, hl1_lt, hl0_7f, hl1_7f, hbw0.2.1, hbw1.2.1, hkl_ent, hkl_ent10,
    fun hfn => by obtain ⟨_, _, h3, _⟩ := hforced_bin hfn; omega,
    hno_other, hforced_bin⟩
/-! ## 5. Kept-Clause Dispatch & Rewrite (`arenaKeepExpr`) -/
private theorem arena_keep_drop_eq {arI : List (BitVec 32)} {dst nsz : Nat}
    {h0 h2 hsz : BitVec 32} (har_len : dst + 3 + nsz ≤ arI.length) :
    let arW := ((arI.set dst h0).set (dst + 1) h2).set (dst + 2) hsz
    (arW.drop (dst + 3)).take nsz = (arI.drop (dst + 3)).take nsz := by
  intro arW
  have hlen : ((arW.drop (dst + 3)).take nsz).length =
      ((arI.drop (dst + 3)).take nsz).length := by
    simp [arW]
  refine List.ext_getElem hlen fun j h1 h2 => ?_
  simp only [List.length_take, List.length_drop, arW, List.length_set] at h1 h2
  rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem (by simp [arW]; omega),
    ← List.getElem?_eq_getElem (by omega : dst + 3 + j < arI.length)]
  dsimp only [arW]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
    List.getElem?_set_ne (by omega)]
private theorem arena_keep_large_rsn_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {max_vars : Nat} {rsnsP dst : BitVec 64} {forced_v : BitVec 32}
    {rsnsL : List (BitVec 32)} {R_rsn : Mem 64 → Prop} {mI : Mem 64} {Js : Cont []}
    (hmax_lt : max_vars < 2 * dimacsBound) (hrsns_len : rsnsL.length = max_vars)
    (hfv_bound : forced_v ≠ 0xFFFFFFFF#32 → forced_v.toNat < max_vars)
    (hmI : (array (t := i32) rsnsP rsnsL ⋆ R_rsn) mI)
    (hJs : ∀ (rsnsR : List (BitVec 32)) (mR : Mem 64),
      rsnsR.length = max_vars →
      rsnsR = (if forced_v ≠ 0xFFFFFFFF#32 then
        rsnsL.set forced_v.toNat (BitVec.ofNat 32 dst.toNat) else rsnsL) →
      (array (t := i32) rsnsP rsnsR ⋆ R_rsn) mR →
      Js () mR) :
    wp Γ Q X (arenaKeepLargeRsnSub rsnsP dst forced_v (Js, ())) mI := by
  have hmx := hmax_lt; unfold dimacsBound at hmx
  unfold arenaKeepLargeRsnSub; sym =>
    fstep; fstep
    · ftactic =>
        have hfn : forced_v ≠ 0xFFFFFFFF#32 := hc; have hfv_lt := hfv_bound hfn
        have hfv_m4 : (forced_v.setWidth 64 * 4#64).toNat / 4 < rsnsL.length := by
          rw [Common.bv64_mul4_div4 (by rw [bv32_sw64_toNat]; omega), bv32_sw64_toNat]
          omega
      fsteps
      ftactic =>
        rename_i pk pk_h _ hmR; subst pk_h
        have hsw := bv64_sw32_eq_ofNat dst
        rw [hsw] at hmR
        let rsnsR' := rsnsL.set forced_v.toNat (BitVec.ofNat 32 dst.toNat)
        exact hJs rsnsR' _ (by simp [rsnsR', hrsns_len]) (by simp [hfn, rsnsR']) hmR
    · fsteps_nogrp
      ftactic =>
        have hf0 : ¬ forced_v ≠ 0xFFFFFFFF#32 := fun h => h hc
        exact hJs rsnsL mI hrsns_len (by simp [hf0]) hmI
private theorem arena_keep_large_cnt_raw_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {dst fred irred redd nsrc : BitVec 64} {hdr new_sz : BitVec 32} {mW : Mem 64}
    {Jl : Cont [i64, i64, i64, i64, i64]}
    (hJl : ∀ (fred' irred' redd' : BitVec 64),
      (fred' = dst ∨ fred' = fred) →
      Jl (nsrc, dst + 3#64 + new_sz.setWidth 64, fred', irred', redd', ()) mW) :
    wp Γ Q X (arenaKeepLargeCntSub (Jl, ()) dst fred irred redd hdr nsrc new_sz) mW := by
  unfold arenaKeepLargeCntSub; sym =>
    fjoin_same (fun (fred', _, _, ()) => fred' = dst ∨ fred' = fred)
    · fsteps_nogrp; ftactic => assumption
    · fsteps_nogrp
      · fjoin_same (fun (fred1, ()) => fred1 = dst ∨ fred1 = fred)
        · fsteps_nogrp; ftactic => assumption
        · fsteps_nogrp
          · ftactic => exact Or.inl rfl
          · ftactic => exact Or.inr rfl
      · fsteps_nogrp; ftactic => exact Or.inr rfl
private theorem arena_keep_large_hdr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arena_cap : Nat} {arP dst fred irred redd nsrc : BitVec 64}
    {hdr new_sz : BitVec 32} {arI : List (BitVec 32)} {R_ar : Mem 64 → Prop} {mR : Mem 64}
    {Jl : Cont [i64, i64, i64, i64, i64]}
    (_hcap_lt : arena_cap < 2 * dimacsBound) (harI_len : arI.length = arena_cap)
    (hd_fit : dst.toNat + 3 + new_sz.toNat ≤ arena_cap)
    (hmR : (array (t := i32) arP arI ⋆ R_ar) mR)
    (hJl : ∀ (fred' irred' redd' : BitVec 64) (mW : Mem 64),
      ((fred' = dst ∨ fred' = fred) ∧
        let arW :=
          ((arI.set dst.toNat (hdr &&& ~~~(0x00800000#32 ||| 0x00200000#32))).set
            (dst.toNat + 1) 2#32).set (dst.toNat + 2) new_sz
        (array (t := i32) arP arW ⋆ R_ar) mW) →
      Jl (nsrc, dst + 3#64 + new_sz.setWidth 64, fred', irred', redd', ()) mW) :
    wp Γ Q X (arenaKeepLargeHdrSub arP (Jl, ()) dst fred irred redd hdr nsrc new_sz) mR := by
  have hd0_lt : dst.toNat < arI.length := by omega
  have hd1_lt : dst.toNat + 1 < arI.length := by omega
  have hd2_lt : dst.toNat + 2 < arI.length := by omega
  unfold arenaKeepLargeHdrSub; sym =>
    fsteps_nogrp
    ftactic =>
      rename_i pk1 pk1_h _ _ _ pk2 pk2_h _ _ _ pk3 pk3_h _ hmW0; subst pk3_h pk2_h pk1_h
      exact arena_keep_large_cnt_raw_wp fun fred' irred' redd' hfr_c =>
        hJl fred' irred' redd' _ ⟨hfr_c, hmW0⟩
private theorem arena_keep_arW_get {arI : List (BitVec 32)} {dst : Nat}
    {h0 h1 h2 : BitVec 32} (hfit : dst + 2 < arI.length) :
    let arW := ((arI.set dst h0).set (dst + 1) h1).set (dst + 2) h2
    arW.length = arI.length ∧ arW[dst]? = some h0 ∧
      arW[dst + 1]? = some h1 ∧ arW[dst + 2]? = some h2 ∧
      ∀ j, (j < dst ∨ dst + 3 ≤ j) → arW[j]? = arI[j]? := by
  refine ⟨by simp, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by omega)]
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]
  · rw [List.getElem?_set_self (by simp; omega)]
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
private theorem bv32_ne_ff_of_lt {x : BitVec 32} {b : Nat} (h1 : x.toNat < b) (h2 : b ≤ 2 ^ 31) :
    x ≠ 0xFFFFFFFF#32 := by
  intro h; rw [h] at h1
  have : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := rfl
  omega
private theorem div2_eq_of_eq {a v s : Nat} (hs : s < 2) (h : a = 2 * v + s) : a / 2 = v := by
  omega
private theorem arena_keep_large_bds
    {max_vars arena_cap arena_len old_cv src nsrc_nat arI_len rsns_len : Nat}
    {dst : BitVec 64} {old_sz new_sz : BitVec 32}
    (hcap_lt : arena_cap < 2 * dimacsBound) (hcv_le : old_cv ≤ max_vars)
    (hal_le : arena_len ≤ arena_cap) (harI_len : arI_len = arena_cap)
    (hrsns_len : rsns_len = max_vars) (hd_le : dst.toNat ≤ src)
    (hfit_src : src + 3 + old_sz.toNat ≤ arena_len)
    (hnsrc1 : src + 3 + old_sz.toNat ≤ nsrc_nat) (hnsrc2 : nsrc_nat ≤ arena_len)
    (hns_le : new_sz.toNat ≤ old_sz.toNat) :
    dst.toNat + 2 < arI_len ∧ dst.toNat + 3 + new_sz.toNat ≤ arI_len ∧
    dst.toNat ≤ arI_len ∧ dst.toNat + 3 + new_sz.toNat ≤ arena_cap ∧
    dst.toNat + 3 + new_sz.toNat < 2 ^ 64 ∧ arena_len - nsrc_nat < arena_len - src ∧
    dst.toNat + 3 + new_sz.toNat ≤ nsrc_nat ∧ arena_len < 2 ^ 31 ∧ old_cv ≤ rsns_len ∧
    dst.toNat < 2 ^ 31 := by
  have hcap31 : arena_cap < 2 ^ 31 := Nat.lt_trans hcap_lt (by unfold dimacsBound; decide)
  have hal31 : arena_len < 2 ^ 31 := Nat.lt_of_le_of_lt hal_le hcap31
  have hd_s : dst.toNat + 3 + new_sz.toNat ≤ src + 3 + old_sz.toNat :=
    Nat.add_le_add (Nat.add_le_add_right hd_le 3) hns_le
  have hd_ns : dst.toNat + 3 + new_sz.toNat ≤ nsrc_nat := Nat.le_trans hd_s hnsrc1
  have hd_al : dst.toNat + 3 + new_sz.toNat ≤ arena_len := Nat.le_trans hd_s hfit_src
  have hd_cap : dst.toNat + 3 + new_sz.toNat ≤ arena_cap := Nat.le_trans hd_al hal_le
  have hd_ar : dst.toNat + 3 + new_sz.toNat ≤ arI_len := harI_len.symm ▸ hd_cap
  have hd3_ar : dst.toNat + 3 ≤ arI_len := Nat.le_trans (Nat.le_add_right _ _) hd_ar
  have hs_lt_ns : src < nsrc_nat :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
      (Nat.le_add_right _ _)) hnsrc1
  exact ⟨hd3_ar, hd_ar, Nat.le_trans (Nat.le_add_right _ _) hd3_ar, hd_cap,
    Nat.lt_trans (Nat.lt_of_le_of_lt hd_cap hcap31) (by decide),
    sub_lt_sub_of_lt hs_lt_ns hnsrc2, hd_ns, hal31, hrsns_len.symm ▸ hcv_le,
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) hd_al)) hal31⟩
private theorem arena_next_off_unchanged {arW : List (BitVec 32)} {r dst nsz : Nat}
    (hfit_r : r + 3 + (arW[r + 2]?.getD 0#32).toNat ≤ dst)
    (hnsr : (arW[r]?.getD 0#32 &&& 0x00800000#32) = 0#32) :
    arenaNextOff arW (dst + 3 + nsz) r = arenaNextOff arW dst r := by
  have h : (¬ r + 3 > dst) ∧ (¬ r + 3 > dst + 3 + nsz) ∧
      (¬ r + 3 + (arW[r + 2]?.getD 0#32).toNat > dst) ∧
      (¬ r + 3 + (arW[r + 2]?.getD 0#32).toNat > dst + 3 + nsz) := by omega
  unfold arenaNextOff; simp [h.1, h.2.1, h.2.2.1, h.2.2.2, hnsr]
private theorem arena_keep_large_facts {F_cur : List (List Nat)}
    {ncv max_vars arena_cap arena_len old_cv src nsrc_nat : Nat}
    {dst fred : BitVec 64} {inv lvl rsns_orig rsnsL ws1 ar_orig arI : List (BitVec 32)}
    {vals : List (BitVec 8)} {hdr old_sz new_sz forced_v other_old : BitVec 32}
    (hcap_lt : arena_cap < 2 * dimacsBound) (hcv_le : old_cv ≤ max_vars)
    (hal_le : arena_len ≤ arena_cap) (harI_len : arI.length = arena_cap)
    (hrsns_len : rsnsL.length = max_vars)
    (hd_le : dst.toNat ≤ src) (hsrc_ref : src ∈ arenaClauseRefs ar_orig arena_len)
    (hfit_src : src + 3 + old_sz.toNat ≤ arena_len)
    (hnsrc1 : src + 3 + old_sz.toNat ≤ nsrc_nat) (hnsrc2 : nsrc_nat ≤ arena_len)
    (hnsrc_eq : nsrc_nat = arenaNextOff ar_orig arena_len src)
    (hng : (hdr &&& 0x00080000#32) = 0#32)
    (har_tailI : ∀ j, nsrc_nat ≤ j → j < arena_len → arI[j]? = ar_orig[j]?)
    (hpreI : CompactArenaPrefix ncv inv F_cur arI dst.toNat)
    (hfrI : FirstReducibleOk dst.toNat fred arI)
    (hpre_r : CompactReasonPre old_cv arena_len ar_orig vals lvl rsns_orig ws1)
    (hr_invI : CompactArenaReasonsInv F_cur old_cv ncv src dst.toNat inv
      ar_orig arI vals lvl rsns_orig rsnsL ws1)
    (hns3 : 3 ≤ new_sz.toNat) (hns_le : new_sz.toNat ≤ old_sz.toNat)
    (hkl_lt : ∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv)
    (hkl_nd : (((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat)).map
      (· / 2)).Nodup)
    (hkl_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv))))
    (hreas : ArenaInnerReasonPost old_cv src inv ar_orig vals lvl rsns_orig false new_sz.toNat
      ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv))
      forced_v other_old) :
    let arW :=
      ((arI.set dst.toNat (hdr &&& ~~~(0x00800000#32 ||| 0x00200000#32))).set
        (dst.toNat + 1) 2#32).set (dst.toNat + 2) new_sz
    dst.toNat + 3 + new_sz.toNat ≤ arena_cap ∧
    (dst + 3#64 + new_sz.setWidth 64).toNat = dst.toNat + 3 + new_sz.toNat ∧
    arena_len - nsrc_nat < arena_len - src ∧ dst.toNat + 3 + new_sz.toNat ≤ nsrc_nat ∧
    (forced_v ≠ 0xFFFFFFFF#32 → forced_v.toNat < max_vars) ∧ arW.length = arena_cap ∧
    (∀ j, nsrc_nat ≤ j → j < arena_len → arW[j]? = ar_orig[j]?) ∧
    CompactArenaPrefix ncv inv F_cur arW (dst.toNat + 3 + new_sz.toNat) ∧
    FirstReducibleOk (dst.toNat + 3 + new_sz.toNat) dst arW ∧
    FirstReducibleOk (dst.toNat + 3 + new_sz.toNat) fred arW ∧
    ∀ rsnsR,
      rsnsR = (if forced_v ≠ 0xFFFFFFFF#32 then
        rsnsL.set forced_v.toNat (BitVec.ofNat 32 dst.toNat) else rsnsL) →
      CompactArenaReasonsInv F_cur old_cv ncv nsrc_nat (dst.toNat + 3 + new_sz.toNat) inv
        ar_orig arW vals lvl rsns_orig rsnsR ws1 := by
  obtain ⟨hd2_lt, hd_arI, hd_le_arI, hd_cap, hd_64, hdec, hd_nsrc, hal_lt, hcv_rsns, hd_31⟩ :=
    arena_keep_large_bds hcap_lt hcv_le hal_le harI_len hrsns_len hd_le hfit_src hnsrc1 hnsrc2
      hns_le
  let arW :=
    ((arI.set dst.toNat (hdr &&& ~~~(0x00800000#32 ||| 0x00200000#32))).set
      (dst.toNat + 1) 2#32).set (dst.toNat + 2) new_sz
  have hclear := bv32_clear_shrk_rsn hdr hng
  have hW := arena_keep_arW_get (arI := arI) (dst := dst.toNat)
    (h0 := hdr &&& ~~~(0x00800000#32 ||| 0x00200000#32)) (h1 := 2#32) (h2 := new_sz) hd2_lt
  have hdrop_eq := arena_keep_drop_eq (arI := arI) (dst := dst.toNat)
    (nsz := new_sz.toNat) (h0 := hdr &&& ~~~(0x00800000#32 ||| 0x00200000#32))
    (h2 := 2#32) (hsz := new_sz) hd_arI
  have harW_len : arW.length = arena_cap := hW.1.trans harI_len
  have hd_arW : dst.toNat + 3 + new_sz.toNat ≤ arW.length := hW.1.symm ▸ hd_arI
  have hagreeW : ∀ i < dst.toNat, arW[i]? = arI[i]? := fun j hj => hW.2.2.2.2 j (Or.inl hj)
  have hszW : (arW[dst.toNat + 2]?.getD 0#32).toNat = new_sz.toNat := by
    rw [hW.2.2.2.1, Option.getD_some]
  have hnsW : (arW[dst.toNat]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
    rw [hW.2.1, Option.getD_some]; exact hclear.1
  have hpreW : CompactArenaPrefix ncv inv F_cur arW (dst.toNat + 3 + new_sz.toNat) :=
    compactArenaPrefix_append hpreI hns3 hd_arW hagreeW hnsW
      (by rw [hW.2.1, Option.getD_some]; exact hclear.2)
      (by rw [hW.2.2.1, Option.getD_some]; rfl) hszW
      (fun j hj => by rw [hW.2.2.2.2 _ (Or.inr (Nat.le_add_right _ _))]; exact hkl_lt j hj)
      (hdrop_eq ▸ hkl_nd) (hdrop_eq ▸ hkl_ent)
  have hdst_mem : dst.toNat ∈ arenaScanRefs arW (dst.toNat + 3 + new_sz.toNat) 0
      (dst.toNat + 3 + new_sz.toNat) := by
    have hpreW_pre := compactArenaPrefix_congr hpreI (hW.1.symm ▸ hd_le_arI) hagreeW
    have hlastW : dst.toNat = 0 ∨
        ∃ r ∈ arenaScanRefs arW dst.toNat 0 dst.toNat,
          arenaNextOff arW dst.toNat r = dst.toNat :=
      hpreW_pre.dst_ok.elim Or.inl fun h3 =>
        Or.inr (arenaScanRefs_last (Nat.sub_le _ 0) h3 fun r hr =>
          (hpreW_pre.refs_wf r hr).2.2.2.2)
    have hnxtsW : ∀ r ∈ arenaScanRefs arW dst.toNat 0 dst.toNat,
        arenaNextOff arW (dst.toNat + 3 + new_sz.toNat) r = arenaNextOff arW dst.toNat r :=
      fun r hr => arena_next_off_unchanged
        (Nat.le_trans (Nat.le_of_eq (hpreW_pre.refs_wf r hr).2.2.1)
          ((hpreW_pre.refs_wf r hr).2.2.2.2.elim Nat.le_of_eq
            fun h => Nat.le_trans (Nat.le_add_right _ _) h))
        (hpreW_pre.no_shrk r hr)
    rw [arenaScanRefs_eq_of_prefix hns3 hnsW hszW
      (fun r hr => (hpreW_pre.refs_wf r hr).2.2.2.2) hlastW hnxtsW]
    simp
  have hno_other : ∀ v < old_cv, ∀ s < 2,
      vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
      (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src →
      forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat := fun v hv s hs hv1 hl hrs => by
    obtain ⟨_, _, h3, h4⟩ := hreas.1 v hv s hs hv1 hl hrs; exact ⟨h3, h4⟩
  have hforced_lg : forced_v ≠ 0xFFFFFFFF#32 →
      ∃ s < 2, forced_v.toNat < old_cv ∧
        vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
        0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
        (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src ∧
        (∃ np ∈ arenaClauseLits arW dst.toNat,
          compactUnmapLit inv np = 2 * forced_v.toNat + s) ∧
        (∀ nq ∈ arenaClauseLits arW dst.toNat,
          compactUnmapLit inv nq ∈ arenaClauseLits ar_orig src ∧
          (compactUnmapLit inv nq = 2 * forced_v.toNat + s ∨
            (0 < (lvl[(compactUnmapLit inv nq) / 2]?.getD 0#32).toNat ∧
             compactUnmapLit inv nq ≠ 2 * forced_v.toNat + s))) := by
    intro hfn
    obtain ⟨s, hs, hlt, hv1, hl, hrs, _, hp_in, hall⟩ := hreas.2 rfl hfn
    have hlitsW : arenaClauseLits arW dst.toNat =
        ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat := by
      unfold arenaClauseLits arenaClauseSize; rw [hszW, hdrop_eq]
    rw [hlitsW]; refine ⟨s, hs, hlt, hv1, hl, hrs, ?_, fun nq hnq => ?_⟩
    · rw [List.mem_map] at hp_in; obtain ⟨np, hnp1, hnp2⟩ := hp_in; exact ⟨np, hnp1, hnp2⟩
    · exact hall (compactUnmapLit inv nq) (List.mem_map_of_mem hnq)
  exact ⟨hd_cap, bv64_add3_sw_toNat hd_64, hdec, hd_nsrc,
    fun hfn => by obtain ⟨_, _, h3, _⟩ := hreas.2 rfl hfn; exact Nat.lt_of_lt_of_le h3 hcv_le,
    harW_len,
    fun j hj1 hj2 =>
      (hW.2.2.2.2 j (Or.inr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hd_nsrc hj1)))).trans
        (har_tailI j hj1 hj2),
    hpreW, Or.inr hdst_mem,
    firstReducibleOk_append hpreI hns3 hd_arW hagreeW hnsW hszW hfrI,
    fun rsnsR hrsnsR_eq =>
      compactArenaReasonsInv_step_large hr_invI hpre_r hpreI hpreW
        hal_lt hd_31 hagreeW hcv_rsns hsrc_ref hnsrc_eq hszW hdst_mem
        hno_other hforced_lg hrsnsR_eq⟩
private theorem arena_keep_large_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Jl : Cont [i64, i64, i64, i64, i64]}
    {F_cur : List (List Nat)} {ncv max_vars arena_cap arena_len : Nat}
    {arP rsnsP old_cv src dst fred irred redd nsrc : BitVec 64}
    {inv lvl rsns_orig rsnsL ws1 ar_orig arI : List (BitVec 32)}
    {vals : List (BitVec 8)} {R_hdr : Mem 64 → Prop}
    {hdr old_sz new_sz forced_v other_old : BitVec 32} {nsrc_nat : Nat} {mI : Mem 64}
    (hmax_lt : max_vars < 2 * dimacsBound) (hcap_lt : arena_cap < 2 * dimacsBound)
    (hcv_le : old_cv.toNat ≤ max_vars) (hal_le : arena_len ≤ arena_cap)
    (harI_len : arI.length = arena_cap) (hrsns_len : rsnsL.length = max_vars)
    (hd_le : dst.toNat ≤ src.toNat) (hsrc_ref : src.toNat ∈ arenaClauseRefs ar_orig arena_len)
    (hfit_src : src.toNat + 3 + old_sz.toNat ≤ arena_len)
    (hnsrc1 : src.toNat + 3 + old_sz.toNat ≤ nsrc_nat) (hnsrc2 : nsrc_nat ≤ arena_len)
    (hnsrc_eq : nsrc_nat = arenaNextOff ar_orig arena_len src.toNat)
    (hnsrc_to : (BitVec.ofNat 64 nsrc_nat).toNat = nsrc_nat)
    (hnsrc64 : nsrc = BitVec.ofNat 64 nsrc_nat)
    (hnsrc_mem : nsrc_nat = arena_len ∨ nsrc_nat ∈ arenaClauseRefs ar_orig arena_len)
    (hng : (hdr &&& 0x00080000#32) = 0#32)
    (har_tailI : ∀ j, nsrc_nat ≤ j → j < arena_len → arI[j]? = ar_orig[j]?)
    (hpreI : CompactArenaPrefix ncv inv F_cur arI dst.toNat)
    (hfrI : FirstReducibleOk dst.toNat fred arI)
    (hpre_r : CompactReasonPre old_cv.toNat arena_len ar_orig vals lvl rsns_orig ws1)
    (hr_invI : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arI vals lvl rsns_orig rsnsL ws1)
    (hns3 : 3 ≤ new_sz.toNat) (hns_le : new_sz.toNat ≤ old_sz.toNat)
    (hkl_lt : ∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv)
    (hkl_nd : (((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat)).map
      (· / 2)).Nodup)
    (hkl_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv))))
    (hreas : ArenaInnerReasonPost old_cv.toNat src.toNat inv ar_orig vals lvl rsns_orig
      false new_sz.toNat
      ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv))
      forced_v other_old)
    (hmI : (array (t := i32) arP arI ⋆ array (t := i32) rsnsP rsnsL ⋆ R_hdr) mI)
    (hOut : ∀ (xs : Tup Val [i64, i64, i64, i64, i64]) (arW rsnsR : List (BitVec 32))
        (mW : Mem 64),
      arena_len - xs.1.toNat < arena_len - src.toNat →
      xs.2.1.toNat ≤ xs.1.toNat → xs.1.toNat ≤ arena_len →
      (xs.1.toNat = arena_len ∨ xs.1.toNat ∈ arenaClauseRefs ar_orig arena_len) →
      arW.length = arena_cap → rsnsR.length = max_vars →
      (∀ j, xs.1.toNat ≤ j → j < arena_len → arW[j]? = ar_orig[j]?) →
      CompactArenaPrefix ncv inv F_cur arW xs.2.1.toNat →
      FirstReducibleOk xs.2.1.toNat xs.2.2.1 arW →
      CompactArenaReasonsInv F_cur old_cv.toNat ncv xs.1.toNat xs.2.1.toNat inv
        ar_orig arW vals lvl rsns_orig rsnsR ws1 →
      (array (t := i32) arP arW ⋆ array (t := i32) rsnsP rsnsR ⋆ R_hdr) mW →
      Jl xs mW) :
    wp Γ Q X
      (arenaKeepLargeSub arP rsnsP (Jl, ()) dst fred irred redd hdr nsrc new_sz forced_v) mI := by
  obtain ⟨hd_fit, hd3_eq, hdec, hd_nsrc, hfv_mx, harW_len, har_tailW,
    hpreW, hfr_dstW, hfr_keepW, hr_step⟩ :=
    arena_keep_large_facts hcap_lt hcv_le hal_le harI_len hrsns_len hd_le hsrc_ref hfit_src
      hnsrc1 hnsrc2 hnsrc_eq hng har_tailI hpreI hfrI hpre_r hr_invI hns3 hns_le
      hkl_lt hkl_nd hkl_ent hreas
  unfold arenaKeepLargeSub; sym =>
    fjoin0 (fun mR =>
      ∃ rsnsR : List (BitVec 32), rsnsR.length = max_vars ∧
        rsnsR = (if forced_v ≠ 0xFFFFFFFF#32 then
          rsnsL.set forced_v.toNat (BitVec.ofNat 32 dst.toNat) else rsnsL) ∧
        (array (t := i32) arP arI ⋆ (array (t := i32) rsnsP rsnsR ⋆ R_hdr)) mR)
    · ftactic =>
        rename_i _ mR rsnsR hrsnsR_len hrsnsR_eq hmR
        refine arena_keep_large_hdr_wp hcap_lt harI_len hd_fit hmR
          fun fred' irred' redd' mW ⟨hfr_c, hmW⟩ => ?_
        refine hOut (nsrc, dst + 3#64 + new_sz.setWidth 64, fred', irred', redd', ()) _ rsnsR mW
          (by dsimp only; rw [hnsrc64, hnsrc_to]; exact hdec)
          (by dsimp only; rw [hd3_eq, hnsrc64, hnsrc_to]; exact hd_nsrc)
          (by dsimp only; rw [hnsrc64, hnsrc_to]; exact hnsrc2)
          (by dsimp only; rw [hnsrc64, hnsrc_to]; exact hnsrc_mem)
          harW_len hrsnsR_len
          (by dsimp only; rw [hnsrc64, hnsrc_to]; exact har_tailW)
          (by dsimp only; rw [hd3_eq]; exact hpreW)
          (by dsimp only; rw [hd3_eq]; exact hfr_c.elim (· ▸ hfr_dstW) (· ▸ hfr_keepW))
          (by dsimp only; rw [hd3_eq, hnsrc64, hnsrc_to]; exact hr_step rsnsR hrsnsR_eq)
          (ap_sep_2_unassoc hmW)
    · ftactic =>
        rename_i Js_rsn hJs_rsn
        refine arena_keep_large_rsn_wp hmax_lt hrsns_len hfv_mx (ap_sep_2_swap hmI)
          fun rsnsR mR hrsnsR_len hrsnsR_eq hmR => ?_
        exact hJs_rsn mR ⟨rsnsR, hrsnsR_len, hrsnsR_eq, ap_sep_2_assoc (ap_sep_2_unswap hmR)⟩
private theorem arena_keep_dispatch_raw_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp src dst fred irred redd nsrc arP rsnsP : BitVec 64}
    {hdr new_sz forced_v other_old : BitVec 32} {sat : Bool} {mI : Mem 64}
    {J1 : Cont [i64, i64, i64, i64, i64, i64]} {Jl : Cont [i64, i64, i64, i64, i64]}
    (hSkip : (sat = true ∨ new_sz = 1#32) → Jl (nsrc, dst, fred, irred, redd, ()) mI)
    (hSz0 : (sat = false ∧ new_sz = 0#32) → J1 (src, dst, fred, irred, redd, 2#64, ()) mI)
    (hSz2 : sat = false → new_sz = 2#32 →
      wp Γ Q X (arenaKeepBinSub hp arP rsnsP (J1, ()) (Jl, ()) src dst fred irred redd
        nsrc forced_v other_old) mI)
    (hSz3 : sat = false → 3 ≤ new_sz.toNat →
      wp Γ Q X (arenaKeepLargeSub arP rsnsP (Jl, ()) dst fred irred redd hdr nsrc
        new_sz forced_v) mI) :
    wp Γ Q X (arenaKeepSub hp arP rsnsP (J1, ()) (Jl, ()) src dst fred irred redd
      hdr nsrc sat new_sz forced_v other_old) mI := by
  unfold arenaKeepSub; sym =>
    fstep
    · fsteps_nogrp
      ftactic => exact Or.inl hc
    · ftactic => have hsat_f : sat = false := hc
      fstep; fstep
      · fsteps_nogrp
        ftactic => exact ⟨hsat_f, hc⟩
      · ftactic => have hne0 : new_sz ≠ 0#32 := hc
        fstep; fstep
        · fsteps_nogrp
          ftactic => exact Or.inr hc
        · ftactic => have hne1 : new_sz ≠ 1#32 := hc
          fstep; fstep
          · ftactic => exact hSz2 hsat_f hc
          · ftactic => exact hSz3 hsat_f (bv32_ge3_of_ne hne0 hne1 hc)

/-- Framed WP proof for post-inner-loop clause retention/relocation (`arenaKeepExpr`). -/
public theorem kissat_compact_arena_keep {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactFrameOk F)
    (hpush : Γ.Has "kissat_push_watch" (Dense.pushWatchSpecWith compactArenaArrs F))
    {J1 : Cont [i64, i64, i64, i64, i64, i64]} {Jl : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {ncv : Nat} {hp : BitVec 64} {h : FullHdr}
    {old_cv : BitVec 64} {inv : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns_orig rsnsL ws1 ll ar_orig : List (BitVec 32)} {R : Mem 64 → Prop}
    {arL arI wvecL wstkL wsL : List (BitVec 32)} {wlL wuL nbL oomL : BitVec 64}
    {src dst fred irred redd nsrc : BitVec 64}
    {hdr old_sz new_sz forced_v other_old : BitVec 32} {sat : Bool} {nsrc_nat : Nat} {mI : Mem 64}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound) (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcur : h.cur_vars = old_cv) (hcv_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hwl_le : wlL.toNat ≤ h.wcap.toNat)
    (har0_len : ar_orig.length = h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat) (hlvl_len : lvl.length = h.max_vars.toNat)
    (hrsns_len : rsnsL.length = h.max_vars.toNat) (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hwv_len : wvecL.length = 4 * h.max_vars.toNat) (hws_len : wstkL.length = h.wcap.toNat)
    (hll_len : ll.length = 16) (hwsL_len : wsL.length = 2 * h.max_vars.toNat)
    (hext_u : ExtUnsatSound F0 old_cv.toNat F_cur)
    (hncv_le : ncv ≤ old_cv.toNat) (hd_le : dst.toNat ≤ src.toNat)
    (hsrc_lt : src.toNat < h.arena_len.toNat)
    (hsrc_ref : src.toNat ∈ arenaClauseRefs ar_orig h.arena_len.toNat) (hsz3 : 3 ≤ old_sz.toNat)
    (hfit_src : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hnsrc_bounds : src.toNat + 3 + old_sz.toNat ≤ nsrc_nat ∧ nsrc_nat ≤ h.arena_len.toNat ∧
      (nsrc_nat = h.arena_len.toNat ∨ nsrc_nat + 3 ≤ h.arena_len.toNat))
    (hnsrc_eq : nsrc_nat = arenaNextOff ar_orig h.arena_len.toNat src.toNat)
    (hnsrc_to : (BitVec.ofNat 64 nsrc_nat).toNat = nsrc_nat)
    (hnsrc64 : nsrc = BitVec.ofNat 64 nsrc_nat)
    (hnsrc_mem :
      nsrc_nat = h.arena_len.toNat ∨ nsrc_nat ∈ arenaClauseRefs ar_orig h.arena_len.toNat)
    (hng : (hdr &&& 0x00080000#32) = 0#32)
    (har_tail : ∀ j, nsrc_nat ≤ j → j < h.arena_len.toNat → arL[j]? = ar_orig[j]?)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL dst.toNat)
    (hfrL : FirstReducibleOk dst.toNat fred arL)
    (hbinL : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlL.toNat wvecL wstkL)
    (hpre_r : CompactReasonPre old_cv.toNat h.arena_len.toNat ar_orig vals lvl rsns_orig ws1)
    (hr_invL : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arL vals lvl rsns_orig rsnsL ws1)
    (hns_le : new_sz.toNat ≤ old_sz.toNat) (harI_len : arI.length = h.arena_cap.toNat)
    (hpresI : ∀ k, (k < dst.toNat ∨ dst.toNat + 3 + new_sz.toNat ≤ k) →
      k < h.arena_len.toNat → arI[k]? = arL[k]?)
    (hsatI : sat = false →
      let kept := ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat
      (∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
      (kept.map (· / 2)).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (kept.map (compactUnmapLit inv))))
    (hreas : ArenaInnerReasonPost old_cv.toNat src.toNat inv ar_orig vals lvl rsns_orig
      sat new_sz.toNat
      ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv))
      forced_v other_old)
    (hmI : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      ArrSet (arenaLoopHdr h wlL wuL nbL oomL) compactArenaArrs
        (arenaArrVals arI vals lvl rsnsL ws1 wvecL wstkL ll wsL) ⋆
      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI)
    (hJ1 : ∀ xs mE,
      ArenaJ1Post F F0 F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs mE →
      J1 xs mE)
    (hLoopL : ∀ xs m',
      h.arena_len.toNat - xs.1.toNat < h.arena_len.toNat - src.toNat →
      ArenaJlPost F F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs m' →
      Jl xs m') :
    wp Γ Q X (arenaKeepExpr Val Cont hp src dst fred irred redd nsrc h.arena h.reason
      hdr sat new_sz forced_v other_old J1 Jl) mI := by
  obtain ⟨hnsrc1, hnsrc2, hnsrc3⟩ := hnsrc_bounds
  have _ := hsz3
  have hdst_al : dst.toNat ≤ h.arena_len.toNat := Nat.le_trans hd_le (Nat.le_of_lt hsrc_lt)
  have hdst_arI : dst.toNat ≤ arI.length := harI_len.symm ▸ Nat.le_trans hdst_al hal_le
  have hsrc_lt_ns : src.toNat < nsrc_nat :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
      (Nat.le_add_right _ _)) hnsrc1
  have hdst_ns : dst.toNat ≤ nsrc_nat := Nat.le_trans hd_le (Nat.le_of_lt hsrc_lt_ns)
  have hd3_ns : dst.toNat + 3 + new_sz.toNat ≤ nsrc_nat :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right hd_le 3) hns_le) hnsrc1
  have hpreI : CompactArenaPrefix ncv inv F_cur arI dst.toNat :=
    compactArenaPrefix_congr hpreL hdst_arI fun i hi =>
      hpresI i (Or.inl hi) (Nat.lt_of_lt_of_le hi hdst_al)
  have hfrI : FirstReducibleOk dst.toNat fred arI :=
    firstReducibleOk_congr hpreL
      (fun i hi => hpresI i (Or.inl hi) (Nat.lt_of_lt_of_le hi hdst_al)) hfrL
  have hr_invI : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arI vals lvl rsns_orig rsnsL ws1 :=
    compactArenaReasonsInv_congr_ar hr_invL hpreL (Nat.le_refl _) hdst_arI
      fun i hi => hpresI i (Or.inl hi) (Nat.lt_of_lt_of_le hi hdst_al)
  have har_tailI : ∀ j, nsrc_nat ≤ j → j < h.arena_len.toNat → arI[j]? = ar_orig[j]? :=
    fun j hj1 hj2 =>
      (hpresI j (Or.inr (Nat.le_trans hd3_ns hj1)) hj2).trans (har_tail j hj1 hj2)
  unfold arenaKeepExpr; refine arena_keep_dispatch_raw_wp
    (fun hsk =>
      hLoopL (nsrc, dst, fred, irred, redd, ()) mI
        (by dsimp only; rw [hnsrc64, hnsrc_to]; exact sub_lt_sub_of_lt hsrc_lt_ns hnsrc2)
        ⟨by dsimp only; rw [hnsrc64, hnsrc_to]; exact hdst_ns,
         by dsimp only; rw [hnsrc64, hnsrc_to]; exact hnsrc2,
         by dsimp only; rw [hnsrc64, hnsrc_to]; exact hnsrc_mem,
         arI, rsnsL, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL, hwl_le, harI_len, hrsns_len,
         hwv_len, hws_len, hwsL_len, by dsimp only; rw [hnsrc64, hnsrc_to]; exact har_tailI,
         hpreI, hfrI, hbinL,
         by dsimp only; rw [hnsrc64, hnsrc_to]
            refine compactArenaReasonsInv_step_skip hr_invI hpre_r hsrc_ref hnsrc_eq
              fun v hv s hs hv1 hl hrs => ?_
            have hr1 := hreas.1 v hv s hs hv1 hl hrs
            rcases hsk with hsat_t | h1
            · exact Bool.noConfusion (hsat_t.symm.trans hr1.1)
            · exact absurd (h1 ▸ hr1.2.1) (by decide),
         hmI⟩)
    (fun ⟨hsat_f, h0⟩ => by
      obtain ⟨_, _, hkl_ent⟩ := hsatI hsat_f
      have hnil : ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat = [] := by
        simp [h0]
      rw [hnil, List.map_nil] at hkl_ent; exact hJ1 (src, dst, fred, irred, redd, 2#64, ()) mI
        ⟨hdst_al, Or.inr (Or.inl rfl), fun _ => hext_u.2 (unsat_of_entails_nil hkl_ent),
         arI, rsnsL, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL, hwl_le, harI_len,
         hrsns_len, hwv_len, hws_len, hwsL_len, fun h2 => absurd h2 (by dsimp only; decide),
         hpreI, hfrI, hbinL, fun h0' => absurd h0' (by dsimp only; decide), hmI⟩)
    (fun hsat_f h2 => by
      obtain ⟨hkl_lt, _, hkl_ent⟩ := hsatI hsat_f
      have _ := har0_len; have hns2 : new_sz.toNat = 2 := by rw [h2]; rfl
      have hal_lt : h.arena_len.toNat < 2 ^ 31 :=
        Nat.lt_of_le_of_lt hal_le (Nat.lt_trans hcap_lt (by unfold dimacsBound; decide))
      have hd4_lt : dst.toNat + 4 < arI.length :=
        harI_len.symm ▸ Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_le (by rw [hns2]; exact Nat.lt_succ_self _)
            (Nat.le_trans hd3_ns hnsrc2))
          hal_le
      have hd3_lt : dst.toNat + 3 < arI.length := Nat.lt_of_succ_lt hd4_lt
      obtain ⟨hl0_lt, hl1_lt, hl0_7f, hl1_7f, hbw0, hbw1, hkl_ent01, hkl_ent10,
        hfv_mx, hno_other, hforced_bin⟩ :=
        arena_keep_bin_facts hmax_lt hal_lt hcv_le hncv_le hd4_lt hsrc_ref hpre_r hns2 hkl_lt
          hkl_ent (hsat_f ▸ hreas)
      refine arena_keep_bin_raw_wp
        (POom := fun wlO _ wvecO wstkO wsO =>
          wlO.toNat ≤ h.wcap.toNat ∧ wvecO.length = 4 * h.max_vars.toNat ∧
            wstkO.length = h.wcap.toNat ∧ wsO.length = 2 * h.max_vars.toNat ∧
            CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlO.toNat wvecO wstkO)
        hpush hmax_lt hcap_lt hwc_lt (hcur.symm ▸ hcv_le) hal_le hwl_le harI_len hvals_len
        hlvl_len hrsns_len hws1_len hwv_len hws_len hll_len hwsL_len hd3_lt hd4_lt
        (hcur.symm ▸ hbinL.layout) hbw0 hbw1 (fun hfn _ => hfv_mx hfn) hmI
        (fun ok0 wl0 wu0 wvec0 wstk0 ws0 hp0 => by
          have hbin0' : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wl0.toNat wvec0 wstk0 :=
            hcur.symm ▸ compactArena_push_watch_bins_ok
              (h := arenaLoopHdr h wlL wuL nbL oomL) (inv := inv) (F_cur := F_cur)
              (hncv := hcur.symm ▸ hncv_le) hl0_lt hl1_lt hl1_7f hkl_ent01 (hcur ▸ hbinL) hp0
          exact ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hcur.symm ▸ hbin0'.layout,
            hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hbin0'⟩)
        (fun ok1 wl0 wu0 wvec0 wstk0 _ wl1 wu1 wvec1 wstk1 ws1_new hpo0 hp1 =>
          ⟨hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2.1,
           hcur.symm ▸ compactArena_push_watch_bins_ok
             (h := arenaLoopHdr h wl0 wu0 nbL oomL) (inv := inv) (F_cur := F_cur)
             (hncv := hcur.symm ▸ hncv_le) hl1_lt hl0_lt hl0_7f hkl_ent10
             (hcur ▸ hpo0.2.2.2.2) hp1⟩)
        (fun wlO wuO wvecO wstkO wsO mO' ⟨hwlO, hwvO, hwsO, hwsO', hbinO⟩ hmO' =>
          hJ1 _ mO' ⟨hdst_al, Or.inr (Or.inr rfl), fun h2' => absurd h2' (by dsimp only; decide),
            arI, rsnsL, wvecO, wstkO, wsO, wlO, wuO, nbL, 1#64,
            hwlO, harI_len, hrsns_len, hwvO, hwsO, hwsO', fun _ => rfl, hpreI, hfrI, hbinO,
            fun h0 => absurd h0 (by dsimp only; decide),
            arena_frame_upd_arr hF (hp := hp) (h1 := arenaLoopHdr h wlO wuO nbL oomL)
              (h2 := arenaLoopHdr h wlO wuO nbL 1#64) ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
              (fun a _ => by cases a <;> rfl) hmO'⟩)
        (fun wl1 wu1 wvec1 wstk1 ws1_new rsnsB m' ⟨hwl1, hwv1, hws1_l, hws1_n, hbin1'⟩
            hrsnsB_len hrsnsB_eq hm' =>
          hLoopL _ m'
            (by dsimp only; rw [hnsrc64, hnsrc_to]; exact sub_lt_sub_of_lt hsrc_lt_ns hnsrc2)
            ⟨by dsimp only; rw [hnsrc64, hnsrc_to]; exact hdst_ns,
             by dsimp only; rw [hnsrc64, hnsrc_to]; exact hnsrc2,
             by dsimp only; rw [hnsrc64, hnsrc_to]; exact hnsrc_mem,
             arI, rsnsB, wvec1, wstk1, ws1_new, wl1, wu1, nbL + 1#64, oomL,
             hwl1, harI_len, hrsnsB_len, hwv1, hws1_l, hws1_n,
             by dsimp only; rw [hnsrc64, hnsrc_to]; exact har_tailI,
             hpreI, hfrI, hbin1',
             by dsimp only; rw [hnsrc64, hnsrc_to]
                exact compactArenaReasonsInv_step_bin hr_invI hpre_r hal_lt
                  (hrsns_len.symm ▸ hcv_le) hsrc_ref hnsrc_eq hno_other hforced_bin hrsnsB_eq,
             arena_frame_upd_arr hF (hp := hp) (h1 := arenaLoopHdr h wl1 wu1 nbL oomL)
               (h2 := arenaLoopHdr h wl1 wu1 (nbL + 1#64) oomL)
               ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩ (fun a _ => by cases a <;> rfl) hm'⟩))
    (fun hsat_f hns3 => by
      obtain ⟨hkl_lt, hkl_nd, hkl_ent⟩ := hsatI hsat_f
      rw [arenaArrSet_loopHdr] at hmI
      refine arena_keep_large_wp hmax_lt hcap_lt hcv_le hal_le harI_len
        hrsns_len hd_le hsrc_ref hfit_src hnsrc1 hnsrc2 hnsrc_eq hnsrc_to
        hnsrc64 hnsrc_mem hng har_tailI hpreI hfrI hpre_r hr_invI hns3 hns_le
        hkl_lt hkl_nd hkl_ent (hsat_f ▸ hreas) (ap_sep_focus_ar_rsn hmI)
        fun xs arW rsnsR mW hdec h1 h2 h3 harW_len hrsnsR_len htail hpreW hfrW hr_invW hmW => ?_
      have hmW' := ap_sep_unfocus_ar_rsn hmW
      rw [← arenaArrSet_loopHdr (wl := wlL) (wu := wuL) (nb := nbL) (oom := oomL)] at hmW'
      exact hLoopL xs mW hdec
        ⟨h1, h2, h3, arW, rsnsR, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL,
         hwl_le, harW_len, hrsnsR_len, hwv_len, hws_len, hwsL_len, htail,
         hpreW, hfrW, hbinL, hr_invW, hmW'⟩)
/-! ## 6. Inner Literal Remapping & Filtering Loop (`arenaInnerExpr`) -/
private theorem arena_inner_post_step {arI arI' : List (BitVec 32)} {dst i new_sz ncv : Nat}
    {old_cv : Nat} {inv : List (BitVec 32)} {F_cur : List (List Nat)}
    {olits : List Nat} {lvl : List (BitVec 32)} {lnew lit : BitVec 32}
    (harI_len : dst + 3 + new_sz < arI.length) (harI' : arI' = arI.set (dst + 3 + new_sz) lnew)
    (hol_nd : (olits.map (· / 2)).Nodup)
    (htake_succ : olits.take (i + 1) = olits.take i ++ [lit.toNat])
    (hjl : ∀ j < new_sz, (arI[dst + 3 + j]?.getD 0#32).toNat < 2 * ncv)
    (hndK : ((((arI.drop (dst + 3)).take new_sz).map BitVec.toNat).map (· / 2)).Nodup)
    (hcovK : ∀ x ∈ ((arI.drop (dst + 3)).take new_sz).map BitVec.toNat,
      x / 2 < ncv ∧ (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take i).map (· / 2))
    (hsubK : ∀ l ∈ olits.take i,
      l ∈ (((arI.drop (dst + 3)).take new_sz).map BitVec.toNat).map (compactUnmapLit inv) ∨
      (l < 2 * old_cv ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])))
    (hlnew_lt : lnew.toNat < 2 * ncv)
    (hinv_new : (inv[lnew.toNat / 2]?.getD 0#32).toNat = lit.toNat / 2)
    (hum_new : compactUnmapLit inv lnew.toNat = lit.toNat)
    (hinv_inj : ∀ {n1 n2}, n1 < ncv → n2 < ncv →
      (inv[n1]?.getD 0#32).toNat = (inv[n2]?.getD 0#32).toNat → n1 = n2) :
    let kept' := ((arI'.drop (dst + 3)).take (new_sz + 1)).map BitVec.toNat
    (∀ j < new_sz + 1, (arI'[dst + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
    (kept'.map (· / 2)).Nodup ∧
    (∀ x ∈ kept', x / 2 < ncv ∧ (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take (i + 1)).map (· / 2)) ∧
    ∀ l ∈ olits.take (i + 1), l ∈ kept'.map (compactUnmapLit inv) ∨
      (l < 2 * old_cv ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])) := by
  intro kept'
  have hkept' :
      kept' = ((arI.drop (dst + 3)).take new_sz).map BitVec.toNat ++ [lnew.toNat] := by
    dsimp only [kept']
    have hlen_pre : (arI'.drop (dst + 3)).take new_sz = (arI.drop (dst + 3)).take new_sz := by
      refine List.ext_getElem (by simp [harI']) fun j hj _ => ?_
      simp only [List.length_take, List.length_drop, harI', List.length_set] at hj
      rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem (by simp [harI']; omega),
        ← List.getElem?_eq_getElem (by omega : dst + 3 + j < arI.length), harI',
        List.getElem?_set_ne (by omega)]
    have hdt := drop_take_succ (xs := arI') (off := dst + 3) (n := new_sz) (by simp [harI']; omega)
    rw [hdt, hlen_pre, List.map_append, List.map_singleton]
    congr 2
    have harI'_len : dst + 3 + new_sz < arI'.length := by simp [harI']; exact harI_len
    have hset : arI'[dst + 3 + new_sz]'harI'_len = lnew := by
      simp only [harI']; exact List.getElem_set_self _
    exact congrArg BitVec.toNat hset
  refine ⟨fun j hj => ?_, ?_, fun x hx => ?_, fun l hl => ?_⟩
  · by_cases hjn : j = new_sz
    · subst hjn; rw [harI', List.getElem?_set_self (by omega), Option.getD_some]; exact hlnew_lt
    · rw [harI', List.getElem?_set_ne (by omega)]; exact hjl j (by omega)
  · rw [hkept']
    refine nodup_unmap_kept (fun x hx => (hcovK x hx).1) hndK (by omega) hinv_new
      (fun hn1 hn2 heq => hinv_inj hn1 hn2 heq) ?_
    intro hmem_in; rw [List.mem_map] at hmem_in; obtain ⟨x, hx, hxe⟩ := hmem_in
    have hxo := (hcovK x hx).2
    rw [hxe, List.mem_map] at hxo; obtain ⟨y, hy, hye⟩ := hxo
    have hnd_take : ((olits.take (i + 1)).map (· / 2)).Nodup :=
      List.Pairwise.sublist (List.Sublist.map _ (List.take_sublist _ _)) hol_nd
    rw [htake_succ, List.map_append, List.map_singleton, List.nodup_append] at hnd_take
    exact hnd_take.2.2 _ (List.mem_map_of_mem hy) _ (List.mem_singleton.mpr rfl) hye
  · rw [hkept', List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨h1, h2⟩ := hcovK x hx
      refine ⟨h1, ?_⟩
      rw [htake_succ, List.map_append]; exact List.mem_append_left _ h2
    · refine ⟨by omega, ?_⟩
      rw [hinv_new, htake_succ, List.map_append, List.map_singleton]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · rw [htake_succ, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · rcases hsubK l hl with hin | hunit
      · rw [hkept', List.map_append]; exact Or.inl (List.mem_append_left _ hin)
      · exact Or.inr hunit
    · left; rw [hkept', List.map_append, List.map_singleton]
      exact List.mem_append_right _ (List.mem_singleton.mpr hum_new.symm)
private structure InnerReasonInv (old_cv src : Nat) (hdr : BitVec 32)
    (olits : List Nat) (vals : List (BitVec 8)) (lvl rsns_orig : List (BitVec 32))
    (i new_sz : Nat) (keptU : List Nat) (forced_v other_old : BitVec 32) : Prop where
  kept_sub : ∀ nq ∈ keptU, nq ∈ olits.take i
  kept_pos : ∀ nq ∈ keptU, ¬ ((lvl[nq / 2]?.getD 0#32).toNat = 0 ∧ vals[nq]?.getD 0#8 = 0xFF#8)
  fv_none : forced_v = 0xFFFFFFFF#32 →
    ∀ l ∈ olits.take i, ∀ v < old_cv, ∀ s < 2, l = 2 * v + s →
      vals[l]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
      (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src → False
  oo_pre : (hdr &&& 0x200000#32) ≠ 0#32 → 1 ≤ new_sz → forced_v = 0xFFFFFFFF#32 →
    other_old ≠ 0xFFFFFFFF#32 ∧ other_old.toNat ∈ keptU
  fv_some : forced_v ≠ 0xFFFFFFFF#32 →
    ∃ s < 2, forced_v.toNat < old_cv ∧
      vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
      0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
      (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src ∧
      (2 * forced_v.toNat + s) ∈ keptU ∧
      (∀ nq ∈ keptU, nq = 2 * forced_v.toNat + s ∨
        (0 < (lvl[nq / 2]?.getD 0#32).toNat ∧ nq ≠ 2 * forced_v.toNat + s)) ∧
      (2 ≤ new_sz →
        other_old ≠ 0xFFFFFFFF#32 ∧ other_old.toNat ∈ keptU ∧
        other_old.toNat ≠ 2 * forced_v.toNat + s)
private theorem arena_inner_sat_no_reason {old_cv src alen : Nat}
    {inv : List (BitVec 32)} {ar_orig : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns_orig ws1 : List (BitVec 32)} {new_sz : Nat} {keptU : List Nat}
    {forced_v other_old : BitVec 32} {lit : Nat}
    (hpre_r : CompactReasonPre old_cv alen ar_orig vals lvl rsns_orig ws1)
    (hal_lt : alen < 2 ^ 31) (hsrc_lt : src < alen) (hlit_mem : lit ∈ arenaClauseLits ar_orig src)
    (hfail : ((lvl[lit / 2]?.getD 0#32).toNat = 0 ∧ vals[lit]?.getD 0#8 = 1#8) ∨
      ((ws1[lit / 2]?.getD 0xFFFFFFFF#32) = 0xFFFFFFFF#32 ∧
        ¬ ((lvl[lit / 2]?.getD 0#32).toNat = 0 ∧ vals[lit]?.getD 0#8 = 0xFF#8))) :
    ArenaInnerReasonPost old_cv src inv ar_orig vals lvl rsns_orig true
      new_sz keptU forced_v other_old := by
  refine ⟨fun v hv s hs hv1 hl0 hrs => False.elim ?_, fun hf => Bool.noConfusion hf⟩
  obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrs (Nat.lt_trans hsrc_lt hal_lt)
  obtain ⟨_, hws_v, _, _, _, hp_mem, hq_all, _⟩ := hpre_r v hv s hs hv1 hl0 hrs_ne hrs_bit
  rw [hrs] at hp_mem hq_all
  rcases hfail with ⟨hl0_lit, hv1_lit⟩ | ⟨hws_lit, hnskip⟩
  · by_cases heq : lit = 2 * v + s
    · subst heq; simp [show (2 * v + s) / 2 = v by omega] at hl0_lit; omega
    · have hff := (hq_all lit hlit_mem heq).1
      rw [hv1_lit] at hff; cases hff
  · by_cases heq : lit = 2 * v + s
    · subst heq; simp [show (2 * v + s) / 2 = v by omega] at hws_lit; exact hws_v hws_lit
    · obtain ⟨hq_val, hq_lvl⟩ := hq_all lit hlit_mem heq
      rcases hq_lvl with h0 | ⟨hws_ne, _⟩
      · exact hnskip ⟨h0, hq_val⟩
      · exact hws_ne hws_lit
private theorem arena_inner_reason_skip {old_cv src : Nat} {hdr : BitVec 32}
    {olits : List Nat} {vals : List (BitVec 8)} {lvl rsns_orig : List (BitVec 32)}
    {i new_sz : Nat} {keptU : List Nat} {forced_v other_old lit : BitVec 32}
    (hinv : InnerReasonInv old_cv src hdr olits vals lvl rsns_orig i new_sz keptU forced_v
      other_old)
    (htake_succ : olits.take (i + 1) = olits.take i ++ [lit.toNat])
    (_hlvl0 : (lvl[lit.toNat / 2]?.getD 0#32).toNat = 0)
    (hvalff : vals[lit.toNat]?.getD 0#8 = 0xFF#8) :
    InnerReasonInv old_cv src hdr olits vals lvl rsns_orig (i + 1) new_sz keptU
      forced_v other_old := by
  refine ⟨fun nq hnq => ?_, hinv.kept_pos, fun hfn l hl v hv s hs heq hv1 hl0 hrs => ?_,
    hinv.oo_pre, hinv.fv_some⟩
  · rw [htake_succ]; exact List.mem_append_left _ (hinv.kept_sub nq hnq)
  · rw [htake_succ, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact hinv.fv_none hfn l hl v hv s hs heq hv1 hl0 hrs
    · rw [hvalff] at hv1; cases hv1
private theorem arena_inner_reason_keep {old_cv src alen : Nat} {hdr : BitVec 32}
    {olits : List Nat} {ar_orig : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns_orig ws1 : List (BitVec 32)} {i new_sz : Nat} {keptU : List Nat}
    {forced_v other_old lit fv' oo' : BitVec 32}
    (hinv : InnerReasonInv old_cv src hdr olits vals lvl rsns_orig i new_sz keptU forced_v
      other_old)
    (hpre_r : CompactReasonPre old_cv alen ar_orig vals lvl rsns_orig ws1)
    (hal_lt : alen < 2 ^ 31) (hsrc_lt : src < alen) (hcv_lt : old_cv < 2 ^ 30)
    (hol_eq : olits = arenaClauseLits ar_orig src) (hhdr_eq : hdr = ar_orig[src]?.getD 0#32)
    (hol_nd : (olits.map (· / 2)).Nodup)
    (htake_succ : olits.take (i + 1) = olits.take i ++ [lit.toNat])
    (hlit_lt : lit.toNat < 2 * old_cv)
    (hnot_skip : ¬ ((lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧ vals[lit.toNat]?.getD 0#8 = 0xFF#8))
    (hbranch : (fv', oo') =
      if (hdr &&& 0x200000#32) = 0#32 then (forced_v, other_old)
      else if vals[lit.toNat]?.getD 0#8 = 1#8 ∧
          0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
          (rsns_orig[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src
      then (lit >>> (1 : Nat), other_old) else (forced_v, lit)) :
    InnerReasonInv old_cv src hdr olits vals lvl rsns_orig (i + 1) (new_sz + 1)
      (keptU ++ [lit.toNat]) fv' oo' := by
  have hkept_sub' : ∀ nq ∈ keptU ++ [lit.toNat], nq ∈ olits.take (i + 1) := by
    intro nq hnq; rw [htake_succ]; rw [List.mem_append, List.mem_singleton] at hnq ⊢
    rcases hnq with hnq | rfl
    · exact Or.inl (hinv.kept_sub nq hnq)
    · exact Or.inr rfl
  have hkept_pos' : ∀ nq ∈ keptU ++ [lit.toNat],
      ¬ ((lvl[nq / 2]?.getD 0#32).toNat = 0 ∧ vals[nq]?.getD 0#8 = 0xFF#8) := by
    intro nq hnq; rw [List.mem_append, List.mem_singleton] at hnq
    rcases hnq with hnq | rfl
    · exact hinv.kept_pos nq hnq
    · exact hnot_skip
  have hlit_ne_ff : lit ≠ 0xFFFFFFFF#32 :=
    bv32_ne_ff_of_lt hlit_lt (Nat.le_of_lt (by have := hcv_lt; omega))
  have hlit_lt_prev : ∀ nq ∈ keptU, nq / 2 ≠ lit.toNat / 2 := by
    intro nq hnq heq
    have hm1 := hinv.kept_sub nq hnq
    have hnd_take : ((olits.take (i + 1)).map (· / 2)).Nodup :=
      List.Pairwise.sublist (List.Sublist.map _ (List.take_sublist _ _)) hol_nd
    rw [htake_succ, List.map_append, List.map_singleton, List.nodup_append] at hnd_take
    exact hnd_take.2.2 _ (List.mem_map_of_mem hm1) _ (List.mem_singleton.mpr rfl) heq
  split at hbranch
  · rename_i hhdr0
    obtain ⟨hfv_eq, hoo_eq⟩ := Prod.mk.inj hbranch
    rw [hfv_eq, hoo_eq]
    refine ⟨hkept_sub', hkept_pos', fun hfn l hl v hv s hs heq hv1 hl0 hrs => ?_,
      fun hnz => absurd hhdr0 hnz, fun hne => ?_⟩
    · rw [htake_succ, List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | rfl
      · exact hinv.fv_none hfn l hl v hv s hs heq hv1 hl0 hrs
      · obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrs (Nat.lt_trans hsrc_lt hal_lt)
        obtain ⟨_, _, _, _, hbit_hdr, _⟩ := hpre_r v hv s hs (by rwa [← heq]) hl0 hrs_ne hrs_bit
        rw [hrs] at hbit_hdr; exact hbit_hdr (by unfold arenaHdr; rw [← hhdr_eq]; exact hhdr0)
    · obtain ⟨_, _, hf_lt, hvf, hlf, hrsf, _⟩ := hinv.fv_some hne
      obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrsf (Nat.lt_trans hsrc_lt hal_lt)
      obtain ⟨_, _, _, _, hbit_hdr, _⟩ := hpre_r forced_v.toNat hf_lt _ ‹_› hvf hlf hrs_ne hrs_bit
      rw [hrsf] at hbit_hdr
      exact absurd (by unfold arenaHdr; rw [← hhdr_eq]; exact hhdr0) hbit_hdr
  · rename_i hhdr_nz
    split at hbranch
    · rename_i hhit0
      have hhit : (hdr &&& 0x200000#32) ≠ 0#32 ∧ vals[lit.toNat]?.getD 0#8 = 1#8 ∧
          0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
          (rsns_orig[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src :=
        ⟨hhdr_nz, hhit0⟩
      obtain ⟨hfv_eq, hoo_eq⟩ := Prod.mk.inj hbranch
      rw [hfv_eq, hoo_eq]
      have hfv_not_already : forced_v = 0xFFFFFFFF#32 := Classical.byContradiction fun hne => by
        obtain ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, hmem_f, _⟩ := hinv.fv_some hne
        obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrsf (Nat.lt_trans hsrc_lt hal_lt)
        obtain ⟨_, _, _, _, _, _, hq_all, _⟩ :=
          hpre_r forced_v.toNat hf_lt sf hsf hvf hlf hrs_ne hrs_bit
        rw [hrsf, ← hol_eq] at hq_all
        have hlit_ol : lit.toNat ∈ olits := by
          have hmem_t : lit.toNat ∈ olits.take (i + 1) := by rw [htake_succ]; simp
          exact List.mem_of_mem_take hmem_t
        have hne_q : lit.toNat ≠ 2 * forced_v.toNat + sf :=
          fun heq => hlit_lt_prev (2 * forced_v.toNat + sf) hmem_f (congrArg (· / 2) heq.symm)
        have hff := (hq_all lit.toNat hlit_ol hne_q).1
        rw [hhit.2.1] at hff; cases hff
      have hshr_nat : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := bv32_shr1_toNat lit
      have hlit_div_lt : lit.toNat / 2 < old_cv := Nat.div_lt_of_lt_mul hlit_lt
      have hshr_ne : (lit >>> (1 : Nat)) ≠ 0xFFFFFFFF#32 :=
        bv32_ne_ff_of_lt (hshr_nat ▸ hlit_div_lt) (Nat.le_trans (Nat.le_of_lt hcv_lt) (by decide))
      obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hhit.2.2.2 (Nat.lt_trans hsrc_lt hal_lt)
      have hmod_lt : lit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
      have h2m : 2 * (lit.toNat / 2) + lit.toNat % 2 = lit.toNat := Nat.div_add_mod lit.toNat 2
      obtain ⟨_, _, _, _, _, _, hq_all, _⟩ := hpre_r (lit.toNat / 2) hlit_div_lt (lit.toNat % 2)
        hmod_lt (by rw [h2m]; exact hhit.2.1) hhit.2.2.1 hrs_ne hrs_bit
      rw [hhit.2.2.2, ← hol_eq] at hq_all
      refine ⟨hkept_sub', hkept_pos', fun h => absurd h hshr_ne, fun _ _ h => absurd h hshr_ne,
        fun _ => ?_⟩
      refine ⟨lit.toNat % 2, hmod_lt, hlit_div_lt, by rw [hshr_nat, h2m]; exact hhit.2.1,
        by rw [hshr_nat]; exact hhit.2.2.1, by rw [hshr_nat]; exact hhit.2.2.2,
        by rw [hshr_nat, h2m]; simp, fun nq hnq => ?_, fun h2 => ?_⟩
      · rw [List.mem_append, List.mem_singleton] at hnq
        rcases hnq with hnq | rfl
        · have hnq_ne : nq ≠ lit.toNat :=
            fun heq => hlit_lt_prev nq hnq (congrArg (· / 2) heq)
          have hnq_ol : nq ∈ olits := List.mem_of_mem_take (hinv.kept_sub nq hnq)
          have hff := (hq_all nq hnq_ol (h2m.symm ▸ hnq_ne)).1
          have hpos_nq : 0 < (lvl[nq / 2]?.getD 0#32).toNat :=
            Classical.byContradiction fun hz =>
              (hinv.kept_pos nq hnq) ⟨Nat.eq_zero_of_not_pos hz, hff⟩
          right; rw [hshr_nat, h2m]; exact ⟨hpos_nq, hnq_ne⟩
        · left; rw [hshr_nat, h2m]
      · obtain ⟨ho_ne, ho_mem⟩ := hinv.oo_pre hhit.1 (Nat.le_of_succ_le_succ h2) hfv_not_already
        have ho_ne_l : other_old.toNat ≠ lit.toNat :=
          fun heq => hlit_lt_prev other_old.toNat ho_mem (congrArg (· / 2) heq)
        refine ⟨ho_ne, List.mem_append_left _ ho_mem, ?_⟩
        rw [hshr_nat, h2m]; exact ho_ne_l
    · rename_i hnhit
      obtain ⟨hfv_eq, hoo_eq⟩ := Prod.mk.inj hbranch
      rw [hfv_eq, hoo_eq]
      refine ⟨hkept_sub', hkept_pos', fun hfn l hl v hv s hs heq hv1 hl0 hrs => ?_,
        fun _ _ _ => ⟨hlit_ne_ff, by simp⟩, fun hne => ?_⟩
      · rw [htake_succ, List.mem_append, List.mem_singleton] at hl
        rcases hl with hl | rfl
        · exact hinv.fv_none hfn l hl v hv s hs heq hv1 hl0 hrs
        · obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrs (Nat.lt_trans hsrc_lt hal_lt)
          obtain ⟨_, _, _, _, hbit_hdr, _⟩ := hpre_r v hv s hs (by rwa [← heq]) hl0 hrs_ne hrs_bit
          rw [hrs] at hbit_hdr
          have hv_eq : lit.toNat / 2 = v := div2_eq_of_eq hs heq
          exact hnhit ⟨hv1, by rwa [hv_eq], by rwa [hv_eq]⟩
      · obtain ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, hmem_f, hrest_f, _⟩ := hinv.fv_some hne
        obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrsf (Nat.lt_trans hsrc_lt hal_lt)
        obtain ⟨_, _, _, _, _, _, hq_all, _⟩ :=
          hpre_r forced_v.toNat hf_lt sf hsf hvf hlf hrs_ne hrs_bit
        rw [hrsf, ← hol_eq] at hq_all
        have hlit_ol : lit.toNat ∈ olits := by
          have hmem_t : lit.toNat ∈ olits.take (i + 1) := by rw [htake_succ]; simp
          exact List.mem_of_mem_take hmem_t
        have hlit_ne_f : lit.toNat ≠ 2 * forced_v.toNat + sf :=
          fun heq => hlit_lt_prev (2 * forced_v.toNat + sf) hmem_f (congrArg (· / 2) heq.symm)
        have hff := (hq_all lit.toNat hlit_ol hlit_ne_f).1
        have hpos_lit : 0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat :=
          Classical.byContradiction fun hz => hnot_skip ⟨Nat.eq_zero_of_not_pos hz, hff⟩
        refine ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, List.mem_append_left _ hmem_f, fun nq hnq => ?_,
          fun _ => ⟨hlit_ne_ff, by simp, hlit_ne_f⟩⟩
        rw [List.mem_append, List.mem_singleton] at hnq
        rcases hnq with hnq | rfl
        · exact hrest_f nq hnq
        · exact Or.inr ⟨hpos_lit, hlit_ne_f⟩
private theorem arena_inner_reason_exit {old_cv src alen : Nat} {hdr : BitVec 32}
    {inv : List (BitVec 32)} {ar_orig : List (BitVec 32)} {olits : List Nat}
    {vals : List (BitVec 8)} {lvl rsns_orig ws1 : List (BitVec 32)} {F_cur : List (List Nat)}
    {old_sz new_sz : Nat} {keptU : List Nat} {forced_v other_old : BitVec 32}
    (hinv : InnerReasonInv old_cv src hdr olits vals lvl rsns_orig old_sz new_sz keptU
      forced_v other_old)
    (hpre_r : CompactReasonPre old_cv alen ar_orig vals lvl rsns_orig ws1)
    (hal_lt : alen < 2 ^ 31) (hsrc_lt : src < alen) (hol_eq : olits = arenaClauseLits ar_orig src)
    (hol_len : olits.length = old_sz) (hol_nd : (olits.map (· / 2)).Nodup)
    (hlen_kept : keptU.length = new_sz)
    (hsubK : ∀ l ∈ olits, l ∈ keptU ∨
      (l < 2 * old_cv ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))) :
    ArenaInnerReasonPost old_cv src inv ar_orig vals lvl rsns_orig false new_sz keptU
      forced_v other_old := by
  have htake_all : olits.take old_sz = olits := by rw [← hol_len]; exact List.take_length
  have htwo_pos : ∀ {v s}, v < old_cv → s < 2 → vals[2 * v + s]?.getD 0#8 = 1#8 →
      0 < (lvl[v]?.getD 0#32).toNat → (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src →
      2 ≤ new_sz ∧ forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat := by
    intro v s hv hs hv1 hl0 hrs
    obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrs (Nat.lt_trans hsrc_lt hal_lt)
    obtain ⟨_, _, _, _, _, hp_mem, hq_all, hcnt⟩ := hpre_r v hv s hs hv1 hl0 hrs_ne hrs_bit
    rw [hrs, ← hol_eq] at hp_mem hq_all hcnt
    have hfn_ne : forced_v ≠ 0xFFFFFFFF#32 := fun hff =>
      hinv.fv_none hff (2 * v + s) (by rwa [htake_all]) v hv s hs rfl hv1 hl0 hrs
    obtain ⟨sf, hsf, _, hvf, _, _, hmem_f, _⟩ := hinv.fv_some hfn_ne
    have hf_in_ol : 2 * forced_v.toNat + sf ∈ olits := by
      have := hinv.kept_sub _ hmem_f; rwa [htake_all] at this
    have hv_eq : v = forced_v.toNat := Classical.byContradiction fun hne => by
      have hp_ne : 2 * forced_v.toNat + sf ≠ 2 * v + s := by omega
      have hff := (hq_all _ hf_in_ol hp_ne).1
      rw [hvf] at hff; cases hff
    have hnd_ol : olits.Nodup := by
      have go : ∀ l : List Nat, (l.map (· / 2)).Nodup → l.Nodup := fun l hl => by
        induction l with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
          rw [List.map_cons, List.nodup_cons] at hl
          exact List.nodup_cons.mpr ⟨fun hx => hl.1 (List.mem_map_of_mem hx), ih hl.2⟩
      exact go olits hol_nd
    let pfilt := olits.filter (fun q => decide (0 < (lvl[q / 2]?.getD 0#32).toNat))
    have hpfilt_nd : pfilt.Nodup := hnd_ol.filter _
    have hpfilt_len : 2 ≤ pfilt.length := by
      have hcf : ∀ (p : Nat → Bool) (l : List Nat), l.countP p = (l.filter p).length :=
        fun p l => by
          induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.countP_cons, List.filter_cons]; cases p x <;> simp [ih]
      dsimp only [pfilt]; rw [← hcf]; exact hcnt
    have h2_kept : 2 ≤ keptU.length := by
      match hp_eq : pfilt with
      | [] => simp at hpfilt_len
      | [_] => simp at hpfilt_len
      | a :: b :: t =>
        rw [List.nodup_cons] at hpfilt_nd
        have ha_filt : a ∈ pfilt := hp_eq ▸ List.mem_cons_self
        have ha_ol : a ∈ olits := (List.mem_filter.mp ha_filt).1
        have ha_pos : 0 < (lvl[a / 2]?.getD 0#32).toNat :=
          of_decide_eq_true (List.mem_filter.mp ha_filt).2
        have hb_filt : b ∈ pfilt := hp_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self
        have hb_ol : b ∈ olits := (List.mem_filter.mp hb_filt).1
        have hb_pos : 0 < (lvl[b / 2]?.getD 0#32).toNat :=
          of_decide_eq_true (List.mem_filter.mp hb_filt).2
        have ha_k : a ∈ keptU := by
          rcases hsubK a ha_ol with h | ⟨_, hz, _⟩
          · exact h
          · omega
        have hb_k : b ∈ keptU := by
          rcases hsubK b hb_ol with h | ⟨_, hz, _⟩
          · exact h
          · omega
        have hab : a ≠ b := fun h => hpfilt_nd.1 (h ▸ List.mem_cons_self)
        cases keptU with
        | nil => cases ha_k
        | cons x xs =>
          cases xs with
          | nil =>
            simp at ha_k hb_k
            exact absurd (ha_k.trans hb_k.symm) hab
          | cons _ _ => simp
    exact ⟨hlen_kept ▸ h2_kept, hfn_ne, hv_eq⟩
  refine ⟨fun v hv s hs hv1 hl0 hrs => ⟨rfl, htwo_pos hv hs hv1 hl0 hrs⟩, fun _ hfn => ?_⟩
  obtain ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, hmem_f, hrest_f, hoo_f⟩ := hinv.fv_some hfn
  refine ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, fun h2 => ?_, hmem_f, fun nq hnq => ?_⟩
  · obtain ⟨ho_ne, ho_mem, ho_nep⟩ := hoo_f (by omega)
    have ho_ol : other_old.toNat ∈ olits := by
      have := hinv.kept_sub _ ho_mem; rwa [htake_all] at this
    have ho_pos : 0 < (lvl[other_old.toNat / 2]?.getD 0#32).toNat := by
      rcases hrest_f _ ho_mem with heq | ⟨hp, _⟩
      · exact absurd heq ho_nep
      · exact hp
    exact ⟨ho_ne, hol_eq ▸ ho_ol, ho_nep, ho_pos, ho_mem, hmem_f⟩
  · have hnq_ol : nq ∈ olits := by have := hinv.kept_sub nq hnq; rwa [htake_all] at this
    exact ⟨hol_eq ▸ hnq_ol, hrest_f nq hnq⟩
/-! ## 7. Pure-C0 Single-`sym` Stepping Layer for `arenaInnerExpr` -/
private theorem arena_inner_kept_rsn_raw_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rsnsP src : BitVec 64} {hdr forced_v other_old lit ld_8 : BitVec 32}
    {ld_7 : BitVec 8} {rsnsL : List (BitVec 32)} {R_rsn : Mem 64 → Prop} {mI : Mem 64}
    {Js : Cont [i32, i32]} (hlit_rsns : lit.toNat / 2 < rsnsL.length)
    (hmI : (array (t := i32) rsnsP rsnsL ⋆ R_rsn) mI)
    (hJs : ∀ fv' oo' : BitVec 32,
      (fv', oo') =
        (if (hdr &&& 0x200000#32) = 0#32 then (forced_v, other_old)
         else if (0#32).slt (ld_7.signExtend 32) = true ∧
             0 < ld_8.toNat ∧
             (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).setWidth 64 = src
         then (lit >>> (1 : Nat), other_old) else (forced_v, lit)) →
      Js (fv', oo', ()) mI) :
    wp Γ Q X
      (arenaInnerKeptRsnSub rsnsP src hdr forced_v other_old lit ld_7 ld_8 (Js, ())) mI := by
  have hlit_s1_eq : ((lit >>> (1 : Nat)).setWidth 64).toNat = lit.toNat / 2 := by
    rw [bv32_sw64_toNat, bv32_shr1_toNat]
  have hlit_s1_m4 : ((lit >>> (1 : Nat)).setWidth 64 * 4#64).toNat / 4 < rsnsL.length := by
    rw [Common.bv64_mul4_div4 (by have := lit.isLt; omega)]; omega
  have hrs_get : rsnsL[lit.toNat / 2]'hlit_rsns = rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32 := by
    rw [List.getElem?_eq_getElem hlit_rsns, Option.getD_some]
  unfold arenaInnerKeptRsnSub; sym =>
    fsteps_nogrp
    · ftactic =>
        have hhdr_nz : (hdr &&& 0x200000#32) ≠ 0#32 := hc
        have hhdr_f : ((hdr &&& 0x200000#32) = 0#32) = False := eq_false hhdr_nz
      fjoin_same (fun (fv', oo', ()) =>
        (fv', oo') =
          if (hdr &&& 0x200000#32) = 0#32 then (forced_v, other_old)
          else if (0#32).slt (ld_7.signExtend 32) = true ∧
              0 < ld_8.toNat ∧
              (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).setWidth 64 = src
          then (lit >>> (1 : Nat), other_old) else (forced_v, lit))
      · ftactic =>
          rename_i _ heq; exact heq
      · fsteps_nogrp
        · ftactic =>
            rename_i hsgt hpos_hc
            have hpos : 0 < ld_8.toNat := hpos_hc
            rw [hrs_get] at hc
            simp only [hhdr_f, hsgt, hpos, hc, and_self, ↓reduceIte]
        · ftactic =>
            rw [hrs_get] at hc
            simp only [hhdr_f, hc, and_false, ↓reduceIte]
        · ftactic =>
            have hnpos : ¬ 0 < ld_8.toNat := hc
            simp only [hhdr_f, hnpos, and_false, false_and, ↓reduceIte]
        · ftactic => simp only [hhdr_f, hc, Bool.false_eq_true, false_and, ↓reduceIte]
    · ftactic =>
        have hhdr0 : (hdr &&& 0x200000#32) = 0#32 := hc
        simp only [hhdr0, ↓reduceIte]
private theorem arena_inner_kept_store_raw_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arP dst : BitVec 64} {new_sz i lit ld_9 fv' oo' : BitVec 32}
    {arI : List (BitVec 32)} {R_ar : Mem 64 → Prop} {mI : Mem 64}
    {Js_3 : Cont [.bool, i32, i32, i32, i32]} (_hd_60 : dst.toNat + 3 + new_sz.toNat < 2 ^ 60)
    (hd_lt : dst.toNat + 3 + new_sz.toNat < arI.length)
    (hmI : (array (t := i32) arP arI ⋆ R_ar) mI)
    (hJs3 : ∀ mJ : Mem 64,
      (array (t := i32) arP
        (arI.set (dst.toNat + 3 + new_sz.toNat) ((ld_9 <<< (1 : Nat)) ||| (lit &&& 1#32))) ⋆
        R_ar) mJ →
      Js_3 (false, new_sz + 1#32, fv', oo', i, ()) mJ) :
    wp Γ Q X (arenaInnerKeptStoreSub arP dst new_sz i lit (Js_3, ()) ld_9 fv' oo') mI := by
  have hd_can_eq : dst.toNat + new_sz.toNat + 3 = dst.toNat + 3 + new_sz.toNat := by omega
  have hd_can_lt : dst.toNat + new_sz.toNat + 3 < arI.length := by omega
  unfold arenaInnerKeptStoreSub; sym =>
    fsteps
    ftactic =>
      rename_i pk pk_h _ hm'; subst pk_h
      rw [hd_can_eq] at hm'; exact hm'
private theorem arena_inner_kept_raw_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arP rsnsP src dst : BitVec 64} {hdr new_sz forced_v other_old i lit ld_8 ld_9 : BitVec 32}
    {ld_7 : BitVec 8} {arI rsnsL : List (BitVec 32)} {R_kept : Mem 64 → Prop} {mI : Mem 64}
    {Js_3 : Cont [.bool, i32, i32, i32, i32]} (hd_60 : dst.toNat + 3 + new_sz.toNat < 2 ^ 60)
    (hd_lt : dst.toNat + 3 + new_sz.toNat < arI.length) (hlit_rsns : lit.toNat / 2 < rsnsL.length)
    (hmI : (array (t := i32) arP arI ⋆ array (t := i32) rsnsP rsnsL ⋆ R_kept) mI)
    (hJs3 : ∀ (fv' oo' : BitVec 32) (mJ : Mem 64),
      (fv', oo') =
        (if (hdr &&& 0x200000#32) = 0#32 then (forced_v, other_old)
         else if (0#32).slt (ld_7.signExtend 32) = true ∧
             0 < ld_8.toNat ∧
             (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).setWidth 64 = src
         then (lit >>> (1 : Nat), other_old) else (forced_v, lit)) →
      (array (t := i32) arP
        (arI.set (dst.toNat + 3 + new_sz.toNat) ((ld_9 <<< (1 : Nat)) ||| (lit &&& 1#32))) ⋆
        array (t := i32) rsnsP rsnsL ⋆ R_kept) mJ →
      Js_3 (false, new_sz + 1#32, fv', oo', i, ()) mJ) :
    wp Γ Q X
      (arenaInnerKeptSub arP rsnsP src dst hdr new_sz forced_v other_old i lit
        (Js_3, ()) ld_7 ld_8 ld_9) mI := by
  unfold arenaInnerKeptSub; sym =>
    fjoin_same (fun (fv', oo', ()) =>
      (fv', oo') =
        if (hdr &&& 0x200000#32) = 0#32 then (forced_v, other_old)
        else if (0#32).slt (ld_7.signExtend 32) = true ∧
            0 < ld_8.toNat ∧
            (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).setWidth 64 = src
        then (lit >>> (1 : Nat), other_old) else (forced_v, lit))
    · ftactic =>
        rename_i _ hbr
        refine arena_inner_kept_store_raw_wp hd_60 hd_lt (ap_sep_2_assoc hmI) fun mJ hmJ => ?_
        exact hJs3 fv' oo' mJ hbr (ap_sep_2_unassoc hmJ)
    · ftactic =>
        rename_i Js_r hJs_r; exact arena_inner_kept_rsn_raw_wp hlit_rsns (ap_sep_2_swap hmI)
          fun fv' oo' hbr => hJs_r (fv', oo', ()) hbr
private theorem arena_inner_step_chk_raw_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Ji : Cont [.bool, i32, i32, i32, i32]} {Js_1 : Cont [i32, i32, i32, i32]}
    {Js_3 : Cont [.bool, i32, i32, i32, i32]} {arP rsnsP mapP src dst : BitVec 64}
    {hdr new_sz forced_v other_old i lit lv : BitVec 32} {v8 : BitVec 8}
    {arI rsnsL ws1 : List (BitVec 32)} {R_chk : Mem 64 → Prop} {mI : Mem 64}
    (hd_60 : dst.toNat + 3 + new_sz.toNat < 2 ^ 60)
    (hd_lt : dst.toNat + 3 + new_sz.toNat < arI.length)
    (hlit_rsns : lit.toNat / 2 < rsnsL.length) (hlit_ws1 : lit.toNat / 2 < ws1.length)
    (hmI : (array (t := i32) arP arI ⋆ array (t := i32) rsnsP rsnsL ⋆
      array (t := i32) mapP ws1 ⋆ R_chk) mI)
    (hJs3 : ∀ (xs : Tup Val [.bool, i32, i32, i32, i32]) (mJ : Mem 64),
      Js_1 (xs.2.1, xs.2.2.1, xs.2.2.2.1, xs.2.2.2.2.1 + 1#32, ()) mJ → Js_3 xs mJ)
    (hSat0 : (lv = 0#32 ∧ (0#32).slt (v8.signExtend 32) = true) →
      Ji (true, new_sz, forced_v, other_old, i, ()) mI)
    (hSkip0 : (lv = 0#32 ∧ (v8.signExtend 32).slt 0#32 = true) →
      Js_1 (new_sz, forced_v, other_old, i + 1#32, ()) mI)
    (hUnmap : (¬ (lv = 0#32 ∧ (0#32).slt (v8.signExtend 32) = true) ∧
      ¬ (lv = 0#32 ∧ (v8.signExtend 32).slt 0#32 = true) ∧
      ws1[lit.toNat / 2]'hlit_ws1 = 0xFFFFFFFF#32) →
      Ji (true, new_sz, forced_v, other_old, i, ()) mI)
    (hKept : ¬ (lv = 0#32 ∧ (0#32).slt (v8.signExtend 32) = true) →
      ¬ (lv = 0#32 ∧ (v8.signExtend 32).slt 0#32 = true) →
      ws1[lit.toNat / 2]'hlit_ws1 ≠ 0xFFFFFFFF#32 →
      ∀ (fv' oo' : BitVec 32) (mJ : Mem 64),
        (fv', oo') =
          (if (hdr &&& 0x200000#32) = 0#32 then (forced_v, other_old)
           else if (0#32).slt (v8.signExtend 32) = true ∧ 0 < lv.toNat ∧
               (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).setWidth 64 = src
           then (lit >>> (1 : Nat), other_old) else (forced_v, lit)) →
        (array (t := i32) arP
          (arI.set (dst.toNat + 3 + new_sz.toNat)
            (((ws1[lit.toNat / 2]'hlit_ws1) <<< (1 : Nat)) ||| (lit &&& 1#32))) ⋆
          array (t := i32) rsnsP rsnsL ⋆ array (t := i32) mapP ws1 ⋆ R_chk) mJ →
        Js_1 (new_sz + 1#32, fv', oo', i + 1#32, ()) mJ) :
    wp Γ Q X (arenaInnerStepChkSub arP rsnsP mapP src dst hdr (Ji, ()) (Js_1, ())
      new_sz forced_v other_old i lit (Js_3, ()) v8 lv) mI := by
  unfold arenaInnerStepChkSub; sym =>
    fjoin0_same (¬ (lv = 0#32 ∧ (0#32).slt (v8.signExtend 32) = true))
    · ftactic => rename_i _ hnsat0
      fjoin0_same (¬ (lv = 0#32 ∧ (v8.signExtend 32).slt 0#32 = true))
      · ftactic => rename_i _ hnskip
        fsteps_nogrp
        · ftactic => exact hUnmap ⟨hnsat0, hnskip, hc⟩
        · ftactic =>
            refine arena_inner_kept_raw_wp hd_60 hd_lt hlit_rsns (ap_sep_3_to_2 hmI)
              fun fv' oo' mJ hbr hmJ => ?_
            exact hJs3 _ mJ (hKept hnsat0 hnskip hc fv' oo' mJ hbr (ap_sep_2_to_3 hmJ))
      · fsteps_nogrp
        · ftactic => rename_i hl_hc; exact hSkip0 ⟨hl_hc, hc⟩
        · ftactic => intro ⟨_, h2⟩; rw [h2] at hc; cases hc
        · ftactic => exact fun ⟨h1, _⟩ => hc h1
    · fsteps_nogrp
      · ftactic => rename_i hl_hc; exact hSat0 ⟨hl_hc, hc⟩
      · ftactic => intro ⟨_, h2⟩; rw [h2] at hc; cases hc
      · ftactic => exact fun ⟨h1, _⟩ => hc h1
private theorem arena_inner_step_loads_raw_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Ji : Cont [.bool, i32, i32, i32, i32]} {Js_1 : Cont [i32, i32, i32, i32]}
    {arP valsP lvlP rsnsP mapP nlits src dst : BitVec 64}
    {hdr new_sz forced_v other_old i : BitVec 32}
    {arI lvl : List (BitVec 32)} {vals : List (BitVec 8)} {R_ld : Mem 64 → Prop} {mI : Mem 64}
    (hsi_lt : src.toNat + 3 + i.toNat < arI.length)
    (hlit_nl : (arI[src.toNat + 3 + i.toNat]'hsi_lt).toNat < nlits.toNat)
    (hlit_vals : (arI[src.toNat + 3 + i.toNat]'hsi_lt).toNat < vals.length)
    (hlit_lvl : (arI[src.toNat + 3 + i.toNat]'hsi_lt).toNat / 2 < lvl.length)
    (hmI : (array (t := i32) arP arI ⋆ array (t := i8) valsP vals ⋆
      array (t := i32) lvlP lvl ⋆ R_ld) mI)
    (hChk : ∀ (Js_3 : Cont [.bool, i32, i32, i32, i32]),
      (∀ (xs : Tup Val [.bool, i32, i32, i32, i32]) (mJ : Mem 64),
        Js_1 (xs.2.1, xs.2.2.1, xs.2.2.2.1, xs.2.2.2.2.1 + 1#32, ()) mJ → Js_3 xs mJ) →
      wp Γ Q X (arenaInnerStepChkSub arP rsnsP mapP src dst hdr (Ji, ()) (Js_1, ())
        new_sz forced_v other_old i (arI[src.toNat + 3 + i.toNat]'hsi_lt) (Js_3, ())
        (vals[(arI[src.toNat + 3 + i.toNat]'hsi_lt).toNat]'hlit_vals)
        (lvl[(arI[src.toNat + 3 + i.toNat]'hsi_lt).toNat / 2]'hlit_lvl)) mI) :
    wp Γ Q X (arenaInnerStepSub arP valsP lvlP rsnsP mapP nlits src dst hdr (Ji, ()) (Js_1, ())
      new_sz forced_v other_old i) mI := by
  have hsi_can_eq : src.toNat + i.toNat + 3 = src.toNat + 3 + i.toNat := by omega
  have hsi_can_lt : src.toNat + i.toNat + 3 < arI.length := by omega
  have hlit_can : arI[src.toNat + i.toNat + 3]'hsi_can_lt = arI[src.toNat + 3 + i.toNat]'hsi_lt :=
    list_getElem_congr arI _ hsi_lt hsi_can_eq
  have hlit_nl_c : (arI[src.toNat + i.toNat + 3]'hsi_can_lt).toNat < nlits.toNat := by
    rw [hlit_can]; exact hlit_nl
  have hlit_vals_c : (arI[src.toNat + i.toNat + 3]'hsi_can_lt).toNat < vals.length := by
    rw [hlit_can]; exact hlit_vals
  have hlit_lvl_c : (arI[src.toNat + i.toNat + 3]'hsi_can_lt).toNat / 2 < lvl.length := by
    rw [hlit_can]; exact hlit_lvl
  have hval_c : vals[(arI[src.toNat + i.toNat + 3]'hsi_can_lt).toNat]'hlit_vals_c =
      vals[(arI[src.toNat + 3 + i.toNat]'hsi_lt).toNat]'hlit_vals :=
    list_getElem_congr vals _ hlit_vals (congrArg BitVec.toNat hlit_can)
  have hlvl_c : lvl[(arI[src.toNat + i.toNat + 3]'hsi_can_lt).toNat / 2]'hlit_lvl_c =
      lvl[(arI[src.toNat + 3 + i.toNat]'hsi_lt).toNat / 2]'hlit_lvl :=
    list_getElem_congr lvl _ hlit_lvl (by rw [hlit_can])
  unfold arenaInnerStepSub; sym =>
    fsteps_nogrp
    fjoin (fun (_b, nsz', fv', oo', ii', ()) mJ =>
      Js_1 (nsz', fv', oo', ii' + 1#32, ()) mJ)
    · fsteps_nogrp
    · ftactic => rename_i Js_3 hJs3
      fsteps_nogrp
      ftactic =>
        change wp Γ Q X (arenaInnerStepChkSub arP rsnsP mapP src dst hdr (Ji, ()) (Js_1, ())
          new_sz forced_v other_old i (arI[src.toNat + i.toNat + 3]'hsi_can_lt) (Js_3, ())
          (vals[(arI[src.toNat + i.toNat + 3]'hsi_can_lt).toNat]'hlit_vals_c)
          (lvl[(arI[src.toNat + i.toNat + 3]'hsi_can_lt).toNat / 2]'hlit_lvl_c)) mI
        rw [hval_c, hlvl_c, hlit_can]; exact hChk Js_3 fun xs mJ hJ => hJs3 xs mJ hJ
private theorem arena_inner_loop_raw_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Inv : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → Mem 64 → Prop}
    {Ji : Cont [.bool, i32, i32, i32, i32]} {arP valsP lvlP rsnsP mapP nlits src dst : BitVec 64}
    {old_sz hdr : BitVec 32} {mL : Mem 64} (hInit : Inv 0#32 0xFFFFFFFF#32 0xFFFFFFFF#32 0#32 mL)
    (hStep : ∀ (Js_1 : Cont [i32, i32, i32, i32]) (new_sz forced_v other_old i : BitVec 32)
        (mI : Mem 64),
      Inv new_sz forced_v other_old i mI →
      i.toNat < old_sz.toNat →
      (∀ (xs : Tup Val [i32, i32, i32, i32]) (mJ : Mem 64),
        old_sz.toNat - xs.2.2.2.1.toNat < old_sz.toNat - i.toNat →
        Inv xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 mJ →
        Js_1 xs mJ) →
      wp Γ Q X (arenaInnerStepSub arP valsP lvlP rsnsP mapP nlits src dst hdr (Ji, ()) (Js_1, ())
        new_sz forced_v other_old i) mI)
    (hExit : ∀ (new_sz forced_v other_old i : BitVec 32) (mI : Mem 64),
      (Inv new_sz forced_v other_old i mI ∧ ¬ i.toNat < old_sz.toNat) →
      Ji (false, new_sz, forced_v, other_old, i, ()) mI) :
    wp Γ Q X (arenaInnerSub arP valsP lvlP rsnsP mapP nlits src dst hdr old_sz (Ji, ())) mL := by
  unfold arenaInnerSub; sym =>
    floop_inv
      (inv := fun (new_sz, forced_v, other_old, i, ()) mI =>
        Inv new_sz forced_v other_old i mI)
      (μ := fun (_, _, _, i, ()) => old_sz.toNat - i.toNat)
    · fjump
      ftactic => exact hInit
    · ftactic => rename_i Ji' mI hInv hLoopI
      fstep; fstep
      · ftactic => exact hStep Ji' _ _ _ _ mI hInv hc hLoopI
      · fsteps
        ftactic => exact ⟨hInv, hc⟩
/-! ## 8. Domain Invariant Proofs for `arenaInnerExpr` (`0` `sym =>`!) -/
private def ArenaInnerInv (F_cur : List (List Nat)) (ncv arena_cap arena_len : Nat)
    (arP valsP lvlP rsnsP mapP old_cv src dst : BitVec 64)
    (inv lvl rsns_orig rsnsL ws1 arL : List (BitVec 32))
    (vals : List (BitVec 8)) (R_hdr : Mem 64 → Prop) (old_sz hdr : BitVec 32) (olits : List Nat)
    (new_sz forced_v other_old i : BitVec 32) (mI : Mem 64) : Prop :=
  i.toNat ≤ old_sz.toNat ∧ new_sz.toNat ≤ i.toNat ∧
  ∃ arI : List (BitVec 32), arI.length = arena_cap ∧
    (∀ k, (k < dst.toNat ∨ dst.toNat + 3 + new_sz.toNat ≤ k) →
      k < arena_len → arI[k]? = arL[k]?) ∧
    (let kept := ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat
     (∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
     (kept.map (· / 2)).Nodup ∧ (∀ x ∈ kept, x / 2 < ncv ∧
       (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take i.toNat).map (· / 2)) ∧
     (∀ l ∈ olits.take i.toNat, l ∈ kept.map (compactUnmapLit inv) ∨
       (l < 2 * old_cv.toNat ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
         (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))) ∧
     InnerReasonInv old_cv.toNat src.toNat hdr olits vals lvl rsns_orig i.toNat
       new_sz.toNat (kept.map (compactUnmapLit inv)) forced_v other_old) ∧
    (array (t := i32) arP arI ⋆ array (t := i8) valsP vals ⋆
      array (t := i32) lvlP lvl ⋆ array (t := i32) rsnsP rsnsL ⋆
      array (t := i32) mapP ws1 ⋆ R_hdr) mI
private theorem drop_take_set_self {α : Type} {xs : List α} {off n : Nat} (v : α)
    (h : off + n < xs.length) :
    ((xs.set (off + n) v).drop off).take (n + 1) = (xs.drop off).take n ++ [v] := by
  have hpre : ((xs.set (off + n) v).drop off).take n = (xs.drop off).take n := by
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.length_take, List.length_drop, List.length_set] at hj
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem (by simp; omega),
      ← List.getElem?_eq_getElem (by omega : off + j < xs.length),
      List.getElem?_set_ne (by omega)]
  rw [drop_take_succ (xs := xs.set (off + n) v) (off := off) (n := n) (by simp; omega), hpre,
    List.getElem_set_self]
private theorem lit_arr_bds {max_vars old_cv vals_len lvl_len rsns_len ws1_len l : Nat}
    (hcv_le : old_cv ≤ max_vars) (hvals_len : vals_len = 2 * max_vars)
    (hlvl_len : lvl_len = max_vars) (hrsns_len : rsns_len = max_vars)
    (hws1_len : ws1_len = 2 * max_vars) (hl : l < 2 * old_cv) :
    l < vals_len ∧ l / 2 < lvl_len ∧ l / 2 < rsns_len ∧ l / 2 < ws1_len := by omega
private theorem arena_inner_step_bds
    {arena_cap arena_len src dst : Nat} {old_sz new_sz i : BitVec 32} {arI_len : Nat}
    (hcap_lt : arena_cap < 2 * dimacsBound) (hal_le : arena_len ≤ arena_cap)
    (harI_len : arI_len = arena_cap) (hd_le : dst ≤ src)
    (hfit_src : src + 3 + old_sz.toNat ≤ arena_len)
    (hi_lt : i.toNat < old_sz.toNat) (hns_le : new_sz.toNat ≤ i.toNat) :
    arena_len < 2 ^ 31 ∧ src < arena_len ∧ src + 3 + i.toNat < 2 ^ 60 ∧
    dst + 3 + new_sz.toNat < 2 ^ 60 ∧ src + 3 + i.toNat < arI_len ∧
    dst + 3 + new_sz.toNat < arI_len ∧ dst + 3 + new_sz.toNat ≤ src + 3 + i.toNat ∧
    src + 3 + i.toNat < arena_len ∧ src + 3 ≤ src + 3 + i.toNat ∧
    src + 3 + i.toNat < src + 3 + old_sz.toNat ∧
    (i + 1#32).toNat = i.toNat + 1 ∧ (i + 1#32).toNat ≤ old_sz.toNat ∧
    new_sz.toNat ≤ (i + 1#32).toNat := by
  have hcap31 : arena_cap < 2 ^ 31 := Nat.lt_trans hcap_lt (by unfold dimacsBound; decide)
  have hal31 : arena_len < 2 ^ 31 := Nat.lt_of_le_of_lt hal_le hcap31
  have hsi_ub : src + 3 + i.toNat < src + 3 + old_sz.toNat := Nat.add_lt_add_left hi_lt _
  have hsi_al : src + 3 + i.toNat < arena_len := Nat.lt_of_lt_of_le hsi_ub hfit_src
  have hsi_cap : src + 3 + i.toNat < arena_cap := Nat.lt_of_lt_of_le hsi_al hal_le
  have hsi_60 : src + 3 + i.toNat < 2 ^ 60 := Nat.lt_trans hsi_cap (Nat.lt_trans hcap31 (by decide))
  have hd_si : dst + 3 + new_sz.toNat ≤ src + 3 + i.toNat :=
    Nat.add_le_add (Nat.add_le_add_right hd_le 3) hns_le
  have hi1 : (i + 1#32).toNat = i.toNat + 1 :=
    bv32_add1_toNat (Nat.lt_of_le_of_lt hi_lt old_sz.isLt)
  have hsrc_le : src ≤ src + 3 + i.toNat :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  exact ⟨hal31, Nat.lt_of_le_of_lt hsrc_le hsi_al,
    hsi_60, Nat.lt_of_le_of_lt hd_si hsi_60, harI_len.symm ▸ hsi_cap,
    harI_len.symm ▸ Nat.lt_of_le_of_lt hd_si hsi_cap, hd_si, hsi_al,
    Nat.le_add_right _ _, hsi_ub, hi1, hi1.symm ▸ hi_lt,
    hi1.symm ▸ Nat.le_trans hns_le (Nat.le_add_right _ 1)⟩
private theorem arena_inner_kept_bds
    {ncv max_vars arena_cap arena_len old_cv src dst arI_len : Nat}
    {old_sz new_sz i lit : BitVec 32}
    (hmax_lt : max_vars < 2 * dimacsBound) (hcap_lt : arena_cap < 2 * dimacsBound)
    (hcv_le : old_cv ≤ max_vars) (hal_le : arena_len ≤ arena_cap)
    (harI_len : arI_len = arena_cap) (_hncv_le : ncv ≤ old_cv)
    (hd_le : dst ≤ src) (hfit_src : src + 3 + old_sz.toNat ≤ arena_len)
    (hi_lt : i.toNat < old_sz.toNat) (hns_le : new_sz.toNat ≤ i.toNat)
    (hlit_lt : lit.toNat < 2 * old_cv) :
    arena_len < 2 ^ 31 ∧ src < arena_len ∧ old_cv < 2 ^ 30 ∧
    dst + 3 + new_sz.toNat < arI_len ∧ (i + 1#32).toNat = i.toNat + 1 ∧
    (new_sz + 1#32).toNat = new_sz.toNat + 1 ∧ lit.toNat / 2 < old_cv ∧
    lit.toNat / 2 < 2 ^ 32 ∧ (i + 1#32).toNat ≤ old_sz.toNat ∧
    (new_sz + 1#32).toNat ≤ (i + 1#32).toNat := by
  have hcap31 : arena_cap < 2 ^ 31 := Nat.lt_trans hcap_lt (by unfold dimacsBound; decide)
  have hal31 : arena_len < 2 ^ 31 := Nat.lt_of_le_of_lt hal_le hcap31
  have hcv30 : old_cv < 2 ^ 30 :=
    Nat.lt_of_le_of_lt hcv_le (Nat.lt_trans hmax_lt (by unfold dimacsBound; decide))
  have hsi_al : src + 3 + i.toNat < arena_len :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) hfit_src
  have hd_si : dst + 3 + new_sz.toNat ≤ src + 3 + i.toNat :=
    Nat.add_le_add (Nat.add_le_add_right hd_le 3) hns_le
  have hi1 : (i + 1#32).toNat = i.toNat + 1 :=
    bv32_add1_toNat (Nat.lt_of_le_of_lt hi_lt old_sz.isLt)
  have hns1 : (new_sz + 1#32).toNat = new_sz.toNat + 1 :=
    bv32_add1_toNat
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right hns_le 1) (Nat.lt_of_le_of_lt hi_lt old_sz.isLt))
  have hdiv_cv : lit.toNat / 2 < old_cv := Nat.div_lt_of_lt_mul hlit_lt
  have hsrc_le : src ≤ src + 3 + i.toNat :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  exact ⟨hal31, Nat.lt_of_le_of_lt hsrc_le hsi_al,
    hcv30, harI_len.symm ▸ Nat.lt_of_le_of_lt hd_si (Nat.lt_of_lt_of_le hsi_al hal_le),
    hi1, hns1, hdiv_cv, Nat.lt_trans hdiv_cv (Nat.lt_trans hcv30 (by decide)),
    hi1.symm ▸ hi_lt, hi1 ▸ hns1 ▸ Nat.add_le_add_right hns_le 1⟩
private theorem lnew_pack_bds {lnew nv ncv p : Nat} (hp : p < 2) (hpack : lnew = 2 * nv + p)
    (hnv : nv < ncv) : lnew / 2 = nv ∧ lnew < 2 * ncv := by omega
private theorem ne_of_lt_or_gt {k d nsz : Nat} (hk : k < d ∨ d + 3 + (nsz + 1) ≤ k) :
    d + 3 + nsz ≠ k := by omega
private theorem arena_inner_kept_facts {F_cur : List (List Nat)}
    {ncv max_vars arena_cap arena_len : Nat} {old_cv src dst : BitVec 64}
    {inv lvl rsns_orig rsnsL ws1 arL ar_orig arI : List (BitVec 32)} {vals : List (BitVec 8)}
    {old_sz hdr new_sz forced_v other_old i lit fv' oo' : BitVec 32} {olits : List Nat}
    (hmax_lt : max_vars < 2 * dimacsBound) (hcap_lt : arena_cap < 2 * dimacsBound)
    (hcv_le : old_cv.toNat ≤ max_vars) (hal_le : arena_len ≤ arena_cap)
    (harI_len : arI.length = arena_cap) (hbij : CompactBijOk old_cv.toNat ncv vals ws1 inv)
    (hdom_l : vals[lit.toNat]?.getD 0#8 = 0#8 ∨ vals[lit.toNat]?.getD 0#8 = 1#8 ∨
      vals[lit.toNat]?.getD 0#8 = 0xFF#8)
    (hd_le : dst.toNat ≤ src.toNat) (hfit_src : src.toNat + 3 + old_sz.toNat ≤ arena_len)
    (hol_eq : olits = arenaClauseLits ar_orig src.toNat)
    (hhdr_eq : hdr = ar_orig[src.toNat]?.getD 0#32) (hol_nd : (olits.map (· / 2)).Nodup)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL dst.toNat)
    (hpre_r : CompactReasonPre old_cv.toNat arena_len ar_orig vals lvl rsns_orig ws1)
    (hr_invL : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arL vals lvl rsns_orig rsnsL ws1)
    (hi_lt : i.toNat < old_sz.toNat) (hns_le : new_sz.toNat ≤ i.toNat)
    (hlit_lt_cv : lit.toNat < 2 * old_cv.toNat)
    (htake_succ : olits.take (i.toNat + 1) = olits.take i.toNat ++ [lit.toNat])
    (hpresI : ∀ k, (k < dst.toNat ∨ dst.toNat + 3 + new_sz.toNat ≤ k) →
      k < arena_len → arI[k]? = arL[k]?)
    (hsatI :
      let kept := ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat
      (∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
      (kept.map (· / 2)).Nodup ∧
      (∀ x ∈ kept, x / 2 < ncv ∧
        (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take i.toNat).map (· / 2)) ∧
      (∀ l ∈ olits.take i.toNat, l ∈ kept.map (compactUnmapLit inv) ∨
        (l < 2 * old_cv.toNat ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))) ∧
      InnerReasonInv old_cv.toNat src.toNat hdr olits vals lvl rsns_orig i.toNat
        new_sz.toNat (kept.map (compactUnmapLit inv)) forced_v other_old)
    (hlit_ws1 : lit.toNat / 2 < ws1.length)
    (hnskip : ¬ ((lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧ vals[lit.toNat]?.getD 0#8 = 0xFF#8))
    (hws_ne : ws1[lit.toNat / 2]'hlit_ws1 ≠ 0xFFFFFFFF#32)
    (hbr : (fv', oo') =
      if (hdr &&& 0x200000#32) = 0#32 then (forced_v, other_old)
      else if (0#32).slt ((vals[lit.toNat]?.getD 0#8).signExtend 32) = true ∧
          0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
          (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).setWidth 64 = src
      then (lit >>> (1 : Nat), other_old) else (forced_v, lit)) :
    let arI' := arI.set (dst.toNat + 3 + new_sz.toNat)
      (((ws1[lit.toNat / 2]'hlit_ws1) <<< (1 : Nat)) ||| (lit &&& 1#32))
    (i + 1#32).toNat ≤ old_sz.toNat ∧ (new_sz + 1#32).toNat ≤ (i + 1#32).toNat ∧
    arI'.length = arena_cap ∧
    (∀ k, (k < dst.toNat ∨ dst.toNat + 3 + (new_sz + 1#32).toNat ≤ k) →
      k < arena_len → arI'[k]? = arL[k]?) ∧
    (let kept := ((arI'.drop (dst.toNat + 3)).take (new_sz + 1#32).toNat).map BitVec.toNat
     (∀ j < (new_sz + 1#32).toNat, (arI'[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
     (kept.map (· / 2)).Nodup ∧ (∀ x ∈ kept, x / 2 < ncv ∧
       (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take (i + 1#32).toNat).map (· / 2)) ∧
     (∀ l ∈ olits.take (i + 1#32).toNat, l ∈ kept.map (compactUnmapLit inv) ∨
       (l < 2 * old_cv.toNat ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
         (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))) ∧
     InnerReasonInv old_cv.toNat src.toNat hdr olits vals lvl rsns_orig (i + 1#32).toNat
       (new_sz + 1#32).toNat (kept.map (compactUnmapLit inv)) fv' oo') := by
  obtain ⟨hal_lt, hsrc_lt, hcv_lt, hd_lt, hi1_val, hns1_eq, hlit_div_cv,
    hlit_div_32, hi1_le, hns1_le⟩ :=
    arena_inner_kept_bds hmax_lt hcap_lt hcv_le hal_le harI_len hbij.ncv_le
      hd_le hfit_src hi_lt hns_le hlit_lt_cv
  have hmap_ne : ws1[lit.toNat / 2]? ≠ some 0xFFFFFFFF#32 := by
    rw [List.getElem?_eq_getElem hlit_ws1]; exact fun h => hws_ne (Option.some.inj h)
  rcases hbij.map_ok (lit.toNat / 2) hlit_div_cv with hff | ⟨nv, hnv, _, hm_l, hi_l⟩
  · exact absurd hff hmap_ne
  · obtain ⟨hjl, hndK, hcovK, hsubK, hri⟩ := hsatI
    have hws_nv : ws1[lit.toNat / 2]'hlit_ws1 = BitVec.ofNat 32 nv := by
      rw [List.getElem?_eq_getElem hlit_ws1] at hm_l; exact Option.some.inj hm_l
    have hpack := bv32_lit_pack (Nat.lt_trans (Nat.lt_of_lt_of_le hnv hbij.ncv_le) hcv_lt) lit
    let lnew : BitVec 32 := (BitVec.ofNat 32 nv <<< 1#32) ||| (lit &&& 1#32)
    have hlnew_eq : ((ws1[lit.toNat / 2]'hlit_ws1) <<< (1 : Nat)) ||| (lit &&& 1#32) = lnew := by
      rw [hws_nv]; rfl
    let arI' := arI.set (dst.toNat + 3 + new_sz.toNat) lnew
    let keptU := (((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
      (compactUnmapLit inv)
    have hbr_dom : (fv', oo') =
        if (hdr &&& 0x200000#32) = 0#32 then (forced_v, other_old)
        else if vals[lit.toNat]?.getD 0#8 = 1#8 ∧
            0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
            (rsns_orig[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat
        then (lit >>> (1 : Nat), other_old) else (forced_v, lit) := by
      rw [hbr]
      by_cases hhdr0 : (hdr &&& 0x200000#32) = 0#32
      · simp only [hhdr0, ↓reduceIte]
      · simp only [hhdr0, ↓reduceIte]
        have h1 : ((0#32).slt ((vals[lit.toNat]?.getD 0#8).signExtend 32) = true)
            ↔ vals[lit.toNat]?.getD 0#8 = 1#8 := bv8_sext32_sgt0_iff hdom_l
        have hrs_iff : vals[lit.toNat]?.getD 0#8 = 1#8 →
            0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat →
            (((rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).setWidth 64 = src) ↔
              (rsns_orig[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat) :=
          fun hv1 hl1 => by
            have hiff0 := compactArenaReasonsInv_rsns_eq_src hr_invL hpreL hsrc_lt hal_lt
              hd_le (v := lit.toNat / 2) (s := lit.toNat % 2) hlit_div_cv
              (Nat.mod_lt _ (by decide))
              (by rw [Nat.div_add_mod]; exact hv1) hl1
            refine ⟨fun heq64 => hiff0.mp ?_, fun horig => ?_⟩
            · have h64 := congrArg BitVec.toNat heq64; rw [bv32_sw64_toNat] at h64; exact h64
            · apply BitVec.eq_of_toNat_eq; rw [bv32_sw64_toNat]; exact hiff0.mpr horig
        have hcond_eq :
            ((0#32).slt ((vals[lit.toNat]?.getD 0#8).signExtend 32) = true ∧
              0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
              (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).setWidth 64 = src) ↔
            (vals[lit.toNat]?.getD 0#8 = 1#8 ∧
              0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
              (rsns_orig[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat) :=
          ⟨fun ⟨ha, hb, hc'⟩ => ⟨h1.mp ha, hb, (hrs_iff (h1.mp ha) hb).mp hc'⟩,
           fun ⟨ha, hb, hc'⟩ => ⟨h1.mpr ha, hb, (hrs_iff ha hb).mpr hc'⟩⟩
        simp only [hcond_eq]
    have hri' := arena_inner_reason_keep hri hpre_r hal_lt hsrc_lt hcv_lt hol_eq
      hhdr_eq hol_nd htake_succ hlit_lt_cv hnskip hbr_dom
    obtain ⟨hlnew_div, hlnew_2ncv⟩ := lnew_pack_bds (Nat.mod_lt lit.toNat (by decide)) hpack hnv
    have hlit_div_val : (BitVec.ofNat 32 (lit.toNat / 2)).toNat = lit.toNat / 2 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlit_div_32]
    have hinv_new : (inv[lnew.toNat / 2]?.getD 0#32).toNat = lit.toNat / 2 := by
      rw [hlnew_div, hi_l, Option.getD_some, hlit_div_val]
    have hum_new : compactUnmapLit inv lnew.toNat = lit.toNat := by
      have h1 := compactUnmapLit_pair (inv := inv) (nv := nv) (ov := lit.toNat / 2)
        (p := lit.toNat % 2) (by rw [hi_l, Option.getD_some, hlit_div_val])
        (Nat.mod_lt _ (by decide))
      rw [hpack, h1, Nat.div_add_mod]
    have hkept_eq' :
        ((((arI'.drop (dst.toNat + 3)).take (new_sz.toNat + 1)).map BitVec.toNat).map
          (compactUnmapLit inv)) = keptU ++ [lit.toNat] := by
      simp [arI', keptU, drop_take_set_self lnew hd_lt, hum_new]
    have hpost := arena_inner_post_step hd_lt rfl hol_nd htake_succ hjl hndK hcovK hsubK
      hlnew_2ncv hinv_new hum_new
      (fun h1 h2 heq => compactBijOk_inv_inj hbij h1 h2 heq)
    dsimp only; rw [hlnew_eq]
    refine ⟨hi1_le, hns1_le, List.length_set.trans harI_len, fun k hk hk_al => ?_, ?_⟩
    · rw [hns1_eq] at hk
      rw [List.getElem?_set_ne (ne_of_lt_or_gt hk)]
      exact hpresI k (hk.elim Or.inl fun h2 => Or.inr (Nat.le_of_succ_le h2)) hk_al
    · rw [hns1_eq, hi1_val]
      refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2, ?_⟩
      rw [hkept_eq']; exact hri'
private theorem arena_inner_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Ji : Cont [.bool, i32, i32, i32, i32]} {Js_1 : Cont [i32, i32, i32, i32]}
    {F_cur : List (List Nat)} {ncv max_vars arena_cap arena_len : Nat}
    {arP valsP lvlP rsnsP mapP old_cv nlits src dst : BitVec 64}
    {inv lvl rsns_orig rsnsL ws1 arL ar_orig arI : List (BitVec 32)}
    {vals : List (BitVec 8)} {R_hdr : Mem 64 → Prop}
    {old_sz hdr new_sz forced_v other_old i : BitVec 32} {olits : List Nat} {mI : Mem 64}
    (hmax_lt : max_vars < 2 * dimacsBound) (hcap_lt : arena_cap < 2 * dimacsBound)
    (hcv_le : old_cv.toNat ≤ max_vars) (hal_le : arena_len ≤ arena_cap)
    (harI_len : arI.length = arena_cap) (hvals_len : vals.length = 2 * max_vars)
    (hlvl_len : lvl.length = max_vars) (hrsns_len : rsnsL.length = max_vars)
    (hws1_len : ws1.length = 2 * max_vars) (hnlits : nlits.toNat = 2 * old_cv.toNat)
    (hbij : CompactBijOk old_cv.toNat ncv vals ws1 inv)
    (hdom : ∀ l < 2 * old_cv.toNat,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (hfent : ∀ l < 2 * old_cv.toNat, (lvl[l / 2]?.getD 0#32).toNat = 0 →
      vals[l]?.getD 0#8 = 0xFF#8 → (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    (hd_le : dst.toNat ≤ src.toNat) (hfit_src : src.toNat + 3 + old_sz.toNat ≤ arena_len)
    (hol_eq : olits = arenaClauseLits ar_orig src.toNat)
    (hhdr_eq : hdr = ar_orig[src.toNat]?.getD 0#32)
    (hol_mem : ∀ j < old_sz.toNat, olits[j]? = (ar_orig[src.toNat + 3 + j]?).map BitVec.toNat)
    (hol_lt : ∀ l ∈ olits, l < 2 * old_cv.toNat) (hol_nd : (olits.map (· / 2)).Nodup)
    (har_tail_inner : ∀ j, src.toNat + 3 ≤ j → j < src.toNat + 3 + old_sz.toNat →
      arL[j]? = ar_orig[j]?)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL dst.toNat)
    (hpre_r : CompactReasonPre old_cv.toNat arena_len ar_orig vals lvl rsns_orig ws1)
    (hr_invL : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arL vals lvl rsns_orig rsnsL ws1)
    (hi_lt : i.toNat < old_sz.toNat) (hns_le : new_sz.toNat ≤ i.toNat)
    (hpresI : ∀ k, (k < dst.toNat ∨ dst.toNat + 3 + new_sz.toNat ≤ k) →
      k < arena_len → arI[k]? = arL[k]?)
    (hsatI :
      let kept := ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat
      (∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
      (kept.map (· / 2)).Nodup ∧
      (∀ x ∈ kept, x / 2 < ncv ∧
        (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take i.toNat).map (· / 2)) ∧
      (∀ l ∈ olits.take i.toNat, l ∈ kept.map (compactUnmapLit inv) ∨
        (l < 2 * old_cv.toNat ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))) ∧
      InnerReasonInv old_cv.toNat src.toNat hdr olits vals lvl rsns_orig i.toNat
        new_sz.toNat (kept.map (compactUnmapLit inv)) forced_v other_old)
    (hmI : (array (t := i32) arP arI ⋆ array (t := i8) valsP vals ⋆
      array (t := i32) lvlP lvl ⋆ array (t := i32) rsnsP rsnsL ⋆
      array (t := i32) mapP ws1 ⋆ R_hdr) mI)
    (hJi : ∀ (xs : Tup Val [.bool, i32, i32, i32, i32]) (mJ : Mem 64),
      (xs.2.1.toNat ≤ old_sz.toNat ∧
        ∃ arJ : List (BitVec 32), arJ.length = arena_cap ∧
          (∀ k, (k < dst.toNat ∨ dst.toNat + 3 + xs.2.1.toNat ≤ k) →
            k < arena_len → arJ[k]? = arL[k]?) ∧
          (xs.1 = false →
            let kept := ((arJ.drop (dst.toNat + 3)).take xs.2.1.toNat).map BitVec.toNat
            (∀ j < xs.2.1.toNat, (arJ[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
            (kept.map (· / 2)).Nodup ∧
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause (kept.map (compactUnmapLit inv)))) ∧
          ArenaInnerReasonPost old_cv.toNat src.toNat inv ar_orig vals lvl rsns_orig
            xs.1 xs.2.1.toNat
            ((((arJ.drop (dst.toNat + 3)).take xs.2.1.toNat).map BitVec.toNat).map
              (compactUnmapLit inv))
            xs.2.2.1 xs.2.2.2.1 ∧
          (array (t := i32) arP arJ ⋆ array (t := i8) valsP vals ⋆
            array (t := i32) lvlP lvl ⋆ array (t := i32) rsnsP rsnsL ⋆
            array (t := i32) mapP ws1 ⋆ R_hdr) mJ) →
      Ji xs mJ)
    (hLoopI : ∀ (xs : Tup Val [i32, i32, i32, i32]) (mJ : Mem 64),
      old_sz.toNat - xs.2.2.2.1.toNat < old_sz.toNat - i.toNat →
      ArenaInnerInv F_cur ncv arena_cap arena_len arP valsP lvlP rsnsP mapP old_cv src dst
        inv lvl rsns_orig rsnsL ws1 arL vals R_hdr old_sz hdr olits
        xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 mJ →
      Js_1 xs mJ) :
    wp Γ Q X
      (arenaInnerStepSub arP valsP lvlP rsnsP mapP nlits src dst hdr (Ji, ()) (Js_1, ())
        new_sz forced_v other_old i) mI := by
  obtain ⟨hal_lt, hsrc_lt, hsi_60, hd_60, hsi_lt, hd_lt, hd_le_si, hsi_al,
    hsi_lb, hsi_ub, hi1_val, hi1_le, hns_le_i1⟩ :=
    arena_inner_step_bds hcap_lt hal_le harI_len hd_le hfit_src hi_lt hns_le
  have hi_le : i.toNat ≤ old_sz.toNat := Nat.le_of_lt hi_lt
  have hsi_ar : arI[src.toNat + 3 + i.toNat]? = ar_orig[src.toNat + 3 + i.toNat]? :=
    (hpresI _ (Or.inr hd_le_si) hsi_al).trans (har_tail_inner _ hsi_lb hsi_ub)
  let lit := arI[src.toNat + 3 + i.toNat]'hsi_lt
  have hlit_eq_ol : olits[i.toNat]? = some lit.toNat := by
    have hm' := hol_mem i.toNat hi_lt
    rwa [← hsi_ar, List.getElem?_eq_getElem hsi_lt, Option.map_some] at hm'
  have hlit_mem : lit.toNat ∈ olits := List.mem_of_getElem? hlit_eq_ol
  have hlit_lt_cv : lit.toNat < 2 * old_cv.toNat := hol_lt lit.toNat hlit_mem
  have htake_succ : olits.take (i.toNat + 1) = olits.take i.toNat ++ [lit.toNat] := by
    rw [List.take_add_one, hlit_eq_ol, Option.toList_some]
  obtain ⟨hlit_vals, hlit_lvl, hlit_rsns, hlit_ws1⟩ :=
    lit_arr_bds hcv_le hvals_len hlvl_len hrsns_len hws1_len hlit_lt_cv
  have hdom_l := hdom lit.toNat hlit_lt_cv
  have hval_d : vals[lit.toNat]'hlit_vals = vals[lit.toNat]?.getD 0#8 :=
    (List.getElem?_eq_getElem hlit_vals ▸ rfl : Option.getD (some _) 0#8 = _)
  have hlvl_d : lvl[lit.toNat / 2]'hlit_lvl = lvl[lit.toNat / 2]?.getD 0#32 :=
    (List.getElem?_eq_getElem hlit_lvl ▸ rfl : Option.getD (some _) 0#32 = _)
  refine arena_inner_step_loads_raw_wp hsi_lt (by rw [hnlits]; exact hlit_lt_cv)
    hlit_vals hlit_lvl (ap_sep_inner5_to_3 hmI) fun _Js_3 hJs3 =>
      arena_inner_step_chk_raw_wp hd_60 hd_lt hlit_rsns hlit_ws1 (ap_sep_inner5_to_chk hmI) hJs3
    (fun ⟨hl_hc, hsgt⟩ => by
      have hl0 : (lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 := by rw [← hlvl_d, hl_hc]; rfl
      have hv1 : vals[lit.toNat]?.getD 0#8 = 1#8 :=
        (bv8_sext32_sgt0_iff hdom_l).mp (hval_d ▸ hsgt)
      exact hJi (true, new_sz, forced_v, other_old, i, ()) mI
        ⟨Nat.le_trans hns_le hi_le, arI, harI_len, hpresI,
         fun hf => Bool.noConfusion hf,
         arena_inner_sat_no_reason hpre_r hal_lt hsrc_lt (hol_eq ▸ hlit_mem) (Or.inl ⟨hl0, hv1⟩),
         hmI⟩)
    (fun ⟨hl_hc, hslt⟩ => by
      have hl0 : (lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 := by rw [← hlvl_d, hl_hc]; rfl
      have hff : vals[lit.toNat]?.getD 0#8 = 0xFF#8 :=
        (bv8_sext32_slt0_iff hdom_l).mp (hval_d ▸ hslt)
      have hent_neg := hfent lit.toNat hlit_lt_cv hl0 hff
      obtain ⟨hjl, hndK, hcovK, hsubK, hri⟩ := hsatI
      refine hLoopI (new_sz, forced_v, other_old, i + 1#32, ()) mI
        (by dsimp only; rw [hi1_val]; exact sub_lt_sub_of_lt (Nat.lt_succ_self _) hi_lt)
        ⟨hi1_le, hns_le_i1, arI, harI_len, hpresI, ?_, hmI⟩
      dsimp only; rw [hi1_val, htake_succ]
      refine ⟨hjl, hndK, fun x hx => ?_, fun l hl => ?_,
        arena_inner_reason_skip hri htake_succ hl0 hff⟩
      · obtain ⟨h1, h2⟩ := hcovK x hx
        rw [List.map_append]; exact ⟨h1, List.mem_append_left _ h2⟩
      · rw [List.mem_append, List.mem_singleton] at hl
        rcases hl with hl | rfl
        · exact hsubK l hl
        · exact Or.inr ⟨hlit_lt_cv, hl0, hent_neg⟩)
    (fun ⟨_, hnskip0, hws_hc⟩ => by
      have hnskip : ¬ ((lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
          vals[lit.toNat]?.getD 0#8 = 0xFF#8) := fun ⟨hl0, hff⟩ =>
        hnskip0 ⟨BitVec.eq_of_toNat_eq (hlvl_d.symm ▸ hl0),
          hval_d.symm ▸ (bv8_sext32_slt0_iff hdom_l).mpr hff⟩
      have hws_get : ws1[lit.toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
        rw [List.getElem?_eq_getElem hlit_ws1, Option.getD_some]; exact hws_hc
      exact hJi (true, new_sz, forced_v, other_old, i, ()) mI
        ⟨Nat.le_trans hns_le hi_le, arI, harI_len, hpresI,
         fun hf => Bool.noConfusion hf,
         arena_inner_sat_no_reason hpre_r hal_lt hsrc_lt (hol_eq ▸ hlit_mem)
           (Or.inr ⟨hws_get, hnskip⟩),
         hmI⟩)
    (fun _ hnskip0 hws_ne fv' oo' mJ hbr hmJ => by
      have hmJ5 := ap_sep_chk_to_inner5 hmJ
      change (fv', oo') =
        (if (hdr &&& 0x200000#32) = 0#32 then (forced_v, other_old)
         else if (0#32).slt ((vals[lit.toNat]'hlit_vals).signExtend 32) = true ∧
             0 < (lvl[lit.toNat / 2]'hlit_lvl).toNat ∧
             (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).setWidth 64 = src
         then (lit >>> (1 : Nat), other_old) else (forced_v, lit)) at hbr
      change (array (t := i32) arP
          (arI.set (dst.toNat + 3 + new_sz.toNat)
            (((ws1[lit.toNat / 2]'hlit_ws1) <<< (1 : Nat)) ||| (lit &&& 1#32))) ⋆
          array (t := i8) valsP vals ⋆ array (t := i32) lvlP lvl ⋆
          array (t := i32) rsnsP rsnsL ⋆ array (t := i32) mapP ws1 ⋆ R_hdr) mJ at hmJ5
      rw [hval_d, hlvl_d] at hbr
      have hnskip : ¬ ((lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
          vals[lit.toNat]?.getD 0#8 = 0xFF#8) := fun ⟨hl0, hff⟩ =>
        hnskip0 ⟨BitVec.eq_of_toNat_eq (hlvl_d.symm ▸ hl0),
          hval_d.symm ▸ (bv8_sext32_slt0_iff hdom_l).mpr hff⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := arena_inner_kept_facts hmax_lt hcap_lt hcv_le hal_le
        harI_len hbij hdom_l hd_le hfit_src hol_eq hhdr_eq hol_nd hpreL hpre_r hr_invL
        hi_lt hns_le hlit_lt_cv htake_succ hpresI hsatI hlit_ws1 hnskip hws_ne hbr
      exact hLoopI (new_sz + 1#32, fv', oo', i + 1#32, ()) mJ
        (by dsimp only; rw [hi1_val]; exact sub_lt_sub_of_lt (Nat.lt_succ_self _) hi_lt)
        ⟨h1, h2, _, h3, h4, h5, hmJ5⟩)
private theorem arena_inner_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {Ji : Cont [.bool, i32, i32, i32, i32]} {F_cur : List (List Nat)}
    {ncv max_vars arena_cap arena_len : Nat}
    {arP valsP lvlP rsnsP mapP old_cv nlits src dst : BitVec 64}
    {inv lvl rsns_orig rsnsL ws1 arL ar_orig : List (BitVec 32)}
    {vals : List (BitVec 8)} {R_hdr : Mem 64 → Prop}
    {old_sz hdr : BitVec 32} {olits : List Nat} {mL : Mem 64}
    (hmax_lt : max_vars < 2 * dimacsBound) (hcap_lt : arena_cap < 2 * dimacsBound)
    (hcv_le : old_cv.toNat ≤ max_vars) (hal_le : arena_len ≤ arena_cap)
    (harL_len : arL.length = arena_cap) (hvals_len : vals.length = 2 * max_vars)
    (hlvl_len : lvl.length = max_vars) (hrsns_len : rsnsL.length = max_vars)
    (hws1_len : ws1.length = 2 * max_vars) (hnlits : nlits.toNat = 2 * old_cv.toNat)
    (hbij : CompactBijOk old_cv.toNat ncv vals ws1 inv)
    (hdom : ∀ l < 2 * old_cv.toNat,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (hfent : ∀ l < 2 * old_cv.toNat, (lvl[l / 2]?.getD 0#32).toNat = 0 →
      vals[l]?.getD 0#8 = 0xFF#8 → (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    (hd_le : dst.toNat ≤ src.toNat) (hfit_src : src.toNat + 3 + old_sz.toNat ≤ arena_len)
    (hol_eq : olits = arenaClauseLits ar_orig src.toNat)
    (hhdr_eq : hdr = ar_orig[src.toNat]?.getD 0#32) (hol_len : olits.length = old_sz.toNat)
    (hol_mem : ∀ j < old_sz.toNat, olits[j]? = (ar_orig[src.toNat + 3 + j]?).map BitVec.toNat)
    (hol_lt : ∀ l ∈ olits, l < 2 * old_cv.toNat) (hol_nd : (olits.map (· / 2)).Nodup)
    (hent_ol : (cnfOfClauses F_cur).EntailsClause (cnfClause olits))
    (har_tail_inner : ∀ j, src.toNat + 3 ≤ j → j < src.toNat + 3 + old_sz.toNat →
      arL[j]? = ar_orig[j]?)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL dst.toNat)
    (hpre_r : CompactReasonPre old_cv.toNat arena_len ar_orig vals lvl rsns_orig ws1)
    (hr_invL : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arL vals lvl rsns_orig rsnsL ws1)
    (hmL : (array (t := i32) arP arL ⋆ array (t := i8) valsP vals ⋆
      array (t := i32) lvlP lvl ⋆ array (t := i32) rsnsP rsnsL ⋆
      array (t := i32) mapP ws1 ⋆ R_hdr) mL)
    (hJi : ∀ (xs : Tup Val [.bool, i32, i32, i32, i32]) (mI : Mem 64),
      (xs.2.1.toNat ≤ old_sz.toNat ∧
        ∃ arI : List (BitVec 32), arI.length = arena_cap ∧
          (∀ k, (k < dst.toNat ∨ dst.toNat + 3 + xs.2.1.toNat ≤ k) →
            k < arena_len → arI[k]? = arL[k]?) ∧
          (xs.1 = false →
            let kept := ((arI.drop (dst.toNat + 3)).take xs.2.1.toNat).map BitVec.toNat
            (∀ j < xs.2.1.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
            (kept.map (· / 2)).Nodup ∧
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause (kept.map (compactUnmapLit inv)))) ∧
          ArenaInnerReasonPost old_cv.toNat src.toNat inv ar_orig vals lvl rsns_orig
            xs.1 xs.2.1.toNat
            ((((arI.drop (dst.toNat + 3)).take xs.2.1.toNat).map BitVec.toNat).map
              (compactUnmapLit inv))
            xs.2.2.1 xs.2.2.2.1 ∧
          (array (t := i32) arP arI ⋆ array (t := i8) valsP vals ⋆
            array (t := i32) lvlP lvl ⋆ array (t := i32) rsnsP rsnsL ⋆
            array (t := i32) mapP ws1 ⋆ R_hdr) mI) →
      Ji xs mI) :
    wp Γ Q X (arenaInnerSub arP valsP lvlP rsnsP mapP nlits src dst hdr old_sz (Ji, ())) mL := by
  have hac := hcap_lt; unfold dimacsBound at hac; have hal_lt : arena_len < 2 ^ 31 := by omega
  have hsrc_lt : src.toNat < arena_len := by omega
  refine arena_inner_loop_raw_wp
    (Inv := ArenaInnerInv F_cur ncv arena_cap arena_len arP valsP lvlP rsnsP mapP old_cv src dst
      inv lvl rsns_orig rsnsL ws1 arL vals R_hdr old_sz hdr olits)
    ⟨Nat.zero_le _, Nat.zero_le _, arL, harL_len, fun _ _ _ => rfl,
     ⟨fun j hj => absurd hj (Nat.not_lt_zero j), (by simp), (by simp), (by simp),
      ⟨(by simp), (by simp), (by simp),
       fun _ h1 => absurd h1 (by decide), fun h => absurd rfl h⟩⟩,
     hmL⟩
    (fun Js_1 _ _ _ _ mI ⟨_, hns_le, arI, harI_len, hpresI, hsatI, hmI⟩ hi_lt hLoopI =>
      arena_inner_step_wp hmax_lt hcap_lt hcv_le hal_le harI_len hvals_len hlvl_len hrsns_len
        hws1_len hnlits hbij hdom hfent hd_le hfit_src hol_eq hhdr_eq hol_mem hol_lt hol_nd
        har_tail_inner hpreL hpre_r hr_invL hi_lt hns_le hpresI hsatI hmI hJi hLoopI)
    (fun new_sz forced_v other_old i mI
        ⟨⟨hi_le, hns_le, arI, harI_len, hpresI, hsatI, hmI⟩, hni⟩ => by
      have hi_eq : i.toNat = old_sz.toNat := by omega
      obtain ⟨hjl, hndK, _, hsubK, hri⟩ := hsatI
      have htake_all : olits.take i.toNat = olits := by
        rw [hi_eq, ← hol_len]; exact List.take_length
      rw [htake_all] at hsubK; rw [hi_eq] at hri
      have hlen_kept :
          ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
            (compactUnmapLit inv)).length = new_sz.toNat := by
        simp only [List.length_map, List.length_take, List.length_drop]
        exact Nat.min_eq_left (by omega)
      refine hJi (false, new_sz, forced_v, other_old, i, ()) mI
        ⟨Nat.le_trans hns_le (Nat.le_of_eq hi_eq), arI, harI_len,
         hpresI, fun _ => ?_,
         arena_inner_reason_exit hri hpre_r hal_lt hsrc_lt hol_eq hol_len hol_nd hlen_kept hsubK,
         hmI⟩
      refine ⟨hjl, hndK, compactArena_entails_kept hent_ol fun l hl => ?_⟩
      rcases hsubK l hl with hin | ⟨_, _, hunit⟩
      · exact Or.inl hin
      · exact Or.inr hunit)

/-- Framed WP proof for literal remapping & satisfied/falsified filtering (`arenaInnerExpr`). -/
public theorem kissat_compact_arena_inner {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {Ji : Cont [.bool, i32, i32, i32, i32]} {F_cur : List (List Nat)} {ncv : Nat}
    {hp : BitVec 64} {h : FullHdr} {old_cv nlits src dst : BitVec 64}
    {inv lvl rsns_orig rsnsL ws1 wvecL wstkL ll wsL arL ar_orig : List (BitVec 32)}
    {vals : List (BitVec 8)} {wlL wuL nbL oomL : BitVec 64} {R : Mem 64 → Prop}
    {old_sz hdr : BitVec 32} {olits : List Nat} {mL : Mem 64}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound) (hcv_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (harL_len : arL.length = h.arena_cap.toNat) (_har0_len : ar_orig.length = h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat) (hlvl_len : lvl.length = h.max_vars.toNat)
    (hrsns_len : rsnsL.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat) (hnlits : nlits.toNat = 2 * old_cv.toNat)
    (hbij : CompactBijOk old_cv.toNat ncv vals ws1 inv)
    (hdom : ∀ l < 2 * old_cv.toNat,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (hfent : ∀ l < 2 * old_cv.toNat, (lvl[l / 2]?.getD 0#32).toNat = 0 →
      vals[l]?.getD 0#8 = 0xFF#8 → (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    (hd_le : dst.toNat ≤ src.toNat) (hfit_src : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hol_eq : olits = arenaClauseLits ar_orig src.toNat)
    (hhdr_eq : hdr = ar_orig[src.toNat]?.getD 0#32) (hol_len : olits.length = old_sz.toNat)
    (hol_mem : ∀ j < old_sz.toNat,
      olits[j]? = (ar_orig[src.toNat + 3 + j]?).map BitVec.toNat)
    (hol_lt : ∀ l ∈ olits, l < 2 * old_cv.toNat) (hol_nd : (olits.map (· / 2)).Nodup)
    (hent_ol : (cnfOfClauses F_cur).EntailsClause (cnfClause olits))
    (har_tail_inner : ∀ j, src.toNat + 3 ≤ j → j < src.toNat + 3 + old_sz.toNat →
      arL[j]? = ar_orig[j]?)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL dst.toNat)
    (hpre_r : CompactReasonPre old_cv.toNat h.arena_len.toNat ar_orig vals lvl rsns_orig ws1)
    (hr_invL : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arL vals lvl rsns_orig rsnsL ws1)
    (hmL : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      array (t := i32) h.arena arL ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsnsL ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
      array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.last_learned ll ⋆
      array (t := i32) h.wsort wsL ⋆ F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mL)
    (hJi : ∀ (xs : Tup Val [.bool, i32, i32, i32, i32]) (mI : Mem 64),
      (xs.2.1.toNat ≤ old_sz.toNat ∧
        ∃ arI : List (BitVec 32), arI.length = h.arena_cap.toNat ∧
          (∀ k, (k < dst.toNat ∨ dst.toNat + 3 + xs.2.1.toNat ≤ k) →
            k < h.arena_len.toNat → arI[k]? = arL[k]?) ∧
          (xs.1 = false →
            let kept := ((arI.drop (dst.toNat + 3)).take xs.2.1.toNat).map BitVec.toNat
            (∀ j < xs.2.1.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
            (kept.map (· / 2)).Nodup ∧
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause (kept.map (compactUnmapLit inv)))) ∧
          ArenaInnerReasonPost old_cv.toNat src.toNat inv ar_orig vals lvl rsns_orig
            xs.1 xs.2.1.toNat
            ((((arI.drop (dst.toNat + 3)).take xs.2.1.toNat).map BitVec.toNat).map
              (compactUnmapLit inv))
            xs.2.2.1 xs.2.2.2.1 ∧
          (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
            array (t := i32) h.arena arI ⋆ array (t := i8) h.values vals ⋆
            array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsnsL ⋆
            array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
            array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.last_learned ll ⋆
            array (t := i32) h.wsort wsL ⋆ F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI) →
      Ji xs mI) :
    wp Γ Q X
      (arenaInnerExpr Val Cont src dst nlits h.arena h.values h.level h.reason h.work_stk1
        old_sz hdr Ji) mL := by
  unfold arenaInnerExpr
  exact arena_inner_loop_wp hmax_lt hcap_lt hcv_le hal_le harL_len hvals_len hlvl_len hrsns_len
    hws1_len hnlits hbij hdom hfent hd_le hfit_src hol_eq hhdr_eq hol_len hol_mem hol_lt hol_nd
    hent_ol har_tail_inner hpreL hpre_r hr_invL (ap_sep_focus_inner5 hmL)
    fun xs mI ⟨hns, arI, harI, hpres, hsat, hreas, hmI⟩ =>
      hJi xs mI ⟨hns, arI, harI, hpres, hsat, hreas, ap_sep_unfocus_inner5 hmI⟩

end LeanQbe.T.Examples.Kissat.Proofs.Compact
