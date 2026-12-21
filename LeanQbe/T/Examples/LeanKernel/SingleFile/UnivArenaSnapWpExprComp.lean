/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Compound & Post-Order Branch WPs for `lk_expr_check_structural` (`UnivArenaSnapWpExprComp`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
`100%` `#assert_std3`) compiled-C0 FrameCalc WPs for:
1. `sfExpr_comp_wp`: all 6 compound `LkExpr` constructors (`app`, `lam`, `forallE`, `letE`, `mdata`,
   `proj` including big-`LkMpz` projection index check), stack growth (`c0_mheap_realloc`), and
   pushing `(cur, 1)` + 1/2/3 children `(ch, 0)`.
2. `sfExpr_post_wp`: post-order `post != 0` branch for all 6 compound `LkExpr` constructors.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprComp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpExprComp leaked arch imports: {arch.toList}"

private theorem hdr_fields_c (hdr : LeanObjHdr) :
    (hdr.toWord >>> (56 : Nat)).setWidth 32 = hdr.tag.setWidth 32 ∧
    ((hdr.toWord >>> (48 : Nat)) &&& 255#64).setWidth 32 = hdr.other.setWidth 32 ∧
    ((hdr.toWord >>> (32 : Nat)) &&& 65535#64) = hdr.csSz.setWidth 64 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := leanObjHdr_toWord_tag hdr
    have h2 : (hdr.toWord >>> (56 : Nat)) = (hdr.toWord >>> (56 : Nat)) &&& 255#64 := by
      apply BitVec.eq_of_toNat_eq
      have hlt : (hdr.toWord >>> (56 : Nat)).toNat < 256 := by
        rw [BitVec.toNat_ushiftRight]; have := hdr.toWord.isLt; omega
      rw [BitVec.toNat_and]; change _ = _ &&& 255
      rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt hlt]
    rw [h2, h1]; exact BitVec.setWidth_setWidth_of_le hdr.tag (by decide)
  · rw [leanObjHdr_toWord_other hdr]; exact BitVec.setWidth_setWidth_of_le hdr.other (by decide)
  · have hcs := congrArg LeanObjHdr.csSz (LeanObjHdr.fromWord_toWord hdr)
    have hEq : hdr.csSz = BitVec.setWidth 16 (hdr.toWord >>> (32 : Nat)) := hcs.symm
    rw [hEq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have hlt : (hdr.toWord >>> (32 : Nat)).toNat % 65536 < 2 ^ 64 := by omega
    rw [show (65535#64 : BitVec 64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show 2 ^ 16 = 65536 from rfl, Nat.mod_eq_of_lt hlt]

private theorem bv64_add_toNat_c {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv32_sgt0_sleMax_c {x : BitVec 32}
    (hpos : x.sle 0#32 = false) (hle : (0x0FFFFFFF#32 : BitVec 32).slt x = false) :
    0 < x.toNat ∧ x.toNat ≤ 0x0FFFFFFF := by
  have hp : ¬ x.toInt ≤ 0 := by
    intro h; have : x.sle 0#32 = true := by unfold BitVec.sle; exact decide_eq_true h
    rw [this] at hpos; cases hpos
  have hl : ¬ (0x0FFFFFFF : Int) < x.toInt := by
    intro h; have : (0x0FFFFFFF#32 : BitVec 32).slt x = true := by
      unfold BitVec.slt; exact decide_eq_true h
    rw [this] at hle; cases hle
  have hlt : x.toNat < 2 ^ 31 := Classical.byContradiction fun hge => by
    have : x.toInt = (x.toNat : Int) - (2 ^ 32 : Nat) := by
      rw [BitVec.toInt_eq_toNat_cond, ite_eq_right (by omega)]
    have := x.isLt; omega
  have heq : x.toInt = (x.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
  omega

private theorem mpz_last_idx_addr_c {mpD : BitVec 64} {mpSize : BitVec 32} {n : Nat}
    (hsz : mpSize.toNat = n) (hpos : 0 < n) (hle : n ≤ 0x0FFFFFFF) :
    mpD + (mpSize.setWidth 64 - (1 : BitVec 64)) * (8 : BitVec 64) =
      mpD + BitVec.ofNat 64 ((n - 1) * 8) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hsw : (mpSize.setWidth 64).toNat = n := by
    rw [BitVec.toNat_setWidth, hsz, Nat.mod_eq_of_lt (by omega)]
  have hsub : (mpSize.setWidth 64 - (1 : BitVec 64)).toNat = n - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
      (by rw [hsw, show ((1 : BitVec 64)).toNat = 1 from rfl]; omega)),
      hsw, show ((1 : BitVec 64)).toNat = 1 from rfl]
  rw [BitVec.toNat_mul, hsub, show ((8 : BitVec 64)).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem comp_field_cell {rt cur : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty cur tag objs sc)
    {i : Nat} (hi : i < objs.length) (hi3 : i ≤ 3) :
    ∃ R, (cell64 (cur + 8#64 + ((BitVec.ofNat 32 i).setWidth 64 <<< 3)) (objs[i]'hi) ⋆ R) m := by
  obtain ⟨R, hR⟩ := liveCtor_field_cell64 hinv hc hi
  have haddr : cur + 8#64 + ((BitVec.ofNat 32 i).setWidth 64 <<< 3) =
      cur + BitVec.ofNat 64 (8 + i * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hsw : ((BitVec.ofNat 32 i).setWidth 64).toNat = i := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hsw, Nat.shiftLeft_eq,
      show 2 ^ 3 = 8 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [haddr]; exact ⟨R, hR⟩

private def sfCompTag32 : LkExpr → BitVec 32
  | .app _ _ => 5#32
  | .lam _ _ _ _ => 6#32
  | .forallE _ _ _ _ => 7#32
  | .letE _ _ _ _ _ => 8#32
  | .mdata _ _ => 10#32
  | .proj _ _ _ => 11#32
  | _ => 0#32

private def sfCompWantO : LkExpr → BitVec 32
  | .app _ _ | .mdata _ _ => 2#32
  | .lam _ _ _ _ | .forallE _ _ _ _ | .proj _ _ _ => 3#32
  | .letE _ _ _ _ _ => 4#32
  | _ => 2#32

private def sfCompMinSz : LkExpr → BitVec 64
  | .app _ _ | .mdata _ _ => 32#64
  | .lam _ _ _ _ | .forallE _ _ _ _ => 41#64
  | .proj _ _ _ => 40#64
  | .letE _ _ _ _ _ => 49#64
  | _ => 32#64

private theorem hdr_eq_of_atPtr_c {p : BitVec 64} {h1 h2 : LeanObjHdr} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ R2) m) : h1 = h2 := by
  have c1 : (cell64 p h1.toWord ⋆ R1) m := hm1
  have c2 : (cell64 p h2.toWord ⋆ R2) m := hm2
  have hw := Option.some.inj ((loadVal_cell64 c1).symm.trans (loadVal_cell64 c2))
  have := congrArg LeanObjHdr.fromWord hw
  rwa [LeanObjHdr.fromWord_toWord, LeanObjHdr.fromWord_toWord] at this

private def sfCompTagMatch (ex : LkExpr) (tag : BitVec 8) (olen slen : Nat) : Prop :=
  match ex with
  | .app _ _ => tag = 5#8 ∧ olen = 2 ∧ 8 ≤ slen
  | .lam _ _ _ _ => tag = 6#8 ∧ olen = 3 ∧ 9 ≤ slen
  | .forallE _ _ _ _ => tag = 7#8 ∧ olen = 3 ∧ 9 ≤ slen
  | .letE _ _ _ _ _ => tag = 8#8 ∧ olen = 4 ∧ 9 ≤ slen
  | .mdata _ _ => tag = 10#8 ∧ olen = 2 ∧ 8 ≤ slen
  | .proj _ _ _ => tag = 11#8 ∧ olen = 3 ∧ 8 ≤ slen
  | _ => False

private theorem sfComp_hdr_ok {ex : LkExpr} {hdr : LeanObjHdr} {objs : List (BitVec 64)}
    {sc : List UInt8} (hComp : SfExprIsComp ex)
    (hOth : hdr.other.toNat = objs.length)
    (hCs : 8 + objs.length * 8 + sc.length ≤ hdr.csSz.toNat)
    (hTagMatch : sfCompTagMatch ex hdr.tag objs.length sc.length) :
    ((hdr.toWord >>> (48 : Nat)) &&& 255#64).setWidth 32 = sfCompWantO ex ∧
    ((hdr.toWord >>> (32 : Nat)) &&& 65535#64).ult (sfCompMinSz ex) = false := by
  have hF := hdr_fields_c hdr
  cases ex with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => cases hComp
  | app _ _ | mdata _ _ =>
    rcases hTagMatch with ⟨_, hl, hs⟩
    have ho2 : hdr.other = 2#8 := BitVec.eq_of_toNat_eq (by rw [hOth, hl]; rfl)
    refine ⟨by rw [hF.2.1, ho2]; rfl, ?_⟩
    rw [hF.2.2]; unfold BitVec.ult
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.csSz.isLt; omega)]
    exact decide_eq_false (by change ¬ hdr.csSz.toNat < 32; omega)
  | lam _ _ _ _ | forallE _ _ _ _ =>
    rcases hTagMatch with ⟨_, hl, hs⟩
    have ho3 : hdr.other = 3#8 := BitVec.eq_of_toNat_eq (by rw [hOth, hl]; rfl)
    refine ⟨by rw [hF.2.1, ho3]; rfl, ?_⟩
    rw [hF.2.2]; unfold BitVec.ult
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.csSz.isLt; omega)]
    exact decide_eq_false (by change ¬ hdr.csSz.toNat < 41; omega)
  | letE _ _ _ _ _ =>
    rcases hTagMatch with ⟨_, hl, hs⟩
    have ho4 : hdr.other = 4#8 := BitVec.eq_of_toNat_eq (by rw [hOth, hl]; rfl)
    refine ⟨by rw [hF.2.1, ho4]; rfl, ?_⟩
    rw [hF.2.2]; unfold BitVec.ult
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.csSz.isLt; omega)]
    exact decide_eq_false (by change ¬ hdr.csSz.toNat < 49; omega)
  | proj _ _ _ =>
    rcases hTagMatch with ⟨_, hl, hs⟩
    have ho3 : hdr.other = 3#8 := BitVec.eq_of_toNat_eq (by rw [hOth, hl]; rfl)
    refine ⟨by rw [hF.2.1, ho3]; rfl, ?_⟩
    rw [hF.2.2]; unfold BitVec.ult
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.csSz.isLt; omega)]
    exact decide_eq_false (by change ¬ hdr.csSz.toNat < 40; omega)

public section

/-! ## 1. Post-Order Branch WP (`post != 0`, ALL 6 Compound `LkExpr` Ctors) -/

theorem sfExpr_post_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt e vis cap stk top cur : BitVec 64} {H : LkHeapMap} {ex : LkExpr}
    {regs0 regs : List RegionEntry} {live0 liveBase : AllocMap} {Extra : Mem 64 → Prop}
    {mR mL : Mem 64} {sCap visAC : Nat} {ws : List (BitVec 64)}
    {visE visCap visLen : BitVec 64} {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {Jbrk L Jcont : Cont [i64, i64, i64, i32]}
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hFr : SfLiveHeapInFrame rt H live0 mR)
    (hSub0 : ∀ p c, live0 p = some c → liveBase p = some c)
    (hgeom : SameRegionsGeom regs0 regs)
    (hcurLive : LiveExprIn H cur ex) (hComp : SfExprIsComp ex)
    (hstkNone : sfHmapLive visE visAC liveBase stk = none)
    (hVOk : SfVisOk liveBase visE visCap visLen visEs visAC)
    (hmL : (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
      array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
      lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
      Extra ⋆ Eq mR) mL)
    (hFail : ∀ (errR : BitVec 32) (rgF : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mF : Mem 64),
        SameRegionsGeom regs0 rgF → sfHmapLive vE' vAC' liveBase stk = none →
        SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt rgF (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
         array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         Extra ⋆ Eq mR) mF →
        Jbrk (cap, stk, top - (1 : BitVec 64), errR, ()) mF)
    (hPopJcont : ∀ (rgC : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mC : Mem 64),
        SameRegionsGeom regs0 rgC → sfHmapLive vE' vAC' liveBase stk = none →
        SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt rgC (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
         array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         Extra ⋆ Eq mR) mC →
        Jcont (cap, stk, top - (1 : BitVec 64), 0#32, ()) mC) :
    wp Γ Q X (sfExprPostTrueExpr rt e vis Jbrk L Jcont cap stk top cur) mL := by
  dsimp only [sfExprPostTrueExpr, sfExprIterExpr, kTE, kFE, kL0E, kL0E32,
    kLetE, kLoadE, kCallE, kJnzTE, kJnzEE, kGrpB0E, kGrpEE, kSkipStoreE, kSkipLoadE,
    lk_expr_check_structural_body, Blocks.get]
  have hinvL := sfExpr_liveAt hFr hSub0 hVOk hstkNone (R := array64 stk ws ⋆
    region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
    lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC)
    (by fperm hmL)
  obtain ⟨_, hcurns, hdr, objs, sc, Re, hc, _, hoth, _, _, hmE⟩ := liveExpr_base_e hinvL hcurLive
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by simp [hcurns])]
  refine ⟨hdr, array64 (cur + 8#64) objs ⋆
    cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) ex.data ⋆ Re, by fperm hmE, ?_⟩
  rintro ⟨_Jpost, ⟨⟩⟩ ⟨hJpost, _⟩
  have hAfterPost : ∀ (ef eb : BitVec 64), _Jpost (0#32, ef, eb, ()) mL := by
    intro ef eb; refine hJpost (0#32, ef, eb, ()) mL ?_; clear hJpost
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
      refine ⟨hdr, ex.data, array64 (cur + 8#64) objs ⋆ Re, by fperm hmE, ?_⟩
      sym => fsteps_nogrp <;> ftactic =>
        first
        | exact hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk hmL
        | (apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
           refine sfExpr_vis_insert_stk hVOk hstkNone (by fperm hmL)
             fun ok1 rg1 vE1 vC1 vL1 vEs1 vAC1 m1 hg1 hV1 hsn1 hm1 => ?_
           by_cases hok1 : ok1 = 0#64
           · subst hok1
             have hJ := hFail 15#32 rg1 vE1 vC1 vL1 vEs1 vAC1 m1 (sf_geom_trans hgeom hg1) hsn1
               hV1 (by fperm hm1)
             sym => fsteps_nogrp; ftactic => exact hJ
           · have hJ := hPopJcont rg1 vE1 vC1 vL1 vEs1 vAC1 m1 (sf_geom_trans hgeom hg1) hsn1 hV1
               (by fperm hm1)
             sym => fsteps_nogrp; ftactic => exact hJ)
  clear hJpost
  cases ex with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => cases hComp
  | app f a =>
    rcases hcurLive with ⟨fp, ap, hcA, _, _⟩
    obtain ⟨hA, _, htA, _, _, hmA⟩ := liveCtor_sep hinvL hcA
    have hEq := hdr_eq_of_atPtr_c (by fperm hmE) (by fperm hmA)
    have htA' : hA.tag = 5#8 := BitVec.eq_of_toNat_eq htA
    have ht5 : hdr.tag.setWidth 32 = 5#32 := by rw [hEq, htA']; rfl
    obtain ⟨R0, hR0⟩ := comp_field_cell hinvL hcA (i := 0) (by simp) (by decide)
    obtain ⟨R1, hR1⟩ := comp_field_cell hinvL hcA (i := 1) (by simp) (by decide)
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]; refine ⟨fp, R0, hR0, ?_⟩
      apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
      refine sfVis_getOr_step hVOk (by fperm hmL) fun v0 => ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]; refine ⟨ap, R1, hR1, ?_⟩
      apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
      refine sfVis_getOr_step hVOk (by fperm hmL) fun v1 => ?_
      sym => fsteps <;> ftactic =>
        first
        | exact hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk hmL
        | exact hAfterPost _ _
  | lam n t bd bi | forallE n t bd bi =>
    have hInfo : (hdr.tag.setWidth 32 = 6#32 ∨ hdr.tag.setWidth 32 = 7#32) ∧
        ∃ (tp bp : BitVec 64) (R1 R2 : Mem 64 → Prop),
          (cell64 (cur + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3)) tp ⋆ R1) mL ∧
          (cell64 (cur + 8#64 + ((2 : BitVec 32).setWidth 64 <<< 3)) bp ⋆ R2) mL := by
      rcases hcurLive with ⟨_, tp, bp, hcLF, _, _, _⟩
      obtain ⟨hLF, _, htLF, _, _, hmLF⟩ := liveCtor_sep hinvL hcLF
      have hEq := hdr_eq_of_atPtr_c (by fperm hmE) (by fperm hmLF)
      obtain ⟨R1, hR1⟩ := comp_field_cell hinvL hcLF (i := 1) (by simp) (by decide)
      obtain ⟨R2, hR2⟩ := comp_field_cell hinvL hcLF (i := 2) (by simp) (by decide)
      first
      | exact ⟨Or.inl (by rw [hEq, show hLF.tag = 6#8 from BitVec.eq_of_toNat_eq htLF]; rfl),
          tp, bp, R1, R2, hR1, hR2⟩
      | exact ⟨Or.inr (by rw [hEq, show hLF.tag = 7#8 from BitVec.eq_of_toNat_eq htLF]; rfl),
          tp, bp, R1, R2, hR1, hR2⟩
    obtain ⟨ht67, tp, bp, R1, R2, hR1, hR2⟩ := hInfo
    have hNe5 : hdr.tag.setWidth 32 ≠ 5#32 := by rcases ht67 with h | h <;> (rw [h]; decide)
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_JlfO, ⟨⟩⟩ ⟨hJlfO, _⟩
      have hDoLF : ∀ ef eb, _JlfO (0#32, ef, eb, ()) mL := fun ef eb =>
        hJlfO _ mL (by rw [wp_jump]; exact hAfterPost ef eb)
      clear hJlfO
      rintro ⟨_Jlf, ⟨⟩⟩ ⟨hJlf, _⟩
      have hRunLF : _Jlf () mL := by
        refine hJlf () mL ?_; clear hJlf
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]; refine ⟨tp, R1, hR1, ?_⟩
        apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
        refine sfVis_getOr_step hVOk (by fperm hmL) fun vt => ?_
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]; refine ⟨bp, R2, hR2, ?_⟩
        apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
        refine sfVis_getOr_step hVOk (by fperm hmL) fun vb => ?_
        sym => fsteps <;> ftactic =>
          first
          | exact hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk hmL
          | exact hDoLF _ _
      clear hJlf
      rcases ht67 with h6 | h7
      · sym => fsteps_nogrp
      · sym => fsteps_nogrp
  | letE n t v bd nd =>
    rcases hcurLive with ⟨_, tp, vp, bp, hcL, _, _, _, _⟩
    obtain ⟨hL, _, htL, _, _, hmLt⟩ := liveCtor_sep hinvL hcL
    have hEq := hdr_eq_of_atPtr_c (by fperm hmE) (by fperm hmLt)
    have htL' : hL.tag = 8#8 := BitVec.eq_of_toNat_eq htL
    have ht8 : hdr.tag.setWidth 32 = 8#32 := by rw [hEq, htL']; rfl
    obtain ⟨R1, hR1⟩ := comp_field_cell hinvL hcL (i := 1) (by simp) (by decide)
    obtain ⟨R2, hR2⟩ := comp_field_cell hinvL hcL (i := 2) (by simp) (by decide)
    obtain ⟨R3, hR3⟩ := comp_field_cell hinvL hcL (i := 3) (by simp) (by decide)
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_JlfO, ⟨⟩⟩ ⟨hJlfO, _⟩
      have hDoLF : ∀ ef eb, _JlfO (0#32, ef, eb, ()) mL := fun ef eb =>
        hJlfO _ mL (by rw [wp_jump]; exact hAfterPost ef eb)
      clear hJlfO
      rintro ⟨_Jlf, ⟨⟩⟩ ⟨hJlf, _⟩; clear hJlf
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_JlO, ⟨⟩⟩ ⟨hJlO, _⟩
        have hDoL : ∀ ef eb, _JlO (0#32, ef, eb, ()) mL := fun ef eb =>
          hJlO _ mL (by rw [wp_jump]; exact hDoLF ef eb)
        clear hJlO
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]; refine ⟨tp, R1, hR1, ?_⟩
          apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
          refine sfVis_getOr_step hVOk (by fperm hmL) fun vt => ?_
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]; refine ⟨vp, R2, hR2, ?_⟩
          apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
          refine sfVis_getOr_step hVOk (by fperm hmL) fun vv => ?_
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]; refine ⟨bp, R3, hR3, ?_⟩
          apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
          refine sfVis_getOr_step hVOk (by fperm hmL) fun vb => ?_
          sym => fsteps <;> ftactic =>
            first
            | exact hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk hmL
            | exact hDoL _ _
  | mdata md inner =>
    rcases hcurLive with ⟨_, ep, hcM, _, _⟩
    obtain ⟨hM, _, htM, _, _, hmM⟩ := liveCtor_sep hinvL hcM
    have hEq := hdr_eq_of_atPtr_c (by fperm hmE) (by fperm hmM)
    have htM' : hM.tag = 10#8 := BitVec.eq_of_toNat_eq htM
    have ht10 : hdr.tag.setWidth 32 = 10#32 := by rw [hEq, htM']; rfl
    obtain ⟨R1, hR1⟩ := comp_field_cell hinvL hcM (i := 1) (by simp) (by decide)
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_JlfO, ⟨⟩⟩ ⟨hJlfO, _⟩
      have hDoLF : ∀ ef eb, _JlfO (0#32, ef, eb, ()) mL := fun ef eb =>
        hJlfO _ mL (by rw [wp_jump]; exact hAfterPost ef eb)
      clear hJlfO
      rintro ⟨_Jlf, ⟨⟩⟩ ⟨hJlf, _⟩; clear hJlf
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_JlO, ⟨⟩⟩ ⟨hJlO, _⟩
        have hDoL : ∀ ef eb, _JlO (0#32, ef, eb, ()) mL := fun ef eb =>
          hJlO _ mL (by rw [wp_jump]; exact hDoLF ef eb)
        clear hJlO
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jidx, ⟨⟩⟩ ⟨hJidx, _⟩
          have hRun : _Jidx (1#32, ()) mL := by
            refine hJidx (1#32, ()) mL ?_; clear hJidx
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ⟨ep, R1, hR1, ?_⟩
            apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
            refine sfVis_getOr_step hVOk (by fperm hmL) fun vi => ?_
            sym => fsteps <;> ftactic =>
              first
              | exact hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk hmL
              | exact hDoL _ _
          clear hJidx; sym => fsteps_nogrp
  | proj sn idx inner =>
    rcases hcurLive with ⟨_, _, ep, hcP, _, _, _⟩
    obtain ⟨hP, _, htP, _, _, hmP⟩ := liveCtor_sep hinvL hcP
    have hEq := hdr_eq_of_atPtr_c (by fperm hmE) (by fperm hmP)
    have htP' : hP.tag = 11#8 := BitVec.eq_of_toNat_eq htP
    have ht11 : hdr.tag.setWidth 32 = 11#32 := by rw [hEq, htP']; rfl
    obtain ⟨R2, hR2⟩ := comp_field_cell hinvL hcP (i := 2) (by simp) (by decide)
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_JlfO, ⟨⟩⟩ ⟨hJlfO, _⟩
      have hDoLF : ∀ ef eb, _JlfO (0#32, ef, eb, ()) mL := fun ef eb =>
        hJlfO _ mL (by rw [wp_jump]; exact hAfterPost ef eb)
      clear hJlfO
      rintro ⟨_Jlf, ⟨⟩⟩ ⟨hJlf, _⟩; clear hJlf
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_JlO, ⟨⟩⟩ ⟨hJlO, _⟩
        have hDoL : ∀ ef eb, _JlO (0#32, ef, eb, ()) mL := fun ef eb =>
          hJlO _ mL (by rw [wp_jump]; exact hDoLF ef eb)
        clear hJlO
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jidx, ⟨⟩⟩ ⟨hJidx, _⟩
          have hRun : _Jidx (2#32, ()) mL := by
            refine hJidx (2#32, ()) mL ?_; clear hJidx
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ⟨ep, R2, hR2, ?_⟩
            apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
            refine sfVis_getOr_step hVOk (by fperm hmL) fun vi => ?_
            sym => fsteps <;> ftactic =>
              first
              | exact hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk hmL
              | exact hDoL _ _
          clear hJidx; sym => fsteps_nogrp

/-! ## 2. Compound Branch WP (`tag ∈ {5, 6, 7, 8, 10, 11}`, ALL 6 Compound `LkExpr` Ctors) -/

private theorem sfExpr_push1_inv {rt vis cur c0p capG stkG top vE1 vC1 vL1 : BitVec 64}
    {H : LkHeapMap} {ex e0 : LkExpr} {regs0 rgG : List RegionEntry} {liveBase : AllocMap}
    {Extra : Mem 64 → Prop} {mR mG2 : Mem 64} {fs' : List (BitVec 64 × LkExpr × Bool)}
    {wsG : List (BitVec 64)} {vEs1 : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {sCapG vAC1 : Nat}
    (hrgG : SameRegionsGeom regs0 rgG) (hskG : stkG ≠ 0#64)
    (hcPosG : 32 ≤ capG.toNat) (hcLeG : capG.toNat ≤ 0x01000000)
    (hfitG : fs'.length + 4 ≤ capG.toNat) (hwlG : wsG.length = 2 * capG.toNat)
    (hsLeG : 16 * capG.toNat ≤ sCapG) (hsFitG : sCapG ≤ 2 ^ 64)
    (htopSub : (top - (1 : BitVec 64)).toNat = fs'.length)
    (hwsOkG : sfExprStkWordsOk fs' wsG)
    (hfs'Live : ∀ fr ∈ fs', LiveExprIn H fr.1 fr.2.1 ∧ (fr.2.2 = true → SfExprIsComp fr.2.1))
    (hComp : SfExprIsComp ex) (hSz : sfExprTreeSize ex = 1 + sfExprTreeSize e0)
    (hcurLive : LiveExprIn H cur ex) (hc0 : LiveExprIn H c0p e0)
    (hsnG : sfHmapLive vE1 vAC1 liveBase stkG = none)
    (hV1 : SfVisOk liveBase vE1 vC1 vL1 vEs1 vAC1)
    (hm2 : (MultiHeapInv rt rgG (AllocMap.insert (sfHmapLive vE1 vAC1 liveBase) stkG sCapG) ⋆
      array64 stkG (((wsG.set (2 * fs'.length) cur).set (2 * fs'.length + 1) 1#64).set
        (2 * (fs'.length + 1)) c0p |>.set (2 * (fs'.length + 1) + 1) 0#64) ⋆
      region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat) ⋆
      lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1 ⋆
      Extra ⋆ Eq mR) mG2) :
    sfExprStkMeasure (fs' ++ [(cur, ex, true), (c0p, e0, false)]) + 1 <
      sfExprStkMeasure (fs' ++ [(cur, ex, false)]) + 1 ∧
    SfExprLoopInv rt vis H regs0 liveBase Extra mR
      (fs' ++ [(cur, ex, true), (c0p, e0, false)], capG, stkG,
        ((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64), 0#32) mG2 := by
  have h1n : ((1 : BitVec 64)).toNat = 1 := rfl
  have ht1 : ((top - (1 : BitVec 64)) + (1 : BitVec 64)).toNat = fs'.length + 1 := by
    rw [bv64_add_toNat_c (by rw [htopSub, h1n]; omega), htopSub, h1n]
  have hw1 := sfExprStkWordsOk_push (p := cur) (e := ex) (post := true) hwsOkG (by omega)
  have hw2 := sfExprStkWordsOk_push (p := c0p) (e := e0) (post := false) hw1 (by simp; omega)
  refine ⟨by simp only [sfExprStkMeasure_append, sfExprStkMeasure, hSz, ↓reduceIte,
      Bool.false_eq_true]; omega,
    rgG, sCapG, _, vE1, vC1, vL1, vEs1, vAC1, hrgG, hskG, hcPosG, hcLeG, by simp [hwlG],
    hsLeG, hsFitG, by rw [bv64_add_toNat_c (by rw [ht1, h1n]; omega), ht1, h1n]; simp,
    by simp; omega, by simpa [List.append_assoc] using hw2, fun fr hfr => by
      rcases List.mem_append.mp hfr with h1 | h2
      · exact hfs'Live fr h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · exact ⟨hcurLive, fun _ => hComp⟩
        · exact ⟨hc0, fun h => by cases h⟩, hsnG, hV1, hm2⟩

private theorem sfExpr_push2_inv {rt vis cur c1p c0p capG stkG top vE1 vC1 vL1 : BitVec 64}
    {H : LkHeapMap} {ex e1 e0 : LkExpr} {regs0 rgG : List RegionEntry} {liveBase : AllocMap}
    {Extra : Mem 64 → Prop} {mR mG3 : Mem 64} {fs' : List (BitVec 64 × LkExpr × Bool)}
    {wsG : List (BitVec 64)} {vEs1 : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {sCapG vAC1 : Nat}
    (hrgG : SameRegionsGeom regs0 rgG) (hskG : stkG ≠ 0#64)
    (hcPosG : 32 ≤ capG.toNat) (hcLeG : capG.toNat ≤ 0x01000000)
    (hfitG : fs'.length + 4 ≤ capG.toNat) (hwlG : wsG.length = 2 * capG.toNat)
    (hsLeG : 16 * capG.toNat ≤ sCapG) (hsFitG : sCapG ≤ 2 ^ 64)
    (htopSub : (top - (1 : BitVec 64)).toNat = fs'.length)
    (hwsOkG : sfExprStkWordsOk fs' wsG)
    (hfs'Live : ∀ fr ∈ fs', LiveExprIn H fr.1 fr.2.1 ∧ (fr.2.2 = true → SfExprIsComp fr.2.1))
    (hComp : SfExprIsComp ex)
    (hSz : sfExprTreeSize ex = 1 + sfExprTreeSize e0 + sfExprTreeSize e1)
    (hcurLive : LiveExprIn H cur ex) (hc1 : LiveExprIn H c1p e1) (hc0 : LiveExprIn H c0p e0)
    (hsnG : sfHmapLive vE1 vAC1 liveBase stkG = none)
    (hV1 : SfVisOk liveBase vE1 vC1 vL1 vEs1 vAC1)
    (hm3 : (MultiHeapInv rt rgG (AllocMap.insert (sfHmapLive vE1 vAC1 liveBase) stkG sCapG) ⋆
      array64 stkG ((((((wsG.set (2 * fs'.length) cur).set (2 * fs'.length + 1) 1#64).set
        (2 * (fs'.length + 1)) c1p).set (2 * (fs'.length + 1) + 1) 0#64).set
        (2 * (fs'.length + 2)) c0p).set (2 * (fs'.length + 2) + 1) 0#64) ⋆
      region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat) ⋆
      lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1 ⋆
      Extra ⋆ Eq mR) mG3) :
    sfExprStkMeasure (fs' ++ [(cur, ex, true), (c1p, e1, false), (c0p, e0, false)]) + 1 <
      sfExprStkMeasure (fs' ++ [(cur, ex, false)]) + 1 ∧
    SfExprLoopInv rt vis H regs0 liveBase Extra mR
      (fs' ++ [(cur, ex, true), (c1p, e1, false), (c0p, e0, false)], capG, stkG,
        (((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64), 0#32)
      mG3 := by
  have h1n : ((1 : BitVec 64)).toNat = 1 := rfl
  have ht1 : ((top - (1 : BitVec 64)) + (1 : BitVec 64)).toNat = fs'.length + 1 := by
    rw [bv64_add_toNat_c (by rw [htopSub, h1n]; omega), htopSub, h1n]
  have ht2 : (((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64)).toNat =
      fs'.length + 2 := by rw [bv64_add_toNat_c (by rw [ht1, h1n]; omega), ht1, h1n]
  have hw1 := sfExprStkWordsOk_push (p := cur) (e := ex) (post := true) hwsOkG (by omega)
  have hw2 := sfExprStkWordsOk_push (p := c1p) (e := e1) (post := false) hw1 (by simp; omega)
  have hw3 := sfExprStkWordsOk_push (p := c0p) (e := e0) (post := false) hw2 (by simp; omega)
  refine ⟨by simp only [sfExprStkMeasure_append, sfExprStkMeasure, hSz, ↓reduceIte,
      Bool.false_eq_true]; omega,
    rgG, sCapG, _, vE1, vC1, vL1, vEs1, vAC1, hrgG, hskG, hcPosG, hcLeG, by simp [hwlG],
    hsLeG, hsFitG, by rw [bv64_add_toNat_c (by rw [ht2, h1n]; omega), ht2, h1n]; simp,
    by simp; omega, by simpa [List.append_assoc] using hw3, fun fr hfr => by
      rcases List.mem_append.mp hfr with h1 | h2
      · exact hfs'Live fr h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · exact ⟨hcurLive, fun _ => hComp⟩
        · exact ⟨hc1, fun h => by cases h⟩
        · exact ⟨hc0, fun h => by cases h⟩, hsnG, hV1, hm3⟩

private theorem sfExpr_push3_inv {rt vis cur c2p c1p c0p capG stkG top vE1 vC1 vL1 : BitVec 64}
    {H : LkHeapMap} {ex e2 e1 e0 : LkExpr} {regs0 rgG : List RegionEntry} {liveBase : AllocMap}
    {Extra : Mem 64 → Prop} {mR mG4 : Mem 64} {fs' : List (BitVec 64 × LkExpr × Bool)}
    {wsG : List (BitVec 64)} {vEs1 : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {sCapG vAC1 : Nat}
    (hrgG : SameRegionsGeom regs0 rgG) (hskG : stkG ≠ 0#64)
    (hcPosG : 32 ≤ capG.toNat) (hcLeG : capG.toNat ≤ 0x01000000)
    (hfitG : fs'.length + 4 ≤ capG.toNat) (hwlG : wsG.length = 2 * capG.toNat)
    (hsLeG : 16 * capG.toNat ≤ sCapG) (hsFitG : sCapG ≤ 2 ^ 64)
    (htopSub : (top - (1 : BitVec 64)).toNat = fs'.length)
    (hwsOkG : sfExprStkWordsOk fs' wsG)
    (hfs'Live : ∀ fr ∈ fs', LiveExprIn H fr.1 fr.2.1 ∧ (fr.2.2 = true → SfExprIsComp fr.2.1))
    (hComp : SfExprIsComp ex)
    (hSz : sfExprTreeSize ex = 1 + sfExprTreeSize e0 + sfExprTreeSize e1 + sfExprTreeSize e2)
    (hcurLive : LiveExprIn H cur ex) (hc2 : LiveExprIn H c2p e2) (hc1 : LiveExprIn H c1p e1)
    (hc0 : LiveExprIn H c0p e0) (hsnG : sfHmapLive vE1 vAC1 liveBase stkG = none)
    (hV1 : SfVisOk liveBase vE1 vC1 vL1 vEs1 vAC1)
    (hm4 : (MultiHeapInv rt rgG (AllocMap.insert (sfHmapLive vE1 vAC1 liveBase) stkG sCapG) ⋆
      array64 stkG ((((((((wsG.set (2 * fs'.length) cur).set (2 * fs'.length + 1) 1#64).set
        (2 * (fs'.length + 1)) c2p).set (2 * (fs'.length + 1) + 1) 0#64).set
        (2 * (fs'.length + 2)) c1p).set (2 * (fs'.length + 2) + 1) 0#64).set
        (2 * (fs'.length + 3)) c0p).set (2 * (fs'.length + 3) + 1) 0#64) ⋆
      region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat) ⋆
      lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1 ⋆
      Extra ⋆ Eq mR) mG4) :
    sfExprStkMeasure (fs' ++ [(cur, ex, true), (c2p, e2, false), (c1p, e1, false),
        (c0p, e0, false)]) + 1 <
      sfExprStkMeasure (fs' ++ [(cur, ex, false)]) + 1 ∧
    SfExprLoopInv rt vis H regs0 liveBase Extra mR
      (fs' ++ [(cur, ex, true), (c2p, e2, false), (c1p, e1, false), (c0p, e0, false)],
        capG, stkG,
        ((((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64)) +
          (1 : BitVec 64), 0#32) mG4 := by
  have h1n : ((1 : BitVec 64)).toNat = 1 := rfl
  have ht1 : ((top - (1 : BitVec 64)) + (1 : BitVec 64)).toNat = fs'.length + 1 := by
    rw [bv64_add_toNat_c (by rw [htopSub, h1n]; omega), htopSub, h1n]
  have ht2 : (((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64)).toNat =
      fs'.length + 2 := by rw [bv64_add_toNat_c (by rw [ht1, h1n]; omega), ht1, h1n]
  have ht3 : ((((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64)) +
      (1 : BitVec 64)).toNat = fs'.length + 3 := by
    rw [bv64_add_toNat_c (by rw [ht2, h1n]; omega), ht2, h1n]
  have hw1 := sfExprStkWordsOk_push (p := cur) (e := ex) (post := true) hwsOkG (by omega)
  have hw2 := sfExprStkWordsOk_push (p := c2p) (e := e2) (post := false) hw1 (by simp; omega)
  have hw3 := sfExprStkWordsOk_push (p := c1p) (e := e1) (post := false) hw2 (by simp; omega)
  have hw4 := sfExprStkWordsOk_push (p := c0p) (e := e0) (post := false) hw3 (by simp [hwlG]; omega)
  refine ⟨by simp only [sfExprStkMeasure_append, sfExprStkMeasure, hSz, ↓reduceIte,
      Bool.false_eq_true]; omega,
    rgG, sCapG, _, vE1, vC1, vL1, vEs1, vAC1, hrgG, hskG, hcPosG, hcLeG, by simp [hwlG],
    hsLeG, hsFitG, by rw [bv64_add_toNat_c (by rw [ht3, h1n]; omega), ht3, h1n]; simp,
    by simp; omega, by simpa [List.append_assoc] using hw4, fun fr hfr => by
      rcases List.mem_append.mp hfr with h1 | h2
      · exact hfs'Live fr h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl
        · exact ⟨hcurLive, fun _ => hComp⟩
        · exact ⟨hc2, fun h => by cases h⟩
        · exact ⟨hc1, fun h => by cases h⟩
        · exact ⟨hc0, fun h => by cases h⟩, hsnG, hV1, hm4⟩

private def sfExprCompInsExpr (rt e vis : BitVec 64)
    (Jbrk L Jcont J0 J1 J2 J3 : Cont [i64, i64, i64, i32])
    (Jcomp Jlam : Cont []) (Jwm : Cont [i32, i64]) (Jproj : Cont [i32])
    (cap stk top cur hdrW : BitVec 64) : Expr Val Cont [i32] :=
  sfExprCompExpr rt e vis Jbrk L Jcont J0 J1 J2 J3 cap stk top cur hdrW
  |> kGrpB0E Jcomp ()
  |> kGrpB0E Jwm (0#32, 0#64, ())
  |> kFE |> kFE
  |> kGrpB0E Jlam ()
  |> kGrpB0E Jproj (0#32, ())

private def sfExprCompPushExpr (rt e vis : BitVec 64)
    (Jbrk L Jcont J0 J1 J2 J3 : Cont [i64, i64, i64, i32])
    (Jcomp Jlam : Cont []) (Jwm : Cont [i32, i64]) (Jproj : Cont [i32])
    (Jgrow : Cont [i64, i64, i32])
    (cap stk top cur hdrW capG stkG : BitVec 64) : Expr Val Cont [i32] :=
  sfExprCompInsExpr rt e vis Jbrk L Jcont J0 J1 J2 J3 Jcomp Jlam Jwm Jproj cap stk top cur hdrW
  |> kCallE (bs := [i64]) (1#64, ()) |> kFE
  |> kGrpB0E Jgrow (capG, stkG, 0#32, ())
  |> kSkipStoreE 4 |> kSkipStoreE 5
  |> kLetE (ts := [Ty.bits 64]) ((top - (1 : BitVec 64)) + (1 : BitVec 64), ())

private theorem sfExpr_comp_push_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt e vis cap stk top cur capG stkG vE1 vC1 vL1 : BitVec 64}
    {H : LkHeapMap} {ex : LkExpr} {fs' : List (BitVec 64 × LkExpr × Bool)}
    {regs0 rgG : List RegionEntry} {live0 liveBase : AllocMap} {Extra : Mem 64 → Prop}
    {mR mG1 : Mem 64} {sCapG vAC1 : Nat} {wsG : List (BitVec 64)}
    {vEs1 : List (BitVec 64 × BitVec 64 × BitVec 64)} {hdr : LeanObjHdr}
    {Jbrk L Jcont J0 J1 J2 J3 : Cont [i64, i64, i64, i32]}
    {Jcomp Jlam : Cont []} {Jwm : Cont [i32, i64]} {Jproj : Cont [i32]}
    {Jgrow : Cont [i64, i64, i32]}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hFr : SfLiveHeapInFrame rt H live0 mR)
    (hSub0 : ∀ p c, live0 p = some c → liveBase p = some c)
    (hrgG : SameRegionsGeom regs0 rgG) (hskG : stkG ≠ 0#64)
    (hcPosG : 32 ≤ capG.toNat) (hcLeG : capG.toNat ≤ 0x01000000)
    (hfitG : fs'.length + 4 ≤ capG.toNat) (hwlG : wsG.length = 2 * capG.toNat)
    (hsLeG : 16 * capG.toNat ≤ sCapG) (hsFitG : sCapG ≤ 2 ^ 64)
    (htopSub : (top - (1 : BitVec 64)).toNat = fs'.length)
    (hwsOkG : sfExprStkWordsOk fs' wsG)
    (hcurLive : LiveExprIn H cur ex) (hComp : SfExprIsComp ex)
    (hTag32 : (hdr.toWord >>> (56 : Nat)).setWidth 32 = sfCompTag32 ex)
    (hfs'Live : ∀ fr ∈ fs', LiveExprIn H fr.1 fr.2.1 ∧ (fr.2.2 = true → SfExprIsComp fr.2.1))
    (hsnG : sfHmapLive vE1 vAC1 liveBase stkG = none)
    (hV1 : SfVisOk liveBase vE1 vC1 vL1 vEs1 vAC1)
    (hws1 : (array64 stkG ((wsG.set (2 * fs'.length) cur).set (2 * fs'.length + 1) 1#64) ⋆
      MultiHeapInv rt rgG (AllocMap.insert (sfHmapLive vE1 vAC1 liveBase) stkG sCapG) ⋆
      region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat) ⋆
      lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1 ⋆
      Extra ⋆ Eq mR) mG1)
    (hPushDone : ∀ (st' : List (BitVec 64 × LkExpr × Bool) × BitVec 64 × BitVec 64 × BitVec 64 ×
        BitVec 32) (ml' : Mem 64),
        st'.2.2.2.2 = 0#32 →
        sfExprStkMeasure st'.1 + 1 < sfExprStkMeasure (fs' ++ [(cur, ex, false)]) + 1 →
        SfExprLoopInv rt vis H regs0 liveBase Extra mR st' ml' →
        J3 (st'.2.1, st'.2.2.1, st'.2.2.2.1, 0#32, ()) ml') :
    wp Γ Q X (sfExprCompPushExpr rt e vis Jbrk L Jcont J0 J1 J2 J3 Jcomp Jlam Jwm Jproj Jgrow
      cap stk top cur hdr.toWord capG stkG) mG1 := by
  dsimp only [sfExprCompPushExpr, sfExprCompInsExpr, sfExprCompExpr, sfExprTagDispatchExpr,
    sfExprIterExpr, kTE, kFE, kL0E, kL0E32, kLetE, kLoadE, kCallE, kJnzTE, kJnzEE, kGrpB0E,
    kGrpEE, kSkipStoreE, kSkipLoadE, lk_expr_check_structural_body, Blocks.get]
  have h1n : ((1 : BitVec 64)).toNat = 1 := rfl
  have ht1n : ((top - (1 : BitVec 64)) + (1 : BitVec 64)).toNat = fs'.length + 1 := by
    rw [bv64_add_toNat_c (by rw [htopSub, h1n]; omega), htopSub, h1n]
  have ht2n : (((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64)).toNat =
      fs'.length + 2 := by rw [bv64_add_toNat_c (by rw [ht1n, h1n]; omega), ht1n, h1n]
  have ht3n : ((((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64)) +
      (1 : BitVec 64)).toNat = fs'.length + 3 := by
    rw [bv64_add_toNat_c (by rw [ht2n, h1n]; omega), ht2n, h1n]
  let wsG1 := (wsG.set (2 * fs'.length) cur).set (2 * fs'.length + 1) 1#64
  have hwl1 : wsG1.length = 2 * capG.toNat := by simp [wsG1, hwlG]
  have hinvG1 := sfExpr_liveAt hFr hSub0 hV1 hsnG
    (R := array64 stkG wsG1 ⋆
      region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat) ⋆
      lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1) (by fperm hws1)
  rintro ⟨_Jch, ⟨⟩⟩ ⟨hJch, _⟩
  cases ex with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => cases hComp
  | app f a =>
    dsimp only [sfCompTag32] at hTag32
    obtain ⟨fp, ap, hcA, hfL, haL⟩ := hcurLive
    obtain ⟨Ra1, hRa1⟩ := comp_field_cell hinvG1 hcA (i := 1) (by simp) (by decide)
    have hmF1 := sfArray64_focus_pair_bv (ws := wsG1)
      (t := (top - (1 : BitVec 64)) + (1 : BitVec 64)) (idx := fs'.length + 1)
      ht1n (by omega) (by omega) (by omega) (by fperm hws1)
    clear hws1; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]; refine ⟨ap, Ra1, hRa1, ?_⟩
      clear hRa1 Ra1; sym => fsteps_nogrp; ftactic =>
        rename_i mG2 hmG2
        let wsG2 := (wsG1.set (2 * (fs'.length + 1)) ap).set (2 * (fs'.length + 1) + 1) 0#64
        have hwl2 : wsG2.length = 2 * capG.toNat := by simp [wsG2, hwl1]
        have hws2 := sfArray64_unfocus_pair_bv (ws := wsG1)
          (by fperm hmG2 :
            (cell64 (stkG + (((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1 : Nat)) *
               (8 : BitVec 64)) ap ⋆
             cell64 (stkG + ((((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1 : Nat)) +
               (1 : BitVec 64)) * (8 : BitVec 64)) 0#64 ⋆
             SfStkPairRest stkG wsG1 (fs'.length + 1) _) mG2)
          ht1n (by omega) (by omega) (by omega)
        clear hmG2
        have hinvG2 := sfExpr_liveAt hFr hSub0 hV1 hsnG
          (R := array64 stkG wsG2 ⋆
            region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat) ⋆
            lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1) (by fperm hws2)
        obtain ⟨Rf2, hRf2⟩ := comp_field_cell hinvG2 hcA (i := 0) (by simp) (by decide)
        have hmF2 := sfArray64_focus_pair_bv (ws := wsG2)
          (t := ((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64))
          (idx := fs'.length + 2) ht2n (by omega) (by omega) (by omega) (by fperm hws2)
        clear hws2; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ⟨fp, Rf2, hRf2, ?_⟩; clear hRf2 Rf2; sym => fsteps_nogrp; ftactic =>
          rename_i mG3 hmG3
          have hws3 := sfArray64_unfocus_pair_bv (ws := wsG2)
            (by fperm hmG3 :
              (cell64 (stkG + ((((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64))
                 <<< (1 : Nat)) * (8 : BitVec 64)) fp ⋆
               cell64 (stkG + (((((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64))
                 <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) 0#64 ⋆
               SfStkPairRest stkG wsG2 (fs'.length + 2) _) mG3)
            ht2n (by omega) (by omega) (by omega)
          obtain ⟨hltM, hInv3⟩ := sfExpr_push2_inv hrgG hskG hcPosG hcLeG hfitG hwlG hsLeG hsFitG
            htopSub hwsOkG hfs'Live hComp rfl ⟨fp, ap, hcA, hfL, haL⟩ haL hfL hsnG hV1
            (by fperm hws3)
          exact hJch _ mG3 (by rw [wp_jump]; exact hPushDone _ mG3 rfl hltM hInv3)
  | lam n t bd bi | forallE n t bd bi =>
    dsimp only [sfCompTag32] at hTag32
    obtain ⟨np, tp, bp, hcLF, hnL, htL, hbL⟩ := hcurLive
    obtain ⟨Rb1, hRb1⟩ := comp_field_cell hinvG1 hcLF (i := 2) (by simp) (by decide)
    have hNe5 : (hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 5#32 := by rw [hTag32]; decide
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jch1, ⟨⟩⟩ ⟨hJch1, _⟩
      rintro ⟨_Jlf, ⟨⟩⟩ ⟨hJlf, _⟩
      have hRunLF : _Jlf () mG1 := by
        refine hJlf () mG1 ?_; clear hJlf
        have hmF1 := sfArray64_focus_pair_bv (ws := wsG1)
          (t := (top - (1 : BitVec 64)) + (1 : BitVec 64)) (idx := fs'.length + 1)
          ht1n (by omega) (by omega) (by omega) (by fperm hws1)
        clear hws1; sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]; refine ⟨bp, Rb1, hRb1, ?_⟩
          clear hRb1 Rb1; sym => fsteps_nogrp; ftactic =>
            rename_i mG2 hmG2
            let wsG2 := (wsG1.set (2 * (fs'.length + 1)) bp).set (2 * (fs'.length + 1) + 1) 0#64
            have hwl2 : wsG2.length = 2 * capG.toNat := by simp [wsG2, hwl1]
            have hws2 := sfArray64_unfocus_pair_bv (ws := wsG1)
              (by fperm hmG2 :
                (cell64 (stkG + (((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1 : Nat)) *
                   (8 : BitVec 64)) bp ⋆
                 cell64 (stkG + ((((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1 : Nat)) +
                   (1 : BitVec 64)) * (8 : BitVec 64)) 0#64 ⋆
                 SfStkPairRest stkG wsG1 (fs'.length + 1) _) mG2)
              ht1n (by omega) (by omega) (by omega)
            clear hmG2
            have hinvG2 := sfExpr_liveAt hFr hSub0 hV1 hsnG
              (R := array64 stkG wsG2 ⋆
                region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat) ⋆
                lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1)
              (by fperm hws2)
            obtain ⟨Rt2, hRt2⟩ := comp_field_cell hinvG2 hcLF (i := 1) (by simp) (by decide)
            have hmF2 := sfArray64_focus_pair_bv (ws := wsG2)
              (t := ((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64))
              (idx := fs'.length + 2) ht2n (by omega) (by omega) (by omega) (by fperm hws2)
            clear hws2; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ⟨tp, Rt2, hRt2, ?_⟩; clear hRt2 Rt2; sym => fsteps_nogrp; ftactic =>
              rename_i mG3 hmG3
              have hws3 := sfArray64_unfocus_pair_bv (ws := wsG2)
                (by fperm hmG3 :
                  (cell64 (stkG + ((((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64))
                     <<< (1 : Nat)) * (8 : BitVec 64)) tp ⋆
                   cell64 (stkG + (((((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64))
                     <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) 0#64 ⋆
                   SfStkPairRest stkG wsG2 (fs'.length + 2) _) mG3)
                ht2n (by omega) (by omega) (by omega)
              obtain ⟨hltM, hInv3⟩ := sfExpr_push2_inv hrgG hskG hcPosG hcLeG hfitG hwlG hsLeG
                hsFitG htopSub hwsOkG hfs'Live hComp rfl ⟨np, tp, bp, hcLF, hnL, htL, hbL⟩ hbL htL
                hsnG hV1 (by fperm hws3)
              exact hJch1 _ mG3 (by
                rw [wp_jump]
                exact hJch _ mG3 (by rw [wp_jump]; exact hPushDone _ mG3 rfl hltM hInv3))
      clear hJlf; sym => fsteps_nogrp
  | letE n t v bd nd =>
    dsimp only [sfCompTag32] at hTag32
    obtain ⟨np, tp, vp, bp, hcL, hnL, htL, hvL, hbL⟩ := hcurLive
    obtain ⟨Rb1, hRb1⟩ := comp_field_cell hinvG1 hcL (i := 3) (by simp) (by decide)
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jch1, ⟨⟩⟩ ⟨hJch1, _⟩
      rintro ⟨_Jlf, ⟨⟩⟩ ⟨hJlf, _⟩; clear hJlf
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_Jch2, ⟨⟩⟩ ⟨hJch2, _⟩
        have hmF1 := sfArray64_focus_pair_bv (ws := wsG1)
          (t := (top - (1 : BitVec 64)) + (1 : BitVec 64)) (idx := fs'.length + 1)
          ht1n (by omega) (by omega) (by omega) (by fperm hws1)
        clear hws1; sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]; refine ⟨bp, Rb1, hRb1, ?_⟩
          clear hRb1 Rb1; sym => fsteps_nogrp; ftactic =>
            rename_i mG2 hmG2
            let wsG2 := (wsG1.set (2 * (fs'.length + 1)) bp).set (2 * (fs'.length + 1) + 1) 0#64
            have hwl2 : wsG2.length = 2 * capG.toNat := by simp [wsG2, hwl1]
            have hws2 := sfArray64_unfocus_pair_bv (ws := wsG1)
              (by fperm hmG2 :
                (cell64 (stkG + (((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1 : Nat)) *
                   (8 : BitVec 64)) bp ⋆
                 cell64 (stkG + ((((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1 : Nat)) +
                   (1 : BitVec 64)) * (8 : BitVec 64)) 0#64 ⋆
                 SfStkPairRest stkG wsG1 (fs'.length + 1) _) mG2)
              ht1n (by omega) (by omega) (by omega)
            clear hmG2
            have hinvG2 := sfExpr_liveAt hFr hSub0 hV1 hsnG
              (R := array64 stkG wsG2 ⋆
                region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat) ⋆
                lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1)
              (by fperm hws2)
            obtain ⟨Rv2, hRv2⟩ := comp_field_cell hinvG2 hcL (i := 2) (by simp) (by decide)
            have hmF2 := sfArray64_focus_pair_bv (ws := wsG2)
              (t := ((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64))
              (idx := fs'.length + 2) ht2n (by omega) (by omega) (by omega) (by fperm hws2)
            clear hws2; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ⟨vp, Rv2, hRv2, ?_⟩; clear hRv2 Rv2; sym => fsteps_nogrp; ftactic =>
              rename_i mG3 hmG3
              let wsG3 := (wsG2.set (2 * (fs'.length + 2)) vp).set (2 * (fs'.length + 2) + 1) 0#64
              have hwl3 : wsG3.length = 2 * capG.toNat := by simp [wsG3, hwl2]
              have hws3 := sfArray64_unfocus_pair_bv (ws := wsG2)
                (by fperm hmG3 :
                  (cell64 (stkG + ((((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64))
                     <<< (1 : Nat)) * (8 : BitVec 64)) vp ⋆
                   cell64 (stkG + (((((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64))
                     <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) 0#64 ⋆
                   SfStkPairRest stkG wsG2 (fs'.length + 2) _) mG3)
                ht2n (by omega) (by omega) (by omega)
              clear hmG3
              have hinvG3 := sfExpr_liveAt hFr hSub0 hV1 hsnG
                (R := array64 stkG wsG3 ⋆
                  region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat) ⋆
                  lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1)
                (by fperm hws3)
              obtain ⟨Rt3, hRt3⟩ := comp_field_cell hinvG3 hcL (i := 1) (by simp) (by decide)
              have hmF3 := sfArray64_focus_pair_bv (ws := wsG3)
                (t := (((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64)) +
                  (1 : BitVec 64)) (idx := fs'.length + 3) ht3n (by omega) (by omega) (by omega)
                (by fperm hws3)
              clear hws3; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ⟨tp, Rt3, hRt3, ?_⟩; clear hRt3 Rt3; sym => fsteps_nogrp; ftactic =>
                rename_i mG4 hmG4
                have hws4 := sfArray64_unfocus_pair_bv (ws := wsG3)
                  (by fperm hmG4 :
                    (cell64 (stkG + (((((top - (1 : BitVec 64)) + (1 : BitVec 64)) +
                       (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1 : Nat)) * (8 : BitVec 64)) tp ⋆
                     cell64 (stkG + ((((((top - (1 : BitVec 64)) + (1 : BitVec 64)) +
                       (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1 : Nat)) + (1 : BitVec 64)) *
                       (8 : BitVec 64)) 0#64 ⋆
                     SfStkPairRest stkG wsG3 (fs'.length + 3) _) mG4)
                  ht3n (by omega) (by omega) (by omega)
                obtain ⟨hltM, hInv4⟩ := sfExpr_push3_inv hrgG hskG hcPosG hcLeG hfitG hwlG hsLeG
                  hsFitG htopSub hwsOkG hfs'Live hComp rfl ⟨np, tp, vp, bp, hcL, hnL, htL, hvL, hbL⟩
                  hbL hvL htL hsnG hV1 (by fperm hws4)
                exact hJch2 _ mG4 (by
                  rw [wp_jump]; exact hJch1 _ mG4 (by
                    rw [wp_jump]; exact hJch _ mG4 (by
                      rw [wp_jump]; exact hPushDone _ mG4 rfl hltM hInv4)))
  | mdata md inner =>
    dsimp only [sfCompTag32] at hTag32
    obtain ⟨mp, ep, hcM, hmdL, heL⟩ := hcurLive
    obtain ⟨Re1, hRe1⟩ := comp_field_cell hinvG1 hcM (i := 1) (by simp) (by decide)
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jch1, ⟨⟩⟩ ⟨hJch1, _⟩
      rintro ⟨_Jlf, ⟨⟩⟩ ⟨hJlf, _⟩; clear hJlf
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_Jch2, ⟨⟩⟩ ⟨hJch2, _⟩
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jch3, ⟨⟩⟩ ⟨hJch3, _⟩
          have hmF1 := sfArray64_focus_pair_bv (ws := wsG1)
            (t := (top - (1 : BitVec 64)) + (1 : BitVec 64)) (idx := fs'.length + 1)
            ht1n (by omega) (by omega) (by omega) (by fperm hws1)
          clear hws1; sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ⟨ep, Re1, hRe1, ?_⟩; clear hRe1 Re1; sym => fsteps_nogrp; ftactic =>
              rename_i mG2 hmG2
              have hws2 := sfArray64_unfocus_pair_bv (ws := wsG1)
                (by fperm hmG2 :
                  (cell64 (stkG + (((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1 : Nat)) *
                     (8 : BitVec 64)) ep ⋆
                   cell64 (stkG + ((((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1 : Nat)) +
                     (1 : BitVec 64)) * (8 : BitVec 64)) 0#64 ⋆
                   SfStkPairRest stkG wsG1 (fs'.length + 1) _) mG2)
                ht1n (by omega) (by omega) (by omega)
              obtain ⟨hltM, hInv2⟩ := sfExpr_push1_inv hrgG hskG hcPosG hcLeG hfitG hwlG hsLeG
                hsFitG htopSub hwsOkG hfs'Live hComp rfl ⟨mp, ep, hcM, hmdL, heL⟩ heL hsnG hV1
                (by fperm hws2)
              exact hJch3 _ mG2 (by
                rw [wp_jump]; exact hJch2 _ mG2 (by
                  rw [wp_jump]; exact hJch1 _ mG2 (by
                    rw [wp_jump]; exact hJch _ mG2 (by
                      rw [wp_jump]; exact hPushDone _ mG2 rfl hltM hInv2))))
  | proj sn idx inner =>
    dsimp only [sfCompTag32] at hTag32
    obtain ⟨sp, ip, ep, hcP, hsnL, hidxL, heL⟩ := hcurLive
    obtain ⟨Re2, hRe2⟩ := comp_field_cell hinvG1 hcP (i := 2) (by simp) (by decide)
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jch1, ⟨⟩⟩ ⟨hJch1, _⟩
      rintro ⟨_Jlf, ⟨⟩⟩ ⟨hJlf, _⟩; clear hJlf
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_Jch2, ⟨⟩⟩ ⟨hJch2, _⟩
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jch3, ⟨⟩⟩ ⟨hJch3, _⟩
          have hmF1 := sfArray64_focus_pair_bv (ws := wsG1)
            (t := (top - (1 : BitVec 64)) + (1 : BitVec 64)) (idx := fs'.length + 1)
            ht1n (by omega) (by omega) (by omega) (by fperm hws1)
          clear hws1; sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ⟨ep, Re2, hRe2, ?_⟩; clear hRe2 Re2; sym => fsteps_nogrp; ftactic =>
              rename_i mG2 hmG2
              have hws2 := sfArray64_unfocus_pair_bv (ws := wsG1)
                (by fperm hmG2 :
                  (cell64 (stkG + (((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1 : Nat)) *
                     (8 : BitVec 64)) ep ⋆
                   cell64 (stkG + ((((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1 : Nat)) +
                     (1 : BitVec 64)) * (8 : BitVec 64)) 0#64 ⋆
                   SfStkPairRest stkG wsG1 (fs'.length + 1) _) mG2)
                ht1n (by omega) (by omega) (by omega)
              obtain ⟨hltM, hInv2⟩ := sfExpr_push1_inv hrgG hskG hcPosG hcLeG hfitG hwlG hsLeG
                hsFitG htopSub hwsOkG hfs'Live hComp rfl ⟨sp, ip, ep, hcP, hsnL, hidxL, heL⟩ heL
                hsnG hV1 (by fperm hws2)
              exact hJch3 _ mG2 (by
                rw [wp_jump]; exact hJch2 _ mG2 (by
                  rw [wp_jump]; exact hJch1 _ mG2 (by
                    rw [wp_jump]; exact hJch _ mG2 (by
                      rw [wp_jump]; exact hPushDone _ mG2 rfl hltM hInv2))))

private theorem sfExpr_comp_ins_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt e vis cap stk top cur : BitVec 64} {H : LkHeapMap} {ex : LkExpr}
    {fs' : List (BitVec 64 × LkExpr × Bool)} {regs0 regs : List RegionEntry}
    {live0 liveBase : AllocMap} {Extra : Mem 64 → Prop} {mR mL : Mem 64}
    {sCap visAC : Nat} {ws : List (BitVec 64)} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {hdr : LeanObjHdr}
    {Jbrk L Jcont J0 J1 J2 J3 : Cont [i64, i64, i64, i32]}
    {Jcomp Jlam : Cont []} {Jwm : Cont [i32, i64]} {Jproj : Cont [i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hFr : SfLiveHeapInFrame rt H live0 mR)
    (hSub0 : ∀ p c, live0 p = some c → liveBase p = some c)
    (hgeom : SameRegionsGeom regs0 regs) (hstk : stk ≠ 0#64)
    (hcapPos : 32 ≤ cap.toNat) (hcapLe : cap.toNat ≤ 0x01000000)
    (hwsLen : ws.length = 2 * cap.toNat) (hsCapLe : 16 * cap.toNat ≤ sCap)
    (hsCapFit : sCap ≤ 2 ^ 64) (htopSub : (top - (1 : BitVec 64)).toNat = fs'.length)
    (hfs'Le : fs'.length ≤ cap.toNat) (hwsOk' : sfExprStkWordsOk fs' ws)
    (hcurLive : LiveExprIn H cur ex) (hComp : SfExprIsComp ex)
    (hTagC : (hdr.toWord >>> (56 : Nat)).setWidth 32 = sfCompTag32 ex)
    (hfs'Live : ∀ fr ∈ fs', LiveExprIn H fr.1 fr.2.1 ∧ (fr.2.2 = true → SfExprIsComp fr.2.1))
    (hstkNone : sfHmapLive visE visAC liveBase stk = none)
    (hVOk : SfVisOk liveBase visE visCap visLen visEs visAC)
    (hmL : (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
      array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
      lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
      Extra ⋆ Eq mR) mL)
    (hFail : ∀ (errR : BitVec 32) (rgF : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mF : Mem 64),
        SameRegionsGeom regs0 rgF → sfHmapLive vE' vAC' liveBase stk = none →
        SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt rgF (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
         array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         Extra ⋆ Eq mR) mF →
        Jbrk (cap, stk, top - (1 : BitVec 64), errR, ()) mF)
    (hPushDone : ∀ (st' : List (BitVec 64 × LkExpr × Bool) × BitVec 64 × BitVec 64 × BitVec 64 ×
        BitVec 32) (ml' : Mem 64),
        st'.2.2.2.2 = 0#32 →
        sfExprStkMeasure st'.1 + 1 < sfExprStkMeasure (fs' ++ [(cur, ex, false)]) + 1 →
        SfExprLoopInv rt vis H regs0 liveBase Extra mR st' ml' →
        J3 (st'.2.1, st'.2.2.1, st'.2.2.2.1, 0#32, ()) ml') :
    wp Γ Q X (sfExprCompInsExpr rt e vis Jbrk L Jcont J0 J1 J2 J3 Jcomp Jlam Jwm Jproj
      cap stk top cur hdr.toWord) mL := by
  dsimp only [sfExprCompInsExpr, sfExprCompExpr, sfExprTagDispatchExpr, sfExprIterExpr,
    kTE, kFE, kL0E, kL0E32, kLetE, kLoadE, kCallE, kJnzTE, kJnzEE, kGrpB0E, kGrpEE,
    kSkipStoreE, kSkipLoadE, lk_expr_check_structural_body, Blocks.get]
  apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
  refine sfExpr_vis_insert_stk hVOk hstkNone (by fperm hmL)
    fun ok1 rg1 vE1 vC1 vL1 vEs1 vAC1 m1 hg1 hV1 hsn1 hm1 => ?_
  by_cases hok1 : ok1 = 0#64
  · subst hok1
    have hJ := hFail 15#32 rg1 vE1 vC1 vL1 vEs1 vAC1 m1 (sf_geom_trans hgeom hg1) hsn1 hV1
      (by fperm hm1)
    sym => fsteps_nogrp; ftactic => exact hJ
  · sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jgrow, ⟨⟩⟩ ⟨hJgrow, _⟩
      have hPush : ∀ (capG stkG : BitVec 64) (rgG : List RegionEntry) (sCapG : Nat)
          (wsG : List (BitVec 64)) (mG : Mem 64),
          SameRegionsGeom regs0 rgG → stkG ≠ 0#64 → 32 ≤ capG.toNat →
          capG.toNat ≤ 0x01000000 → fs'.length + 4 ≤ capG.toNat →
          wsG.length = 2 * capG.toNat → 16 * capG.toNat ≤ sCapG → sCapG ≤ 2 ^ 64 →
          sfExprStkWordsOk fs' wsG → sfHmapLive vE1 vAC1 liveBase stkG = none →
          (MultiHeapInv rt rgG
            (AllocMap.insert (sfHmapLive vE1 vAC1 liveBase) stkG sCapG) ⋆
            array64 stkG wsG ⋆
            region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat) ⋆
            lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1 ⋆
            Extra ⋆ Eq mR) mG →
          _Jgrow (capG, stkG, 0#32, ()) mG := by
        intro capG stkG rgG sCapG wsG mG hrgG hskG hcPosG hcLeG hfitG hwlG hsLeG hsFitG
          hwsOkG hsnG hmG
        refine hJgrow (capG, stkG, 0#32, ()) mG ?_; clear hJgrow
        have hmF0 := sfArray64_focus_pair_bv (t := top - (1 : BitVec 64)) (ws := wsG)
          (idx := fs'.length) htopSub (by omega) (by omega) (by omega) (by fperm hmG)
        clear hmG hm1 hmL; sym => fsteps_nogrp; ftactic =>
          rename_i mG1 hmG1
          have hws1 := sfArray64_unfocus_pair_bv (ws := wsG)
            (by fperm hmG1 :
              (cell64 (stkG + ((top - (1 : BitVec 64)) <<< (1 : Nat)) * (8 : BitVec 64)) cur ⋆
               cell64 (stkG + (((top - (1 : BitVec 64)) <<< (1 : Nat)) + (1 : BitVec 64)) *
                 (8 : BitVec 64)) 1#64 ⋆
               SfStkPairRest stkG wsG fs'.length _) mG1)
            htopSub (by omega) (by omega) (by omega)
          clear hmG1
          have hSub := sfExpr_comp_push_wp (Q := Q) (X := X) (e := e) (cap := cap) (stk := stk)
            (hdr := hdr) (Jbrk := Jbrk) (L := L) (Jcont := Jcont) (J0 := J0) (J1 := J1) (J2 := J2)
            (J3 := J3) (Jcomp := Jcomp) (Jlam := Jlam) (Jwm := Jwm) (Jproj := Jproj)
            (Jgrow := _Jgrow)
            hGet hFr hSub0 hrgG hskG hcPosG hcLeG hfitG hwlG hsLeG hsFitG htopSub
            hwsOkG hcurLive hComp hTagC hfs'Live hsnG hV1 (by fperm hws1) hPushDone
          dsimp only [sfExprCompPushExpr, sfExprCompInsExpr, sfExprCompExpr, sfExprTagDispatchExpr,
            sfExprIterExpr, kTE, kFE, kL0E, kL0E32, kLetE, kLoadE, kCallE, kJnzTE, kJnzEE,
            kGrpB0E, kGrpEE, kSkipStoreE, kSkipLoadE, lk_expr_check_structural_body,
            Blocks.get] at hSub
          exact hSub
      obtain ⟨hGA0, hGA1, hncNat, hN1, hN2F, hN2T⟩ :=
        sfExpr_grow_arith hcapPos hcapLe htopSub hfs'Le
      by_cases hGrow : fs'.length + 4 ≤ cap.toNat
      · have hNoGrow := hGA0 hGrow
        have hJ := hPush cap stk rg1 sCap ws m1 (sf_geom_trans hgeom hg1) hstk hcapPos hcapLe
          hGrow hwsLen hsCapLe hsCapFit hwsOk' hsn1 (by fperm hm1)
        clear hJgrow; sym => fsteps_nogrp; ftactic => exact hJ
      · have hDoGrow := hGA1 hGrow
        by_cases hNcapOk : 2 * cap.toNat ≤ 0x01000000
        · have hN2 := hN2F hNcapOk; sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
            refine sfArray64_realloc_step hstk (by omega) (by rw [hncNat]; omega)
              (by rw [hncNat]; omega) hwsLen hsCapLe hsCapFit hsn1 (by fperm hm1)
              fun np mR1 hresR => ?_
            rcases hresR with ⟨rfl, hmR1⟩ |
                ⟨rg2, newCap, ws', hg2, hnp0, hncLe, hncFit, hnpNone, hws'Len, htake, hmR1⟩
            · have hJ := hFail 15#32 rg1 vE1 vC1 vL1 vEs1 vAC1 mR1 (sf_geom_trans hgeom hg1) hsn1
                hV1 (by fperm hmR1)
              clear hJgrow hmR1 hm1 hmL; sym => fsteps_nogrp; ftactic => exact hJ
            · have hJ := hPush (cap <<< (1 : Nat)) np rg2 newCap ws' mR1
                (sf_geom_trans (sf_geom_trans hgeom hg1) hg2) hnp0 (by rw [hncNat]; omega)
                (by rw [hncNat]; omega) (by rw [hncNat]; omega) hws'Len hncLe hncFit
                (sfExprStkWordsOk_of_take hwsOk' hwsLen (by rw [hws'Len, hncNat]; omega) htake)
                hnpNone (by fperm hmR1)
              clear hJgrow; sym => fsteps_nogrp; ftactic => exact hJ
        · have hN2 := hN2T hNcapOk
          have hJ := hFail 15#32 rg1 vE1 vC1 vL1 vEs1 vAC1 m1 (sf_geom_trans hgeom hg1) hsn1 hV1
            (by fperm hm1)
          clear hJgrow hm1 hmL; sym => fsteps_nogrp; ftactic => exact hJ

theorem sfExpr_comp_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt e vis cap stk top cur : BitVec 64} {H : LkHeapMap} {ex : LkExpr}
    {fs' : List (BitVec 64 × LkExpr × Bool)} {regs0 regs : List RegionEntry}
    {live0 liveBase : AllocMap} {Extra : Mem 64 → Prop} {mR mL : Mem 64}
    {sCap visAC : Nat} {ws : List (BitVec 64)} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {hdr : LeanObjHdr}
    {Jbrk L Jcont J0 J1 J2 J3 : Cont [i64, i64, i64, i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hFr : SfLiveHeapInFrame rt H live0 mR)
    (hSub0 : ∀ p c, live0 p = some c → liveBase p = some c)
    (hgeom : SameRegionsGeom regs0 regs) (hstk : stk ≠ 0#64)
    (hcapPos : 32 ≤ cap.toNat) (hcapLe : cap.toNat ≤ 0x01000000)
    (hwsLen : ws.length = 2 * cap.toNat) (hsCapLe : 16 * cap.toNat ≤ sCap)
    (hsCapFit : sCap ≤ 2 ^ 64) (htopSub : (top - (1 : BitVec 64)).toNat = fs'.length)
    (hfs'Le : fs'.length ≤ cap.toNat) (hwsOk' : sfExprStkWordsOk fs' ws)
    (hcurLive : LiveExprIn H cur ex) (hComp : SfExprIsComp ex)
    (hmHdr : ∃ Rh, (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ Rh) mL)
    (hfs'Live : ∀ fr ∈ fs', LiveExprIn H fr.1 fr.2.1 ∧ (fr.2.2 = true → SfExprIsComp fr.2.1))
    (hstkNone : sfHmapLive visE visAC liveBase stk = none)
    (hVOk : SfVisOk liveBase visE visCap visLen visEs visAC)
    (hmL : (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
      array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
      lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆
      Extra ⋆ Eq mR) mL)
    (hFail : ∀ (errR : BitVec 32) (rgF : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mF : Mem 64),
        SameRegionsGeom regs0 rgF → sfHmapLive vE' vAC' liveBase stk = none →
        SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt rgF (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
         array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         Extra ⋆ Eq mR) mF →
        Jbrk (cap, stk, top - (1 : BitVec 64), errR, ()) mF)
    (hPushDone : ∀ (st' : List (BitVec 64 × LkExpr × Bool) × BitVec 64 × BitVec 64 × BitVec 64 ×
        BitVec 32) (ml' : Mem 64),
        st'.2.2.2.2 = 0#32 →
        sfExprStkMeasure st'.1 + 1 < sfExprStkMeasure (fs' ++ [(cur, ex, false)]) + 1 →
        SfExprLoopInv rt vis H regs0 liveBase Extra mR st' ml' →
        J3 (st'.2.1, st'.2.2.1, st'.2.2.2.1, 0#32, ()) ml') :
    wp Γ Q X (sfExprCompExpr rt e vis Jbrk L Jcont J0 J1 J2 J3 cap stk top cur hdr.toWord) mL := by
  dsimp only [sfExprCompExpr, sfExprTagDispatchExpr, sfExprIterExpr, kTE, kFE, kL0E, kL0E32,
    kLetE, kLoadE, kCallE, kJnzTE, kJnzEE, kGrpB0E, kGrpEE, kSkipStoreE, kSkipLoadE,
    lk_expr_check_structural_body, Blocks.get]
  have hinvL := sfExpr_liveAt hFr hSub0 hVOk hstkNone (R := array64 stk ws ⋆
    region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
    lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC)
    (by fperm hmL)
  obtain ⟨_, _, hdrB, objsB, scB, RB, hcB, _, hothB, hcsB, _, hmEB⟩ :=
    liveExpr_base_e hinvL hcurLive
  obtain ⟨Rh, hmRh⟩ := hmHdr
  have hHdrEq : hdr = hdrB := hdr_eq_of_atPtr_c hmRh (by fperm hmEB)
  subst hHdrEq
  have hF := hdr_fields_c hdr
  have hTagInfo : sfCompTagMatch ex hdr.tag objsB.length scB.length := by
    have mkT : ∀ {t : Nat} {os : List (BitVec 64)} {s : List UInt8},
        LkTwoZoneCtor H LkPersistMap.empty cur t os s →
        hdr.tag.toNat = t ∧ objsB.length = os.length ∧ scB.length = s.length := by
      intro t os s hc0
      rcases hcB with ⟨_, _, ⟨o1, ho1, ht1, _, hp1⟩ | ⟨_, hp1, _⟩⟩
      · rcases hc0 with ⟨_, _, ⟨o2, ho2, ht2, _, hp2⟩ | ⟨_, hp2, _⟩⟩
        · rw [ho1] at ho2; injection ho2 with hEq; subst hEq
          rw [hp1] at hp2; injection hp2 with hos hsc; subst hos hsc
          exact ⟨by omega, rfl, rfl⟩
        · cases hp2
      · cases hp1
    cases ex with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => cases hComp
    | app _ _ =>
      rcases hcurLive with ⟨_, _, hc0, _⟩; obtain ⟨ht, ho, hs⟩ := mkT hc0
      exact ⟨BitVec.eq_of_toNat_eq ht, ho, by simp [hs, scalarToBytes, Ty.bytes, Ty.size]⟩
    | lam _ _ _ _ =>
      rcases hcurLive with ⟨_, _, _, hc0, _⟩; obtain ⟨ht, ho, hs⟩ := mkT hc0
      exact ⟨BitVec.eq_of_toNat_eq ht, ho, by simp [hs, scalarToBytes, Ty.bytes, Ty.size]⟩
    | forallE _ _ _ _ =>
      rcases hcurLive with ⟨_, _, _, hc0, _⟩; obtain ⟨ht, ho, hs⟩ := mkT hc0
      exact ⟨BitVec.eq_of_toNat_eq ht, ho, by simp [hs, scalarToBytes, Ty.bytes, Ty.size]⟩
    | letE _ _ _ _ _ =>
      rcases hcurLive with ⟨_, _, _, _, hc0, _⟩; obtain ⟨ht, ho, hs⟩ := mkT hc0
      exact ⟨BitVec.eq_of_toNat_eq ht, ho, by simp [hs, scalarToBytes, Ty.bytes, Ty.size]⟩
    | mdata _ _ =>
      rcases hcurLive with ⟨_, _, hc0, _⟩; obtain ⟨ht, ho, hs⟩ := mkT hc0
      exact ⟨BitVec.eq_of_toNat_eq ht, ho, by simp [hs, scalarToBytes, Ty.bytes, Ty.size]⟩
    | proj _ _ _ =>
      rcases hcurLive with ⟨_, _, _, hc0, _⟩; obtain ⟨ht, ho, hs⟩ := mkT hc0
      exact ⟨BitVec.eq_of_toNat_eq ht, ho, by simp [hs, scalarToBytes, Ty.bytes, Ty.size]⟩
  obtain ⟨hOthOk, hCsOk⟩ := sfComp_hdr_ok hComp hothB hcsB hTagInfo
  have hT32 : (hdr.toWord >>> (56 : Nat)).setWidth 32 = hdr.tag.setWidth 32 := hF.1
  have hTagC : (hdr.toWord >>> (56 : Nat)).setWidth 32 = sfCompTag32 ex := by
    cases ex with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => cases hComp
    | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
      rw [hT32, hTagInfo.1]; rfl
  have hObjsPos : 0 < objsB.length := by
    cases ex with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => cases hComp
    | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
      have := hTagInfo.2.1; omega
  clear hTagInfo hF hmRh Rh hmEB RB hothB hcsB
  rintro ⟨_Jcomp, ⟨⟩⟩ ⟨hJcomp, _⟩
  have hRunComp : _Jcomp () mL := by
    refine hJcomp () mL ?_; clear hJcomp
    rintro ⟨_Jwm, ⟨⟩⟩ ⟨hJwm, _⟩
    have hRunWM : _Jwm (sfCompWantO ex, sfCompMinSz ex, ()) mL := by
      refine hJwm _ mL ?_; clear hJwm
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_Jlam, ⟨⟩⟩ ⟨hJlam, _⟩
        have hAfterLam : _Jlam () mL := by
          refine hJlam () mL ?_; clear hJlam
          rintro ⟨_Jproj, ⟨⟩⟩ ⟨hJproj, _⟩
          have hAfterProj : _Jproj (0#32, ()) mL := by
            refine hJproj (0#32, ()) mL ?_; clear hJproj
            have hSub := sfExpr_comp_ins_wp (Q := Q) (X := X) (e := e) (hdr := hdr)
              (Jbrk := Jbrk) (L := L) (Jcont := Jcont) (J0 := J0) (J1 := J1) (J2 := J2) (J3 := J3)
              (Jcomp := _Jcomp) (Jlam := _Jlam) (Jwm := _Jwm) (Jproj := _Jproj)
              hRealloc hIns hGet hFr hSub0 hgeom hstk hcapPos hcapLe hwsLen hsCapLe hsCapFit
              htopSub hfs'Le hwsOk' hcurLive hComp hTagC hfs'Live hstkNone hVOk hmL hFail hPushDone
            dsimp only [sfExprCompInsExpr, sfExprCompExpr, sfExprTagDispatchExpr, sfExprIterExpr,
              kTE, kFE, kL0E, kL0E32, kLetE, kLoadE, kCallE, kJnzTE, kJnzEE, kGrpB0E, kGrpEE,
              kSkipStoreE, kSkipLoadE, lk_expr_check_structural_body, Blocks.get] at hSub
            exact hSub
          clear hJproj
          cases ex with
          | proj sn idx inner =>
            rcases hcurLive with ⟨sp, ip, ep, hcP, _, hnP, _⟩
            have ht11 : (hdr.toWord >>> (56 : Nat)).setWidth 32 = 11#32 := hTagC
            obtain ⟨R0p, hR0p⟩ := comp_field_cell hinvL hcP (i := 0) (by simp) (by decide)
            obtain ⟨R1p, hR1p⟩ := comp_field_cell hinvL hcP (i := 1) (by simp) (by decide)
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ⟨sp, R0p, hR0p, ?_⟩; clear hR0p R0p
              by_cases hsp0 : sp = 0#64
              · subst hsp0
                have hJ := hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk
                  hmL
                sym => fsteps_nogrp; ftactic => exact hJ
              · sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine ⟨ip, R1p, hR1p, ?_⟩; clear hR1p R1p
                  rintro ⟨_Jpm, ⟨⟩⟩ ⟨hJpm, _⟩
                  have hAfterPm : _Jpm (0#32, ()) mL :=
                    hJpm (0#32, ()) mL (by rw [wp_jump]; exact hAfterProj)
                  clear hJpm
                  by_cases hscP : (ip &&& 1#64) = 0#64
                  · have hnsP : isTaggedScalar ip = false :=
                      (isTaggedScalar_false_iff_and1_eq ip).mpr hscP
                    obtain ⟨hip0, phdr, mpAlloc, mpSize, mpD, limbs, Rp, hptag, hmpD0, hposL,
                      hszEq, hmMpz⟩ := liveMpz_props_e hinvL hnP hnsP
                    have hpF := hdr_fields_c phdr
                    have hpT32 : (phdr.toWord >>> (56 : Nat)).setWidth 32 = 250#32 := by
                      rw [hpF.1, hptag]; rfl
                    have hmMpzH : (cell64 ip phdr.toWord ⋆
                        cell (t := i32) (ip + 8#64) mpAlloc ⋆
                        cell (t := i32) (ip + 12#64) mpSize ⋆
                        cell64 (ip + 16#64) mpD ⋆ array64 mpD limbs ⋆ Rp) mL := hmMpz
                    have hPackP := And.intro trivial hmL; clear hmL hmMpz
                    sym => fsteps_nogrp <;> ftactic =>
                      first
                      | exact hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone
                          hVOk hPackP.2
                      | (have hmL := hPackP.2; clear hPackP
                         by_cases h1 : mpSize.sle 0#32 = true
                         · exact False.elim (by
                             unfold BitVec.sle at h1
                             have hle : mpSize.toInt ≤ 0 := of_decide_eq_true h1; omega)
                         · by_cases h2 : (0x0FFFFFFF#32 : BitVec 32).slt mpSize = true
                           · exact False.elim (by
                               unfold BitVec.slt at h2
                               have hgt : (0x0FFFFFFF#32 : BitVec 32).toInt < mpSize.toInt :=
                                 of_decide_eq_true h2; omega)
                           · have h1f := Bool.eq_false_iff.mpr h1
                             have h2f := Bool.eq_false_iff.mpr h2
                             obtain ⟨_, hleMax⟩ := bv32_sgt0_sleMax_c h1f h2f
                             obtain ⟨Rlast, hLast⟩ := array64_cell_at_e (base := mpD) (xs := limbs)
                               (i := limbs.length - 1) (by omega) (by omega) (by fperm hmMpzH)
                             rw [← mpz_last_idx_addr_c hszEq hposL (by omega)] at hLast
                             obtain ⟨R0m, hFirst⟩ := array64_cell_at_e (base := mpD) (xs := limbs)
                               (i := 0) (by omega) (by omega) (by fperm hmMpzH)
                             rw [show mpD + BitVec.ofNat 64 (0 * 8) = mpD by simp] at hFirst
                             have hPackL := And.intro (And.intro trivial hmL) hFirst
                             clear hmL hFirst
                             sym => fsteps_nogrp <;> ftactic =>
                               first
                               | exact hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom
                                   hstkNone hVOk hPackL.1.2
                               | (have hFirst := hPackL.2; have hmL := hPackL.1.2
                                  clear hPackL hLast hmMpzH
                                  sym => fsteps_nogrp <;> ftactic =>
                                    exact hFail 13#32 regs visE visCap visLen visEs visAC mL
                                      hgeom hstkNone hVOk hmL))
                  · sym => fsteps_nogrp
          | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => cases hComp
          | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ | mdata _ _ =>
            dsimp only [sfCompTag32] at hTagC
            have hNe11 : (hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 11#32 := by
              rw [hTagC]; decide
            sym => fsteps_nogrp
        clear hJlam
        cases ex with
        | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ =>
          dsimp only [sfCompTag32] at hTagC
          obtain ⟨R0n, hR0n⟩ := comp_field_cell hinvL hcB (i := 0) hObjsPos (by decide)
          rintro ⟨_JchkN, ⟨⟩⟩ ⟨hJchkN, _⟩
          have hRunChkN : _JchkN () mL := by
            refine hJchkN () mL ?_; clear hJchkN
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ⟨objsB[0]'hObjsPos, R0n, hR0n, ?_⟩
            by_cases hn0 : objsB[0]'hObjsPos = 0#64
            · have hJ := hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk hmL
              sym => fsteps_nogrp; ftactic => exact hJ
            · sym => fsteps_nogrp
          clear hJchkN; sym => fsteps_nogrp
        | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => cases hComp
        | app _ _ | mdata _ _ | proj _ _ _ =>
          dsimp only [sfCompTag32] at hTagC
          have hNe678 : (hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 6#32 ∧
              (hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 7#32 ∧
              (hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 8#32 := by
            rw [hTagC]; decide
          rintro ⟨_JchkN, ⟨⟩⟩ ⟨hJchkN, _⟩; clear hJchkN; sym => fsteps_nogrp
    clear hJwm
    cases ex with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => cases hComp
    | app _ _ | mdata _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ | proj _ _ _ =>
      dsimp only [sfCompTag32] at hTagC
      dsimp only [sfCompWantO, sfCompMinSz] at hRunWM
      sym => fsteps
  clear hJcomp
  cases ex with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => cases hComp
  | app _ _ | mdata _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ | proj _ _ _ =>
    dsimp only [sfCompTag32] at hTagC
    sym => fsteps_nogrp

end

#assert_std3 sfExpr_post_wp
#assert_std3 sfExpr_comp_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprComp
