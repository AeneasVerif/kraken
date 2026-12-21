/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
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
# Leaf Branch WPs for `lk_expr_check_structural` (`SingleFile/UnivArenaSnapWpExprLeaf`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
`100%` `#assert_std3`) compiled-C0 FrameCalc WPs for the 4 leaf branches of
`Env/Environment.lean:lk_expr_check_structural`:
`bvar` (`tag 0`), `lit` (`tag 9`, both `natVal` scalar/`LkMpz` and `strVal` `LkString`), `sort`
(`tag 3`, calling `sfLevelCheckWithVis0Spec`), and `const` (`tag 4`, full Floyd tortoise-and-hare
`LiveLevelListIn` loop calling `sfLevelCheckWithVis0Spec`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprLeaf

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
    throwError "SingleFile.UnivArenaSnapWpExprLeaf leaked arch imports: {arch.toList}"

private theorem liveCtor_csSz_ge_l {rt p : BitVec 64} {H : LkHeapMap} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {hdr : LeanObjHdr} {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hmH : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m) :
    8 + objs.length * 8 + sc.length ≤ hdr.csSz.toNat := by
  rcases hc with ⟨_, _, ⟨o, hoH, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · rcases hinv with ⟨F, hsep⟩
    obtain ⟨mC, mF, hu, hd, ⟨regs, live, rm, addrs, _, hdom, hwf, hmC⟩, hF⟩ := sep_iff.mp hsep
    have hcsWf := (hwf p o hoH).2.2.2.2.2.2.1 objs sc hpay
    have hmem : p ∈ addrs := (hdom p).mp ⟨o, hoH⟩
    have hmemAll : (lkHeapObjsMem H addrs ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ F)) m := by
      have t : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ F) m :=
        sep_iff.mpr ⟨mC, mF, hu, hd, hmC, hF⟩
      fperm t
    have hpull : ∀ (xs : List (BitVec 64)) (R0 : Mem 64 → Prop) (mx : Mem 64),
        p ∈ xs → (lkHeapObjsMem H xs ⋆ R0) mx → ∃ R1, (o.atPtr p ⋆ R1) mx := by
      intro xs; induction xs with
      | nil => intro _ _ hm; cases hm
      | cons a tl ih =>
        intro R0 mx hmemX hmx
        rcases List.mem_cons.mp hmemX with rfl | htl
        · unfold lkHeapObjsMem at hmx; rw [hoH] at hmx
          exact ⟨lkHeapObjsMem H tl ⋆ R0, by fperm hmx⟩
        · unfold lkHeapObjsMem at hmx
          cases ha : H a with
          | none =>
            rw [ha] at hmx
            obtain ⟨_, _, _, _, hF0, _⟩ := sep_iff.mp hmx
            obtain ⟨_, _, _, _, hF1, _⟩ := sep_iff.mp hF0; exact False.elim hF1
          | some oa =>
            rw [ha] at hmx; exact ih (oa.atPtr a ⋆ R0) mx htl (by fperm hmx)
    obtain ⟨R1, hR1⟩ := hpull addrs _ m hmem hmemAll
    dsimp only [LkHeapObj.atPtr] at hR1; rw [hpay] at hR1; dsimp only [LkObjPayload.atPtr] at hR1
    have c1 : (cell64 p o.hdr.toWord ⋆ (array64 (p + 8#64) objs ⋆
        bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
        region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
          (o.cap - (8 + objs.length * 8 + sc.length)) ⋆ R1)) m := by
      have t : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ (array64 (p + 8#64) objs ⋆
          bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
          region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
            (o.cap - (8 + objs.length * 8 + sc.length)) ⋆ R1)) m := by fperm hR1
      exact t
    have c2 : (cell64 p hdr.toWord ⋆ R) m := hmH
    have hwEq : o.hdr.toWord = hdr.toWord :=
      Option.some.inj ((loadVal_cell64 c1).symm.trans (loadVal_cell64 c2))
    have hEq : o.hdr = hdr := by
      have := congrArg LeanObjHdr.fromWord hwEq
      rwa [LeanObjHdr.fromWord_toWord, LeanObjHdr.fromWord_toWord] at this
    rw [← hEq]; exact hcsWf.1
  · cases hp

private theorem hdr_fields_l (hdr : LeanObjHdr) :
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

private theorem hdr_exact_arith_l {hdr : LeanObjHdr} {t o : BitVec 8} {minSz : Nat}
    (ht : hdr.tag = t) (ho : hdr.other = o) (hcs : minSz ≤ hdr.csSz.toNat)
    (hmin : minSz < 2 ^ 64) :
    (hdr.toWord >>> (56 : Nat)).setWidth 32 = t.setWidth 32 ∧
    ((hdr.toWord >>> (48 : Nat)) &&& 255#64).setWidth 32 = o.setWidth 32 ∧
    ((hdr.toWord >>> (32 : Nat)) &&& 65535#64).ult (BitVec.ofNat 64 minSz) = false := by
  have hF := hdr_fields_l hdr
  refine ⟨by rw [hF.1, ht], by rw [hF.2.1, ho], ?_⟩
  rw [hF.2.2]; unfold BitVec.ult
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.csSz.isLt; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmin]
  exact decide_eq_false (by omega)

private theorem bv32_sgt0_sleMax {x : BitVec 32}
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

private theorem mpz_last_idx_addr {mpD : BitVec 64} {mpSize : BitVec 32} {n : Nat}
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

public section

/-! ## 1. `LK_EXPR_BVAR` (`tag = 0`) Leaf Branch WP -/

theorem sfExpr_bvar_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt e vis cap stk top cur idxp : BitVec 64} {ex : LkExpr}
    {regs0 regs : List RegionEntry} {liveBase : AllocMap} {Extra : Mem 64 → Prop} {mR mL : Mem 64}
    {sCap visAC : Nat} {ws : List (BitVec 64)} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {hdr : LeanObjHdr}
    {R0 Rd : Mem 64 → Prop} {Jbrk L Jcont J0 : Cont [i64, i64, i64, i32]}
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hgeom : SameRegionsGeom regs0 regs)
    (hTag0 : hdr.tag = 0#8) (hOth1 : hdr.other = 1#8) (hCs24 : 24 ≤ hdr.csSz.toNat)
    (hR0 : (cell64 (cur + 8#64) idxp ⋆ R0) mL)
    (hRd : (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
      cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) ex.data ⋆ Rd) mL)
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
    (hPopJ0 : ∀ (rgC : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mC : Mem 64),
        SameRegionsGeom regs0 rgC → sfHmapLive vE' vAC' liveBase stk = none →
        SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt rgC (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
         array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         Extra ⋆ Eq mR) mC →
        J0 (cap, stk, top - (1 : BitVec 64), 0#32, ()) mC) :
    wp Γ Q X (sfExprBvarExpr rt e vis Jbrk L Jcont J0 cap stk top cur hdr.toWord) mL := by
  dsimp only [sfExprBvarExpr, sfExprTagDispatchExpr, sfExprIterExpr, kTE, kFE, kL0E, kL0E32,
    kLetE, kLoadE, kCallE, kJnzTE, kJnzEE, kGrpB0E, kGrpEE, kSkipStoreE, kSkipLoadE,
    lk_expr_check_structural_body, Blocks.get]
  obtain ⟨_, hOthW, hCsW⟩ := hdr_exact_arith_l hTag0 hOth1 hCs24 (by decide)
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨idxp, R0, by simpa using hR0, ?_⟩; clear hR0 R0
    by_cases hsc : (idxp &&& 1#64) = 0#64
    · have hJ := hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk hmL
      sym => fsteps_nogrp; ftactic => exact hJ
    · by_cases hge : (1048575#64 : BitVec 64).ule (idxp >>> (1 : Nat)) = true
      · have hJ := hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk hmL
        sym => fsteps_nogrp; ftactic => exact hJ
      · have hlt : (1048575#64 : BitVec 64).ule (idxp >>> (1 : Nat)) = false :=
          Bool.eq_false_iff.mpr hge
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
          refine ⟨hdr, ex.data, Rd, hRd, ?_⟩; clear hRd Rd
          by_cases hfl : ((ex.data >>> (40 : Nat)) &&& 15#64) ≠ 0#64
          · have hJ := hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk hmL
            sym => fsteps_nogrp; ftactic => exact hJ
          · have hfl0 : ((ex.data >>> (40 : Nat)) &&& 15#64) = 0#64 := Decidable.of_not_not hfl
            by_cases hbvr : (ex.data >>> (44 : Nat)) ≠ (idxp >>> (1 : Nat)) + (1 : BitVec 64)
            · have hJ := hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk hmL
              sym => fsteps_nogrp; ftactic => exact hJ
            · have hbvr0 : (ex.data >>> (44 : Nat)) = (idxp >>> (1 : Nat)) + (1 : BitVec 64) :=
                Decidable.of_not_not hbvr
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
                refine sfExpr_vis_insert_stk hVOk hstkNone (by fperm hmL)
                  fun ok1 rg1 vE1 vC1 vL1 vEs1 vAC1 m1 hg1 hV1 hsn1 hm1 => ?_
                by_cases hok1 : ok1 = 0#64
                · subst hok1
                  have hJ := hFail 15#32 rg1 vE1 vC1 vL1 vEs1 vAC1 m1
                    (sf_geom_trans hgeom hg1) hsn1 hV1 (by fperm hm1)
                  sym => fsteps_nogrp; ftactic => exact hJ
                · have hJ := hPopJ0 rg1 vE1 vC1 vL1 vEs1 vAC1 m1
                    (sf_geom_trans hgeom hg1) hsn1 hV1 (by fperm hm1)
                  sym => fsteps_nogrp; ftactic => exact hJ

/-! ## 2. `LK_EXPR_LIT` (`tag = 9`, `natVal` scalar/`LkMpz` & `strVal` `LkString`) Leaf WP -/

theorem sfExpr_lit_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt e vis cap stk top cur lp : BitVec 64} {H : LkHeapMap} {lit : LkLiteral} {ex : LkExpr}
    {regs0 regs : List RegionEntry} {live0 liveBase : AllocMap} {Extra : Mem 64 → Prop}
    {mR mL : Mem 64} {sCap visAC : Nat} {ws : List (BitVec 64)}
    {visE visCap visLen : BitVec 64} {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {hdr : LeanObjHdr} {R0 Rd : Mem 64 → Prop} {Jbrk L Jcont J0 J1 : Cont [i64, i64, i64, i32]}
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hFr : SfLiveHeapInFrame rt H live0 mR)
    (hSub0 : ∀ p c, live0 p = some c → liveBase p = some c)
    (hgeom : SameRegionsGeom regs0 regs)
    (hTag9 : hdr.tag = 9#8) (hOth1 : hdr.other = 1#8) (hCs24 : 24 ≤ hdr.csSz.toNat)
    (hLitLive : LiveLitIn H lp lit)
    (hR0 : (cell64 (cur + 8#64) lp ⋆ R0) mL)
    (hRd : (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
      cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) ex.data ⋆ Rd) mL)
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
    (hPopJ1 : ∀ (rgC : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mC : Mem 64),
        SameRegionsGeom regs0 rgC → sfHmapLive vE' vAC' liveBase stk = none →
        SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt rgC (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
         array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         Extra ⋆ Eq mR) mC →
        J1 (cap, stk, top - (1 : BitVec 64), 0#32, ()) mC) :
    wp Γ Q X (sfExprLitExpr rt e vis Jbrk L Jcont J0 J1 cap stk top cur hdr.toWord) mL := by
  dsimp only [sfExprLitExpr, sfExprTagDispatchExpr, sfExprIterExpr, kTE, kFE, kL0E, kL0E32,
    kLetE, kLoadE, kCallE, kJnzTE, kJnzEE, kGrpB0E, kGrpEE, kSkipStoreE, kSkipLoadE,
    lk_expr_check_structural_body, Blocks.get]
  obtain ⟨_, hOthW, hCsW⟩ := hdr_exact_arith_l hTag9 hOth1 hCs24 (by decide)
  have hinvL := sfExpr_liveAt hFr hSub0 hVOk hstkNone (R := array64 stk ws ⋆
    region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
    lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC)
    (by fperm hmL)
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨lp, R0, by simpa using hR0, ?_⟩; clear hR0 R0
    cases lit with
    | natVal n =>
      rcases hLitLive with ⟨lval, hlc, hn⟩
      obtain ⟨lhdr, Fl, hlt, hlo, _, hmlC⟩ := liveCtor_sep hinvL hlc
      obtain ⟨Rl, hRl⟩ := liveCtor_field_cell64 hinvL hlc (i := 0) (by simp)
      have hlp0 := hlc.1; have hlpAnd := (isTaggedScalar_false_iff_and1_eq lp).mp hlc.2.1
      have hlt0 : lhdr.tag = 0#8 := BitVec.eq_of_toNat_eq hlt
      have hlo1 : lhdr.other = 1#8 := BitVec.eq_of_toNat_eq hlo
      have hLF := hdr_fields_l lhdr
      have hlCsGe : 16 ≤ lhdr.csSz.toNat := by
        have h := liveCtor_csSz_ge_l hinvL hlc (by fperm hmlC); simpa using h
      obtain ⟨hlT32, hlO32, hlCsOk⟩ := hdr_exact_arith_l hlt0 hlo1 hlCsGe (by decide)
      have hmlH0 : (LeanObjHdr.bytesRep.atPtr lp lhdr ⋆ (array64 (lp + 8#64) [lval] ⋆
          bytes (lp + BitVec.ofNat 64 (8 + [lval].length * 8)) [] ⋆ Fl)) mL := by fperm hmlC
      have hmlH : (cell64 lp lhdr.toWord ⋆ (array64 (lp + 8#64) [lval] ⋆
          bytes (lp + BitVec.ofNat 64 (8 + [lval].length * 8)) [] ⋆ Fl)) mL := hmlH0
      have hPack := And.intro (And.intro trivial hmL) hRd; clear hmL hmlC hmlH0 hRd
      sym => fsteps_nogrp; ftactic =>
        have hmL := hPack.1.2; have hRd := hPack.2; clear hPack hmlH
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ⟨lval, Rl, by simpa using hRl, ?_⟩; clear hRl Rl
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jaft, ⟨⟩⟩ ⟨hJaft, _⟩
          have hAfterLit : _Jaft (0#32, ()) mL := by
            refine hJaft (0#32, ()) mL ?_; clear hJaft
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
              refine ⟨hdr, ex.data, Rd, hRd, ?_⟩; clear hRd Rd
              by_cases hfl : ((ex.data >>> (40 : Nat)) &&& 15#64) ≠ 0#64
              · have hJ := hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone
                  hVOk hmL
                sym => fsteps_nogrp; ftactic => exact hJ
              · have hfl0 : ((ex.data >>> (40 : Nat)) &&& 15#64) = 0#64 :=
                  Decidable.of_not_not hfl
                by_cases hbvr : (ex.data >>> (44 : Nat)) ≠ 0#64
                · have hJ := hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone
                    hVOk hmL
                  sym => fsteps_nogrp; ftactic => exact hJ
                · have hbvr0 : (ex.data >>> (44 : Nat)) = 0#64 := Decidable.of_not_not hbvr
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
                    refine sfExpr_vis_insert_stk hVOk hstkNone (by fperm hmL)
                      fun ok1 rg1 vE1 vC1 vL1 vEs1 vAC1 m1 hg1 hV1 hsn1 hm1 => ?_
                    by_cases hok1 : ok1 = 0#64
                    · subst hok1
                      have hJ := hFail 15#32 rg1 vE1 vC1 vL1 vEs1 vAC1 m1
                        (sf_geom_trans hgeom hg1) hsn1 hV1 (by fperm hm1)
                      sym => fsteps_nogrp; ftactic => exact hJ
                    · have hJ := hPopJ1 rg1 vE1 vC1 vL1 vEs1 vAC1 m1
                        (sf_geom_trans hgeom hg1) hsn1 hV1 (by fperm hm1)
                      sym => fsteps_nogrp; ftactic => exact hJ
          clear hJaft
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Jmpz, ⟨⟩⟩ ⟨hJmpz, _⟩
            have hAfterLit2 : _Jmpz (0#32, ()) mL :=
              hJmpz (0#32, ()) mL (by rw [wp_jump]; exact hAfterLit)
            clear hJmpz
            by_cases hsc : (lval &&& 1#64) = 0#64
            · have hns : isTaggedScalar lval = false :=
                (isTaggedScalar_false_iff_and1_eq lval).mpr hsc
              obtain ⟨hlv0, mhdr, mpAlloc, mpSize, mpD, limbs, Rm, hmtag, hmpD0, hposL, hszEq,
                hmMpz⟩ := liveMpz_props_e hinvL hn hns
              have hmF := hdr_fields_l mhdr
              have hmT32 : (mhdr.toWord >>> (56 : Nat)).setWidth 32 = 250#32 := by
                rw [hmF.1, hmtag]; rfl
              have hmMpzH : (cell64 lval mhdr.toWord ⋆
                  cell (t := i32) (lval + 8#64) mpAlloc ⋆
                  cell (t := i32) (lval + 12#64) mpSize ⋆
                  cell64 (lval + 16#64) mpD ⋆ array64 mpD limbs ⋆ Rm) mL := hmMpz
              have hPackM := And.intro trivial hmL; clear hmL hmMpz hRd
              sym => fsteps_nogrp <;> ftactic =>
                first
                | exact hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk
                    hPackM.2
                | (have hmL := hPackM.2; clear hPackM
                   by_cases h1 : mpSize.sle 0#32 = true
                   · exact False.elim (by
                       unfold BitVec.sle at h1
                       have hle : mpSize.toInt ≤ 0 := of_decide_eq_true h1
                       omega)
                   · by_cases h2 : (0x0FFFFFFF#32 : BitVec 32).slt mpSize = true
                     · exact False.elim (by
                         unfold BitVec.slt at h2
                         have hgt : (0x0FFFFFFF#32 : BitVec 32).toInt < mpSize.toInt :=
                           of_decide_eq_true h2
                         omega)
                     · have h1f := Bool.eq_false_iff.mpr h1
                       have h2f := Bool.eq_false_iff.mpr h2
                       obtain ⟨_, hleMax⟩ := bv32_sgt0_sleMax h1f h2f
                       obtain ⟨Rlast, hLast⟩ := array64_cell_at_e (base := mpD) (xs := limbs)
                         (i := limbs.length - 1) (by omega) (by omega) (by fperm hmMpzH)
                       rw [← mpz_last_idx_addr hszEq hposL (by omega)] at hLast
                       obtain ⟨R0m, hFirst⟩ := array64_cell_at_e (base := mpD) (xs := limbs)
                         (i := 0) (by omega) (by omega) (by fperm hmMpzH)
                       rw [show mpD + BitVec.ofNat 64 (0 * 8) = mpD by simp] at hFirst
                       have hPackL := And.intro (And.intro trivial hmL) hFirst
                       clear hmL hFirst
                       sym => fsteps_nogrp <;> ftactic =>
                         first
                         | exact hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone
                             hVOk hPackL.1.2
                         | (have hFirst := hPackL.2; have hmL := hPackL.1.2; clear hPackL hLast
                              hmMpzH
                            sym => fsteps_nogrp <;> ftactic =>
                              exact hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom
                                hstkNone hVOk hmL))
            · clear hRd; sym => fsteps_nogrp
    | strVal bs =>
      rcases hLitLive with ⟨lval, hlc, hs⟩
      obtain ⟨lhdr, Fl, hlt, hlo, _, hmlC⟩ := liveCtor_sep hinvL hlc
      obtain ⟨Rl, hRl⟩ := liveCtor_field_cell64 hinvL hlc (i := 0) (by simp)
      have hlp0 := hlc.1; have hlpAnd := (isTaggedScalar_false_iff_and1_eq lp).mp hlc.2.1
      have hlt1 : lhdr.tag = 1#8 := BitVec.eq_of_toNat_eq hlt
      have hlo1 : lhdr.other = 1#8 := BitVec.eq_of_toNat_eq hlo
      have hLF := hdr_fields_l lhdr
      have hlCsGe : 16 ≤ lhdr.csSz.toNat := by
        have h := liveCtor_csSz_ge_l hinvL hlc (by fperm hmlC); simpa using h
      obtain ⟨hlT32, hlO32, hlCsOk⟩ := hdr_exact_arith_l hlt1 hlo1 hlCsGe (by decide)
      have hmlH0 : (LeanObjHdr.bytesRep.atPtr lp lhdr ⋆ (array64 (lp + 8#64) [lval] ⋆
          bytes (lp + BitVec.ofNat 64 (8 + [lval].length * 8)) [] ⋆ Fl)) mL := by fperm hmlC
      have hmlH : (cell64 lp lhdr.toWord ⋆ (array64 (lp + 8#64) [lval] ⋆
          bytes (lp + BitVec.ofNat 64 (8 + [lval].length * 8)) [] ⋆ Fl)) mL := hmlH0
      have hPack := And.intro (And.intro trivial hmL) hRd; clear hmL hmlC hmlH0 hRd
      sym => fsteps_nogrp; ftactic =>
        have hmL := hPack.1.2; have hRd := hPack.2; clear hPack hmlH
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ⟨lval, Rl, by simpa using hRl, ?_⟩; clear hRl Rl
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jaft, ⟨⟩⟩ ⟨hJaft, _⟩
          have hAfterLit : _Jaft (0#32, ()) mL := by
            refine hJaft (0#32, ()) mL ?_; clear hJaft
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
              refine ⟨hdr, ex.data, Rd, hRd, ?_⟩; clear hRd Rd
              by_cases hfl : ((ex.data >>> (40 : Nat)) &&& 15#64) ≠ 0#64
              · have hJ := hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone
                  hVOk hmL
                sym => fsteps_nogrp; ftactic => exact hJ
              · have hfl0 : ((ex.data >>> (40 : Nat)) &&& 15#64) = 0#64 :=
                  Decidable.of_not_not hfl
                by_cases hbvr : (ex.data >>> (44 : Nat)) ≠ 0#64
                · have hJ := hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone
                    hVOk hmL
                  sym => fsteps_nogrp; ftactic => exact hJ
                · have hbvr0 : (ex.data >>> (44 : Nat)) = 0#64 := Decidable.of_not_not hbvr
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
                    refine sfExpr_vis_insert_stk hVOk hstkNone (by fperm hmL)
                      fun ok1 rg1 vE1 vC1 vL1 vEs1 vAC1 m1 hg1 hV1 hsn1 hm1 => ?_
                    by_cases hok1 : ok1 = 0#64
                    · subst hok1
                      have hJ := hFail 15#32 rg1 vE1 vC1 vL1 vEs1 vAC1 m1
                        (sf_geom_trans hgeom hg1) hsn1 hV1 (by fperm hm1)
                      sym => fsteps_nogrp; ftactic => exact hJ
                    · have hJ := hPopJ1 rg1 vE1 vC1 vL1 vEs1 vAC1 m1
                        (sf_geom_trans hgeom hg1) hsn1 hV1 (by fperm hm1)
                      sym => fsteps_nogrp; ftactic => exact hJ
          clear hJaft hRd
          obtain ⟨hlv0, hlvns, shdr, sz, arrCap, ulen, Rs, hstag, hszEq, hszLt, hmStr⟩ :=
            liveStr_props_e hinvL hs
          have hlvAnd := (isTaggedScalar_false_iff_and1_eq lval).mp hlvns
          have hsF := hdr_fields_l shdr
          have hsT32 : (shdr.toWord >>> (56 : Nat)).setWidth 32 = 249#32 := by
            rw [hsF.1, hstag]; rfl
          obtain ⟨Rlb, hLastB⟩ := liveStr_last_byte_e (bs := bs) (by omega) (by fperm hmStr)
          rw [← hszEq] at hLastB
          have hmStrH : (cell64 lval shdr.toWord ⋆
              cell64 (lval + 8#64) (BitVec.ofNat 64 sz) ⋆
              cell64 (lval + 16#64) (BitVec.ofNat 64 arrCap) ⋆
              cell64 (lval + 24#64) (BitVec.ofNat 64 ulen) ⋆
              bytes (lval + 32#64) (bs ++ [0]) ⋆ Rs) mL := hmStr
          have hPackS := And.intro (And.intro trivial hmL) hLastB; clear hmL hmStr hLastB
          sym => fsteps_nogrp <;> ftactic =>
            first
            | exact hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk
                hPackS.1.2
            | (have hLastB := hPackS.2; clear hPackS hmStrH; sym => fsteps_nogrp)

/-! ## 3. `LK_EXPR_SORT` (`tag = 3`) Leaf Branch WP -/

theorem sfExpr_sort_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt e vis cap stk top cur up : BitVec 64} {H : LkHeapMap} {uE : LkLevel} {ex : LkExpr}
    {regs0 regs : List RegionEntry} {live0 liveBase : AllocMap} {Extra : Mem 64 → Prop}
    {mR mL : Mem 64} {sCap visAC : Nat} {ws : List (BitVec 64)}
    {visE visCap visLen : BitVec 64} {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {hdr : LeanObjHdr} {R0 : Mem 64 → Prop} {Jbrk L Jcont J0 J1 J2 : Cont [i64, i64, i64, i32]}
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hLvlChk : Γ.Has "lk_level_check_with_vis" sfLevelCheckWithVis0Spec)
    (hFr : SfLiveHeapInFrame rt H live0 mR)
    (hSub0 : ∀ p c, live0 p = some c → liveBase p = some c)
    (hrt0 : rt ≠ 0#64) (hvis0 : vis ≠ 0#64)
    (hgeom : SameRegionsGeom regs0 regs)
    (hTag3 : hdr.tag = 3#8) (hOth1 : hdr.other = 1#8) (hCs24 : 24 ≤ hdr.csSz.toNat)
    (hcurLive : LiveExprIn H cur ex)
    (huLive : LiveLevelIn H up uE)
    (hR0 : (cell64 (cur + 8#64) up ⋆ R0) mL)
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
    (hPopJ2 : ∀ (rgC : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mC : Mem 64),
        SameRegionsGeom regs0 rgC → sfHmapLive vE' vAC' liveBase stk = none →
        SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt rgC (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
         array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         Extra ⋆ Eq mR) mC →
        J2 (cap, stk, top - (1 : BitVec 64), 0#32, ()) mC) :
    wp Γ Q X (sfExprSortExpr rt e vis Jbrk L Jcont J0 J1 J2 cap stk top cur hdr.toWord) mL := by
  dsimp only [sfExprSortExpr, sfExprTagDispatchExpr, sfExprIterExpr, kTE, kFE, kL0E, kL0E32,
    kLetE, kLoadE, kCallE, kJnzTE, kJnzEE, kGrpB0E, kGrpEE, kSkipStoreE, kSkipLoadE,
    lk_expr_check_structural_body, Blocks.get]
  obtain ⟨_, hOthW, hCsW⟩ := hdr_exact_arith_l hTag3 hOth1 hCs24 (by decide)
  have hSubStk : ∀ p c, live0 p = some c → AllocMap.insert liveBase stk sCap p = some c := by
    intro p c hp
    have h1 := sfHmapLive_sub (visAC := visAC) hVOk.1 p c (hSub0 p c hp)
    have hne : p ≠ stk := fun h => by subst h; rw [hstkNone] at h1; cases h1
    rw [AllocMap.insert_ne _ hne]; exact hSub0 p c hp
  have hVStk : SfVisOk (AllocMap.insert liveBase stk sCap) visE visCap visLen visEs visAC := by
    refine ⟨fun hne => ?_, hVOk.2.1, hVOk.2.2.1, hVOk.2.2.2⟩
    have hneS : visE ≠ stk := fun hEq => by
      subst hEq; unfold sfHmapLive at hstkNone
      rw [ite_eq_right hne, AllocMap.insert_self] at hstkNone; cases hstkNone
    rw [AllocMap.insert_ne _ hneS]; exact hVOk.1 hne
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨up, R0, by simpa using hR0, ?_⟩; clear hR0 R0
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hLvlChk; dsimp only [vals, Arg.val, sfLevelCheckWithVis0Spec]
      refine ⟨rfl, hrt0, hvis0, H, uE, regs, live0, AllocMap.insert liveBase stk sCap,
        visE, visCap, visLen, visEs, visAC,
        array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
          Extra, mR, hFr, hSubStk, huLive, hVStk,
        by rw [sfHmapLive_insert_comm hstkNone] at hmL; fperm hmL,
        fun lr rg1 vE1 vC1 vL1 vEs1 vAC1 m1 hg1 hV1 hm1 => ?_⟩
      have hBaseN1 : vE1 ≠ 0#64 → liveBase vE1 = none := fun hne => by
        have h1 := hV1.1 hne
        by_cases hEq : vE1 = stk
        · subst hEq; rw [AllocMap.insert_self] at h1; cases h1
        · rw [AllocMap.insert_ne _ hEq] at h1; exact h1
      have hstkN1 : sfHmapLive vE1 vAC1 liveBase stk = none := by
        unfold sfHmapLive; by_cases hv : vE1 = 0#64
        · rw [ite_eq_left hv]
          unfold sfHmapLive at hstkNone; by_cases hv0 : visE = 0#64
          · rw [ite_eq_left hv0] at hstkNone; exact hstkNone
          · rw [ite_eq_right hv0] at hstkNone
            by_cases hEq : stk = visE
            · subst hEq; rw [AllocMap.insert_self] at hstkNone; cases hstkNone
            · rw [AllocMap.insert_ne _ hEq] at hstkNone; exact hstkNone
        · rw [ite_eq_right hv]
          have hneS : stk ≠ vE1 := fun hEq => by
            subst hEq; have h1 := hV1.1 hv; rw [AllocMap.insert_self] at h1; cases h1
          rw [AllocMap.insert_ne _ hneS]
          unfold sfHmapLive at hstkNone; by_cases hv0 : visE = 0#64
          · rw [ite_eq_left hv0] at hstkNone; exact hstkNone
          · rw [ite_eq_right hv0] at hstkNone
            by_cases hEq : stk = visE
            · subst hEq; rw [AllocMap.insert_self] at hstkNone; cases hstkNone
            · rw [AllocMap.insert_ne _ hEq] at hstkNone; exact hstkNone
      have hV1b : SfVisOk liveBase vE1 vC1 vL1 vEs1 vAC1 :=
        ⟨hBaseN1, hV1.2.1, hV1.2.2.1, hV1.2.2.2⟩
      rw [← sfHmapLive_insert_comm hstkN1] at hm1
      by_cases hlr0 : lr ≠ 0#64
      · sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jerr, ⟨⟩⟩ ⟨hJerr, _⟩
          have hDoErr : ∀ (e32 : BitVec 32), _Jerr (e32, ()) m1 := fun e32 =>
            hJerr (e32, ()) m1 (by
              rw [wp_jump]
              exact hFail e32 rg1 vE1 vC1 vL1 vEs1 vAC1 m1 (sf_geom_trans hgeom hg1) hstkN1 hV1b
                (by fperm hm1))
          clear hJerr
          by_cases hoom : lr = 2#64
          · subst hoom; have hJ := hDoErr 15#32; sym => fsteps_nogrp; ftactic => exact hJ
          · sym => fsteps_nogrp; ftactic =>
              rintro ⟨_Je2, ⟨⟩⟩ ⟨hJe2, _⟩
              by_cases hmv : lr = 4#64
              · subst hmv; have hJ := hJe2 (4#32, ()) m1 (by rw [wp_jump]; exact hDoErr 4#32)
                clear hJe2; sym => fsteps_nogrp; ftactic => exact hJ
              · have hJ := hJe2 (13#32, ()) m1 (by rw [wp_jump]; exact hDoErr 13#32)
                clear hJe2; sym => fsteps_nogrp; ftactic => exact hJ
      · have hlrEq : lr = 0#64 := Decidable.of_not_not hlr0; subst hlrEq
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jfl, ⟨⟩⟩ ⟨hJfl, _⟩
          have hAfterFl : ∀ (expFl : BitVec 64), _Jfl (expFl, ()) m1 := by
            intro expFl; refine hJfl (expFl, ()) m1 ?_; clear hJfl
            have hinv1 := sfExpr_liveAt hFr hSub0 hV1b hstkN1
              (R := array64 stk ws ⋆
                region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
                lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1)
              (by fperm hm1)
            obtain ⟨_, _, hdr1, objs1, _, R1, _, _, _, _, _, hmE1⟩ :=
              liveExpr_base_e hinv1 hcurLive
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
              refine ⟨hdr1, ex.data, array64 (cur + 8#64) objs1 ⋆ R1, by fperm hmE1, ?_⟩
              by_cases hfl : ((ex.data >>> (40 : Nat)) &&& 15#64) ≠ expFl
              · have hJ := hFail 13#32 rg1 vE1 vC1 vL1 vEs1 vAC1 m1
                  (sf_geom_trans hgeom hg1) hstkN1 hV1b (by fperm hm1)
                sym => fsteps_nogrp; ftactic => exact hJ
              · have hfl0 : ((ex.data >>> (40 : Nat)) &&& 15#64) = expFl := Decidable.of_not_not hfl
                by_cases hbvr : (ex.data >>> (44 : Nat)) ≠ 0#64
                · have hJ := hFail 13#32 rg1 vE1 vC1 vL1 vEs1 vAC1 m1
                    (sf_geom_trans hgeom hg1) hstkN1 hV1b (by fperm hm1)
                  sym => fsteps_nogrp; ftactic => exact hJ
                · have hbvr0 : (ex.data >>> (44 : Nat)) = 0#64 := Decidable.of_not_not hbvr
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
                    refine sfExpr_vis_insert_stk hV1b hstkN1 (by fperm hm1)
                      fun ok2 rg2 vE2 vC2 vL2 vEs2 vAC2 m2 hg2 hV2 hsn2 hm2 => ?_
                    by_cases hok2 : ok2 = 0#64
                    · subst hok2
                      have hJ := hFail 15#32 rg2 vE2 vC2 vL2 vEs2 vAC2 m2
                        (sf_geom_trans (sf_geom_trans hgeom hg1) hg2) hsn2 hV2 (by fperm hm2)
                      sym => fsteps_nogrp; ftactic => exact hJ
                    · have hJ := hPopJ2 rg2 vE2 vC2 vL2 vEs2 vAC2 m2
                        (sf_geom_trans (sf_geom_trans hgeom hg1) hg2) hsn2 hV2 (by fperm hm2)
                      sym => fsteps_nogrp; ftactic => exact hJ
          clear hJfl
          by_cases hup1 : up = 1#64
          · subst hup1; have hJ := hAfterFl 0#64; sym => fsteps_nogrp; ftactic => exact hJ
          · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
              refine sfVis_getOr_step hV1b (by fperm hm1) fun lv => ?_
              sym => fsteps_nogrp; ftactic =>
                rintro ⟨_Jfl2, ⟨⟩⟩ ⟨hJfl2, _⟩
                by_cases hlv2 : (lv &&& 3#64) = 2#64
                · have hJ := hJfl2 (8#64, ()) m1 (by rw [wp_jump]; exact hAfterFl 8#64)
                  clear hJfl2; sym => fsteps_nogrp; ftactic => exact hJ
                · have hJ := hJfl2 (0#64, ()) m1 (by rw [wp_jump]; exact hAfterFl 0#64)
                  clear hJfl2; sym => fsteps_nogrp; ftactic => exact hJ

/-! ## 4. `LK_EXPR_CONST` (`tag = 4`, Floyd `LiveLevelListIn` Loop) Leaf Branch WP -/

private def SfConstLoopInv (rt vis stk cap : BitVec 64) (H : LkHeapMap)
    (regs0 : List RegionEntry) (liveBase : AllocMap) (Extra : Mem 64 → Prop)
    (mR : Mem 64) (sCap : Nat) (ws : List (BitVec 64))
    (st : List LkLevel × List LkLevel × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
    (m : Mem 64) : Prop :=
  let (ls, sls, us, slow, _step, _expFl) := st
  ∃ (rg : List RegionEntry) (vE vC vL : BitVec 64)
    (vEs : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC : Nat),
    SameRegionsGeom regs0 rg ∧
    LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) ls us ∧
    LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) sls slow ∧
    ls.length ≤ sls.length ∧
    sfHmapLive vE vAC liveBase stk = none ∧
    SfVisOk liveBase vE vC vL vEs vAC ∧
    (MultiHeapInv rt rg (AllocMap.insert (sfHmapLive vE vAC liveBase) stk sCap) ⋆
      array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
      lkHmapHdrMem vis vE vC vL 0#64 ⋆ lkSlot24BufFoot vE vC vEs vAC ⋆ Extra ⋆ Eq mR) m

theorem sfExpr_const_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt e vis cap stk top cur np usp : BitVec 64} {H : LkHeapMap}
    {usL : List LkLevel} {ex : LkExpr}
    {regs0 regs : List RegionEntry} {live0 liveBase : AllocMap} {Extra : Mem 64 → Prop}
    {mR mL : Mem 64} {sCap visAC : Nat} {ws : List (BitVec 64)}
    {visE visCap visLen : BitVec 64} {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {hdr : LeanObjHdr} {R0 R1 : Mem 64 → Prop}
    {Jbrk L Jcont J0 J1 J2 J3 : Cont [i64, i64, i64, i32]}
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hLvlChk : Γ.Has "lk_level_check_with_vis" sfLevelCheckWithVis0Spec)
    (hFr : SfLiveHeapInFrame rt H live0 mR)
    (hSub0 : ∀ p c, live0 p = some c → liveBase p = some c)
    (hrt0 : rt ≠ 0#64) (hvis0 : vis ≠ 0#64)
    (hgeom : SameRegionsGeom regs0 regs)
    (hTag4 : hdr.tag = 4#8) (hOth2 : hdr.other = 2#8) (hCs32 : 32 ≤ hdr.csSz.toNat)
    (hcurLive : LiveExprIn H cur ex)
    (husLive : LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) usL usp)
    (hR0 : (cell64 (cur + 8#64) np ⋆ R0) mL)
    (hR1 : (cell64 (cur + 16#64) usp ⋆ R1) mL)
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
    (hPopJ3 : ∀ (rgC : List RegionEntry) (vE' vC' vL' : BitVec 64)
        (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mC : Mem 64),
        SameRegionsGeom regs0 rgC → sfHmapLive vE' vAC' liveBase stk = none →
        SfVisOk liveBase vE' vC' vL' vEs' vAC' →
        (MultiHeapInv rt rgC (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
         array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
         Extra ⋆ Eq mR) mC →
        J3 (cap, stk, top - (1 : BitVec 64), 0#32, ()) mC) :
    wp Γ Q X (sfExprConstExpr rt e vis Jbrk L Jcont J0 J1 J2 J3 cap stk top cur hdr.toWord) mL := by
  dsimp only [sfExprConstExpr, sfExprTagDispatchExpr, sfExprIterExpr, kTE, kFE, kL0E, kL0E32,
    kLetE, kLoadE, kCallE, kJnzTE, kJnzEE, kGrpB0E, kGrpEE, kSkipStoreE, kSkipLoadE,
    lk_expr_check_structural_body, Blocks.get]
  obtain ⟨_, hOthW, hCsW⟩ := hdr_exact_arith_l hTag4 hOth2 hCs32 (by decide)
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨np, R0, by simpa using hR0, ?_⟩; clear hR0 R0
    by_cases hnp0 : np = 0#64
    · subst hnp0
      have hJ := hFail 13#32 regs visE visCap visLen visEs visAC mL hgeom hstkNone hVOk hmL
      sym => fsteps_nogrp; ftactic => exact hJ
    · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ⟨usp, R1, by
          rw [show cur + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = cur + 16#64 by
            rw [BitVec.add_assoc]; rfl]; exact hR1, ?_⟩; clear hR1 R1
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_JloopOut, ⟨⟩⟩ ⟨hJloopOut, _⟩
          have hAfterLoop : ∀ (errF : BitVec 32) (usF slowF stepF expFlF : BitVec 64)
              (rgF : List RegionEntry) (vE' vC' vL' : BitVec 64)
              (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat) (mF : Mem 64),
              SameRegionsGeom regs0 rgF → sfHmapLive vE' vAC' liveBase stk = none →
              SfVisOk liveBase vE' vC' vL' vEs' vAC' →
              (MultiHeapInv rt rgF (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
                array64 stk ws ⋆
                region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
                lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
                Extra ⋆ Eq mR) mF →
              _JloopOut (errF, usF, slowF, stepF, expFlF, ()) mF := by
            intro errF usF slowF stepF expFlF rgF vE' vC' vL' vEs' vAC' mF hgF hsnF hVF hmF
            refine hJloopOut (errF, usF, slowF, stepF, expFlF, ()) mF ?_; clear hJloopOut
            by_cases herrF : errF ≠ 0#32
            · have hJ := hFail errF rgF vE' vC' vL' vEs' vAC' mF hgF hsnF hVF hmF
              sym => fsteps_nogrp; ftactic => exact hJ
            · have herr0 : errF = 0#32 := Decidable.of_not_not herrF; subst herr0
              by_cases hus1 : usF ≠ 1#64
              · have hJ := hFail 13#32 rgF vE' vC' vL' vEs' vAC' mF hgF hsnF hVF hmF
                sym => fsteps_nogrp; ftactic => exact hJ
              · have husEq : usF = 1#64 := Decidable.of_not_not hus1; subst husEq
                have hinvF := sfExpr_liveAt hFr hSub0 hVF hsnF
                  (R := array64 stk ws ⋆
                    region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
                    lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆ lkSlot24BufFoot vE' vC' vEs' vAC')
                  (by fperm hmF)
                obtain ⟨_, _, hdrF, objsF, _, RF, _, _, _, _, _, hmEF⟩ :=
                  liveExpr_base_e hinvF hcurLive
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
                  refine ⟨hdrF, ex.data, array64 (cur + 8#64) objsF ⋆ RF, by fperm hmEF, ?_⟩
                  by_cases hfl : ((ex.data >>> (40 : Nat)) &&& 15#64) ≠ expFlF
                  · have hJ := hFail 13#32 rgF vE' vC' vL' vEs' vAC' mF hgF hsnF hVF hmF
                    sym => fsteps_nogrp; ftactic => exact hJ
                  · have hfl0 : ((ex.data >>> (40 : Nat)) &&& 15#64) = expFlF :=
                      Decidable.of_not_not hfl
                    by_cases hbvr : (ex.data >>> (44 : Nat)) ≠ 0#64
                    · have hJ := hFail 13#32 rgF vE' vC' vL' vEs' vAC' mF hgF hsnF hVF hmF
                      sym => fsteps_nogrp; ftactic => exact hJ
                    · have hbvr0 : (ex.data >>> (44 : Nat)) = 0#64 := Decidable.of_not_not hbvr
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
                        refine sfExpr_vis_insert_stk hVF hsnF (by fperm hmF)
                          fun ok2 rg2 vE2 vC2 vL2 vEs2 vAC2 m2 hg2 hV2 hsn2 hm2 => ?_
                        by_cases hok2 : ok2 = 0#64
                        · subst hok2
                          have hJ := hFail 15#32 rg2 vE2 vC2 vL2 vEs2 vAC2 m2
                            (sf_geom_trans hgF hg2) hsn2 hV2 (by fperm hm2)
                          sym => fsteps_nogrp; ftactic => exact hJ
                        · have hJ := hPopJ3 rg2 vE2 vC2 vL2 vEs2 vAC2 m2
                            (sf_geom_trans hgF hg2) hsn2 hV2 (by fperm hm2)
                          sym => fsteps_nogrp; ftactic => exact hJ
          clear hJloopOut
          refine wp_while_record_mem (ts := [i64, i64, i64, i64])
            (α := List LkLevel × List LkLevel × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
            (fun s => (s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2, ()))
            (fun s => s.1.length)
            (SfConstLoopInv rt vis stk cap H regs0 liveBase Extra mR sCap ws)
            (fun _Lc hL0 => hL0 (usL, usL, usp, usp, 0#64, 0#64) mL
              ⟨regs, visE, visCap, visLen, visEs, visAC, hgeom,
                husLive, husLive, Nat.le_refl _, hstkNone, hVOk, hmL⟩)
            fun _Lc ⟨ls, sls, us, slow, step, expFl⟩ mC
              ⟨rgC, vEC, vCC, vLC, vEsC, vACC, hgC, hLsC, hSlsC, hLenLe, hsnC, hVC, hmC⟩
              ihC => ?_
          dsimp only [Blocks.get]
          by_cases hscU : (us &&& 1#64) = 0#64
          · cases ls with
            | nil => rw [hLsC] at hscU; cases hscU
            | cons u hdTl =>
              rcases hLsC with ⟨up, tp, hcUs, huL, htlL⟩
              have hinvC := sfExpr_liveAt hFr hSub0 hVC hsnC
                (R := array64 stk ws ⋆
                  region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
                  lkHmapHdrMem vis vEC vCC vLC 0#64 ⋆ lkSlot24BufFoot vEC vCC vEsC vACC)
                (by fperm hmC)
              obtain ⟨uhdr, Fu, hut, huo, _, hmuC⟩ := liveCtor_sep hinvC hcUs
              obtain ⟨Ru0, hRu0⟩ := liveCtor_field_cell64 hinvC hcUs (i := 0) (by simp)
              have hus0 := hcUs.1
              have huF := hdr_fields_l uhdr
              have hut1 : uhdr.tag = 1#8 := BitVec.eq_of_toNat_eq hut
              have huo2 : uhdr.other = 2#8 := BitVec.eq_of_toNat_eq huo
              have huCsGe : 24 ≤ uhdr.csSz.toNat := by
                have h := liveCtor_csSz_ge_l hinvC hcUs (by fperm hmuC); simpa using h
              obtain ⟨huT32, huO32, huCsOk⟩ := hdr_exact_arith_l hut1 huo2 huCsGe (by decide)
              have hmuH0 : (LeanObjHdr.bytesRep.atPtr us uhdr ⋆ (array64 (us + 8#64) [up, tp] ⋆
                  bytes (us + BitVec.ofNat 64 (8 + [up, tp].length * 8)) [] ⋆ Fu)) mC := by
                fperm hmuC
              have hmuH : (cell64 us uhdr.toWord ⋆ (array64 (us + 8#64) [up, tp] ⋆
                  bytes (us + BitVec.ofNat 64 (8 + [up, tp].length * 8)) [] ⋆ Fu)) mC := hmuH0
              have hPackU := And.intro trivial hmC; clear hmC hmuC hmuH0
              sym => fsteps_nogrp; ftactic =>
                have hmC := hPackU.2; clear hPackU hmuH
                have hSubStkC : ∀ p c, live0 p = some c →
                    AllocMap.insert liveBase stk sCap p = some c := by
                  intro p c hp
                  have h1 := sfHmapLive_sub (visAC := vACC) hVC.1 p c (hSub0 p c hp)
                  have hne : p ≠ stk := fun h => by subst h; rw [hsnC] at h1; cases h1
                  rw [AllocMap.insert_ne _ hne]; exact hSub0 p c hp
                have hVStkC : SfVisOk (AllocMap.insert liveBase stk sCap) vEC vCC vLC vEsC vACC :=
                  ⟨fun hne => by
                    have hneS : vEC ≠ stk := fun hEq => by
                      subst hEq; unfold sfHmapLive at hsnC
                      rw [ite_eq_right hne, AllocMap.insert_self] at hsnC; cases hsnC
                    rw [AllocMap.insert_ne _ hneS]; exact hVC.1 hne, hVC.2.1, hVC.2.2.1,
                    hVC.2.2.2⟩
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ⟨up, Ru0, by simpa using hRu0, ?_⟩; clear hRu0 Ru0
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hLvlChk
                  dsimp only [vals, Arg.val, sfLevelCheckWithVis0Spec]
                  refine ⟨rfl, hrt0, hvis0, H, u, rgC, live0, AllocMap.insert liveBase stk sCap,
                    vEC, vCC, vLC, vEsC, vACC,
                    array64 stk ws ⋆
                      region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
                      Extra, mR, hFr, hSubStkC, huL, hVStkC,
                    by rw [sfHmapLive_insert_comm hsnC] at hmC; fperm hmC,
                    fun lr rg1 vE1 vC1 vL1 vEs1 vAC1 m1 hg1 hV1 hm1 => ?_⟩
                  have hBaseN1 : vE1 ≠ 0#64 → liveBase vE1 = none := fun hne => by
                    have h1 := hV1.1 hne
                    by_cases hEq : vE1 = stk
                    · subst hEq; rw [AllocMap.insert_self] at h1; cases h1
                    · rw [AllocMap.insert_ne _ hEq] at h1; exact h1
                  have hstkN1 : sfHmapLive vE1 vAC1 liveBase stk = none := by
                    unfold sfHmapLive; by_cases hv : vE1 = 0#64
                    · rw [ite_eq_left hv]
                      unfold sfHmapLive at hsnC; by_cases hv0 : vEC = 0#64
                      · rw [ite_eq_left hv0] at hsnC; exact hsnC
                      · rw [ite_eq_right hv0] at hsnC
                        by_cases hEq : stk = vEC
                        · subst hEq; rw [AllocMap.insert_self] at hsnC; cases hsnC
                        · rw [AllocMap.insert_ne _ hEq] at hsnC; exact hsnC
                    · rw [ite_eq_right hv]
                      have hneS : stk ≠ vE1 := fun hEq => by
                        subst hEq; have h1 := hV1.1 hv; rw [AllocMap.insert_self] at h1
                        cases h1
                      rw [AllocMap.insert_ne _ hneS]
                      unfold sfHmapLive at hsnC; by_cases hv0 : vEC = 0#64
                      · rw [ite_eq_left hv0] at hsnC; exact hsnC
                      · rw [ite_eq_right hv0] at hsnC
                        by_cases hEq : stk = vEC
                        · subst hEq; rw [AllocMap.insert_self] at hsnC; cases hsnC
                        · rw [AllocMap.insert_ne _ hEq] at hsnC; exact hsnC
                  have hV1b : SfVisOk liveBase vE1 vC1 vL1 vEs1 vAC1 :=
                    ⟨hBaseN1, hV1.2.1, hV1.2.2.1, hV1.2.2.2⟩
                  rw [← sfHmapLive_insert_comm hstkN1] at hm1
                  by_cases hlr0 : lr ≠ 0#64
                  · sym => fsteps_nogrp; ftactic =>
                      rintro ⟨_Je, ⟨⟩⟩ ⟨hJe, _⟩
                      have hDoE : ∀ e32 : BitVec 32, _Je (e32, ()) m1 := fun e32 =>
                        hJe (e32, ()) m1 (by
                          rw [wp_jump]
                          exact hAfterLoop e32 us slow step expFl rg1 vE1 vC1 vL1 vEs1 vAC1 m1
                            (sf_geom_trans hgC hg1) hstkN1 hV1b (by fperm hm1))
                      clear hJe ihC
                      by_cases hoom : lr = 2#64
                      · subst hoom; have hJ := hDoE 15#32; sym => fsteps_nogrp; ftactic =>
                          exact hJ
                      · sym => fsteps_nogrp; ftactic =>
                          rintro ⟨_Je2, ⟨⟩⟩ ⟨hJe2, _⟩
                          by_cases hmv : lr = 4#64
                          · subst hmv
                            have hJ := hJe2 (4#32, ()) m1 (by rw [wp_jump]; exact hDoE 4#32)
                            clear hJe2; sym => fsteps_nogrp; ftactic => exact hJ
                          · have hJ := hJe2 (13#32, ()) m1 (by rw [wp_jump]; exact hDoE 13#32)
                            clear hJe2; sym => fsteps_nogrp; ftactic => exact hJ
                  · have hlrEq : lr = 0#64 := Decidable.of_not_not hlr0; subst hlrEq
                    sym => fsteps_nogrp; ftactic =>
                      rintro ⟨_Jfl1, ⟨⟩⟩ ⟨hJfl1, _⟩
                      have hAfterFl1 : ∀ (ef1 : BitVec 64), _Jfl1 (ef1, ()) m1 := by
                        intro ef1; refine hJfl1 (ef1, ()) m1 ?_; clear hJfl1
                        have hinv1 := sfExpr_liveAt hFr hSub0 hV1b hstkN1
                          (R := array64 stk ws ⋆
                            region (stk + BitVec.ofNat 64 (16 * cap.toNat))
                              (sCap - 16 * cap.toNat) ⋆
                            lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆
                            lkSlot24BufFoot vE1 vC1 vEs1 vAC1) (by fperm hm1)
                        obtain ⟨Ru1, hRu1⟩ := liveCtor_field_cell64 hinv1 hcUs (i := 1) (by simp)
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                          refine ⟨tp, Ru1, by
                            rw [show us + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) =
                              us + BitVec.ofNat 64 (8 + 1 * 8) by rw [BitVec.add_assoc]; rfl]
                            exact hRu1, ?_⟩; clear hRu1 Ru1
                          sym => fsteps_nogrp; ftactic =>
                            rintro ⟨_Jslow, ⟨⟩⟩ ⟨hJslow, _⟩
                            have hAfterSlow : ∀ (sl1 : BitVec 64) (sls1 : List LkLevel),
                                LkListRealizes H LkPersistMap.empty
                                  (LkLevel.Realizes H LkPersistMap.empty) sls1 sl1 →
                                hdTl.length ≤ sls1.length → _Jslow (sl1, ()) m1 := by
                              intro sl1 sls1 hSls1 hLe1
                              refine hJslow (sl1, ()) m1 ?_; clear hJslow
                              by_cases hcyc : tp = sl1
                              · subst hcyc
                                have hJ := hAfterLoop 13#32 tp tp (step + (1 : BitVec 64)) ef1
                                  rg1 vE1 vC1 vL1 vEs1 vAC1 m1 (sf_geom_trans hgC hg1) hstkN1
                                  hV1b (by fperm hm1)
                                clear ihC; sym => fsteps_nogrp; ftactic => exact hJ
                              · have hNext := ihC (hdTl, sls1, tp, sl1,
                                    step + (1 : BitVec 64), ef1) m1 (by simp)
                                  ⟨rg1, vE1, vC1, vL1, vEs1, vAC1, sf_geom_trans hgC hg1,
                                    htlL, hSls1, hLe1, hstkN1, hV1b, by fperm hm1⟩
                                clear ihC; sym => fsteps_nogrp
                            clear hJslow
                            by_cases heven : ((step + (1 : BitVec 64)) &&& 1#64) = 0#64
                            · cases sls with
                              | nil => simp at hLenLe
                              | cons _ slsTl =>
                                rcases hSlsC with ⟨_, slTp, hcSl, _, hSlTl⟩
                                obtain ⟨Rsl, hRsl⟩ :=
                                  liveCtor_field_cell64 hinv1 hcSl (i := 1) (by simp)
                                sym => fsteps_nogrp; ftactic =>
                                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                                  refine ⟨slTp, Rsl, by
                                    rw [show slow + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) =
                                      slow + BitVec.ofNat 64 (8 + 1 * 8) by
                                      rw [BitVec.add_assoc]; rfl]
                                    exact hRsl, ?_⟩
                                  have hJ := hAfterSlow slTp slsTl hSlTl (by simp at hLenLe; omega)
                                  sym => fsteps_nogrp; ftactic => exact hJ
                            · have hJ := hAfterSlow slow sls hSlsC (by simp at hLenLe; omega)
                              sym => fsteps_nogrp; ftactic => exact hJ
                      clear hJfl1
                      by_cases hup1 : up = 1#64
                      · subst hup1; have hJ := hAfterFl1 expFl
                        sym => fsteps_nogrp; ftactic => exact hJ
                      · sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
                          refine sfVis_getOr_step hV1b (by fperm hm1) fun lv => ?_
                          sym => fsteps_nogrp; ftactic =>
                            rintro ⟨_Jfl2, ⟨⟩⟩ ⟨hJfl2, _⟩
                            by_cases hlv2 : (lv &&& 3#64) = 2#64
                            · have hJ := hJfl2 (8#64, ()) m1
                                (by rw [wp_jump]; exact hAfterFl1 8#64)
                              clear hJfl2; sym => fsteps_nogrp; ftactic => exact hJ
                            · have hJ := hJfl2 (expFl, ()) m1
                                (by rw [wp_jump]; exact hAfterFl1 expFl)
                              clear hJfl2; sym => fsteps_nogrp; ftactic => exact hJ
          · have hJ := hAfterLoop 0#32 us slow step expFl rgC vEC vCC vLC vEsC vACC mC hgC hsnC
              hVC hmC
            clear ihC; sym => fsteps_nogrp; ftactic => exact hJ

end

#assert_std3 sfExpr_bvar_wp
#assert_std3 sfExpr_lit_wp
#assert_std3 sfExpr_sort_wp
#assert_std3 sfExpr_const_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprLeaf
