/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprLeaf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprComp
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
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
# General Compiled-C0 `lk_expr_check_structural` WP (`SingleFile/UnivArenaSnapWpExpr`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
`100%` `#assert_std3`) master compiled-C0 FrameCalc WP for
`Env/Environment.lean:lk_expr_check_structural` covering **ALL
12 `LkExpr` constructors** (`bvar`, `fvar`, `mvar`, `sort`, `const`, `app`, `lam`, `forallE`,
`letE`, `lit`, `mdata`, `proj`), lifted directly into `sfCanonΓL1 lkSfRtLiveMod ro`:
- `lk_expr_check_structural_gen_wp`
- `sfCanonΓL1_has_expr_check_structural_gen`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExpr

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprLeaf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprComp
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpExpr leaked arch imports: {arch.toList}"

private theorem list_exists_snoc_e {α : Type} : ∀ {xs : List α}, xs ≠ [] → ∃ ys y, xs = ys ++ [y]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: tl, _ =>
    let ⟨ys, z, hz⟩ := list_exists_snoc_e (xs := y :: tl) (by simp)
    ⟨x :: ys, z, by simp [hz]⟩

private theorem bv64_sub1_toNat_e {x : BitVec 64} (h : 0 < x.toNat) :
    (x - (1 : BitVec 64)).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
    (by rw [show ((1 : BitVec 64)).toNat = 1 from rfl]; omega)),
    show ((1 : BitVec 64)).toNat = 1 from rfl]

private theorem hdr_fields_top (hdr : LeanObjHdr) :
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

private theorem list_sub_filt_e {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : xs = ys.filter p) : List.Sublist xs ys := by
  rw [h]; exact List.filter_sublist

private theorem sfExpr_comp_tag_ne_leaf {H : LkHeapMap} {cur : BitVec 64} {ex : LkExpr}
    {hdr : LeanObjHdr} {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty cur hdr.tag.toNat objs sc)
    (hcurLive : LiveExprIn H cur ex) (hComp : SfExprIsComp ex) :
    (hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 0#32 ∧
    (hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 9#32 ∧
    (hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 3#32 ∧
    (hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 4#32 := by
  have hF := hdr_fields_top hdr
  have mkT : ∀ {t : Nat} {os : List (BitVec 64)} {s : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty cur t os s → hdr.tag.toNat = t := by
    intro t os s hc0
    rcases hc with ⟨_, _, ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hp1, _⟩⟩
    · rcases hc0 with ⟨_, _, ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp2, _⟩⟩
      · rw [ho1] at ho2; injection ho2 with hEq; subst hEq; omega
      · cases hp2
    · cases hp1
  have hGe : hdr.tag = 5#8 ∨ hdr.tag = 6#8 ∨ hdr.tag = 7#8 ∨ hdr.tag = 8#8 ∨
      hdr.tag = 10#8 ∨ hdr.tag = 11#8 := by
    cases ex with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => cases hComp
    | app _ _ =>
      obtain ⟨_, _, hc0, _⟩ := hcurLive; exact Or.inl (BitVec.eq_of_toNat_eq (mkT hc0))
    | lam _ _ _ _ =>
      obtain ⟨_, _, _, hc0, _⟩ := hcurLive; exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (mkT hc0)))
    | forallE _ _ _ _ =>
      obtain ⟨_, _, _, hc0, _⟩ := hcurLive
      exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq (mkT hc0))))
    | letE _ _ _ _ _ =>
      obtain ⟨_, _, _, _, hc0, _⟩ := hcurLive
      exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq (mkT hc0)))))
    | mdata _ _ =>
      obtain ⟨_, _, hc0, _⟩ := hcurLive
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq (mkT hc0))))))
    | proj _ _ _ =>
      obtain ⟨_, _, _, hc0, _⟩ := hcurLive
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq (mkT hc0))))))
  rcases hGe with h | h | h | h | h | h <;> (rw [hF.1, h]; decide)

private theorem sfExpr_tag_dispatch_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt e vis cap stk top cur : BitVec 64} {H : LkHeapMap} {ex : LkExpr}
    {fs' : List (BitVec 64 × LkExpr × Bool)} {regs0 regs : List RegionEntry}
    {live0 liveBase : AllocMap} {Extra : Mem 64 → Prop} {mR mL : Mem 64}
    {sCap visAC : Nat} {ws : List (BitVec 64)} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {hdr : LeanObjHdr}
    {objs : List (BitVec 64)} {sc : List UInt8} {Re : Mem 64 → Prop}
    {Jbrk L Jcont : Cont [i64, i64, i64, i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hLvlChk : Γ.Has "lk_level_check_with_vis" sfLevelCheckWithVis0Spec)
    (hFr : SfLiveHeapInFrame rt H live0 mR)
    (hSub0 : ∀ p c, live0 p = some c → liveBase p = some c)
    (hrt0 : rt ≠ 0#64) (hvis0 : vis ≠ 0#64)
    (hgeom : SameRegionsGeom regs0 regs) (hstk : stk ≠ 0#64)
    (hcapPos : 32 ≤ cap.toNat) (hcapLe : cap.toNat ≤ 0x01000000)
    (hwsLen : ws.length = 2 * cap.toNat) (hsCapLe : 16 * cap.toNat ≤ sCap)
    (hsCapFit : sCap ≤ 2 ^ 64) (htopSub : (top - (1 : BitVec 64)).toNat = fs'.length)
    (hfs'Le : fs'.length ≤ cap.toNat) (hwsOk' : sfExprStkWordsOk fs' ws)
    (hcurLive : LiveExprIn H cur ex)
    (hfs'Live : ∀ fr ∈ fs', LiveExprIn H fr.1 fr.2.1 ∧ (fr.2.2 = true → SfExprIsComp fr.2.1))
    (hc : LkTwoZoneCtor H LkPersistMap.empty cur hdr.tag.toNat objs sc)
    (hoth : hdr.other.toNat = objs.length)
    (hcs : 8 + objs.length * 8 + sc.length ≤ hdr.csSz.toNat)
    (htNeM : (hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 2#32)
    (htNeF : (hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 1#32)
    (hmE : (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ array64 (cur + 8#64) objs ⋆
      cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) ex.data ⋆ Re) mL)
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
        Jcont (cap, stk, top - (1 : BitVec 64), 0#32, ()) mC)
    (hPushL : ∀ (st' : List (BitVec 64 × LkExpr × Bool) × BitVec 64 × BitVec 64 × BitVec 64 ×
        BitVec 32) (ml' : Mem 64),
        st'.2.2.2.2 = 0#32 →
        sfExprStkMeasure st'.1 + 1 < sfExprStkMeasure (fs' ++ [(cur, ex, false)]) + 1 →
        SfExprLoopInv rt vis H regs0 liveBase Extra mR st' ml' →
        Jcont (st'.2.1, st'.2.2.1, st'.2.2.2.1, 0#32, ()) ml') :
    wp Γ Q X (sfExprTagDispatchExpr rt e vis Jbrk L Jcont cap stk top cur hdr.toWord) mL := by
  dsimp only [sfExprTagDispatchExpr, sfExprIterExpr, kTE, kFE, kL0E, kL0E32,
    kLetE, kLoadE, kCallE, kJnzTE, kJnzEE, kGrpB0E, kGrpEE, kSkipStoreE, kSkipLoadE,
    lk_expr_check_structural_body, Blocks.get]
  have hinvL := sfExpr_liveAt hFr hSub0 hVOk hstkNone (R := array64 stk ws ⋆
    region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
    lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC)
    (by fperm hmL)
  have mkT : ∀ {t : Nat} {os : List (BitVec 64)} {s : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty cur t os s →
      hdr.tag.toNat = t ∧ objs = os ∧ sc = s := by
    intro t os s hc0
    rcases hc with ⟨_, _, ⟨o1, ho1, ht1, _, hp1⟩ | ⟨_, hp1, _⟩⟩
    · rcases hc0 with ⟨_, _, ⟨o2, ho2, ht2, _, hp2⟩ | ⟨_, hp2, _⟩⟩
      · rw [ho1] at ho2; injection ho2 with hEq; subst hEq
        rw [hp1] at hp2; injection hp2 with hos hsc; subst hos hsc
        exact ⟨by omega, rfl, rfl⟩
      · cases hp2
    · cases hp1
  have hF := hdr_fields_top hdr
  rintro ⟨_J0, ⟨⟩⟩ ⟨hJ0, _⟩
  cases ex with
  | fvar _ =>
    rcases hcurLive with ⟨_, hc0, _⟩; obtain ⟨ht, _, _⟩ := mkT hc0
    exact absurd (by rw [hF.1, show hdr.tag = 1#8 from BitVec.eq_of_toNat_eq ht]; rfl) htNeF
  | mvar _ =>
    rcases hcurLive with ⟨_, hc0, _⟩; obtain ⟨ht, _, _⟩ := mkT hc0
    exact absurd (by rw [hF.1, show hdr.tag = 2#8 from BitVec.eq_of_toNat_eq ht]; rfl) htNeM
  | bvar i =>
    obtain ⟨ip, hc0, _⟩ := id hcurLive
    obtain ⟨ht, rfl, rfl⟩ := mkT hc0
    have hTag0 : hdr.tag = 0#8 := BitVec.eq_of_toNat_eq ht
    have hOth1 : hdr.other = 1#8 := BitVec.eq_of_toNat_eq (by simpa using hoth)
    have hCs24 : 24 ≤ hdr.csSz.toNat := by simpa [scalarToBytes, Ty.bytes, Ty.size] using hcs
    have hT32 : (hdr.toWord >>> (56 : Nat)).setWidth 32 = 0#32 := by rw [hF.1, hTag0]; rfl
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinvL hc0 (i := 0) (by simp)
    sym => fstep; fstep; ftactic =>
      have hSub := sfExpr_bvar_wp (Q := Q) (X := X) (e := e) (hdr := hdr) (ex := .bvar i)
        (Jbrk := Jbrk) (L := L) (Jcont := Jcont) (J0 := _J0)
        hIns hGet hData hgeom hTag0 hOth1 hCs24 (by simpa using hR0)
        (by fperm hmE) hstkNone hVOk hmL hFail
        (fun rgC vE' vC' vL' vEs' vAC' mC hgC hsnC hVC hmC =>
          hJ0 _ mC (by rw [wp_jump]; exact hPopJcont rgC vE' vC' vL' vEs' vAC' mC hgC hsnC hVC hmC))
      exact hSub
  | lit l =>
    obtain ⟨lp, hc0, hLitL⟩ := id hcurLive
    obtain ⟨ht, rfl, rfl⟩ := mkT hc0
    have hTag9 : hdr.tag = 9#8 := BitVec.eq_of_toNat_eq ht
    have hOth1 : hdr.other = 1#8 := BitVec.eq_of_toNat_eq (by simpa using hoth)
    have hCs24 : 24 ≤ hdr.csSz.toNat := by simpa [scalarToBytes, Ty.bytes, Ty.size] using hcs
    have hT32 : (hdr.toWord >>> (56 : Nat)).setWidth 32 = 9#32 := by rw [hF.1, hTag9]; rfl
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinvL hc0 (i := 0) (by simp)
    sym => fstep; fstep; ftactic =>
      rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩
      sym => fstep; fstep; ftactic =>
        have hSub := sfExpr_lit_wp (Q := Q) (X := X) (e := e) (hdr := hdr) (ex := .lit l)
          (Jbrk := Jbrk) (L := L) (Jcont := Jcont) (J0 := _J0) (J1 := _J1)
          hIns hGet hData hFr hSub0 hgeom hTag9 hOth1 hCs24 hLitL (by simpa using hR0)
          (by fperm hmE) hstkNone hVOk hmL hFail
          (fun rgC vE' vC' vL' vEs' vAC' mC hgC hsnC hVC hmC =>
            hJ1 _ mC (by
              rw [wp_jump]
              exact hJ0 _ mC (by
                rw [wp_jump]; exact hPopJcont rgC vE' vC' vL' vEs' vAC' mC hgC hsnC hVC hmC)))
        exact hSub
  | sort u =>
    obtain ⟨up, hc0, huL, _⟩ := id hcurLive
    obtain ⟨ht, rfl, rfl⟩ := mkT hc0
    have hTag3 : hdr.tag = 3#8 := BitVec.eq_of_toNat_eq ht
    have hOth1 : hdr.other = 1#8 := BitVec.eq_of_toNat_eq (by simpa using hoth)
    have hCs24 : 24 ≤ hdr.csSz.toNat := by simpa [scalarToBytes, Ty.bytes, Ty.size] using hcs
    have hT32 : (hdr.toWord >>> (56 : Nat)).setWidth 32 = 3#32 := by rw [hF.1, hTag3]; rfl
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinvL hc0 (i := 0) (by simp)
    sym => fstep; fstep; ftactic =>
      rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩
      sym => fstep; fstep; ftactic =>
        rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩
        sym => fstep; fstep; ftactic =>
          have hSub := sfExpr_sort_wp (Q := Q) (X := X) (e := e) (hdr := hdr) (ex := .sort u)
            (Jbrk := Jbrk) (L := L) (Jcont := Jcont) (J0 := _J0) (J1 := _J1) (J2 := _J2)
            hGetOr hIns hGet hData hLvlChk hFr hSub0 hrt0 hvis0 hgeom hTag3 hOth1 hCs24
            hcurLive huL (by simpa using hR0) hstkNone hVOk hmL hFail
            (fun rgC vE' vC' vL' vEs' vAC' mC hgC hsnC hVC hmC =>
              hJ2 _ mC (by
                rw [wp_jump]; exact hJ1 _ mC (by
                  rw [wp_jump]; exact hJ0 _ mC (by
                    rw [wp_jump]; exact hPopJcont rgC vE' vC' vL' vEs' vAC' mC hgC hsnC hVC hmC))))
          exact hSub
  | const nm us =>
    obtain ⟨np, usp, hc0, _, husL, _⟩ := id hcurLive
    obtain ⟨ht, rfl, rfl⟩ := mkT hc0
    have hTag4 : hdr.tag = 4#8 := BitVec.eq_of_toNat_eq ht
    have hOth2 : hdr.other = 2#8 := BitVec.eq_of_toNat_eq (by simpa using hoth)
    have hCs32 : 32 ≤ hdr.csSz.toNat := by simpa [scalarToBytes, Ty.bytes, Ty.size] using hcs
    have hT32 : (hdr.toWord >>> (56 : Nat)).setWidth 32 = 4#32 := by rw [hF.1, hTag4]; rfl
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinvL hc0 (i := 0) (by simp)
    obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinvL hc0 (i := 1) (by simp)
    sym => fstep; fstep; ftactic =>
      rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩
      sym => fstep; fstep; ftactic =>
        rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩
        sym => fstep; fstep; ftactic =>
          rintro ⟨_J3, ⟨⟩⟩ ⟨hJ3, _⟩
          sym => fstep; fstep; ftactic =>
            have hSub := sfExpr_const_wp (Q := Q) (X := X) (e := e) (hdr := hdr)
              (ex := .const nm us) (Jbrk := Jbrk) (L := L) (Jcont := Jcont) (J0 := _J0) (J1 := _J1)
              (J2 := _J2) (J3 := _J3)
              hGetOr hIns hGet hData hLvlChk hFr hSub0 hrt0 hvis0 hgeom hTag4 hOth2 hCs32
              hcurLive husL (by simpa using hR0)
              (by simpa [show 8 + 1 * 8 = 16 by decide] using hR1) hstkNone hVOk hmL hFail
              (fun rgC vE' vC' vL' vEs' vAC' mC hgC hsnC hVC hmC =>
                hJ3 _ mC (by
                  rw [wp_jump]; exact hJ2 _ mC (by
                    rw [wp_jump]; exact hJ1 _ mC (by
                      rw [wp_jump]; exact hJ0 _ mC (by
                        rw [wp_jump]
                        exact hPopJcont rgC vE' vC' vL' vEs' vAC' mC hgC hsnC hVC hmC)))))
            exact hSub
  | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    have hNeLeaf := sfExpr_comp_tag_ne_leaf hc hcurLive trivial
    sym => fstep; fstep; ftactic =>
      rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩
      sym => fstep; fstep; ftactic =>
        rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩
        sym => fstep; fstep; ftactic =>
          rintro ⟨_J3, ⟨⟩⟩ ⟨hJ3, _⟩
          sym => fstep; fstep; ftactic =>
            have hSub := sfExpr_comp_wp (Q := Q) (X := X) (e := e) (hdr := hdr)
              (Jbrk := Jbrk) (L := L) (Jcont := Jcont) (J0 := _J0) (J1 := _J1) (J2 := _J2)
              (J3 := _J3) hRealloc hIns hGet hFr hSub0 hgeom hstk hcapPos hcapLe hwsLen hsCapLe
              hsCapFit htopSub hfs'Le hwsOk' hcurLive trivial ⟨_, by fperm hmE⟩ hfs'Live
              hstkNone hVOk hmL hFail (fun st' ml' h0 hlt hInv' =>
                hJ3 _ ml' (by
                  rw [wp_jump]; exact hJ2 _ ml' (by
                    rw [wp_jump]; exact hJ1 _ ml' (by
                      rw [wp_jump]; exact hJ0 _ ml' (by
                        rw [wp_jump]; exact hPushL st' ml' h0 hlt hInv')))))
            exact hSub

public section

/-- **General compiled-C0 WP for `lk_expr_check_structural.body`** covering **ALL 12 `LkExpr`
constructors** (zero `Sort 0/1` restriction, zero leak on all exit codes `0/4/5/13/15`). -/
theorem lk_expr_check_structural_gen_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γ.Has "lk_hmap_init" lkHmapInitSpec)
    (hDest : Γ.Has "lk_hmap_destroy" lkHmapDestroySpec)
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hHasM : Γ.Has "lk_expr_has_mvar" lkExprHasMVarSpec)
    (hHasF : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec)
    (hLvlChk : Γ.Has "lk_level_check_with_vis" sfLevelCheckWithVis0Spec) :
    ∀ xs m Q X, sfExprCheckStructuralGenSpec xs m Q X →
      Func.wp Γ lk_expr_check_structural.body xs m Q X := by
  dsimp [lk_expr_check_structural]
  rintro ⟨rt, e, ⟨⟩⟩ m0 Q X ⟨hrt0, H, eE, regs0, live0, mR, hinv0, heE, hm0, hQ⟩
  unfold Func.wp lk_expr_check_structural_body
  have hFr : SfLiveHeapInFrame rt H live0 mR := sfLiveHeapInFrame_of_inv hinv0 hm0
  obtain ⟨he0, hens, hdr0, objs0, _, R0, _, _, _, _, _, hmE0⟩ :=
    liveExpr_base_e hinv0 heE
  have heAnd0 := (isTaggedScalar_false_iff_and1_eq e).mp hens
  have hmE0' : (LeanObjHdr.bytesRep.atPtr e hdr0 ⋆ (array64 (e + 8#64) objs0 ⋆
      cell64 (e + 8#64 + (hdr0.other.setWidth 64 <<< 3)) eE.data ⋆ R0)) m0 := by fperm hmE0
  have hmHdr0 : (cell64 e hdr0.toWord ⋆ (array64 (e + 8#64) objs0 ⋆
      cell64 (e + 8#64 + (hdr0.other.setWidth 64 <<< 3)) eE.data ⋆ R0)) m0 := hmE0'
  have hPack0 := And.intro trivial hm0; clear hm0
  by_cases htagM0 : (hdr0.toWord >>> (56 : Nat)).setWidth 32 = 2#32
  · have hq := hQ 4#32 regs0 m0 (SameRegionsGeom.refl _) hPack0.2
    clear hQ hPack0; sym => fsteps
  · sym => fsteps_nogrp <;> ftactic =>
      first
      | exact hQ _ regs0 m0 (SameRegionsGeom.refl _) hPack0.2
      | (have hm0 := hPack0.2; clear hPack0 hmHdr0
         apply wp_call_of_spec; apply hHasM
         dsimp only [vals, Arg.val, lkExprHasMVarSpec, lkExprDataSpec]
         refine ⟨hdr0, eE.data, array64 (e + 8#64) objs0 ⋆ R0, by fperm hmE0, ?_⟩
         by_cases hmv0 : (lkDataHasExprMVar eE.data || lkDataHasLevelMVar eE.data) = true
         · rw [ite_eq_left hmv0]
           have hq := hQ 4#32 regs0 m0 (SameRegionsGeom.refl _) hm0
           clear hQ; sym => fsteps
         · rw [ite_eq_right hmv0]
           by_cases htagF0 : (hdr0.toWord >>> (56 : Nat)).setWidth 32 = 1#32
           · have hq := hQ 5#32 regs0 m0 (SameRegionsGeom.refl _) hm0
             clear hQ; sym => fsteps
           · sym => fsteps_nogrp; ftactic =>
               apply wp_call_of_spec; apply hHasF
               dsimp only [vals, Arg.val, lkExprHasFVarSpec, lkExprDataSpec]
               refine ⟨hdr0, eE.data, array64 (e + 8#64) objs0 ⋆ R0, by fperm hmE0, ?_⟩
               by_cases hfv0 : lkDataHasFVar eE.data = true
               · rw [ite_eq_left hfv0]
                 have hq := hQ 5#32 regs0 m0 (SameRegionsGeom.refl _) hm0
                 clear hQ; sym => fsteps
               · rw [ite_eq_right hfv0]; sym => fsteps_nogrp; ftactic =>
                   apply wp_call_of_spec; apply hMalloc
                   dsimp only [vals, Arg.val, c0MheapMallocSpec]
                   refine ⟨regs0, live0, Eq mR, hm0, fun vis m1 hresV => ?_⟩
                   rcases hresV with ⟨rfl, _, hm1⟩ |
                       ⟨regs1, mCap, hg1, hvis0, _, hle32, _, _, _, hmCapFit, hvisNone0, hm1⟩
                   · have hq := hQ 15#32 regs0 m1 (SameRegionsGeom.refl _) hm1
                     clear hQ; sym => fsteps
                   · have hm32 : 32 ≤ mCap := by change 32 ≤ mCap at hle32; exact hle32
                     have hmCapLe : mCap ≤ 2 ^ 64 := by omega
                     have hspV := FullWpBadHdr.sf_region_split (a := vis) (n₁ := 32)
                       (n₂ := mCap - 32) (m := m1)
                       (R := MultiHeapInv rt regs1 (AllocMap.insert live0 vis mCap) ⋆ Eq mR)
                       (by omega) (by rw [show 32 + (mCap - 32) = mCap by omega]; fperm hm1)
                     obtain ⟨vws, hvLen, hm1v⟩ := sf_region_split_u64s (n := 4) (base := vis)
                       (m := m1)
                       (R := region (vis + 32#64) (mCap - 32) ⋆
                         MultiHeapInv rt regs1 (AllocMap.insert live0 vis mCap) ⋆ Eq mR)
                       (by decide) (by fperm hspV)
                     rcases vws with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> simp at hvLen
                     have hm1h : (lkHmapHdrMem vis v0 v1 v2 v3 ⋆
                         (region (vis + 32#64) (mCap - 32) ⋆
                          MultiHeapInv rt regs1 (AllocMap.insert live0 vis mCap) ⋆ Eq mR)) m1 := by
                       unfold lkHmapHdrMem; simp only [array64, sep_emp, BitVec.add_assoc] at hm1v
                       fperm hm1v
                     sym => fsteps_nogrp; ftactic =>
                       apply wp_call_of_spec; apply hInit
                       dsimp only [vals, Arg.val, lkHmapInitSpec]
                       refine ⟨v0, v1, v2, v3, region (vis + 32#64) (mCap - 32) ⋆
                         MultiHeapInv rt regs1 (AllocMap.insert live0 vis mCap) ⋆ Eq mR,
                         hm1h, fun m2 hm2 => ?_⟩
                       sym => fsteps_nogrp; ftactic =>
                         apply wp_call_of_spec; apply hMalloc
                         dsimp only [vals, Arg.val, c0MheapMallocSpec]
                         refine ⟨regs1, AllocMap.insert live0 vis mCap,
                           lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆
                             region (vis + 32#64) (mCap - 32) ⋆ Eq mR, by fperm hm2,
                           fun stk0 m3 hresS => ?_⟩
                         rcases hresS with ⟨rfl, _, hm3⟩ |
                             ⟨regs2, sCap0, hg2, hstk0, _, hle512, _, _, _, hsFit0, hstkNone0, hm3⟩
                         · have h4 : (array64 vis [0#64, 0#64, 0#64, 0#64] ⋆
                               (region (vis + 32#64) (mCap - 32) ⋆
                                MultiHeapInv rt regs1 (AllocMap.insert live0 vis mCap) ⋆
                                  Eq mR)) m3 := by
                             simp only [array64, sep_emp, BitVec.add_assoc]
                             unfold lkHmapHdrMem at hm3; fperm hm3
                           have hR32 := sep_mono (P' := region vis 32)
                             (fun _ ha => array64_to_region (by simp) ha) h4
                           have hR32' : ((region vis 32 ⋆ region (vis + 32#64) (mCap - 32)) ⋆
                               (MultiHeapInv rt regs1 (AllocMap.insert live0 vis mCap) ⋆
                                 Eq mR)) m3 := by fperm hR32
                           rw [region_merge_eq (a := vis) (n1 := 32) (n2 := mCap - 32) (n := mCap)
                             (by omega) hmCapLe] at hR32'
                           have hErV : AllocMap.erase (AllocMap.insert live0 vis mCap) vis =
                               live0 := by
                             funext q; by_cases hq : q = vis
                             · subst hq; rw [AllocMap.erase_self, hvisNone0]
                             · rw [AllocMap.erase_ne _ hq, AllocMap.insert_ne _ hq]
                           sym => fsteps_nogrp; ftactic =>
                             apply wp_call_of_spec; apply hFree
                             dsimp only [vals, Arg.val, c0MheapFreeSpec]
                             refine ⟨regs1, AllocMap.insert live0 vis mCap, Eq mR, ?_⟩
                             rw [ite_eq_right hvis0]
                             refine ⟨mCap, AllocMap.insert_self _ _ _, by fperm hR32',
                               fun rgF mF hgF hmF => ?_⟩
                             rw [hErV] at hmF
                             have hq := hQ 15#32 rgF mF (sf_geom_trans hg1 hgF) hmF
                             clear hQ; sym => fsteps
                         · have hs512 : 512 ≤ sCap0 := by change 512 ≤ sCap0 at hle512; exact hle512
                           have hspS := FullWpBadHdr.sf_region_split (a := stk0) (n₁ := 512)
                             (n₂ := sCap0 - 512) (m := m3)
                             (R := MultiHeapInv rt regs2
                               (AllocMap.insert (AllocMap.insert live0 vis mCap) stk0 sCap0) ⋆
                               lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆
                               region (vis + 32#64) (mCap - 32) ⋆ Eq mR)
                             (by omega)
                             (by rw [show 512 + (sCap0 - 512) = sCap0 by omega]; fperm hm3)
                           obtain ⟨ws0, hws0Len, hm3a⟩ := sf_region_split_u64s (n := 64)
                             (base := stk0) (m := m3)
                             (R := region (stk0 + 512#64) (sCap0 - 512) ⋆
                               MultiHeapInv rt regs2
                                 (AllocMap.insert (AllocMap.insert live0 vis mCap) stk0 sCap0) ⋆
                               lkHmapHdrMem vis 0#64 0#64 0#64 0#64 ⋆
                               region (vis + 32#64) (mCap - 32) ⋆ Eq mR)
                             (by decide) (by fperm hspS)
                           have hfoc0 := sfArray64_focus_pair_bv (stk := stk0) (t := 0#64)
                             (idx := 0) (ws := ws0) rfl (by decide) (by omega) (by omega)
                             (by fperm hm3a)
                           simp only [show (0#64 : BitVec 64) <<< (1 : Nat) = 0#64 by decide]
                             at hfoc0
                           clear hm3a hspS hm3 hm2 hspV hm1
                           sym => fsteps_nogrp; ftactic =>
                             rename_i m4 hm4
                             have hm4a := sfArray64_unfocus_pair_bv (stk := stk0) (t := 0#64)
                               (v0 := e) (v1 := 0#64) (ws := ws0) (idx := 0)
                               (by simp only
                                     [show (0#64 : BitVec 64) <<< (1 : Nat) = 0#64 by decide]
                                   fperm hm4)
                               rfl (by decide) (by omega) (by omega)
                             let liveBase := AllocMap.insert live0 vis mCap
                             have hSub0 : ∀ p c, live0 p = some c → liveBase p = some c := by
                               intro p c hp; dsimp only [liveBase]
                               have hne : p ≠ vis := fun h => by
                                 subst h; rw [hvisNone0] at hp; cases hp
                               rw [AllocMap.insert_ne _ hne]; exact hp
                             have hVOk0 : SfVisOk liveBase 0#64 0#64 0#64 [] 0 :=
                               ⟨fun h => absurd rfl h, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl,
                                fun h => absurd rfl h⟩
                             rintro ⟨_Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩
                             refine wp_while_record_mem (ts := [i64, i64, i64, i32])
                               (α := List (BitVec 64 × LkExpr × Bool) × BitVec 64 × BitVec 64 ×
                                 BitVec 64 × BitVec 32)
                               (fun s => (s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2, ()))
                               (fun s => if s.2.2.2.2 = 0#32 then sfExprStkMeasure s.1 + 1 else 0)
                               (SfExprLoopInv rt vis H regs0 liveBase
                                 (region (vis + 32#64) (mCap - 32)) mR)
                               (fun _L hL0 => hL0 ([(e, eE, false)], 32#64, stk0, 1#64, 0#32) m4
                                 ⟨regs2, sCap0, (ws0.set 0 e).set 1 0#64, 0#64, 0#64, 0#64, [], 0,
                                   sf_geom_trans hg1 hg2, hstk0, by decide, by decide,
                                   by simp [hws0Len], by simpa using hs512, by omega, rfl, by simp,
                                   ⟨by simp [hws0Len], fun i hi => by
                                     have hi0 : i = 0 := by simp at hi; omega
                                     subst hi0; simp [List.getElem_set_ne, List.getElem_set_self]⟩,
                                   fun fr hfr => by
                                     simp only [List.mem_singleton] at hfr; subst hfr
                                     exact ⟨heE, fun h => by cases h⟩,
                                   by simpa [sfHmapLive, liveBase] using hstkNone0, hVOk0,
                                   by simp only [sfHmapLive, lkSlot24BufFoot, ↓reduceIte, sep_emp]
                                      fperm hm4a⟩)
                               fun _L ⟨fs, cap, stk, top, err⟩ mL
                                 ⟨regs, sCap, ws, visE, visCap, visLen, visEs, visAC,
                                   hgeom, hstk, hcapPos, hcapLe, hwsLen, hsCapLe, hsCapFit,
                                   htopLen, hfsLe, hwsOk, hfsLive, hstkNone, hVOk, hmL⟩ ih => ?_
                             dsimp only [Blocks.get] at hJbrk ⊢
                             by_cases hLoop : top ≠ 0#64 ∧ err = 0#32
                             · rcases hLoop with ⟨htop0, rfl⟩
                               have hgt : BitVec.ult 0#64 top = true := by
                                 unfold BitVec.ult; change decide (0 < top.toNat) = true
                                 exact decide_eq_true
                                   (Nat.pos_of_ne_zero fun h => htop0 (BitVec.eq_of_toNat_eq h))
                               have hfsNe : fs ≠ [] := fun h => by
                                 rw [h] at htopLen; exact htop0 (BitVec.eq_of_toNat_eq htopLen)
                               obtain ⟨fs', ⟨cur, ex, post⟩, rfl⟩ := list_exists_snoc_e hfsNe
                               have htopSub : (top - (1 : BitVec 64)).toNat = fs'.length := by
                                 rw [bv64_sub1_toNat_e (by rw [htopLen, List.length_append]; simp),
                                   htopLen, List.length_append]; simp
                               have hfs'Lt : fs'.length < cap.toNat := by
                                 rw [List.length_append] at hfsLe; simp at hfsLe; omega
                               have hfs'Le : fs'.length ≤ cap.toNat := Nat.le_of_lt hfs'Lt
                               have hfoc := sfArray64_focus_pair_bv (stk := stk)
                                 (t := top - (1 : BitVec 64)) (idx := fs'.length) (ws := ws)
                                 htopSub (by omega) (by omega) (by omega) (by fperm hmL)
                               obtain ⟨_, hgetCur, hgetPost, hwsOk'⟩ := sfExprStkWordsOk_pop hwsOk
                               rw [hgetCur, hgetPost] at hfoc
                               have hcurLive : LiveExprIn H cur ex :=
                                 (hfsLive (cur, ex, post) (by simp)).1
                               have hcurComp : post = true → SfExprIsComp ex :=
                                 (hfsLive (cur, ex, post) (by simp)).2
                               have hfs'Live : ∀ fr ∈ fs', LiveExprIn H fr.1 fr.2.1 ∧
                                   (fr.2.2 = true → SfExprIsComp fr.2.1) :=
                                 fun fr hfr => hfsLive fr (List.mem_append_left _ hfr)
                               have hFail : ∀ (errR : BitVec 32) (rgF : List RegionEntry)
                                   (vE' vC' vL' : BitVec 64)
                                   (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat)
                                   (mF : Mem 64),
                                   SameRegionsGeom regs0 rgF →
                                   sfHmapLive vE' vAC' liveBase stk = none →
                                   SfVisOk liveBase vE' vC' vL' vEs' vAC' →
                                   (MultiHeapInv rt rgF
                                     (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
                                    array64 stk ws ⋆
                                    region (stk + BitVec.ofNat 64 (16 * cap.toNat))
                                      (sCap - 16 * cap.toNat) ⋆
                                    lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆
                                    lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
                                    region (vis + 32#64) (mCap - 32) ⋆ Eq mR) mF →
                                   _Jbrk (cap, stk, top - (1 : BitVec 64), errR, ()) mF :=
                                 fun errR rgF vE' vC' vL' vEs' vAC' mF hgF hsnF hVF hmF =>
                                   hJbrk _ mF (sfExpr_break_wp hDest hFree hgF hvis0 hm32 hmCapLe
                                     hvisNone0 hstk hcapLe hwsLen hsCapLe hsCapFit hsnF hVF hmF hQ)
                               have hPopCont : ∀ (rgC : List RegionEntry) (vE' vC' vL' : BitVec 64)
                                   (vEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (vAC' : Nat)
                                   (mC : Mem 64),
                                   SameRegionsGeom regs0 rgC →
                                   sfHmapLive vE' vAC' liveBase stk = none →
                                   SfVisOk liveBase vE' vC' vL' vEs' vAC' →
                                   (MultiHeapInv rt rgC
                                     (AllocMap.insert (sfHmapLive vE' vAC' liveBase) stk sCap) ⋆
                                    array64 stk ws ⋆
                                    region (stk + BitVec.ofNat 64 (16 * cap.toNat))
                                      (sCap - 16 * cap.toNat) ⋆
                                    lkHmapHdrMem vis vE' vC' vL' 0#64 ⋆
                                    lkSlot24BufFoot vE' vC' vEs' vAC' ⋆
                                    region (vis + 32#64) (mCap - 32) ⋆ Eq mR) mC →
                                   _L (cap, stk, top - (1 : BitVec 64), 0#32, ()) mC :=
                                 fun rgC vE' vC' vL' vEs' vAC' mC hgC hsnC hVC hmC => by
                                   refine ih (fs', cap, stk, top - (1 : BitVec 64), 0#32) mC ?_
                                     ⟨rgC, sCap, ws, vE', vC', vL', vEs', vAC', hgC, hstk, hcapPos,
                                       hcapLe, hwsLen, hsCapLe, hsCapFit, htopSub, hfs'Le, hwsOk',
                                       hfs'Live, hsnC, hVC, hmC⟩
                                   dsimp only; rw [ite_eq_left rfl, ite_eq_left rfl,
                                     sfExprStkMeasure_append]
                                   cases post <;> simp only [sfExprStkMeasure, ↓reduceIte,
                                     Bool.false_eq_true] <;> omega
                               have hPackL := And.intro trivial hmL; clear hmL
                               sym => fsteps_nogrp; ftactic =>
                                 have hmL := hPackL.2; clear hPackL hfoc
                                 rintro ⟨_Jcont, ⟨⟩⟩ ⟨hJcont, _⟩
                                 cases post with
                                 | false =>
                                   have hinvL := sfExpr_liveAt hFr hSub0 hVOk hstkNone
                                     (R := array64 stk ws ⋆
                                       region (stk + BitVec.ofNat 64 (16 * cap.toNat))
                                         (sCap - 16 * cap.toNat) ⋆
                                       lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
                                       lkSlot24BufFoot visE visCap visEs visAC) (by fperm hmL)
                                   obtain ⟨hcur0, hcurns, hdr, objs, sc, Re, hcCur, _, hoth, hcs, _,
                                     hmE⟩ := liveExpr_base_e hinvL hcurLive
                                   have hcurAnd := (isTaggedScalar_false_iff_and1_eq cur).mp hcurns
                                   sym => fsteps_nogrp; ftactic =>
                                     apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
                                     refine sfVis_getOr_step hVOk (by fperm hmL) fun cv => ?_
                                     by_cases hcv0 : cv ≠ 0#64
                                     · by_cases hblk : (cv >>> (62 : Nat)) ≠ 0#64
                                       · have hJ := hFail 13#32 regs visE visCap visLen visEs visAC
                                           mL hgeom hstkNone hVOk hmL
                                         clear hJbrk hJcont ih
                                         sym => fsteps_nogrp; ftactic => exact hJ
                                       · have hblk0 : (cv >>> (62 : Nat)) = 0#64 :=
                                           Decidable.of_not_not hblk
                                         have hJ := hPopCont regs visE visCap visLen visEs visAC mL
                                           hgeom hstkNone hVOk hmL
                                         clear hJcont ih; sym => fsteps_nogrp; ftactic => exact hJ
                                     · have hcvEq : cv = 0#64 := Decidable.of_not_not hcv0
                                       have hmE' : (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
                                           (array64 (cur + 8#64) objs ⋆
                                            cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3))
                                              ex.data ⋆ Re)) mL := by fperm hmE
                                       have hmHdrW : (cell64 cur hdr.toWord ⋆
                                           (array64 (cur + 8#64) objs ⋆
                                            cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3))
                                              ex.data ⋆ Re)) mL := hmE'
                                       have hPack2 := And.intro trivial hmL; clear hmL
                                       by_cases htM : (hdr.toWord >>> (56 : Nat)).setWidth 32 = 2#32
                                       · have hJ :=
                                           hFail 4#32 regs visE visCap visLen visEs visAC mL
                                           hgeom hstkNone hVOk hPack2.2
                                         clear hPack2 hJbrk hJcont ih
                                         sym => fsteps_nogrp; ftactic => exact hJ
                                       · by_cases htF :
                                           (hdr.toWord >>> (56 : Nat)).setWidth 32 = 1#32
                                         · have hJ := hFail 5#32 regs visE visCap visLen visEs visAC
                                             mL hgeom hstkNone hVOk hPack2.2
                                           clear hPack2 hJbrk hJcont ih
                                           sym => fsteps_nogrp; ftactic => exact hJ
                                         · sym => fsteps_nogrp; ftactic =>
                                             have hmL := hPack2.2; clear hPack2 hmHdrW
                                             have hSub := sfExpr_tag_dispatch_wp (Q := Q) (X := X)
                                               (e := e) (Jbrk := _Jbrk) (L := _L) (Jcont := _Jcont)
                                               hRealloc hGetOr hIns hGet hData hLvlChk hFr hSub0
                                               hrt0 hvis0 hgeom hstk hcapPos hcapLe hwsLen hsCapLe
                                               hsCapFit htopSub hfs'Le hwsOk' hcurLive hfs'Live
                                               hcCur
                                               hoth hcs htM htF hmE hstkNone hVOk hmL hFail
                                               (fun rgC vE' vC' vL' vEs' vAC' mC hgC hsnC hVC hmC =>
                                                 hJcont _ mC (by
                                                   rw [wp_jump]
                                                   exact hPopCont rgC vE' vC' vL' vEs' vAC' mC hgC
                                                     hsnC hVC hmC))
                                               (fun st' ml' h0 hlt hInv' =>
                                                 hJcont _ ml' (by
                                                   rw [wp_jump]
                                                   simpa only [vals, Arg.val, h0] using ih st' ml'
                                                     (by dsimp only; rw [h0, ite_eq_left rfl,
                                                           ite_eq_left rfl]; exact hlt) hInv'))
                                             exact hSub
                                 | true =>
                                   sym => fsteps_nogrp; ftactic =>
                                     have hSub := sfExpr_post_wp (Q := Q) (X := X) (e := e)
                                       (Jbrk := _Jbrk) (L := _L) (Jcont := _Jcont)
                                       hGetOr hIns hTag hGet hData hFr hSub0 hgeom hcurLive
                                       (hcurComp rfl) hstkNone hVOk hmL hFail
                                       (fun rgC vE' vC' vL' vEs' vAC' mC hgC hsnC hVC hmC =>
                                         hJcont _ mC (by
                                           rw [wp_jump]
                                           exact hPopCont rgC vE' vC' vL' vEs' vAC' mC hgC hsnC hVC
                                             hmC))
                                     exact hSub
                             · have hEx : BitVec.ult 0#64 top = false ∨ err ≠ 0#32 := by
                                 by_cases hr : err = 0#32
                                 · left; have ht0 : top = 0#64 :=
                                     Classical.byContradiction fun h => hLoop ⟨h, hr⟩
                                   subst ht0; rfl
                                 · right; exact hr
                               have hBr := hJbrk (cap, stk, top, err, ()) mL
                                 (sfExpr_break_wp hDest hFree hgeom hvis0 hm32 hmCapLe hvisNone0
                                   hstk hcapLe hwsLen hsCapLe hsCapFit hstkNone hVOk hmL hQ)
                               rcases hEx with h | h
                               · clear hJbrk ih; sym => fsteps_nogrp
                               · clear hJbrk ih; sym => fsteps_nogrp)

attribute [local irreducible] sfCanonΓL1

/-- Lifts general `sfExprCheckStructuralGenSpec` (ALL 12 `LkExpr` ctors) into
`sfCanonΓL1 lkSfRtLiveMod ro`! -/
theorem sfCanonΓL1_has_expr_check_structural_gen (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_check_structural" sfExprCheckStructuralGenSpec := by
  have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sub_filt_e (fun (f : Fn) =>
      f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" || f.name == "c0_mheap_realloc") rfl
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get, lk_expr_data] lkObj_fns :=
    list_sub_filt_e (fun (f : Fn) =>
      f.name == "lk_obj_tag" || f.name == "lk_ctor_get" || f.name == "lk_expr_data") rfl
  have hLv : List.Sublist [lk_list_head, lk_list_tail] lkLevel_fns :=
    list_sub_filt_e (fun (f : Fn) => f.name == "lk_list_head" || f.name == "lk_list_tail") rfl
  have hEx : List.Sublist [lk_expr_has_fvar, lk_expr_has_mvar] lkExpr_fns :=
    list_sub_filt_e (fun (f : Fn) => f.name == "lk_expr_has_fvar" || f.name == "lk_expr_has_mvar")
      rfl
  have hHm : List.Sublist [lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert]
      lkHashMap_fns :=
    list_sub_filt_e (fun (f : Fn) => f.name == "lk_hmap_init" || f.name == "lk_hmap_destroy" ||
      f.name == "lk_hmap_get_or" || f.name == "lk_hmap_insert") rfl
  have hCore : List.Sublist
      [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get, lk_expr_data,
       lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
       lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert]
      Core.Abstract.lkCoreFullMod.fns := by
    simpa using lkCore_sub_of_parts hMh hObj (List.nil_sublist _) hLv hEx hHm (List.nil_sublist _)
  have hRt : List.Sublist [lk_level_check_with_vis, lk_expr_check_structural]
      lkSfEnvLocalRt_fns :=
    list_sub_filt_e (fun (f : Fn) =>
      f.name == "lk_level_check_with_vis" || f.name == "lk_expr_check_structural") rfl
  have hPre : List.Sublist
      [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get, lk_expr_data,
       lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
       lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert]
      (Core.Abstract.lkCoreFullMod.fns ++ Env.Decl.lkDecl_fns ++ lkSfEnvLocalCore_fns) :=
    (hCore.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
  have hSub : List.Sublist
      ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get, lk_expr_data,
        lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
        lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert, lk_level_check_with_vis] ++
       [lk_expr_check_structural]) lkSfRtCoreEnv_fns := by
    have h1 := hPre.append hRt
    have h2 : List.Sublist
        ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get, lk_expr_data,
          lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
          lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert, lk_level_check_with_vis] ++
         [lk_expr_check_structural])
        (Core.Abstract.lkCoreFullMod.fns ++ Env.Decl.lkDecl_fns ++ lkSfEnvLocalCore_fns ++
          lkSfEnvLocalRt_fns) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1
    dsimp only [lkSfRtCoreEnv_fns]
    exact h2.trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _))))))))))
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
      lk_expr_data, lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
      lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert, lk_level_check_with_vis])
    (f := lk_expr_check_structural) hSub (by t_kernel_rfl) lk_expr_check_structural_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_expr_check_structural_gen_wp _
      (FullWpBadHdr.sfCanonΓL1_has_mheap_malloc ro hnd) (sfCanonΓL1_has_mheap_realloc ro hnd)
      (FullWpBadHdr.sfCanonΓL1_has_mheap_free ro hnd) (sfCanonΓL1_has_hmap_init ro hnd)
      (sfCanonΓL1_has_hmap_destroy ro hnd) (sfCanonΓL1_has_hmap_get_or ro hnd)
      (sfCanonΓL1_has_hmap_insert_sem ro hnd) (FullWpL1Check.sfCanonΓL1_has_obj_tag ro hnd)
      (FullWpL1Check.sfCanonΓL1_has_ctor_get ro hnd) (sfCanonΓL1_has_expr_data ro hnd)
      (sfCanonΓL1_has_expr_has_mvar ro hnd) (sfCanonΓL1_has_expr_has_fvar ro hnd)
      (sfCanonΓL1_has_level_check_with_vis_gen0 ro hnd) xs m Q _ hs)

end

#assert_std3 lk_expr_check_structural_gen_wp
#assert_std3 sfCanonΓL1_has_expr_check_structural_gen

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExpr
