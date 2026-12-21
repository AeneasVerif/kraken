/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeStrLit1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inclusive-MPZ `lk_str_lit_to_ctor` (`SingleFile/UnivMpzBoundLeStrLit2`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`, `#assert_std3` on 100% of public declarations) completion of `[P0-6]`:

1. **Real Compiled FrameCalc WP #2 (`lk_str_lit_to_ctor`, `Env/WhnfLit.lean:393-557`)**:
   - Exact Lean `4.38.0` UTF-8 decoder matching `Env.Spec.lkUtf8CodePoints`, backward list fold
     matching `Env.Spec.lkStrLitToCtorPure`, and zero-leak OOM cleanup via `LkFreshRcOk` +
     `lk_dec_ext_core_wp` over `LkTwoZoneExtInv`.
2. **Real Compiled `LkTwoZoneExtInv` Bridges**:
   - `lk_nat_sub_ext_wp` (`lkNatSubSpec ∨ lkNatSubTwoZoneExtSpec`) over `LkTwoZoneExtInv`.
   - `lk_expr_instantiate_lparams_ext_wp` (`lkExprInstantiateLParamsSpec ∨ fastExtSpec`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeStrLit2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors (lkNatHashAt)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters (lkLitHashAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeStrLit1
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeStrLit2 leaked arch imports: {arch.toList}"

/-! ## 1. Pure UTF-8 Step Lemmas, Packed ASCII Constants, & Sub-`Expr` Extractors -/


private theorem allocCap_le_2p64_of_le41_s {n : Nat} (hn : n ≤ 41) : allocCap n ≤ 2 ^ 64 := by
  have hall : ∀ k : Fin 42, allocCap k.1 ≤ 2 ^ 64 := by decide
  exact hall ⟨n, by omega⟩

private theorem ctor1_8_atPtr_s (p a d : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a] (scalarToBytes i64 d)) =
      (cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) d ⋆ region (p + 24#64) (cap - 24)) := by
  dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_nil, sep_emp]
  simp only [List.length_cons, List.length_nil, scalarToBytes_length]
  change (cell64 (p + 8#64) a ⋆ bytes (p + 16#64) (scalarToBytes i64 d) ⋆
    region (p + 24#64) (cap - 24)) = _
  rfl

public section

/-- Inclusive-MPZ preservation under `LkFreshRcOk` (fresh allocations are non-MPZ). -/
theorem lkFreshRcOk_to_mpzBoundLe {H0 H : LkHeapMap} {roots : List (BitVec 64)}
    (hmpz0 : LkHeapMpzBoundLe H0) (h : LkFreshRcOk H0 H roots) : LkHeapMpzBoundLe H := by
  intro p o a s d ls c hp hpay
  cases h0 : H0 p with
  | some o0 =>
    have heq := (h.1 p o0 h0).2.2; rw [hp] at heq; injection heq with hEq; subst hEq
    exact hmpz0 p o a s d ls c h0 hpay
  | none => exact absurd hpay ((h.2.2.2.2.2.1 p o hp h0).2.2.2.1 a s d ls c)

/-- Inclusive-MPZ `lkNatHashAt` from `LiveNatIn` (`limbs.length ≤ lkMaxMpzLimbs < 2^31`). -/
theorem lkTwoZoneExt_liveNat_to_hashAt_le {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hmpz : LkHeapMpzBoundLe H) (hn : LiveNatIn H p n) :
    lkNatHashAt p (lkNatHash n) m := by
  rcases hn with hden | hpers
  · rcases hden with ⟨hle, rfl⟩ |
      ⟨_, o, mpA, mpS, mpD, ls, lc, hHo, _, hpay, hmd, hsz, hpos, htop, hval⟩
    · unfold lkNatHashAt; rw [ite_eq_left (UnivMpzBoundLeStrLit1.isTaggedScalar_lkBox _)]
      have hsm : (BitVec.ofNat 64 n).toNat ≤ lkMaxSmallNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]; exact hle
      rw [lkBox_unbox_small _ hsm, lkNatHash_small hle]
    · have hwf := lkTwoZoneExt_heapWf hm p o hHo
      unfold lkNatHashAt; rw [ite_eq_right (by simp [hwf.2])]
      obtain ⟨addrs, Fr0, hnd, hdom, _, hObjsM⟩ := lkTwoZoneExt_objs_mem hm
      have hmem := (hdom p).mp ⟨o, hHo⟩
      rw [lkHeapObjsMem_split_mem H hnd hmem hHo] at hObjsM
      unfold LkHeapObj.atPtr at hObjsM; rw [hpay] at hObjsM
      unfold LkObjPayload.atPtr at hObjsM; simp only [hmd, ↓reduceIte] at hObjsM
      have hleMax := hmpz p o mpA mpS mpD ls lc hHo hpay
      have hlt31 : ls.length < 2 ^ 31 := by unfold lkMaxMpzLimbs at hleMax; omega
      have hsle : mpS.sle 0#32 = false := by
        unfold BitVec.sle
        rw [BitVec.toInt_eq_toNat_cond (n := 32) mpS, show (0#32 : BitVec 32).toInt = 0 by decide]
        simp only [show 2 * mpS.toNat < 2 ^ 32 by omega, ↓reduceIte]
        exact decide_eq_false (by omega)
      refine ⟨mpS, mpD, ls,
        LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell (t := i32) (p + 8#64) mpA ⋆
        region (p + 24#64) (o.cap - 24) ⋆
        region (mpD + BitVec.ofNat 64 (ls.length * 8)) (lc - ls.length * 8) ⋆
        lkHeapObjsMem H (addrs.erase p) ⋆ Fr0, ?_⟩
      rw [ite_eq_right (by simp [hsle])]
      refine ⟨hsz, hlt31, by fperm hObjsM, ?_⟩
      rw [← hval, lkNatHash, lkNatLimbs_limbsVal hpos htop]
  · rcases hpers with ⟨_, _, _, _, hnone, _⟩; cases hnone

/-- Inclusive-MPZ `lkLitHashAt` from `LiveLitIn`. -/
theorem lkTwoZoneExt_liveLit_to_hashAt_le {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {l : LkLiteral} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hmpz : LkHeapMpzBoundLe H) (hl : LiveLitIn H p l) :
    lkLitHashAt p l.hash m := by
  obtain ⟨addrs, _, hnd, hdom, _, hObjsM⟩ := lkTwoZoneExt_objs_mem hm
  cases l with
  | natVal n =>
    rcases hl with ⟨np, hc, hn⟩
    rcases hc with ⟨_, hns, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · have hmem := (hdom p).mp ⟨o, ho⟩
      rw [lkHeapObjsMem_split_mem H hnd hmem ho] at hObjsM
      unfold LkHeapObj.atPtr at hObjsM; rw [hpay] at hObjsM
      unfold LkObjPayload.atPtr at hObjsM; simp only [array64, sep_emp] at hObjsM
      have htag0 : o.hdr.tag = 0#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
      refine ⟨hns, o.hdr, np, _, by fperm hObjsM, ?_⟩
      rw [ite_eq_left htag0]
      exact lkTwoZoneExt_liveNat_to_hashAt_le hm hmpz hn
    · cases hp
  | strVal bs =>
    rcases hl with ⟨sp, hc, hs⟩
    rcases hc with ⟨_, hns, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · have hmem := (hdom p).mp ⟨o, ho⟩
      rw [lkHeapObjsMem_split_mem H hnd hmem ho] at hObjsM
      unfold LkHeapObj.atPtr at hObjsM; rw [hpay] at hObjsM
      unfold LkObjPayload.atPtr at hObjsM; simp only [array64, sep_emp] at hObjsM
      have htag1 : o.hdr.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
      refine ⟨hns, o.hdr, sp, _, by fperm hObjsM, ?_⟩
      rw [ite_eq_right (by rw [htag1]; decide)]
      obtain ⟨_, _, _, hdom2, hwfO2, hObjsM2⟩ := lkTwoZoneExt_objs_mem hm
      exact ⟨bs, lkHeapObjsMem_to_stringMemAt hdom2 hwfO2 hObjsM2 hs, rfl⟩
    · cases hp

/-- Inclusive-MPZ fresh `lk_expr_mk_lit` step over `LkTwoZoneExtInv` + `LkFreshRcOk`. -/
theorem lkFresh_exprMkLit_le_step {rt litP : BitVec 64} {l : LkLiteral} {H0 H : LkHeapMap}
    {ext : AllocMap} {roots : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hExtFr : LkExtFramed ext F) (hmpz : LkHeapMpzBoundLe H)
    (hFr : LkFreshRcOk H0 H (litP :: roots)) (hL : LiveLitIn H litP l)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m',
      ((p = 0#64 ∧ LkFreshRcOk H0 H' roots ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (p ≠ 0#64 ∧ H ⊆_heap H' ∧ LkFreshRcOk H0 H' (p :: roots) ∧
        LiveExprIn H' p (.lit l) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (p, ()) m') :
    lkExprMkLitExtSpec (rt, litP, ()) m Q X := by
  have hLAt := lkTwoZoneExt_liveLit_to_hashAt_le hm hmpz hL
  obtain ⟨regs, live, rm, R, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨l.hash, regs, live, rm, R, hLAt, hmU, fun m1 _ hm1 => ?_,
    fun p m1 ⟨regs1, cap1, hgeom, hp0, hpAl, hpNs, h24le, hcapAc, hnone, hm1⟩ => ?_⟩
  · exact lkTwoZoneExt_fresh_dec_step hFr hExtFr (hKeep regs m1 (sameRegionsGeom_refl regs) hm1)
      fun _ H1 m2 hFr1 hm2 => hQ 0#64 H1 m2 (Or.inl ⟨rfl, hFr1, hm2⟩)
  · let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 9 1 8, cap := cap1
        pay := .ctor [litP] (scalarToBytes i64 (LkExpr.lit l).data) }
    have hcapLe : cap1 ≤ 2 ^ 64 := by rw [hcapAc]; exact allocCap_le_2p64_of_le41_s (by decide)
    have hwfP : eo.pay.Wf eo.hdr cap1 := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
      exact ⟨by decide, by simp, by simp,
        by simp only [List.length_cons, List.length_nil, scalarToBytes_length]; omega, hcapLe⟩
    have hm1' : (MultiHeapInv rt regs1 (live.insert p cap1) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap1 ⋆ R) m1 := by
      dsimp only [eo]; rw [ctor1_8_atPtr_s, ← lkExprLitData_eq_data l]; fperm hm1
    obtain ⟨hHnone, hmIns⟩ := hIns p cap1 regs1 m1 eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (by dsimp only [eo, lkMkCtorHdr]; decide) hnone hwfP rfl hm1'
    have hle := lkHeapLe_of_alloc (obj := eo) hHnone
    have hFr' : LkFreshRcOk H0 (H.insert p eo) (p :: roots) :=
      lkFreshRcOk_alloc (eo := eo) hFr hHnone hp0 hpNs rfl (by dsimp only [eo, lkMkCtorHdr]; decide)
        (fun _ _ _ _ _ h => by cases h)
        (lkObjCsSzWf_mkCtor (tag := 9) (objs := [litP])
          (sc := scalarToBytes i64 (LkExpr.lit l).data) (cap := cap1)
          (by rw [List.length_cons, List.length_nil, scalarToBytes_length]; decide)
          (by rw [List.length_cons, List.length_nil, scalarToBytes_length]; exact h24le))
    have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p 9 [litP]
        (scalarToBytes i64 (LkExpr.lit l).data) :=
      ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert], by dsimp only [eo, lkMkCtorHdr]; decide,
        by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
    exact hQ p (H.insert p eo) m1
      (Or.inr ⟨hp0, hle, hFr', ⟨litP, hCtor, liveLitIn_mono hle hL⟩, hmIns⟩)

end

/-- Sub-theorem 2: backward fold loop (`Env/WhnfLit.lean:511-544`), preserving `LkFreshRcOk`.
-/
private theorem lk_str_lit_fold_loop_wp {Γ : Env}
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hLitNat : Γ.Has "lk_lit_mk_nat" (lkLitMkExtSpec 0))
    (hMkLit : Γ.Has "lk_expr_mk_lit" lkExprMkLitExtSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    {rt lit_expr lit s sz blen cps ncp l0s char_c nil_c acc0 cons_c cons_char ofnat_c : BitVec 64}
    {bs : List UInt8} {ws : List (BitVec 64)} {capRaw : Nat}
    {H0 H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop}
    {J7 : Cont [Ty.bits 64]} {J17 : Cont [Ty.bits 64, Ty.bits 64]}
    {J40 : Cont [Ty.bits 64]} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hblen : bs.length ≤ 0x01000000) (hwsLen : ws.length = bs.length)
    (hcapGe : 8 * bs.length ≤ capRaw) (hcapPos : 0 < capRaw) (hcapFit : cps.toNat + capRaw < 2 ^ 64)
    (hcps0 : cps ≠ 0#64) (hextNone : ext cps = none) (hExtFr : LkExtFramed ext F)
    (hmpz0 : LkHeapMpzBoundLe H0) (hcs0 : ∀ p o, H0 p = some o → LkObjCsSzWf o)
    (hncpEq : ncp.toNat = (lkUtf8CodePoints bs).length) (hncpPos : 0 < ncp.toNat)
    (hwsTake : ws.take ncp.toNat = (lkUtf8CodePoints bs).map (BitVec.ofNat 64))
    (hFr : LkFreshRcOk H0 H [acc0, ofnat_c, cons_char])
    (hacc0 : LiveExprIn H acc0
      (.app (.const (lkStrName2 "List" "nil") [.zero]) (.const (lkStrName1 "Char") [])))
    (hcons : LiveExprIn H cons_char
      (.app (.const (lkStrName2 "List" "cons") [.zero]) (.const (lkStrName1 "Char") [])))
    (hofnat : LiveExprIn H ofnat_c (.const (lkStrName2 "Char" "ofNat") []))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆
      array64 cps ws ⋆ region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆
      F) m)
    (hRet0 : ∀ H' m', LkFreshRcOk H0 H' [] →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (0#64, ()) m')
    (hJ40 : ∀ acc H' m', LkFreshRcOk H0 H' [acc] →
      LiveExprIn H' acc
        ((lkUtf8CodePoints bs).foldr
          (fun cp a => .app (.app (.app (.const (lkStrName2 "List" "cons") [.zero])
            (.const (lkStrName1 "Char") []))
            (.app (.const (lkStrName2 "Char" "ofNat") []) (.lit (.natVal cp)))) a)
          (.app (.const (lkStrName2 "List" "nil") [.zero]) (.const (lkStrName1 "Char") []))) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → J40 (acc, ()) m') :
    wp Γ Q X (strLitFoldLoopExpr rt lit_expr lit s sz blen cps ncp
      l0s char_c nil_c acc0 cons_c cons_char ofnat_c J7 J17 J40) m := by
  let charC := LkExpr.const (lkStrName1 "Char") []
  let nilC := LkExpr.app (.const (lkStrName2 "List" "nil") [.zero]) charC
  let consC := LkExpr.app (.const (lkStrName2 "List" "cons") [.zero]) charC
  let ofNatC := LkExpr.const (lkStrName2 "Char" "ofNat") []
  let foldStep : Nat → LkExpr → LkExpr :=
    fun cp a => .app (.app consC (.app ofNatC (.lit (.natVal cp)))) a
  let Fbuf : Mem 64 → Prop :=
    array64 cps ws ⋆ region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆ F
  have hncpLe : ncp.toNat ≤ bs.length := hncpEq ▸ lkUtf8CodePoints_len_le bs
  have hExtFr1 : LkExtFramed (AllocMap.insert ext cps capRaw) Fbuf :=
    lkExtFramed_insert (P := array64 cps ws ⋆
        region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length))
      (fun _ h => sep_mem_of_left h (fun _ => mem_dom_of_array64_pos (by omega))) hExtFr
  have hFreeCps : ∀ (H' : LkHeapMap) (m' : Mem 64),
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆ Fbuf) m' →
      ∀ (Q0 : Post []) (X0 : XPost),
      (∀ m2, (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m2 → Q0 () m2) →
      c0MheapFreeSpec (rt, cps, ()) m' Q0 X0 := by
    intro H' m' hm' Q0 X0 hQ0
    have hreg : (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆
        region cps capRaw ⋆ F) m' := by
      have hR1 := sep_mono (P' := region cps (8 * bs.length))
        (fun _ ha => by rw [← hwsLen]; exact array64_to_region (by rw [hwsLen]; omega) ha)
        (by fperm hm' : (array64 cps ws ⋆
          (region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆
           LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆ F)) m')
      have hMrg : ((region cps (8 * bs.length) ⋆
          region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length)) ⋆
          (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆ F)) m' := by
        fperm hR1
      rw [region_merge_eq (a := cps) (n1 := 8 * bs.length) (n2 := capRaw - 8 * bs.length)
        (n := capRaw) (by omega) (by omega)] at hMrg; fperm hMrg
    have herase : (AllocMap.insert ext cps capRaw).erase cps = ext := by
      funext q; by_cases hqp : q = cps
      · subst hqp; simp [AllocMap.erase, hextNone]
      · simp [AllocMap.erase, AllocMap.insert, hqp]
    exact lkTwoZoneExt_free_buf hcps0 hcapPos (AllocMap.insert_self ext cps capRaw)
      (herase.symm ▸ hExtFr) hreg (fun m2 hm2 => hQ0 m2 (herase ▸ hm2))
  dsimp only [strLitFoldLoopExpr, strLitAfterUtf8Expr, SFL, STL, SLetBool, SLet32, SLet64,
    SCall0, SCall32, SCall64, SJnzTL, SJnzEL, SGrpE0, SGrpE1, SGrpE2, SGrpB0_0, SGrpB0_1,
    SGrpB0_2, lk_str_lit_to_ctor, lk_str_lit_to_ctor_body, Blocks.get]
  refine wp_while_record (ts := [i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 32 × LkHeapMap)
    (fun st => (st.1, st.2.1, st.2.2.1, ()))
    (fun st => st.2.1.toNat)
    (fun st =>
      st.2.1.toNat ≤ ncp.toNat ∧ LkFreshRcOk H0 st.2.2.2 [st.1, ofnat_c, cons_char] ∧
      (st.2.2.1 = 0#32 →
        LiveExprIn st.2.2.2 cons_char consC ∧ LiveExprIn st.2.2.2 ofnat_c ofNatC ∧
        LiveExprIn st.2.2.2 st.1
          (((lkUtf8CodePoints bs).drop st.2.1.toNat).foldr foldStep nilC) ∧
        (st.2.1.toNat < ncp.toNat →
          (∃ q, LkFreshHasChild H0 st.2.2.2 q ofnat_c) ∧
          (∃ q, LkFreshHasChild H0 st.2.2.2 q cons_char))))
    (fun st => LkTwoZoneExtInv rt st.2.2.2 LkPersistMap.empty (AllocMap.insert ext cps capRaw))
    Fbuf
    (fun _L hL => hL (acc0, ncp, 0#32, H) m
      ⟨Nat.le_refl _, hFr, fun _ =>
        ⟨hcons, hofnat, by dsimp only; rw [hncpEq, List.drop_length]; exact hacc0,
          fun h => by dsimp only at h; omega⟩⟩ (by dsimp only [Fbuf]; fperm hm))
    fun _L ⟨acc, k, oom, Hc⟩ m1 ⟨hkLe, hFrc, hOkC⟩ hm1 ih => ?_
  dsimp only [Blocks.get] at hkLe hFrc hOkC hm1 ⊢
  refine wp_join_group (fun _ ml => ml = m1 ∧ ¬ (0 < k.toNat ∧ oom = 0#32))
    (fun _ _ ml ⟨hmEq, hneg⟩ => by
      subst hmEq
      by_cases hoom0 : oom = 0#32
      · subst hoom0
        have hk0 : k.toNat = 0 := by
          have hnot : ¬ (0 < k.toNat) := fun h => hneg ⟨h, rfl⟩
          omega
        obtain ⟨_, _, haccLive, hPar⟩ := hOkC rfl
        obtain ⟨⟨qOf, hParOf⟩, ⟨qCo, hParCo⟩⟩ := hPar (by change k.toNat < ncp.toNat; omega)
        have hFrc1 : LkFreshRcOk H0 Hc (ofnat_c :: [acc, cons_char]) :=
          lkFreshRcOk_perm hFrc fun q => by simp only [List.count_cons]; omega
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_fresh_dec_shared_step hFrc1 (Or.inr ⟨qOf, hParOf⟩) hExtFr1 hm1
          fun _ H1 m2 hle1 hFr1 hm2 => ?_
        have hFr1p : LkFreshRcOk H0 H1 (cons_char :: [acc]) :=
          lkFreshRcOk_perm hFr1 fun q => by simp only [List.count_cons]; omega
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_fresh_dec_shared_step hFr1p
          (Or.inr ⟨qCo, lkFreshHasChild_mono hle1 hParCo⟩) hExtFr1 hm2
          fun _ H2 m3 hle2 hFr2 hm3 => ?_
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
        refine hFreeCps H2 m3 hm3 _ _ fun m4 hm4 => ?_
        sym => fsteps_nogrp; ftactic =>
          rw [hk0, List.drop_zero] at haccLive
          exact hJ40 acc H2 m4 hFr2 (liveExprIn_mono (hle1.trans hle2) haccLive) hm4
      · have hFrc1 : LkFreshRcOk H0 Hc (ofnat_c :: [acc, cons_char]) :=
          lkFreshRcOk_perm hFrc fun q => by simp only [List.count_cons]; omega
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_fresh_dec_step hFrc1 hExtFr1 hm1 fun _ H1 m2 hFr1 hm2 => ?_
        have hFr1p : LkFreshRcOk H0 H1 (cons_char :: [acc]) :=
          lkFreshRcOk_perm hFr1 fun q => by simp only [List.count_cons]; omega
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_fresh_dec_step hFr1p hExtFr1 hm2 fun _ H2 m3 hFr2 hm3 => ?_
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
        refine hFreeCps H2 m3 hm3 _ _ fun m4 hm4 => ?_
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun _ ml => ∃ H3, LkFreshRcOk H0 H3 [] ∧
              (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆ F) ml)
            (fun _ _ ml ⟨H3, hFr3, hm3'⟩ => by
              sym => fsteps_nogrp; ftactic => exact hRet0 H3 ml hFr3 hm3')
            fun Jret hJret => ?_
          by_cases hacc0' : acc = 0#64
          · subst hacc0'
            sym => fsteps_nogrp; ftactic =>
              exact ⟨H2, lkFreshRcOk_drop_scalar (Or.inl rfl) hFr2, hm4⟩
          · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              exact lkTwoZoneExt_fresh_dec_step hFr2 hExtFr hm4 fun _ H3 m5 hFr3 hm5 =>
                hJret () m5 ⟨H3, hFr3, hm5⟩)
    fun Jexit hJexit => ?_
  by_cases hcont : 0 < k.toNat ∧ oom = 0#32
  · rcases hcont with ⟨hkPos, rfl⟩
    obtain ⟨hconsC, hofnatC, haccLive, _⟩ := hOkC rfl
    have hgt0 : (0#64 : BitVec 64).ult k = true := by
      unfold BitVec.ult; exact decide_eq_true hkPos
    have hkSubN : (k - 1#64).toNat = k.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ k.toNat; omega),
        show (1#64 : BitVec 64).toNat = 1 from rfl]
    have hk1LtWs : (k - 1#64).toNat < ws.length := by omega
    have hk1LtCp : k.toNat - 1 < (lkUtf8CodePoints bs).length := by omega
    have hload : loadVal m1 i64 (cps + (k - 1#64) * 8#64) = some (ws[(k - 1#64).toNat]'hk1LtWs) :=
      array64_read_idx hk1LtWs (by omega)
        (by fperm hm1 : (array64 cps ws ⋆
          (LkTwoZoneExtInv rt Hc LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆
           region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆ F)) m1)
    let cp := (lkUtf8CodePoints bs)[k.toNat - 1]'hk1LtCp
    have hwsVal : ws[(k - 1#64).toNat]'hk1LtWs = BitVec.ofNat 64 cp := by
      have h1 : (ws.take ncp.toNat)[k.toNat - 1]'(by
          rw [List.length_take_of_le (by omega)]; omega) =
          ws[k.toNat - 1]'(by omega) := List.getElem_take
      have h2 := congrArg (fun l => l[k.toNat - 1]?) hwsTake
      rw [List.getElem?_eq_getElem (by rw [List.length_take_of_le (by omega)]; omega),
        List.getElem?_map, List.getElem?_eq_getElem hk1LtCp, h1] at h2
      injection h2 with h2'; simpa [hkSubN, cp] using h2'
    have hcpBound : cp ≤ 0x10FFFF := lkUtf8CodePoints_bound bs cp (List.getElem_mem hk1LtCp)
    have hcpSmall : cp ≤ lkMaxSmallNat := by unfold lkMaxSmallNat; omega
    have hdropStep : (lkUtf8CodePoints bs).drop (k.toNat - 1) =
        cp :: (lkUtf8CodePoints bs).drop k.toNat := by
      rw [List.drop_eq_getElem_cons hk1LtCp, show k.toNat - 1 + 1 = k.toNat by omega]
    sym => fsteps_nogrp; ftactic =>
      refine ⟨ws[(k - 1#64).toNat]'hk1LtWs, hload, ?_⟩
      apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
      apply wp_call_of_spec; apply hLitNat; dsimp only [vals, Arg.val]
      rw [hwsVal]
      have hFrBox : LkFreshRcOk H0 Hc (lkBox (BitVec.ofNat 64 cp) :: [acc, ofnat_c, cons_char]) :=
        lkFreshRcOk_add_scalar (Or.inr (UnivMpzBoundLeStrLit1.isTaggedScalar_lkBox _)) hFrc
      refine lkFresh_litMkNat_step hExtFr1 hFrBox (lkBox_small_liveNat hcpSmall) hm1
        fun nlit H1 m2 hres1 => ?_; dsimp only
      let Pbody (p : Tup Val [i64, i32]) (ml : Mem 64) : Prop :=
        ∃ Hx, LkFreshRcOk H0 Hx [p.1, ofnat_c, cons_char] ∧
          (LkTwoZoneExtInv rt Hx LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆ Fbuf) ml ∧
          (p.2.1 = 0#32 →
            LiveExprIn Hx cons_char consC ∧ LiveExprIn Hx ofnat_c ofNatC ∧
            LiveExprIn Hx p.1 (((lkUtf8CodePoints bs).drop (k.toNat - 1)).foldr foldStep nilC) ∧
            (∃ q, LkFreshHasChild H0 Hx q ofnat_c) ∧ (∃ q, LkFreshHasChild H0 Hx q cons_char))
      have hPoom : ∀ acc' H' m', LkFreshRcOk H0 H' [acc', ofnat_c, cons_char] →
          (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆ Fbuf) m' →
          Pbody (acc', 1#32, ()) m' := fun acc' H' m' hF' hm' =>
        ⟨H', hF', hm', fun h => by dsimp only at h; exact absurd h (by decide)⟩
      refine wp_join_group (fun p m3 => ∃ H2,
          ((p.1 = 0#64 ∧ LkFreshRcOk H0 H2 [acc, ofnat_c, cons_char] ∧
            (LkTwoZoneExtInv rt H2 LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆ Fbuf) m3) ∨
           (p.1 ≠ 0#64 ∧ Hc ⊆_heap H2 ∧ LkFreshRcOk H0 H2 [p.1, acc, ofnat_c, cons_char] ∧
            LiveExprIn H2 p.1 (.lit (.natVal cp)) ∧
            (LkTwoZoneExtInv rt H2 LkPersistMap.empty
              (AllocMap.insert ext cps capRaw) ⋆ Fbuf) m3)))
        (fun _ ⟨ne, ⟨⟩⟩ m3 ⟨H2, hneCase⟩ => by
          refine wp_join_group Pbody
            (fun _ ⟨acc', oom', ⟨⟩⟩ ml ⟨Hx, hFx, hmx, hOkx⟩ => by
              exact ih (acc', k - 1#64, oom', Hx) ml (by dsimp only; omega)
                ⟨by dsimp only; omega, hFx, fun ho => by
                  dsimp only at ho ⊢; obtain ⟨hc, hof, ha, hpo, hpc⟩ := hOkx ho
                  exact ⟨hc, hof, hkSubN ▸ ha, fun _ => ⟨hpo, hpc⟩⟩⟩ hmx)
            fun Jb0 hJb0 => ?_
          rcases hneCase with ⟨rfl, hFr2, hm3⟩ | ⟨hne0, hle2, hFr2, hneLive, hm3⟩
          · sym => fsteps_nogrp; ftactic => exact hPoom acc H2 m3 hFr2 hm3
          · have hcons2 := liveExprIn_mono hle2 hconsC
            have hofnat2 := liveExprIn_mono hle2 hofnatC
            have hacc2 := liveExprIn_mono hle2 haccLive
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              have hFr2p : LkFreshRcOk H0 H2 (ofnat_c :: [ne, acc, cons_char]) :=
                lkFreshRcOk_perm hFr2 fun q => by simp only [List.count_cons]; omega
              refine lkTwoZoneExt_fresh_inc_step List.mem_cons_self hFr2p hm3
                fun m4 hFr3 hm4 => ?_
              have hle3 : H2 ⊆_heap LkHeapMap.incAtN H2 ofnat_c 1 :=
                lkHeapLe_of_incAtN H2 ofnat_c 1
              have hFr3p : LkFreshRcOk H0 (LkHeapMap.incAtN H2 ofnat_c 1)
                  (ofnat_c :: ne :: [acc, ofnat_c, cons_char]) :=
                lkFreshRcOk_perm hFr3 fun q => by simp only [List.count_cons]; omega
              apply wp_call_of_spec; apply hMkApp; dsimp only [vals, Arg.val]
              refine lkFresh_exprMkApp_step hExtFr1 (lkFreshRcOk_to_csSzWf hcs0 hFr3p) hFr3p
                (liveExprIn_mono hle3 hofnat2) (liveExprIn_mono hle3 hneLive) hm4
                fun ch H4 m5 hres4 => ?_; dsimp only
              refine wp_join_group Pbody (fun _ p ml hp => by exact hJb0 p ml hp) fun Jb1 hJb1 => ?_
              rcases hres4 with ⟨rfl, hFr4, hm5⟩ | ⟨hch0, hle4, hFr4, hchLive, hChOfnat, _, hm5⟩
              · sym => fsteps_nogrp; ftactic => exact hPoom acc H4 m5 hFr4 hm5
              · have hle24 := hle3.trans hle4
                have hcons4 := liveExprIn_mono hle24 hcons2
                have hofnat4 := liveExprIn_mono hle24 hofnat2
                have hacc4 := liveExprIn_mono hle24 hacc2
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                  have hFr4p : LkFreshRcOk H0 H4 (cons_char :: [ch, acc, ofnat_c]) :=
                    lkFreshRcOk_perm hFr4 fun q => by simp only [List.count_cons]; omega
                  refine lkTwoZoneExt_fresh_inc_step List.mem_cons_self hFr4p hm5
                    fun m6 hFr5 hm6 => ?_
                  have hle5 : H4 ⊆_heap LkHeapMap.incAtN H4 cons_char 1 :=
                    lkHeapLe_of_incAtN H4 cons_char 1
                  have hFr5p : LkFreshRcOk H0 (LkHeapMap.incAtN H4 cons_char 1)
                      (cons_char :: ch :: [acc, ofnat_c, cons_char]) :=
                    lkFreshRcOk_perm hFr5 fun q => by simp only [List.count_cons]; omega
                  apply wp_call_of_spec; apply hMkApp; dsimp only [vals, Arg.val]
                  refine lkFresh_exprMkApp_step hExtFr1 (lkFreshRcOk_to_csSzWf hcs0 hFr5p) hFr5p
                    (liveExprIn_mono hle5 hcons4) (liveExprIn_mono hle5 hchLive) hm6
                    fun cc H6 m7 hres6 => ?_; dsimp only
                  refine wp_join_group Pbody (fun _ p ml hp => by exact hJb1 p ml hp)
                    fun Jb2 hJb2 => ?_
                  rcases hres6 with ⟨rfl, hFr6, hm7⟩ | ⟨hcc0, hle6, hFr6, hccLive, hChCons, _, hm7⟩
                  · sym => fsteps_nogrp; ftactic => exact hPoom acc H6 m7 hFr6 hm7
                  · have hle46 := hle5.trans hle6
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hMkApp; dsimp only [vals, Arg.val]
                      refine lkFresh_exprMkApp_step hExtFr1 (lkFreshRcOk_to_csSzWf hcs0 hFr6) hFr6
                        hccLive (liveExprIn_mono hle46 hacc4) hm7 fun acc' H7 m8 hres7 => ?_
                      dsimp only
                      refine wp_join_group (fun p ml => Pbody (acc', p.1, ()) ml)
                        (fun _ ⟨oom', ⟨⟩⟩ ml hp => by exact hJb2 (acc', oom', ()) ml hp)
                        fun Jb3 hJb3 => ?_
                      rcases hres7 with ⟨rfl, hFr7, hm8⟩ |
                          ⟨hacc'0, hle7, hFr7, hacc'Live, _, _, hm8⟩
                      · sym => fsteps_nogrp; ftactic =>
                          exact hPoom 0#64 H7 m8 (lkFreshRcOk_add_scalar (Or.inl rfl) hFr7) hm8
                      · have hle47 := hle46.trans hle7
                        sym => fsteps_nogrp; ftactic =>
                          exact ⟨H7, hFr7, hm8, fun _ =>
                            ⟨liveExprIn_mono hle47 hcons4, liveExprIn_mono hle47 hofnat4,
                              by rw [hdropStep, List.foldr_cons]; exact hacc'Live,
                              ⟨ch, lkFreshHasChild_mono hle47 hChOfnat⟩,
                              ⟨cc, lkFreshHasChild_mono hle7 hChCons⟩⟩⟩)
        fun Jne hJne => ?_
      rcases hres1 with ⟨rfl, hFr1, hm2⟩ | ⟨hnlit0, hle1, hFr1, hlit1, hm2⟩
      · sym => fsteps_nogrp; ftactic => exact ⟨H1, Or.inl ⟨rfl, hFr1, hm2⟩⟩
      · sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMkLit; dsimp only [vals, Arg.val]
          refine lkFresh_exprMkLit_le_step hExtFr1
            (lkFreshRcOk_to_mpzBoundLe hmpz0 hFr1) hFr1 hlit1 hm2
            fun ne H2 m3 hres2 => ?_; dsimp only
          rcases hres2 with ⟨rfl, hFr2, hm3⟩ | ⟨hne0, hle2, hFr2, hne2, hm3⟩
          · exact hJne (0#64, ()) m3 ⟨H2, Or.inl ⟨rfl, hFr2, hm3⟩⟩
          · exact hJne (ne, ()) m3 ⟨H2, Or.inr ⟨hne0, hle1.trans hle2, hFr2, hne2, hm3⟩⟩
  · by_cases hkPos : 0 < k.toNat
    · have hgt0 : (0#64 : BitVec 64).ult k = true := by
        unfold BitVec.ult; exact decide_eq_true hkPos
      have hoomNe : oom ≠ 0#32 := fun h => hcont ⟨hkPos, h⟩
      sym => fsteps_nogrp; ftactic => exact ⟨rfl, hcont⟩
    · have hgt0 : (0#64 : BitVec 64).ult k = false := by
        unfold BitVec.ult; exact decide_eq_false hkPos
      sym => fsteps_nogrp; ftactic => exact ⟨rfl, hcont⟩

/-- Sub-theorem 3: post-UTF-8 block (`block J17_0(cps, ncp)`, `Env/WhnfLit.lean:460-557`),
building `String.ofList [Char.ofNat cp_0, ...]` over `LkTwoZoneExtInv` + `LkFreshRcOk`. -/
private theorem lk_str_lit_after_utf8_wp {Γ : Env}
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec) (hLZero : Γ.Has "lk_level_zero" lkLevelZeroSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsExtSpec)
    (hLitNat : Γ.Has "lk_lit_mk_nat" (lkLitMkExtSpec 0))
    (hMkLit : Γ.Has "lk_expr_mk_lit" lkExprMkLitExtSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hC1 : Γ.Has "lk_mk_const_str1" lkMkConstStr1ExtSpec)
    (hC2 : Γ.Has "lk_mk_const_str2" lkMkConstStr2ExtSpec)
    {rt lit_expr lit s sz blen cps ncp : BitVec 64}
    {bs : List UInt8} {H0 : LkHeapMap} {ext ext1 : AllocMap} {F F1 : Mem 64 → Prop}
    {J7 : Cont [Ty.bits 64]} {J17 : Cont [Ty.bits 64, Ty.bits 64]}
    {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hExtFr : LkExtFramed ext F) (hmpz0 : LkHeapMpzBoundLe H0)
    (hcs0 : ∀ p o, H0 p = some o → LkObjCsSzWf o)
    (hcpsCase :
      (bs = [] ∧ cps = 0#64 ∧ ncp = 0#64 ∧ ext1 = ext ∧ F1 = F) ∨
      (∃ capRaw ws, bs ≠ [] ∧ bs.length ≤ 0x01000000 ∧ ws.length = bs.length ∧
        8 * bs.length ≤ capRaw ∧ 0 < capRaw ∧ cps.toNat + capRaw < 2 ^ 64 ∧
        cps ≠ 0#64 ∧ ext cps = none ∧ ncp.toNat = (lkUtf8CodePoints bs).length ∧
        ws.take ncp.toNat = (lkUtf8CodePoints bs).map (BitVec.ofNat 64) ∧
        ext1 = AllocMap.insert ext cps capRaw ∧
        F1 = (array64 cps ws ⋆
          region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆ F)))
    (hm : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆ F1) m)
    (hQ : ∀ r H' m', LkFreshRcOk H0 H' (if r = 0#64 then [] else [r]) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (lkStrLitToCtorPure bs)) → Q (r, ()) m') :
    wp Γ Q X (strLitAfterUtf8Expr rt lit_expr lit s sz blen cps ncp J7 J17) m := by
  have hExtFr1 : LkExtFramed ext1 F1 := by
    rcases hcpsCase with ⟨_, _, _, rfl, rfl⟩ |
        ⟨capRaw, ws, hne, _, hwsL, _, _, _, _, _, _, _, rfl, rfl⟩
    · exact hExtFr
    · have hpos : 0 < ws.length := by
        rw [hwsL]; cases bs with | nil => exact absurd rfl hne | cons _ _ => simp
      exact lkExtFramed_insert (P := array64 cps ws ⋆
          region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length))
        (fun _ h => sep_mem_of_left h (fun _ => mem_dom_of_array64_pos hpos)) hExtFr
  have hFreeCpsOpt : ∀ (H' : LkHeapMap) (m' : Mem 64),
      LkFreshRcOk H0 H' [] →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆ F1) m' →
      wp Γ Q X
        (Expr.group (sig := [[]]) (fun _ => .cons (fun _ => Expr.ret (Arg.imm 0, ())) .nil)
          fun g => Expr.let_ (Op.mk (.ne i64) (Arg.var cps, Arg.imm 0, ())) fun b =>
            Expr.jnz (Arg.var b.fst)
              (Expr.call "c0_mheap_free" (as := [i64, i64]) (bs := []) (Arg.var rt, Arg.var cps, ())
                fun _ => Expr.jump g.fst ())
              (Expr.jump g.fst ())) m' := by
    intro H' m' hFr' hm'
    refine wp_join_group (fun _ ml => (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) ml)
      (fun _ _ ml hml => by
        sym => fsteps_nogrp; ftactic =>
          exact hQ 0#64 H' ml (by simpa using hFr') hml (fun h => absurd rfl h))
      fun Jret hJret => ?_
    rcases hcpsCase with ⟨_, rfl, _, rfl, rfl⟩ |
        ⟨capRaw, ws, _, hblen, hwsL, hcapGe, hcapPos, hcapFit, hcps0, hextNone, _, _, rfl, rfl⟩
    · sym => fsteps_nogrp; ftactic => exact hm'
    · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
        have hreg : (LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆
            region cps capRaw ⋆ F) m' := by
          have hR1 := sep_mono (P' := region cps (8 * bs.length))
            (fun _ ha => by rw [← hwsL]; exact array64_to_region (by rw [hwsL]; omega) ha)
            (by fperm hm' : (array64 cps ws ⋆
              (region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆
               LkTwoZoneExtInv rt H' LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆ F)) m')
          have hMrg : ((region cps (8 * bs.length) ⋆
              region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length)) ⋆
              (LkTwoZoneExtInv rt H' LkPersistMap.empty
                (AllocMap.insert ext cps capRaw) ⋆ F)) m' := by
            fperm hR1
          rw [region_merge_eq (a := cps) (n1 := 8 * bs.length) (n2 := capRaw - 8 * bs.length)
            (n := capRaw) (by omega) (by omega)] at hMrg; fperm hMrg
        have herase : (AllocMap.insert ext cps capRaw).erase cps = ext := by
          funext q; by_cases hqp : q = cps
          · subst hqp; simp [AllocMap.erase, hextNone]
          · simp [AllocMap.erase, AllocMap.insert, hqp]
        exact lkTwoZoneExt_free_buf hcps0 hcapPos (AllocMap.insert_self ext cps capRaw)
          (herase.symm ▸ hExtFr) hreg (fun m2 hm2 => hJret () m2 (herase ▸ hm2))
  have hFr0 := lkFreshRcOk_init hm
  let charC := LkExpr.const (lkStrName1 "Char") []
  let nilC := LkExpr.app (.const (lkStrName2 "List" "nil") [.zero]) charC
  let consC := LkExpr.app (.const (lkStrName2 "List" "cons") [.zero]) charC
  let ofNatC := LkExpr.const (lkStrName2 "Char" "ofNat") []
  let foldStep : Nat → LkExpr → LkExpr :=
    fun cp a => .app (.app consC (.app ofNatC (.lit (.natVal cp)))) a
  have hCharEq : LkExpr.const (.str .anonymous
      (lkAsciiPackedBytes (4#64).toNat 0x0000000072616843#64)) [] = charC := by
    show LkExpr.const (.str .anonymous (lkAsciiPackedBytes 4 0x0000000072616843#64)) [] = _
    rw [lkAsciiPacked_char]; rfl
  have hListNilEq : LkExpr.const (.str (.str .anonymous
      (lkAsciiPackedBytes (4#64).toNat 0x000000007473694C#64))
      (lkAsciiPackedBytes (3#64).toNat 0x00000000006C696E#64)) [.zero] =
      .const (lkStrName2 "List" "nil") [.zero] := by
    show LkExpr.const (.str (.str .anonymous (lkAsciiPackedBytes 4 _))
      (lkAsciiPackedBytes 3 _)) _ = _
    rw [lkAsciiPacked_list, lkAsciiPacked_nil]; rfl
  have hListConsEq : LkExpr.const (.str (.str .anonymous
      (lkAsciiPackedBytes (4#64).toNat 0x000000007473694C#64))
      (lkAsciiPackedBytes (4#64).toNat 0x00000000736E6F63#64)) [.zero] =
      .const (lkStrName2 "List" "cons") [.zero] := by
    show LkExpr.const (.str (.str .anonymous (lkAsciiPackedBytes 4 _))
      (lkAsciiPackedBytes 4 _)) _ = _
    rw [lkAsciiPacked_list, lkAsciiPacked_cons]; rfl
  have hOfNatEq : LkExpr.const (.str (.str .anonymous
      (lkAsciiPackedBytes (4#64).toNat 0x0000000072616843#64))
      (lkAsciiPackedBytes (5#64).toNat 0x00000074614E666F#64)) [] = ofNatC := by
    show LkExpr.const (.str (.str .anonymous (lkAsciiPackedBytes 4 _))
      (lkAsciiPackedBytes 5 _)) _ = _
    rw [lkAsciiPacked_char, lkAsciiPacked_ofNat]; rfl
  have hOfListEq : LkExpr.const (.str (.str .anonymous
      (lkAsciiPackedBytes (6#64).toNat 0x0000676E69727453#64))
      (lkAsciiPackedBytes (6#64).toNat 0x00007473694C666F#64)) [] =
      .const (lkStrName2 "String" "ofList") [] := by
    show LkExpr.const (.str (.str .anonymous (lkAsciiPackedBytes 6 _))
      (lkAsciiPackedBytes 6 _)) _ = _
    rw [lkAsciiPacked_string, lkAsciiPacked_ofList]; rfl
  have hDb0 : ∀ u ∈ ([LkLevel.zero] : List LkLevel), u.DepthBounded := by
    intro u hu; simp only [List.mem_singleton] at hu; subst hu
    simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]
  dsimp only [strLitAfterUtf8Expr, SFL, STL, SLetBool, SLet32, SLet64, SCall0, SCall32, SCall64,
    SJnzTL, SJnzEL, SGrpE0, SGrpE1, SGrpE2, SGrpB0_0, SGrpB0_1, SGrpB0_2,
    lk_str_lit_to_ctor, lk_str_lit_to_ctor_body, Blocks.get]
  apply wp_call_of_spec; apply hLZero; dsimp only [vals, Arg.val, lkLevelZeroSpec]
  apply wp_call_of_spec; apply hNil; dsimp only [vals, Arg.val, lkListNilSpec]
  apply wp_call_of_spec; apply hCons; dsimp only [vals, Arg.val]
  have hFr0' : LkFreshRcOk H0 H0 (1#64 :: 1#64 :: []) :=
    lkFreshRcOk_add_scalar (Or.inr (by decide)) (lkFreshRcOk_add_scalar (Or.inr (by decide)) hFr0)
  refine lkFresh_listCons_step (P := fun H u p => LkLevel.Realizes H LkPersistMap.empty u p)
    (fun hle h => liveLevelIn_mono hle h) hExtFr1 hFr0' (x := .zero) (xs := []) rfl rfl hm
    fun l0s H1 m1 hres1 => ?_; dsimp only
  rcases hres1 with ⟨rfl, hFr1, hm1⟩ | ⟨hl0s0, hle1, hFr1, hl0sLive, hm1⟩
  · sym => fsteps_nogrp; ftactic => exact hFreeCpsOpt H1 m1 hFr1 hm1
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hNil; dsimp only [vals, Arg.val, lkListNilSpec]
      apply wp_call_of_spec; apply hC1; dsimp only [vals, Arg.val]
      have hFr1' : LkFreshRcOk H0 H1 (1#64 :: [l0s]) :=
        lkFreshRcOk_add_scalar (Or.inr (by decide)) hFr1
      refine lkFresh_mkConstStr1_step (us := []) (by decide) hExtFr1 hcs0 hFr1' rfl
        (fun _ h => nomatch h) hm1 fun char_c H2 m2 hres2 => ?_; dsimp only
      rcases hres2 with ⟨rfl, hFr2, hm2⟩ | ⟨hchar0, hle2, hFr2, hcharLive, hm2⟩
      · sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          exact lkTwoZoneExt_fresh_dec_step hFr2 hExtFr1 hm2 fun _ H3 m3 hFr3 hm3 =>
            hFreeCpsOpt H3 m3 hFr3 hm3
      · have hcharLive' : LiveExprIn H2 char_c charC := hCharEq ▸ hcharLive
        have hl0s2 := lkListRealizes_mono hle2.to_lkHeapMono
          (fun _ _ h => liveLevelIn_mono hle2 h) hl0sLive
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
          have hFr2p : LkFreshRcOk H0 H2 (l0s :: [char_c]) :=
            lkFreshRcOk_perm hFr2 fun q => by simp only [List.count_cons]; omega
          refine lkTwoZoneExt_fresh_inc_step List.mem_cons_self hFr2p hm2 fun m3 hFr3 hm3 => ?_
          have hle3 : H2 ⊆_heap LkHeapMap.incAtN H2 l0s 1 := lkHeapLe_of_incAtN H2 l0s 1
          apply wp_call_of_spec; apply hC2; dsimp only [vals, Arg.val]
          have hl0s3 := lkListRealizes_mono hle3.to_lkHeapMono
            (fun _ _ h => liveLevelIn_mono hle3 h) hl0s2
          refine lkFresh_mkConstStr2_step (us := [.zero]) (by decide) (by decide) hExtFr1 hcs0
            hFr3 hl0s3 hDb0 hm3 fun nil_c H4 m4 hres4 => ?_; dsimp only
          rcases hres4 with ⟨rfl, hFr4, hm4⟩ | ⟨hnil0, hle4, hFr4, hnilLive, hChL0s, hm4⟩
          · sym => fsteps_nogrp; ftactic =>
              have hFr4p : LkFreshRcOk H0 H4 (char_c :: [l0s]) :=
                lkFreshRcOk_perm hFr4 fun q => by simp only [List.count_cons]; omega
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkTwoZoneExt_fresh_dec_step hFr4p hExtFr1 hm4 fun _ H5 m5 hFr5 hm5 => ?_
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              exact lkTwoZoneExt_fresh_dec_step hFr5 hExtFr1 hm5 fun _ H6 m6 hFr6 hm6 =>
                hFreeCpsOpt H6 m6 hFr6 hm6
          · have hnilLive' : LiveExprIn H4 nil_c (.const (lkStrName2 "List" "nil") [.zero]) :=
              hListNilEq ▸ hnilLive
            have hle24 := hle3.trans hle4
            have hchar4 := liveExprIn_mono hle24 hcharLive'
            have hl0s4 := lkListRealizes_mono hle4.to_lkHeapMono
              (fun _ _ h => liveLevelIn_mono hle4 h) hl0s3
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              have hFr4p : LkFreshRcOk H0 H4 (char_c :: [nil_c, l0s]) :=
                lkFreshRcOk_perm hFr4 fun q => by simp only [List.count_cons]; omega
              refine lkTwoZoneExt_fresh_inc_step List.mem_cons_self hFr4p hm4 fun m5 hFr5 hm5 => ?_
              have hle5 : H4 ⊆_heap LkHeapMap.incAtN H4 char_c 1 := lkHeapLe_of_incAtN H4 char_c 1
              have hFr5p : LkFreshRcOk H0 (LkHeapMap.incAtN H4 char_c 1)
                  (nil_c :: char_c :: [char_c, l0s]) :=
                lkFreshRcOk_perm hFr5 fun q => by simp only [List.count_cons]; omega
              apply wp_call_of_spec; apply hMkApp; dsimp only [vals, Arg.val]
              refine lkFresh_exprMkApp_step hExtFr1 (lkFreshRcOk_to_csSzWf hcs0 hFr5p) hFr5p
                (liveExprIn_mono hle5 hnilLive') (liveExprIn_mono hle5 hchar4) hm5
                fun acc0 H6 m6 hres6 => ?_; dsimp only
              rcases hres6 with ⟨rfl, hFr6, hm6⟩ | ⟨hacc00, hle6, hFr6, hacc0Live, _, hChChar, hm6⟩
              · sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                  refine lkTwoZoneExt_fresh_dec_step hFr6 hExtFr1 hm6 fun _ H7 m7 hFr7 hm7 => ?_
                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                  exact lkTwoZoneExt_fresh_dec_step hFr7 hExtFr1 hm7 fun _ H8 m8 hFr8 hm8 =>
                    hFreeCpsOpt H8 m8 hFr8 hm8
              · have hle46 := hle5.trans hle6
                have hchar6 := liveExprIn_mono hle46 hchar4
                have hl0s6 := lkListRealizes_mono hle46.to_lkHeapMono
                  (fun _ _ h => liveLevelIn_mono hle46 h) hl0s4
                have hChL0s6 := lkFreshHasChild_mono hle46 hChL0s
                sym => fsteps_nogrp; ftactic =>
                  refine wp_join_group (fun p ml => ∃ Hx, LkFreshRcOk H0 Hx [p.1] ∧
                      LiveExprIn Hx p.1 ((lkUtf8CodePoints bs).foldr foldStep nilC) ∧
                      (LkTwoZoneExtInv rt Hx LkPersistMap.empty ext ⋆ F) ml)
                    (fun _ ⟨accF, ⟨⟩⟩ ml ⟨Hx, hFrx, haccF, hml⟩ => by
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hNil; dsimp only [vals, Arg.val, lkListNilSpec]
                        apply wp_call_of_spec; apply hC2; dsimp only [vals, Arg.val]
                        have hFrx' : LkFreshRcOk H0 Hx (1#64 :: [accF]) :=
                          lkFreshRcOk_add_scalar (Or.inr (by decide)) hFrx
                        refine lkFresh_mkConstStr2_step (us := []) (by decide) (by decide) hExtFr
                          hcs0 hFrx' rfl (fun _ h => nomatch h) hml fun oflist Hy my hresY => ?_
                        dsimp only
                        rcases hresY with ⟨rfl, hFry, hmy⟩ | ⟨hofl0, hley, hFry, hoflLive, _, hmy⟩
                        · sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                            exact lkTwoZoneExt_fresh_dec_step hFry hExtFr hmy
                              fun _ Hz mz hFrz hmz =>
                              hQ 0#64 Hz mz (by simpa using hFrz) hmz (fun h => absurd rfl h)
                        · have hoflLive' : LiveExprIn Hy oflist
                              (.const (lkStrName2 "String" "ofList") []) := hOfListEq ▸ hoflLive
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hMkApp; dsimp only [vals, Arg.val]
                            refine lkFresh_exprMkApp_step hExtFr (lkFreshRcOk_to_csSzWf hcs0 hFry)
                              hFry hoflLive' (liveExprIn_mono hley haccF) hmy
                              fun res Hz mz hresZ => ?_; dsimp only
                            rcases hresZ with ⟨rfl, hFrz, hmz⟩ | ⟨hr0, _, hFrz, hresLive, _, _, hmz⟩
                            · exact hQ 0#64 Hz mz (by simpa using hFrz) hmz (fun h => absurd rfl h)
                            · exact hQ res Hz mz (by rw [ite_eq_right hr0]; exact hFrz) hmz
                                (fun _ => hresLive))
                    fun J40 hJ40 => ?_
                  rcases hcpsCase with ⟨rfl, rfl, rfl, rfl, rfl⟩ |
                      ⟨capRaw, ws, hne, hblen, hwsL, hcapGe, hcapPos, hcapFit, hcps0, hextNone,
                       hncpEq, hwsTake, rfl, rfl⟩
                  · have hgt0 : (0#64 : BitVec 64).ult 0#64 = false := rfl
                    sym => fsteps_nogrp; ftactic =>
                      have hFr6p : LkFreshRcOk H0 H6 (char_c :: [acc0, l0s]) :=
                        lkFreshRcOk_perm hFr6 fun q => by simp only [List.count_cons]; omega
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkTwoZoneExt_fresh_dec_shared_step hFr6p (Or.inr ⟨acc0, hChChar⟩)
                        hExtFr hm6 fun _ H7 m7 hle7 hFr7 hm7 => ?_
                      have hFr7p : LkFreshRcOk H0 H7 (l0s :: [acc0]) :=
                        lkFreshRcOk_perm hFr7 fun q => by simp only [List.count_cons]; omega
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      refine lkTwoZoneExt_fresh_dec_shared_step hFr7p
                        (Or.inr ⟨nil_c, lkFreshHasChild_mono hle7 hChL0s6⟩) hExtFr hm7
                        fun _ H8 m8 hle8 hFr8 hm8 => ?_
                      refine wp_join_group (fun _ ml => ml = m8)
                        (fun _ _ ml hmEq => by
                          subst hmEq
                          exact hJ40 (acc0, ()) ml
                            ⟨H8, hFr8,
                              by simp only [lkUtf8CodePoints, List.foldr_nil]
                                 exact liveExprIn_mono (hle7.trans hle8) hacc0Live,
                              hm8⟩)
                        fun Jfree hJfree => ?_
                      sym => fsteps_nogrp; ftactic => exact rfl
                  · have hncpPos : 0 < ncp.toNat := hncpEq ▸ lkUtf8CodePoints_pos_of_ne_nil hne
                    have hgt0 : (0#64 : BitVec 64).ult ncp = true := by
                      unfold BitVec.ult; exact decide_eq_true hncpPos
                    have hFreeCps1 : ∀ (Hx : LkHeapMap) (mx : Mem 64),
                        LkFreshRcOk H0 Hx [] →
                        (LkTwoZoneExtInv rt Hx LkPersistMap.empty (AllocMap.insert ext cps capRaw) ⋆
                          array64 cps ws ⋆
                          region (cps + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆
                          F) mx →
                        c0MheapFreeSpec (rt, cps, ()) mx
                          (fun _ mz => Q (0#64, ()) mz) X := by
                      intro Hx mx hFrx hmx
                      have hreg : (LkTwoZoneExtInv rt Hx LkPersistMap.empty
                          (AllocMap.insert ext cps capRaw) ⋆ region cps capRaw ⋆ F) mx := by
                        have hR1 := sep_mono (P' := region cps (8 * bs.length))
                          (fun _ ha => by
                            rw [← hwsL]; exact array64_to_region (by rw [hwsL]; omega) ha)
                          (by fperm hmx : (array64 cps ws ⋆
                            (region (cps + BitVec.ofNat 64 (8 * bs.length))
                              (capRaw - 8 * bs.length) ⋆
                             LkTwoZoneExtInv rt Hx LkPersistMap.empty
                               (AllocMap.insert ext cps capRaw) ⋆ F)) mx)
                        have hMrg : ((region cps (8 * bs.length) ⋆
                            region (cps + BitVec.ofNat 64 (8 * bs.length))
                              (capRaw - 8 * bs.length)) ⋆
                            (LkTwoZoneExtInv rt Hx LkPersistMap.empty
                              (AllocMap.insert ext cps capRaw) ⋆ F)) mx := by fperm hR1
                        rw [region_merge_eq (a := cps) (n1 := 8 * bs.length)
                          (n2 := capRaw - 8 * bs.length) (n := capRaw)
                          (by omega) (by omega)] at hMrg
                        fperm hMrg
                      have herase : (AllocMap.insert ext cps capRaw).erase cps = ext := by
                        funext q; by_cases hqp : q = cps
                        · subst hqp; simp [AllocMap.erase, hextNone]
                        · simp [AllocMap.erase, AllocMap.insert, hqp]
                      exact lkTwoZoneExt_free_buf hcps0 hcapPos
                        (AllocMap.insert_self ext cps capRaw)
                        (herase.symm ▸ hExtFr) hreg fun mz hmz =>
                          hQ 0#64 Hx mz (by simpa using hFrx) (herase ▸ hmz) (fun h => absurd rfl h)
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hC2; dsimp only [vals, Arg.val]
                      have hFr6p : LkFreshRcOk H0 H6 (l0s :: [acc0, char_c]) :=
                        lkFreshRcOk_perm hFr6 fun q => by simp only [List.count_cons]; omega
                      refine lkFresh_mkConstStr2_step (us := [.zero]) (by decide) (by decide)
                        hExtFr1 hcs0 hFr6p hl0s6 hDb0 hm6 fun cons_c H7 m7 hres7 => ?_; dsimp only
                      rcases hres7 with ⟨rfl, hFr7, hm7⟩ | ⟨hcons0, hle7, hFr7, hconsLive, _, hm7⟩
                      · sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          refine lkTwoZoneExt_fresh_dec_step hFr7 hExtFr1 hm7
                            fun _ H8 m8 hFr8 hm8 => ?_
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          refine lkTwoZoneExt_fresh_dec_step hFr8 hExtFr1 hm8
                            fun _ H9 m9 hFr9 hm9 => ?_
                          apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                          exact hFreeCps1 H9 m9 hFr9 (by fperm hm9)
                      · have hconsLive' : LiveExprIn H7 cons_c
                            (.const (lkStrName2 "List" "cons") [.zero]) := hListConsEq ▸ hconsLive
                        have hFr7p : LkFreshRcOk H0 H7 (cons_c :: char_c :: [acc0]) :=
                          lkFreshRcOk_perm hFr7 fun q => by simp only [List.count_cons]; omega
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hMkApp; dsimp only [vals, Arg.val]
                          refine lkFresh_exprMkApp_step hExtFr1 (lkFreshRcOk_to_csSzWf hcs0 hFr7p)
                            hFr7p hconsLive' (liveExprIn_mono hle7 hchar6) hm7
                            fun cons_char H8 m8 hres8 => ?_; dsimp only
                          rcases hres8 with ⟨rfl, hFr8, hm8⟩ |
                              ⟨hcc0, hle8, hFr8, hconsCharLive, _, _, hm8⟩
                          · sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                              refine lkTwoZoneExt_fresh_dec_step hFr8 hExtFr1 hm8
                                fun _ H9 m9 hFr9 hm9 => ?_
                              apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                              exact hFreeCps1 H9 m9 hFr9 (by fperm hm9)
                          · sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hNil
                              dsimp only [vals, Arg.val, lkListNilSpec]
                              apply wp_call_of_spec; apply hC2; dsimp only [vals, Arg.val]
                              have hFr8' : LkFreshRcOk H0 H8 (1#64 :: [cons_char, acc0]) :=
                                lkFreshRcOk_add_scalar (Or.inr (by decide)) hFr8
                              refine lkFresh_mkConstStr2_step (us := []) (by decide) (by decide)
                                hExtFr1 hcs0 hFr8' rfl (fun _ h => nomatch h) hm8
                                fun ofnat_c H9 m9 hres9 => ?_; dsimp only
                              rcases hres9 with ⟨rfl, hFr9, hm9⟩ |
                                  ⟨hof0, hle9, hFr9, hofnatLive, _, hm9⟩
                              · sym => fsteps_nogrp; ftactic =>
                                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                  refine lkTwoZoneExt_fresh_dec_step hFr9 hExtFr1 hm9
                                    fun _ H10 m10 hFr10 hm10 => ?_
                                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                  refine lkTwoZoneExt_fresh_dec_step hFr10 hExtFr1 hm10
                                    fun _ H11 m11 hFr11 hm11 => ?_
                                  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                                  exact hFreeCps1 H11 m11 hFr11 (by fperm hm11)
                              · have hofnatLive' : LiveExprIn H9 ofnat_c ofNatC :=
                                  hOfNatEq ▸ hofnatLive
                                have hFr9p : LkFreshRcOk H0 H9 [acc0, ofnat_c, cons_char] :=
                                  lkFreshRcOk_perm hFr9 fun q => by
                                    simp only [List.count_cons]; omega
                                sym => fsteps_nogrp; ftactic =>
                                  have hSub := lk_str_lit_fold_loop_wp (Q := Q) (X := X)
                                    (rt := rt) (lit_expr := lit_expr) (lit := lit) (s := s)
                                    (sz := sz) (blen := blen) (cps := cps) (ncp := ncp)
                                    (l0s := l0s) (char_c := char_c) (nil_c := nil_c) (acc0 := acc0)
                                    (cons_c := cons_c) (cons_char := cons_char) (ofnat_c := ofnat_c)
                                    (J7 := J7) (J17 := J17) (J40 := J40)
                                    hBox hInc hDec hFree hLitNat hMkLit hMkApp
                                    hblen hwsL hcapGe hcapPos hcapFit hcps0 hextNone hExtFr hmpz0
                                    hcs0 hncpEq hncpPos hwsTake hFr9p
                                    (liveExprIn_mono ((hle7.trans hle8).trans hle9) hacc0Live)
                                    (liveExprIn_mono hle9 hconsCharLive) hofnatLive' (by fperm hm9)
                                    (fun H' m' hFr' hm' =>
                                      hQ 0#64 H' m' (by simpa using hFr') hm'
                                        (fun h => absurd rfl h))
                                    (fun acc H' m' hFr' hacc' hm' =>
                                      hJ40 (acc, ()) m' ⟨H', hFr', hacc', hm'⟩)
                                  dsimp only [strLitFoldLoopExpr, strLitAfterUtf8Expr, SFL, STL,
                                    SLetBool, SLet32, SLet64, SCall0, SCall32, SCall64, SJnzTL,
                                    SJnzEL, SGrpE0, SGrpE1, SGrpE2, SGrpB0_0, SGrpB0_1, SGrpB0_2,
                                    lk_str_lit_to_ctor, lk_str_lit_to_ctor_body, Blocks.get] at hSub
                                  exact hSub

private theorem lkHeapObjsMem_ext1 {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj} {m : Mem 64},
      p ∈ addrs → H p = some o → lkHeapObjsMem H addrs m → ∃ R, (o.atPtr p ⋆ R) m
  | [], _, _, _, hmem, _, _ => nomatch hmem
  | a :: rest, p, o, m, hmem, hp, hm => by
    unfold lkHeapObjsMem at hm
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [hp] at hm; exact ⟨_, hm⟩
    · obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
      obtain ⟨R, hR⟩ := lkHeapObjsMem_ext1 hmem' hp h2
      have hcomb : (o.atPtr p ⋆ (R ⋆ fun mx => mx = m1)) m := by
        have h0 : ((fun mx => mx = m1) ⋆ (o.atPtr p ⋆ R)) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩
        fperm h0
      exact ⟨_, hcomb⟩

private theorem liveExpr_objTag_from_ext {rt e : BitVec 64} {eE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (he : LiveExprIn H e eE) :
    ∃ (tag : BitVec 8),
      (∃ hdr R, (LeanObjHdr.bytesRep.atPtr e hdr ⋆ R) m ∧ isTaggedScalar e = false ∧
        hdr.tag = tag) ∧
      (tag.toNat = 9 → ∃ lit l, LiveLitIn H lit l ∧ eE = .lit l ∧
        ∃ R, (cell64 (e + 8#64) lit ⋆ R) m) := by
  obtain ⟨addrs, _, _, hdom, hwfO, hObjs⟩ := lkTwoZoneExt_objs_mem hm
  have extractCtor : ∀ {p : BitVec 64} {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty p t objs sc →
      t < 256 →
      (∃ hdr R, (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m ∧ isTaggedScalar p = false ∧
        hdr.tag = BitVec.ofNat 8 t) ∧
      (∀ (v : BitVec 64) (rest : List (BitVec 64)), objs = v :: rest →
        ∃ R, (cell64 (p + 8#64) v ⋆ R) m) := by
    intro p t objs sc hc ht
    rcases hc with ⟨_, hns, ⟨o, hp, htag, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨mO, mR, hu, hd, hO, hR⟩ := sep_iff.mp hObjs
      obtain ⟨Ro, hRo⟩ := lkHeapObjsMem_ext1 ((hdom p).mp ⟨o, hp⟩) hp hO
      have hcomb : (o.atPtr p ⋆ (Ro ⋆ Eq mR)) m := by
        have h0 : ((o.atPtr p ⋆ Ro) ⋆ Eq mR) m := sep_iff.mpr ⟨mO, mR, hu, hd, hRo, rfl⟩
        fperm h0
      have hwfP := hwfO p o hp; rw [hpay] at hwfP
      have htgBv : o.hdr.tag = BitVec.ofNat 8 t := by
        apply BitVec.eq_of_toNat_eq; rw [htag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
      dsimp only [LkHeapObj.atPtr] at hcomb; rw [hpay] at hcomb
      refine ⟨⟨o.hdr, _, by fperm hcomb, hns, htgBv⟩, fun v rest hob => ?_⟩
      subst hob; dsimp only [LkObjPayload.atPtr, array64] at hcomb
      exact ⟨_, by fperm hcomb⟩
    · cases hp
  cases eE with
  | lit l =>
    rcases he with ⟨lit, hc, hl⟩
    obtain ⟨h1, h2⟩ := extractCtor hc (by decide)
    exact ⟨9#8, h1, fun _ => ⟨lit, l, hl, rfl, h2 lit [] rfl⟩⟩
  | bvar _ =>
    rcases he with ⟨_, hc, _⟩; exact ⟨0#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | fvar _ =>
    rcases he with ⟨_, hc, _⟩; exact ⟨1#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | mvar _ =>
    rcases he with ⟨_, hc, _⟩; exact ⟨2#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | sort _ =>
    rcases he with ⟨_, hc, _⟩; exact ⟨3#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | const _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact ⟨4#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | app _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact ⟨5#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | lam _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact ⟨6#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | forallE _ _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact ⟨7#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩
    exact ⟨8#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact ⟨10#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩
    exact ⟨11#8, (extractCtor hc (by decide)).1, fun h => by cases h⟩

private theorem liveLit_objTag_from_ext {rt lit : BitVec 64} {l : LkLiteral}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (hl : LiveLitIn H lit l) :
    ∃ (tag : BitVec 8),
      (∃ hdr R, (LeanObjHdr.bytesRep.atPtr lit hdr ⋆ R) m ∧ isTaggedScalar lit = false ∧
        hdr.tag = tag) ∧
      (tag.toNat = 1 → ∃ s bs, LiveStrIn H s bs ∧ l = .strVal bs ∧
        ∃ R, (cell64 (lit + 8#64) s ⋆ R) m) := by
  obtain ⟨addrs, _, _, hdom, hwfO, hObjs⟩ := lkTwoZoneExt_objs_mem hm
  have extractCtor : ∀ {p : BitVec 64} {t : Nat} {v : BitVec 64},
      LkTwoZoneCtor H LkPersistMap.empty p t [v] [] → t < 256 →
      (∃ hdr R, (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m ∧ isTaggedScalar p = false ∧
        hdr.tag = BitVec.ofNat 8 t) ∧
      ∃ R, (cell64 (p + 8#64) v ⋆ R) m := by
    intro p t v hc ht
    rcases hc with ⟨_, hns, ⟨o, hp, htag, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨mO, mR, hu, hd, hO, hR⟩ := sep_iff.mp hObjs
      obtain ⟨Ro, hRo⟩ := lkHeapObjsMem_ext1 ((hdom p).mp ⟨o, hp⟩) hp hO
      have hcomb : (o.atPtr p ⋆ (Ro ⋆ Eq mR)) m := by
        have h0 : ((o.atPtr p ⋆ Ro) ⋆ Eq mR) m := sep_iff.mpr ⟨mO, mR, hu, hd, hRo, rfl⟩
        fperm h0
      have htgBv : o.hdr.tag = BitVec.ofNat 8 t := by
        apply BitVec.eq_of_toNat_eq; rw [htag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
      dsimp only [LkHeapObj.atPtr] at hcomb; rw [hpay] at hcomb
      dsimp only [LkObjPayload.atPtr, array64] at hcomb
      exact ⟨⟨o.hdr, _, by fperm hcomb, hns, htgBv⟩, _, by fperm hcomb⟩
    · cases hp
  cases l with
  | natVal _ =>
    rcases hl with ⟨_, hc, _⟩; obtain ⟨h1, _⟩ := extractCtor hc (by decide)
    exact ⟨0#8, h1, fun h => by cases h⟩
  | strVal bs =>
    rcases hl with ⟨s, hc, hs⟩; obtain ⟨h1, h2⟩ := extractCtor hc (by decide)
    exact ⟨1#8, h1, fun _ => ⟨s, bs, hs, rfl, h2⟩⟩

public section

/-- Real compiled FrameCalc specification for `lk_str_lit_to_ctor(rt, lit_expr)` over
`LkTwoZoneExtInv`, proving exact Lean `4.38.0` UTF-8 decoding + `String.ofList` list construction
and full `LkFreshRcOk` heap/OOM safety (`H ⊆_heap H'` on both success and OOM). -/
@[expose] def lkStrLitToCtorLeSpec : Spec [i64, i64] [i64] :=
  fun (rt, lit_expr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (eE : LkExpr) (ext : AllocMap) (F : Mem 64 → Prop),
      LkHeapMpzBoundLe H ∧ (∀ p o, H p = some o → LkObjCsSzWf o) ∧
      LiveExprIn H lit_expr eE ∧ LkExtFramed ext F ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkFreshRcOk H H' (if r = 0#64 then [] else [r]) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → ∃ bs, eE = .lit (.strVal bs) ∧ LiveExprIn H' r (lkStrLitToCtorPure bs)) →
        Q (r, ()) m'

/-- Real compiled FrameCalc WP soundness theorem for `lk_str_lit_to_ctor.body`
(`Env/WhnfLit.lean:393-557`) against `lkStrLitToCtorLeSpec`. -/
theorem lk_str_lit_to_ctor_le_wp {Γ : Env}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStrSz : Γ.Has "lk_string_size" lkStringSizeSpec)
    (hByte : Γ.Has "lk_string_byte_at" lkStringByteAtSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec) (hLZero : Γ.Has "lk_level_zero" lkLevelZeroSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsExtSpec)
    (hLitNat : Γ.Has "lk_lit_mk_nat" (lkLitMkExtSpec 0))
    (hMkLit : Γ.Has "lk_expr_mk_lit" lkExprMkLitExtSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hC1 : Γ.Has "lk_mk_const_str1" lkMkConstStr1ExtSpec)
    (hC2 : Γ.Has "lk_mk_const_str2" lkMkConstStr2ExtSpec) :
    ∀ xs m Q X, lkStrLitToCtorLeSpec xs m Q X → Func.wp Γ lk_str_lit_to_ctor.body xs m Q X := by
  rintro ⟨rt, lit_expr, ⟨⟩⟩ m Q X ⟨H, eE, ext, F, hmpz, hcs, he, hExtFr, hm, hQ⟩
  unfold Func.wp lk_str_lit_to_ctor lk_str_lit_to_ctor_body
  have hFr0 := lkFreshRcOk_init hm
  obtain ⟨tagE, ⟨hdrE, Re, hmHdrE, hnsE, htagE⟩, hIsLit⟩ := liveExpr_objTag_from_ext hm he
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by simp [hnsE])]
  refine ⟨hdrE, Re, hmHdrE, ?_⟩
  by_cases htg9 : tagE = 9#8
  · subst htg9
    have h9 : hdrE.tag.setWidth 32 = 9#32 := by rw [htagE]; rfl
    obtain ⟨lit, l, hl, rfl, Rlit, hmLit⟩ := hIsLit rfl
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨lit, Rlit, by simpa using hmLit, ?_⟩
      obtain ⟨tagL, ⟨hdrL, Rl, hmHdrL, hnsL, htagL⟩, hIsStr⟩ := liveLit_objTag_from_ext hm hl
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
      rw [ite_eq_right (by simp [hnsL])]
      refine ⟨hdrL, Rl, hmHdrL, ?_⟩
      by_cases htg1 : tagL = 1#8
      · subst htg1
        have h1 : hdrL.tag.setWidth 32 = 1#32 := by rw [htagL]; rfl
        obtain ⟨s, bs, hs, rfl, Rs, hmS⟩ := hIsStr rfl
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
          refine ⟨s, Rs, by simpa using hmS, ?_⟩
          obtain ⟨addrsS, _, _, hdomS, hwfOS, hObjsS⟩ := lkTwoZoneExt_objs_mem hm
          obtain ⟨hfitS, Rsz, hmStr⟩ := lkHeapObjsMem_to_stringMemAt hdomS hwfOS hObjsS hs
          apply wp_call_of_spec; apply hStrSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
          refine ⟨BitVec.ofNat 64 (bs.length + 1), _, by fperm hmStr, ?_⟩
          refine wp_join_group
            (fun p ml => ml = m ∧ p.1 = BitVec.ofNat 64 bs.length)
            (fun J7 ⟨blen, ⟨⟩⟩ ml ⟨hmEq, hblenEq⟩ => by
              subst hmEq; subst hblenEq
              have hblenN : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              refine wp_join_group
                (fun p ml =>
                  ∃ ext1 F1,
                    ((bs = [] ∧ p.1 = 0#64 ∧ p.2.1 = 0#64 ∧ ext1 = ext ∧ F1 = F) ∨
                     (∃ capRaw ws, bs ≠ [] ∧ bs.length ≤ 0x01000000 ∧ ws.length = bs.length ∧
                       8 * bs.length ≤ capRaw ∧ 0 < capRaw ∧ p.1.toNat + capRaw < 2 ^ 64 ∧
                       p.1 ≠ 0#64 ∧ ext p.1 = none ∧ p.2.1.toNat = (lkUtf8CodePoints bs).length ∧
                       ws.take p.2.1.toNat = (lkUtf8CodePoints bs).map (BitVec.ofNat 64) ∧
                       ext1 = AllocMap.insert ext p.1 capRaw ∧
                       F1 = (array64 p.1 ws ⋆
                         region (p.1 + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆
                         F))) ∧
                    (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ F1) ml)
                (fun J17 ⟨cps, ncp, ⟨⟩⟩ ml ⟨ext1, F1, hcpsCase, hml⟩ => by
                  have hSub := lk_str_lit_after_utf8_wp (Q := Q) (X := X) (rt := rt)
                    (lit_expr := lit_expr) (lit := lit) (s := s)
                    (sz := BitVec.ofNat 64 (bs.length + 1)) (blen := BitVec.ofNat 64 bs.length)
                    (cps := cps) (ncp := ncp) (J7 := J7) (J17 := J17)
                    hBox hInc hDec hFree hNil hLZero hCons hLitNat hMkLit hMkApp hC1 hC2
                    hExtFr hmpz hcs hcpsCase hml
                    (fun r H' m' hFr' hm' hr => hQ r H' m' hFr' hm' fun hr0 => ⟨bs, rfl, hr hr0⟩)
                  dsimp only [strLitAfterUtf8Expr, SFL, STL, SLetBool, SLet32, SLet64, SCall0,
                    SCall32, SCall64, SJnzTL, SJnzEL, SGrpE0, SGrpE1, SGrpE2, SGrpB0_0, SGrpB0_1,
                    SGrpB0_2, lk_str_lit_to_ctor, lk_str_lit_to_ctor_body, Blocks.get] at hSub
                  exact hSub)
                fun J17 hJ17 => ?_
              by_cases hbsNil : bs = []
              · subst hbsNil
                have hgt0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 0) = false := rfl
                sym => fsteps_nogrp; ftactic => exact ⟨ext, F, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩, hm⟩
              · have hbsPos : 0 < bs.length := by
                  cases bs with | nil => exact absurd rfl hbsNil | cons _ _ => simp
                have hgt0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 bs.length) = true := by
                  unfold BitVec.ult; rw [hblenN]; exact decide_eq_true hbsPos
                by_cases hmax : bs.length ≤ 0x01000000
                · have hgtMax :
                      (0x01000000#64 : BitVec 64).ult (BitVec.ofNat 64 bs.length) = false := by
                    unfold BitVec.ult
                    rw [hblenN, show (0x01000000#64 : BitVec 64).toNat = 0x01000000 from rfl]
                    exact decide_eq_false (by omega)
                  have hshlN :
                      (BitVec.ofNat 64 bs.length <<< (3 : BitVec 64)).toNat = 8 * bs.length := by
                    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hblenN,
                      show (3 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq,
                      Nat.mod_eq_of_lt (by omega)]; omega
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
                    refine lkTwoZoneExt_malloc_buf hm fun raw m1 hresM => ?_; dsimp only
                    rcases hresM with ⟨rfl, hm1⟩ |
                        ⟨capRaw, hraw0, _, hcapGe0, _, hcap16, _, hcapFit, hextNone, _, hm1⟩
                    · sym => fsteps_nogrp; ftactic =>
                        exact hQ 0#64 H m1 (by simpa using hFr0) hm1 (fun h => absurd rfl h)
                    · have hcapGe : 8 * bs.length ≤ capRaw := hshlN ▸ hcapGe0
                      have hsp : (region raw (8 * bs.length) ⋆
                          (region (raw + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆
                           LkTwoZoneExtInv rt H LkPersistMap.empty
                             (AllocMap.insert ext raw capRaw) ⋆ F)) m1 := by
                        have h1 := sep_mono
                          (fun _ hr => by
                            rw [← region_merge_eq (a := raw) (n1 := 8 * bs.length)
                              (n2 := capRaw - 8 * bs.length) (n := capRaw)
                              (by omega) (by omega)] at hr; exact hr)
                          (by fperm hm1 : (region raw capRaw ⋆
                            (LkTwoZoneExtInv rt H LkPersistMap.empty
                              (AllocMap.insert ext raw capRaw) ⋆ F)) m1)
                        fperm h1
                      obtain ⟨mArr, mRest, hu1, hd1, hmReg, hmRest⟩ := sep_iff.mp hsp
                      obtain ⟨ws0, hws0L, hmArr⟩ := region_to_array64 bs.length (by omega) hmReg
                      have hmLoop : (array64 raw ws0 ⋆
                          (region (raw + BitVec.ofNat 64 (8 * bs.length)) (capRaw - 8 * bs.length) ⋆
                           LkTwoZoneExtInv rt H LkPersistMap.empty
                             (AllocMap.insert ext raw capRaw) ⋆ F)) m1 :=
                        sep_iff.mpr ⟨mArr, mRest, hu1, hd1, hmArr, hmRest⟩
                      sym => fsteps_nogrp; ftactic =>
                        have hSub := lk_str_lit_utf8_loop_wp (Q := Q) (X := X) (rt := rt)
                          (lit_expr := lit_expr) (lit := lit) (s := s)
                          (sz := BitVec.ofNat 64 (bs.length + 1))
                          (blen := BitVec.ofNat 64 bs.length) (raw := raw)
                          (J7 := J7) (J17 := J17) hByte hblenN hmax hws0L
                          (fun ws ml hml => by
                            obtain ⟨addrs', _, _, hdom', hwfO', hObjs'⟩ :=
                              lkTwoZoneExt_objs_mem (by fperm hml :
                                (LkTwoZoneExtInv rt H LkPersistMap.empty
                                  (AllocMap.insert ext raw capRaw) ⋆
                                  (array64 raw ws ⋆
                                   region (raw + BitVec.ofNat 64 (8 * bs.length))
                                     (capRaw - 8 * bs.length) ⋆ F)) ml)
                            obtain ⟨_, R', hS'⟩ :=
                              lkHeapObjsMem_to_stringMemAt hdom' hwfO' hObjs' hs
                            exact ⟨_, by fperm hS'⟩)
                          hmLoop
                          (fun ws ml hwsL hTake hml => by
                            have hncpN : (BitVec.ofNat 64 (lkUtf8CodePoints bs).length).toNat =
                                (lkUtf8CodePoints bs).length := by
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
                                (Nat.lt_of_le_of_lt (lkUtf8CodePoints_len_le bs) (by omega))]
                            exact hJ17 (raw, BitVec.ofNat 64 (lkUtf8CodePoints bs).length, ()) ml
                              ⟨AllocMap.insert ext raw capRaw,
                               array64 raw ws ⋆
                                 region (raw + BitVec.ofNat 64 (8 * bs.length))
                                   (capRaw - 8 * bs.length) ⋆ F,
                               Or.inr ⟨capRaw, ws, hbsNil, hmax, hwsL, hcapGe, by omega,
                                 hcapFit, hraw0, hextNone, hncpN, hncpN.symm ▸ hTake, rfl, rfl⟩,
                               by fperm hml⟩)
                        dsimp only [strLitUtf8LoopExpr, SFL, STL, SLetBool, SLet32, SLet64,
                          SCall0, SCall32, SCall64, SJnzTL, SJnzEL, SGrpE0, SGrpE1, SGrpE2,
                          SGrpB0_0, SGrpB0_1, SGrpB0_2, lk_str_lit_to_ctor,
                          lk_str_lit_to_ctor_body, Blocks.get] at hSub
                        exact hSub
                · have hgtMax :
                      (0x01000000#64 : BitVec 64).ult (BitVec.ofNat 64 bs.length) = true := by
                    unfold BitVec.ult
                    rw [hblenN, show (0x01000000#64 : BitVec 64).toNat = 0x01000000 from rfl]
                    exact decide_eq_true (by omega)
                  sym => fsteps_nogrp; ftactic =>
                    exact hQ 0#64 H ml (by simpa using hFr0) hm (fun h => absurd rfl h))
            fun J7 hJ7 => ?_
          have hszPos : (0#64 : BitVec 64).ult (BitVec.ofNat 64 (bs.length + 1)) = true := by
            unfold BitVec.ult
            rw [show (0#64 : BitVec 64).toNat = 0 from rfl, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]
            exact decide_eq_true (by omega)
          have hsub1 : BitVec.ofNat 64 (bs.length + 1) - 1#64 = BitVec.ofNat 64 bs.length := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (by
              simp only [BitVec.le_def, BitVec.toNat_ofNat]
              rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega)]
            simp only [BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]; omega
          sym => fsteps_nogrp; ftactic => exact ⟨rfl, hsub1⟩
      · have hne1 : hdrL.tag.setWidth 32 ≠ 1#32 := fun h => htg1 (by
          rw [htagL] at h; apply BitVec.eq_of_toNat_eq
          have ht := congrArg BitVec.toNat h
          simp only [BitVec.toNat_setWidth, show (1#32 : BitVec 32).toNat = 1 from rfl] at ht
          have hlt := tagL.isLt; rw [Nat.mod_eq_of_lt (by omega)] at ht; exact ht)
        sym => fsteps_nogrp; ftactic =>
          exact hQ 0#64 H m (by simpa using hFr0) hm (fun h => absurd rfl h)
  · have hne9 : hdrE.tag.setWidth 32 ≠ 9#32 := fun h => htg9 (by
      rw [htagE] at h; apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth, show (9#32 : BitVec 32).toNat = 9 from rfl] at ht
      have hlt := tagE.isLt; rw [Nat.mod_eq_of_lt (by omega)] at ht; exact ht)
    sym => fsteps_nogrp; ftactic =>
      exact hQ 0#64 H m (by simpa using hFr0) hm (fun h => absurd rfl h)

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkFreshRcOk_to_mpzBoundLe
#assert_std3 lkTwoZoneExt_liveNat_to_hashAt_le
#assert_std3 lkTwoZoneExt_liveLit_to_hashAt_le
#assert_std3 lkFresh_exprMkLit_le_step
#assert_std3 lkStrLitToCtorLeSpec
#assert_std3 lk_str_lit_to_ctor_le_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeStrLit2
