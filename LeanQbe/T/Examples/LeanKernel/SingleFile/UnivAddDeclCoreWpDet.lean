/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Read-Only `Live*In` to `Up*At` / `lkExprMemAt` Determinism Bridges (`UnivAddDeclCoreWpDet`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) determinism bridges:

- `liveStrIn_to_lkStringMemAt`, `liveNatIn_eq_of_upNatAt`, `liveCtor_extract_hdr_objs`,
  `liveNameIn_eq_of_upNameAt`, `liveLpsIn_eq_of_lkUpNameListAt`,
- `lkExprNoLitMDataProj`, `lkExpr_eqv_noLitMDataProj`, `lkExpr_eqv_symm_noLit`,
- `liveNatIn_eq_of_lkNatMem`, `liveNameIn_eq_of_lkNameMemAt`, `liveLevelIn_eq_of_lkLevelMemAt`,
  `liveListLevelIn_eq_of_lkListMemAt`, `liveExprIn_eq_of_lkExprMemAt_simple`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpDet leaked arch imports: {arch.toList}"

private theorem sep_here {P : Mem 64 → Prop} {m : Mem 64} (h : P m) : ∃ F, (P ⋆ F) m :=
  ⟨emp, by rwa [sep_emp]⟩

private theorem sep_in_l {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, A m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, hA, _⟩ := sep_iff.mp h
  obtain ⟨F, hF⟩ := k hA
  have t : ((P ⋆ F) ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hd, hF, rfl⟩
  rw [sep_assoc] at t; exact ⟨F ⋆ Eq m2, t⟩

private theorem sep_in_r {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, B m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m :=
  sep_in_l (sep_comm A B ▸ h) k

local syntax "sep_pick " ident : tactic
local macro_rules
  | `(tactic| sep_pick $h) =>
    `(tactic| first
      | exact sep_here $h
      | (refine sep_in_r $h fun $h => ?_; sep_pick $h)
      | (refine sep_in_l $h fun $h => ?_; sep_pick $h))

private theorem array64_getElem_up {p : BitVec 64} {xs : List (BitVec 64)} {F : Mem 64 → Prop}
    {m : Mem 64} (h : (array64 p xs ⋆ F) m) :
    ∀ (i : Nat) (hi : i < xs.length), UpCell64 m (p + BitVec.ofNat 64 (i * 8)) xs[i] := by
  induction xs generalizing p F with
  | nil => intro _ hi; cases hi
  | cons x xs ih =>
    intro i hi; rw [array64_cons] at h
    cases i with
    | zero =>
      simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero]
      rw [sep_assoc] at h; exact ⟨_, h⟩
    | succ k =>
      simp only [List.getElem_cons_succ]
      rw [sep_comm (cell64 p x), sep_assoc] at h
      have r := ih h k (Nat.lt_of_succ_lt_succ hi)
      have ha : p + 8 + BitVec.ofNat 64 (k * 8) = p + BitVec.ofNat 64 ((k + 1) * 8) := by
        rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          ← BitVec.ofNat_add]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; omega
      rwa [ha] at r

private theorem array64_det {p : BitVec 64} {xs ys : List (BitVec 64)} {F1 F2 : Mem 64 → Prop}
    {m : Mem 64} (hlen : xs.length = ys.length)
    (h1 : (array64 p xs ⋆ F1) m) (h2 : (array64 p ys ⋆ F2) m) : xs = ys := by
  apply List.ext_getElem hlen; intro i h1i h2i
  exact upCell64_det (array64_getElem_up h1 i h1i) (array64_getElem_up h2 i h2i)

public section
/-! ## 2. Read-Only `Live*In` → `Up*At` / `lkUpNameListAt` / `lkExprMemAt` Determinism Bridges -/

private theorem lkHeapObjsMem_obj_sep {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj} {m : Mem 64},
      p ∈ addrs → H p = some o → lkHeapObjsMem H addrs m → ∃ R, (o.atPtr p ⋆ R) m
  | [], _, _, _, hmem, _, _ => by cases hmem
  | a :: as, p, o, m, hmem, ho, hm => by
    dsimp only [lkHeapObjsMem] at hm
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [ho] at hm; exact ⟨lkHeapObjsMem H as, hm⟩
    · obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
      obtain ⟨R, hR⟩ := lkHeapObjsMem_obj_sep hmem' ho h2
      have hc : (Eq m1 ⋆ (o.atPtr p ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩
      rw [← sep_assoc, sep_comm (Eq m1), sep_assoc] at hc
      exact ⟨Eq m1 ⋆ R, hc⟩

theorem liveStrIn_to_lkStringMemAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {bs : List UInt8}
    (hinv : LkLiveHeapInv rt H m) (hs : LiveStrIn H p bs) : lkStringMemAt p bs m := by
  rcases hs with ⟨_, _, hblt, ⟨e, sz, arrCap, ulen, he, _, hpay, rfl⟩ | ⟨_, _, _, _, hpers, _⟩⟩
  · obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv he
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr] at hobj
    have hfit : bs.length + [0].length ≤ 2 ^ 64 := by simp; omega
    rw [show bytes (p + 32#64) (bs ++ [0]) =
        (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0]) from
      eq_append_At (p + 32#64) bs [0] hfit] at hobj
    refine ⟨hblt, LeanObjHdr.bytesRep.atPtr p e.hdr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 arrCap) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 ulen) ⋆
      bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0] ⋆
      region (p + BitVec.ofNat 64 (32 + (bs ++ [0]).length))
        (e.cap - (32 + (bs ++ [0]).length)) ⋆ F, ?_⟩
    have eEq : (LeanObjHdr.bytesRep.atPtr p e.hdr ⋆
        ((((cell64 (p + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
            cell64 (p + 16#64) (BitVec.ofNat 64 arrCap)) ⋆
           cell64 (p + 24#64) (BitVec.ofNat 64 ulen)) ⋆
          (bytes (p + 32#64) bs ⋆ bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0])) ⋆
         region (p + BitVec.ofNat 64 (32 + (bs ++ [0]).length))
           (e.cap - (32 + (bs ++ [0]).length))) ⋆ F) =
      (cell64 (p + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
       bytes (p + 32#64) bs ⋆
       (LeanObjHdr.bytesRep.atPtr p e.hdr ⋆
        cell64 (p + 16#64) (BitVec.ofNat 64 arrCap) ⋆
        cell64 (p + 24#64) (BitVec.ofNat 64 ulen) ⋆
        bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0] ⋆
        region (p + BitVec.ofNat 64 (32 + (bs ++ [0]).length))
          (e.cap - (32 + (bs ++ [0]).length)) ⋆ F)) := by ac_rfl
    exact eEq ▸ hobj
  · simp [LkPersistMap.empty] at hpers

theorem liveNatIn_eq_of_upNatAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {n1 n2 : Nat}
    (hinv : LkLiveHeapInv rt H m) (h1 : LiveNatIn H p n1) (h2 : UpNatAt m p n2) : n1 = n2 := by
  have hisBox : ∀ k : Nat, isTaggedScalar (lkBox (BitVec.ofNat 64 k)) = true := by
    intro k; unfold isTaggedScalar lkBox
    have h0 : (((BitVec.ofNat 64 k <<< 1) ||| 1#64) &&& 1#64).getLsbD 0 = true := by simp
    simp only [bne_iff_ne, ne_eq]
    intro hz; exact absurd (congrArg (fun x => x.getLsbD 0) hz) (by rw [h0]; decide)
  rcases h1 with (⟨hle1, rfl⟩ | ⟨hgt1, e, mpA, mpS, mpD, limbs, lcap, he, _, hpay, hmpD0, hmsz,
      hpos, _, hval1⟩) | ⟨_, _, _, _, hpers, _⟩
  · have hup1 : UpNatAt m (lkBox (BitVec.ofNat 64 n1)) n1 := by
      unfold UpNatAt; rw [ite_eq_left hle1]
    exact upNatAt_det hup1 h2
  · have hwf := lkLiveHeapInv_wf hinv p e he
    unfold UpNatAt at h2
    by_cases hle2 : n2 ≤ lkMaxSmallNat
    · rw [ite_eq_left hle2] at h2
      rw [h2, hisBox] at hwf; exact absurd hwf.2 (by decide)
    · rw [ite_eq_right hle2] at h2
      rcases h2.2.2 with ⟨limbs2, mpD2, _, hlt2, _, hval2, hsz2, hd2, hl2⟩
      obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv he
      dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
      dsimp only [LkObjPayload.atPtr] at hobj
      rw [ite_eq_right hmpD0] at hobj
      have hsz1 : UpCell32 m (p + 12#64) mpS := by sep_pick hobj
      have hd1 : UpCell64 m (p + 16#64) mpD := by sep_pick hobj
      have hmpEq : mpD = mpD2 := upCell64_det hd1 hd2; subst hmpEq
      have hszEq : mpS = BitVec.ofNat 32 limbs2.length := upCell32_det hsz1 hsz2
      have hlen : limbs.length = limbs2.length := by
        rw [← hmsz, hszEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have harr1 : ∃ R, (array64 mpD limbs ⋆ R) m := by sep_pick hobj
      obtain ⟨Ra, hra⟩ := harr1
      have hleq : limbs = limbs2 := List.ext_getElem hlen fun i hi1 hi2 =>
        upCell64_det (array64_getElem_up hra i hi1) (hl2 i hi2)
      rw [← hval1, ← hval2, hleq]
  · cases hpers

theorem liveCtor_extract_hdr_objs {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ hdr : LeanObjHdr,
      hdr.tag.toNat = tag ∧ hdr.other.toNat = objs.length ∧ UpHdrAt m p hdr ∧
      (∀ i (hi : i < objs.length), UpCell64 m (p + 8#64 + BitVec.ofNat 64 (i * 8)) objs[i]) := by
  rcases hc with ⟨_, _, ⟨o, ho, htag, hoth, hpay⟩ | ⟨_, hpers, _⟩⟩
  · obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
    dsimp only [LkObjPayload.atPtr] at hobj
    have hhdr : UpHdrAt m p o.hdr := ⟨_, by simpa only [sep_assoc] using hobj⟩
    have harr : ∃ R, (array64 (p + 8#64) objs ⋆ R) m := by sep_pick hobj
    obtain ⟨Ra, hra⟩ := harr
    exact ⟨o.hdr, htag, hoth, hhdr, fun i hi => array64_getElem_up hra i hi⟩
  · cases hpers

theorem liveNameIn_eq_of_upNameAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {nm1 nm2 : LkName}
    (hinv : LkLiveHeapInv rt H m) (h1 : LiveNameIn H p nm1) (h2 : UpNameAt m p nm2) :
    nm1 = nm2 := by
  induction nm1 generalizing nm2 p with
  | anonymous =>
    have hp : p = 1#64 := h1; subst hp
    cases nm2 with
    | anonymous => rfl
    | str _ _ => exact absurd h2.2.1 (by decide)
    | num _ _ => exact absurd h2.2.1 (by decide)
  | str pre1 s1 ih =>
    rcases h1 with ⟨pp1, sp1, hc, hpre1, hs1⟩
    obtain ⟨hdr1, ht1, _, hhdr1, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
    cases nm2 with
    | anonymous => rw [h2] at hc; exact absurd hc.2.1 (by decide)
    | num _ _ =>
      rcases h2 with ⟨_, _, ⟨hdr2, ht2, hhdr2⟩, _⟩
      have := upHdrAt_det hhdr1 hhdr2; subst this; rw [ht2] at ht1; exact absurd ht1 (by decide)
    | str pre2 s2 =>
      rcases h2 with ⟨_, _, _, pp2, sp2, hpp2, hsp2, _, hpre2, hs2⟩
      have hpp1 : UpCell64 m (p + 8#64) pp1 := by simpa using hobjs1 0 (by simp)
      have hsp1 : UpCell64 m (p + 16#64) sp1 := by
        have h := hobjs1 1 (by simp); rwa [BitVec.add_assoc] at h
      have ep : pp1 = pp2 := upCell64_det hpp1 hpp2; subst ep
      have es : sp1 = sp2 := upCell64_det hsp1 hsp2; subst es
      rw [ih hpre1 hpre2, lkStringMemAt_det (liveStrIn_to_lkStringMemAt hinv hs1) hs2]
  | num pre1 n1 ih =>
    rcases h1 with ⟨pp1, np1, hc, hpre1, hn1⟩
    obtain ⟨hdr1, ht1, _, hhdr1, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
    cases nm2 with
    | anonymous => rw [h2] at hc; exact absurd hc.2.1 (by decide)
    | str _ _ =>
      rcases h2 with ⟨_, _, ⟨hdr2, ht2, hhdr2⟩, _⟩
      have := upHdrAt_det hhdr1 hhdr2; subst this; rw [ht2] at ht1; exact absurd ht1 (by decide)
    | num pre2 n2 =>
      rcases h2 with ⟨_, _, _, pp2, np2, hpp2, hnp2, _, hpre2, hn2⟩
      have hpp1 : UpCell64 m (p + 8#64) pp1 := by simpa using hobjs1 0 (by simp)
      have hnp1 : UpCell64 m (p + 16#64) np1 := by
        have h := hobjs1 1 (by simp); rwa [BitVec.add_assoc] at h
      have ep : pp1 = pp2 := upCell64_det hpp1 hpp2; subst ep
      have en : np1 = np2 := upCell64_det hnp1 hnp2; subst en
      rw [ih hpre1 hpre2, liveNatIn_eq_of_upNatAt hinv hn1 hn2]

theorem liveLpsIn_eq_of_lkUpNameListAt {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {xs1 xs2 : List LkName}
    (hinv : LkLiveHeapInv rt H m) (h1 : LiveLpsIn H p xs1) (h2 : lkUpNameListAt m xs2 p) :
    xs1 = xs2 := by
  induction xs1 generalizing xs2 p with
  | nil =>
    have hp : p = 1#64 := h1; subst hp
    cases xs2 with
    | nil => rfl
    | cons _ _ => exact absurd h2.1 (by decide)
  | cons x xs ih =>
    rcases h1 with ⟨hp1, tp1, hc, hx1, hxs1⟩
    obtain ⟨_, _, _, _, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
    cases xs2 with
    | nil => dsimp only [lkUpNameListAt] at h2; rw [hc.2.1] at h2; cases h2
    | cons y ys =>
      rcases h2 with ⟨_, hp2, tp2, Rh, Rt, hmH, hmT, hy2, hys2⟩
      have hh1 : UpCell64 m (p + 8#64) hp1 := by simpa using hobjs1 0 (by simp)
      have ht1 : UpCell64 m (p + 16#64) tp1 := by
        have h := hobjs1 1 (by simp); rwa [BitVec.add_assoc] at h
      have eh : hp1 = hp2 := upCell64_det hh1 ⟨Rh, hmH⟩; subst eh
      have et : tp1 = tp2 := upCell64_det ht1 ⟨Rt, hmT⟩; subst et
      rw [liveNameIn_eq_of_upNameAt hinv hx1 hy2, ih hxs1 hys2]

/-- Subset of `LkExpr` without `.lit` / `.mdata` / `.proj` (covers all `Quot`/`Eq` types). -/
@[expose] def lkExprNoLitMDataProj : LkExpr → Prop
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ => True
  | .app f a => lkExprNoLitMDataProj f ∧ lkExprNoLitMDataProj a
  | .lam _ t b _ | .forallE _ t b _ => lkExprNoLitMDataProj t ∧ lkExprNoLitMDataProj b
  | .letE _ t v b _ =>
    lkExprNoLitMDataProj t ∧ lkExprNoLitMDataProj v ∧ lkExprNoLitMDataProj b
  | .lit _ | .mdata _ _ | .proj _ _ _ => False

theorem lkExpr_eqv_noLitMDataProj {a b : LkExpr} (ha : lkExprNoLitMDataProj a)
    (heq : a.eqv b = true) : lkExprNoLitMDataProj b := by
  induction a generalizing b with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ =>
    cases b <;> first | trivial | simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | app f1 a1 ihf iha =>
    cases b with
    | app f2 a2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq
      exact ⟨ihf ha.1 heq.1, iha ha.2 heq.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | lam _ t1 b1 _ iht ihb =>
    cases b with
    | lam _ t2 b2 _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq
      exact ⟨iht ha.1 heq.1.2, ihb ha.2 heq.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | forallE _ t1 b1 _ iht ihb =>
    cases b with
    | forallE _ t2 b2 _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq
      exact ⟨iht ha.1 heq.1.2, ihb ha.2 heq.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | letE _ t1 v1 b1 _ iht ihv ihb =>
    cases b with
    | letE _ t2 v2 b2 _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq
      exact ⟨iht ha.1 heq.1.1.2, ihv ha.2.1 heq.1.2, ihb ha.2.2 heq.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | lit _ | mdata _ _ | proj _ _ _ => exact False.elim ha

theorem lkExpr_eqv_symm_noLit {a b : LkExpr} (hb : lkExprNoLitMDataProj b)
    (heq : a.eqv b = true) : lkExprNoLitMDataProj a := by
  induction a generalizing b with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ => trivial
  | app f1 a1 ihf iha =>
    cases b with
    | app f2 a2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq
      exact ⟨ihf hb.1 heq.1, iha hb.2 heq.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | lam _ t1 b1 _ iht ihb =>
    cases b with
    | lam _ t2 b2 _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq
      exact ⟨iht hb.1 heq.1.2, ihb hb.2 heq.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | forallE _ t1 b1 _ iht ihb =>
    cases b with
    | forallE _ t2 b2 _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq
      exact ⟨iht hb.1 heq.1.2, ihb hb.2 heq.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | letE _ t1 v1 b1 _ iht ihv ihb =>
    cases b with
    | letE _ t2 v2 b2 _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at heq
      exact ⟨iht hb.1 heq.1.1.2, ihv hb.2.1 heq.1.2, ihb hb.2.2 heq.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at heq
  | lit _ | mdata _ _ | proj _ _ _ =>
    cases b <;> first | exact False.elim hb | simp [LkExpr.eqv, LkExpr.eqWith] at heq

theorem liveNatIn_eq_of_lkNatMem {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {n1 n2 : Nat} {F : Mem 64 → Prop}
    (hinv : LkLiveHeapInv rt H m) (h1 : LiveNatIn H p n1) (h2 : (LkNatMem p n2 ⋆ F) m) :
    n1 = n2 := by
  have hisBox : ∀ k : Nat, isTaggedScalar (lkBox (BitVec.ofNat 64 k)) = true := by
    intro k; unfold isTaggedScalar lkBox
    have h0 : (((BitVec.ofNat 64 k <<< 1) ||| 1#64) &&& 1#64).getLsbD 0 = true := by simp
    simp only [bne_iff_ne, ne_eq]
    intro hz; exact absurd (congrArg (fun x => x.getLsbD 0) hz) (by rw [h0]; decide)
  obtain ⟨m1, m2, hu, hd, h2m, hFm⟩ := sep_iff.mp h2
  dsimp only [LkNatMem] at h2m
  by_cases hle2 : n2 ≤ lkMaxSmallNat
  · rw [ite_eq_left hle2] at h2m
    have hup2 : UpNatAt m p n2 := by unfold UpNatAt; rw [ite_eq_left hle2]; exact h2m.1
    exact liveNatIn_eq_of_upNatAt hinv h1 hup2
  · rw [ite_eq_right hle2] at h2m
    rcases h2m with ⟨e2, mpA2, mpS2, mpD2, limbs2, lcap2, hns2, hpay2, _, hmpD2, hmsz2, hmax2,
      hpos2, htop2, hval2, hat2⟩
    rcases h1 with (⟨_, rfl⟩ | ⟨_, e1, mpA1, mpS1, mpD1, limbs1, lcap1, he1, _, hpay1, hmpD1,
        hmsz1, _, _, hval1⟩) | ⟨_, _, _, _, hpers, _⟩
    · rw [hisBox] at hns2; cases hns2
    · obtain ⟨F1, hobj1⟩ := lkLiveHeapInv_obj_sep hinv he1
      have hobj2 : (e2.atPtr p ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hd, hat2, rfl⟩
      dsimp only [LkHeapObj.atPtr] at hobj1 hobj2
      rw [hpay1] at hobj1; rw [hpay2] at hobj2
      dsimp only [LkObjPayload.atPtr] at hobj1 hobj2
      rw [ite_eq_right hmpD1] at hobj1; rw [ite_eq_right hmpD2] at hobj2
      have hsz1 : UpCell32 m (p + 12#64) mpS1 := (by sep_pick hobj1)
      have hsz2 : UpCell32 m (p + 12#64) mpS2 := (by sep_pick hobj2)
      have hd1 : UpCell64 m (p + 16#64) mpD1 := (by sep_pick hobj1)
      have hd2 : UpCell64 m (p + 16#64) mpD2 := (by sep_pick hobj2)
      have hmpEq : mpD1 = mpD2 := upCell64_det hd1 hd2; subst hmpEq
      have hszEq : mpS1 = mpS2 := upCell32_det hsz1 hsz2
      have hlen : limbs1.length = limbs2.length := by rw [← hmsz1, ← hmsz2, hszEq]
      have ha1 : ∃ R, (array64 mpD1 limbs1 ⋆ R) m := (by sep_pick hobj1)
      have ha2 : ∃ R, (array64 mpD1 limbs2 ⋆ R) m := (by sep_pick hobj2)
      obtain ⟨Ra1, hra1⟩ := ha1; obtain ⟨Ra2, hra2⟩ := ha2
      have hleq : limbs1 = limbs2 := array64_det hlen hra1 hra2
      rw [← hval1, ← hval2, hleq]
    · cases hpers

theorem liveNameIn_eq_of_lkNameMemAt {rt : BitVec 64} {H : LkHeapMap}
    {NatAt : BitVec 64 → Nat → Prop} {m mR : Mem 64} {F : Mem 64 → Prop}
    {p : BitVec 64} {nm1 nm2 : LkName}
    (hinv : LkLiveHeapInv rt H m) (hmR : (F ⋆ Eq mR) m) (hnat : LkNatPairCompat NatAt mR)
    (h1 : LiveNameIn H p nm1) (h2 : lkNameMemAt NatAt mR nm2 p) : nm1 = nm2 := by
  have hlift : ∀ {P : Mem 64 → Prop}, (∃ R, (P ⋆ R) mR) → ∃ R', (P ⋆ R') m := by
    intro P ⟨R, hPR⟩
    obtain ⟨mF, _, hu, hd, hF, rfl⟩ := sep_iff.mp hmR
    obtain ⟨mP, mR0, huP, hdP, hP, hR0⟩ := sep_iff.mp hPR
    have t : (Eq mF ⋆ (P ⋆ Eq mR0)) m :=
      sep_iff.mpr ⟨mF, mR, hu, hd, rfl, sep_iff.mpr ⟨mP, mR0, huP, hdP, hP, rfl⟩⟩
    rw [← sep_assoc, sep_comm (Eq mF) P, sep_assoc] at t
    exact ⟨_, t⟩
  induction nm1 generalizing nm2 p with
  | anonymous =>
    have hp : p = 1#64 := h1; subst hp
    cases nm2 with
    | anonymous => rfl
    | str _ _ => exact absurd h2.1 (by decide)
    | num _ _ => exact absurd h2.1 (by decide)
  | str pre1 s1 ih =>
    rcases h1 with ⟨pp1, sp1, hc, hpre1, hs1⟩
    obtain ⟨hdr1, ht1, _, hhdr1, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
    cases nm2 with
    | anonymous => rw [h2] at hc; exact absurd hc.2.1 (by decide)
    | num _ _ =>
      rcases h2 with ⟨_, hdr2, _, _, R2, ht2, hm2, _⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
      have := upHdrAt_det hhdr1 ⟨R2', hm2'⟩; subst this
      rw [ht2] at ht1; exact absurd ht1 (by decide)
    | str pre2 s2 =>
      rcases h2 with ⟨_, hdr2, pp2, sp2, R2, _, hm2, hpre2, hs2⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have hpp1 : UpCell64 m (p + 8#64) pp1 := by simpa using hobjs1 0 (by simp)
      have hsp1 : UpCell64 m (p + 16#64) sp1 := by
        have h := hobjs1 1 (by simp); rwa [BitVec.add_assoc] at h
      have hpp2 : UpCell64 m (p + 8#64) pp2 := (by sep_pick hm2')
      have hsp2 : UpCell64 m (p + 16#64) sp2 := (by sep_pick hm2')
      have ep : pp1 = pp2 := upCell64_det hpp1 hpp2; subst ep
      have es : sp1 = sp2 := upCell64_det hsp1 hsp2; subst es
      obtain ⟨hl2, Fs2, hms2⟩ := hs2
      obtain ⟨Fs2', hms2'⟩ := hlift ⟨Fs2, hms2⟩
      have hs2m : lkStringMemAt sp1 s2 m := ⟨hl2, Fs2', hms2'⟩
      rw [ih hpre1 hpre2, lkStringMemAt_det (liveStrIn_to_lkStringMemAt hinv hs1) hs2m]
  | num pre1 n1 ih =>
    rcases h1 with ⟨pp1, np1, hc, hpre1, hn1⟩
    obtain ⟨hdr1, ht1, _, hhdr1, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
    cases nm2 with
    | anonymous => rw [h2] at hc; exact absurd hc.2.1 (by decide)
    | str _ _ =>
      rcases h2 with ⟨_, hdr2, _, _, R2, ht2, hm2, _⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨_, by simpa only [sep_assoc] using hm2⟩
      have := upHdrAt_det hhdr1 ⟨R2', hm2'⟩; subst this
      rw [ht2] at ht1; exact absurd ht1 (by decide)
    | num pre2 n2 =>
      rcases h2 with ⟨_, hdr2, pp2, np2, R2, _, hm2, hpre2, hn2⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have hpp1 : UpCell64 m (p + 8#64) pp1 := by simpa using hobjs1 0 (by simp)
      have hnp1 : UpCell64 m (p + 16#64) np1 := by
        have h := hobjs1 1 (by simp); rwa [BitVec.add_assoc] at h
      have hpp2 : UpCell64 m (p + 8#64) pp2 := (by sep_pick hm2')
      have hnp2 : UpCell64 m (p + 16#64) np2 := (by sep_pick hm2')
      have ep : pp1 = pp2 := upCell64_det hpp1 hpp2; subst ep
      have en : np1 = np2 := upCell64_det hnp1 hnp2; subst en
      obtain ⟨Rn, hrn⟩ := hnat.1 np1 np1 n2 n2 hn2 hn2
      have hnmR : ∃ R, (LkNatMem np1 n2 ⋆ R) mR := by
        obtain ⟨mN, mRo, huN, hdN, hN, hRo⟩ := sep_iff.mp hrn
        rcases hN with ⟨_, _, hNm⟩ | hPair
        · exact ⟨Eq mRo, sep_iff.mpr ⟨mN, mRo, huN, hdN, hNm, rfl⟩⟩
        · obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp hPair
          have t : ((LkNatMem np1 n2 ⋆ Eq mb) ⋆ Eq mRo) mR :=
            sep_iff.mpr ⟨mN, mRo, huN, hdN, sep_iff.mpr ⟨ma, mb, hua, hda, ha, rfl⟩, rfl⟩
          rw [sep_assoc] at t; exact ⟨_, t⟩
      obtain ⟨Rn', hrn'⟩ := hlift hnmR
      rw [ih hpre1 hpre2, liveNatIn_eq_of_lkNatMem hinv hn1 hrn']

theorem liveLevelIn_eq_of_lkLevelMemAt {rt : BitVec 64} {H : LkHeapMap}
    {NatAt : BitVec 64 → Nat → Prop} {m mR : Mem 64} {F : Mem 64 → Prop}
    {p : BitVec 64} {u1 u2 : LkLevel}
    (hinv : LkLiveHeapInv rt H m) (hmR : (F ⋆ Eq mR) m) (hnat : LkNatPairCompat NatAt mR)
    (h1 : LiveLevelIn H p u1) (h2 : lkLevelMemAt NatAt mR u2 p) : u1 = u2 := by
  have hlift : ∀ {P : Mem 64 → Prop}, (∃ R, (P ⋆ R) mR) → ∃ R', (P ⋆ R') m := by
    intro P ⟨R, hPR⟩
    obtain ⟨mF, _, hu, hd, _, rfl⟩ := sep_iff.mp hmR
    obtain ⟨mP, mR0, huP, hdP, hP, _⟩ := sep_iff.mp hPR
    have t : (Eq mF ⋆ (P ⋆ Eq mR0)) m :=
      sep_iff.mpr ⟨mF, mR, hu, hd, rfl, sep_iff.mpr ⟨mP, mR0, huP, hdP, hP, rfl⟩⟩
    rw [← sep_assoc, sep_comm (Eq mF) P, sep_assoc] at t; exact ⟨_, t⟩
  have hTagEq : ∀ {q : BitVec 64} {t1 : Nat} {t2 : BitVec 8} {objs : List (BitVec 64)}
      {sc : List UInt8} {hdr2 : LeanObjHdr} {R2 : Mem 64 → Prop},
      LkTwoZoneCtor H LkPersistMap.empty q t1 objs sc →
      hdr2.tag = t2 → (LeanObjHdr.bytesRep.atPtr q hdr2 ⋆ R2) mR → t1 = t2.toNat := by
    intro q t1 t2 objs sc hdr2 R2 hc ht2 hm2
    obtain ⟨hdr1, ht1, _, hhdr1, _⟩ := liveCtor_extract_hdr_objs hinv hc
    obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
    have := upHdrAt_det hhdr1 ⟨R2', hm2'⟩; subst this; rw [← ht1, ht2]
  induction u1 generalizing u2 p with
  | zero =>
    have hp : p = 1#64 := h1; subst hp
    cases u2 with
    | zero => rfl
    | _ => exact absurd h2.1 (by decide)
  | succ a1 iha =>
    rcases h1 with ⟨ap1, hc, ha1⟩
    obtain ⟨_, _, _, _, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
    cases u2 with
    | zero => rw [h2] at hc; exact absurd hc.2.1 (by decide)
    | succ a2 =>
      rcases h2 with ⟨_, hdr2, ap2, R2, _, _, hm2, ha2⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have ea : ap1 = ap2 := upCell64_det (by simpa using hobjs1 0 (by simp))
        (by sep_pick hm2')
      subst ea; rw [iha ha1 ha2]
    | max _ _ | imax _ _ =>
      rcases h2 with ⟨_, hdr2, _, _, R2, ht2, _, hm2, _⟩
      have ht := hTagEq hc ht2 (by simpa only [sep_assoc] using hm2); simp at ht
    | param _ | mvar _ =>
      rcases h2 with ⟨_, hdr2, _, R2, ht2, _, hm2, _⟩
      have ht := hTagEq hc ht2 (by simpa only [sep_assoc] using hm2); simp at ht
  | max a1 b1 iha ihb =>
    rcases h1 with ⟨ap1, bp1, hc, ha1, hb1⟩
    obtain ⟨_, _, _, _, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
    cases u2 with
    | zero => rw [h2] at hc; exact absurd hc.2.1 (by decide)
    | max a2 b2 =>
      rcases h2 with ⟨_, hdr2, ap2, bp2, R2, _, _, hm2, ha2, hb2⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have ea : ap1 = ap2 := upCell64_det (by simpa using hobjs1 0 (by simp))
        (by sep_pick hm2')
      have eb : bp1 = bp2 := upCell64_det
        (by have h := hobjs1 1 (by simp); rwa [BitVec.add_assoc] at h)
        (by sep_pick hm2')
      subst ea; subst eb; rw [iha ha1 ha2, ihb hb1 hb2]
    | succ _ | param _ | mvar _ =>
      rcases h2 with ⟨_, hdr2, _, R2, ht2, _, hm2, _⟩
      have ht := hTagEq hc ht2 (by simpa only [sep_assoc] using hm2); simp at ht
    | imax _ _ =>
      rcases h2 with ⟨_, hdr2, _, _, R2, ht2, _, hm2, _⟩
      have ht := hTagEq hc ht2 (by simpa only [sep_assoc] using hm2); simp at ht
  | imax a1 b1 iha ihb =>
    rcases h1 with ⟨ap1, bp1, hc, ha1, hb1⟩
    obtain ⟨_, _, _, _, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
    cases u2 with
    | zero => rw [h2] at hc; exact absurd hc.2.1 (by decide)
    | imax a2 b2 =>
      rcases h2 with ⟨_, hdr2, ap2, bp2, R2, _, _, hm2, ha2, hb2⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have ea : ap1 = ap2 := upCell64_det (by simpa using hobjs1 0 (by simp))
        (by sep_pick hm2')
      have eb : bp1 = bp2 := upCell64_det
        (by have h := hobjs1 1 (by simp); rwa [BitVec.add_assoc] at h)
        (by sep_pick hm2')
      subst ea; subst eb; rw [iha ha1 ha2, ihb hb1 hb2]
    | succ _ | param _ | mvar _ =>
      rcases h2 with ⟨_, hdr2, _, R2, ht2, _, hm2, _⟩
      have ht := hTagEq hc ht2 (by simpa only [sep_assoc] using hm2); simp at ht
    | max _ _ =>
      rcases h2 with ⟨_, hdr2, _, _, R2, ht2, _, hm2, _⟩
      have ht := hTagEq hc ht2 (by simpa only [sep_assoc] using hm2); simp at ht
  | param nm1 =>
    rcases h1 with ⟨np1, hc, hnm1⟩
    obtain ⟨_, _, _, _, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
    cases u2 with
    | zero => rw [h2] at hc; exact absurd hc.2.1 (by decide)
    | param nm2 =>
      rcases h2 with ⟨_, hdr2, np2, R2, _, _, hm2, hnm2⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have en : np1 = np2 := upCell64_det (by simpa using hobjs1 0 (by simp))
        (by sep_pick hm2')
      subst en; rw [liveNameIn_eq_of_lkNameMemAt hinv hmR hnat hnm1 hnm2]
    | succ _ | mvar _ =>
      rcases h2 with ⟨_, hdr2, _, R2, ht2, _, hm2, _⟩
      have ht := hTagEq hc ht2 (by simpa only [sep_assoc] using hm2); simp at ht
    | max _ _ | imax _ _ =>
      rcases h2 with ⟨_, hdr2, _, _, R2, ht2, _, hm2, _⟩
      have ht := hTagEq hc ht2 (by simpa only [sep_assoc] using hm2); simp at ht
  | mvar nm1 =>
    rcases h1 with ⟨np1, hc, hnm1⟩
    obtain ⟨_, _, _, _, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
    cases u2 with
    | zero => rw [h2] at hc; exact absurd hc.2.1 (by decide)
    | mvar nm2 =>
      rcases h2 with ⟨_, hdr2, np2, R2, _, _, hm2, hnm2⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have en : np1 = np2 := upCell64_det (by simpa using hobjs1 0 (by simp))
        (by sep_pick hm2')
      subst en; rw [liveNameIn_eq_of_lkNameMemAt hinv hmR hnat hnm1 hnm2]
    | succ _ | param _ =>
      rcases h2 with ⟨_, hdr2, _, R2, ht2, _, hm2, _⟩
      have ht := hTagEq hc ht2 (by simpa only [sep_assoc] using hm2); simp at ht
    | max _ _ | imax _ _ =>
      rcases h2 with ⟨_, hdr2, _, _, R2, ht2, _, hm2, _⟩
      have ht := hTagEq hc ht2 (by simpa only [sep_assoc] using hm2); simp at ht

theorem liveListLevelIn_eq_of_lkListMemAt {rt : BitVec 64} {H : LkHeapMap}
    {NatAt : BitVec 64 → Nat → Prop} {m mR : Mem 64} {F : Mem 64 → Prop}
    {p : BitVec 64} {us1 us2 : List LkLevel}
    (hinv : LkLiveHeapInv rt H m) (hmR : (F ⋆ Eq mR) m) (hnat : LkNatPairCompat NatAt mR)
    (h1 : LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us1 p)
    (h2 : lkListMemAt (fun q u => lkLevelMemAt NatAt mR u q) mR us2 p) : us1 = us2 := by
  have hlift : ∀ {P : Mem 64 → Prop}, (∃ R, (P ⋆ R) mR) → ∃ R', (P ⋆ R') m := by
    intro P ⟨R, hPR⟩
    obtain ⟨mF, _, hu, hd, _, rfl⟩ := sep_iff.mp hmR
    obtain ⟨mP, mR0, huP, hdP, hP, _⟩ := sep_iff.mp hPR
    have t : (Eq mF ⋆ (P ⋆ Eq mR0)) m :=
      sep_iff.mpr ⟨mF, mR, hu, hd, rfl, sep_iff.mpr ⟨mP, mR0, huP, hdP, hP, rfl⟩⟩
    rw [← sep_assoc, sep_comm (Eq mF) P, sep_assoc] at t; exact ⟨_, t⟩
  induction us1 generalizing us2 p with
  | nil =>
    have hp : p = 1#64 := h1; subst hp
    cases us2 with
    | nil => rfl
    | cons _ _ => exact absurd h2.1 (by decide)
  | cons u us ih =>
    rcases h1 with ⟨hp1, tp1, hc, hu1, hus1⟩
    obtain ⟨_, _, _, _, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
    cases us2 with
    | nil => rw [h2] at hc; exact absurd hc.2.1 (by decide)
    | cons v vs =>
      rcases h2 with ⟨_, hdr2, hp2, tp2, R2, _, hm2, hv2, hvs2⟩
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have eh : hp1 = hp2 := upCell64_det (by simpa using hobjs1 0 (by simp))
        (by sep_pick hm2')
      have et : tp1 = tp2 := upCell64_det
        (by have h := hobjs1 1 (by simp); rwa [BitVec.add_assoc] at h)
        (by sep_pick hm2')
      subst eh; subst et
      rw [liveLevelIn_eq_of_lkLevelMemAt hinv hmR hnat hu1 hv2, ih hus1 hvs2]

private theorem lkBinderInfo_toU8_inj {a b : LkBinderInfo} (h : a.toU8 = b.toU8) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem liveCtor_extract_u8 {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {d : BitVec 64} {b : UInt8}
    (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs (scalarToBytes i64 d ++ [b])) :
    ∃ R, (cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8 + 8)) b.toBitVec ⋆ R) m := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hpers, _⟩⟩
  · obtain ⟨F, hobj⟩ := lkLiveHeapInv_obj_sep hinv ho
    have hwO : o.pay.Wf o.hdr o.cap := by
      rcases hinv with ⟨_, hsep⟩
      obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
      exact (hwf p o ho).2.2.2.2.2.1
    dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj hwO
    dsimp only [LkObjPayload.atPtr] at hobj
    have hfit : (scalarToBytes i64 d).length + [b].length ≤ 2 ^ 64 := by
      have h4 := hwO.2.2.2.1; have h5 := hwO.2.2.2.2
      simp only [List.length_append] at h4; omega
    rw [show bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) (scalarToBytes i64 d ++ [b]) =
        (bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) (scalarToBytes i64 d) ⋆
         bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) +
           BitVec.ofNat 64 (scalarToBytes i64 d).length) [b]) from
      eq_append_At _ _ _ hfit, scalarToBytes_length i64 d, show i64.bytes = 8 from rfl] at hobj
    have hcell : bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) + BitVec.ofNat 64 8) [b] =
        cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8 + 8)) b.toBitVec := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hb : ∀ x : BitVec 8, scalarToBytes i8 x = [UInt8.ofBitVec x] := by decide
      have h1 : scalarToBytes i8 b.toBitVec = [b] := by simpa using hb b.toBitVec
      show bytes _ [b] = bytes _ (scalarToBytes i8 b.toBitVec)
      rw [h1]
    rw [hcell] at hobj
    sep_pick hobj
  · cases hpers

/-- Determinism linking `LiveExprIn H p e1` (in `m`) to `lkExprMemAt NatAt IntAt mR e2 p`
(used by `lkExprEqvSpec` inside `lkLeanCheckEqTypeSpec`) whenever `lkExprNoLitMDataProj e2`
holds. -/
theorem liveExprIn_eq_of_lkExprMemAt_simple {rt : BitVec 64} {H : LkHeapMap}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop}
    {m mR : Mem 64} {F : Mem 64 → Prop} {p : BitVec 64} {e1 e2 : LkExpr}
    (hinv : LkLiveHeapInv rt H m) (hmR : (F ⋆ Eq mR) m) (hnat : LkNatPairCompat NatAt mR)
    (h1 : LiveExprIn H p e1) (h2 : lkExprMemAt NatAt IntAt mR e2 p)
    (hno : lkExprNoLitMDataProj e2) : e1 = e2 := by
  have hlift : ∀ {P : Mem 64 → Prop}, (∃ R, (P ⋆ R) mR) → ∃ R', (P ⋆ R') m := by
    intro P ⟨R, hPR⟩
    obtain ⟨mF, _, hu, hd, _, rfl⟩ := sep_iff.mp hmR
    obtain ⟨mP, mR0, huP, hdP, hP, _⟩ := sep_iff.mp hPR
    have t : (Eq mF ⋆ (P ⋆ Eq mR0)) m :=
      sep_iff.mpr ⟨mF, mR, hu, hd, rfl, sep_iff.mpr ⟨mP, mR0, huP, hdP, hP, rfl⟩⟩
    rw [← sep_assoc, sep_comm (Eq mF) P, sep_assoc] at t; exact ⟨_, t⟩
  have hTagOf1 : ∀ {e : LkExpr} {q : BitVec 64}, LiveExprIn H q e →
      ∃ hdr : LeanObjHdr, hdr.tag.toNat = (lkExprTag e).toNat ∧ UpHdrAt m q hdr := by
    intro e q he
    cases e with
    | bvar _ =>
      rcases he with ⟨_, hc, _, _⟩
      obtain ⟨hdr, ht, _, hh, _⟩ := liveCtor_extract_hdr_objs hinv hc; exact ⟨hdr, ht, hh⟩
    | fvar _ | mvar _ | lit _ =>
      rcases he with ⟨_, hc, _⟩
      obtain ⟨hdr, ht, _, hh, _⟩ := liveCtor_extract_hdr_objs hinv hc; exact ⟨hdr, ht, hh⟩
    | sort _ =>
      rcases he with ⟨_, hc, _, _⟩
      obtain ⟨hdr, ht, _, hh, _⟩ := liveCtor_extract_hdr_objs hinv hc; exact ⟨hdr, ht, hh⟩
    | const _ _ =>
      rcases he with ⟨_, _, hc, _, _, _⟩
      obtain ⟨hdr, ht, _, hh, _⟩ := liveCtor_extract_hdr_objs hinv hc; exact ⟨hdr, ht, hh⟩
    | app _ _ | mdata _ _ =>
      rcases he with ⟨_, _, hc, _, _⟩
      obtain ⟨hdr, ht, _, hh, _⟩ := liveCtor_extract_hdr_objs hinv hc; exact ⟨hdr, ht, hh⟩
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _, _, _⟩
      obtain ⟨hdr, ht, _, hh, _⟩ := liveCtor_extract_hdr_objs hinv hc; exact ⟨hdr, ht, hh⟩
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _, _, _, _⟩
      obtain ⟨hdr, ht, _, hh, _⟩ := liveCtor_extract_hdr_objs hinv hc; exact ⟨hdr, ht, hh⟩
  have hTagContra : ∀ {e : LkExpr} {q : BitVec 64} {t2 : BitVec 8} {hdr2 : LeanObjHdr}
      {R2 : Mem 64 → Prop}, LiveExprIn H q e → hdr2.tag = t2 →
      (LeanObjHdr.bytesRep.atPtr q hdr2 ⋆ R2) mR → (lkExprTag e).toNat = t2.toNat := by
    intro e q t2 hdr2 R2 he ht2 hm2
    obtain ⟨hdr1, ht1, hh1⟩ := hTagOf1 he
    obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
    have := upHdrAt_det hh1 ⟨R2', hm2'⟩; subst this; rw [← ht1, ht2]
  have hu8Det : ∀ {q : BitVec 64} {b1 b2 : BitVec 8} {R1 R2 : Mem 64 → Prop},
      (cell (t := i8) q b1 ⋆ R1) m → (cell (t := i8) q b2 ⋆ R2) m → b1 = b2 := by
    intro q b1 b2 R1 R2 ha hb
    have l1 := loadVal_cell (t := i8) (by decide) ha
    have l2 := loadVal_cell (t := i8) (by decide) hb
    rw [l1] at l2; exact Option.some.inj l2
  induction e2 generalizing e1 p with
  | bvar i2 =>
    rcases h2 with ⟨_, _, hdr2, ip2, R2, ht2, _, hm2, _, _, hub2⟩
    have hteq := hTagContra h1 ht2 (by simpa only [sep_assoc] using hm2)
    cases e1 with
    | bvar i1 =>
      rcases h1 with ⟨ip1, hc, hn1, hlt1⟩
      obtain ⟨_, _, _, _, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have eip : ip1 = ip2 := upCell64_det (by simpa using hobjs1 0 (by simp))
        (by sep_pick hm2')
      subst eip
      rcases hn1 with (⟨_, rfl⟩ | ⟨hgt, _⟩) | ⟨hgt, _⟩
      · have hle : i1 ≤ lkMaxSmallNat := by
          unfold lkExprMaxBvr at hlt1; unfold lkMaxSmallNat; omega
        have hbox : (lkUnbox (lkBox (BitVec.ofNat 64 i1))).toNat = i1 := by
          unfold lkMaxSmallNat at hle; unfold lkUnbox lkBox
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i1 < 2 ^ 64),
            show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq,
            Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : i1 * 2 ^ 1 < 2 ^ 64),
            show i1 * 2 ^ 1 = i1 <<< 1 by rw [Nat.shiftLeft_eq],
            ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2 ^ 1), Nat.shiftLeft_eq]
          omega
        rw [hbox] at hub2; exact congrArg LkExpr.bvar hub2
      · unfold lkExprMaxBvr at hlt1; unfold lkMaxSmallNat at hgt; omega
      · unfold lkExprMaxBvr at hlt1; unfold lkMaxSmallNat at hgt; omega
    | _ => simp [lkExprTag] at hteq
  | fvar n2 =>
    rcases h2 with ⟨_, hdr2, np2, R2, ht2, _, hm2, hn2⟩
    have hteq := hTagContra h1 ht2 (by simpa only [sep_assoc] using hm2)
    cases e1 with
    | fvar n1 =>
      rcases h1 with ⟨np1, hc, hn1⟩
      obtain ⟨_, _, _, _, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have en : np1 = np2 := upCell64_det (by simpa using hobjs1 0 (by simp))
        (by sep_pick hm2')
      subst en; rw [liveNameIn_eq_of_lkNameMemAt hinv hmR hnat hn1 hn2]
    | _ => simp [lkExprTag] at hteq
  | mvar n2 =>
    rcases h2 with ⟨_, hdr2, np2, R2, ht2, _, hm2, hn2⟩
    have hteq := hTagContra h1 ht2 (by simpa only [sep_assoc] using hm2)
    cases e1 with
    | mvar n1 =>
      rcases h1 with ⟨np1, hc, hn1⟩
      obtain ⟨_, _, _, _, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have en : np1 = np2 := upCell64_det (by simpa using hobjs1 0 (by simp))
        (by sep_pick hm2')
      subst en; rw [liveNameIn_eq_of_lkNameMemAt hinv hmR hnat hn1 hn2]
    | _ => simp [lkExprTag] at hteq
  | sort u2 =>
    rcases h2 with ⟨_, hdr2, up2, R2, ht2, _, hm2, hu2⟩
    have hteq := hTagContra h1 ht2 (by simpa only [sep_assoc] using hm2)
    cases e1 with
    | sort u1 =>
      rcases h1 with ⟨up1, hc, hu1, _⟩
      obtain ⟨_, _, _, _, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have eu : up1 = up2 := upCell64_det (by simpa using hobjs1 0 (by simp))
        (by sep_pick hm2')
      subst eu; rw [liveLevelIn_eq_of_lkLevelMemAt hinv hmR hnat hu1 hu2]
    | _ => simp [lkExprTag] at hteq
  | const nm2 us2 =>
    rcases h2 with ⟨_, hdr2, np2, usp2, R2, ht2, _, hm2, hnm2, hus2⟩
    have hteq := hTagContra h1 ht2 (by simpa only [sep_assoc] using hm2)
    cases e1 with
    | const nm1 us1 =>
      rcases h1 with ⟨np1, usp1, hc, hnm1, hus1, _⟩
      obtain ⟨_, _, _, _, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have en : np1 = np2 := upCell64_det (by simpa using hobjs1 0 (by simp))
        (by sep_pick hm2')
      have eu : usp1 = usp2 := upCell64_det
        (by have h := hobjs1 1 (by simp); rwa [BitVec.add_assoc] at h)
        (by sep_pick hm2')
      subst en; subst eu
      rw [liveNameIn_eq_of_lkNameMemAt hinv hmR hnat hnm1 hnm2,
        liveListLevelIn_eq_of_lkListMemAt hinv hmR hnat hus1 hus2]
    | _ => simp [lkExprTag] at hteq
  | app f2 a2 ihf iha =>
    rcases h2 with ⟨_, hdr2, fp2, ap2, R2, ht2, _, hm2, hf2, ha2⟩
    have hteq := hTagContra h1 ht2 (by simpa only [sep_assoc] using hm2)
    cases e1 with
    | app f1 a1 =>
      rcases h1 with ⟨fp1, ap1, hc, hf1, ha1⟩
      obtain ⟨_, _, _, _, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have ef : fp1 = fp2 := upCell64_det (by simpa using hobjs1 0 (by simp))
        (by sep_pick hm2')
      have ea : ap1 = ap2 := upCell64_det
        (by have h := hobjs1 1 (by simp); rwa [BitVec.add_assoc] at h)
        (by sep_pick hm2')
      subst ef; subst ea; rw [ihf hf1 hf2 hno.1, iha ha1 ha2 hno.2]
    | _ => simp [lkExprTag] at hteq
  | lam nm2 ty2 body2 bi2 iht ihb =>
    rcases h2 with ⟨_, hdr2, np2, tp2, bp2, R2, ht2, _, hm2, hnm2, hty2, hbd2⟩
    have hteq := hTagContra h1 ht2 (by simpa only [sep_assoc] using hm2)
    cases e1 with
    | lam nm1 ty1 body1 bi1 =>
      rcases h1 with ⟨np1, tp1, bp1, hc, hnm1, hty1, hbd1⟩
      obtain ⟨_, _, _, _, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have en : np1 = np2 := upCell64_det (by simpa using hobjs1 0 (by simp))
        (by sep_pick hm2')
      have et : tp1 = tp2 := upCell64_det
        (by have h := hobjs1 1 (by simp); rwa [BitVec.add_assoc] at h)
        (by sep_pick hm2')
      have eb : bp1 = bp2 := upCell64_det
        (by have h := hobjs1 2 (by simp); rwa [BitVec.add_assoc] at h)
        (by sep_pick hm2')
      obtain ⟨Ru1, hru1⟩ := liveCtor_extract_u8 hinv hc
      have hbi : bi1.toU8 = bi2.toU8 := by
        have hbi1 : (cell (t := i8) (p + 40#64) bi1.toU8 ⋆ Ru1) m := by
          have hbEq : (bi1.toU8.toNat.toUInt8).toBitVec = bi1.toU8 := by
            cases bi1 <;> decide
          simpa [hbEq] using hru1
        obtain ⟨Rbi2, hbi2⟩ : ∃ R, (cell (t := i8) (p + 40#64) bi2.toU8 ⋆ R) m := by sep_pick hm2'
        exact hu8Det hbi1 hbi2
      subst en; subst et; subst eb
      rw [liveNameIn_eq_of_lkNameMemAt hinv hmR hnat hnm1 hnm2,
        iht hty1 hty2 hno.1, ihb hbd1 hbd2 hno.2, lkBinderInfo_toU8_inj hbi]
    | _ => simp [lkExprTag] at hteq
  | forallE nm2 ty2 body2 bi2 iht ihb =>
    rcases h2 with ⟨_, hdr2, np2, tp2, bp2, R2, ht2, _, hm2, hnm2, hty2, hbd2⟩
    have hteq := hTagContra h1 ht2 (by simpa only [sep_assoc] using hm2)
    cases e1 with
    | forallE nm1 ty1 body1 bi1 =>
      rcases h1 with ⟨np1, tp1, bp1, hc, hnm1, hty1, hbd1⟩
      obtain ⟨_, _, _, _, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have en : np1 = np2 := upCell64_det (by simpa using hobjs1 0 (by simp))
        (by sep_pick hm2')
      have et : tp1 = tp2 := upCell64_det
        (by have h := hobjs1 1 (by simp); rwa [BitVec.add_assoc] at h)
        (by sep_pick hm2')
      have eb : bp1 = bp2 := upCell64_det
        (by have h := hobjs1 2 (by simp); rwa [BitVec.add_assoc] at h)
        (by sep_pick hm2')
      obtain ⟨Ru1, hru1⟩ := liveCtor_extract_u8 hinv hc
      have hbi : bi1.toU8 = bi2.toU8 := by
        have hbi1 : (cell (t := i8) (p + 40#64) bi1.toU8 ⋆ Ru1) m := by
          have hbEq : (bi1.toU8.toNat.toUInt8).toBitVec = bi1.toU8 := by
            cases bi1 <;> decide
          simpa [hbEq] using hru1
        obtain ⟨Rbi2, hbi2⟩ : ∃ R, (cell (t := i8) (p + 40#64) bi2.toU8 ⋆ R) m := by sep_pick hm2'
        exact hu8Det hbi1 hbi2
      subst en; subst et; subst eb
      rw [liveNameIn_eq_of_lkNameMemAt hinv hmR hnat hnm1 hnm2,
        iht hty1 hty2 hno.1, ihb hbd1 hbd2 hno.2, lkBinderInfo_toU8_inj hbi]
    | _ => simp [lkExprTag] at hteq
  | letE nm2 ty2 val2 body2 nd2 iht ihv ihb =>
    rcases h2 with ⟨_, hdr2, np2, tp2, vp2, bp2, R2, ht2, _, hm2, hnm2, hty2, hval2, hbd2⟩
    have hteq := hTagContra h1 ht2 (by simpa only [sep_assoc] using hm2)
    cases e1 with
    | letE nm1 ty1 val1 body1 nd1 =>
      rcases h1 with ⟨np1, tp1, vp1, bp1, hc, hnm1, hty1, hval1, hbd1⟩
      obtain ⟨_, _, _, _, hobjs1⟩ := liveCtor_extract_hdr_objs hinv hc
      obtain ⟨R2', hm2'⟩ := hlift ⟨R2, hm2⟩
      have en : np1 = np2 := upCell64_det (by simpa using hobjs1 0 (by simp))
        (by sep_pick hm2')
      have et : tp1 = tp2 := upCell64_det
        (by have h := hobjs1 1 (by simp); rwa [BitVec.add_assoc] at h)
        (by sep_pick hm2')
      have ev : vp1 = vp2 := upCell64_det
        (by have h := hobjs1 2 (by simp); rwa [BitVec.add_assoc] at h)
        (by sep_pick hm2')
      have eb : bp1 = bp2 := upCell64_det
        (by have h := hobjs1 3 (by simp); rwa [BitVec.add_assoc] at h)
        (by sep_pick hm2')
      obtain ⟨Ru1, hru1⟩ := liveCtor_extract_u8 hinv hc
      have hndEq : (if nd1 then 1#8 else 0#8) = (if nd2 then 1#8 else 0#8) := by
        have hnd1 : (cell (t := i8) (p + 48#64) (if nd1 then 1#8 else 0#8) ⋆ Ru1) m := by
          cases nd1 <;> simpa using hru1
        obtain ⟨Rnd2, hnd2⟩ : ∃ R,
            (cell (t := i8) (p + 48#64) (if nd2 then 1#8 else 0#8) ⋆ R) m := by
          sep_pick hm2'
        exact hu8Det hnd1 hnd2
      have hnd : nd1 = nd2 := by cases nd1 <;> cases nd2 <;> first | rfl | cases hndEq
      subst en; subst et; subst ev; subst eb
      rw [liveNameIn_eq_of_lkNameMemAt hinv hmR hnat hnm1 hnm2,
        iht hty1 hty2 hno.1, ihv hval1 hval2 hno.2.1, ihb hbd1 hbd2 hno.2.2, hnd]
    | _ => simp [lkExprTag] at hteq
  | lit _ | mdata _ _ | proj _ _ _ => exact False.elim hno

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 liveStrIn_to_lkStringMemAt
#assert_std3 liveNatIn_eq_of_upNatAt
#assert_std3 liveCtor_extract_hdr_objs
#assert_std3 liveNameIn_eq_of_upNameAt
#assert_std3 liveLpsIn_eq_of_lkUpNameListAt
#assert_std3 lkExprNoLitMDataProj
#assert_std3 lkExpr_eqv_noLitMDataProj
#assert_std3 lkExpr_eqv_symm_noLit
#assert_std3 liveNatIn_eq_of_lkNatMem
#assert_std3 liveNameIn_eq_of_lkNameMemAt
#assert_std3 liveLevelIn_eq_of_lkLevelMemAt
#assert_std3 liveListLevelIn_eq_of_lkListMemAt
#assert_std3 liveExprIn_eq_of_lkExprMemAt_simple

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
