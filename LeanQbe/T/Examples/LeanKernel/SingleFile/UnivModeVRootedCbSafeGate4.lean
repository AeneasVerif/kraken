/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeCb
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Rooted NativeBin Gate 4 & Runner Safety (`SingleFile/UnivModeVRootedCbSafeGate4`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, `0` open hypothesis structures)
non-vacuous spatial NativeBin table invariant + rooted Gate 4 + non-vacuous `lk_sf_nb_run_bin`:

1. **`SfNativeBinTrigsMem` & `SfNativeBinTableMem`:**
   concrete spatial `Mem 64 → Prop` invariant owning all `bins.length` 40-byte table entries at
   `tbl` AND all trigger-name UTF-8 byte slices directly via `⋆` (fixing MR 68's `∀ m`
   `SfNativeBinTableRo` vacuity where right-biased `roLoadMem ro.mem m = ro.mem.union m` made
   `∀ m, (P ⋆ R) (roLoadMem ro.mem m)` uninhabitable for `bins ≠ []`!).
2. **`rb_sep_to_roLoadMem`:**
   unconditional bridge `(P ⋆ Q) m → ∃ R, (P ⋆ R) (roLoadMem roMem m)`.
3. **`lkSfNbRecognizeTrigger_decode_rooted_total_safe`:**
   direct rooted Gate 4 (`lkSfNbRecognizeTriggerRealSpec ro`) over `lkDecodeModel.inv` +
   `SfNativeBinTableMem`, tracking `HeapReach st.1 S` from `e` onto ALL THREE extracted trigger
   handles `(b0N, b1N, proofE)`!
4. **`lkSfNbRunBin_decode_mem_total_safe`:**
   non-vacuous `lk_sf_nb_run_bin` total safety over `lkDecodeModel.inv` + framed
   `cell64 (tbl + idx * 40#64 + 16#64) fnPtr` (`0` uninhabitable `∀ m'` hypothesis!).
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.LinkRec
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Expr Core.ProofsTwoZone
open Accel.Hook.Spec Accel.Hook.ProofGateSpec Accel.Hook.ProofsBase
open Accel.Hook.ProofGateCoreProofs
open Kernel Wp Wp2 NatBytes FullWpBadHdr
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivCanonAxiomsWpBase
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase
open UnivModeVTotalSafeBase UnivModeVTotalSafeRo UnivModeVTotalSafeGates UnivModeVTotalSafeCb
open UnivModeVRootedCbSafeBase
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVRootedCbSafeGate4 leaked arch imports: {arch.toList}"

public section

/-! ## 1. Non-Vacuous Spatial NativeBin Table Invariant (`SfNativeBinTableMem`) -/

/-- Spatial byte ownership for all NativeBin trigger-name strings paired with table entries. -/
@[expose] def SfNativeBinTrigsMem : List (NativeBinEntryVal × List UInt8) → Mem 64 → Prop
  | [] => emp
  | (e, bs) :: rest => bytes e.trigPtr bs ⋆ SfNativeBinTrigsMem rest

/-- Spatial splitting of `SfNativeBinTrigsMem` at index `i`. -/
theorem sfNativeBinTrigsMem_split :
    ∀ (es : List (NativeBinEntryVal × List UInt8)) (i : Nat) (hi : i < es.length),
      SfNativeBinTrigsMem es =
        (SfNativeBinTrigsMem (es.take i) ⋆
         bytes (es[i]'hi).1.trigPtr (es[i]'hi).2 ⋆
         SfNativeBinTrigsMem (es.drop (i + 1)))
  | [], _, hi => nomatch hi
  | (_, _) :: _, 0, _ => by
    simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, SfNativeBinTrigsMem,
      List.getElem_cons_zero, emp_sep]
  | (_, _) :: rest, i + 1, hi => by
    have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
    have ih := sfNativeBinTrigsMem_split rest i hi'
    simp only [List.take_succ_cons, List.drop_succ_cons, SfNativeBinTrigsMem,
      List.getElem_cons_succ]
    rw [ih]; ac_rfl

/-- **Non-Vacuous Spatial NativeBin Table Invariant (`SfNativeBinTableMem`):**
owns the `bins.length` 40-byte `NativeBinEntryVal` table entries at `tbl` together with every
entry's trigger-name UTF-8 bytes in separated memory (`⋆`). -/
@[expose] def SfNativeBinTableMem (ro : RoState) (bins : List VerifiedNativeBin)
    (tbl : BitVec 64) (m : Mem 64) : Prop :=
  bins.length ≤ 1024 ∧
  ∃ (entries : List (NativeBinEntryVal × List UInt8)),
    entries.length = bins.length ∧
    (∀ i (hi : i < bins.length) (hiE : i < entries.length),
      let bin := bins[i]'hi
      let p := entries[i]'hiE
      ro.codeAddr bin.fn = some p.1.fnPtr ∧
      p.1.maxWork = BitVec.ofNat 64 bin.maxWorkCap ∧
      p.1.outLen = 0#64 ∧
      p.2.length = p.1.trigLen.toNat ∧ p.1.trigLen.toNat < 2 ^ 64) ∧
    (lkSfNativeBinTableMem tbl (entries.map Prod.fst) ⋆ SfNativeBinTrigsMem entries) m

/-- Any separated predicate owned in mutable memory `m` also holds in `roLoadMem roMem m`
(since `roLoadMem roMem m = roMem.union m` is right-biased!). -/
theorem rb_sep_to_roLoadMem {P Q : Mem 64 → Prop} {roMem m : Mem 64}
    (h : (P ⋆ Q) m) : ∃ R, (P ⋆ R) (roLoadMem roMem m) := by
  obtain ⟨m1, m2, hu, hd, hp, _⟩ := sep_iff.mp h
  let mR : Mem 64 := (roMem.filter fun k _ => !m1.contains k).union m2
  have hfltNone : ∀ k, k ∈ m1 →
      (roMem.filter fun k _ => !m1.contains k)[k]? = none := by
    intro k hk1
    rw [ExtHashMap.getElem?_filter]
    simp [ExtHashMap.getKey_eq, ExtHashMap.contains_iff_mem.mpr hk1]
  have hfltEq : ∀ k, k ∉ m1 →
      (roMem.filter fun k _ => !m1.contains k)[k]? = roMem[k]? := by
    intro k hk1
    have hnc : m1.contains k = false := by
      cases hc : m1.contains k
      · rfl
      · exact absurd (ExtHashMap.contains_iff_mem.mp hc) hk1
    rw [ExtHashMap.getElem?_filter]
    simp [ExtHashMap.getKey_eq, hnc]
    cases roMem[k]? <;> rfl
  have hdisj : m1.inter mR = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk1 : k ∈ m1
    · have hk2 : k ∉ m2 := fun h2 => by
        have hm : k ∈ m1.inter m2 := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk1, h2⟩
        rw [hd] at hm; exact ExtHashMap.not_mem_empty hm
      have hkrNone : mR[k]? = none := by
        dsimp only [mR]
        rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.getElem?_eq_none hk2,
          hfltNone k hk1]; rfl
      have hkr : k ∉ mR := fun hmem => by
        rw [ExtHashMap.getElem?_eq_some_getElem hmem] at hkrNone; cases hkrNone
      rw [ite_eq_right hkr]
    · rw [ExtHashMap.getElem?_eq_none hk1]; split <;> rfl
  have hunion : roLoadMem roMem m = m1.union mR := by
    apply ExtHashMap.ext_getElem?; intro k
    rw [roLoadMem, ← hu, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    dsimp only [mR]
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    by_cases hk1 : k ∈ m1
    · have hk2 : k ∉ m2 := fun h2 => by
        have hm : k ∈ m1.inter m2 := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk1, h2⟩
        rw [hd] at hm; exact ExtHashMap.not_mem_empty hm
      rw [ExtHashMap.getElem?_eq_none hk2, ExtHashMap.getElem?_eq_some_getElem hk1, hfltNone k hk1]
      cases roMem[k]? <;> rfl
    · rw [ExtHashMap.getElem?_eq_none hk1, hfltEq k hk1]
      cases m2[k]? <;> cases roMem[k]? <;> rfl
  exact ⟨Eq mR, sep_iff.mpr ⟨m1, mR, hunion.symm, hdisj, hp, rfl⟩⟩

end

/-! ## 2. Private Helpers for Rooted Gate 4 & Non-Vacuous `lk_sf_nb_run_bin` -/

private theorem g4m_roCell64_det {m : Mem 64} {a v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop}
    (h1 : (cell64 a v1 ⋆ R1) m) (h2 : (cell64 a v2 ⋆ R2) m) : v1 = v2 := by
  have hl1 := loadVal_cell64 h1; have hl2 := loadVal_cell64 h2
  rw [hl1] at hl2; exact Option.some.inj hl2

private theorem g4m_ctor_ro_fields {H : LkHeapMap} {m_ro : Mem 64} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hRo : LkDecodeObjsRo H m_ro) (hct : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ hdr : BitVec 64, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = BitVec.ofNat 32 tag ∧
      RoCell64 m_ro p hdr ∧
      (∀ (a : BitVec 64), objs = [a] → RoCell64 m_ro (p + 8#64) a) ∧
      (∀ (a b : BitVec 64), objs = [a, b] →
        RoCell64 m_ro (p + 8#64) a ∧ RoCell64 m_ro (p + 16#64) b) := by
  obtain ⟨hdr, hne, hev, htag, _, hcH, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
  refine ⟨hdr, hne, hev, htag, hcH, ?_, ?_⟩
  · intro a heq; subst heq; rcases harr with ⟨Ra, hma⟩
    simp only [array64] at hma; exact ⟨_, by fperm hma⟩
  · intro a b heq; subst heq; rcases harr with ⟨Ra, hma⟩
    simp only [array64, BitVec.add_assoc] at hma
    have h16 : (8#64 : BitVec 64) + 8 = 16#64 := rfl
    rw [h16] at hma
    exact ⟨⟨_, by fperm hma⟩, ⟨_, by fperm hma⟩⟩

private theorem g4m_roExpr_isPtr {H : LkHeapMap} {mObj : Mem 64} {p : BitVec 64} {e : LkExpr}
    (hRo : LkDecodeObjsRo H mObj) (he : LiveExprIn H p e) :
    ∃ hdr : BitVec 64, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧
      (11#32 : BitVec 32).ult (hdrTag hdr) = false ∧ (hdrNumObjs hdr).toNat ≤ 4 ∧
      RoCell64 mObj p hdr ∧
      RoCell64 mObj (p + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)))
        (lkExprToRo e).data := by
  have hroE := lkDecodeObjsRo_roExpr hRo he
  have hnoLe : ∃ n : BitVec 32, n.toNat ≤ 4 ∧
      (11#32 : BitVec 32).ult (pgExprTag (lkExprToRo e)) = false ∧
      RoExprHdr mObj p (pgExprTag (lkExprToRo e)) n (lkExprToRo e).data := by
    cases e with
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
      rcases hroE with ⟨_, hh, _⟩
      exact ⟨1#32, by decide, by dsimp only [lkExprToRo, pgExprTag]; decide, hh⟩
    | const _ _ | app _ _ | mdata _ _ =>
      rcases hroE with ⟨_, _, hh, _⟩
      exact ⟨2#32, by decide, by dsimp only [lkExprToRo, pgExprTag]; decide, hh⟩
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases hroE with ⟨_, _, _, hh, _⟩
      exact ⟨3#32, by decide, by dsimp only [lkExprToRo, pgExprTag]; decide, hh⟩
    | letE _ _ _ _ _ =>
      rcases hroE with ⟨_, _, _, _, hh, _⟩
      exact ⟨4#32, by decide, by dsimp only [lkExprToRo, pgExprTag]; decide, hh⟩
  obtain ⟨numObjs, hnoB, htgB, hdr, hne, hev, htg, hno, hcH, hcD⟩ := hnoLe
  refine ⟨hdr, hne, hev, by rw [htg]; exact htgB, by rw [hno]; exact hnoB, hcH, ?_⟩
  rw [hno]; exact hcD

private theorem g4m_roExprIsGround_safe {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64}
    {e : LkExpr} {R : Mem 64 → Prop} {K : Post [i32]}
    (hRo : LkDecodeObjsRo H mObj) (he : LiveExprIn H p e) (hm : (Eq mObj ⋆ R) m)
    (hK : K (if exprDataIsGround (lkExprToRo e).data then 1#32 else 0#32, ()) m) :
    lkCps lkRoExprIsGroundSpec (p, ()) K m := by
  obtain ⟨hdr, hne, hev, htle, hno, hcH, hcD⟩ := g4m_roExpr_isPtr hRo he
  have hOffBnd : 8 ≤ (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))).toNat ∧
      (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))).toNat + 8 ≤ 2 ^ 64 := by
    have hsh :
        ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)).toNat = (hdrNumObjs hdr).toNat * 8 := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hsh, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hcD' : RoCell64 mObj (p + (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))))
      (lkExprToRo e).data := by rwa [← BitVec.add_assoc]
  obtain ⟨R2, hm2⟩ := lkDecodeRoCell64_sep_of_off hOffBnd.1 hOffBnd.2 hcH hcD'
  rw [← BitVec.add_assoc] at hm2
  have hLift := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hm2) hm
  exact Or.inr (Or.inr ⟨hdr, (lkExprToRo e).data, _, hne, hev, by framecalc using hLift, htle, hK⟩)

private theorem g4m_nb_extractNatLit_rooted {H : LkHeapMap} {S : BitVec 64 → Prop} {mObj m : Mem 64}
    {a outP old : BitVec 64} {e : LkExpr} {R : Mem 64 → Prop} {K : Post [i32]}
    (hRo : LkDecodeObjsRo H mObj) (hE : LiveExprIn H a e) (hRE : HeapReach H S a)
    (hm : (Eq mObj ⋆ cell64 outP old ⋆ R) m)
    (hFail : K (0#32, ()) m)
    (hOk : ∀ (nP : BitVec 64) (n : Nat) (m' : Mem 64),
      LiveNatIn H nP n → HeapReach H S nP →
      (Eq mObj ⋆ cell64 outP nP ⋆ R) m' → K (1#32, ()) m') :
    lkCps lkRoExtractNatLitSpec (a, outP, ()) K m := by
  cases e with
  | lit lv =>
    rcases hE with ⟨litP, hctE, hLitL⟩
    obtain ⟨eHdr, heNe, heEv, heTag, _, hcEH, harrE, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctE
    have hcEL : RoCell64 mObj (a + 8#64) litP := by
      rcases harrE with ⟨Ra, hma⟩; simp only [array64] at hma; exact ⟨_, by fperm hma⟩
    have hRLit : HeapReach H S litP := heapReach_of_ctor_field hRE hctE (by simp)
    cases lv with
    | strVal _ =>
      rcases hLitL with ⟨_, hctL, _⟩
      obtain ⟨lHdr, hlNe, hlEv, hlTag, _, hcLH, _, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctL
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mObj, eHdr, litP, lHdr,
        cell64 outP old ⋆ R, heNe, heEv, hlNe, hlEv, hcEH, hcEL, hcLH,
        by rw [heTag], by rw [hlTag]; decide, by fperm hm, hFail⟩))))))
    | natVal n =>
      rcases hLitL with ⟨nP, hctL, hNatL⟩
      obtain ⟨lHdr, hlNe, hlEv, hlTag, _, hcLH, harrL, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctL
      have hcLN : RoCell64 mObj (litP + 8#64) nP := by
        rcases harrL with ⟨Ra, hma⟩; simp only [array64] at hma; exact ⟨_, by fperm hma⟩
      have hRNp : HeapReach H S nP := heapReach_of_ctor_field hRLit hctL (by simp)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mObj, eHdr, litP, lHdr, nP, old,
        R, heNe, heEv, hlNe, hlEv, hcEH, hcEL, hcLH, hcLN, by rw [heTag], by rw [hlTag],
        by framecalc using hm, fun m' hm' => hOk nP n m' hNatL hRNp (by framecalc using hm')⟩))))))
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    obtain ⟨hdr, hne, hev, _, _, hcH, _⟩ := g4m_roExpr_isPtr hRo hE
    obtain ⟨_, _, hdr', _, _, ht', _, hcH', _⟩ := pgExpr_hdr_props (lkDecodeObjsRo_roExpr hRo hE)
    rcases hcH with ⟨Rh, hmh⟩; rcases hcH' with ⟨Rh', hmh'⟩
    have htagNe : hdrTag hdr ≠ 9#32 := by
      rw [g4m_roCell64_det hmh hmh', ht']; dsimp only [lkExprToRo, pgExprTag]; decide
    have hLift := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmh) (by fperm hm : (Eq mObj ⋆ _) m)
    exact Or.inr (Or.inl ⟨hdr, _, hne, hev, by framecalc using hLift, htagNe, hFail⟩)

private theorem g4m_findSegStart_le (bs : List UInt8) : ∀ n, findSegStartPure bs n ≤ n
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold findSegStartPure; split
    · exact Nat.le_refl _
    · exact Nat.le_trans (g4m_findSegStart_le bs k) (Nat.le_succ k)

private theorem g4m_bytes_slice {s : BitVec 64} {bs : List UInt8} {a l : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hle : a + l ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) (hm : (bytes s bs ⋆ R) m) :
    ∃ Rs, ((bs.drop a).take l).length = l ∧
      (bytes (s + BitVec.ofNat 64 a) ((bs.drop a).take l) ⋆ Rs) m := by
  have h1 : bs = bs.take a ++ bs.drop a := (List.take_append_drop a bs).symm
  have h2 : bs.drop a = (bs.drop a).take l ++ (bs.drop a).drop l :=
    (List.take_append_drop l (bs.drop a)).symm
  have hla : (bs.take a).length = a := List.length_take_of_le (by omega)
  have hll : ((bs.drop a).take l).length = l := by simp [List.length_take, List.length_drop]; omega
  rw [h1, bytes_append_split s (bs.take a) (bs.drop a) a hla (by rw [← h1]; exact hfit)] at hm
  rw [h2, bytes_append_split (s + BitVec.ofNat 64 a) ((bs.drop a).take l) ((bs.drop a).drop l) l
    hll (by rw [← h2, List.length_drop]; omega)] at hm
  exact ⟨_, hll, by framecalc using hm⟩

private theorem g4m_nb_roNameEqDotted_safe {ro : RoState} {mObj m : Mem 64}
    {nmPtr s len : BitVec 64} {rnm : RoNameVal} {bs : List UInt8} {R Rtr : Mem 64 → Prop}
    {K : Post [i32]}
    (hbsL : bs.length = len.toNat) (_hlenLt : len.toNat < 2 ^ 64)
    (hNm : RoName mObj nmPtr rnm) (hmObj : (Eq mObj ⋆ R) m)
    (hmRo : (bytes s bs ⋆ Rtr) (roLoadMem ro.mem m))
    (hK : ∀ eq : BitVec 32, (eq = 0#32 ∨ eq = 1#32) → K (eq, ()) m) :
    lkCps (lkSfNbRoNameEqDottedRealSpec ro) (nmPtr, s, len, ()) K m := by
  dsimp only [lkSfNbRoNameEqDottedRealSpec, lkSfNbRoNameEqDottedSpec, lkCps]
  by_cases h0 : s = 0#64 ∨ len = 0#64; · rw [ite_eq_left h0]; exact hK 0#32 (Or.inl rfl)
  rw [ite_eq_right h0]
  have hLift64 : ∀ {a v}, RoCell64 mObj a v → ∃ R', (cell64 a v ⋆ R') m := fun ⟨Rc, hmc⟩ =>
    ⟨Rc ⋆ R, by have h1 := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmc) hmObj; fperm h1⟩
  have hlp : ∀ (rem : Nat) (nmP pos : BitVec 64) (rn : RoNameVal),
      pos.toNat ≤ bs.length → RoName mObj nmP rn →
      lkSfNbRoNameEqLoopSpec lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
        (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro) s rem nmP pos m K := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _; exact hK 0#32 (Or.inl rfl)
    | succ r ih =>
      intro nmP pos rn hple hrn; dsimp only [lkSfNbRoNameEqLoopSpec, lkRoIsPtrSpec, lkCps]
      cases rn with
      | anon =>
        rw [hrn]; simp only [show ((1#64 : BitVec 64) != 0#64 && (1#64 &&& 1#64) == 0#64) = false
          by decide, Bool.false_eq_true, ↓reduceIte]; exact hK 0#32 (Or.inl rfl)
      | num pre _ _ =>
        rcases hrn with ⟨hdr, _, _, hne, hev, ht, hcH, _⟩
        rw [show (nmP != 0#64 && (nmP &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne, hev],
          ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
        obtain ⟨Rh, hmh⟩ := hLift64 hcH
        refine Or.inr (Or.inr ⟨hdr, Rh, hne, hev, hmh, ?_⟩); dsimp only
        rw [ht, ite_eq_left (by decide)]; exact hK 0#32 (Or.inl rfl)
      | str pre sBs _ =>
        rcases hrn with ⟨hdr, preP, strP, hne, hev, ht, hcH, hcPre, hcStr, _, hPreRo, hStrRo⟩
        rw [show (nmP != 0#64 && (nmP &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne, hev],
          ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
        obtain ⟨Rh, hmh⟩ := hLift64 hcH
        refine Or.inr (Or.inr ⟨hdr, Rh, hne, hev, hmh, ?_⟩); dsimp only
        rw [ht, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
        refine ⟨bs, Rtr, hple, by omega, hmRo, ?_⟩; dsimp only
        let segStart : BitVec 64 := BitVec.ofNat 64 (findSegStartPure bs pos.toNat)
        have hssLe : findSegStartPure bs pos.toNat ≤ pos.toNat := g4m_findSegStart_le bs pos.toNat
        have hssTn : segStart.toNat = findSegStartPure bs pos.toNat := by
          dsimp only [segStart]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        by_cases hsl0 : pos - segStart = 0#64
        · rw [ite_eq_left hsl0]; exact hK 0#32 (Or.inl rfl)
        rw [ite_eq_right hsl0]
        obtain ⟨Rst, hmst⟩ := hLift64 hcStr
        refine ⟨strP, Rst,
          by simpa [show nmP + 8#64 + 8#64 = nmP + 16#64 by bv_omega] using hmst, ?_⟩
        dsimp only [lkSfNbStrEqSliceRealSpec, lkSfNbStrEqSliceSpec, lkRoIsPtrSpec, lkCps]
        by_cases hmax : pos - segStart = 0xFFFFFFFFFFFFFFFF#64
        · rw [ite_eq_left hmax, ite_eq_left rfl]; exact hK 0#32 (Or.inl rfl)
        rw [ite_eq_right hmax]
        rcases hStrRo with ⟨sHdr, hsNe, hsEv, hsTag, hsLen, hsCellH, hsCellSz, hsBytes⟩
        rw [show (strP != 0#64 && (strP &&& 1#64) == 0#64) = true by
            simp [bne_iff_ne.mpr hsNe, hsEv], ite_eq_left rfl,
          ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
        obtain ⟨Rsh, hmsh⟩ := hLift64 hsCellH
        refine Or.inr (Or.inr ⟨sHdr, Rsh, hsNe, hsEv, hmsh, ?_⟩); dsimp only
        rw [hsTag, ite_eq_right (by decide : ¬ (249#32 : BitVec 32) ≠ 249#32)]
        obtain ⟨Rsz, hmsz⟩ := hLift64 hsCellSz
        refine ⟨BitVec.ofNat 64 sBs.length, Rsz, hmsz, ?_⟩
        have hCont : ∀ eq : BitVec 32, (eq = 0#32 ∨ eq = 1#32) →
            (if eq = 0#32 then K (0#32, ()) m
             else lkCps lkRoCtorGetSpec (nmP, 0#32, ()) (fun (pre', ()) m6 =>
               if segStart = 0#64 then K (if pre' = 1#64 then 1#32 else 0#32, ()) m6
               else if segStart - 1#64 = 0#64 then K (0#32, ()) m6
               else lkSfNbRoNameEqLoopSpec lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
                 (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro) s r pre'
                 (segStart - 1#64) m6 K) m) := by
          intro eq heq; rcases heq with rfl | rfl
          · rw [ite_eq_left rfl]; exact hK 0#32 (Or.inl rfl)
          · rw [ite_eq_right (by decide)]
            obtain ⟨Rpr, hmpr⟩ := hLift64 hcPre
            refine ⟨preP, Rpr, by simpa using hmpr, ?_⟩; dsimp only
            by_cases hss0 : segStart = 0#64
            · rw [ite_eq_left hss0]
              by_cases hp1 : preP = 1#64
              · rw [ite_eq_left hp1]; exact hK 1#32 (Or.inr rfl)
              · rw [ite_eq_right hp1]; exact hK 0#32 (Or.inl rfl)
            rw [ite_eq_right hss0]
            by_cases hp0 : segStart - 1#64 = 0#64
            · rw [ite_eq_left hp0]; exact hK 0#32 (Or.inl rfl)
            rw [ite_eq_right hp0]
            have hssPos : 0 < segStart.toNat :=
              Classical.byContradiction fun h0 => hss0 (BitVec.eq_of_toNat_eq (by simp; omega))
            have hsm1 : (segStart - 1#64).toNat = segStart.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega)]; rfl
            exact ih preP (segStart - 1#64) pre (by omega) hPreRo
        by_cases hszNe : BitVec.ofNat 64 sBs.length ≠ pos - segStart + 1#64
        · rw [ite_eq_left hszNe]; exact hCont 0#32 (Or.inl rfl)
        rw [ite_eq_right hszNe]
        have hszEq : BitVec.ofNat 64 sBs.length = pos - segStart + 1#64 :=
          Classical.not_not.mp hszNe
        have hslTn : (pos - segStart).toNat = pos.toNat - segStart.toNat := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
        have hslLtMax : (pos - segStart).toNat + 1 < 2 ^ 64 := by
          have hne : (pos - segStart).toNat ≠ 2 ^ 64 - 1 := fun heq =>
            hmax (BitVec.eq_of_toNat_eq (by rw [heq]; rfl))
          have hlt := (pos - segStart).isLt; omega
        have hsBsLen : sBs.length = (pos - segStart).toNat + 1 := by
          have ht := congrArg BitVec.toNat hszEq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsLen, BitVec.toNat_add,
            show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hslLtMax] at ht
          exact ht
        obtain ⟨Rdb, hmdb⟩ := hsBytes
        have hmdb' : (bytes (strP + 32#64) sBs ⋆ (Rdb ⋆ R)) m := by
          have h1 := sep_mono (P := Eq mObj)
            (fun _ heq => heq ▸ (show (bytes (strP + 32#64) sBs ⋆ Rdb) mObj from hmdb)) hmObj
          fperm h1
        obtain ⟨Rsl, hslL, hmsl⟩ := g4m_bytes_slice (a := segStart.toNat)
          (l := (pos - segStart).toNat) (by omega) (by omega) hmRo
        rw [BitVec.ofNat_toNat] at hmsl
        refine ⟨sBs, (bs.drop segStart.toNat).take (pos - segStart).toNat, Rdb ⋆ R, Rsl,
          hsBsLen, hslL, hmdb', hmsl, ?_⟩
        by_cases heqB : sBs = (bs.drop segStart.toNat).take (pos - segStart).toNat ++ [0]
        · rw [ite_eq_left heqB]; exact hCont 1#32 (Or.inr rfl)
        · rw [ite_eq_right heqB]; exact hCont 0#32 (Or.inl rfl)
  exact hlp 64 nmPtr len rnm (by omega) hNm

private theorem g4m_nb_tableFind_mem_safe {ro : RoState} {bins : List VerifiedNativeBin}
    {entries : List (NativeBinEntryVal × List UInt8)}
    {tbl hNmP : BitVec 64} {hNm : LkName} {H : LkHeapMap} {mObj m : Mem 64}
    {R Rtbl : Mem 64 → Prop} {K : Post [i64]}
    (hLenLe : bins.length ≤ 1024) (hEntL : entries.length = bins.length)
    (hEntOk : ∀ i (hi : i < bins.length) (hiE : i < entries.length),
      let bin := bins[i]'hi
      let p := entries[i]'hiE
      ro.codeAddr bin.fn = some p.1.fnPtr ∧
      p.1.maxWork = BitVec.ofNat 64 bin.maxWorkCap ∧
      p.1.outLen = 0#64 ∧
      p.2.length = p.1.trigLen.toNat ∧ p.1.trigLen.toNat < 2 ^ 64)
    (hmTbl : (lkSfNativeBinTableMem tbl (entries.map Prod.fst) ⋆
      SfNativeBinTrigsMem entries ⋆ Rtbl) m)
    (hRo : LkDecodeObjsRo H mObj) (hNmLive : LiveNameIn H hNmP hNm) (hmObj : (Eq mObj ⋆ R) m)
    (hKMiss : K (BitVec.ofNat 64 bins.length, ()) m)
    (hKHit : ∀ (i : Nat), i < bins.length → K (BitVec.ofNat 64 i, ()) m) :
    lkCps (lkSfNbTableFindRealSpec ro) (tbl, BitVec.ofNat 64 bins.length, hNmP, ()) K m := by
  let es := entries.map Prod.fst
  have hesLen : es.length = (BitVec.ofNat 64 bins.length).toNat := by
    simp [es, hEntL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bins.length < 2 ^ 64)]
  refine ⟨es, hesLen, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, ?_⟩
  have hlp : ∀ (n idx : Nat), bins.length - idx ≤ n → idx ≤ bins.length →
      lkSfNbTableFindLoopSpec ro (lkSfNbRoNameEqDottedRealSpec ro) tbl
        (BitVec.ofNat 64 bins.length) hNmP idx (es.drop idx) m K := by
    intro n; induction n with
    | zero =>
      intro idx hidx _
      rw [List.drop_eq_nil_of_le (by simp [es, hEntL]; omega)]; exact hKMiss
    | succ f ih =>
      intro idx hidx hle
      by_cases hlt : idx < bins.length
      · have hltE : idx < es.length := by simp [es, hEntL, hlt]
        have hltP : idx < entries.length := by omega
        rw [List.drop_eq_getElem_cons hltE]
        obtain ⟨_, _, _, htbL, htlLt⟩ := hEntOk idx hlt hltP
        have heEq : es[idx]'hltE = (entries[idx]'hltP).1 := by simp [es]
        have hmEnt : ∃ Q1, (lkSfNativeBinEntryMem (tbl + BitVec.ofNat 64 (idx * 40))
            (es[idx]'hltE) ⋆ Q1) m := by
          have hmT := hmTbl
          rw [lkSfNativeBinTableMem_split tbl es idx hltE] at hmT
          exact ⟨_, by framecalc using hmT⟩
        obtain ⟨_, hmEnt'⟩ := hmEnt
        obtain ⟨Rro, hmRoE⟩ := rb_sep_to_roLoadMem (roMem := ro.mem) hmEnt'
        have hmTr : ∃ Q2, (bytes (entries[idx]'hltP).1.trigPtr (entries[idx]'hltP).2 ⋆ Q2) m := by
          have hmT := hmTbl
          rw [sfNativeBinTrigsMem_split entries idx hltP] at hmT
          exact ⟨_, by framecalc using hmT⟩
        obtain ⟨_, hmTr'⟩ := hmTr
        obtain ⟨Rtr, hmRoTr⟩ := rb_sep_to_roLoadMem (roMem := ro.mem) hmTr'
        dsimp only [lkSfNbTableFindLoopSpec]
        refine ⟨⟨Rro, hmRoE⟩, ?_⟩
        by_cases hact : (es[idx]'hltE).fnPtr ≠ 0#64 ∧ (es[idx]'hltE).outLen = 0#64
        · rw [ite_eq_left hact, heEq]
          refine g4m_nb_roNameEqDotted_safe htbL htlLt (lkDecodeObjsRo_roName hRo hNmLive)
            hmObj hmRoTr fun eq _ => ?_
          dsimp only
          by_cases heq0 : eq ≠ 0#32
          · rw [ite_eq_left heq0]; exact hKHit idx hlt
          · rw [ite_eq_right heq0]; exact ih (idx + 1) (by omega) (by omega)
        · rw [ite_eq_right hact]; exact ih (idx + 1) (by omega) (by omega)
      · rw [List.drop_eq_nil_of_le (by simp [es, hEntL]; omega)]; exact hKMiss
  simpa using hlp bins.length 0 (by omega) (Nat.zero_le _)

private theorem g4m_encodeBytesU8_inj {l1 l2 : List UInt8}
    (h : encodeBytesU8 l1 = encodeBytesU8 l2) : l1 = l2 := by
  have h1 : encodeBytes l1 = encodeBytes l2 := by
    simpa only [NatBytes.encodeBytesU8, NatBytes.bytesToNats, encodeBytesNat_eq_native] using h
  have h2 := congrArg decodeBytes h1
  rwa [decodeBytes_encodeBytes, decodeBytes_encodeBytes] at h2

private theorem g4m_allocMap_erase_insert (lv : AllocMap) (p : BitVec 64) (cap : Nat)
    (hnone : lv p = none) : AllocMap.erase (lv.insert p cap) p = lv := by
  funext q; by_cases hq : q = p
  · subst hq; simp [AllocMap.erase, hnone]
  · simp [AllocMap.erase, AllocMap.insert, hq]

private theorem g4m_region_unp {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (Eq (bs.At p) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨bs, hlen, hAt⟩, hR⟩ := sep_iff.mp hm
  exact ⟨bs, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hAt.symm, hR⟩⟩

private theorem g4m_allocCopy_mheap {rt sbNat lenSlot : BitVec 64}
    {mObj : Mem 64} {bs : ByteArray} {n : Nat} {rgs : List RegionEntry} {lv : AllocMap}
    {Rf : Mem 64 → Prop} {m0 : Mem 64} {K : Post [i64]}
    (hRo : RoNat mObj sbNat n) (hEnc : encodeBytesU8 bs.data.toList = n)
    (hbsSize : bs.size ≤ qbe3MaxBytes)
    (hm0 : (MultiHeapInv rt rgs lv ⋆ cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObj ⋆ Rf) m0)
    (hOom : ∀ rgs' vL' m1, SameRegionsGeom rgs rgs' →
      (MultiHeapInv rt rgs' lv ⋆ cell64 lenSlot vL' ⋆ Eq mObj ⋆ Rf) m1 → K (0#64, ()) m1)
    (hOk : ∀ p rgs' cap m1, SameRegionsGeom rgs rgs' →
      p ≠ 0#64 → bs.size ≤ cap → p.toNat + cap < 2 ^ 64 → lv p = none →
      (MultiHeapInv rt rgs' (lv.insert p cap) ⋆ bytes p bs.data.toList ⋆
       region (p + BitVec.ofNat 64 bs.size) (cap - bs.size) ⋆
       cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObj ⋆ Rf) m1 → K (p, ()) m1) :
    lkCps lkSfNbAllocCopyBufRealSpec (rt, sbNat, lenSlot, ()) K m0 := by
  have hQbeLt : qbe3MaxBytes < 2 ^ 64 := by decide
  have hbsTn : (BitVec.ofNat 64 bs.size).toNat = bs.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let capReq : BitVec 64 := if (0#64 : BitVec 64).ult (BitVec.ofNat 64 bs.size)
    then BitVec.ofNat 64 bs.size else 1#64
  have hcapLe : bs.size ≤ capReq.toNat := by
    dsimp only [capReq]; by_cases h0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 bs.size) = true
    · rw [ite_eq_left h0, hbsTn]; exact Nat.le_refl _
    · rw [ite_eq_right h0]; simp only [BitVec.ult, decide_eq_true_eq, hbsTn] at h0
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at h0
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  refine ⟨BitVec.ofNat 64 bs.size, MultiHeapInv rt rgs lv ⋆ Eq mObj ⋆ Rf,
    by framecalc using hm0, ?_⟩
  refine ⟨rgs, lv, cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObj ⋆ Rf, by framecalc using hm0,
    fun raw m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨rgs1, cap, hG1, hraw0, _, hreqLe, _, _, _, hnw, hlvNone, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hOom rgs (BitVec.ofNat 64 bs.size) m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
      (by framecalc using hm1)
  dsimp only; rw [ite_eq_right hraw0]
  have hreqLe' : capReq.toNat ≤ cap := hreqLe
  have hspR : region raw cap =
      (region raw capReq.toNat ⋆
        region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat)) :=
    (region_merge_eq (by omega) (by omega)).symm
  rw [hspR] at hm1
  obtain ⟨dst0, hdst0L, hm1d⟩ := g4m_region_unp (by fperm hm1 : (region raw capReq.toNat ⋆ _) m1)
  have hFree : ∀ (vL : BitVec 64) (bsX : List UInt8) (mF : Mem 64), bsX.length = capReq.toNat →
      (Eq mObj ⋆ Eq (bsX.At raw) ⋆ cell64 lenSlot vL ⋆
       region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
       MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ Rf) mF →
      lkCps c0MheapFreeSpec (rt, raw, ()) (fun _ m' => K (0#64, ()) m') mF :=
    fun vL bsX mF hlX hmF => by
    have hrg1 : (region raw capReq.toNat ⋆
        (region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
         MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ cell64 lenSlot vL ⋆ Eq mObj ⋆ Rf)) mF :=
      sep_mono (P := Eq (bsX.At raw)) (fun _ h => ⟨bsX, hlX, h.symm⟩) (by framecalc using hmF)
    have hmg := sf_region_merge (a := raw) (n₁ := capReq.toNat) (n₂ := cap - capReq.toNat)
      (by omega) (by fperm hrg1)
    rw [Nat.add_sub_of_le hreqLe'] at hmg
    refine ⟨rgs1, lv.insert raw cap, cell64 lenSlot vL ⋆ Eq mObj ⋆ Rf, ?_⟩
    rw [ite_eq_right hraw0]
    refine ⟨cap, AllocMap.insert_self _ _ _, by framecalc using hmg, fun rgs2 m2 hG2 hm2 => ?_⟩
    rw [g4m_allocMap_erase_insert lv raw cap hlvNone] at hm2
    exact hOom rgs2 vL m2 ⟨hG2.1.trans hG1.1, fun i hi hi2 => by
      have hi1 : i < rgs1.length := by have := hG1.1; omega
      have ⟨a1, b1, c1⟩ := hG1.2 i hi hi1; have ⟨a2, b2, c2⟩ := hG2.2 i hi1 hi2
      exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩⟩ (by framecalc using hm2)
  refine ⟨mObj, n, dst0, BitVec.ofNat 64 bs.size,
    region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
    MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ Rf, hRo, hdst0L, by framecalc using hm1d, ?_, ?_⟩
  · intro cp tl m2 hct _ hEncCp hm2
    dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    have hcpEqBs : cp = bs.data.toList := g4m_encodeBytesU8_inj (hEncCp.trans hEnc.symm)
    subst hcpEqBs
    have hcpLen : bs.data.toList.length = bs.size := by simp
    have hct' : bs.size + tl.length = capReq.toNat := by simpa [capReq, hcpLen] using hct
    refine ⟨BitVec.ofNat 64 bs.size, _, by rw [← hcpLen]; framecalc using hm2, ?_⟩
    rw [ite_eq_right (by intro h; exact h rfl)]
    have hspAt := Mem.At_append_sep bs.data.toList tl raw (by omega)
    rw [hspAt, hcpLen] at hm2
    have htlR : (region (raw + BitVec.ofNat 64 bs.size) tl.length ⋆
        (region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
         MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ bytes raw bs.data.toList ⋆
         cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObj ⋆ Rf)) m2 :=
      sep_mono (P := Eq (tl.At (raw + BitVec.ofNat 64 bs.size))) (fun _ h => ⟨tl, rfl, h.symm⟩)
        (by
          rw [← hcpLen] at hm2; unfold bytes
          change (Eq (tl.At (raw + BitVec.ofNat 64 bs.size)) ⋆ _) m2; fperm hm2)
    have hmg := sf_region_merge (a := raw + BitVec.ofNat 64 bs.size) (n₁ := tl.length)
      (n₂ := cap - capReq.toNat) (by omega)
      (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show bs.size + tl.length = capReq.toNat by omega]
        fperm htlR)
    rw [show tl.length + (cap - capReq.toNat) = cap - bs.size by omega] at hmg
    exact hOk raw rgs1 cap m2 hG1 hraw0 (by omega) hnw hlvNone (by framecalc using hmg)
  · intro v' m2 hm2
    dsimp only; rw [ite_eq_left rfl]; exact hFree v' dst0 m2 hdst0L (by framecalc using hm2)

public section

/-! ## 3. Rooted Gate 4 (`lkSfNbRecognizeTrigger_decode_rooted_total_safe`) -/

/-- **Rooted Gate 4 Total Safety (`lkSfNbRecognizeTrigger_decode_rooted_total_safe`):**
discharges `lkSfNbRecognizeTriggerRealSpec ro` over `lkDecodeModel.inv` + non-vacuous spatial
`SfNativeBinTableMem ro bins tbl`, preserving `HeapReach st.1 S` from `e` onto ALL THREE extracted
trigger handles `(b0N, b1N, proofE)`! -/
theorem lkSfNbRecognizeTrigger_decode_rooted_total_safe {ro : RoState}
    {bins : List VerifiedNativeBin}
    {rt e tbl trBuf : BitVec 64} {eE : LkExpr} {trW : List (BitVec 64)}
    {st : DecodeSt} {roots : Bag} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]}
    (htrL : trW.length = 8)
    (hE : lkDecodeModel.den st e (.expr eE)) (hRE : HeapReach st.1 S e)
    (hEdep : roExprNamesDepthOk (lkExprToRo eE))
    (hm : (lkDecodeModel.inv rt st roots ⋆ SfNativeBinTableMem ro bins tbl ⋆
           array64 trBuf trW ⋆ F) m)
    (hFail : ∀ (trW' : List (BitVec 64)) (m' : Mem 64), trW'.length = 8 →
      (lkDecodeModel.inv rt st roots ⋆ SfNativeBinTableMem ro bins tbl ⋆
       array64 trBuf trW' ⋆ F) m' → Q (0#32, ()) m')
    (hHit : ∀ (i : Nat) (hi : i < bins.length) (b0N b1N proofE t7 : BitVec 64)
       (b0 b1 : ByteArray) (workCap n0 n1 : Nat) (proofExpr : LkExpr) (m' : Mem 64),
       let bin := bins[i]'hi
       b0.size + b1.size + workCap ≤ qbe3MaxBytes → workCap ≤ bin.maxWorkCap →
       lkDecodeModel.den st b0N (.nat n0) → lkDecodeModel.den st b1N (.nat n1) →
       HeapReach st.1 S b0N → HeapReach st.1 S b1N →
       encodeBytesU8 b0.data.toList = n0 → encodeBytesU8 b1.data.toList = n1 →
       lkDecodeModel.den st proofE (.expr proofExpr) →
       HeapReach st.1 S proofE →
       roExprNamesDepthOk (lkExprToRo proofExpr) →
       (lkDecodeModel.inv rt st roots ⋆ SfNativeBinTableMem ro bins tbl ⋆
        array64 trBuf [BitVec.ofNat 64 i, b0N, b1N, BitVec.ofNat 64 b0.size,
          BitVec.ofNat 64 b1.size, BitVec.ofNat 64 workCap, proofE, t7] ⋆ F) m' →
       Q (1#32, ()) m') :
    lkCps (lkSfNbRecognizeTriggerRealSpec ro)
      (e, tbl, BitVec.ofNat 64 bins.length, trBuf, ()) Q m := by
  obtain ⟨mTbl, mRestT, huT, hdT, ⟨hLenLe, entries, hEntL, hEntOk, hmTbl0⟩, hRestT⟩ := sep_iff.mp
    (by fperm hm : (SfNativeBinTableMem ro bins tbl ⋆
      (lkDecodeModel.inv rt st roots ⋆ array64 trBuf trW ⋆ F)) m)
  have hmTblFull : (lkDecodeModel.inv rt st roots ⋆
      lkSfNativeBinTableMem tbl (entries.map Prod.fst) ⋆ SfNativeBinTrigsMem entries ⋆
      array64 trBuf trW ⋆ F) m := by
    have h0 := sep_iff.mpr ⟨mTbl, mRestT, huT, hdT, hmTbl0, hRestT⟩; framecalc using h0
  obtain ⟨w, mObj, hRo, _, _, _, hmSp, hRepack⟩ := lkDecodeInv_split_mObj (by fperm hmTblFull :
    (lkDecodeModel.inv rt st roots ⋆
      (lkSfNativeBinTableMem tbl (entries.map Prod.fst) ⋆ SfNativeBinTrigsMem entries ⋆
       array64 trBuf trW ⋆ F)) m)
  rcases trW with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ |
    ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at htrL)
  have hBack : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) (m' : Mem 64),
      (Eq mObj ⋆ cell64 trBuf a0 ⋆ cell64 (trBuf + 8#64) a1 ⋆ cell64 (trBuf + 16#64) a2 ⋆
       cell64 (trBuf + 24#64) a3 ⋆ cell64 (trBuf + 32#64) a4 ⋆ cell64 (trBuf + 40#64) a5 ⋆
       cell64 (trBuf + 48#64) a6 ⋆ cell64 (trBuf + 56#64) a7 ⋆
       lkSfNativeBinTableMem tbl (entries.map Prod.fst) ⋆ SfNativeBinTrigsMem entries ⋆
       MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F) m' →
      (lkDecodeModel.inv rt st roots ⋆ SfNativeBinTableMem ro bins tbl ⋆
       array64 trBuf [a0, a1, a2, a3, a4, a5, a6, a7] ⋆ F) m' := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 m' hm'
    have h1 := hRepack w.regs (lkSfNativeBinTableMem tbl (entries.map Prod.fst) ⋆
        SfNativeBinTrigsMem entries ⋆ array64 trBuf [a0, a1, a2, a3, a4, a5, a6, a7] ⋆ F) m'
      (by simp only [array64, sep_emp, BitVec.add_assoc]; framecalc using hm')
    have h2 : (SfNativeBinTableMem ro bins tbl ⋆
        (lkDecodeModel.inv rt st roots ⋆
         array64 trBuf [a0, a1, a2, a3, a4, a5, a6, a7] ⋆ F)) m' :=
      sep_mono
        (P := lkSfNativeBinTableMem tbl (entries.map Prod.fst) ⋆ SfNativeBinTrigsMem entries)
        (P' := SfNativeBinTableMem ro bins tbl)
        (fun _ hx => ⟨hLenLe, entries, hEntL, hEntOk, hx⟩) (by framecalc using h1)
    framecalc using h2
  have hm0 : (Eq mObj ⋆ cell64 trBuf w0 ⋆ cell64 (trBuf + 8#64) w1 ⋆ cell64 (trBuf + 16#64) w2 ⋆
      cell64 (trBuf + 24#64) w3 ⋆ cell64 (trBuf + 32#64) w4 ⋆ cell64 (trBuf + 40#64) w5 ⋆
      cell64 (trBuf + 48#64) w6 ⋆ cell64 (trBuf + 56#64) w7 ⋆
      lkSfNativeBinTableMem tbl (entries.map Prod.fst) ⋆ SfNativeBinTrigsMem entries ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F) m := by
    simp only [array64, sep_emp, BitVec.add_assoc] at hmSp; framecalc using hmSp
  have hmObj : (Eq mObj ⋆ (cell64 trBuf w0 ⋆ cell64 (trBuf + 8#64) w1 ⋆
      cell64 (trBuf + 16#64) w2 ⋆ cell64 (trBuf + 24#64) w3 ⋆ cell64 (trBuf + 32#64) w4 ⋆
      cell64 (trBuf + 40#64) w5 ⋆ cell64 (trBuf + 48#64) w6 ⋆ cell64 (trBuf + 56#64) w7 ⋆
      lkSfNativeBinTableMem tbl (entries.map Prod.fst) ⋆ SfNativeBinTrigsMem entries ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
    fperm hm0
  have hStepApp : ∀ {p : BitVec 64} {ex : LkExpr} (K : BitVec 64 → BitVec 64 → Prop),
      LiveExprIn st.1 p ex → HeapReach st.1 S p →
      (∀ (fnP argP : BitVec 64) (fnE argE : LkExpr),
        ex = .app fnE argE → LiveExprIn st.1 fnP fnE → HeapReach st.1 S fnP →
        LiveExprIn st.1 argP argE → HeapReach st.1 S argP → K fnP argP) →
      lkCps lkRoIsPtrSpec (p, ()) (fun (ip, ()) m1 =>
        if ip = 0#32 then Q (0#32, ()) m1
        else lkCps lkRoObjTagSpec (p, ()) (fun (tg, ()) m2 =>
          if tg ≠ 5#32 then Q (0#32, ()) m2
          else lkCps lkRoCtorGetSpec (p, 1#32, ()) (fun (aP, ()) m3 =>
            lkCps lkRoCtorGetSpec (p, 0#32, ()) (fun (fP, ()) _ => K fP aP) m3) m2) m1) m := by
    intro p ex K hEx hRp hK
    obtain ⟨hdr, hne, hev, _, _, hcH, _⟩ := g4m_roExpr_isPtr hRo hEx
    have hipT : (p != 0#64 && (p &&& 1#64) == 0#64) = true := by simp [bne_iff_ne.mpr hne, hev]
    dsimp only [lkRoIsPtrSpec, lkCps]
    rw [hipT, ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    rcases hcH with ⟨Rh, hmh⟩
    have hLH := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmh) hmObj
    refine Or.inr (Or.inr ⟨hdr, _, hne, hev, by framecalc using hLH, ?_⟩); dsimp only
    cases ex with
    | app fnE argE =>
      rcases hEx with ⟨fnP, argP, hct, hfn, harg⟩
      obtain ⟨hdr', _, _, ht', hcH', _, hf2⟩ := g4m_ctor_ro_fields hRo hct
      rcases hcH' with ⟨Rh', hmh'⟩
      rw [g4m_roCell64_det hmh hmh', ht', ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
      obtain ⟨hcfn, hcarg⟩ := hf2 fnP argP rfl
      rcases hcarg with ⟨Ra1, hma1⟩; rcases hcfn with ⟨Ra0, hma0⟩
      have hLA1 := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hma1) hmObj
      have hLA0 := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hma0) hmObj
      have ha1 : p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) = p + 16#64 := by
        change p + 8#64 + 8#64 = p + 16#64; bv_omega
      have ha0 : p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) = p + 8#64 := by
        change p + 8#64 + 0#64 = p + 8#64; bv_omega
      refine ⟨argP, _, by rw [ha1]; fperm hLA1, fnP, _, by rw [ha0]; fperm hLA0,
        hK fnP argP fnE argE rfl hfn (heapReach_of_ctor_field hRp hct (by simp))
          harg (heapReach_of_ctor_field hRp hct (by simp))⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      obtain ⟨_, _, hdr', _, _, ht', _, hcH', _⟩ := pgExpr_hdr_props (lkDecodeObjsRo_roExpr hRo hEx)
      rcases hcH' with ⟨Rh', hmh'⟩
      have htNe5 : hdrTag hdr ≠ 5#32 := by
        rw [g4m_roCell64_det hmh hmh', ht']; dsimp only [lkExprToRo, pgExprTag]; decide
      rw [ite_eq_left htNe5]; exact hFail _ m rfl hm
  dsimp only [lkSfNbRecognizeTriggerRealSpec, lkSfNbRecognizeTriggerSpec, lkRoIsPtrSpec, lkCps]
  obtain ⟨eHdr, heNe, heEv, _, _, hcEH, _⟩ := g4m_roExpr_isPtr hRo hE.2
  have hipE : (e != 0#64 && (e &&& 1#64) == 0#64) = true := by simp [bne_iff_ne.mpr heNe, heEv]
  rw [hipE, ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  rcases hcEH with ⟨ReH, hmeH⟩
  have hLEH := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmeH) hmObj
  refine Or.inr (Or.inr ⟨eHdr, _, heNe, heEv, by framecalc using hLEH, ?_⟩); dsimp only
  cases hEqE : eE with
  | app e1E aHwpE =>
    rw [hEqE] at hE hEdep
    rcases hE.2 with ⟨e1P, aHwpP, hct0, he1L, haHwpL⟩
    obtain ⟨hdr0, _, _, ht0, hcH0, _, hf0⟩ := g4m_ctor_ro_fields hRo hct0
    rcases hcH0 with ⟨R0', hm0'⟩
    rw [g4m_roCell64_det hmeH hm0', ht0, ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
    have heApp : LiveExprIn st.1 e (.app e1E aHwpE) := ⟨e1P, aHwpP, hct0, he1L, haHwpL⟩
    refine g4m_roExprIsGround_safe hRo heApp hmObj ?_; dsimp only
    by_cases hg0 :
        (if exprDataIsGround (lkExprToRo (.app e1E aHwpE)).data then 1#32 else 0#32) = 0#32
    · rw [ite_eq_left hg0]; exact hFail _ m rfl hm
    rw [ite_eq_right hg0]
    obtain ⟨hce1, hcaHwp⟩ := hf0 e1P aHwpP rfl
    have hRe1 : HeapReach st.1 S e1P := heapReach_of_ctor_field hRE hct0 (by simp)
    have hRaHwp : HeapReach st.1 S aHwpP := heapReach_of_ctor_field hRE hct0 (by simp)
    rcases hcaHwp with ⟨Ra01, hma01⟩; rcases hce1 with ⟨Ra00, hma00⟩
    have hLA01 := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hma01) hmObj
    have hLA00 := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hma00) hmObj
    have haE1 : e + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) = e + 16#64 := by
      change e + 8#64 + 8#64 = e + 16#64; bv_omega
    have haE0 : e + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) = e + 8#64 := by
      change e + 8#64 + 0#64 = e + 8#64; bv_omega
    refine ⟨aHwpP, _, by rw [haE1]; fperm hLA01, e1P, _, by rw [haE0]; fperm hLA00, ?_⟩
    refine hStepApp _ he1L hRe1 fun e2P aWcapP e2E aWcapE _ he2L hRe2 haWcapL _ => ?_
    refine hStepApp _ he2L hRe2 fun e3P aB1P e3E aB1E _ he3L hRe3 haB1L hRaB1 => ?_
    refine hStepApp _ he3L hRe3 fun hdP aB0P hdE aB0E _ hhdL _ haB0L hRaB0 => ?_
    obtain ⟨hdHdr, hhdNe, hhdEv, _, _, hcHdH, _⟩ := g4m_roExpr_isPtr hRo hhdL
    have hipH : (hdP != 0#64 && (hdP &&& 1#64) == 0#64) = true := by
      simp [bne_iff_ne.mpr hhdNe, hhdEv]
    rw [hipH, ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    rcases hcHdH with ⟨RhdH, hmhdH⟩
    have hLHd := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmhdH) hmObj
    refine Or.inr (Or.inr ⟨hdHdr, _, hhdNe, hhdEv, by framecalc using hLHd, ?_⟩); dsimp only
    cases hdE with
    | const hNm us =>
      rcases hhdL with ⟨hNmP, usP, hctHd, hNmL, husL, _⟩
      obtain ⟨hdrHd', _, _, htHd', hcHd', _, hfHd⟩ := g4m_ctor_ro_fields hRo hctHd
      rcases hcHd' with ⟨RhH', hmH'⟩
      rw [g4m_roCell64_det hmhdH hmH', htHd',
        ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
      obtain ⟨hcHn, hcUs⟩ := hfHd hNmP usP rfl
      rcases hcUs with ⟨Ru, hmu⟩; rcases hcHn with ⟨Rn, hmn⟩
      have hLU := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmu) hmObj
      have hLN := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmn) hmObj
      have haH1 : hdP + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
          hdP + 16#64 := by change hdP + 8#64 + 8#64 = hdP + 16#64; bv_omega
      have haH0 : hdP + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< (3 : BitVec 64)) =
          hdP + 8#64 := by change hdP + 8#64 + 0#64 = hdP + 8#64; bv_omega
      refine ⟨usP, _, by rw [haH1]; fperm hLU, ?_⟩; dsimp only
      by_cases hus1 : usP ≠ 1#64; · rw [ite_eq_left hus1]; exact hFail _ m rfl hm
      rw [ite_eq_right hus1]
      refine ⟨hNmP, _, by rw [haH0]; fperm hLN, ?_⟩
      refine g4m_nb_tableFind_mem_safe hLenLe hEntL hEntOk (by framecalc using hm0) hRo hNmL hmObj
        (by dsimp only; rw [ite_eq_left (by simp [BitVec.ult])]; exact hFail _ m rfl hm)
        fun idx hidx => ?_
      dsimp only
      have hultT : (BitVec.ofNat 64 idx).ult (BitVec.ofNat 64 bins.length) = true := by
        simp [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : bins.length < 2 ^ 64), hidx]
      rw [ite_eq_right (by rw [hultT]; decide)]
      refine ⟨w0, _, by framecalc using hm0, fun m23 hm23 => ?_⟩
      have hidxP : idx < entries.length := by omega
      obtain ⟨_, hMaxW, _, _, _⟩ := hEntOk idx hidx hidxP
      let ent := (entries[idx]'hidxP).1
      have h40 : BitVec.ofNat 64 idx * 40#64 = BitVec.ofNat 64 (idx * 40) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
          show (40#64 : BitVec 64).toNat = 40 from rfl,
          Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : idx * 40 < 2 ^ 64)]
      have hmEnt23 : ∃ Qe, (lkSfNativeBinEntryMem (tbl + BitVec.ofNat 64 (idx * 40)) ent ⋆ Qe)
          m23 := by
        have hltE : idx < (entries.map Prod.fst).length := by simp [hidxP]
        have h1 := hm23
        rw [lkSfNativeBinTableMem_split tbl (entries.map Prod.fst) idx hltE] at h1
        have heq : (entries.map Prod.fst)[idx]'hltE = ent := by simp [ent]
        rw [heq] at h1; exact ⟨_, by framecalc using h1⟩
      obtain ⟨_, hmEnt23'⟩ := hmEnt23
      obtain ⟨Rro, hmRo23⟩ := rb_sep_to_roLoadMem (roMem := ro.mem) hmEnt23'
      refine ⟨ent.maxWork, cell64 (tbl + BitVec.ofNat 64 (idx * 40)) ent.trigPtr ⋆
          cell64 (tbl + BitVec.ofNat 64 (idx * 40) + 8#64) ent.trigLen ⋆
          cell64 (tbl + BitVec.ofNat 64 (idx * 40) + 16#64) ent.fnPtr ⋆
          cell64 (tbl + BitVec.ofNat 64 (idx * 40) + 32#64) ent.outLen ⋆ Rro, ?_, ?_⟩
      · rw [h40]; unfold lkSfNativeBinEntryMem at hmRo23; fperm hmRo23
      dsimp only [lkSfNbExtractArgsRealSpec, lkSfNbExtractArgsSpec, lkCps]
      have hFB : ∀ {a0 a1 a2 a3 a4 a5 a6 a7 m'},
          (Eq mObj ⋆ cell64 trBuf a0 ⋆ cell64 (trBuf + 8#64) a1 ⋆ cell64 (trBuf + 16#64) a2 ⋆
           cell64 (trBuf + 24#64) a3 ⋆ cell64 (trBuf + 32#64) a4 ⋆ cell64 (trBuf + 40#64) a5 ⋆
           cell64 (trBuf + 48#64) a6 ⋆ cell64 (trBuf + 56#64) a7 ⋆
           lkSfNativeBinTableMem tbl (entries.map Prod.fst) ⋆ SfNativeBinTrigsMem entries ⋆
           MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
           lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F) m' →
          Q (0#32, ()) m' := fun hm' => hFail _ _ rfl (hBack _ _ _ _ _ _ _ _ _ hm')
      refine g4m_nb_extractNatLit_rooted hRo haB0L hRaB0 (by framecalc using hm23)
        (by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm23))
        fun b0N n0 m1 hb0L hRb0 hm1 => ?_
      dsimp only; rw [ite_eq_right (by decide)]
      refine g4m_nb_extractNatLit_rooted hRo haB1L hRaB1 (by framecalc using hm1)
        (by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm1))
        fun b1N n1 m2 hb1L hRb1 hm2 => ?_
      dsimp only; rw [ite_eq_right (by decide)]
      refine g4m_nb_extractNatLit_rooted hRo haWcapL (TwoZoneReach.root rfl)
        (by framecalc using hm2)
        (by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm2))
        fun wNat nw m3 hwL _ hm3 => ?_
      dsimp only; rw [ite_eq_right (by decide)]
      refine ⟨wNat, _, by framecalc using hm3, fun m4 hm4 => ?_⟩
      refine Or.inr (Or.inr ⟨mObj, nw, 0#64, _, lkDecodeObjsRo_roNat hRo hwL,
        by framecalc using hm4, fun hnwLt m5 hm5 => ?_,
        fun _ => by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm4)⟩)
      dsimp only; rw [ite_eq_right (by decide)]
      refine ⟨BitVec.ofNat 64 nw, _, by framecalc using hm5, ?_⟩
      by_cases hmw : ent.maxWork.ult (BitVec.ofNat 64 nw) = true
      · rw [ite_eq_left hmw]; exact hFB (by framecalc using hm5)
      rw [ite_eq_right hmw]
      have hwcLe : nw ≤ (bins[idx]'hidx).maxWorkCap := by
        rw [hMaxW] at hmw; simp only [BitVec.ult, decide_eq_true_eq] at hmw
        have hnwTn : (BitVec.ofNat 64 nw).toNat = nw := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnwLt]
        rw [hnwTn] at hmw
        have hmc : (BitVec.ofNat 64 (bins[idx]'hidx).maxWorkCap).toNat ≤
            (bins[idx]'hidx).maxWorkCap := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
        omega
      refine ⟨b0N, _, by framecalc using hm5, ?_⟩
      refine ⟨mObj, n0, w3, _, lkDecodeObjsRo_roNat hRo hb0L, by framecalc using hm5,
        fun l0 m6 hsz0 hl0Max hm6 => ?_,
        fun _ m6 hm6 => by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm6)⟩
      dsimp only; rw [ite_eq_right (by decide)]
      refine ⟨b1N, _, by framecalc using hm6, ?_⟩
      refine ⟨mObj, n1, w4, _, lkDecodeObjsRo_roNat hRo hb1L, by framecalc using hm6,
        fun l1 m7 hsz1 hl1Max hm7 => ?_,
        fun _ m7 hm7 => by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm7)⟩
      dsimp only; rw [ite_eq_right (by decide)]
      refine ⟨BitVec.ofNat 64 l0, BitVec.ofNat 64 l1, BitVec.ofNat 64 nw, _,
        by framecalc using hm7, ?_⟩
      let cap64 : BitVec 64 := 0x1000000000#64
      by_cases hov : cap64.ult (BitVec.ofNat 64 l0) = true ∨
          (cap64 - BitVec.ofNat 64 l0).ult (BitVec.ofNat 64 l1) = true ∨
          (cap64 - BitVec.ofNat 64 l0 - BitVec.ofNat 64 l1).ult (BitVec.ofNat 64 nw) = true
      · rw [ite_eq_left hov]; exact hFB (by framecalc using hm7)
      rw [ite_eq_right hov]
      have hfit3 : l0 + l1 + nw ≤ qbe3MaxBytes := by
        have ⟨ho1, ho23⟩ := not_or.mp hov; have ⟨ho2, ho3⟩ := not_or.mp ho23
        have hcapTn : cap64.toNat = qbe3MaxBytes := rfl
        have hl0Tn : (BitVec.ofNat 64 l0).toNat = l0 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hl0Max (by decide))]
        have hl1Tn : (BitVec.ofNat 64 l1).toNat = l1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hl1Max (by decide))]
        have hnwTn : (BitVec.ofNat 64 nw).toNat = nw := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnwLt]
        simp only [BitVec.ult, decide_eq_true_eq] at ho1 ho2 ho3
        rw [hcapTn, hl0Tn] at ho1
        have hs1 : (cap64 - BitVec.ofNat 64 l0).toNat = qbe3MaxBytes - l0 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hcapTn, hl0Tn]; omega), hcapTn, hl0Tn]
        rw [hs1, hl1Tn] at ho2
        have hs2 : (cap64 - BitVec.ofNat 64 l0 - BitVec.ofNat 64 l1).toNat =
            qbe3MaxBytes - l0 - l1 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs1, hl1Tn]; omega), hs1, hl1Tn]
        rw [hs2, hnwTn] at ho3; omega
      obtain ⟨_, hprNe, hprEv, _, _, _, _⟩ := g4m_roExpr_isPtr hRo haHwpL
      dsimp only [lkRoIsPtrSpec]
      rw [show (aHwpP != 0#64 && (aHwpP &&& 1#64) == 0#64) = true by
          simp [bne_iff_ne.mpr hprNe, hprEv], ite_eq_left rfl,
        ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      refine g4m_roExprIsGround_safe hRo haHwpL (by framecalc using hm7) ?_; dsimp only
      by_cases hpg : (if exprDataIsGround (lkExprToRo aHwpE).data then 1#32 else 0#32) = 0#32
      · rw [ite_eq_left hpg]; exact hFB (by framecalc using hm7)
      rw [ite_eq_right hpg]
      refine ⟨w6, _, by framecalc using hm7, fun m10 hm10 => ?_⟩
      obtain ⟨_, hEnc0, hLen0⟩ := sizedBytesLen?_iff_native.mp hsz0
      obtain ⟨_, hEnc1, hLen1⟩ := sizedBytesLen?_iff_native.mp hsz1
      let b0 : ByteArray := ByteArray.mk (LeanQbe.T.Native.decodeBytes n0).toArray
      let b1 : ByteArray := ByteArray.mk (LeanQbe.T.Native.decodeBytes n1).toArray
      have hb0Sz : b0.size = l0 := by
        dsimp only [b0, ByteArray.size]
        rw [List.size_toArray, LeanQbe.T.Native.decodeBytes_length, hLen0]
      have hb1Sz : b1.size = l1 := by
        dsimp only [b1, ByteArray.size]
        rw [List.size_toArray, LeanQbe.T.Native.decodeBytes_length, hLen1]
      have hb0Enc : encodeBytesU8 b0.data.toList = n0 := by
        have heq : encodeBytesU8 (LeanQbe.T.Native.decodeBytes n0) =
            LeanQbe.T.Native.encodeBytes (LeanQbe.T.Native.decodeBytes n0) := by
          simp only [encodeBytesU8, NatBytes.bytesToNats, encodeBytesNat_eq_native]
        simpa [b0, heq] using LeanQbe.T.Native.encodeBytes_decodeBytes hEnc0
      have hb1Enc : encodeBytesU8 b1.data.toList = n1 := by
        have heq : encodeBytesU8 (LeanQbe.T.Native.decodeBytes n1) =
            LeanQbe.T.Native.encodeBytes (LeanQbe.T.Native.decodeBytes n1) := by
          simp only [encodeBytesU8, NatBytes.bytesToNats, encodeBytesNat_eq_native]
        simpa [b1, heq] using LeanQbe.T.Native.encodeBytes_decodeBytes hEnc1
      have hPrfDep : roExprNamesDepthOk (lkExprToRo aHwpE) := fun nm hnm =>
        hEdep nm (by simp only [lkExprToRo, roExprConsts, List.mem_append]; exact Or.inr hnm)
      have hb0Ne : b0N ≠ 0#64 := liveNatIn_ne_zero hb0L fun q o ho => by
        rcases hRo with ⟨_, _, _, owf, _, _⟩; exact (owf q o ho).1
      have hb1Ne : b1N ≠ 0#64 := liveNatIn_ne_zero hb1L fun q o ho => by
        rcases hRo with ⟨_, _, _, owf, _, _⟩; exact (owf q o ho).1
      rw [← hb0Sz, ← hb1Sz] at hfit3 hm10
      exact hHit idx hidx b0N b1N aHwpP w7 b0 b1 nw n0 n1 aHwpE m10 hfit3 hwcLe
        ⟨hb0Ne, hb0L⟩ ⟨hb1Ne, hb1L⟩ hRb0 hRb1 hb0Enc hb1Enc ⟨hprNe, haHwpL⟩ hRaHwp hPrfDep
        (hBack _ _ _ _ _ _ _ _ _ (by framecalc using hm10))
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      obtain ⟨_, _, hdr', _, _, ht', _, hcH', _⟩ :=
        pgExpr_hdr_props (lkDecodeObjsRo_roExpr hRo hhdL)
      rcases hcH' with ⟨Rh', hmh'⟩
      have htNe4 : hdrTag hdHdr ≠ 4#32 := by
        rw [g4m_roCell64_det hmhdH hmh', ht']; dsimp only [lkExprToRo, pgExprTag]; decide
      rw [ite_eq_left htNe4]; exact hFail _ m rfl hm
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    rw [hEqE] at hE
    obtain ⟨_, _, hdr', _, _, ht', _, hcH', _⟩ := pgExpr_hdr_props (lkDecodeObjsRo_roExpr hRo hE.2)
    rcases hcH' with ⟨Rh', hmh'⟩
    have htNe5 : hdrTag eHdr ≠ 5#32 := by
      rw [g4m_roCell64_det hmeH hmh', ht']; dsimp only [lkExprToRo, pgExprTag]; decide
    rw [ite_eq_left htNe5]; exact hFail _ m rfl hm

/-! ## 4. Non-Vacuous `lk_sf_nb_run_bin` Safety (`lkSfNbRunBin_decode_mem_total_safe`) -/

/-- **Non-Vacuous `lk_sf_nb_run_bin` Total No-UB Safety over `lkDecodeModel.inv` (`0` Leaks):**
reads `fnPtr` from the framed `cell64 (tbl + idx * 40#64 + 16#64) fnPtr` owned directly in `m`
(via `rb_sep_to_roLoadMem`), completely eliminating MR 68's uninhabitable `∀ m'` hypothesis! -/
theorem lkSfNbRunBin_decode_mem_total_safe {ro : RoState} {bins : List VerifiedNativeBin}
    {rt wctx nctx trBuf tbl idx b0N b1N u64H fnPtr : BitVec 64}
    {bin : VerifiedNativeBin} {b0 b1 : ByteArray} {workCap n0 n1 : Nat} {headE : LkExpr}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hMem : bin ∈ bins) (hAddr : ro.codeAddr bin.fn = some fnPtr)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) (hwLe : workCap ≤ bin.maxWorkCap)
    (hwp : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap))
    (hn0 : lkDecodeModel.den st b0N (.nat n0)) (hn1 : lkDecodeModel.den st b1N (.nat n1))
    (hEnc0 : encodeBytesU8 b0.data.toList = n0) (hEnc1 : encodeBytesU8 b1.data.toList = n1)
    (hHead : lkDecodeModel.den st u64H (.expr headE)) (hrH : 0 < roots u64H)
    (hm : (lkDecodeModel.inv rt st roots ⋆
           cell64 (tbl + idx * 40#64 + 16#64) fnPtr ⋆
           cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
           cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
           cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
           cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
           cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m)
    (hOom : ∀ st' ex' v0' v1' m', LkDecodePreservesOn st st' roots (fun _ => True) →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆
       cell64 (tbl + idx * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
       cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' →
      sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
    (hOk : ∀ outE st' m', outE ≠ 0#64 →
      LkDecodePreservesOn st st' roots (fun _ => True) →
      lkDecodeModel.den st' outE (.expr (.app headE (.lit (.natVal
        (evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp).toNat)))) →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle outE) roots) ⋆
       cell64 (tbl + idx * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
       cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' → Q (outE, ()) m') :
    lkCps (lkSfNbRunBinSpec ro (lkSfNativeBinsCodeSpec ro bins) lkSfNbAllocCopyBufRealSpec
        (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec)
        c0MheapFreeSpec lkSfNbMkU64ExprRealSpec) (rt, wctx, nctx, ()) Q m := by
  let Ff : Mem 64 → Prop := cell64 (tbl + idx * 40#64 + 16#64) fnPtr ⋆ F
  obtain ⟨w, mObj, hRo, _, _, _, hmSp, hRepackSp⟩ := lkDecodeInv_split_mObj (by fperm hm :
    (lkDecodeModel.inv rt st roots ⋆
      (cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
       cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Ff)) m)
  have hRo0 : RoNat mObj b0N n0 := lkDecodeObjsRo_roNat hRo hn0.2
  have hRo1 : RoNat mObj b1N n1 := lkDecodeObjsRo_roNat hRo hn1.2
  let RtMeta : Mem 64 → Prop :=
    lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty []
  have hmUnp : (MultiHeapInv rt w.regs w.live ⋆
      cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
      cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObj ⋆ RtMeta ⋆ Ff) m := by
    dsimp only [RtMeta]; framecalc using hmSp
  have hRepack : ∀ rgs' v0' v1' m',
      (MultiHeapInv rt rgs' w.live ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
       cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObj ⋆ RtMeta ⋆ Ff) m' →
      (lkDecodeModel.inv rt st roots ⋆
       cell64 (tbl + idx * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
       cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' := by
    intro rgs' v0' v1' m' hm'
    have h1 := hRepackSp rgs' (cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
        cell64 (nctx + 72#64) u64H ⋆ cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆
        cell64 (trBuf + 16#64) b1N ⋆ cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
        cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Ff) m'
      (by dsimp only [RtMeta] at hm'; framecalc using hm')
    dsimp only [Ff] at h1; framecalc using h1
  have hQbeLt : qbe3MaxBytes < 2 ^ 64 := by decide
  have hwToNat : (BitVec.ofNat 64 workCap).toNat = workCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨trBuf, tbl, idx, b0N, BitVec.ofNat 64 b0.size, BitVec.ofNat 64 b1.size,
    BitVec.ofNat 64 workCap, MultiHeapInv rt w.regs w.live ⋆ cell64 (nctx + 72#64) u64H ⋆
      cell64 (trBuf + 16#64) b1N ⋆ Eq mObj ⋆ RtMeta ⋆ Ff, by framecalc using hmUnp, ?_⟩
  refine g4m_allocCopy_mheap (m0 := m) hRo0 hEnc0 (by omega)
    (Rf := cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
      cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ RtMeta ⋆ Ff)
    (by framecalc using hmUnp)
    (fun rgs1 v0' m1 _ hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hOom st bagEmpty v0' (BitVec.ofNat 64 b1.size) m1 (LkDecodePreservesOn.refl _ _ _)
        (by
          rw [bagAdd_empty_left]
          exact hRepack rgs1 v0' (BitVec.ofNat 64 b1.size) m1 (by framecalc using hm1)))
    fun p0 rgs1 cap0 m1 _ hp0 hle0 hnw0 hlv0 hm1 => ?_
  dsimp only; rw [ite_eq_right hp0]
  refine ⟨b1N, _, by framecalc using hm1, ?_⟩
  refine g4m_allocCopy_mheap (m0 := m1) hRo1 hEnc1 (by omega)
    (Rf := bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
      cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
      cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ RtMeta ⋆ Ff)
    (by framecalc using hm1)
    (fun rgs2 v1' m2 _ hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      have hrb0 : (region p0 b0.size ⋆ (region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
          MultiHeapInv rt rgs2 (w.live.insert p0 cap0) ⋆ cell64 (nctx + 40#64) trBuf ⋆
          cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆ cell64 trBuf idx ⋆
          cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
          cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆ cell64 (trBuf + 32#64) v1' ⋆
          cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObj ⋆ RtMeta ⋆ Ff)) m2 :=
        sep_mono (P := bytes p0 b0.data.toList)
          (fun _ hb => by have h := bytes_to_region hb; simpa [Array.length_toList] using h)
          (by framecalc using hm2)
      have hmg0 := sf_region_merge (a := p0) (n₁ := b0.size) (n₂ := cap0 - b0.size) (by omega)
        (by fperm hrb0)
      rw [Nat.add_sub_of_le hle0] at hmg0
      refine ⟨rgs2, w.live.insert p0 cap0, cell64 (nctx + 40#64) trBuf ⋆
        cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆ cell64 trBuf idx ⋆
        cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
        cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆ cell64 (trBuf + 32#64) v1' ⋆
        cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObj ⋆ RtMeta ⋆ Ff, ?_⟩
      rw [ite_eq_right hp0]
      refine ⟨cap0, AllocMap.insert_self _ _ _, by framecalc using hmg0, fun rgs3 m3 _ hm3 => ?_⟩
      rw [g4m_allocMap_erase_insert w.live p0 cap0 hlv0] at hm3
      exact hOom st bagEmpty (BitVec.ofNat 64 b0.size) v1' m3 (LkDecodePreservesOn.refl _ _ _)
        (by
          rw [bagAdd_empty_left]
          exact hRepack rgs3 (BitVec.ofNat 64 b0.size) v1' m3 (by framecalc using hm3)))
    fun p1 rgs2 cap1 m2 _ hp1 hle1 hnw1 hlv1 hm2 => ?_
  dsimp only; rw [ite_eq_right hp1]
  let wReq : BitVec 64 := if (0#64 : BitVec 64).ult (BitVec.ofNat 64 workCap)
    then BitVec.ofNat 64 workCap else 1#64
  have hwReqLe : workCap ≤ wReq.toNat := by
    dsimp only [wReq]; by_cases h0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 workCap) = true
    · rw [ite_eq_left h0, hwToNat]; exact Nat.le_refl _
    · rw [ite_eq_right h0]; simp only [BitVec.ult, decide_eq_true_eq, hwToNat] at h0
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at h0
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  let Frest : Mem 64 → Prop :=
    cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
    cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
    cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
    cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
    cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObj ⋆ RtMeta ⋆ Ff
  have hFreeB1B0 : ∀ rgsX mX,
      (MultiHeapInv rt rgsX ((w.live.insert p0 cap0).insert p1 cap1) ⋆
       region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
       region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Frest) mX →
      ∀ (K2 : Mem 64 → Prop),
        (∀ mY, (lkDecodeModel.inv rt st roots ⋆
          cell64 (tbl + idx * 40#64 + 16#64) fnPtr ⋆
          cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
          cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
          cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
          cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
          cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) mY → K2 mY) →
        lkCps c0MheapFreeSpec (rt, p1, ()) (fun _ mA =>
          lkCps c0MheapFreeSpec (rt, p0, ()) (fun _ mB => K2 mB) mA) mX := by
    intro rgsX mX hmX K2 hK2
    have hmg1 := sf_region_merge (a := p1) (n₁ := b1.size) (n₂ := cap1 - b1.size) (by omega)
      (by fperm hmX)
    rw [Nat.add_sub_of_le hle1] at hmg1
    refine ⟨rgsX, (w.live.insert p0 cap0).insert p1 cap1,
      region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆ Frest, ?_⟩
    rw [ite_eq_right hp1]
    refine ⟨cap1, AllocMap.insert_self _ _ _, by framecalc using hmg1, fun rgsA mA _ hmA => ?_⟩
    rw [g4m_allocMap_erase_insert (w.live.insert p0 cap0) p1 cap1 hlv1] at hmA
    have hmg0 := sf_region_merge (a := p0) (n₁ := b0.size) (n₂ := cap0 - b0.size) (by omega)
      (by fperm hmA)
    rw [Nat.add_sub_of_le hle0] at hmg0
    refine ⟨rgsA, w.live.insert p0 cap0, Frest, ?_⟩; rw [ite_eq_right hp0]
    refine ⟨cap0, AllocMap.insert_self _ _ _, by framecalc using hmg0, fun rgsB mB _ hmB => ?_⟩
    rw [g4m_allocMap_erase_insert w.live p0 cap0 hlv0] at hmB
    exact hK2 mB (hRepack rgsB (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size) mB
      (by dsimp only [Frest] at hmB; framecalc using hmB))
  dsimp only [lkSfNbAllocZeroWorkSpec, lkCps]
  refine ⟨rgs2, (w.live.insert p0 cap0).insert p1 cap1, _, by framecalc using hm2,
    fun pw m3 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm3⟩ |
    ⟨rgs3, capW, _, hpw0, hpwAl, hreqWLe, _, _, _, hnwW, hlvW, hm3⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hm3r : (MultiHeapInv rt rgs2 ((w.live.insert p0 cap0).insert p1 cap1) ⋆
        region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
        region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Frest) m3 := by
      have h1 := sep_mono (P := bytes p0 b0.data.toList)
        (fun _ hb => by have h := bytes_to_region hb; simpa [Array.length_toList] using h)
        (by fperm hm3 : (bytes p0 b0.data.toList ⋆ _) m3)
      have h2 := sep_mono (P := bytes p1 b1.data.toList)
        (fun _ hb => by have h := bytes_to_region hb; simpa [Array.length_toList] using h)
        (by fperm h1 : (bytes p1 b1.data.toList ⋆ _) m3)
      dsimp only [Frest, RtMeta, Ff]; framecalc using h2
    exact hFreeB1B0 rgs2 m3 hm3r _ fun mB hmB =>
      hOom st bagEmpty (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size) mB
        (LkDecodePreservesOn.refl _ _ _) (by rw [bagAdd_empty_left]; exact hmB)
  dsimp only; rw [ite_eq_right hpw0]
  have hreqWLe' : wReq.toNat ≤ capW := hreqWLe
  have hspW : region pw capW =
      (region pw workCap ⋆ region (pw + BitVec.ofNat 64 workCap) (capW - workCap)) :=
    (region_merge_eq (by omega) (by omega)).symm
  rw [hspW] at hm3
  refine ⟨_, by omega, by rw [hwToNat]; framecalc using hm3, fun m4 hm4 => ?_⟩
  dsimp only; rw [ite_eq_right hpw0]
  have hmFn4 : ∃ Qfn, (cell64 (tbl + idx * 40#64 + 16#64) fnPtr ⋆ Qfn) m4 :=
    ⟨_, by framecalc using hm4⟩
  obtain ⟨_, hmFn4'⟩ := hmFn4
  obtain ⟨RfnRo, hmFnRo4⟩ := rb_sep_to_roLoadMem (roMem := ro.mem) hmFn4'
  refine ⟨fnPtr, RfnRo, hmFnRo4, bin, hMem, rfl, rfl, hAddr, ?_⟩
  dsimp only [nativeBinRcSpec]
  have hzData : (zeroByteArray workCap).data.toList = List.replicate workCap 0 := by
    simp [zeroByteArray]
  have hNoWrap3 : ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList),
      (pw, (zeroByteArray workCap).data.toList)] := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp [zeroByteArray] <;> omega
  refine ⟨b0, b1, workCap, hwp,
    MultiHeapInv rt rgs3 (((w.live.insert p0 cap0).insert p1 cap1).insert pw capW) ⋆
    region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
    region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆
    region (pw + BitVec.ofNat 64 workCap) (capW - workCap) ⋆ Frest,
    rfl, rfl, rfl, hp0, hp1, hpw0, by omega, hfit, hwLe, hNoWrap3,
    by rw [hzData]; dsimp only [Frest, RtMeta, Ff]; framecalc using hm4, fun m5 hm5 => ?_⟩
  have hmgW := sf_region_merge (a := pw) (n₁ := workCap) (n₂ := capW - workCap) (by omega)
    (by fperm hm5)
  rw [Nat.add_sub_of_le (by omega)] at hmgW
  refine ⟨rgs3, ((w.live.insert p0 cap0).insert p1 cap1).insert pw capW,
    region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
    region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Frest, ?_⟩
  rw [ite_eq_right hpw0]
  refine ⟨capW, AllocMap.insert_self _ _ _, by framecalc using hmgW, fun rgs4 m6 _ hm6 => ?_⟩
  rw [g4m_allocMap_erase_insert ((w.live.insert p0 cap0).insert p1 cap1) pw capW hlvW] at hm6
  exact hFreeB1B0 rgs4 m6 (by framecalc using hm6) _ fun m7 hm7 =>
    ⟨u64H, lkDecodeModel.inv rt st roots ⋆
      cell64 (tbl + idx * 40#64 + 16#64) fnPtr ⋆
      cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
      cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F,
      by framecalc using hm7,
      lkSfNbMkU64Expr_decode_total_safe
        (F := cell64 (tbl + idx * 40#64 + 16#64) fnPtr ⋆
          cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
          cell64 (nctx + 72#64) u64H ⋆ cell64 trBuf idx ⋆ cell64 (trBuf + 8#64) b0N ⋆
          cell64 (trBuf + 16#64) b1N ⋆ cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
          cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
          cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F)
        hHead hrH (by framecalc using hm7)
        (fun st' ex' m8 hpr8 hm8 => by
          dsimp only; rw [ite_eq_left rfl]
          exact hOom st' ex' (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size) m8 hpr8
            (by framecalc using hm8))
        (fun outE st' m8 hout0 hpr8 houtDen hm8 => by
          dsimp only; rw [ite_eq_right hout0]
          have hToNat : (evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp).toBitVec.toNat =
              (evalNativeBinRc bin.unit.mod bin.fn b0 b1 workCap hwp).toNat := rfl
          rw [hToNat] at houtDen
          exact hOk outE st' m8 hout0 hpr8 houtDen (by framecalc using hm8))⟩

end

#assert_std3 SfNativeBinTrigsMem
#assert_std3 sfNativeBinTrigsMem_split
#assert_std3 SfNativeBinTableMem
#assert_std3 rb_sep_to_roLoadMem
#assert_std3 lkSfNbRecognizeTrigger_decode_rooted_total_safe
#assert_std3 lkSfNbRunBin_decode_mem_total_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
