/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExpr
public import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# General Read-Only `Std3CleanAxiom` & Live `lk_nat_beq`/`lk_name_eq` WPs
(`SingleFile/UnivArenaSnapWpCleanAx`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`,
`100%` `#assert_std3`) compiled-C0 FrameCalc WPs lifted into `sfCanonΓL1 lkSfRtLiveMod ro` with
**ZERO**
`LkHeapMpzBounded` and **ZERO** `Sort 0/1` restrictions:
1. Live read-only `lk_nat_beq` and `lk_name_eq` for arbitrary `LiveNatIn` / `LiveNameIn`.
2. All 16 functions of `Env/Std3CleanCacheC0.lean:lkStd3CleanAxiom_fns` (`lk_sc_str_eq_packed` ..
   `lk_sc_cinfo_is_safe_decl`) over arbitrary live `LkString`/`LkName`/`LkLevel`/`LkExpr`/
   `LkConstInfo`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanAx

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
  hiding sfCanonΓL1_has_obj_tag sfCanonΓL1_has_ctor_get
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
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
    throwError "SingleFile.UnivArenaSnapWpCleanAx leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1

private theorem list_sub_filt_ax {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : xs = ys.filter p) : List.Sublist xs ys := by
  rw [h]; exact List.filter_sublist

private theorem lkNameMod_sub_core_ax : List.Sublist lkNameMod.fns lkCoreFullMod.fns := by
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod]
  exact (((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))).trans
    (((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))

private theorem scAx_sub_rtCoreEnv {core ax : List Fn}
    (hCore : List.Sublist core lkCoreFullMod.fns)
    (hAx : List.Sublist ax lkStd3CleanAxiom_fns) :
    List.Sublist (core ++ ax) lkSfRtCoreEnv_fns := by
  have hSc : List.Sublist ax lkStd3CleanCache_fns := by
    dsimp only [lkStd3CleanCache_fns]
    exact (hAx.trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _)
  have hPre : List.Sublist core
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns) :=
    ((hCore.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)).trans
      (List.sublist_append_left _ _)
  dsimp only [lkSfRtCoreEnv_fns]
  exact (hPre.append hSc).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))))

private theorem lkCore_obj_nm_sub {o nm : List Fn}
    (ho : List.Sublist o lkObj_fns) (hn : List.Sublist nm lkName_fns) :
    List.Sublist (o ++ nm) lkCoreFullMod.fns := by
  simpa only [List.nil_append, List.append_nil] using
    lkCore_sub_of_parts (List.nil_sublist _) ho hn (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)

private theorem bytes_singleton_eq_cell8 (p : BitVec 64) (b : UInt8) :
    bytes p [b] = cell (t := i8) p b.toBitVec := by
  have hEq : Int.toBytes 1 b.toBitVec.toInt = [b] := by
    have h1 := LeanQbe.T.FC.int_toBytes_1_eq_bv_toInt (b.toNat : Int)
    have h2 : BitVec.ofInt 8 (b.toNat : Int) = b.toBitVec := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofInt]
      have hlt : b.toNat < 2 ^ 8 := b.toBitVec.isLt
      have hmod : ((b.toNat : Int) % (2 ^ 8 : Nat)).toNat = b.toNat := by omega
      exact hmod)
    rw [h2] at h1
    exact h1.symm.trans (toBytes_u8 b)
  funext mx
  change ([b].At p = mx) = ((Int.toBytes 1 b.toBitVec.toInt).At p = mx)
  rw [hEq]

private theorem liveCtor_tag_cell {rt p : BitVec 64} {H : LkHeapMap} {t : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p t objs sc)
    (htLt : t < 256) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ (p &&& 1#64) = 0#64 ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag = BitVec.ofNat 8 t ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m := by
  obtain ⟨hdr, F, ht, _, _, hmC⟩ := liveCtor_sep hinv hc
  refine ⟨hc.1, hc.2.1, (isTaggedScalar_false_iff_and1_eq p).mp hc.2.1, hdr, _,
    BitVec.eq_of_toNat_eq (by rw [ht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htLt]), by fperm hmC⟩

private theorem liveCtor_u8_at {rt p : BitVec 64} {H : LkHeapMap} {t : Nat}
    {objs : List (BitVec 64)} {b : UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p t objs [b])
    (hfit : 8 + objs.length * 8 < 2 ^ 32) :
    ∃ R, (cell (t := i8) (p + 8#64 + (BitVec.ofNat 32 (objs.length * 8)).setWidth 64)
      b.toBitVec ⋆ R) m := by
  obtain ⟨hdr, F, _, _, _, hmC⟩ := liveCtor_sep hinv hc
  have haddr : p + BitVec.ofNat 64 (8 + objs.length * 8) =
      p + 8#64 + (BitVec.ofNat 32 (objs.length * 8)).setWidth 64 := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    omega
  rw [bytes_singleton_eq_cell8, haddr] at hmC
  exact ⟨_, by fperm hmC⟩

private theorem liveStr_byte_at {rt s : BitVec 64} {H : LkHeapMap} {bs : List UInt8} {m : Mem 64}
    {i : BitVec 64} (hinv : LkLiveHeapInv rt H m) (hs : LiveStrIn H s bs)
    (hi : i.toNat < bs.length + 1) :
    ∃ (b : UInt8) (R : Mem 64 → Prop),
      (cell (t := i8) (s + 32#64 + i) b.toBitVec ⋆ R) m := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hslt, hmS⟩ := liveStr_props_e hinv hs
  have hlen : (bs ++ [(0 : UInt8)]).length = bs.length + 1 := by simp
  have hsp : bs ++ [(0 : UInt8)] = (bs ++ [(0 : UInt8)]).take i.toNat ++
      ((bs ++ [(0 : UInt8)])[i.toNat]'(by omega) :: (bs ++ [(0 : UInt8)]).drop (i.toNat + 1)) := by
    have h0 := (List.take_append_drop i.toNat (bs ++ [(0 : UInt8)])).symm
    rw [List.drop_eq_getElem_cons (by omega)] at h0; exact h0
  have htl : ((bs ++ [(0 : UInt8)]).take i.toNat).length = i.toNat := by
    rw [List.length_take]; omega
  have h1 := bytes_append_split (s + 32#64) ((bs ++ [(0 : UInt8)]).take i.toNat)
    ((bs ++ [(0 : UInt8)])[i.toNat]'(by omega) :: (bs ++ [(0 : UInt8)]).drop (i.toNat + 1))
    i.toNat htl (by rw [← hsp, hlen]; omega)
  have hbvI : BitVec.ofNat 64 i.toNat = i := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt])
  rw [hsp, h1, hbvI] at hmS
  have h2 := bytes_append_split (s + 32#64 + i) [(bs ++ [(0 : UInt8)])[i.toNat]'(by omega)]
    ((bs ++ [(0 : UInt8)]).drop (i.toNat + 1)) 1 rfl (by
      have := List.length_drop (i := i.toNat + 1) (l := bs ++ [(0 : UInt8)])
      simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
      omega)
  change bytes (s + 32#64 + i) ((bs ++ [(0 : UInt8)])[i.toNat]'(by omega) ::
    (bs ++ [(0 : UInt8)]).drop (i.toNat + 1)) = _ at h2
  rw [h2, bytes_singleton_eq_cell8] at hmS
  exact ⟨(bs ++ [(0 : UInt8)])[i.toNat]'(by omega), _, by fperm hmS⟩

private theorem bv64_mul8_eq_ax {i : BitVec 64} (hi : i.toNat * 8 < 2 ^ 64) :
    i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi]

private theorem tag_ne_of_setWidth {t k : BitVec 8}
    (hne : t ≠ k) : t.setWidth 32 ≠ k.setWidth 32 := fun h => hne (BitVec.eq_of_toNat_eq (by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := t.isLt; omega),
    Nat.mod_eq_of_lt (by have := k.isLt; omega)] at h1; exact h1))

private theorem liveExpr_tag_and_hdr {rt e : BitVec 64} {H : LkHeapMap} {ex : LkExpr} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e ex) :
    e ≠ 0#64 ∧ isTaggedScalar e = false ∧ (e &&& 1#64) = 0#64 ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr e hdr ⋆ R) m ∧
      (hdr.tag = 0#8 ↔ ∃ i, ex = .bvar i) ∧
      (hdr.tag = 3#8 ↔ ∃ u, ex = .sort u) ∧
      (hdr.tag = 4#8 ↔ ∃ nm us, ex = .const nm us) ∧
      (hdr.tag = 5#8 ↔ ∃ f a, ex = .app f a) ∧
      (hdr.tag = 7#8 ↔ ∃ n d b bi, ex = .forallE n d b bi) := by
  obtain ⟨he0, hens, hdr, objs, sc, R, hc, _, _, _, _, hmE⟩ := liveExpr_base_e hinv he
  have htagEq : ∀ {t : Nat} {os : List (BitVec 64)} {s : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty e t os s → hdr.tag = BitVec.ofNat 8 t := by
    intro t os s hc0
    rcases hc with ⟨_, _, ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hp1, _⟩⟩
    · rcases hc0 with ⟨_, _, ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp2, _⟩⟩
      · rw [ho1] at ho2; injection ho2 with hEq; subst hEq
        exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
      · cases hp2
    · cases hp1
  have htOf : hdr.tag = match ex with
      | .bvar _ => 0#8 | .fvar _ => 1#8 | .mvar _ => 2#8 | .sort _ => 3#8
      | .const _ _ => 4#8 | .app _ _ => 5#8 | .lam _ _ _ _ => 6#8 | .forallE _ _ _ _ => 7#8
      | .letE _ _ _ _ _ => 8#8 | .lit _ => 9#8 | .mdata _ _ => 10#8 | .proj _ _ _ => 11#8 := by
    cases ex with
    | bvar _ => obtain ⟨_, hc0, _⟩ := he; exact htagEq hc0
    | fvar _ => obtain ⟨_, hc0, _⟩ := he; exact htagEq hc0
    | mvar _ => obtain ⟨_, hc0, _⟩ := he; exact htagEq hc0
    | sort _ => obtain ⟨_, hc0, _⟩ := he; exact htagEq hc0
    | const _ _ => obtain ⟨_, _, hc0, _⟩ := he; exact htagEq hc0
    | app _ _ => obtain ⟨_, _, hc0, _⟩ := he; exact htagEq hc0
    | lam _ _ _ _ => obtain ⟨_, _, _, hc0, _⟩ := he; exact htagEq hc0
    | forallE _ _ _ _ => obtain ⟨_, _, _, hc0, _⟩ := he; exact htagEq hc0
    | letE _ _ _ _ _ => obtain ⟨_, _, _, _, hc0, _⟩ := he; exact htagEq hc0
    | lit _ => obtain ⟨_, hc0, _⟩ := he; exact htagEq hc0
    | mdata _ _ => obtain ⟨_, _, hc0, _⟩ := he; exact htagEq hc0
    | proj _ _ _ => obtain ⟨_, _, _, hc0, _⟩ := he; exact htagEq hc0
  refine ⟨he0, hens, (isTaggedScalar_false_iff_and1_eq e).mp hens, hdr, _, by fperm hmE,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    (cases ex <;> simp [htOf])

private theorem liveName_tag_and_hdr {rt p : BitVec 64} {H : LkHeapMap} {nm : LkName} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hn : LiveNameIn H p nm) :
    p ≠ 0#64 ∧
    (nm = .anonymous → p = 1#64) ∧
    (∀ pre bs, nm = .str pre bs →
      isTaggedScalar p = false ∧ (p &&& 1#64) = 0#64 ∧
      ∃ (hdr : LeanObjHdr) (pp sp : BitVec 64) (Rh R0 R1 : Mem 64 → Prop),
        hdr.tag = 1#8 ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧
        (cell64 (p + 8#64) pp ⋆ R0) m ∧ (cell64 (p + 16#64) sp ⋆ R1) m ∧
        LiveNameIn H pp pre ∧ LiveStrIn H sp bs) ∧
    (∀ pre k, nm = .num pre k →
      isTaggedScalar p = false ∧ (p &&& 1#64) = 0#64 ∧
      ∃ (hdr : LeanObjHdr) (pp np : BitVec 64) (Rh R0 R1 : Mem 64 → Prop),
        hdr.tag = 2#8 ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧
        (cell64 (p + 8#64) pp ⋆ R0) m ∧ (cell64 (p + 16#64) np ⋆ R1) m ∧
        LiveNameIn H pp pre ∧ LiveNatIn H np k) := by
  cases nm with
  | anonymous =>
    rw [LiveNameIn, LkName.Realizes] at hn; subst hn
    exact ⟨by decide, fun _ => rfl, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  | str pre bs =>
    rcases hn with ⟨pp, sp, hc, hpre, hs⟩
    obtain ⟨hp0, hpns, hpand, hdr, Rh, htag, hmH⟩ := liveCtor_tag_cell hinv hc (by decide)
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
    refine ⟨hp0, (fun h => by cases h), (fun _ _ hEq => ?_), (fun _ _ h => by cases h)⟩
    injection hEq with h1 h2; subst h1 h2
    exact ⟨hpns, hpand, hdr, pp, sp, Rh, R0, R1, htag, hmH, by simpa using hR0,
      by simpa [show 8 + 1 * 8 = 16 by decide] using hR1, hpre, hs⟩
  | num pre k =>
    rcases hn with ⟨pp, np, hc, hpre, hk⟩
    obtain ⟨hp0, hpns, hpand, hdr, Rh, htag, hmH⟩ := liveCtor_tag_cell hinv hc (by decide)
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
    refine ⟨hp0, (fun h => by cases h), (fun _ _ h => by cases h), (fun _ _ hEq => ?_)⟩
    injection hEq with h1 h2; subst h1 h2
    exact ⟨hpns, hpand, hdr, pp, np, Rh, R0, R1, htag, hmH, by simpa using hR0,
      by simpa [show 8 + 1 * 8 = 16 by decide] using hR1, hpre, hk⟩

private theorem liveLevel_tag_and_hdr {rt p : BitVec 64} {H : LkHeapMap} {u : LkLevel} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hu : LiveLevelIn H p u) :
    p ≠ 0#64 ∧
    (u = .zero → p = 1#64) ∧
    (∀ u', u = .succ u' →
      isTaggedScalar p = false ∧ (p &&& 1#64) = 0#64 ∧
      ∃ (hdr : LeanObjHdr) (up : BitVec 64) (Rh R0 : Mem 64 → Prop),
        hdr.tag = 1#8 ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧
        (cell64 (p + 8#64) up ⋆ R0) m ∧ LiveLevelIn H up u') ∧
    (∀ u1 u2, u = .max u1 u2 →
      isTaggedScalar p = false ∧ (p &&& 1#64) = 0#64 ∧
      ∃ (hdr : LeanObjHdr) (p1 p2 : BitVec 64) (Rh R0 R1 : Mem 64 → Prop),
        hdr.tag = 2#8 ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧
        (cell64 (p + 8#64) p1 ⋆ R0) m ∧ (cell64 (p + 16#64) p2 ⋆ R1) m ∧
        LiveLevelIn H p1 u1 ∧ LiveLevelIn H p2 u2) ∧
    (∀ u1 u2, u = .imax u1 u2 →
      isTaggedScalar p = false ∧ (p &&& 1#64) = 0#64 ∧
      ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
        hdr.tag = 3#8 ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m) ∧
    (∀ nm, u = .param nm →
      isTaggedScalar p = false ∧ (p &&& 1#64) = 0#64 ∧
      ∃ (hdr : LeanObjHdr) (np : BitVec 64) (Rh R0 : Mem 64 → Prop),
        hdr.tag = 4#8 ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧
        (cell64 (p + 8#64) np ⋆ R0) m ∧ LiveNameIn H np nm) ∧
    (∀ nm, u = .mvar nm →
      isTaggedScalar p = false ∧ (p &&& 1#64) = 0#64 ∧
      ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
        hdr.tag = 5#8 ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m) := by
  cases u with
  | zero =>
    rw [LiveLevelIn, LkLevel.Realizes] at hu; subst hu
    exact ⟨by decide, fun _ => rfl, (fun _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | succ u' =>
    rcases hu with ⟨up, hc, hu'⟩
    obtain ⟨hp0, hpns, hpand, hdr, Rh, htag, hmH⟩ := liveCtor_tag_cell hinv hc (by decide)
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    refine ⟨hp0, (fun h => by cases h), (fun _ hEq => ?_), (fun _ _ h => by cases h),
      (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    injection hEq with h1; subst h1
    exact ⟨hpns, hpand, hdr, up, Rh, R0, htag, hmH, by simpa using hR0, hu'⟩
  | max u1 u2 =>
    rcases hu with ⟨p1, p2, hc, h1, h2⟩
    obtain ⟨hp0, hpns, hpand, hdr, Rh, htag, hmH⟩ := liveCtor_tag_cell hinv hc (by decide)
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
    refine ⟨hp0, (fun h => by cases h), (fun _ h => by cases h), (fun _ _ hEq => ?_),
      (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    injection hEq with e1 e2; subst e1 e2
    exact ⟨hpns, hpand, hdr, p1, p2, Rh, R0, R1, htag, hmH, by simpa using hR0,
      by simpa [show 8 + 1 * 8 = 16 by decide] using hR1, h1, h2⟩
  | imax u1 u2 =>
    rcases hu with ⟨_, _, hc, _, _⟩
    obtain ⟨hp0, hpns, hpand, hdr, Rh, htag, hmH⟩ := liveCtor_tag_cell hinv hc (by decide)
    exact ⟨hp0, (fun h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ _ => ⟨hpns, hpand, hdr, Rh, htag, hmH⟩), (fun _ h => by cases h),
      (fun _ h => by cases h)⟩
  | param nm =>
    rcases hu with ⟨np, hc, hnm⟩
    obtain ⟨hp0, hpns, hpand, hdr, Rh, htag, hmH⟩ := liveCtor_tag_cell hinv hc (by decide)
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    refine ⟨hp0, (fun h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ h => by cases h), (fun _ hEq => ?_), (fun _ h => by cases h)⟩
    injection hEq with h1; subst h1
    exact ⟨hpns, hpand, hdr, np, Rh, R0, htag, hmH, by simpa using hR0, hnm⟩
  | mvar nm =>
    rcases hu with ⟨_, hc, _⟩
    obtain ⟨hp0, hpns, hpand, hdr, Rh, htag, hmH⟩ := liveCtor_tag_cell hinv hc (by decide)
    exact ⟨hp0, (fun h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ h => by cases h), (fun _ h => by cases h),
      (fun _ _ => ⟨hpns, hpand, hdr, Rh, htag, hmH⟩)⟩

private theorem liveList_cases {α : Type} {Rel : α → BitVec 64 → Prop}
    {rt p : BitVec 64} {H : LkHeapMap} {xs : List α} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (hl : LkListRealizes H LkPersistMap.empty Rel xs p) :
    (xs = [] ∧ p = 1#64) ∨
    (∃ hd tl hp tp hdr Rh R0 R1,
      xs = hd :: tl ∧ p ≠ 0#64 ∧ isTaggedScalar p = false ∧ (p &&& 1#64) = 0#64 ∧
      hdr.tag = 1#8 ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧
      (cell64 (p + 8#64) hp ⋆ R0) m ∧ (cell64 (p + 16#64) tp ⋆ R1) m ∧
      Rel hd hp ∧ LkListRealizes H LkPersistMap.empty Rel tl tp) := by
  cases xs with
  | nil => exact Or.inl ⟨rfl, hl⟩
  | cons hd tl =>
    rcases hl with ⟨hp, tp, hc, hhd, htl⟩
    obtain ⟨hp0, hpns, hpand, hdr, Rh, htag, hmH⟩ := liveCtor_tag_cell hinv hc (by decide)
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
    exact Or.inr ⟨hd, tl, hp, tp, hdr, Rh, R0, R1, rfl, hp0, hpns, hpand, htag, hmH,
      by simpa using hR0, by simpa [show 8 + 1 * 8 = 16 by decide] using hR1, hhd, htl⟩

private theorem liveExpr_unwrap_app {rt e : BitVec 64} {H : LkHeapMap} {f a : LkExpr} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e (.app f a)) :
    ∃ (fp ap : BitVec 64) (R0 R1 : Mem 64 → Prop),
      (cell64 (e + 8#64) fp ⋆ R0) m ∧ (cell64 (e + 16#64) ap ⋆ R1) m ∧
      LiveExprIn H fp f ∧ LiveExprIn H ap a := by
  rcases he with ⟨fp, ap, hc, hf, ha⟩
  obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
  obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
  exact ⟨fp, ap, R0, R1, by simpa using hR0, by simpa [show 8 + 1 * 8 = 16 by decide] using hR1,
    hf, ha⟩

private theorem liveExpr_unwrap_forallE {rt e : BitVec 64} {H : LkHeapMap}
    {n : LkName} {dom body : LkExpr} {bi : LkBinderInfo} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e (.forallE n dom body bi)) :
    ∃ (dp bp : BitVec 64) (R1 R2 : Mem 64 → Prop),
      (cell64 (e + 16#64) dp ⋆ R1) m ∧ (cell64 (e + 24#64) bp ⋆ R2) m ∧
      LiveExprIn H dp dom ∧ LiveExprIn H bp body := by
  rcases he with ⟨_, dp, bp, hc, _, hdom, hbody⟩
  obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
  obtain ⟨R2, hR2⟩ := liveCtor_field_cell64 hinv hc (i := 2) (by simp)
  exact ⟨dp, bp, R1, R2, by simpa [show 8 + 1 * 8 = 16 by decide] using hR1,
    by simpa [show 8 + 2 * 8 = 24 by decide] using hR2, hdom, hbody⟩

private theorem liveExpr_unwrap_const {rt e : BitVec 64} {H : LkHeapMap}
    {nm : LkName} {us : List LkLevel} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e (.const nm us)) :
    ∃ (np usp : BitVec 64) (R0 R1 : Mem 64 → Prop),
      (cell64 (e + 8#64) np ⋆ R0) m ∧ (cell64 (e + 16#64) usp ⋆ R1) m ∧
      LiveNameIn H np nm ∧
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty)
        us usp := by
  rcases he with ⟨np, usp, hc, hnm, hus, _⟩
  obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
  obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
  exact ⟨np, usp, R0, R1, by simpa using hR0, by simpa [show 8 + 1 * 8 = 16 by decide] using hR1,
    hnm, hus⟩

private theorem liveExpr_unwrap_sort {rt e : BitVec 64} {H : LkHeapMap} {u : LkLevel} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e (.sort u)) :
    ∃ (up : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (e + 8#64) up ⋆ R0) m ∧ LiveLevelIn H up u := by
  rcases he with ⟨up, hc, hu, _⟩
  obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
  exact ⟨up, R0, by simpa using hR0, hu⟩

private theorem liveExpr_unwrap_bvar {rt e : BitVec 64} {H : LkHeapMap} {i : Nat} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e (.bvar i)) :
    ∃ (ip : BitVec 64) (R0 : Mem 64 → Prop), (cell64 (e + 8#64) ip ⋆ R0) m := by
  rcases he with ⟨ip, hc, _⟩
  obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
  exact ⟨ip, R0, by simpa using hR0⟩

-- Flat non-nesting `c0_hsteps` combinators for `lk_ctor_get` & tag/null/scalar guards
private theorem wp_sc_get0 {Γ : Env} (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    {Q : Post [i32]} {X : XPost} {m : Mem 64} {p v : BitVec 64}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i32]}
    (hm : (cell64 (p + 8#64) v ⋆ R) m)
    (hK : wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call "lk_ctor_get" (as := [i64, i32]) (bs := [i64]) (.var p, .imm 0, ()) k) m := by
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  exact ⟨v, R, by simpa using hm, hK⟩

private theorem wp_sc_get1 {Γ : Env} (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    {Q : Post [i32]} {X : XPost} {m : Mem 64} {p v : BitVec 64}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i32]}
    (hm : (cell64 (p + 16#64) v ⋆ R) m)
    (hK : wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call "lk_ctor_get" (as := [i64, i32]) (bs := [i64]) (.var p, .imm 1, ()) k) m := by
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  exact ⟨v, R, by simpa [BitVec.add_assoc] using hm, hK⟩

private theorem wp_sc_get2 {Γ : Env} (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    {Q : Post [i32]} {X : XPost} {m : Mem 64} {p v : BitVec 64}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i32]}
    (hm : (cell64 (p + 24#64) v ⋆ R) m)
    (hK : wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call "lk_ctor_get" (as := [i64, i32]) (bs := [i64]) (.var p, .imm 2, ()) k) m := by
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  exact ⟨v, R, by simpa [BitVec.add_assoc] using hm, hK⟩

private theorem wp_sc_guard_expr_tag {Γ : Env} (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    {Q : Post [i32]} {X : XPost} {rt e : BitVec 64} {H : LkHeapMap} {ex : LkExpr} {m : Mem 64}
    {want : BitVec 8} {rest : Expr Val Cont [i32]}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H e ex) (hQ : ∀ rc : BitVec 32, Q (rc, ()) m)
    (hOk : ∀ hdr : LeanObjHdr, hdr.tag = want →
      (∃ R, (LeanObjHdr.bytesRep.atPtr e hdr ⋆ R) m) →
      (hdr.tag = 0#8 ↔ ∃ i, ex = .bvar i) → (hdr.tag = 3#8 ↔ ∃ u, ex = .sort u) →
      (hdr.tag = 4#8 ↔ ∃ nm us, ex = .const nm us) → (hdr.tag = 5#8 ↔ ∃ f a, ex = .app f a) →
      (hdr.tag = 7#8 ↔ ∃ n d b bi, ex = .forallE n d b bi) →
      wp Γ Q X rest m) :
    wp Γ Q X
      (.let_ ⟨.cmp .eq i64 .bool, (.var e, .imm 0, ())⟩ fun b0 =>
        .jnz (.var b0.1) (.ret (.imm 0, ()))
          (.let_ ⟨.and i64, (.var e, .imm 1, ())⟩ fun b1 =>
            .let_ ⟨.cmp .ne i64 .bool, (.var b1.1, .imm 0, ())⟩ fun b2 =>
              .jnz (.var b2.1) (.ret (.imm 0, ()))
                (.call "lk_obj_tag" (as := [i64]) (bs := [i32]) (.var e, ()) fun r =>
                  .let_ ⟨.cmp .ne i32 .bool, (.var r.1, .imm (want.setWidth 32), ())⟩ fun b3 =>
                    .jnz (.var b3.1) (.ret (.imm 0, ())) rest))) m := by
  obtain ⟨he0, hens, heand, hdr, Rh, hmH, h0, h3, h4, h5, h7⟩ := liveExpr_tag_and_hdr hinv he
  c0_hsteps
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by simp [hens])]; refine ⟨hdr, Rh, hmH, ?_⟩
  by_cases ht : hdr.tag = want
  · rw [ht]; c0_hsteps; exact hOk hdr ht ⟨Rh, hmH⟩ h0 h3 h4 h5 h7
  · have hne := tag_ne_of_setWidth ht; c0_hsteps; exact hQ 0#32

private theorem wp_sc_guard_call0 {Γ : Env} {fn : Sym} {as : List Ty} {S : Spec as [i32]}
    (hFn : Γ.Has fn S) {Q : Post [i32]} {m : Mem 64}
    {args : Tup (Arg Val) as} {rest : Expr Val Cont [i32]}
    (hQ : ∀ rc : BitVec 32, Q (rc, ()) m)
    (hCall : S (vals args) m (fun (_, ()) m' => m' = m) (fun _ _ _ _ => False))
    (hMono : ∀ xs m' P1 P2, S xs m' P1 (fun _ _ _ _ => False) →
      (∀ r m'', P1 r m'' → P2 r m'') → S xs m' P2 (fun _ _ _ _ => False))
    (hOk : wp Γ Q (fun _ _ _ _ => False) rest m) :
    wp Γ Q (fun _ _ _ _ => False) (.call fn (as := as) (bs := [i32]) args fun r =>
      .let_ ⟨.cmp .eq i32 .bool, (.var r.1, .imm 0, ())⟩ fun b =>
        .jnz (.var b.1) (.ret (.imm 0, ())) rest) m := by
  apply wp_call_of_spec; apply hFn
  refine hMono _ _ _ _ hCall fun ⟨r, ⟨⟩⟩ m' hm' => ?_
  subst hm'; by_cases hr : r = 0#32
  · subst hr; c0_hsteps; exact hQ 0#32
  · c0_hsteps; exact hOk

public section

/-! ## 1. Live Read-Only `lk_nat_beq` & `lk_name_eq` (`0` `LkHeapMpzBounded`) -/

/-- Read-only termination spec for `lk_nat_beq` on arbitrary `LiveNatIn` (no mpz bound). -/
@[expose] def sfNatBeqLiveRoSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (na nb : Nat),
      LkLiveHeapInv rt H m ∧ LiveNatIn H a na ∧ LiveNatIn H b nb ∧
      ∀ rc : BitVec 64, Q (rc, ()) m

theorem lk_nat_beq_liveRo_wp (Γ : Env) :
    ∀ xs m Q X, sfNatBeqLiveRoSpec xs m Q X → Func.wp Γ lk_nat_beq.body xs m Q X := by
  dsimp [lk_nat_beq]
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨rt, H, na, nb, hinv, ha, hb, hQ⟩
  unfold Func.wp lk_nat_beq_body
  by_cases hab : a = b
  · subst hab; c0_hsteps; exact hQ 1#64
  by_cases hsa : isTaggedScalar a = true
  · have ha1 : (a &&& 1#64) ≠ 0#64 := by unfold isTaggedScalar at hsa; exact bne_iff_ne.mp hsa
    c0_hsteps; exact hQ 0#64
  by_cases hsb : isTaggedScalar b = true
  · have hb1 : (b &&& 1#64) ≠ 0#64 := by unfold isTaggedScalar at hsb; exact bne_iff_ne.mp hsb
    have ha0 : (a &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq a).mp
      (Bool.eq_false_iff.mpr hsa)
    c0_hsteps; exact hQ 0#64
  have ha0 := (isTaggedScalar_false_iff_and1_eq a).mp (Bool.eq_false_iff.mpr hsa)
  have hb0 := (isTaggedScalar_false_iff_and1_eq b).mp (Bool.eq_false_iff.mpr hsb)
  obtain ⟨_, _, _, msA, mdA, limbsA, RA, _, _, _, hmsA, hmA⟩ :=
    liveMpz_props_e hinv ha (Bool.eq_false_iff.mpr hsa)
  obtain ⟨_, _, _, msB, mdB, limbsB, RB, _, _, _, hmsB, hmB⟩ :=
    liveMpz_props_e hinv hb (Bool.eq_false_iff.mpr hsb)
  obtain ⟨RSzA, hmSzA⟩ : ∃ R, (cell (t := i32) (a + 12#64) msA ⋆ R) m := ⟨_, by fperm hmA⟩
  obtain ⟨RSzB, hmSzB⟩ : ∃ R, (cell (t := i32) (b + 12#64) msB ⋆ R) m := ⟨_, by fperm hmB⟩
  obtain ⟨RDA, hmDA⟩ : ∃ R, (cell64 (a + 16#64) mdA ⋆ R) m := ⟨_, by fperm hmA⟩
  obtain ⟨RDB, hmDB⟩ : ∃ R, (cell64 (b + 16#64) mdB ⋆ R) m := ⟨_, by fperm hmB⟩
  have hArrAB := And.intro hmA hmB; clear hmA hmB
  by_cases hmsNe : msA.zeroExtend 64 ≠ msB.zeroExtend 64
  · clear hArrAB; sym => fsteps_nogrp
  have hmsEq : msA.zeroExtend 64 = msB.zeroExtend 64 := Decidable.of_not_not hmsNe
  have hnaLen : (msA.zeroExtend 64).toNat = limbsA.length := by
    rw [BitVec.toNat_setWidth, hmsA, Nat.mod_eq_of_lt (by have := msA.isLt; omega)]
  have hnbLen : (msB.zeroExtend 64).toNat = limbsB.length := by
    rw [BitVec.toNat_setWidth, hmsB, Nat.mod_eq_of_lt (by have := msB.isLt; omega)]
  have hEqLen : limbsA.length = limbsB.length := by
    have h1 := congrArg BitVec.toNat hmsEq; omega
  sym => fsteps_nogrp; ftactic =>
    clear hmSzA hmSzB hmDA hmDB
    refine wp_while_record (ts := [i64]) (α := BitVec 64)
      (fun i => (i, ())) (fun i => limbsA.length - i.toNat)
      (fun i => i.toNat ≤ limbsA.length) (fun _ => Eq m) emp
      (fun _L hL => hL 0#64 m (Nat.zero_le _) (by rw [sep_emp]))
      fun _L i m1 hle hm1 ih => ?_
    rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hle ⊢
    by_cases hlt : i.toNat < limbsA.length
    · have hult : i.ult (msA.zeroExtend 64) = true := by
        unfold BitVec.ult; rw [hnaLen]; exact decide_eq_true hlt
      have hfitA : limbsA.length * 8 < 2 ^ 64 := by have := msA.isLt; omega
      have hfitB : limbsB.length * 8 < 2 ^ 64 := by omega
      obtain ⟨RAi, hAi⟩ := array64_cell_at_e (i := i.toNat) hlt hfitA (by fperm hArrAB.1)
      obtain ⟨RBi, hBi⟩ := array64_cell_at_e (i := i.toNat) (by omega) hfitB (by fperm hArrAB.2)
      rw [← bv64_mul8_eq_ax (by omega)] at hAi hBi
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := msA.isLt; omega)]
      have hnext := ih (i + 1#64) m (by omega) (by omega) (by rw [sep_emp])
      sym => fsteps_nogrp <;> ftactic => first | exact hQ _ | exact hnext
    · have hult : i.ult (msA.zeroExtend 64) = false := by
        unfold BitVec.ult; rw [hnaLen]; exact decide_eq_false hlt
      clear ih; sym => fsteps_nogrp

theorem sfCanonΓL1_has_nat_beq_liveRo (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_nat_beq" sfNatBeqLiveRoSpec := by
  have hMpz : List.Sublist [lk_nat_beq] lkMpz_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_nat_beq") rfl
  have hNm : List.Sublist [lk_nat_beq] lkNameMod.fns := by
    dsimp only [lkNameMod, lkMpzBridgeMod]
    exact hMpz.trans ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
  exact sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_nat_beq)
    (by simpa only [List.append_nil, List.nil_append] using
      scAx_sub_rtCoreEnv (hNm.trans lkNameMod_sub_core_ax) (List.nil_sublist _))
    (by t_kernel_rfl) lk_nat_beq_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_nat_beq_liveRo_wp _ xs m Q _ hs)

private def sfNameDepth : LkName → Nat
  | .anonymous => 0
  | .str p _ => sfNameDepth p + 1
  | .num p _ => sfNameDepth p + 1

/-- Read-only termination spec for `lk_name_eq` on arbitrary `LiveNameIn` (no mpz bound). -/
@[expose] def sfNameEqLiveRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (na nb : LkName),
      LkLiveHeapInv rt H m ∧ LiveNameIn H a na ∧ LiveNameIn H b nb ∧
      ∀ rc : BitVec 32, Q (rc, ()) m

private theorem bytes_scalarToBytes64_eq_cell64 (a v : BitVec 64) :
    bytes a (scalarToBytes i64 v) = cell64 a v := rfl

private theorem sfNameEq_mkHash {rt p : BitVec 64} {H : LkHeapMap} {nm : LkName} {m : Mem 64}
    {K : Post [i64]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hn : LiveNameIn H p nm) (hK : ∀ h, K (h, ()) m) :
    lkNameHashSpec (p, ()) m K X := by
  dsimp only [lkNameHashSpec]
  cases nm with
  | anonymous =>
    rw [LiveNameIn, LkName.Realizes] at hn; subst hn
    rw [ite_eq_left (by decide)]; exact hK _
  | str pre bs =>
    rcases hn with ⟨pp, sp, hc, _, _⟩
    obtain ⟨_, F, _, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [show 8 + [pp, sp].length * 8 = 24 from rfl, bytes_scalarToBytes64_eq_cell64] at hmC
    rw [ite_eq_right (by simp [hc.2.1])]
    exact ⟨(LkName.str pre bs).hash, _, by fperm hmC, hK _⟩
  | num pre k =>
    rcases hn with ⟨pp, np, hc, _, _⟩
    obtain ⟨_, F, _, _, _, hmC⟩ := liveCtor_sep hinv hc
    rw [show 8 + [pp, np].length * 8 = 24 from rfl, bytes_scalarToBytes64_eq_cell64] at hmC
    rw [ite_eq_right (by simp [hc.2.1])]
    exact ⟨(LkName.num pre k).hash, _, by fperm hmC, hK _⟩

private theorem sfNameEq_mkTag {rt p : BitVec 64} {H : LkHeapMap} {nm : LkName} {m : Mem 64}
    {K : Post [i32]} {X : XPost}
    (hinv : LkLiveHeapInv rt H m) (hn : LiveNameIn H p nm)
    (hK : K (match nm with | .anonymous => 0#32 | .str _ _ => 1#32 | .num _ _ => 2#32, ()) m) :
    lkObjTagSpec (p, ()) m K X := by
  dsimp only [lkObjTagSpec]
  cases nm with
  | anonymous =>
    rw [LiveNameIn, LkName.Realizes] at hn; subst hn
    rw [ite_eq_left (by decide)]; exact hK
  | str _ _ =>
    obtain ⟨_, _, hS, _⟩ := liveName_tag_and_hdr hinv hn
    obtain ⟨hns, _, hdr, _, _, Rh, _, _, ht, hmH, _⟩ := hS _ _ rfl
    rw [ite_eq_right (by simp [hns])]; refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; exact hK
  | num _ _ =>
    obtain ⟨_, _, _, hN⟩ := liveName_tag_and_hdr hinv hn
    obtain ⟨hns, _, hdr, _, _, Rh, _, _, ht, hmH, _⟩ := hN _ _ rfl
    rw [ite_eq_right (by simp [hns])]; refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; exact hK

theorem lk_name_eq_liveRo_wp (Γ : Env)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStrEq : Γ.Has "lk_string_eq" lkStringEqSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" sfNatBeqLiveRoSpec) :
    ∀ xs m Q X, sfNameEqLiveRoSpec xs m Q X → Func.wp Γ lk_name_eq.body xs m Q X := by
  dsimp [lk_name_eq]
  rintro ⟨pool, a0, b0, ⟨⟩⟩ m Q X ⟨rt, H, na0, nb0, hinv, ha0, hb0, hQ⟩
  unfold Func.wp lk_name_eq_body
  have hQ0 : Q (0#32, ()) m := hQ 0#32
  have hQ1 : Q (1#32, ()) m := hQ 1#32
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkName × LkName)
    (fun s => (s.1, s.2.1, ())) (fun s => sfNameDepth s.2.2.1)
    (fun s => LiveNameIn H s.1 s.2.2.1 ∧ LiveNameIn H s.2.1 s.2.2.2) (fun _ => Eq m) emp
    (fun _L hL => hL (a0, b0, na0, nb0) m ⟨ha0, hb0⟩ (by rw [sep_emp]))
    fun _L ⟨a, b, na, nb⟩ m1 ⟨ha, hb⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at ha hb ⊢
  by_cases hab : a = b
  · subst hab; clear ih; sym => fsteps_nogrp; ftactic => exact hQ1
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
    refine sfNameEq_mkHash hinv ha fun haH => ?_
    apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
    refine sfNameEq_mkHash hinv hb fun hbH => ?_
    by_cases hneH : haH ≠ hbH
    · clear ih; sym => fsteps_nogrp; ftactic => exact hQ0
    have hheq : haH = hbH := Decidable.of_not_not hneH; subst hheq
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine sfNameEq_mkTag hinv ha ?_
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine sfNameEq_mkTag hinv hb ?_
      cases na with
      | anonymous =>
        cases nb with
        | anonymous => clear ih; sym => fsteps_nogrp; ftactic => exact hQ1
        | str _ _ => clear ih; sym => fsteps_nogrp; ftactic => exact hQ0
        | num _ _ => clear ih; sym => fsteps_nogrp; ftactic => exact hQ0
      | str pa sa =>
        cases nb with
        | anonymous => clear ih; sym => fsteps_nogrp; ftactic => exact hQ0
        | num _ _ => clear ih; sym => fsteps_nogrp; ftactic => exact hQ0
        | str pb sb =>
          obtain ⟨_, _, hSa, _⟩ := liveName_tag_and_hdr hinv ha
          obtain ⟨_, _, _, ppa, spa, _, R0a, R1a, _, _, h0a, h1a, hpreA, hsA⟩ := hSa _ _ rfl
          obtain ⟨_, _, hSb, _⟩ := liveName_tag_and_hdr hinv hb
          obtain ⟨_, _, _, ppb, spb, _, R0b, R1b, _, _, h0b, h1b, hpreB, hsB⟩ := hSb _ _ rfl
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state0 (α := Unit) (fun _ m2 => m = m2) ?_ ?_
            · rintro _J _ _ rfl
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ⟨ppa, R0a, by simpa using h0a, ?_⟩
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ⟨ppb, R0b, by simpa using h0b, ?_⟩
              exact ih (ppa, ppb, pa, pb) m (by simp [sfNameDepth]) ⟨hpreA, hpreB⟩ (by rw [sep_emp])
            · intro J hJ
              have hJ' : J () m := hJ () m rfl
              clear ih hJ
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ⟨spa, R1a, by simpa [BitVec.add_assoc] using h1a, ?_⟩
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ⟨spb, R1b, by simpa [BitVec.add_assoc] using h1b, ?_⟩
                apply wp_call_of_spec; apply hStrEq; dsimp only [vals, Arg.val, lkStringEqSpec]
                by_cases hsp : spa = spb
                · rw [ite_eq_left hsp]; sym => fsteps_nogrp <;> ftactic => exact hJ'
                · rw [ite_eq_right hsp]
                  refine ⟨_, _, liveStrIn_to_lkStringMemAt hinv hsA,
                    liveStrIn_to_lkStringMemAt hinv hsB, ?_⟩
                  by_cases hbe : (sa == sb) = true
                  · rw [ite_eq_left hbe]; sym => fsteps_nogrp <;> ftactic => exact hJ'
                  · rw [ite_eq_right hbe]; sym => fsteps_nogrp <;> ftactic => exact hQ0
      | num pa ka =>
        cases nb with
        | anonymous => clear ih; sym => fsteps_nogrp; ftactic => exact hQ0
        | str _ _ => clear ih; sym => fsteps_nogrp; ftactic => exact hQ0
        | num pb kb =>
          obtain ⟨_, _, _, hNa⟩ := liveName_tag_and_hdr hinv ha
          obtain ⟨_, _, _, ppa, npa, _, R0a, R1a, _, _, h0a, h1a, hpreA, hnA⟩ := hNa _ _ rfl
          obtain ⟨_, _, _, hNb⟩ := liveName_tag_and_hdr hinv hb
          obtain ⟨_, _, _, ppb, npb, _, R0b, R1b, _, _, h0b, h1b, hpreB, hnB⟩ := hNb _ _ rfl
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state0 (α := Unit) (fun _ m2 => m = m2) ?_ ?_
            · rintro _J _ _ rfl
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ⟨ppa, R0a, by simpa using h0a, ?_⟩
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ⟨ppb, R0b, by simpa using h0b, ?_⟩
              exact ih (ppa, ppb, pa, pb) m (by simp [sfNameDepth]) ⟨hpreA, hpreB⟩ (by rw [sep_emp])
            · intro J hJ
              have hJ' : J () m := hJ () m rfl
              clear ih hJ
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ⟨npa, R1a, by simpa [BitVec.add_assoc] using h1a, ?_⟩
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ⟨npb, R1b, by simpa [BitVec.add_assoc] using h1b, ?_⟩
                apply wp_call_of_spec; apply hNatBeq; dsimp only [vals, Arg.val, sfNatBeqLiveRoSpec]
                refine ⟨rt, H, ka, kb, hinv, hnA, hnB, fun rc => ?_⟩
                by_cases hrc : rc = 0#64
                · subst hrc; sym => fsteps_nogrp <;> ftactic => exact hQ0
                · sym => fsteps_nogrp <;> ftactic => exact hJ'

theorem sfCanonΓL1_has_name_eq_liveRo (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_eq" sfNameEqLiveRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hMpz : List.Sublist [lk_nat_beq] lkMpz_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_nat_beq") rfl
  have hNm : List.Sublist [lk_string_eq, lk_name_hash, lk_name_eq] lkName_fns :=
    list_sub_filt_ax (fun (f : Fn) =>
      f.name == "lk_string_eq" || f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have h1 : List.Sublist ([lk_obj_tag, lk_ctor_get] ++ [lk_nat_beq]) lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    have hL := (List.nil_sublist c0MultiHeapMod.fns).append (List.nil_sublist lkMpzLimbPrims)
    simpa only [List.nil_append] using (hL.append hObj).append hMpz
  have hCore : List.Sublist
      [lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_string_eq, lk_name_hash, lk_name_eq]
      lkCoreFullMod.fns := by
    have h2 : List.Sublist
        (([lk_obj_tag, lk_ctor_get] ++ [lk_nat_beq]) ++ [lk_string_eq, lk_name_hash, lk_name_eq])
        lkNameMod.fns := h1.append hNm
    simpa only [List.cons_append, List.nil_append] using h2.trans lkNameMod_sub_core_ax
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_string_eq, lk_name_hash])
    (f := lk_name_eq)
    (by simpa only [List.append_nil, List.nil_append, List.cons_append] using
      scAx_sub_rtCoreEnv hCore (List.nil_sublist _))
    (by t_kernel_rfl) lk_name_eq_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_name_eq_liveRo_wp _
      (sfCanonΓL1_has_name_hash ro hnd) (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (sfCanonΓL1_has_string_eq ro hnd)
      (sfCanonΓL1_has_nat_beq_liveRo ro hnd) xs m Q _ hs)

/-! ## 2. General Read-Only WPs for `lkStd3CleanAxiom_fns` (16/16 Functions) -/

@[expose] def sfScStrEqPackedRoSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (s, _sz, _w0, _w1, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (bs : List UInt8),
      LkLiveHeapInv rt H m ∧ LiveStrIn H s bs ∧ ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_str_eq_packed_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_str_eq_packed" sfScStrEqPackedRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_string_size, lk_string_byte_at] lkObj_fns :=
    list_sub_filt_ax (fun (f : Fn) =>
      f.name == "lk_obj_tag" || f.name == "lk_string_size" || f.name == "lk_string_byte_at") rfl
  have hAx : List.Sublist [lk_sc_str_eq_packed] lkStd3CleanAxiom_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_sc_str_eq_packed") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_string_size, lk_string_byte_at]) (f := lk_sc_str_eq_packed)
    (scAx_sub_rtCoreEnv (lkCore_obj_nm_sub hObj (List.nil_sublist _)) hAx)
    (by t_kernel_rfl) lk_sc_str_eq_packed_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨s, sz, w0, w1, ⟨⟩⟩ m Q ⟨rt, H, bs, hinv, hs, hQ⟩
  dsimp [lk_sc_str_eq_packed]; unfold Func.wp lk_sc_str_eq_packed_body
  obtain ⟨hs0, hsns, hdr, ssz, arrCap, ulen, R, htag, hssz, hslt, hmS⟩ := liveStr_props_e hinv hs
  have hsAnd := (isTaggedScalar_false_iff_and1_eq s).mp hsns
  by_cases hsz0 : sz = 0#64
  · subst hsz0; c0_hsteps; exact hQ 0#32
  by_cases hsz16 : (16#64 : BitVec 64).ult sz = true
  · c0_hsteps; exact hQ 0#32
  have hszLe16 : (16#64 : BitVec 64).ult sz = false := Bool.eq_false_iff.mpr hsz16
  have hsz16Nat : sz.toNat ≤ 16 := by
    unfold BitVec.ult at hszLe16; simp only [decide_eq_false_iff_not] at hszLe16
    have h16 : (16#64 : BitVec 64).toNat = 16 := rfl; omega
  c0_hsteps
  apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hsns])]
  refine ⟨hdr, _, by fperm hmS, ?_⟩; rw [htag]; c0_hsteps
  apply wp_call_of_spec; apply sfCanonΓL1_has_string_size ro hnd
  dsimp only [vals, Arg.val, lkStringSizeSpec]
  refine ⟨BitVec.ofNat 64 ssz, _, by fperm hmS, ?_⟩
  by_cases hNeSz : BitVec.ofNat 64 ssz ≠ sz
  · c0_hsteps; exact hQ 0#32
  have hEqSz : BitVec.ofNat 64 ssz = sz := Decidable.of_not_not hNeSz
  have hszEq : sz.toNat = bs.length + 1 := by
    have h1 := congrArg BitVec.toNat hEqSz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslt] at h1; omega
  c0_hsteps
  refine wp_while_record (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => sz.toNat - i.toNat)
    (fun i => i.toNat ≤ sz.toNat) (fun _ => Eq m) emp
    (fun _L hL => hL 0#64 m (Nat.zero_le _) (by rw [sep_emp]))
    fun _L i m1 hle hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hle ⊢
  by_cases hlt : i.toNat < sz.toNat
  · have hult : i.ult sz = true := by unfold BitVec.ult; exact decide_eq_true hlt
    obtain ⟨b, Rb, hmB⟩ := liveStr_byte_at (i := i) hinv hs (by omega)
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hnext := ih (i + 1#64) m (by omega) (by omega) (by rw [sep_emp])
    have hAfterW : ∀ w : BitVec 64,
        wp (sfCanonΓL1 lkSfRtLiveMod ro) Q (fun _ _ _ _ => False)
          (.call "lk_string_byte_at" (as := [i64, i64]) (bs := [i32]) (.var s, .var i, ()) fun r =>
            .let_ ⟨.zext 32 64, (.var r.1, ())⟩ fun b64 =>
              .let_ ⟨.cmp .ne i64 .bool, (.var b64.1, .var w, ())⟩ fun ne =>
                .jnz (.var ne.1) (.ret (.imm 0, ()))
                  (.let_ ⟨.add i64, (.var i, .imm 1, ())⟩ fun i1 => .jump _L (.var i1.1, ())))
          m := fun w => by
      apply wp_call_of_spec; apply sfCanonΓL1_has_string_byte_at ro hnd
      dsimp only [vals, Arg.val, lkStringByteAtSpec]
      refine ⟨b.toBitVec, Rb, hmB, ?_⟩
      clear ih
      by_cases hEqB : (b.toBitVec.setWidth 32).setWidth 64 = w
      · c0_hsteps; exact hnext
      · c0_hsteps; exact hQ 0#32
    by_cases hi8 : i.ult 8#64 = true
    · c0_hsteps; exact hAfterW _
    · have hi8f : i.ult 8#64 = false := Bool.eq_false_iff.mpr hi8
      c0_hsteps; exact hAfterW _
  · have hult : i.ult sz = false := by unfold BitVec.ult; exact decide_eq_false hlt
    clear ih; c0_hsteps; exact hQ 1#32

@[expose] def sfScNameIsStr1RoSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (nm, _sz, _w0, _w1, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (n : LkName),
      LkLiveHeapInv rt H m ∧ LiveNameIn H nm n ∧ ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_name_is_str1_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_name_is_str1" sfScNameIsStr1RoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hAx : List.Sublist [lk_sc_str_eq_packed, lk_sc_name_is_str1] lkStd3CleanAxiom_fns :=
    list_sub_filt_ax (fun (f : Fn) =>
      f.name == "lk_sc_str_eq_packed" || f.name == "lk_sc_name_is_str1") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_sc_str_eq_packed]) (f := lk_sc_name_is_str1)
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      scAx_sub_rtCoreEnv (lkCore_obj_nm_sub hObj (List.nil_sublist _)) hAx)
    (by t_kernel_rfl) lk_sc_name_is_str1_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨nm, sz, w0, w1, ⟨⟩⟩ m Q ⟨rt, H, n, hinv, hn, hQ⟩
  dsimp [lk_sc_name_is_str1]; unfold Func.wp lk_sc_name_is_str1_body
  cases n with
  | anonymous =>
    rw [LiveNameIn, LkName.Realizes] at hn; subst hn
    have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
    c0_hsteps; exact hQ 0#32
  | num pre k =>
    obtain ⟨h0, _, _, hN⟩ := liveName_tag_and_hdr hinv hn
    obtain ⟨hns, hand, hdr, _, _, Rh, _, _, htag, hmH, _⟩ := hN _ _ rfl
    c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [htag]; c0_hsteps; exact hQ 0#32
  | str pre bs =>
    obtain ⟨h0, _, hS, _⟩ := liveName_tag_and_hdr hinv hn
    obtain ⟨hns, hand, hdr, pp, sp, Rh, R0, R1, htag, hmH, hR0, hR1, _, hs⟩ := hS _ _ rfl
    c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [htag]; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
    dsimp only [vals, Arg.val]; refine ⟨pp, R0, by simpa using hR0, ?_⟩
    by_cases hpp : pp ≠ 1#64
    · c0_hsteps; exact hQ 0#32
    have hpp1 : pp = 1#64 := Decidable.of_not_not hpp
    subst hpp1; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
    dsimp only [vals, Arg.val]
    refine ⟨sp, R1, by simpa [BitVec.add_assoc] using hR1, ?_⟩; c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_str_eq_packed_ro ro hnd
    dsimp only [vals, Arg.val, sfScStrEqPackedRoSpec]
    exact ⟨rt, H, bs, hinv, hs, fun rc => by c0_hsteps; exact hQ rc⟩

@[expose] def sfScNameIsStr2RoSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (nm, _psz, _pw0, _pw1, _ssz, _sw0, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (n : LkName),
      LkLiveHeapInv rt H m ∧ LiveNameIn H nm n ∧ ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_name_is_str2_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_name_is_str2" sfScNameIsStr2RoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hAx : List.Sublist [lk_sc_str_eq_packed, lk_sc_name_is_str1, lk_sc_name_is_str2]
      lkStd3CleanAxiom_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_sc_str_eq_packed" ||
      f.name == "lk_sc_name_is_str1" || f.name == "lk_sc_name_is_str2") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_sc_str_eq_packed, lk_sc_name_is_str1])
    (f := lk_sc_name_is_str2)
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      scAx_sub_rtCoreEnv (lkCore_obj_nm_sub hObj (List.nil_sublist _)) hAx)
    (by t_kernel_rfl) lk_sc_name_is_str2_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨nm, psz, pw0, pw1, ssz, sw0, ⟨⟩⟩ m Q ⟨rt, H, n, hinv, hn, hQ⟩
  dsimp [lk_sc_name_is_str2]; unfold Func.wp lk_sc_name_is_str2_body
  cases n with
  | anonymous =>
    rw [LiveNameIn, LkName.Realizes] at hn; subst hn
    have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
    c0_hsteps; exact hQ 0#32
  | num pre k =>
    obtain ⟨h0, _, _, hN⟩ := liveName_tag_and_hdr hinv hn
    obtain ⟨hns, hand, hdr, _, _, Rh, _, _, htag, hmH, _⟩ := hN _ _ rfl
    c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [htag]; c0_hsteps; exact hQ 0#32
  | str pre bs =>
    obtain ⟨h0, _, hS, _⟩ := liveName_tag_and_hdr hinv hn
    obtain ⟨hns, hand, hdr, pp, sp, Rh, R0, R1, htag, hmH, hR0, hR1, hpre, hs⟩ := hS _ _ rfl
    c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [htag]; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
    dsimp only [vals, Arg.val]; refine ⟨pp, R0, by simpa using hR0, ?_⟩; c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_is_str1_ro ro hnd
    dsimp only [vals, Arg.val, sfScNameIsStr1RoSpec]
    refine ⟨rt, H, pre, hinv, hpre, fun rc => ?_⟩
    by_cases hrc : rc = 0#32
    · subst hrc; c0_hsteps; exact hQ 0#32
    c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
    dsimp only [vals, Arg.val]
    refine ⟨sp, R1, by simpa [BitVec.add_assoc] using hR1, ?_⟩; c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_str_eq_packed_ro ro hnd
    dsimp only [vals, Arg.val, sfScStrEqPackedRoSpec]
    exact ⟨rt, H, bs, hinv, hs, fun rc2 => by c0_hsteps; exact hQ rc2⟩

@[expose] def sfScStdQuotTagRoSpec : Spec [i64] [i32] :=
  fun (nm, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (n : LkName),
      LkLiveHeapInv rt H m ∧ LiveNameIn H nm n ∧ ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_std_quot_tag_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_std_quot_tag" sfScStdQuotTagRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hAx : List.Sublist [lk_sc_str_eq_packed, lk_sc_name_is_str1, lk_sc_std_quot_tag]
      lkStd3CleanAxiom_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_sc_str_eq_packed" ||
      f.name == "lk_sc_name_is_str1" || f.name == "lk_sc_std_quot_tag") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_sc_str_eq_packed, lk_sc_name_is_str1])
    (f := lk_sc_std_quot_tag)
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      scAx_sub_rtCoreEnv (lkCore_obj_nm_sub hObj (List.nil_sublist _)) hAx)
    (by t_kernel_rfl) lk_sc_std_quot_tag_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨nm, ⟨⟩⟩ m Q ⟨rt, H, n, hinv, hn, hQ⟩
  dsimp [lk_sc_std_quot_tag]; unfold Func.wp lk_sc_std_quot_tag_body
  cases n with
  | anonymous =>
    rw [LiveNameIn, LkName.Realizes] at hn; subst hn
    have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
    c0_hsteps; exact hQ 0#32
  | num pre k =>
    obtain ⟨h0, _, _, hN⟩ := liveName_tag_and_hdr hinv hn
    obtain ⟨hns, hand, hdr, _, _, Rh, _, _, htag, hmH, _⟩ := hN _ _ rfl
    c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [htag]; c0_hsteps; exact hQ 0#32
  | str pre bs =>
    obtain ⟨h0, _, hS, _⟩ := liveName_tag_and_hdr hinv hn
    obtain ⟨hns, hand, hdr, pp, sp, Rh, R0, R1, htag, hmH, hR0, hR1, hpre, hs⟩ := hS _ _ rfl
    c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [htag]; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
    dsimp only [vals, Arg.val]; refine ⟨pp, R0, by simpa using hR0, ?_⟩; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
    dsimp only [vals, Arg.val]; refine ⟨sp, R1, by simpa [BitVec.add_assoc] using hR1, ?_⟩
    by_cases hpp1 : pp = 1#64
    · subst hpp1; c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_sc_str_eq_packed_ro ro hnd
      dsimp only [vals, Arg.val, sfScStrEqPackedRoSpec]
      exact ⟨rt, H, bs, hinv, hs, fun rc => by
        by_cases h : rc = 0#32 <;> (try subst h) <;> c0_hsteps <;> exact hQ _⟩
    · c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_is_str1_ro ro hnd
      dsimp only [vals, Arg.val, sfScNameIsStr1RoSpec]
      refine ⟨rt, H, pre, hinv, hpre, fun rc0 => ?_⟩
      by_cases h0c : rc0 = 0#32; · subst h0c; c0_hsteps; exact hQ 0#32
      c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_sc_str_eq_packed_ro ro hnd
      dsimp only [vals, Arg.val, sfScStrEqPackedRoSpec]
      refine ⟨rt, H, bs, hinv, hs, fun rc1 => ?_⟩
      by_cases h1c : rc1 ≠ 0#32
      · c0_hsteps; exact hQ 2#32
      have h1c0 : rc1 = 0#32 := Decidable.of_not_not h1c; subst h1c0; c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_sc_str_eq_packed_ro ro hnd
      dsimp only [vals, Arg.val, sfScStrEqPackedRoSpec]
      refine ⟨rt, H, bs, hinv, hs, fun rc2 => ?_⟩
      by_cases h2c : rc2 ≠ 0#32
      · c0_hsteps; exact hQ 3#32
      have h2c0 : rc2 = 0#32 := Decidable.of_not_not h2c; subst h2c0; c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_sc_str_eq_packed_ro ro hnd
      dsimp only [vals, Arg.val, sfScStrEqPackedRoSpec]
      exact ⟨rt, H, bs, hinv, hs, fun rc3 => by
        by_cases h3c : rc3 = 0#32 <;> (try subst h3c) <;> c0_hsteps <;> exact hQ _⟩

@[expose] def sfScLvlIsOneRoSpec : Spec [i64] [i32] :=
  fun (lv, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (u : LkLevel),
      LkLiveHeapInv rt H m ∧ LiveLevelIn H lv u ∧ ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_lvl_is_one_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_lvl_is_one" sfScLvlIsOneRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hAx : List.Sublist [lk_sc_lvl_is_one] lkStd3CleanAxiom_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_sc_lvl_is_one") rfl
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag, lk_ctor_get]) (f := lk_sc_lvl_is_one)
    (scAx_sub_rtCoreEnv (lkCore_obj_nm_sub hObj (List.nil_sublist _)) hAx)
    (by t_kernel_rfl) lk_sc_lvl_is_one_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨lv, ⟨⟩⟩ m Q ⟨rt, H, u, hinv, hu, hQ⟩
  dsimp [lk_sc_lvl_is_one]; unfold Func.wp lk_sc_lvl_is_one_body
  have hL := liveLevel_tag_and_hdr hinv hu
  have h0 := hL.1
  cases u with
  | zero =>
    rw [hL.2.1 rfl]; have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
    c0_hsteps; exact hQ 0#32
  | succ u' =>
    obtain ⟨hns, hand, hdr, up, Rh, R0, ht, hmH, hR0, _⟩ := hL.2.2.1 u' rfl
    c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
    dsimp only [vals, Arg.val]; refine ⟨up, R0, by simpa using hR0, ?_⟩
    by_cases hup : up = 1#64 <;> (try subst hup) <;> c0_hsteps <;> exact hQ _
  | max u1 u2 =>
    obtain ⟨hns, hand, hdr, _, _, Rh, _, _, ht, hmH, _⟩ := hL.2.2.2.1 u1 u2 rfl
    c0_hsteps; apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps; exact hQ 0#32
  | imax u1 u2 =>
    obtain ⟨hns, hand, hdr, Rh, ht, hmH⟩ := hL.2.2.2.2.1 u1 u2 rfl
    c0_hsteps; apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps; exact hQ 0#32
  | param nm =>
    obtain ⟨hns, hand, hdr, _, Rh, _, ht, hmH, _⟩ := hL.2.2.2.2.2.1 nm rfl
    c0_hsteps; apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps; exact hQ 0#32
  | mvar nm =>
    obtain ⟨hns, hand, hdr, Rh, ht, hmH⟩ := hL.2.2.2.2.2.2 nm rfl
    c0_hsteps; apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps; exact hQ 0#32

@[expose] def sfScLvlIsParamRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, lv, uNm, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (u : LkLevel) (un : LkName),
      LkLiveHeapInv rt H m ∧ LiveLevelIn H lv u ∧ LiveNameIn H uNm un ∧
      ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_lvl_is_param_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_lvl_is_param" sfScLvlIsParamRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hNm : List.Sublist [lk_name_eq] lkName_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_name_eq") rfl
  have hAx : List.Sublist [lk_sc_lvl_is_param] lkStd3CleanAxiom_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_sc_lvl_is_param") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_name_eq]) (f := lk_sc_lvl_is_param)
    (scAx_sub_rtCoreEnv (lkCore_obj_nm_sub hObj hNm) hAx)
    (by t_kernel_rfl) lk_sc_lvl_is_param_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, lv, uNm, ⟨⟩⟩ m Q ⟨rt, H, u, un, hinv, hu, hun, hQ⟩
  dsimp [lk_sc_lvl_is_param]; unfold Func.wp lk_sc_lvl_is_param_body
  have hL := liveLevel_tag_and_hdr hinv hu
  have h0 := hL.1
  cases u with
  | zero =>
    rw [hL.2.1 rfl]; have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
    c0_hsteps; exact hQ 0#32
  | succ u' =>
    obtain ⟨hns, hand, hdr, _, Rh, _, ht, hmH, _⟩ := hL.2.2.1 u' rfl
    c0_hsteps; apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps; exact hQ 0#32
  | max u1 u2 =>
    obtain ⟨hns, hand, hdr, _, _, Rh, _, _, ht, hmH, _⟩ := hL.2.2.2.1 u1 u2 rfl
    c0_hsteps; apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps; exact hQ 0#32
  | imax u1 u2 =>
    obtain ⟨hns, hand, hdr, Rh, ht, hmH⟩ := hL.2.2.2.2.1 u1 u2 rfl
    c0_hsteps; apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps; exact hQ 0#32
  | mvar nm =>
    obtain ⟨hns, hand, hdr, Rh, ht, hmH⟩ := hL.2.2.2.2.2.2 nm rfl
    c0_hsteps; apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps; exact hQ 0#32
  | param nm =>
    obtain ⟨hns, hand, hdr, np, Rh, R0, ht, hmH, hR0, hnm⟩ := hL.2.2.2.2.2.1 nm rfl
    c0_hsteps; apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
    dsimp only [vals, Arg.val]; refine ⟨np, R0, by simpa using hR0, ?_⟩
    by_cases hnp : np = uNm; · subst hnp; c0_hsteps; exact hQ 1#32
    c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_name_eq_liveRo ro hnd
    dsimp only [vals, Arg.val, sfNameEqLiveRoSpec]
    exact ⟨rt, H, nm, un, hinv, hnm, hun, fun rc => by
      by_cases h : rc = 0#32 <;> (try subst h) <;> c0_hsteps <;> exact hQ _⟩

@[expose] def sfScLvlIsMaxOneParamRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, lv, uNm, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (u : LkLevel) (un : LkName),
      LkLiveHeapInv rt H m ∧ LiveLevelIn H lv u ∧ LiveNameIn H uNm un ∧
      ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_lvl_is_max_one_param_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_lvl_is_max_one_param" sfScLvlIsMaxOneParamRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hAx : List.Sublist [lk_sc_lvl_is_one, lk_sc_lvl_is_param, lk_sc_lvl_is_max_one_param]
      lkStd3CleanAxiom_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_sc_lvl_is_one" ||
      f.name == "lk_sc_lvl_is_param" || f.name == "lk_sc_lvl_is_max_one_param") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_sc_lvl_is_one, lk_sc_lvl_is_param])
    (f := lk_sc_lvl_is_max_one_param)
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      scAx_sub_rtCoreEnv (lkCore_obj_nm_sub hObj (List.nil_sublist _)) hAx)
    (by t_kernel_rfl) lk_sc_lvl_is_max_one_param_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, lv, uNm, ⟨⟩⟩ m Q ⟨rt, H, u, un, hinv, hu, hun, hQ⟩
  dsimp [lk_sc_lvl_is_max_one_param]; unfold Func.wp lk_sc_lvl_is_max_one_param_body
  have hL := liveLevel_tag_and_hdr hinv hu
  have h0 := hL.1
  cases u with
  | zero =>
    rw [hL.2.1 rfl]; have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := by decide
    c0_hsteps; exact hQ 0#32
  | succ u' =>
    obtain ⟨hns, hand, hdr, _, Rh, _, ht, hmH, _⟩ := hL.2.2.1 u' rfl
    c0_hsteps; apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps; exact hQ 0#32
  | imax u1 u2 =>
    obtain ⟨hns, hand, hdr, Rh, ht, hmH⟩ := hL.2.2.2.2.1 u1 u2 rfl
    c0_hsteps; apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps; exact hQ 0#32
  | param nm =>
    obtain ⟨hns, hand, hdr, _, Rh, _, ht, hmH, _⟩ := hL.2.2.2.2.2.1 nm rfl
    c0_hsteps; apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps; exact hQ 0#32
  | mvar nm =>
    obtain ⟨hns, hand, hdr, Rh, ht, hmH⟩ := hL.2.2.2.2.2.2 nm rfl
    c0_hsteps; apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps; exact hQ 0#32
  | max u1 u2 =>
    obtain ⟨hns, hand, hdr, p1, p2, Rh, R0, R1, ht, hmH, hR0, hR1, h1, h2⟩ := hL.2.2.2.1 u1 u2 rfl
    c0_hsteps; apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
    dsimp only [vals, Arg.val, lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, Rh, hmH, ?_⟩; rw [ht]; c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
    dsimp only [vals, Arg.val]; refine ⟨p1, R0, by simpa using hR0, ?_⟩; c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_lvl_is_one_ro ro hnd
    dsimp only [vals, Arg.val, sfScLvlIsOneRoSpec]
    refine ⟨rt, H, u1, hinv, h1, fun rc => ?_⟩
    by_cases hrc : rc = 0#32; · subst hrc; c0_hsteps; exact hQ 0#32
    c0_hsteps
    apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
    dsimp only [vals, Arg.val]
    refine ⟨p2, R1, by simpa [BitVec.add_assoc] using hR1, ?_⟩; c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_lvl_is_param_ro ro hnd
    dsimp only [vals, Arg.val, sfScLvlIsParamRoSpec]
    exact ⟨rt, H, u2, un, hinv, h2, hun, fun rc2 => by c0_hsteps; exact hQ rc2⟩

@[expose] def sfScExprIsBvarRoSpec : Spec [i64, i64] [i32] :=
  fun (e, _idx, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ex : LkExpr),
      LkLiveHeapInv rt H m ∧ LiveExprIn H e ex ∧ ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_expr_is_bvar_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_expr_is_bvar" sfScExprIsBvarRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hAx : List.Sublist [lk_sc_expr_is_bvar] lkStd3CleanAxiom_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_sc_expr_is_bvar") rfl
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag, lk_ctor_get]) (f := lk_sc_expr_is_bvar)
    (scAx_sub_rtCoreEnv (lkCore_obj_nm_sub hObj (List.nil_sublist _)) hAx)
    (by t_kernel_rfl) lk_sc_expr_is_bvar_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨e, idx, ⟨⟩⟩ m Q ⟨rt, H, ex, hinv, he, hQ⟩
  dsimp [lk_sc_expr_is_bvar]; unfold Func.wp lk_sc_expr_is_bvar_body
  refine wp_sc_guard_expr_tag (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) (want := 0#8)
    hinv he hQ fun hdr ht _ h0 _ _ _ _ => ?_
  obtain ⟨i, rfl⟩ := h0.mp ht
  obtain ⟨ip, R0, hR0⟩ := liveExpr_unwrap_bvar hinv he
  c0_hsteps
  apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  dsimp only [vals, Arg.val]; refine ⟨ip, R0, by simpa using hR0, ?_⟩
  by_cases h : ip = (idx <<< 1#64) ||| 1#64 <;> (try rw [h]) <;> c0_hsteps <;> exact hQ _

@[expose] def sfScExprIsSortZeroRoSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ex : LkExpr),
      LkLiveHeapInv rt H m ∧ LiveExprIn H e ex ∧ ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_expr_is_sort_zero_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_expr_is_sort_zero" sfScExprIsSortZeroRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hAx : List.Sublist [lk_sc_expr_is_sort_zero] lkStd3CleanAxiom_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_sc_expr_is_sort_zero") rfl
  refine sfL1_has_of_sub_d2 ro hnd (callees := [lk_obj_tag, lk_ctor_get])
    (f := lk_sc_expr_is_sort_zero)
    (scAx_sub_rtCoreEnv (lkCore_obj_nm_sub hObj (List.nil_sublist _)) hAx)
    (by t_kernel_rfl) lk_sc_expr_is_sort_zero_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨e, ⟨⟩⟩ m Q ⟨rt, H, ex, hinv, he, hQ⟩
  dsimp [lk_sc_expr_is_sort_zero]; unfold Func.wp lk_sc_expr_is_sort_zero_body
  refine wp_sc_guard_expr_tag (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) (want := 3#8)
    hinv he hQ fun hdr ht _ _ h3 _ _ _ => ?_
  obtain ⟨u, rfl⟩ := h3.mp ht
  obtain ⟨up, R0, hR0, _⟩ := liveExpr_unwrap_sort hinv he
  c0_hsteps
  apply wp_call_of_spec; apply FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  dsimp only [vals, Arg.val]; refine ⟨up, R0, by simpa using hR0, ?_⟩
  by_cases h : up = 1#64 <;> (try subst h) <;> c0_hsteps <;> exact hQ _

@[expose] def sfScExprIsConst1LvlRoSpec : Spec [i64, i64, i64, i64, i32, i64] [i32] :=
  fun (_pool, e, _sz, _w0, lvlKind, uNm, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ex : LkExpr),
      LkLiveHeapInv rt H m ∧ LiveExprIn H e ex ∧
      (lvlKind ≠ 0#32 → ∃ un, LiveNameIn H uNm un) ∧ ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_expr_is_const1_lvl_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_expr_is_const1_lvl" sfScExprIsConst1LvlRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hAx : List.Sublist [lk_sc_name_is_str1, lk_sc_lvl_is_one, lk_sc_lvl_is_param,
      lk_sc_lvl_is_max_one_param, lk_sc_expr_is_const1_lvl] lkStd3CleanAxiom_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_sc_name_is_str1" ||
      f.name == "lk_sc_lvl_is_one" || f.name == "lk_sc_lvl_is_param" ||
      f.name == "lk_sc_lvl_is_max_one_param" || f.name == "lk_sc_expr_is_const1_lvl") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_sc_name_is_str1, lk_sc_lvl_is_one,
      lk_sc_lvl_is_param, lk_sc_lvl_is_max_one_param])
    (f := lk_sc_expr_is_const1_lvl)
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      scAx_sub_rtCoreEnv (lkCore_obj_nm_sub hObj (List.nil_sublist _)) hAx)
    (by t_kernel_rfl) lk_sc_expr_is_const1_lvl_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, e, sz, w0, lvlKind, uNm, ⟨⟩⟩ m Q ⟨rt, H, ex, hinv, he, hunOpt, hQ⟩
  dsimp [lk_sc_expr_is_const1_lvl]; unfold Func.wp lk_sc_expr_is_const1_lvl_body
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  refine wp_sc_guard_expr_tag hTag (want := 4#8) hinv he hQ fun hdr ht _ _ _ h4 _ _ => ?_
  obtain ⟨nm, us, rfl⟩ := h4.mp ht
  obtain ⟨np, usp, R0, R1, hR0, hR1, hnm, hus⟩ := liveExpr_unwrap_const hinv he
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ⟨np, R0, by simpa using hR0, ?_⟩; c0_hsteps
  apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_is_str1_ro ro hnd
  dsimp only [vals, Arg.val, sfScNameIsStr1RoSpec]
  refine ⟨rt, H, nm, hinv, hnm, fun rc => ?_⟩
  by_cases hrc : rc = 0#32; · subst hrc; c0_hsteps; exact hQ 0#32
  c0_hsteps
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ⟨usp, R1, by simpa [BitVec.add_assoc] using hR1, ?_⟩
  rcases liveList_cases hinv hus with ⟨rfl, rfl⟩ |
      ⟨u0, tl, up, tp, hL, RhL, R0L, R1L, rfl, hneL, hnsL, handL, htL, hmHL, h0L, h1L, hu0, _⟩
  · have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := (by decide)
    c0_hsteps; exact hQ 0#32
  c0_hsteps
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by simp [hnsL])]; refine ⟨hL, RhL, hmHL, ?_⟩; rw [htL]; c0_hsteps
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ⟨tp, R1L, by simpa [BitVec.add_assoc] using h1L, ?_⟩
  by_cases htp : tp ≠ 1#64
  · c0_hsteps; exact hQ 0#32
  have htp1 : tp = 1#64 := Decidable.of_not_not htp; subst htp1; c0_hsteps
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ⟨up, R0L, by simpa using h0L, ?_⟩
  by_cases hk0 : lvlKind = 0#32
  · subst hk0; c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_lvl_is_one_ro ro hnd
    dsimp only [vals, Arg.val, sfScLvlIsOneRoSpec]
    exact ⟨rt, H, u0, hinv, hu0, fun rc => by c0_hsteps; exact hQ rc⟩
  obtain ⟨un, hun⟩ := hunOpt hk0
  by_cases hk1 : lvlKind = 1#32
  · subst hk1; c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_lvl_is_param_ro ro hnd
    dsimp only [vals, Arg.val, sfScLvlIsParamRoSpec]
    exact ⟨rt, H, u0, un, hinv, hu0, hun, fun rc => by c0_hsteps; exact hQ rc⟩
  by_cases hk2 : lvlKind = 2#32
  · subst hk2; c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_lvl_is_max_one_param_ro ro hnd
    dsimp only [vals, Arg.val, sfScLvlIsMaxOneParamRoSpec]
    refine ⟨rt, H, u0, un, hinv, hu0, hun, fun rc => ?_⟩
    by_cases hrc2 : rc ≠ 0#32
    · c0_hsteps; exact hQ 1#32
    have hrc20 : rc = 0#32 := Decidable.of_not_not hrc2; subst hrc20; c0_hsteps
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_lvl_is_param_ro ro hnd
    dsimp only [vals, Arg.val, sfScLvlIsParamRoSpec]
    exact ⟨rt, H, u0, un, hinv, hu0, hun, fun rc3 => by c0_hsteps; exact hQ rc3⟩
  c0_hsteps; exact hQ 0#32

@[expose] def sfScExprIsQuotMkAppRoSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (_pool, e, uNm, _aBvar, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ex : LkExpr) (un : LkName),
      LkLiveHeapInv rt H m ∧ LiveExprIn H e ex ∧ LiveNameIn H uNm un ∧
      ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_expr_is_quot_mk_app_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_expr_is_quot_mk_app" sfScExprIsQuotMkAppRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hAx : List.Sublist [lk_sc_name_is_str2, lk_sc_lvl_is_param, lk_sc_expr_is_bvar,
      lk_sc_expr_is_quot_mk_app] lkStd3CleanAxiom_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_sc_name_is_str2" ||
      f.name == "lk_sc_lvl_is_param" || f.name == "lk_sc_expr_is_bvar" ||
      f.name == "lk_sc_expr_is_quot_mk_app") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_sc_name_is_str2, lk_sc_lvl_is_param,
      lk_sc_expr_is_bvar]) (f := lk_sc_expr_is_quot_mk_app)
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      scAx_sub_rtCoreEnv (lkCore_obj_nm_sub hObj (List.nil_sublist _)) hAx)
    (by t_kernel_rfl) lk_sc_expr_is_quot_mk_app_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, e, uNm, aBv, ⟨⟩⟩ m Q ⟨rt, H, ex, un, hinv, he, hun, hQ⟩
  dsimp [lk_sc_expr_is_quot_mk_app]; unfold Func.wp lk_sc_expr_is_quot_mk_app_body
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  have hBv := sfCanonΓL1_has_sc_expr_is_bvar_ro ro hnd
  have hBvM : ∀ xs m' P1 P2, sfScExprIsBvarRoSpec xs m' P1 (fun _ _ _ _ => False) →
      (∀ r m'', P1 r m'' → P2 r m'') → sfScExprIsBvarRoSpec xs m' P2 (fun _ _ _ _ => False) :=
    fun _ _ _ _ ⟨a, b, c, d, e, h⟩ hi => ⟨a, b, c, d, e, fun rc => hi _ _ (h rc)⟩
  refine wp_sc_guard_expr_tag hTag (want := 5#8) hinv he hQ fun _ ht _ _ _ _ h5 _ => ?_
  obtain ⟨f1E, a1E, rfl⟩ := h5.mp ht
  obtain ⟨f1, a1, R0, R1, hR0, hR1, hf1, ha1⟩ := liveExpr_unwrap_app hinv he
  refine wp_sc_get1 hGet hR1 ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, a1E, hinv, ha1, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get0 hGet (by simpa using hR0) ?_
  refine wp_sc_guard_expr_tag hTag (want := 5#8) hinv hf1 hQ fun _ ht1 _ _ _ _ h51 _ => ?_
  obtain ⟨f2E, a2E, rfl⟩ := h51.mp ht1
  obtain ⟨f2, a2, R01, R11, hR01, hR11, hf2, ha2⟩ := liveExpr_unwrap_app hinv hf1
  refine wp_sc_get1 hGet hR11 ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, a2E, hinv, ha2, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get0 hGet (by simpa using hR01) ?_
  refine wp_sc_guard_expr_tag hTag (want := 5#8) hinv hf2 hQ fun _ ht2 _ _ _ _ h52 _ => ?_
  obtain ⟨hdE, a3E, rfl⟩ := h52.mp ht2
  obtain ⟨hd, a3, R02, R12, hR02, hR12, hhd, ha3⟩ := liveExpr_unwrap_app hinv hf2
  refine wp_sc_get1 hGet hR12 ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, a3E, hinv, ha3, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get0 hGet (by simpa using hR02) ?_
  refine wp_sc_guard_expr_tag hTag (want := 4#8) hinv hhd hQ fun _ ht3 _ _ _ h43 _ _ => ?_
  obtain ⟨nm, us, rfl⟩ := h43.mp ht3
  obtain ⟨np, usp, R03, R13, hR03, hR13, hnm, hus⟩ := liveExpr_unwrap_const hinv hhd
  refine wp_sc_get0 hGet (by simpa using hR03) ?_
  apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_is_str2_ro ro hnd
  dsimp only [vals, Arg.val, sfScNameIsStr2RoSpec]
  refine ⟨rt, H, nm, hinv, hnm, fun rc => ?_⟩
  by_cases hrc : rc = 0#32; · subst hrc; c0_hsteps; exact hQ 0#32
  c0_hsteps; refine wp_sc_get1 hGet hR13 ?_
  rcases liveList_cases hinv hus with ⟨rfl, rfl⟩ |
      ⟨u0, tl, up, tp, hL, RhL, R0L, R1L, rfl, hneL, hnsL, handL, htL, hmHL, h0L, h1L, hu0, _⟩
  · have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := (by decide)
    c0_hsteps; exact hQ 0#32
  c0_hsteps
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by simp [hnsL])]; refine ⟨hL, RhL, hmHL, ?_⟩; rw [htL]; c0_hsteps
  refine wp_sc_get1 hGet h1L ?_
  by_cases htp : tp ≠ 1#64
  · c0_hsteps; exact hQ 0#32
  have htp1 : tp = 1#64 := Decidable.of_not_not htp; subst htp1; c0_hsteps
  refine wp_sc_get0 hGet (by simpa using h0L) ?_
  apply wp_call_of_spec; apply sfCanonΓL1_has_sc_lvl_is_param_ro ro hnd
  dsimp only [vals, Arg.val, sfScLvlIsParamRoSpec]
  exact ⟨rt, H, u0, un, hinv, hu0, hun, fun rc2 => by c0_hsteps; exact hQ rc2⟩

@[expose] def sfScCheckPropextTypeRoSpec : Spec [i64, i64] [i32] :=
  fun (_pool, ty, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ex : LkExpr),
      LkLiveHeapInv rt H m ∧ LiveExprIn H ty ex ∧ ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_check_propext_type_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_check_propext_type" sfScCheckPropextTypeRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hAx : List.Sublist [lk_sc_name_is_str1, lk_sc_expr_is_bvar, lk_sc_expr_is_sort_zero,
      lk_sc_expr_is_const1_lvl, lk_sc_check_propext_type] lkStd3CleanAxiom_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_sc_name_is_str1" ||
      f.name == "lk_sc_expr_is_bvar" || f.name == "lk_sc_expr_is_sort_zero" ||
      f.name == "lk_sc_expr_is_const1_lvl" || f.name == "lk_sc_check_propext_type") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_sc_name_is_str1, lk_sc_expr_is_bvar,
      lk_sc_expr_is_sort_zero, lk_sc_expr_is_const1_lvl]) (f := lk_sc_check_propext_type)
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      scAx_sub_rtCoreEnv (lkCore_obj_nm_sub hObj (List.nil_sublist _)) hAx)
    (by t_kernel_rfl) lk_sc_check_propext_type_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, ty, ⟨⟩⟩ m Q ⟨rt, H, ex, hinv, hty, hQ⟩
  dsimp [lk_sc_check_propext_type]; unfold Func.wp lk_sc_check_propext_type_body
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  have hS0 := sfCanonΓL1_has_sc_expr_is_sort_zero_ro ro hnd
  have hBv := sfCanonΓL1_has_sc_expr_is_bvar_ro ro hnd
  have hS0M : ∀ xs m' P1 P2, sfScExprIsSortZeroRoSpec xs m' P1 (fun _ _ _ _ => False) →
      (∀ r m'', P1 r m'' → P2 r m'') → sfScExprIsSortZeroRoSpec xs m' P2 (fun _ _ _ _ => False) :=
    fun _ _ _ _ ⟨a, b, c, d, e, h⟩ hi => ⟨a, b, c, d, e, fun rc => hi _ _ (h rc)⟩
  have hBvM : ∀ xs m' P1 P2, sfScExprIsBvarRoSpec xs m' P1 (fun _ _ _ _ => False) →
      (∀ r m'', P1 r m'' → P2 r m'') → sfScExprIsBvarRoSpec xs m' P2 (fun _ _ _ _ => False) :=
    fun _ _ _ _ ⟨a, b, c, d, e, h⟩ hi => ⟨a, b, c, d, e, fun rc => hi _ _ (h rc)⟩
  refine wp_sc_guard_expr_tag hTag (want := 7#8) hinv hty hQ fun _ ht0 _ _ _ _ _ h70 => ?_
  obtain ⟨_, d0E, b1E, _, rfl⟩ := h70.mp ht0
  obtain ⟨d0, b1, R10, R20, hR10, hR20, hd0, hb1⟩ := liveExpr_unwrap_forallE hinv hty
  refine wp_sc_get1 hGet hR10 ?_
  refine wp_sc_guard_call0 hS0 hQ ⟨rt, H, d0E, hinv, hd0, fun _ => rfl⟩ hS0M ?_
  refine wp_sc_get2 hGet hR20 ?_
  refine wp_sc_guard_expr_tag hTag (want := 7#8) hinv hb1 hQ fun _ ht1 _ _ _ _ _ h71 => ?_
  obtain ⟨_, d1E, b2E, _, rfl⟩ := h71.mp ht1
  obtain ⟨d1, b2, R11, R21, hR11, hR21, hd1, hb2⟩ := liveExpr_unwrap_forallE hinv hb1
  refine wp_sc_get1 hGet hR11 ?_
  refine wp_sc_guard_call0 hS0 hQ ⟨rt, H, d1E, hinv, hd1, fun _ => rfl⟩ hS0M ?_
  refine wp_sc_get2 hGet hR21 ?_
  refine wp_sc_guard_expr_tag hTag (want := 7#8) hinv hb2 hQ fun _ ht2 _ _ _ _ _ h72 => ?_
  obtain ⟨_, dIffE, retE, _, rfl⟩ := h72.mp ht2
  obtain ⟨dIff, ret, R12, R22, hR12, hR22, hdIff, hret⟩ := liveExpr_unwrap_forallE hinv hb2
  refine wp_sc_get1 hGet hR12 ?_
  refine wp_sc_guard_expr_tag hTag (want := 5#8) hinv hdIff hQ fun _ ht3 _ _ _ _ h53 _ => ?_
  obtain ⟨iff1E, arg0E, rfl⟩ := h53.mp ht3
  obtain ⟨iff1, arg0, R03, R13, hR03, hR13, hiff1, harg0⟩ := liveExpr_unwrap_app hinv hdIff
  refine wp_sc_get1 hGet hR13 ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, arg0E, hinv, harg0, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get0 hGet (by simpa using hR03) ?_
  refine wp_sc_guard_expr_tag hTag (want := 5#8) hinv hiff1 hQ fun _ ht4 _ _ _ _ h54 _ => ?_
  obtain ⟨iffCE, arg1E, rfl⟩ := h54.mp ht4
  obtain ⟨iffC, arg1, R04, R14, hR04, hR14, hiffC, harg1⟩ := liveExpr_unwrap_app hinv hiff1
  refine wp_sc_get1 hGet hR14 ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, arg1E, hinv, harg1, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get0 hGet (by simpa using hR04) ?_
  refine wp_sc_guard_expr_tag hTag (want := 4#8) hinv hiffC hQ fun _ ht5 _ _ _ h45 _ _ => ?_
  obtain ⟨iffNm, iffUs, rfl⟩ := h45.mp ht5
  obtain ⟨inP, iuP, R05, R15, hR05, hR15, hinP, _⟩ := liveExpr_unwrap_const hinv hiffC
  refine wp_sc_get1 hGet hR15 ?_
  by_cases hiu : iuP ≠ 1#64
  · c0_hsteps; exact hQ 0#32
  have hiu1 : iuP = 1#64 := Decidable.of_not_not hiu
  subst hiu1; c0_hsteps; refine wp_sc_get0 hGet (by simpa using hR05) ?_
  apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_is_str1_ro ro hnd
  dsimp only [vals, Arg.val, sfScNameIsStr1RoSpec]
  refine ⟨rt, H, iffNm, hinv, hinP, fun rc => ?_⟩
  by_cases hrc : rc = 0#32; · subst hrc; c0_hsteps; exact hQ 0#32
  c0_hsteps; refine wp_sc_get2 hGet hR22 ?_
  refine wp_sc_guard_expr_tag hTag (want := 5#8) hinv hret hQ fun _ ht6 _ _ _ _ h56 _ => ?_
  obtain ⟨eq2E, r1E, rfl⟩ := h56.mp ht6
  obtain ⟨eq2, r1, R06, R16, hR06, hR16, heq2, hr1⟩ := liveExpr_unwrap_app hinv hret
  refine wp_sc_get1 hGet hR16 ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, r1E, hinv, hr1, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get0 hGet (by simpa using hR06) ?_
  refine wp_sc_guard_expr_tag hTag (want := 5#8) hinv heq2 hQ fun _ ht7 _ _ _ _ h57 _ => ?_
  obtain ⟨eq1E, r2E, rfl⟩ := h57.mp ht7
  obtain ⟨eq1, r2, R07, R17, hR07, hR17, heq1, hr2⟩ := liveExpr_unwrap_app hinv heq2
  refine wp_sc_get1 hGet hR17 ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, r2E, hinv, hr2, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get0 hGet (by simpa using hR07) ?_
  refine wp_sc_guard_expr_tag hTag (want := 5#8) hinv heq1 hQ fun _ ht8 _ _ _ _ h58 _ => ?_
  obtain ⟨eqCE, s0E, rfl⟩ := h58.mp ht8
  obtain ⟨eqC, s0, R08, R18, hR08, hR18, heqC, hs0⟩ := liveExpr_unwrap_app hinv heq1
  refine wp_sc_get1 hGet hR18 ?_
  refine wp_sc_guard_call0 hS0 hQ ⟨rt, H, s0E, hinv, hs0, fun _ => rfl⟩ hS0M ?_
  refine wp_sc_get0 hGet (by simpa using hR08) ?_
  apply wp_call_of_spec; apply sfCanonΓL1_has_sc_expr_is_const1_lvl_ro ro hnd
  dsimp only [vals, Arg.val, sfScExprIsConst1LvlRoSpec]
  exact ⟨rt, H, eqCE, hinv, heqC, fun h => absurd rfl h, fun rc => by c0_hsteps; exact hQ rc⟩

@[expose] def sfScCheckChoiceTypeRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, ty, uNm, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ex : LkExpr) (un : LkName),
      LkLiveHeapInv rt H m ∧ LiveExprIn H ty ex ∧ LiveNameIn H uNm un ∧
      ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_check_choice_type_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_check_choice_type" sfScCheckChoiceTypeRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hAx : List.Sublist [lk_sc_lvl_is_param, lk_sc_expr_is_bvar, lk_sc_expr_is_const1_lvl,
      lk_sc_check_choice_type] lkStd3CleanAxiom_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_sc_lvl_is_param" ||
      f.name == "lk_sc_expr_is_bvar" || f.name == "lk_sc_expr_is_const1_lvl" ||
      f.name == "lk_sc_check_choice_type") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_sc_lvl_is_param, lk_sc_expr_is_bvar,
      lk_sc_expr_is_const1_lvl]) (f := lk_sc_check_choice_type)
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      scAx_sub_rtCoreEnv (lkCore_obj_nm_sub hObj (List.nil_sublist _)) hAx)
    (by t_kernel_rfl) lk_sc_check_choice_type_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, ty, uNm, ⟨⟩⟩ m Q ⟨rt, H, ex, un, hinv, hty, hun, hQ⟩
  dsimp [lk_sc_check_choice_type]; unfold Func.wp lk_sc_check_choice_type_body
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  have hBv := sfCanonΓL1_has_sc_expr_is_bvar_ro ro hnd
  have hPar := sfCanonΓL1_has_sc_lvl_is_param_ro ro hnd
  have hBvM : ∀ xs m' P1 P2, sfScExprIsBvarRoSpec xs m' P1 (fun _ _ _ _ => False) →
      (∀ r m'', P1 r m'' → P2 r m'') → sfScExprIsBvarRoSpec xs m' P2 (fun _ _ _ _ => False) :=
    fun _ _ _ _ ⟨a, b, c, d, e, h⟩ hi => ⟨a, b, c, d, e, fun rc => hi _ _ (h rc)⟩
  have hParM : ∀ xs m' P1 P2, sfScLvlIsParamRoSpec xs m' P1 (fun _ _ _ _ => False) →
      (∀ r m'', P1 r m'' → P2 r m'') → sfScLvlIsParamRoSpec xs m' P2 (fun _ _ _ _ => False) :=
    fun _ _ _ _ ⟨a, b, c, d, e, f, g, h⟩ hi => ⟨a, b, c, d, e, f, g, fun rc => hi _ _ (h rc)⟩
  refine wp_sc_guard_expr_tag hTag (want := 7#8) hinv hty hQ fun _ ht0 _ _ _ _ _ h70 => ?_
  obtain ⟨_, sUE, b1E, _, rfl⟩ := h70.mp ht0
  obtain ⟨sU, b1, R10, R20, hR10, hR20, hsU, hb1⟩ := liveExpr_unwrap_forallE hinv hty
  refine wp_sc_get1 hGet hR10 ?_
  refine wp_sc_guard_expr_tag hTag (want := 3#8) hinv hsU hQ fun _ htS _ _ h3S _ _ _ => ?_
  obtain ⟨uE, rfl⟩ := h3S.mp htS
  obtain ⟨up, R0S, hR0S, hup⟩ := liveExpr_unwrap_sort hinv hsU
  refine wp_sc_get0 hGet (by simpa using hR0S) ?_
  refine wp_sc_guard_call0 hPar hQ ⟨rt, H, uE, un, hinv, hup, hun, fun _ => rfl⟩ hParM ?_
  refine wp_sc_get2 hGet hR20 ?_
  refine wp_sc_guard_expr_tag hTag (want := 7#8) hinv hb1 hQ fun _ ht1 _ _ _ _ _ h71 => ?_
  obtain ⟨_, dNeE, retE, _, rfl⟩ := h71.mp ht1
  obtain ⟨dNe, ret, R11, R21, hR11, hR21, hdNe, hret⟩ := liveExpr_unwrap_forallE hinv hb1
  refine wp_sc_get2 hGet hR21 ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, retE, hinv, hret, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get1 hGet hR11 ?_
  refine wp_sc_guard_expr_tag hTag (want := 5#8) hinv hdNe hQ fun _ ht2 _ _ _ _ h52 _ => ?_
  obtain ⟨neCE, argE, rfl⟩ := h52.mp ht2
  obtain ⟨neC, arg, R02, R12, hR02, hR12, hneC, harg⟩ := liveExpr_unwrap_app hinv hdNe
  refine wp_sc_get1 hGet hR12 ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, argE, hinv, harg, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get0 hGet (by simpa using hR02) ?_
  apply wp_call_of_spec; apply sfCanonΓL1_has_sc_expr_is_const1_lvl_ro ro hnd
  dsimp only [vals, Arg.val, sfScExprIsConst1LvlRoSpec]
  exact ⟨rt, H, neCE, hinv, hneC, fun _ => ⟨un, hun⟩, fun rc => by c0_hsteps; exact hQ rc⟩

@[expose] def sfScCheckQuotSoundTypeRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, ty, uNm, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ex : LkExpr) (un : LkName),
      LkLiveHeapInv rt H m ∧ LiveExprIn H ty ex ∧ LiveNameIn H uNm un ∧
      ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_check_quot_sound_type_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_check_quot_sound_type"
      sfScCheckQuotSoundTypeRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hAx : List.Sublist [lk_sc_lvl_is_param, lk_sc_expr_is_bvar, lk_sc_expr_is_sort_zero,
      lk_sc_expr_is_const1_lvl, lk_sc_expr_is_quot_mk_app, lk_sc_check_quot_sound_type]
      lkStd3CleanAxiom_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_sc_lvl_is_param" ||
      f.name == "lk_sc_expr_is_bvar" || f.name == "lk_sc_expr_is_sort_zero" ||
      f.name == "lk_sc_expr_is_const1_lvl" || f.name == "lk_sc_expr_is_quot_mk_app" ||
      f.name == "lk_sc_check_quot_sound_type") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_sc_lvl_is_param, lk_sc_expr_is_bvar,
      lk_sc_expr_is_sort_zero, lk_sc_expr_is_const1_lvl, lk_sc_expr_is_quot_mk_app])
    (f := lk_sc_check_quot_sound_type)
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      scAx_sub_rtCoreEnv (lkCore_obj_nm_sub hObj (List.nil_sublist _)) hAx)
    (by t_kernel_rfl) lk_sc_check_quot_sound_type_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, ty, uNm, ⟨⟩⟩ m Q ⟨rt, H, ex, un, hinv, hty, hun, hQ⟩
  dsimp [lk_sc_check_quot_sound_type]; unfold Func.wp lk_sc_check_quot_sound_type_body
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  have hBv := sfCanonΓL1_has_sc_expr_is_bvar_ro ro hnd
  have hS0 := sfCanonΓL1_has_sc_expr_is_sort_zero_ro ro hnd
  have hC1 := sfCanonΓL1_has_sc_expr_is_const1_lvl_ro ro hnd
  have hQm := sfCanonΓL1_has_sc_expr_is_quot_mk_app_ro ro hnd
  have hPar := sfCanonΓL1_has_sc_lvl_is_param_ro ro hnd
  have hBvM : ∀ xs m' P1 P2, sfScExprIsBvarRoSpec xs m' P1 (fun _ _ _ _ => False) →
      (∀ r m'', P1 r m'' → P2 r m'') → sfScExprIsBvarRoSpec xs m' P2 (fun _ _ _ _ => False) :=
    fun _ _ _ _ ⟨a, b, c, d, e, h⟩ hi => ⟨a, b, c, d, e, fun rc => hi _ _ (h rc)⟩
  have hS0M : ∀ xs m' P1 P2, sfScExprIsSortZeroRoSpec xs m' P1 (fun _ _ _ _ => False) →
      (∀ r m'', P1 r m'' → P2 r m'') → sfScExprIsSortZeroRoSpec xs m' P2 (fun _ _ _ _ => False) :=
    fun _ _ _ _ ⟨a, b, c, d, e, h⟩ hi => ⟨a, b, c, d, e, fun rc => hi _ _ (h rc)⟩
  have hParM : ∀ xs m' P1 P2, sfScLvlIsParamRoSpec xs m' P1 (fun _ _ _ _ => False) →
      (∀ r m'', P1 r m'' → P2 r m'') → sfScLvlIsParamRoSpec xs m' P2 (fun _ _ _ _ => False) :=
    fun _ _ _ _ ⟨a, b, c, d, e, f, g, h⟩ hi => ⟨a, b, c, d, e, f, g, fun rc => hi _ _ (h rc)⟩
  have hQmM : ∀ xs m' P1 P2, sfScExprIsQuotMkAppRoSpec xs m' P1 (fun _ _ _ _ => False) →
      (∀ r m'', P1 r m'' → P2 r m'') → sfScExprIsQuotMkAppRoSpec xs m' P2 (fun _ _ _ _ => False) :=
    fun _ _ _ _ ⟨a, b, c, d, e, f, g, h⟩ hi => ⟨a, b, c, d, e, f, g, fun rc => hi _ _ (h rc)⟩
  have hC1M : ∀ xs m' P1 P2, sfScExprIsConst1LvlRoSpec xs m' P1 (fun _ _ _ _ => False) →
      (∀ r m'', P1 r m'' → P2 r m'') → sfScExprIsConst1LvlRoSpec xs m' P2 (fun _ _ _ _ => False) :=
    fun _ _ _ _ ⟨a, b, c, d, e, f, h⟩ hi => ⟨a, b, c, d, e, f, fun rc => hi _ _ (h rc)⟩
  refine wp_sc_guard_expr_tag hTag (want := 7#8) hinv hty hQ fun _ ht0 _ _ _ _ _ h70 => ?_
  obtain ⟨_, sUE, b1E, _, rfl⟩ := h70.mp ht0
  obtain ⟨sU, b1, R10, R20, hR10, hR20, hsU, hb1⟩ := liveExpr_unwrap_forallE hinv hty
  refine wp_sc_get1 hGet hR10 ?_
  refine wp_sc_guard_expr_tag hTag (want := 3#8) hinv hsU hQ fun _ htS _ _ h3S _ _ _ => ?_
  obtain ⟨uE, rfl⟩ := h3S.mp htS
  obtain ⟨up, R0S, hR0S, hup⟩ := liveExpr_unwrap_sort hinv hsU
  refine wp_sc_get0 hGet (by simpa using hR0S) ?_
  refine wp_sc_guard_call0 hPar hQ ⟨rt, H, uE, un, hinv, hup, hun, fun _ => rfl⟩ hParM ?_
  refine wp_sc_get2 hGet hR20 ?_
  refine wp_sc_guard_expr_tag hTag (want := 7#8) hinv hb1 hQ fun _ ht1 _ _ _ _ _ h71 => ?_
  obtain ⟨_, r1E, b2E, _, rfl⟩ := h71.mp ht1
  obtain ⟨r1, b2, R11, R21, hR11, hR21, hr1, hb2⟩ := liveExpr_unwrap_forallE hinv hb1
  refine wp_sc_get1 hGet hR11 ?_
  refine wp_sc_guard_expr_tag hTag (want := 7#8) hinv hr1 hQ fun _ htR1 _ _ _ _ _ h7R1 => ?_
  obtain ⟨_, r1dE, r2E, _, rfl⟩ := h7R1.mp htR1
  obtain ⟨r1d, r2, R1R1, R2R1, hR1R1, hR2R1, hr1d, hr2⟩ := liveExpr_unwrap_forallE hinv hr1
  refine wp_sc_get1 hGet hR1R1 ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, r1dE, hinv, hr1d, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get2 hGet hR2R1 ?_
  refine wp_sc_guard_expr_tag hTag (want := 7#8) hinv hr2 hQ fun _ htR2 _ _ _ _ _ h7R2 => ?_
  obtain ⟨_, r2dE, r2bE, _, rfl⟩ := h7R2.mp htR2
  obtain ⟨r2d, r2b, R1R2, R2R2, hR1R2, hR2R2, hr2d, hr2b⟩ := liveExpr_unwrap_forallE hinv hr2
  refine wp_sc_get1 hGet hR1R2 ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, r2dE, hinv, hr2d, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get2 hGet hR2R2 ?_
  refine wp_sc_guard_call0 hS0 hQ ⟨rt, H, r2bE, hinv, hr2b, fun _ => rfl⟩ hS0M ?_
  refine wp_sc_get2 hGet hR21 ?_
  refine wp_sc_guard_expr_tag hTag (want := 7#8) hinv hb2 hQ fun _ ht2 _ _ _ _ _ h72 => ?_
  obtain ⟨_, b2dE, b3E, _, rfl⟩ := h72.mp ht2
  obtain ⟨b2d, b3, R12, R22, hR12, hR22, hb2d, hb3⟩ := liveExpr_unwrap_forallE hinv hb2
  refine wp_sc_get1 hGet hR12 ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, b2dE, hinv, hb2d, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get2 hGet hR22 ?_
  refine wp_sc_guard_expr_tag hTag (want := 7#8) hinv hb3 hQ fun _ ht3 _ _ _ _ _ h73 => ?_
  obtain ⟨_, b3dE, b4E, _, rfl⟩ := h73.mp ht3
  obtain ⟨b3d, b4, R13, R23, hR13, hR23, hb3d, hb4⟩ := liveExpr_unwrap_forallE hinv hb3
  refine wp_sc_get1 hGet hR13 ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, b3dE, hinv, hb3d, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get2 hGet hR23 ?_
  refine wp_sc_guard_expr_tag hTag (want := 7#8) hinv hb4 hQ fun _ ht4 _ _ _ _ _ h74 => ?_
  obtain ⟨_, hTyE, retE, _, rfl⟩ := h74.mp ht4
  obtain ⟨hTy, ret, R14, R24, hR14, hR24, hhTy, hret⟩ := liveExpr_unwrap_forallE hinv hb4
  refine wp_sc_get1 hGet hR14 ?_
  refine wp_sc_guard_expr_tag hTag (want := 5#8) hinv hhTy hQ fun _ ht5 _ _ _ _ h55 _ => ?_
  obtain ⟨h1E, ha0E, rfl⟩ := h55.mp ht5
  obtain ⟨h1, ha0, R05, R15, hR05, hR15, hh1, hha0⟩ := liveExpr_unwrap_app hinv hhTy
  refine wp_sc_get1 hGet hR15 ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, ha0E, hinv, hha0, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get0 hGet (by simpa using hR05) ?_
  refine wp_sc_guard_expr_tag hTag (want := 5#8) hinv hh1 hQ fun _ ht6 _ _ _ _ h56 _ => ?_
  obtain ⟨h1fE, h1aE, rfl⟩ := h56.mp ht6
  obtain ⟨h1f, h1a, R06, R16, hR06, hR16, hh1f, hh1a⟩ := liveExpr_unwrap_app hinv hh1
  refine wp_sc_get1 hGet hR16 ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, h1aE, hinv, hh1a, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get0 hGet (by simpa using hR06) ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, h1fE, hinv, hh1f, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get2 hGet hR24 ?_
  refine wp_sc_guard_expr_tag hTag (want := 5#8) hinv hret hQ fun _ ht7 _ _ _ _ h57 _ => ?_
  obtain ⟨eq2E, qm1E, rfl⟩ := h57.mp ht7
  obtain ⟨eq2, qm1, R07, R17, hR07, hR17, heq2, hqm1⟩ := liveExpr_unwrap_app hinv hret
  refine wp_sc_get1 hGet hR17 ?_
  refine wp_sc_guard_call0 hQm hQ ⟨rt, H, qm1E, un, hinv, hqm1, hun, fun _ => rfl⟩ hQmM ?_
  refine wp_sc_get0 hGet (by simpa using hR07) ?_
  refine wp_sc_guard_expr_tag hTag (want := 5#8) hinv heq2 hQ fun _ ht8 _ _ _ _ h58 _ => ?_
  obtain ⟨eq1E, qm2E, rfl⟩ := h58.mp ht8
  obtain ⟨eq1, qm2, R08, R18, hR08, hR18, heq1, hqm2⟩ := liveExpr_unwrap_app hinv heq2
  refine wp_sc_get1 hGet hR18 ?_
  refine wp_sc_guard_call0 hQm hQ ⟨rt, H, qm2E, un, hinv, hqm2, hun, fun _ => rfl⟩ hQmM ?_
  refine wp_sc_get0 hGet (by simpa using hR08) ?_
  refine wp_sc_guard_expr_tag hTag (want := 5#8) hinv heq1 hQ fun _ ht9 _ _ _ _ h59 _ => ?_
  obtain ⟨eqCE, qtE, rfl⟩ := h59.mp ht9
  obtain ⟨eqC, qt, R09, R19, hR09, hR19, heqC, hqt⟩ := liveExpr_unwrap_app hinv heq1
  refine wp_sc_get1 hGet hR19 ?_
  refine wp_sc_guard_expr_tag hTag (want := 5#8) hinv hqt hQ fun _ htA _ _ _ _ h5A _ => ?_
  obtain ⟨qt1E, qtaE, rfl⟩ := h5A.mp htA
  obtain ⟨qt1, qta, R0A, R1A, hR0A, hR1A, hqt1, hqta⟩ := liveExpr_unwrap_app hinv hqt
  refine wp_sc_get1 hGet hR1A ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, qtaE, hinv, hqta, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get0 hGet (by simpa using hR0A) ?_
  refine wp_sc_guard_expr_tag hTag (want := 5#8) hinv hqt1 hQ fun _ htB _ _ _ _ h5B _ => ?_
  obtain ⟨qtCE, qt1aE, rfl⟩ := h5B.mp htB
  obtain ⟨qtC, qt1a, R0B, R1B, hR0B, hR1B, hqtC, hqt1a⟩ := liveExpr_unwrap_app hinv hqt1
  refine wp_sc_get1 hGet hR1B ?_
  refine wp_sc_guard_call0 hBv hQ ⟨rt, H, qt1aE, hinv, hqt1a, fun _ => rfl⟩ hBvM ?_
  refine wp_sc_get0 hGet (by simpa using hR0B) ?_
  refine wp_sc_guard_call0 hC1 hQ
    ⟨rt, H, qtCE, hinv, hqtC, fun _ => ⟨un, hun⟩, fun _ => rfl⟩ hC1M ?_
  refine wp_sc_get0 hGet (by simpa using hR09) ?_
  apply wp_call_of_spec; apply hC1; dsimp only [vals, Arg.val, sfScExprIsConst1LvlRoSpec]
  exact ⟨rt, H, eqCE, hinv, heqC, fun _ => ⟨un, hun⟩, fun rc => by c0_hsteps; exact hQ rc⟩

@[expose] def sfScCheckCanonStd3AxiomRoSpec : Spec [i64, i64] [i32] :=
  fun (_pool, ci, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (ax : LkAxiomVal),
      LkLiveHeapInv rt H m ∧ LiveCInfoIn H ci (.axInfo ax) ∧ ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_check_canon_std3_axiom_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_check_canon_std3_axiom"
      sfScCheckCanonStd3AxiomRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8] lkObj_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get" ||
      f.name == "lk_ctor_get_uint8") rfl
  have hAx : List.Sublist [lk_sc_name_is_str1, lk_sc_name_is_str2, lk_sc_check_propext_type,
      lk_sc_check_choice_type, lk_sc_check_quot_sound_type, lk_sc_check_canon_std3_axiom]
      lkStd3CleanAxiom_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_sc_name_is_str1" ||
      f.name == "lk_sc_name_is_str2" || f.name == "lk_sc_check_propext_type" ||
      f.name == "lk_sc_check_choice_type" || f.name == "lk_sc_check_quot_sound_type" ||
      f.name == "lk_sc_check_canon_std3_axiom") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_sc_name_is_str1,
      lk_sc_name_is_str2, lk_sc_check_propext_type, lk_sc_check_choice_type,
      lk_sc_check_quot_sound_type]) (f := lk_sc_check_canon_std3_axiom)
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      scAx_sub_rtCoreEnv (lkCore_obj_nm_sub hObj (List.nil_sublist _)) hAx)
    (by t_kernel_rfl) lk_sc_check_canon_std3_axiom_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, ci, ⟨⟩⟩ m Q ⟨rt, H, ⟨⟨nmE, lpsE, tyE⟩, isu⟩, hinv, hci, hQ⟩
  dsimp [lk_sc_check_canon_std3_axiom]; unfold Func.wp lk_sc_check_canon_std3_axiom_body
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  rcases hci with ⟨vp, hcCi, cvp, hcV, np, lp, tp, hcCv, hnm, hlps, hty⟩
  obtain ⟨hci0, hcins, hciand, hdrCi, RhCi, htCi, hmHCi⟩ := liveCtor_tag_cell hinv hcCi (by decide)
  obtain ⟨R0Ci, hR0Ci⟩ := liveCtor_field_cell64 hinv hcCi (i := 0) (by simp)
  obtain ⟨hv0, hvns, hvand, _, _, _, _⟩ := liveCtor_tag_cell hinv hcV (by decide)
  obtain ⟨R0V, hR0V⟩ := liveCtor_field_cell64 hinv hcV (i := 0) (by simp)
  obtain ⟨Ru8, hRu8⟩ := liveCtor_u8_at hinv hcV (by simp)
  obtain ⟨hcv0, hcvns, hcvand, _, _, _, _⟩ := liveCtor_tag_cell hinv hcCv (by decide)
  obtain ⟨R0Cv, hR0Cv⟩ := liveCtor_field_cell64 hinv hcCv (i := 0) (by simp)
  obtain ⟨R1Cv, hR1Cv⟩ := liveCtor_field_cell64 hinv hcCv (i := 1) (by simp)
  obtain ⟨R2Cv, hR2Cv⟩ := liveCtor_field_cell64 hinv hcCv (i := 2) (by simp)
  c0_hsteps
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by simp [hcins])]; refine ⟨hdrCi, RhCi, hmHCi, ?_⟩; rw [htCi]; c0_hsteps
  refine wp_sc_get0 hGet (by simpa using hR0Ci) ?_; c0_hsteps
  apply wp_call_of_spec; apply sfCanonΓL1_has_ctor_get_u8 ro hnd
  dsimp only [vals, Arg.val, lkCtorGetU8Spec]
  refine ⟨_, Ru8, by simpa using hRu8, ?_⟩
  cases isu
  · c0_hsteps; refine wp_sc_get0 hGet (by simpa using hR0V) ?_; c0_hsteps
    refine wp_sc_get0 hGet (by simpa using hR0Cv) ?_
    refine wp_sc_get1 hGet (by simpa [show 8 + 1 * 8 = 16 by decide] using hR1Cv) ?_
    refine wp_sc_get2 hGet (by simpa [show 8 + 2 * 8 = 24 by decide] using hR2Cv) ?_
    apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_is_str1_ro ro hnd
    dsimp only [vals, Arg.val, sfScNameIsStr1RoSpec]
    refine ⟨rt, H, nmE, hinv, hnm, fun rc1 => ?_⟩
    by_cases hrc1 : rc1 = 0#32
    · subst hrc1
      rcases liveList_cases hinv hlps with ⟨rfl, rfl⟩ |
          ⟨u0, tl, up, tlp, hL, RhL, R0L, R1L, rfl, hneL, hnsL, handL, htL, hmHL, h0L, h1L, hu0, _⟩
      · have h1a : (1#64 : BitVec 64) &&& 1#64 ≠ 0#64 := (by decide)
        c0_hsteps; exact hQ 0#32
      c0_hsteps
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
      rw [ite_eq_right (by simp [hnsL])]; refine ⟨hL, RhL, hmHL, ?_⟩; rw [htL]; c0_hsteps
      refine wp_sc_get1 hGet h1L ?_
      by_cases htlp : tlp ≠ 1#64
      · c0_hsteps; exact hQ 0#32
      have htlp1 : tlp = 1#64 := Decidable.of_not_not htlp; subst htlp1; c0_hsteps
      refine wp_sc_get0 hGet (by simpa using h0L) ?_
      by_cases hu0z : up = 0#64 ∨ (up &&& 1#64) ≠ 0#64
      · rcases hu0z with rfl | h1
        · c0_hsteps; exact hQ 0#32
        · have hu0ne := (liveName_tag_and_hdr hinv hu0).1; c0_hsteps; exact hQ 0#32
      have ⟨hup0, hupA⟩ := not_or.mp hu0z
      have hupAnd : (up &&& 1#64) = 0#64 := Decidable.of_not_not hupA
      c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_is_str2_ro ro hnd
      dsimp only [vals, Arg.val, sfScNameIsStr2RoSpec]
      refine ⟨rt, H, nmE, hinv, hnm, fun rc2 => ?_⟩
      by_cases hrc2 : rc2 = 0#32
      · subst hrc2; c0_hsteps
        apply wp_call_of_spec; apply sfCanonΓL1_has_sc_name_is_str2_ro ro hnd
        dsimp only [vals, Arg.val, sfScNameIsStr2RoSpec]
        refine ⟨rt, H, nmE, hinv, hnm, fun rc3 => ?_⟩
        by_cases hrc3 : rc3 = 0#32
        · subst hrc3; c0_hsteps; exact hQ 0#32
        c0_hsteps
        apply wp_call_of_spec; apply sfCanonΓL1_has_sc_check_choice_type_ro ro hnd
        dsimp only [vals, Arg.val, sfScCheckChoiceTypeRoSpec]
        exact ⟨rt, H, tyE, u0, hinv, hty, hu0, fun rc => by c0_hsteps; exact hQ rc⟩
      c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_sc_check_quot_sound_type_ro ro hnd
      dsimp only [vals, Arg.val, sfScCheckQuotSoundTypeRoSpec]
      exact ⟨rt, H, tyE, u0, hinv, hty, hu0, fun rc => by c0_hsteps; exact hQ rc⟩
    · by_cases hlp1 : lp ≠ 1#64
      · c0_hsteps; exact hQ 0#32
      have hlp1e : lp = 1#64 := Decidable.of_not_not hlp1; subst hlp1e; c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_sc_check_propext_type_ro ro hnd
      dsimp only [vals, Arg.val, sfScCheckPropextTypeRoSpec]
      exact ⟨rt, H, tyE, hinv, hty, fun rc => by c0_hsteps; exact hQ rc⟩
  · simp only [↓reduceIte]
    have h1ne0 : BitVec.setWidth 32 (1 : UInt8).toBitVec ≠ 0#32 := by decide
    c0_hsteps; exact hQ 0#32

/-- General read-only spec for `lk_sc_cinfo_is_safe_decl` on arbitrary `axInfo`/`defnInfo`/
`thmInfo` (the exact 3 constructors reachable from `lk_env_update_clean_single`). -/
@[expose] def sfScCinfoIsSafeDeclRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, nm, ci, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (n : LkName) (ciVal : LkConstInfo),
      LkLiveHeapInv rt H m ∧ LiveNameIn H nm n ∧ LiveCInfoIn H ci ciVal ∧
      ((∃ ax, ciVal = .axInfo ax) ∨ (∃ df, ciVal = .defnInfo df) ∨
        (∃ th, ciVal = .thmInfo th)) ∧
      ∀ rc : BitVec 32, Q (rc, ()) m

theorem sfCanonΓL1_has_sc_cinfo_is_safe_decl_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_cinfo_is_safe_decl" sfScCinfoIsSafeDeclRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8] lkObj_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_obj_tag" || f.name == "lk_ctor_get" ||
      f.name == "lk_ctor_get_uint8") rfl
  have hNm : List.Sublist [lk_name_eq] lkName_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_name_eq") rfl
  have hAx : List.Sublist [lk_sc_std_quot_tag, lk_sc_check_canon_std3_axiom,
      lk_sc_cinfo_is_safe_decl] lkStd3CleanAxiom_fns :=
    list_sub_filt_ax (fun (f : Fn) => f.name == "lk_sc_std_quot_tag" ||
      f.name == "lk_sc_check_canon_std3_axiom" || f.name == "lk_sc_cinfo_is_safe_decl") rfl
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_name_eq, lk_sc_std_quot_tag,
      lk_sc_check_canon_std3_axiom]) (f := lk_sc_cinfo_is_safe_decl)
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      scAx_sub_rtCoreEnv (lkCore_obj_nm_sub hObj hNm) hAx)
    (by t_kernel_rfl) lk_sc_cinfo_is_safe_decl_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) ?_
  rintro ⟨pool, nm, ci, ⟨⟩⟩ m Q ⟨rt, H, n, ciVal, hinv, hnm, hci, hKind, hQ⟩
  dsimp [lk_sc_cinfo_is_safe_decl]; unfold Func.wp lk_sc_cinfo_is_safe_decl_body
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  have hNeq := sfCanonΓL1_has_name_eq_liveRo ro hnd
  have hQtag := sfCanonΓL1_has_sc_std_quot_tag_ro ro hnd
  have hnm0 : nm ≠ 0#64 := (liveName_tag_and_hdr hinv hnm).1
  rcases hKind with ⟨ax, rfl⟩ | ⟨df, rfl⟩ | ⟨th, rfl⟩
  · rcases hci with ⟨vp, hcCi, cvp, hcV, cnm, lpsP, tyP, hcCv, hcnm, hlpsP, htyP⟩
    obtain ⟨hci0, hcins, hciand, hdrCi, RhCi, htCi, hmHCi⟩ :=
      liveCtor_tag_cell hinv hcCi (by decide)
    obtain ⟨R0Ci, hR0Ci⟩ := liveCtor_field_cell64 hinv hcCi (i := 0) (by simp)
    obtain ⟨hv0, hvns, hvand, _, _, _, _⟩ := liveCtor_tag_cell hinv hcV (by decide)
    obtain ⟨R0V, hR0V⟩ := liveCtor_field_cell64 hinv hcV (i := 0) (by simp)
    obtain ⟨hcv0, hcvns, hcvand, _, _, _, _⟩ := liveCtor_tag_cell hinv hcCv (by decide)
    obtain ⟨R0Cv, hR0Cv⟩ := liveCtor_field_cell64 hinv hcCv (i := 0) (by simp)
    c0_hsteps
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by simp [hcins])]; refine ⟨hdrCi, RhCi, hmHCi, ?_⟩; rw [htCi]; c0_hsteps
    refine wp_sc_get0 hGet (by simpa using hR0Ci) ?_; c0_hsteps
    refine wp_sc_get0 hGet (by simpa using hR0V) ?_; c0_hsteps
    refine wp_sc_get0 hGet (by simpa using hR0Cv) ?_
    by_cases heq : cnm = nm
    · subst heq; c0_hsteps
      apply wp_call_of_spec; apply hQtag; dsimp only [vals, Arg.val, sfScStdQuotTagRoSpec]
      refine ⟨rt, H, n, hinv, hnm, fun qt => ?_⟩
      by_cases hqt : qt ≠ 0#32; · c0_hsteps; exact hQ 0#32
      have hqt0 : qt = 0#32 := Decidable.of_not_not hqt; subst hqt0; c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_sc_check_canon_std3_axiom_ro ro hnd
      dsimp only [vals, Arg.val, sfScCheckCanonStd3AxiomRoSpec]
      exact ⟨rt, H, ax, hinv, ⟨vp, hcCi, cvp, hcV, cnm, lpsP, tyP, hcCv, hcnm, hlpsP, htyP⟩,
        fun rc => by c0_hsteps; exact hQ rc⟩
    · c0_hsteps; apply wp_call_of_spec; apply hNeq; dsimp only [vals, Arg.val, sfNameEqLiveRoSpec]
      refine ⟨rt, H, _, n, hinv, hcnm, hnm, fun rc => ?_⟩
      by_cases hrc : rc = 0#32; · subst hrc; c0_hsteps; exact hQ 0#32
      c0_hsteps
      apply wp_call_of_spec; apply hQtag; dsimp only [vals, Arg.val, sfScStdQuotTagRoSpec]
      refine ⟨rt, H, n, hinv, hnm, fun qt => ?_⟩
      by_cases hqt : qt ≠ 0#32; · c0_hsteps; exact hQ 0#32
      have hqt0 : qt = 0#32 := Decidable.of_not_not hqt; subst hqt0; c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_sc_check_canon_std3_axiom_ro ro hnd
      dsimp only [vals, Arg.val, sfScCheckCanonStd3AxiomRoSpec]
      exact ⟨rt, H, ax, hinv, ⟨vp, hcCi, cvp, hcV, cnm, lpsP, tyP, hcCv, hcnm, hlpsP, htyP⟩,
        fun rc => by c0_hsteps; exact hQ rc⟩
  · rcases hci with ⟨vp, hcCi, cvp, _, _, _, hcV, ⟨cnm, _, _, hcCv, hcnm, _, _⟩, _, _, _⟩
    obtain ⟨hci0, hcins, hciand, hdrCi, RhCi, htCi, hmHCi⟩ :=
      liveCtor_tag_cell hinv hcCi (by decide)
    obtain ⟨R0Ci, hR0Ci⟩ := liveCtor_field_cell64 hinv hcCi (i := 0) (by simp)
    obtain ⟨hv0, hvns, hvand, _, _, _, _⟩ := liveCtor_tag_cell hinv hcV (by decide)
    obtain ⟨R0V, hR0V⟩ := liveCtor_field_cell64 hinv hcV (i := 0) (by simp)
    obtain ⟨Ru8, hRu8⟩ := liveCtor_u8_at hinv hcV (by simp)
    obtain ⟨hcv0, hcvns, hcvand, _, _, _, _⟩ := liveCtor_tag_cell hinv hcCv (by decide)
    obtain ⟨R0Cv, hR0Cv⟩ := liveCtor_field_cell64 hinv hcCv (i := 0) (by simp)
    c0_hsteps
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by simp [hcins])]; refine ⟨hdrCi, RhCi, hmHCi, ?_⟩; rw [htCi]; c0_hsteps
    refine wp_sc_get0 hGet (by simpa using hR0Ci) ?_; c0_hsteps
    refine wp_sc_get0 hGet (by simpa using hR0V) ?_; c0_hsteps
    refine wp_sc_get0 hGet (by simpa using hR0Cv) ?_
    by_cases heq : cnm = nm
    · subst heq; c0_hsteps
      apply wp_call_of_spec; apply hQtag; dsimp only [vals, Arg.val, sfScStdQuotTagRoSpec]
      refine ⟨rt, H, n, hinv, hnm, fun qt => ?_⟩
      by_cases hqt : qt ≠ 0#32; · c0_hsteps; exact hQ 0#32
      have hqt0 : qt = 0#32 := Decidable.of_not_not hqt; subst hqt0; c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_ctor_get_u8 ro hnd
      dsimp only [vals, Arg.val, lkCtorGetU8Spec]
      refine ⟨_, Ru8, by simpa using hRu8, ?_⟩
      by_cases hs : (df.safety.toU8.toNat.toUInt8.toBitVec.setWidth 32) = 1#32 <;>
        (try rw [hs]) <;> c0_hsteps <;> exact hQ _
    · c0_hsteps; apply wp_call_of_spec; apply hNeq; dsimp only [vals, Arg.val, sfNameEqLiveRoSpec]
      refine ⟨rt, H, _, n, hinv, hcnm, hnm, fun rc => ?_⟩
      by_cases hrc : rc = 0#32; · subst hrc; c0_hsteps; exact hQ 0#32
      c0_hsteps
      apply wp_call_of_spec; apply hQtag; dsimp only [vals, Arg.val, sfScStdQuotTagRoSpec]
      refine ⟨rt, H, n, hinv, hnm, fun qt => ?_⟩
      by_cases hqt : qt ≠ 0#32; · c0_hsteps; exact hQ 0#32
      have hqt0 : qt = 0#32 := Decidable.of_not_not hqt; subst hqt0; c0_hsteps
      apply wp_call_of_spec; apply sfCanonΓL1_has_ctor_get_u8 ro hnd
      dsimp only [vals, Arg.val, lkCtorGetU8Spec]
      refine ⟨_, Ru8, by simpa using hRu8, ?_⟩
      by_cases hs : (df.safety.toU8.toNat.toUInt8.toBitVec.setWidth 32) = 1#32 <;>
        (try rw [hs]) <;> c0_hsteps <;> exact hQ _
  · rcases hci with ⟨vp, hcCi, cvp, _, _, hcV, ⟨cnm, _, _, hcCv, hcnm, _, _⟩, _, _⟩
    obtain ⟨hci0, hcins, hciand, hdrCi, RhCi, htCi, hmHCi⟩ :=
      liveCtor_tag_cell hinv hcCi (by decide)
    obtain ⟨R0Ci, hR0Ci⟩ := liveCtor_field_cell64 hinv hcCi (i := 0) (by simp)
    obtain ⟨hv0, hvns, hvand, _, _, _, _⟩ := liveCtor_tag_cell hinv hcV (by decide)
    obtain ⟨R0V, hR0V⟩ := liveCtor_field_cell64 hinv hcV (i := 0) (by simp)
    obtain ⟨hcv0, hcvns, hcvand, _, _, _, _⟩ := liveCtor_tag_cell hinv hcCv (by decide)
    obtain ⟨R0Cv, hR0Cv⟩ := liveCtor_field_cell64 hinv hcCv (i := 0) (by simp)
    c0_hsteps
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by simp [hcins])]; refine ⟨hdrCi, RhCi, hmHCi, ?_⟩; rw [htCi]; c0_hsteps
    refine wp_sc_get0 hGet (by simpa using hR0Ci) ?_; c0_hsteps
    refine wp_sc_get0 hGet (by simpa using hR0V) ?_; c0_hsteps
    refine wp_sc_get0 hGet (by simpa using hR0Cv) ?_
    by_cases heq : cnm = nm
    · subst heq; c0_hsteps
      apply wp_call_of_spec; apply hQtag; dsimp only [vals, Arg.val, sfScStdQuotTagRoSpec]
      refine ⟨rt, H, n, hinv, hnm, fun qt => ?_⟩
      by_cases hqt : qt = 0#32 <;> (try subst hqt) <;> c0_hsteps <;> exact hQ _
    · c0_hsteps; apply wp_call_of_spec; apply hNeq; dsimp only [vals, Arg.val, sfNameEqLiveRoSpec]
      refine ⟨rt, H, _, n, hinv, hcnm, hnm, fun rc => ?_⟩
      by_cases hrc : rc = 0#32; · subst hrc; c0_hsteps; exact hQ 0#32
      c0_hsteps
      apply wp_call_of_spec; apply hQtag; dsimp only [vals, Arg.val, sfScStdQuotTagRoSpec]
      refine ⟨rt, H, n, hinv, hnm, fun qt => ?_⟩
      by_cases hqt : qt = 0#32 <;> (try subst hqt) <;> c0_hsteps <;> exact hQ _

end

#assert_std3 sfNatBeqLiveRoSpec
#assert_std3 lk_nat_beq_liveRo_wp
#assert_std3 sfCanonΓL1_has_nat_beq_liveRo
#assert_std3 sfNameEqLiveRoSpec
#assert_std3 lk_name_eq_liveRo_wp
#assert_std3 sfCanonΓL1_has_name_eq_liveRo
#assert_std3 sfScStrEqPackedRoSpec
#assert_std3 sfCanonΓL1_has_sc_str_eq_packed_ro
#assert_std3 sfScNameIsStr1RoSpec
#assert_std3 sfCanonΓL1_has_sc_name_is_str1_ro
#assert_std3 sfScNameIsStr2RoSpec
#assert_std3 sfCanonΓL1_has_sc_name_is_str2_ro
#assert_std3 sfScStdQuotTagRoSpec
#assert_std3 sfCanonΓL1_has_sc_std_quot_tag_ro
#assert_std3 sfScLvlIsOneRoSpec
#assert_std3 sfCanonΓL1_has_sc_lvl_is_one_ro
#assert_std3 sfScLvlIsParamRoSpec
#assert_std3 sfCanonΓL1_has_sc_lvl_is_param_ro
#assert_std3 sfScLvlIsMaxOneParamRoSpec
#assert_std3 sfCanonΓL1_has_sc_lvl_is_max_one_param_ro
#assert_std3 sfScExprIsBvarRoSpec
#assert_std3 sfCanonΓL1_has_sc_expr_is_bvar_ro
#assert_std3 sfScExprIsSortZeroRoSpec
#assert_std3 sfCanonΓL1_has_sc_expr_is_sort_zero_ro
#assert_std3 sfScExprIsConst1LvlRoSpec
#assert_std3 sfCanonΓL1_has_sc_expr_is_const1_lvl_ro
#assert_std3 sfScExprIsQuotMkAppRoSpec
#assert_std3 sfCanonΓL1_has_sc_expr_is_quot_mk_app_ro
#assert_std3 sfScCheckPropextTypeRoSpec
#assert_std3 sfCanonΓL1_has_sc_check_propext_type_ro
#assert_std3 sfScCheckChoiceTypeRoSpec
#assert_std3 sfCanonΓL1_has_sc_check_choice_type_ro
#assert_std3 sfScCheckQuotSoundTypeRoSpec
#assert_std3 sfCanonΓL1_has_sc_check_quot_sound_type_ro
#assert_std3 sfScCheckCanonStd3AxiomRoSpec
#assert_std3 sfCanonΓL1_has_sc_check_canon_std3_axiom_ro
#assert_std3 sfScCinfoIsSafeDeclRoSpec
#assert_std3 sfCanonΓL1_has_sc_cinfo_is_safe_decl_ro

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanAx
