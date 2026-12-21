/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpStruct
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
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
# General Structural Expr Checker Base Helpers & Leaf WPs (`SingleFile/UnivArenaSnapWpExprBase`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`, `100%` direct
`#assert_std3`) foundation for the general compiled-C0 FrameCalc WP of
`Env/Environment.lean:lk_expr_check_structural` covering **ALL 12 `LkExpr` constructors**,
arbitrary `LkLiteral`s (small nat, big `LkMpz` nat, `LkString`), arbitrary `LkLevel`s, and
arbitrary `LiveLevelListIn`s — replacing the toy `Sort 0/1`-only
`FullWpL1Check.sfExprCheckStructuralSortCleanSpec` (`[P0-4]`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprBase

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpStruct
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpExprBase leaked arch imports: {arch.toList}"

public section

/-- Pure tree size of an `LkExpr` for well-founded termination of `lk_expr_check_structural` and
`lk_sc_expr_deps_clean`. -/
@[expose] def sfExprTreeSize : LkExpr → Nat
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => 1
  | .app f a => 1 + sfExprTreeSize f + sfExprTreeSize a
  | .lam _ t b _ => 1 + sfExprTreeSize t + sfExprTreeSize b
  | .forallE _ t b _ => 1 + sfExprTreeSize t + sfExprTreeSize b
  | .letE _ t v b _ => 1 + sfExprTreeSize t + sfExprTreeSize v + sfExprTreeSize b
  | .mdata _ e => 1 + sfExprTreeSize e
  | .proj _ _ e => 1 + sfExprTreeSize e

/-- Stack measure for iterative post-order DFS over `LkExpr` (handles up to 3 children in
`letE`). -/
@[expose] def sfExprStkMeasure : List (BitVec 64 × LkExpr × Bool) → Nat
  | [] => 0
  | (_, e, post) :: tl =>
    (if post then 1 else 4 * sfExprTreeSize e + 1) + sfExprStkMeasure tl

theorem sfExprStkMeasure_append (xs ys : List (BitVec 64 × LkExpr × Bool)) :
    sfExprStkMeasure (xs ++ ys) = sfExprStkMeasure xs + sfExprStkMeasure ys := by
  induction xs with
  | nil => simp [sfExprStkMeasure]
  | cons x tl ih => simp [sfExprStkMeasure, ih, Nat.add_assoc]

/-- Stack-word correspondence for `(cur, post)` pair frames (`post = false → 0`, `true → 1`). -/
@[expose] def sfExprStkWordsOk (fs : List (BitVec 64 × LkExpr × Bool))
    (ws : List (BitVec 64)) : Prop :=
  ∃ hlen : 2 * fs.length ≤ ws.length,
    ∀ (i : Nat) (hi : i < fs.length),
      ws[2 * i]'(by omega) = (fs[i]'hi).1 ∧
      ws[2 * i + 1]'(by omega) = if (fs[i]'hi).2.2 then 1#64 else 0#64

theorem sfExprStkWordsOk_pop {fs : List (BitVec 64 × LkExpr × Bool)}
    {cur : BitVec 64} {e : LkExpr} {post : Bool} {ws : List (BitVec 64)}
    (h : sfExprStkWordsOk (fs ++ [(cur, e, post)]) ws) :
    2 * fs.length + 1 < ws.length ∧
    ws[2 * fs.length]'(by rcases h with ⟨hl, _⟩; simp at hl; omega) = cur ∧
    ws[2 * fs.length + 1]'(by rcases h with ⟨hl, _⟩; simp at hl; omega) =
      (if post then 1#64 else 0#64) ∧
    sfExprStkWordsOk fs ws := by
  rcases h with ⟨hl, hw⟩
  have hlt : 2 * fs.length + 1 < ws.length := by simp at hl; omega
  have hlast := hw fs.length (by simp)
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    at hlast
  refine ⟨hlt, hlast.1, hlast.2, by omega, fun i hi => ?_⟩
  have hi' := hw i (by simp; omega)
  simp only [List.getElem_append_left hi] at hi'; exact hi'

theorem sfExprStkWordsOk_push {fs : List (BitVec 64 × LkExpr × Bool)}
    {p : BitVec 64} {e : LkExpr} {post : Bool} {ws : List (BitVec 64)}
    (h : sfExprStkWordsOk fs ws) (hcap : 2 * fs.length + 1 < ws.length) :
    sfExprStkWordsOk (fs ++ [(p, e, post)])
      ((ws.set (2 * fs.length) p).set (2 * fs.length + 1) (if post then 1#64 else 0#64)) := by
  rcases h with ⟨hl, hw⟩
  have hlen' : 2 * (fs ++ [(p, e, post)]).length ≤
      ((ws.set (2 * fs.length) p).set (2 * fs.length + 1)
        (if post then 1#64 else 0#64)).length := by
    simp; omega
  refine ⟨hlen', fun i hi => ?_⟩
  by_cases hlt : i < fs.length
  · simp only [List.getElem_append_left hlt]
    refine ⟨?_, ?_⟩
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]; exact (hw i hlt).1
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]; exact (hw i hlt).2
  · have heq : i = fs.length := by simp at hi; omega
    subst heq
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    exact ⟨by rw [List.getElem_set_ne (by omega), List.getElem_set_self],
      by rw [List.getElem_set_self]⟩

theorem sfExprStkWordsOk_of_take {fs : List (BitVec 64 × LkExpr × Bool)}
    {ws ws' : List (BitVec 64)} {n : Nat} (h : sfExprStkWordsOk fs ws)
    (hn : ws.length = n) (hle : n ≤ ws'.length) (ht : ws'.take n = ws) :
    sfExprStkWordsOk fs ws' := by
  rcases h with ⟨hl, hw⟩
  refine ⟨by omega, fun i hi => ?_⟩
  have h1 : ws'[2 * i]'(by omega) = ws[2 * i]'(by omega) := by
    have hlt1 : 2 * i < (ws'.take n).length := by rw [List.length_take]; omega
    have hEq : (ws'.take n)[2 * i]'hlt1 = ws'[2 * i]'(by omega) := List.getElem_take
    simp only [ht] at hEq; exact hEq.symm
  have h2 : ws'[2 * i + 1]'(by omega) = ws[2 * i + 1]'(by omega) := by
    have hlt2 : 2 * i + 1 < (ws'.take n).length := by rw [List.length_take]; omega
    have hEq : (ws'.take n)[2 * i + 1]'hlt2 = ws'[2 * i + 1]'(by omega) := List.getElem_take
    simp only [ht] at hEq; exact hEq.symm
  rw [h1, h2]; exact hw i hi

/-- Predicate characterizing the 6 compound `LkExpr` constructors pushed for post-order work. -/
@[expose] def SfExprIsComp : LkExpr → Prop
  | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => True
  | _ => False

/-- **General compiled-C0 spec for `lk_expr_check_structural`** covering **ALL 12 `LkExpr`
constructors**, arbitrary `LkLiteral`s (small nat, big `LkMpz` nat, `LkString`), arbitrary
`LkLevel`s, and arbitrary `LiveLevelListIn`s — replacing `FullWpL1Check`'s `Sort 0/1`-only spec! -/
@[expose] def sfExprCheckStructuralGenSpec : Spec [i64, i64] [i32] :=
  fun (rt, e, ()) m Q _ =>
    rt ≠ 0#64 ∧
    ∃ (H : LkHeapMap) (eE : LkExpr) (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      LkLiveHeapInv rt H m ∧ LiveExprIn H e eE ∧
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      ∀ (rc : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        Q (rc, ()) m'

theorem sfExprCheckStructuralGenSpec_mono :
    ∀ xs m Q1 Q2 X1 X2, sfExprCheckStructuralGenSpec xs m Q1 X1 →
      (∀ r m', Q1 r m' → Q2 r m') → sfExprCheckStructuralGenSpec xs m Q2 X2 := by
  rintro ⟨rt, e, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hrt, H, eE, regs, live, mR, hinv, heE, hm, hQ⟩ hImp
  exact ⟨hrt, H, eE, regs, live, mR, hinv, heE, hm, fun rc rg' m' hg hm' =>
    hImp _ _ (hQ rc rg' m' hg hm')⟩

/-! ## 1. Live Heap Structural Extraction Helpers (`LkExpr`, `LkMpz`, `LkString`, `List LkLevel`) -/

private theorem leanObjHdr_toWord_fields_e (hdr : LeanObjHdr) :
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

private theorem leanObjHdr_eq_of_toWord_e {h1 h2 : LeanObjHdr} (hw : h1.toWord = h2.toWord) :
    h1 = h2 := by
  have := congrArg LeanObjHdr.fromWord hw
  rwa [LeanObjHdr.fromWord_toWord, LeanObjHdr.fromWord_toWord] at this

private theorem leanObjHdr_atPtr_eq_e {p : BitVec 64} {h1 h2 : LeanObjHdr}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm1 : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ R2) m) : h1 = h2 := by
  have c1 : (cell64 p h1.toWord ⋆ R1) m := hm1
  have c2 : (cell64 p h2.toWord ⋆ R2) m := hm2
  exact leanObjHdr_eq_of_toWord_e
    (Option.some.inj ((loadVal_cell64 c1).symm.trans (loadVal_cell64 c2)))

private theorem liveHeapInv_obj_info_e {rt p : BitVec 64} {H : LkHeapMap} {o : LkHeapObj}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (hp : H p = some o) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ LkObjCsSzWf o ∧
    ∃ R, (o.atPtr p ⋆ R) m := by
  rcases hinv with ⟨F, hsep⟩
  obtain ⟨mC, mF, hu, hd, ⟨regs, live, rm, addrs, hnd, hdom, hwf, hmC⟩, hF⟩ := sep_iff.mp hsep
  have hmem : p ∈ addrs := (hdom p).mp ⟨o, hp⟩
  have hmemAll : (lkHeapObjsMem H addrs ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ F)) m :=
    by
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
      · unfold lkHeapObjsMem at hmx; rw [hp] at hmx
        exact ⟨lkHeapObjsMem H tl ⋆ R0, by fperm hmx⟩
      · unfold lkHeapObjsMem at hmx
        cases ha : H a with
        | none =>
          rw [ha] at hmx
          obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp hmx
          obtain ⟨_, _, _, _, hF2, _⟩ := sep_iff.mp hF
          exact False.elim hF2
        | some oa =>
          rw [ha] at hmx
          exact ih (oa.atPtr a ⋆ R0) mx htl (by fperm hmx)
  obtain ⟨R1, hR1⟩ := hpull addrs _ m hmem hmemAll
  have hw := hwf p o hp
  exact ⟨hw.1, hw.2.1, hw.2.2.2.2.2.2.1, R1, hR1⟩

/-- Uniform extraction of header + `objs` + `Expr.Data` cell + `csSz` lower bound for ANY
`LiveExprIn H cur ex` (all 12 constructors). -/
theorem liveExpr_base_e {rt cur : BitVec 64} {H : LkHeapMap} {ex : LkExpr} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (he : LiveExprIn H cur ex) :
    cur ≠ 0#64 ∧ isTaggedScalar cur = false ∧
    ∃ (hdr : LeanObjHdr) (objs : List (BitVec 64)) (sc : List UInt8) (R : Mem 64 → Prop),
      LkTwoZoneCtor H LkPersistMap.empty cur hdr.tag.toNat objs sc ∧
      hdr.tag.toNat ≤ 11 ∧ hdr.other.toNat = objs.length ∧
      8 + objs.length * 8 + sc.length ≤ hdr.csSz.toNat ∧ 8 ≤ sc.length ∧
      (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ array64 (cur + 8#64) objs ⋆
        cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) ex.data ⋆ R) m := by
  have mkC : ∀ {tag : Nat} {objs : List (BitVec 64)} {tail : List UInt8}
      (hc : LkTwoZoneCtor H LkPersistMap.empty cur tag objs (scalarToBytes i64 ex.data ++ tail))
      (htLe : tag ≤ 11),
      cur ≠ 0#64 ∧ isTaggedScalar cur = false ∧
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        LkTwoZoneCtor H LkPersistMap.empty cur hdr.tag.toNat objs
          (scalarToBytes i64 ex.data ++ tail) ∧
        hdr.tag.toNat ≤ 11 ∧ hdr.other.toNat = objs.length ∧
        8 + objs.length * 8 + (scalarToBytes i64 ex.data ++ tail).length ≤ hdr.csSz.toNat ∧
        8 ≤ (scalarToBytes i64 ex.data ++ tail).length ∧
        (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ array64 (cur + 8#64) objs ⋆
          cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) ex.data ⋆ R) m := by
    intro tag objs tail hc htLe
    obtain ⟨hdr, F, ht, ho, _, hmC⟩ := liveCtor_sep hinv hc
    have hcsGe : 8 + objs.length * 8 + (scalarToBytes i64 ex.data ++ tail).length ≤
        hdr.csSz.toNat := by
      rcases hc with ⟨_, _, ⟨o, hoH, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
      · obtain ⟨_, _, hcsWf, R0, hR0⟩ := liveHeapInv_obj_info_e hinv hoH
        have h1 := hcsWf objs (scalarToBytes i64 ex.data ++ tail) hpay
        dsimp only [LkHeapObj.atPtr] at hR0; rw [hpay] at hR0
        dsimp only [LkObjPayload.atPtr] at hR0
        have hEq := leanObjHdr_atPtr_eq_e (by fperm hR0) (by fperm hmC)
        rw [← hEq]; omega
      · cases hp
    have h8 : hdr.other.setWidth 64 <<< 3 = BitVec.ofNat 64 (objs.length * 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by have := hdr.other.isLt; omega),
        ho, Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hdr.other.isLt; omega),
        Nat.mod_eq_of_lt (by have := hdr.other.isLt; omega)]
    have hadd : cur + 8#64 + (hdr.other.setWidth 64 <<< 3) =
        cur + BitVec.ofNat 64 (8 + objs.length * 8) := by
      rw [h8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hsl8 : (scalarToBytes i64 ex.data).length = 8 := by simp [scalarToBytes, Ty.bytes, Ty.size]
    rw [bytes_append_split _ (scalarToBytes i64 ex.data) tail 8 hsl8 (by omega),
      bytes_scalarToBytes_i64, ← hadd] at hmC
    exact ⟨hc.1, hc.2.1, hdr,
      bytes (cur + 8#64 + (hdr.other.setWidth 64 <<< 3) + 8#64) tail ⋆ F,
      ht ▸ hc, by omega, ho, hcsGe, by simp [hsl8], by fperm hmC⟩
  cases ex with
  | bvar i =>
    rcases he with ⟨ip, hc, _⟩
    obtain ⟨a, b, hdr, R, h1, h2, h3, h4, h5, hm⟩ :=
      mkC (tail := []) (by simpa using hc) (by decide)
    exact ⟨a, b, hdr, [ip], _, R, h1, h2, h3, h4, h5, hm⟩
  | fvar id =>
    rcases he with ⟨np, hc, _⟩
    obtain ⟨a, b, hdr, R, h1, h2, h3, h4, h5, hm⟩ :=
      mkC (tail := []) (by simpa using hc) (by decide)
    exact ⟨a, b, hdr, [np], _, R, h1, h2, h3, h4, h5, hm⟩
  | mvar id =>
    rcases he with ⟨np, hc, _⟩
    obtain ⟨a, b, hdr, R, h1, h2, h3, h4, h5, hm⟩ :=
      mkC (tail := []) (by simpa using hc) (by decide)
    exact ⟨a, b, hdr, [np], _, R, h1, h2, h3, h4, h5, hm⟩
  | sort u =>
    rcases he with ⟨up, hc, _⟩
    obtain ⟨a, b, hdr, R, h1, h2, h3, h4, h5, hm⟩ :=
      mkC (tail := []) (by simpa using hc) (by decide)
    exact ⟨a, b, hdr, [up], _, R, h1, h2, h3, h4, h5, hm⟩
  | const n us =>
    rcases he with ⟨np, usp, hc, _⟩
    obtain ⟨a, b, hdr, R, h1, h2, h3, h4, h5, hm⟩ :=
      mkC (tail := []) (by simpa using hc) (by decide)
    exact ⟨a, b, hdr, [np, usp], _, R, h1, h2, h3, h4, h5, hm⟩
  | app f g =>
    rcases he with ⟨fp, ap, hc, _⟩
    obtain ⟨a, b, hdr, R, h1, h2, h3, h4, h5, hm⟩ :=
      mkC (tail := []) (by simpa using hc) (by decide)
    exact ⟨a, b, hdr, [fp, ap], _, R, h1, h2, h3, h4, h5, hm⟩
  | lam n t bd bi =>
    rcases he with ⟨np, tp, bp, hc, _⟩
    obtain ⟨a, b, hdr, R, h1, h2, h3, h4, h5, hm⟩ := mkC hc (by decide)
    exact ⟨a, b, hdr, [np, tp, bp], _, R, h1, h2, h3, h4, h5, hm⟩
  | forallE n t bd bi =>
    rcases he with ⟨np, tp, bp, hc, _⟩
    obtain ⟨a, b, hdr, R, h1, h2, h3, h4, h5, hm⟩ := mkC hc (by decide)
    exact ⟨a, b, hdr, [np, tp, bp], _, R, h1, h2, h3, h4, h5, hm⟩
  | letE n t v bd nd =>
    rcases he with ⟨np, tp, vp, bp, hc, _⟩
    obtain ⟨a, b, hdr, R, h1, h2, h3, h4, h5, hm⟩ := mkC hc (by decide)
    exact ⟨a, b, hdr, [np, tp, vp, bp], _, R, h1, h2, h3, h4, h5, hm⟩
  | lit l =>
    rcases he with ⟨lp, hc, _⟩
    obtain ⟨a, b, hdr, R, h1, h2, h3, h4, h5, hm⟩ :=
      mkC (tail := []) (by simpa using hc) (by decide)
    exact ⟨a, b, hdr, [lp], _, R, h1, h2, h3, h4, h5, hm⟩
  | mdata md e =>
    rcases he with ⟨mp, ep, hc, _⟩
    obtain ⟨a, b, hdr, R, h1, h2, h3, h4, h5, hm⟩ :=
      mkC (tail := []) (by simpa using hc) (by decide)
    exact ⟨a, b, hdr, [mp, ep], _, R, h1, h2, h3, h4, h5, hm⟩
  | proj sn idx e =>
    rcases he with ⟨sp, ip, ep, hc, _⟩
    obtain ⟨a, b, hdr, R, h1, h2, h3, h4, h5, hm⟩ :=
      mkC (tail := []) (by simpa using hc) (by decide)
    exact ⟨a, b, hdr, [sp, ip, ep], _, R, h1, h2, h3, h4, h5, hm⟩

/-- Extract `LkMpz` memory cells for a non-scalar `LiveNatIn H p n`. -/
theorem liveMpz_props_e {rt p : BitVec 64} {H : LkHeapMap} {n : Nat} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hn : LiveNatIn H p n) (hns : isTaggedScalar p = false) :
    p ≠ 0#64 ∧
    ∃ (hdr : LeanObjHdr) (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64)
      (limbs : List (BitVec 64)) (R : Mem 64 → Prop),
      hdr.tag = 250#8 ∧ mpD ≠ 0#64 ∧ 0 < limbs.length ∧ mpSize.toNat = limbs.length ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell (t := i32) (p + 8#64) mpAlloc ⋆
       cell (t := i32) (p + 12#64) mpSize ⋆ cell64 (p + 16#64) mpD ⋆
       array64 mpD limbs ⋆ R) m := by
  rcases hn with (⟨_, rfl⟩ | ⟨_, e, mpAlloc, mpSize, mpD, limbs, limbCap, heH, htag, hpay, hmpD,
      hsz, hpos, _, _⟩) | ⟨_, _, _, po, hpo, _⟩
  · have hsc : isTaggedScalar (lkBox (BitVec.ofNat 64 n)) = true := by
      unfold isTaggedScalar lkBox
      refine bne_iff_ne.mpr fun h0 => ?_
      have h1 := congrArg (·.getLsbD 0) h0
      simp at h1
    rw [hsc] at hns; cases hns
  · obtain ⟨hp0, _, _, R0, hR0⟩ := liveHeapInv_obj_info_e hinv heH
    dsimp only [LkHeapObj.atPtr] at hR0; rw [hpay] at hR0
    dsimp only [LkObjPayload.atPtr] at hR0; rw [ite_eq_right hmpD] at hR0
    exact ⟨hp0, e.hdr, mpAlloc, mpSize, mpD, limbs,
      region (p + 24#64) (e.cap - 24) ⋆
        region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (limbCap - limbs.length * 8) ⋆ R0,
      BitVec.eq_of_toNat_eq htag, hmpD, hpos, hsz, by fperm hR0⟩
  · cases hpo

/-- Extract `LkString` header + fields + NUL-terminated bytes for any `LiveStrIn H p bs`. -/
theorem liveStr_props_e {rt p : BitVec 64} {H : LkHeapMap} {bs : List UInt8} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hs : LiveStrIn H p bs) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (sz arrCap ulen : Nat) (R : Mem 64 → Prop),
      hdr.tag = 249#8 ∧ sz = bs.length + 1 ∧ sz < 2 ^ 64 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆
       cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 arrCap) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 ulen) ⋆
       bytes (p + 32#64) (bs ++ [0]) ⋆ R) m := by
  rcases hs with ⟨hp0, hpns, hlt, ⟨e, sz, arrCap, ulen, heH, htag, hpay, hsz⟩ | ⟨_, _, _, _, hp, _⟩⟩
  · obtain ⟨_, _, _, R0, hR0⟩ := liveHeapInv_obj_info_e hinv heH
    dsimp only [LkHeapObj.atPtr] at hR0; rw [hpay] at hR0
    dsimp only [LkObjPayload.atPtr] at hR0
    exact ⟨hp0, hpns, e.hdr, sz, arrCap, ulen,
      region (p + BitVec.ofNat 64 (32 + (bs ++ [0]).length)) (e.cap - (32 + (bs ++ [0]).length)) ⋆
        R0,
      BitVec.eq_of_toNat_eq htag, hsz, by omega, by fperm hR0⟩
  · cases hp

/-- Extract `cell64 (mpD + i * 8) (limbs[i])` from `array64 mpD limbs`. -/
theorem array64_cell_at_e {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (_hfit : xs.length * 8 < 2 ^ 64)
    (hm : (array64 base xs ⋆ R) m) :
    ∃ R', (cell64 (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆ R') m := by
  have hsp : xs = xs.take i ++ (xs[i]'hi :: xs.drop (i + 1)) := by
    have h0 := (List.take_append_drop i xs).symm
    rw [List.drop_eq_getElem_cons hi] at h0; exact h0
  have htl : (xs.take i).length = i := by rw [List.length_take]; omega
  rw [hsp, array64_append, htl, show 8 * i = i * 8 by omega, array64_cons] at hm
  exact ⟨array64 base (xs.take i) ⋆
    array64 (base + BitVec.ofNat 64 (i * 8) + 8#64) (xs.drop (i + 1)) ⋆ R, by fperm hm⟩

/-- Extract the trailing NUL byte cell `cell (t := i8) (p + 32 + sz - 1) 0#8` from
`bytes (p + 32) (bs ++ [0])` when `sz = bs.length + 1` and `sz < 2 ^ 64`. -/
theorem liveStr_last_byte_e {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hlt : bs.length + 1 < 2 ^ 64) (hm : (bytes (p + 32#64) (bs ++ [0]) ⋆ R) m) :
    ∃ R', (cell (t := i8) (p + 32#64 + BitVec.ofNat 64 (bs.length + 1) - (1 : BitVec 64)) 0#8 ⋆
      R') m := by
  rw [bytes_append_split _ bs [0] bs.length rfl (by simp; omega)] at hm
  have h1b : bytes (p + 32#64 + BitVec.ofNat 64 bs.length) [0] =
      cell (t := i8) (p + 32#64 + BitVec.ofNat 64 bs.length) 0#8 := by
    funext mx; simp only [bytes]; rfl
  rw [h1b] at hm
  have haddr : p + 32#64 + BitVec.ofNat 64 bs.length =
      p + 32#64 + BitVec.ofNat 64 (bs.length + 1) - (1 : BitVec 64) := by
    have h1 : BitVec.ofNat 64 (bs.length + 1) = BitVec.ofNat 64 bs.length + (1 : BitVec 64) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show ((1 : BitVec 64)).toNat = 1 from rfl,
        Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, ← BitVec.add_assoc, BitVec.sub_eq_add_neg,
      BitVec.add_assoc (p + 32#64 + BitVec.ofNat 64 bs.length) 1 (-1),
      show ((1 : BitVec 64)) + -((1 : BitVec 64)) = 0#64 by decide, BitVec.add_zero]
  rw [haddr] at hm
  exact ⟨bytes (p + 32#64) bs ⋆ R, by fperm hm⟩

/-! ## 2. Loop Invariant, Cleanup WP, Stack-Growth Arithmetic & `kLetE` Extractors -/

/-- Loop invariant for `lk_expr_check_structural`'s DFS stack `(fs, cap, stk, top, err)`. -/
@[expose] def SfExprLoopInv (rt vis : BitVec 64) (H : LkHeapMap) (regs0 : List RegionEntry)
    (liveBase : AllocMap) (Extra : Mem 64 → Prop) (mR : Mem 64)
    (st : List (BitVec 64 × LkExpr × Bool) × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32)
    (m : Mem 64) : Prop :=
  let (fs, cap, stk, top, _err) := st
  ∃ (regs : List RegionEntry) (sCap : Nat) (ws : List (BitVec 64))
    (visE visCap visLen : BitVec 64) (visEs : List (BitVec 64 × BitVec 64 × BitVec 64))
    (visAC : Nat),
    SameRegionsGeom regs0 regs ∧ stk ≠ 0#64 ∧
    32 ≤ cap.toNat ∧ cap.toNat ≤ 0x01000000 ∧ ws.length = 2 * cap.toNat ∧
    16 * cap.toNat ≤ sCap ∧ sCap ≤ 2 ^ 64 ∧
    top.toNat = fs.length ∧ fs.length ≤ cap.toNat ∧
    sfExprStkWordsOk fs ws ∧
    (∀ fr ∈ fs, LiveExprIn H fr.1 fr.2.1 ∧ (fr.2.2 = true → SfExprIsComp fr.2.1)) ∧
    sfHmapLive visE visAC liveBase stk = none ∧
    SfVisOk liveBase visE visCap visLen visEs visAC ∧
    (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
     array64 stk ws ⋆
     region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
     lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
     lkSlot24BufFoot visE visCap visEs visAC ⋆ Extra ⋆ Eq mR) m

theorem sfExpr_liveAt {rt stk : BitVec 64} {H : LkHeapMap} {regs : List RegionEntry}
    {live0 liveBase : AllocMap} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {visAC sCap : Nat}
    {Extra R : Mem 64 → Prop} {mR m : Mem 64}
    (hFr : SfLiveHeapInFrame rt H live0 mR)
    (hSub0 : ∀ p c, live0 p = some c → liveBase p = some c)
    (hVOk : SfVisOk liveBase visE visCap visLen visEs visAC)
    (hstkNone : sfHmapLive visE visAC liveBase stk = none)
    (hm : (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
      R ⋆ Extra ⋆ Eq mR) m) : LkLiveHeapInv rt H m :=
  sfLiveHeapInFrame_to_inv (live1 := AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) hFr
    (fun p c hp => by
      have h1 := sfHmapLive_sub (visAC := visAC) hVOk.1 p c (hSub0 p c hp)
      have hne : p ≠ stk := fun h => by subst h; rw [hstkNone] at h1; cases h1
      rw [AllocMap.insert_ne _ hne]; exact h1) (Extra := R ⋆ Extra) (by fperm hm)

theorem sfExpr_vis_insert_stk {rt vis stk key val : BitVec 64} {regs : List RegionEntry}
    {liveBase : AllocMap} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {visAC sCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hVOk : SfVisOk liveBase visE visCap visLen visEs visAC)
    (hstkNone : sfHmapLive visE visAC liveBase stk = none)
    (hm : (MultiHeapInv rt regs (AllocMap.insert (sfHmapLive visE visAC liveBase) stk sCap) ⋆
      lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆ R) m)
    (hQ : ∀ ok regs' visE' visCap' visLen' visEs' visAC' m',
      SameRegionsGeom regs regs' →
      SfVisOk liveBase visE' visCap' visLen' visEs' visAC' →
      sfHmapLive visE' visAC' liveBase stk = none →
      (MultiHeapInv rt regs' (AllocMap.insert (sfHmapLive visE' visAC' liveBase) stk sCap) ⋆
        lkHmapHdrMem vis visE' visCap' visLen' 0#64 ⋆
        lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ R) m' →
      Q (ok, ()) m') :
    lkHmapInsertSemSpec (rt, vis, key, val, ()) m Q X := by
  have hVStk : SfVisOk (AllocMap.insert liveBase stk sCap) visE visCap visLen visEs visAC := by
    refine ⟨fun hne => ?_, hVOk.2.1, hVOk.2.2.1, hVOk.2.2.2⟩
    have hneS : visE ≠ stk := fun hEq => by
      subst hEq; unfold sfHmapLive at hstkNone
      rw [ite_eq_right hne, AllocMap.insert_self] at hstkNone; cases hstkNone
    rw [AllocMap.insert_ne _ hneS]; exact hVOk.1 hne
  rw [sfHmapLive_insert_comm hstkNone] at hm
  refine sfVis_insert_step hVStk hm fun ok regs' visE' visCap' visLen' visEs' visAC' m' hg hV'
      hm' => ?_
  have hBaseNone : visE' ≠ 0#64 → liveBase visE' = none := fun hne => by
    have h1 := hV'.1 hne
    by_cases hEq : visE' = stk
    · subst hEq; rw [AllocMap.insert_self] at h1; cases h1
    · rw [AllocMap.insert_ne _ hEq] at h1; exact h1
  have hstkNone' : sfHmapLive visE' visAC' liveBase stk = none := by
    unfold sfHmapLive; by_cases hv : visE' = 0#64
    · rw [ite_eq_left hv]
      unfold sfHmapLive at hstkNone; by_cases hv0 : visE = 0#64
      · rw [ite_eq_left hv0] at hstkNone; exact hstkNone
      · rw [ite_eq_right hv0] at hstkNone
        by_cases hEq : stk = visE
        · subst hEq; rw [AllocMap.insert_self] at hstkNone; cases hstkNone
        · rw [AllocMap.insert_ne _ hEq] at hstkNone; exact hstkNone
    · rw [ite_eq_right hv]
      have hneS : stk ≠ visE' := fun hEq => by
        subst hEq; have h1 := hV'.1 hv; rw [AllocMap.insert_self] at h1; cases h1
      rw [AllocMap.insert_ne _ hneS]
      unfold sfHmapLive at hstkNone; by_cases hv0 : visE = 0#64
      · rw [ite_eq_left hv0] at hstkNone; exact hstkNone
      · rw [ite_eq_right hv0] at hstkNone
        by_cases hEq : stk = visE
        · subst hEq; rw [AllocMap.insert_self] at hstkNone; cases hstkNone
        · rw [AllocMap.insert_ne _ hEq] at hstkNone; exact hstkNone
  rw [← sfHmapLive_insert_comm hstkNone'] at hm'
  exact hQ ok regs' visE' visCap' visLen' visEs' visAC' m' hg
    ⟨hBaseNone, hV'.2.1, hV'.2.2.1, hV'.2.2.2⟩ hstkNone' hm'

/-- Loop-exit teardown WP: `lk_hmap_destroy(rt, vis); free(rt, vis); free(rt, stk); return err`. -/
theorem sfExpr_break_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt vis stk cap : BitVec 64} {err : BitVec 32} {mCap sCap visAC : Nat}
    {regs0 regs : List RegionEntry} {live0 : AllocMap}
    {ws : List (BitVec 64)} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {mR m : Mem 64}
    (hDest : Γ.Has "lk_hmap_destroy" lkHmapDestroySpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hgeom : SameRegionsGeom regs0 regs)
    (hvis0 : vis ≠ 0#64) (hmCap32 : 32 ≤ mCap) (hmCapFit : mCap ≤ 2 ^ 64)
    (hvisNone0 : live0 vis = none)
    (hstk0 : stk ≠ 0#64) (hcapLe : cap.toNat ≤ 0x01000000)
    (hwsLen : ws.length = 2 * cap.toNat) (hsCapLe : 16 * cap.toNat ≤ sCap)
    (hsCapFit : sCap ≤ 2 ^ 64)
    (hstkNone : sfHmapLive visE visAC (AllocMap.insert live0 vis mCap) stk = none)
    (hVOk : SfVisOk (AllocMap.insert live0 vis mCap) visE visCap visLen visEs visAC)
    (hm : (MultiHeapInv rt regs
        (AllocMap.insert (sfHmapLive visE visAC (AllocMap.insert live0 vis mCap)) stk sCap) ⋆
      array64 stk ws ⋆
      region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
      lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
      lkSlot24BufFoot visE visCap visEs visAC ⋆
      region (vis + 32#64) (mCap - 32) ⋆ Eq mR) m)
    (hQ : ∀ (rc : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
      SameRegionsGeom regs0 regs' → (MultiHeapInv rt regs' live0 ⋆ Eq mR) m' → Q (rc, ()) m') :
    wp Γ Q X
      (Expr.call "lk_hmap_destroy" (as := [i64, i64]) (bs := [])
        (Arg.var rt, Arg.var vis, PUnit.unit) fun _ =>
        Expr.call "c0_mheap_free" (as := [i64, i64]) (bs := [])
          (Arg.var rt, Arg.var vis, PUnit.unit) fun _ =>
          Expr.call "c0_mheap_free" (as := [i64, i64]) (bs := [])
            (Arg.var rt, Arg.var stk, PUnit.unit) fun _ =>
            Expr.ret (rs := [i32]) (Arg.var err, PUnit.unit)) m := by
  have hstkNeVis : stk ≠ vis := fun hEq => by
    subst hEq; unfold sfHmapLive at hstkNone
    by_cases hv : visE = 0#64
    · rw [ite_eq_left hv, AllocMap.insert_self] at hstkNone; cases hstkNone
    · rw [ite_eq_right hv] at hstkNone
      by_cases hEv : stk = visE
      · subst hEv; rw [AllocMap.insert_self] at hstkNone; cases hstkNone
      · rw [AllocMap.insert_ne _ hEv, AllocMap.insert_self] at hstkNone; cases hstkNone
  have hstkNone0 : live0 stk = none := by
    unfold sfHmapLive at hstkNone
    by_cases hv : visE = 0#64
    · rw [ite_eq_left hv, AllocMap.insert_ne _ hstkNeVis] at hstkNone; exact hstkNone
    · rw [ite_eq_right hv] at hstkNone
      by_cases hEs : stk = visE
      · subst hEs; rw [AllocMap.insert_self] at hstkNone; cases hstkNone
      · rw [AllocMap.insert_ne _ hEs, AllocMap.insert_ne _ hstkNeVis] at hstkNone; exact hstkNone
  have hVStk : SfVisOk (AllocMap.insert (AllocMap.insert live0 vis mCap) stk sCap)
      visE visCap visLen visEs visAC := by
    refine ⟨fun hne => ?_, hVOk.2.1, hVOk.2.2.1, hVOk.2.2.2⟩
    have hneS : visE ≠ stk := fun hEq => by
      subst hEq; unfold sfHmapLive at hstkNone
      rw [ite_eq_right hne, AllocMap.insert_self] at hstkNone; cases hstkNone
    rw [AllocMap.insert_ne _ hneS]; exact hVOk.1 hne
  rw [sfHmapLive_insert_comm hstkNone] at hm
  apply wp_call_of_spec; apply hDest; dsimp only [vals, Arg.val]
  refine sfVis_destroy_step hVStk (by fperm hm) fun regs1 m1 hg1 hm1 => ?_
  have hm1Vis : (MultiHeapInv rt regs1 (AllocMap.insert (AllocMap.insert live0 vis mCap) stk sCap) ⋆
      region vis mCap ⋆
      (array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
        Eq mR)) m1 := by
    have h4 : (array64 vis [0#64, 0#64, 0#64, 0#64] ⋆
        (region (vis + 32#64) (mCap - 32) ⋆
          MultiHeapInv rt regs1 (AllocMap.insert (AllocMap.insert live0 vis mCap) stk sCap) ⋆
          array64 stk ws ⋆
          region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆ Eq mR)) m1 := by
      simp only [array64, sep_emp, BitVec.add_assoc]; unfold lkHmapHdrMem at hm1; fperm hm1
    have hR32 := sep_mono (P' := region vis 32)
      (fun _ ha => array64_to_region (by simp) ha) h4
    have hR32' : ((region vis 32 ⋆ region (vis + 32#64) (mCap - 32)) ⋆
        (MultiHeapInv rt regs1 (AllocMap.insert (AllocMap.insert live0 vis mCap) stk sCap) ⋆
         array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         Eq mR)) m1 := by fperm hR32
    rw [region_merge_eq (a := vis) (n1 := 32) (n2 := mCap - 32) (n := mCap) (by omega) hmCapFit]
      at hR32'
    fperm hR32'
  have hVisSome : AllocMap.insert (AllocMap.insert live0 vis mCap) stk sCap vis = some mCap := by
    rw [AllocMap.insert_ne _ hstkNeVis.symm, AllocMap.insert_self]
  have hEraseVis : AllocMap.erase (AllocMap.insert (AllocMap.insert live0 vis mCap) stk sCap) vis =
      AllocMap.insert live0 stk sCap := by
    funext q; by_cases hqv : q = vis
    · subst hqv; rw [AllocMap.erase_self, AllocMap.insert_ne _ hstkNeVis.symm, hvisNone0]
    · rw [AllocMap.erase_ne _ hqv]
      by_cases hqs : q = stk
      · subst hqs; rw [AllocMap.insert_self, AllocMap.insert_self]
      · rw [AllocMap.insert_ne _ hqs, AllocMap.insert_ne _ hqv, AllocMap.insert_ne _ hqs]
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
  refine ⟨regs1, AllocMap.insert (AllocMap.insert live0 vis mCap) stk sCap,
    array64 stk ws ⋆ region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
      Eq mR, ?_⟩
  rw [ite_eq_right hvis0]
  refine ⟨mCap, hVisSome, by fperm hm1Vis, fun regs2 m2 hg2 hm2 => ?_⟩
  rw [hEraseVis] at hm2
  have hStkReg : (MultiHeapInv rt regs2 (AllocMap.insert live0 stk sCap) ⋆
      region stk sCap ⋆ Eq mR) m2 := by
    have hA : (array64 stk ws ⋆
        (region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         MultiHeapInv rt regs2 (AllocMap.insert live0 stk sCap) ⋆ Eq mR)) m2 := by fperm hm2
    have hR := sep_mono (P' := region stk (16 * cap.toNat))
      (fun _ ha => by
        have hr := array64_to_region (by rw [hwsLen]; omega) ha
        rwa [hwsLen, show 8 * (2 * cap.toNat) = 16 * cap.toNat by omega] at hr) hA
    have hR' : ((region stk (16 * cap.toNat) ⋆
        region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat)) ⋆
        (MultiHeapInv rt regs2 (AllocMap.insert live0 stk sCap) ⋆ Eq mR)) m2 := by fperm hR
    rw [region_merge_eq (a := stk) (n1 := 16 * cap.toNat) (n2 := sCap - 16 * cap.toNat)
      (n := sCap) (by omega) hsCapFit] at hR'
    fperm hR'
  have hEraseStk : AllocMap.erase (AllocMap.insert live0 stk sCap) stk = live0 := by
    funext q; by_cases hq : q = stk
    · subst hq; rw [AllocMap.erase_self, hstkNone0]
    · rw [AllocMap.erase_ne _ hq, AllocMap.insert_ne _ hq]
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
  refine ⟨regs2, AllocMap.insert live0 stk sCap, Eq mR, ?_⟩
  rw [ite_eq_right hstk0]
  refine ⟨sCap, AllocMap.insert_self _ _ _, hStkReg, fun regs3 m3 hg3 hm3 => ?_⟩
  rw [hEraseStk] at hm3
  have hgAll : SameRegionsGeom regs0 regs3 :=
    sf_geom_trans (sf_geom_trans (sf_geom_trans hgeom hg1) hg2) hg3
  sym => fsteps; ftactic => exact hQ err regs3 m3 hgAll hm3

/-- Stack growth arithmetic helper for `top + 4 > cap` (`cap <<< 1` doubling up to `0x01000000`). -/
theorem sfExpr_grow_arith {cap top : BitVec 64} {n : Nat}
    (hcapPos : 32 ≤ cap.toNat) (hcapLe : cap.toNat ≤ 0x01000000)
    (htopSub : (top - (1 : BitVec 64)).toNat = n) (hnLe : n ≤ cap.toNat) :
    (n + 4 ≤ cap.toNat → (cap.ult ((top - (1 : BitVec 64)) + 4#64)) = false) ∧
    (¬ n + 4 ≤ cap.toNat → (cap.ult ((top - (1 : BitVec 64)) + 4#64)) = true) ∧
    (cap <<< (1 : Nat)).toNat = 2 * cap.toNat ∧
    ((cap <<< (1 : Nat)).ule cap) = false ∧
    (2 * cap.toNat ≤ 0x01000000 → (0x01000000#64 : BitVec 64).ult (cap <<< (1 : Nat)) = false) ∧
    (¬ 2 * cap.toNat ≤ 0x01000000 →
      (0x01000000#64 : BitVec 64).ult (cap <<< (1 : Nat)) = true) := by
  have ht4 : ((top - (1 : BitVec 64)) + 4#64).toNat = n + 4 := by
    rw [BitVec.toNat_add, htopSub, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hnc : (cap <<< (1 : Nat)).toNat = 2 * cap.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 1 = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨fun h => ?_, fun h => ?_, hnc, ?_, fun h => ?_, fun h => ?_⟩
  · unfold BitVec.ult; rw [ht4]; exact decide_eq_false (by omega)
  · unfold BitVec.ult; rw [ht4]; exact decide_eq_true (by omega)
  · unfold BitVec.ule; rw [hnc]; exact decide_eq_false (by omega)
  · unfold BitVec.ult; rw [hnc, show (0x01000000#64 : BitVec 64).toNat = 0x01000000 from rfl]
    exact decide_eq_false (by omega)
  · unfold BitVec.ult; rw [hnc, show (0x01000000#64 : BitVec 64).toNat = 0x01000000 from rfl]
    exact decide_eq_true (by omega)

/-! ## 3. Sub-`Expr` Extractors for `lk_expr_check_structural_body` (`[i32]`) -/

@[expose] def kLetE {ts : List Ty} (x : Tup Val ts) : Expr Val Cont [i32] → Expr Val Cont [i32]
  | .let_ (ts := ts') _ k => if h : ts' = ts then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
@[expose] def kLoadE (x : BitVec 64) : Expr Val Cont [i32] → Expr Val Cont [i32]
  | .load (t := t') _ k => if h : t' = i64 then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
@[expose] def kCallE {bs : List Ty} (x : Tup Val bs) : Expr Val Cont [i32] → Expr Val Cont [i32]
  | .call _ (bs := bs') _ k _ => if h : bs' = bs then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
@[expose] def kJnzTE : Expr Val Cont [i32] → Expr Val Cont [i32]
  | .jnz _ t _ => t | _ => .ret (.imm 0, ())
@[expose] def kJnzEE : Expr Val Cont [i32] → Expr Val Cont [i32]
  | .jnz _ _ e => e | _ => .ret (.imm 0, ())
@[expose] def kGrpB0E {ts : List Ty} (J : Cont ts) (x : Tup Val ts) :
    Expr Val Cont [i32] → Expr Val Cont [i32]
  | .group (sig := s) b _ =>
    if h : s = [ts] then Blocks.get (h ▸ b (h ▸ (J, ()))) .here x else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
@[expose] def kGrpEE {ts : List Ty} (J : Cont ts) : Expr Val Cont [i32] → Expr Val Cont [i32]
  | .group (sig := s) _ e => if h : s = [ts] then e (h ▸ (J, ())) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
@[expose] def kSkipStoreE : Nat → Expr Val Cont [i32] → Expr Val Cont [i32]
  | 0, e => e
  | n + 1, .let_ (ts := ts') _ k =>
    if h : ts' = [Ty.bits 64] then kSkipStoreE n (k (h ▸ ((0#64 : BitVec 64), ())))
    else .ret (.imm 0, ())
  | _ + 1, .store _ _ k => k
  | _ + 1, _ => .ret (.imm 0, ())
@[expose] def kSkipLoadE (v : BitVec 64) : Nat → Expr Val Cont [i32] → Expr Val Cont [i32]
  | 0, e => e
  | n + 1, .let_ (ts := ts') _ k =>
    if h : ts' = [Ty.bits 64] then kSkipLoadE v n (k (h ▸ ((0#64 : BitVec 64), ())))
    else .ret (.imm 0, ())
  | _ + 1, .load (t := t') _ k =>
    if h : t' = Ty.bits 64 then k (h ▸ v) else .ret (.imm 0, ())
  | _ + 1, _ => .ret (.imm 0, ())
abbrev kFE (e : Expr Val Cont [i32]) :=
  e |> kLetE (ts := [Ty.bool]) (false, ()) |> kJnzEE
abbrev kTE (e : Expr Val Cont [i32]) :=
  e |> kLetE (ts := [Ty.bool]) (true, ()) |> kJnzTE
abbrev kL0E (e : Expr Val Cont [i32]) :=
  e |> kLetE (ts := [Ty.bits 64]) (0#64, ())
abbrev kL0E32 (e : Expr Val Cont [i32]) :=
  e |> kLetE (ts := [Ty.bits 32]) (0#32, ())

@[expose] def sfExprIterExpr (rt e vis : BitVec 64)
    (Jbrk L Jcont : Cont [i64, i64, i64, i32])
    (cap stk top cur post : BitVec 64) : Expr Val Cont [i32] :=
  lk_expr_check_structural_body Val Cont (rt, e, ())
  |> kFE |> kFE |> kL0E |> kFE
  |> kLoadE 0#64
  |> kL0E |> kL0E32 |> kFE |> kFE
  |> kL0E |> kL0E |> kL0E |> kL0E |> kL0E32 |> kL0E |> kL0E |> kL0E |> kTE
  |> kCallE (bs := [i32]) (0#32, ()) |> kFE |> kFE
  |> kCallE (bs := [i32]) (0#32, ()) |> kFE
  |> kCallE (bs := [i64]) (vis, ()) |> kFE
  |> kCallE (bs := []) ()
  |> kL0E |> kCallE (bs := [i64]) (0#64, ()) |> kFE
  |> kSkipStoreE 3 |> kSkipStoreE 3
  |> kGrpEE Jbrk |> kGrpB0E L (cap, stk, top, 0#32, ())
  |> kTE |> kTE
  |> kLetE (ts := [Ty.bits 64]) (top - (1 : BitVec 64), ())
  |> kSkipLoadE cur 4 |> kSkipLoadE post 5
  |> kGrpEE Jcont

@[expose] def sfExprPostTrueExpr (rt e vis : BitVec 64)
    (Jbrk L Jcont : Cont [i64, i64, i64, i32]) (cap stk top cur : BitVec 64) :
    Expr Val Cont [i32] :=
  sfExprIterExpr rt e vis Jbrk L Jcont cap stk top cur 1#64 |> kFE

@[expose] def sfExprTagDispatchExpr (rt e vis : BitVec 64)
    (Jbrk L Jcont : Cont [i64, i64, i64, i32]) (cap stk top cur hdrW : BitVec 64) :
    Expr Val Cont [i32] :=
  sfExprIterExpr rt e vis Jbrk L Jcont cap stk top cur 0#64
  |> kTE |> kFE |> kL0E |> kFE
  |> kCallE (bs := [i64]) (0#64, ()) |> kFE
  |> kLoadE hdrW
  |> kL0E |> kLetE (ts := [Ty.bits 64]) ((hdrW >>> 32) &&& 65535#64, ())
  |> kL0E |> kL0E |> kLetE (ts := [Ty.bits 32]) (((hdrW >>> 48) &&& 255#64).setWidth 32, ())
  |> kL0E |> kLetE (ts := [Ty.bits 32]) ((hdrW >>> 56).setWidth 32, ())
  |> kFE |> kFE

@[expose] def sfExprBvarExpr (rt e vis : BitVec 64)
    (Jbrk L Jcont J0 : Cont [i64, i64, i64, i32]) (cap stk top cur hdrW : BitVec 64) :
    Expr Val Cont [i32] :=
  sfExprTagDispatchExpr rt e vis Jbrk L Jcont cap stk top cur hdrW |> kGrpEE J0 |> kTE

@[expose] def sfExprLitExpr (rt e vis : BitVec 64)
    (Jbrk L Jcont J0 J1 : Cont [i64, i64, i64, i32]) (cap stk top cur hdrW : BitVec 64) :
    Expr Val Cont [i32] :=
  sfExprTagDispatchExpr rt e vis Jbrk L Jcont cap stk top cur hdrW
  |> kGrpEE J0 |> kFE |> kGrpEE J1 |> kTE

@[expose] def sfExprSortExpr (rt e vis : BitVec 64)
    (Jbrk L Jcont J0 J1 J2 : Cont [i64, i64, i64, i32]) (cap stk top cur hdrW : BitVec 64) :
    Expr Val Cont [i32] :=
  sfExprTagDispatchExpr rt e vis Jbrk L Jcont cap stk top cur hdrW
  |> kGrpEE J0 |> kFE |> kGrpEE J1 |> kFE |> kGrpEE J2 |> kTE

@[expose] def sfExprConstExpr (rt e vis : BitVec 64)
    (Jbrk L Jcont J0 J1 J2 J3 : Cont [i64, i64, i64, i32]) (cap stk top cur hdrW : BitVec 64) :
    Expr Val Cont [i32] :=
  sfExprTagDispatchExpr rt e vis Jbrk L Jcont cap stk top cur hdrW
  |> kGrpEE J0 |> kFE |> kGrpEE J1 |> kFE |> kGrpEE J2 |> kFE |> kGrpEE J3 |> kTE

@[expose] def sfExprCompExpr (rt e vis : BitVec 64)
    (Jbrk L Jcont J0 J1 J2 J3 : Cont [i64, i64, i64, i32]) (cap stk top cur hdrW : BitVec 64) :
    Expr Val Cont [i32] :=
  sfExprTagDispatchExpr rt e vis Jbrk L Jcont cap stk top cur hdrW
  |> kGrpEE J0 |> kFE |> kGrpEE J1 |> kFE |> kGrpEE J2 |> kFE |> kGrpEE J3 |> kFE

end

#assert_std3 sfExprTreeSize
#assert_std3 sfExprStkMeasure
#assert_std3 sfExprStkMeasure_append
#assert_std3 sfExprStkWordsOk
#assert_std3 sfExprStkWordsOk_pop
#assert_std3 sfExprStkWordsOk_push
#assert_std3 sfExprStkWordsOk_of_take
#assert_std3 SfExprIsComp
#assert_std3 sfExprCheckStructuralGenSpec
#assert_std3 sfExprCheckStructuralGenSpec_mono
#assert_std3 liveExpr_base_e
#assert_std3 liveMpz_props_e
#assert_std3 liveStr_props_e
#assert_std3 array64_cell_at_e
#assert_std3 liveStr_last_byte_e
#assert_std3 SfExprLoopInv
#assert_std3 sfExpr_liveAt
#assert_std3 sfExpr_vis_insert_stk
#assert_std3 sfExpr_break_wp
#assert_std3 sfExpr_grow_arith
#assert_std3 kLetE
#assert_std3 kLoadE
#assert_std3 kCallE
#assert_std3 kJnzTE
#assert_std3 kJnzEE
#assert_std3 kGrpB0E
#assert_std3 kGrpEE
#assert_std3 kSkipStoreE
#assert_std3 kSkipLoadE
#assert_std3 kFE
#assert_std3 kTE
#assert_std3 kL0E
#assert_std3 kL0E32
#assert_std3 sfExprIterExpr
#assert_std3 sfExprPostTrueExpr
#assert_std3 sfExprTagDispatchExpr
#assert_std3 sfExprBvarExpr
#assert_std3 sfExprLitExpr
#assert_std3 sfExprSortExpr
#assert_std3 sfExprConstExpr
#assert_std3 sfExprCompExpr

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpExprBase
