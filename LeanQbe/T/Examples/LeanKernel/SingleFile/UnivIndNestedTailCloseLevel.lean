/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseBase
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Nested Tail Close Level: Exact-RC `lk_level_lparams_to_levels` (`0` `LkBaseWorld`) &
Upgraded Nested-Tail Compiled Environment (`SingleFile/UnivIndNestedTailCloseLevel`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`)
bypass of the `LkBaseWorld` obstruction on `lk_level_lparams_to_levels` and `lk_expr_instantiate1`
(exact `MR 78` `UnivPolyInstStrict*` pattern!):

1. **Pure Read-Only Name-List Predicate (`LkNameListReadAt`) & Zero-`LkBaseWorld` Compiled WP of
   `lk_level_lparams_to_levels.body`:**
   - `sfLevelLparamsBuildChain` & `sfLevelLparamsToLevelsGenSpec`: exact CPS contract over
     `MultiHeapInv` + `sfDecGenSpec` + `lkLevelMkParamGenSpec` + `lkListConsGenSpec` (ZERO
     `LkBaseWorld`, ZERO `LkTwoZoneInv`, handles live non-heap `st` / `kept` blocks!).
   - `lk_level_lparams_to_levels_gen_wp`: real compiled C0 WP on `lk_level_lparams_to_levels.body`!
   - `sfLevelLparamsToLevelsGen_nil_pres`: tagged-scalar `lparams` (`1#64`, covering `False`,
     `Nat`, `String`, `UInt64`, `ByteArray`) returns `1#64` with `0` allocations and exact
     unchanged memory `m`!
   - `sfLevelLparamsToLevelsGen_singleton_scalar_ok`: 1-element `lparams = [nm]` with tagged-scalar
     `nm` (`isTaggedScalar nm = true`) allocates `Level.param nm` + `List.cons`, frees the temp
     array, and frames ALL disjoint memory `F` (including live non-heap `st` & `kept`!), or cleanly
     rolls back on OOM!
2. **Upgraded Compiled Nested-Tail Environment (`lkIndNestedTailCloseExtraSpecs`,
   `lkIndNestedTailCloseEnv`) + Soundness:**
   - Extends any `Γbase` strictly via `envOr` (`0` mocks, `0` new C0 functions!) with
     `sfDecGenSpec`, `sfNgenDestroyGenSpec`, `lkLctxDestroyGenSpec`, `lkIndObjVecDestroyGenSpec`,
     `lkIndObjVecPushOwnedGenSpec`, `lkIndObjVecPushBorrowedGenSpec`, `lkListConsGenSpec`,
     `lkLevelMkParamGenSpec`, `sfLevelLparamsToLevelsGenSpec`, a caller-supplied `inst1Spec` for
     `lk_expr_instantiate1`, and `lkNestedStateDestroyGenSpec`; `lkIndNestedTailCloseExtra_sound`
     proves all `9` local upgraded WPs directly against their real C0 AST bodies (taking
     `inst1Spec` as a parameter and relying on `FullWpL1Dec` for `sfNgenDestroyGenSpec`)!
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseLevel

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedInner7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndNestedTailCloseLevel leaked arch imports: {arch.toList}"

private theorem jnz_tL {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => (by rw [hb] at h; cases h)⟩

private theorem jnz_fL {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun h => (by rw [hb] at h; cases h), fun _ => hq⟩

private theorem isTaggedScalar_and1_ne_L {x : BitVec 64} (h : isTaggedScalar x = true) :
    x &&& 1#64 ≠ 0#64 := by
  intro he; simp [isTaggedScalar, he] at h

private theorem isTaggedScalar_and1_eq_L {x : BitVec 64} (h : isTaggedScalar x = false) :
    x &&& 1#64 = 0#64 :=
  Classical.byContradiction fun hne => by simp [isTaggedScalar, hne] at h

private theorem bv64_add1_L {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem bv64_mul8_L (i : BitVec 64) (h : 8 * i.toNat < 2 ^ 64) :
    i * 8#64 = BitVec.ofNat 64 (8 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm, Nat.mod_eq_of_lt h]

private theorem lift_cell64_of_sep {mF m : Mem 64} {a v : BitVec 64} {R F : Mem 64 → Prop}
    (hm : (Eq mF ⋆ F) m) (h : (cell64 a v ⋆ R) mF) : ∃ R', (cell64 a v ⋆ R') m := by
  obtain ⟨_, m2, hu, hd, rfl, _⟩ := sep_iff.mp hm
  exact ⟨R ⋆ Eq m2, by have h1 := sep_iff.mpr ⟨mF, m2, hu, hd, h, rfl⟩; fperm h1⟩

private theorem sep_bytes_to_region_L {a : BitVec 64} {bs : List UInt8} {Q : Mem 64 → Prop}
    {m : Mem 64} (h : (bytes a bs ⋆ Q) m) : (region a bs.length ⋆ Q) m :=
  sep_mono (P := bytes a bs) (P' := region a bs.length) (fun _ hb => bytes_to_region hb) h

private theorem ctor_get0_L {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : (cell64 (p + 8#64) v ⋆ R) m) (hQ : Q (v, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  dsimp only [lkCtorGetSpec]
  have ha : p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
    change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
  exact ⟨v, R, by rw [ha]; exact hm, hQ⟩

private theorem ctor_get1_L {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : (cell64 (p + 16#64) v ⋆ R) m) (hQ : Q (v, ()) m) :
    lkCtorGetSpec (p, 1#32, ()) m Q X := by
  dsimp only [lkCtorGetSpec]
  have ha : p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  exact ⟨v, R, by rw [ha]; exact hm, hQ⟩

private theorem load_cell64_L {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a addr v : BitVec 64} {F : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs}
    (hm : (cell64 a v ⋆ F) m) (heq : addr = a) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (.imm addr) k) m := by
  subst heq; rw [wp_load]; exact ⟨v, loadVal_cell64 hm, hk⟩

private theorem store_cell64_L {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a addr old v : BitVec 64} {F : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (hm : (cell64 a old ⋆ F) m) (heq : addr = a)
    (hk : ∀ m', (cell64 a v ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) (.imm v) (.imm addr) k) m := by
  subst heq; rw [wp_store]
  obtain ⟨hs, hm'⟩ := store_cell64 v hm
  exact ⟨hs, hk _ hm'⟩

private theorem free_bytes_L {rt raw : BitVec 64} {cap : Nat} {bs : List UInt8}
    {regs : List RegionEntry} {live : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post []} {X : XPost}
    (hraw : raw ≠ 0#64) (hlv : live raw = some cap) (hlen : bs.length = cap)
    (hm : (MultiHeapInv rt regs live ⋆ bytes raw bs ⋆ F) m)
    (hQ : ∀ regs' m', SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' (live.erase raw) ⋆ F) m' → Q () m') :
    c0MheapFreeSpec (rt, raw, ()) m Q X := by
  dsimp only [c0MheapFreeSpec]
  refine ⟨regs, live, F, ?_⟩
  rw [ite_eq_right hraw]
  have hr : (MultiHeapInv rt regs live ⋆ region raw cap ⋆ F) m := by
    have h1 := sep_bytes_to_region_L (a := raw) (bs := bs) (by fperm hm)
    rw [hlen] at h1; fperm h1
  exact ⟨cap, hlv, hr, hQ⟩

private theorem allocMap_erase_insert_L {live : AllocMap} {p : BitVec 64} {cap : Nat}
    (hnone : live p = none) : AllocMap.erase (live.insert p cap) p = live := by
  funext q; unfold AllocMap.erase AllocMap.insert
  by_cases hq : q = p
  · subst hq; simp [hnone]
  · simp [hq]

private theorem allocMap_erase_insert_comm_L {live : AllocMap} {p q : BitVec 64} {capP capQ : Nat}
    (hne : p ≠ q) (hnoneP : live p = none) :
    AllocMap.erase ((live.insert p capP).insert q capQ) p = live.insert q capQ := by
  funext x; unfold AllocMap.erase AllocMap.insert
  by_cases hxp : x = p
  · subst hxp; simp [hne, hnoneP]
  · simp [hxp]

private theorem allocMap_erase_insert2_comm_L {live : AllocMap} {p q r : BitVec 64}
    {capP capQ capR : Nat} (hnePQ : p ≠ q) (hnePR : p ≠ r) (hnoneP : live p = none) :
    AllocMap.erase (((live.insert p capP).insert q capQ).insert r capR) p =
      (live.insert q capQ).insert r capR := by
  funext x; unfold AllocMap.erase AllocMap.insert
  by_cases hxp : x = p
  · subst hxp; simp [hnePQ, hnePR, hnoneP]
  · simp [hxp]

public section

/-! ## 1. Pure Read-Only `LkNameListReadAt` & Zero-`LkBaseWorld` `lk_level_lparams_to_levels` WP -/

/-- Pure read-only list of `lparams` pointers (`cur → nms`) in memory `m` (ZERO `LkBaseWorld`!). -/
@[expose] def LkNameListReadAt : BitVec 64 → List (BitVec 64) → Mem 64 → Prop
  | cur, [], _ => isTaggedScalar cur = true
  | cur, nm :: rest, m =>
    isTaggedScalar cur = false ∧
    (∃ R0, (cell64 (cur + 8#64) nm ⋆ R0) m) ∧
    (∃ tl R1, (cell64 (cur + 16#64) tl ⋆ R1) m ∧ LkNameListReadAt tl rest m)

/-- Framing monotonicity of `LkNameListReadAt` across memory extension `(Eq mR ⋆ F) m`. -/
theorem lkNameListReadAt_of_sep {mR m : Mem 64} {F : Mem 64 → Prop}
    (hm : (Eq mR ⋆ F) m) : ∀ {cur : BitVec 64} {nms : List (BitVec 64)},
      LkNameListReadAt cur nms mR → LkNameListReadAt cur nms m
  | _, [], h => h
  | cur, nm :: rest, ⟨hns, ⟨R0, h0⟩, ⟨tl, R1, h1, hrest⟩⟩ => by
    obtain ⟨_, m2, hu, hd, rfl, _⟩ := sep_iff.mp hm
    refine ⟨hns, ⟨R0 ⋆ Eq m2, ?_⟩, tl, R1 ⋆ Eq m2, ?_, lkNameListReadAt_of_sep hm hrest⟩
    · have h := sep_iff.mpr ⟨mR, m2, hu, hd, h0, rfl⟩; fperm h
    · have h := sep_iff.mpr ⟨mR, m2, hu, hd, h1, rfl⟩; fperm h

/-- Right-to-left CPS chain for Loop 3 of `lk_level_lparams_to_levels` backed by `sfDecGenSpec`,
`lkLevelMkParamGenSpec`, and `lkListConsGenSpec` (ZERO `LkBaseWorld`, ZERO `LkTwoZoneInv`)! -/
@[expose] def sfLevelLparamsBuildChain (rt raw : BitVec 64) (cap : Nat) :
    List (BitVec 64) → List UInt8 → BitVec 64 → Mem 64 → Post [i64] → Prop
  | [], tail, acc, m, Q =>
    tail.length = cap ∧
    (∃ (regs : List RegionEntry) (live : AllocMap) (F : Mem 64 → Prop),
      live raw = some cap ∧
      (MultiHeapInv rt regs live ⋆ bytes raw tail ⋆ F) m ∧
      ∀ regs' m', SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' (live.erase raw) ⋆ F) m' → Q (acc, ()) m')
  | nm :: revRest, tail, acc, m, Q =>
    8 * (revRest.length + 1) + tail.length = cap ∧
    (∃ F0, (bytes raw (bytes64 (revRest.reverse ++ [nm]) ++ tail) ⋆ F0) m) ∧
    lkCps lkIncSpec (nm, ()) (fun () =>
      lkCps lkLevelMkParamGenSpec (rt, nm, ()) (fun (p, ()) m1 =>
        if p = 0#64 then
          lkCps sfDecGenSpec (rt, acc, ()) (fun _ m2 =>
            ∃ (regs : List RegionEntry) (live : AllocMap) (F : Mem 64 → Prop),
              live raw = some cap ∧
              (MultiHeapInv rt regs live ⋆
                bytes raw (bytes64 revRest.reverse ++ (Int.toBytes 8 nm.toInt ++ tail)) ⋆ F) m2 ∧
              ∀ regs' m3, SameRegionsGeom regs regs' →
                (MultiHeapInv rt regs' (live.erase raw) ⋆ F) m3 → Q (0#64, ()) m3) m1
        else
          lkCps lkListConsGenSpec (rt, p, acc, ()) (fun (node, ()) m2 =>
            if node = 0#64 then
              ∃ (regs : List RegionEntry) (live : AllocMap) (F : Mem 64 → Prop),
                live raw = some cap ∧
                (MultiHeapInv rt regs live ⋆
                  bytes raw (bytes64 revRest.reverse ++ (Int.toBytes 8 nm.toInt ++ tail)) ⋆
                  F) m2 ∧
                ∀ regs' m3, SameRegionsGeom regs regs' →
                  (MultiHeapInv rt regs' (live.erase raw) ⋆ F) m3 → Q (0#64, ()) m3
            else
              sfLevelLparamsBuildChain rt raw cap revRest
                (Int.toBytes 8 nm.toInt ++ tail) node m2 Q)
            m1)) m

theorem sfLevelLparamsBuildChain_mono (rt raw : BitVec 64) (cap : Nat) :
    ∀ revNms tail acc m (Q1 Q2 : Post [i64]),
      (∀ r m', Q1 r m' → Q2 r m') →
      sfLevelLparamsBuildChain rt raw cap revNms tail acc m Q1 →
      sfLevelLparamsBuildChain rt raw cap revNms tail acc m Q2
  | [], tail, acc, m, Q1, Q2, imp, ⟨hlen, regs, live, F, hlv, hm, hQ⟩ =>
    ⟨hlen, regs, live, F, hlv, hm, fun regs' m' hg hm' => imp _ _ (hQ regs' m' hg hm')⟩
  | nm :: revRest, tail, acc, m, Q1, Q2, imp, ⟨htot, hbuf, hstep⟩ =>
    ⟨htot, hbuf, lkCps_mono lkIncSpec_mono hstep fun () m0 h0 =>
      lkCps_mono lkLevelMkParamGenSpec_mono h0 fun ⟨p, ⟨⟩⟩ m1 h1 => by
        dsimp only at h1 ⊢
        by_cases hp : p = 0#64
        · rw [ite_eq_left hp] at h1 ⊢
          exact lkCps_mono sfDecGenSpec_mono' h1 fun _ m2 ⟨regs, live, F, hlv, hm2, hQ⟩ =>
            ⟨regs, live, F, hlv, hm2, fun regs' m3 hg hm3 => imp _ _ (hQ regs' m3 hg hm3)⟩
        · rw [ite_eq_right hp] at h1 ⊢
          refine lkCps_mono lkListConsGenSpec_mono h1 fun ⟨node, ⟨⟩⟩ m2 h2 => ?_
          dsimp only at h2 ⊢
          by_cases hn : node = 0#64
          · rw [ite_eq_left hn] at h2 ⊢
            rcases h2 with ⟨regs, live, F, hlv, hm2, hQ⟩
            exact ⟨regs, live, F, hlv, hm2, fun regs' m3 hg hm3 => imp _ _ (hQ regs' m3 hg hm3)⟩
          · rw [ite_eq_right hn] at h2 ⊢
            exact sfLevelLparamsBuildChain_mono rt raw cap revRest _ node m2 Q1 Q2 imp h2⟩

/-- Exact zero-`LkBaseWorld` WP contract for `lk_level_lparams_to_levels(rt, lparams)`:
- Tagged-scalar `lparams` (`1#64`): returns `1#64` immediately with `0` allocations and unchanged
  memory `m`!
- Non-scalar finite list `nms` sitting in fixed external memory `mF` (disjoint from `MultiHeapInv`):
  allocates temp `8 * len` array via `c0_mheap_malloc`, fills `nms`, builds
  `[Level.param nm_0, ..., Level.param nm_{k-1}]` right-to-left via `sfLevelLparamsBuildChain`,
  and frees the temp array! -/
@[expose] def sfLevelLparamsToLevelsGenSpec : Spec [i64, i64] [i64] :=
  fun (rt, lp0, ()) m Q _ =>
    if isTaggedScalar lp0 = true then Q (1#64, ()) m
    else
      ∃ (nms : List (BitVec 64)) (regs : List RegionEntry) (live : AllocMap) (mF : Mem 64),
        0 < nms.length ∧
        (MultiHeapInv rt regs live ⋆ Eq mF) m ∧
        LkNameListReadAt lp0 nms mF ∧
        if 0x0FFFFFFF < nms.length then Q (0#64, ()) m
        else
          (∀ m1, MultiMayOom regs (8 * nms.length) →
            (MultiHeapInv rt regs live ⋆ Eq mF) m1 → Q (0#64, ()) m1) ∧
          (∀ (raw : BitVec 64) (regs1 : List RegionEntry) (cap : Nat)
             (bs : List UInt8) (m2 : Mem 64),
            SameRegionsGeom regs regs1 →
            raw ≠ 0#64 → raw.toNat % 16 = 0 →
            8 * nms.length ≤ cap → cap = allocCap (8 * nms.length) → cap ≤ 2 ^ 64 →
            live raw = none → bs.length = cap →
            (MultiHeapInv rt regs1 (live.insert raw cap) ⋆
             bytes raw (bytes64 nms ++ bs.drop (8 * nms.length)) ⋆ Eq mF) m2 →
            sfLevelLparamsBuildChain rt raw cap nms.reverse (bs.drop (8 * nms.length))
              1#64 m2 Q)

theorem sfLevelLparamsToLevelsGenSpec_mono : SpecMono sfLevelLparamsToLevelsGenSpec := by
  rintro ⟨rt, lp0, ⟨⟩⟩ m Q1 Q2 _ _ h imp
  dsimp only [sfLevelLparamsToLevelsGenSpec] at h ⊢
  by_cases hsc : isTaggedScalar lp0 = true
  · rw [ite_eq_left hsc] at h ⊢; exact imp _ _ h
  rw [ite_eq_right hsc] at h ⊢
  rcases h with ⟨nms, regs, live, mF, hpos, hm, hrd, hbr⟩
  refine ⟨nms, regs, live, mF, hpos, hm, hrd, ?_⟩
  by_cases hbig : 0x0FFFFFFF < nms.length
  · rw [ite_eq_left hbig] at hbr ⊢; exact imp _ _ hbr
  rw [ite_eq_right hbig] at hbr ⊢
  rcases hbr with ⟨hOom, hOk⟩
  exact ⟨fun m1 ho hm1 => imp _ _ (hOom m1 ho hm1),
    fun raw regs1 cap bs m2 hg hne hal hle hac hfit hnone hbs hm2 =>
      sfLevelLparamsBuildChain_mono rt raw cap nms.reverse _ 1#64 m2 Q1 Q2 imp
        (hOk raw regs1 cap bs m2 hg hne hal hle hac hfit hnone hbs hm2)⟩

/-- **REAL Compiled C0 WP of `lk_level_lparams_to_levels.body` (`0` `LkBaseWorld`!)**:
operates directly on `MultiHeapInv` + `sfDecGenSpec` + `lkLevelMkParamGenSpec` +
`lkListConsGenSpec`, cleanly handling live non-heap blocks (`st`, `kept`, `ctx`, `indNames`)! -/
theorem lk_level_lparams_to_levels_gen_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" sfDecGenSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hMkParam : Γ.Has "lk_level_mk_param" lkLevelMkParamGenSpec)
    (hCons : Γ.Has "lk_list_cons" lkListConsGenSpec) :
    ∀ xs m Q X, sfLevelLparamsToLevelsGenSpec xs m Q X →
      Func.wp Γ lk_level_lparams_to_levels.body xs m Q X := by
  dsimp [lk_level_lparams_to_levels]
  rintro ⟨rt, lp0, ⟨⟩⟩ m0 Q X hs
  unfold Func.wp lk_level_lparams_to_levels_body
  simp only [wp_let_and_eq, wp_let_cmp_eq, wp_jnz, wp_ret, vals_nil, vals_cons,
    Arg.val_var, Arg.val_imm, evalBits_ne_bne, lift2, liftCmp, cast_eq,
    bne_iff_ne, bne_eq_false_iff_eq]
  dsimp only [sfLevelLparamsToLevelsGenSpec] at hs
  by_cases hsc0 : isTaggedScalar lp0 = true
  · rw [ite_eq_left hsc0] at hs
    have hand := isTaggedScalar_and1_ne_L hsc0
    exact ⟨fun _ => hs, fun h => absurd h hand⟩
  rw [ite_eq_right hsc0] at hs
  have hscF : isTaggedScalar lp0 = false := Bool.eq_false_iff.mpr hsc0
  have hand0 := isTaggedScalar_and1_eq_L hscF
  rcases hs with ⟨nms0, regs, live, mF, hpos0, hm0, hrdF, hbr0⟩
  refine ⟨fun h => absurd hand0 h, fun _ => ?_⟩
  -- Loop 1: count length of `lp0` up to `0x0FFFFFFF`
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List (BitVec 64))
    (fun st => (st.1, st.2.1, ())) (fun st => st.2.2.length)
    (fun st => LkNameListReadAt st.2.1 st.2.2 mF ∧ st.1.toNat + st.2.2.length = nms0.length ∧
      st.1.toNat ≤ 0x0FFFFFFF)
    (fun _ => Eq m0) emp
    (fun _L hL => hL (0#64, lp0, nms0) m0
      ⟨hrdF, by dsimp; simp, by dsimp; decide⟩ (by rw [sep_emp]))
    fun _L ⟨len, cur, rem⟩ m1 ⟨hrem, hsum, hle⟩ hm1 ih1 => ?_
  rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at ⊢; dsimp only at hrem hsum hle
  simp only [Blocks.get_here, wp_let_and_eq, wp_let_cmp_eq, wp_let_add_eq,
    wp_let_shl_eq, wp_jnz, wp_ret, vals_nil, vals_cons, Arg.val_var, Arg.val_imm,
    evalBits_eq_beq, evalBits_uge_eq, lift2, liftCmp, cast_eq,
    beq_iff_eq, beq_eq_false_iff_ne]
  cases rem with
  | cons nm tlRem =>
    rcases hrem with ⟨hnsC, _, ⟨tlP, R1F, hmTlF, hremTlF⟩⟩
    obtain ⟨R1, hmTl⟩ := lift_cell64_of_sep (by fperm hm0) hmTlF
    have handC := isTaggedScalar_and1_eq_L hnsC
    refine ⟨fun _ => ?_, fun h => absurd handC h⟩
    by_cases hbig : 0x0FFFFFFF ≤ len.toNat
    · have huge : (0x0FFFFFFF#64 : BitVec 64).ule len = true := by unfold BitVec.ule; simp [hbig]
      have hbig0 : 0x0FFFFFFF < nms0.length := by simp at hsum; omega
      rw [ite_eq_left hbig0] at hbr0
      clear ih1; exact jnz_tL huge hbr0
    · have huge : (0x0FFFFFFF#64 : BitVec 64).ule len = false := by unfold BitVec.ule; simp [hbig]
      refine jnz_fL huge ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine ctor_get1_L hmTl ?_
      have hl1 := bv64_add1_L (a := len) (by omega)
      exact ih1 (len + 1#64, tlP, tlRem) m0 (by simp)
        ⟨hremTlF, by dsimp only; simp at hsum; rw [hl1]; omega,
          by dsimp only; rw [hl1]; omega⟩ (by rw [sep_emp])
  | nil =>
    have handC := isTaggedScalar_and1_ne_L hrem
    have hlenEq : len.toNat = nms0.length := by simp at hsum; exact hsum
    have hltBig : ¬ (0x0FFFFFFF < nms0.length) := by omega
    rw [ite_eq_right hltBig] at hbr0
    rcases hbr0 with ⟨hOom, hOk⟩
    clear ih1; refine ⟨fun h => absurd h handC, fun _ => ?_⟩
    apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
    have hsh3 : (len <<< ((3 : BitVec 64).toNat % 64)).toNat = 8 * nms0.length := by
      have h3 : (3 : BitVec 64).toNat % 64 = 3 := by decide
      rw [h3, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hlenEq, Nat.mul_comm,
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨regs, live, Eq mF, hm0, fun raw m1 hres => ?_⟩
    rcases hres with ⟨rfl, hoom, hm1⟩ |
        ⟨regs1, cap, hgeom, hraw0, hal, hle8, hac, _, _, hfit, hnone, hm1⟩
    · rw [hsh3] at hoom
      simp only [wp_let_cmp_eq, wp_jnz, wp_ret, vals_nil, vals_cons, Arg.val_var, Arg.val_imm,
        evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
      exact ⟨fun _ => hOom m1 hoom hm1, fun h => absurd rfl h⟩
    · rw [hsh3] at hle8 hac
      obtain ⟨bs1, hbs1Len, hm1b⟩ := region_sep_unpack
        (by fperm hm1 : (region raw cap ⋆ (MultiHeapInv rt regs1 (live.insert raw cap) ⋆ Eq mF)) m1)
      have hm1c : (MultiHeapInv rt regs1 (live.insert raw cap) ⋆ bytes raw bs1 ⋆ Eq mF) m1 := by
        fperm hm1b
      simp only [wp_let_cmp_eq, wp_jnz, Arg.val_var, Arg.val_imm,
        evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
      refine ⟨fun h => absurd h hraw0, fun _ => ?_⟩
      -- Loop 2: fill `arr[0..len-1]` from `lp0` (disjoint from `Eq mF`!)
      refine wp_while_record (ts := [i64, i64])
        (α := BitVec 64 × BitVec 64 × List (BitVec 64) × List (BitVec 64) × List UInt8)
        (fun st => (st.1, st.2.1, ())) (fun st => st.2.2.2.1.length)
        (fun st => let (cur2, i, filled, rem2, tail) := st
          LkNameListReadAt cur2 rem2 mF ∧
          filled.length = i.toNat ∧ i.toNat ≤ nms0.length ∧ filled ++ rem2 = nms0 ∧
          8 * filled.length + tail.length = cap ∧ tail = bs1.drop (8 * filled.length))
        (fun st => MultiHeapInv rt regs1 (live.insert raw cap) ⋆
           bytes raw (bytes64 st.2.2.1 ++ st.2.2.2.2) ⋆ Eq mF) emp
        (fun _L2 hL2 => hL2 (lp0, 0#64, [], nms0, bs1) m1
          ⟨hrdF, rfl, Nat.zero_le _, rfl, by simp [hbs1Len], by simp⟩
          (by rw [sep_emp]; simpa [bytes64] using hm1c))
        fun _L2 ⟨cur2, i, filled, rem2, tail⟩ m2 ⟨hrem2, hflen, hile, hsplit, htot, htailEq⟩
          hm2 ih2 => ?_
      rw [sep_emp] at hm2; dsimp only [Blocks.get]
      simp only [Blocks.get_here, wp_let_cmp_eq, wp_jnz, Arg.val_var,
        evalBits_ult_eq, liftCmp, cast_eq]
      cases rem2 with
      | cons nm tlRem =>
        rcases hrem2 with ⟨_, ⟨R0F, hmHdF⟩, ⟨tlP, R1F, hmTlF, hremTlF⟩⟩
        have hiLt : i.toNat < nms0.length := by
          have := congrArg List.length hsplit; simp at this; omega
        have hult : i.ult len = true := by simp [BitVec.ult, hlenEq, hiLt]
        obtain ⟨R0, hmHd⟩ := lift_cell64_of_sep (by fperm hm2) hmHdF
        refine ⟨fun _ => ?_, fun h => (by rw [hult] at h; cases h)⟩
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ctor_get0_L hmHd ?_
        obtain ⟨_, hsp⟩ := bytes_u64_push_split (stk := raw) (xs := filled) (tail := tail)
          (F := MultiHeapInv rt regs1 (live.insert raw cap) ⋆ Eq mF)
          (by omega) (by omega) (by fperm hm2)
        simp only [lift2]
        refine store_cell64_L hsp (by
          change raw + i * 8#64 = _; rw [bv64_mul8_L i (by omega), hflen]) fun m3 hm3 => ?_
        have hm3' : (MultiHeapInv rt regs1 (live.insert raw cap) ⋆
            bytes raw (bytes64 (filled ++ [nm]) ++ tail.drop 8) ⋆ Eq mF) m3 := by
          have h := bytes_u64_push_merge (stk := raw) (x := nm) (xs := filled)
            (tail' := tail.drop 8) (F := MultiHeapInv rt regs1 (live.insert raw cap) ⋆ Eq mF)
            (by rw [List.length_drop]; omega) hm3
          fperm h
        obtain ⟨R1, hmTl⟩ := lift_cell64_of_sep (by fperm hm3') hmTlF
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ctor_get1_L hmTl ?_
        have hi1 := bv64_add1_L (a := i) (by omega)
        have hdropEq : tail.drop 8 = bs1.drop (8 * (filled ++ [nm]).length) := by
          rw [htailEq, List.drop_drop]; congr 1; simp; omega
        simp only [wp_let_add_eq, wp_jump, vals_nil, vals_cons, Arg.val_var, Arg.val_imm, lift2]
        exact ih2 (tlP, i + 1#64, filled ++ [nm], tlRem, tail.drop 8) m3 (by simp)
          ⟨hremTlF, by simp [hflen, hi1], by rw [hi1]; omega,
            by simpa [List.append_assoc] using hsplit,
            by simp [List.length_drop]; omega, hdropEq⟩
          (by rw [sep_emp]; exact hm3')
      | nil =>
        have hfi : nms0 = filled := by simpa using hsplit.symm
        subst hfi
        have hult : i.ult len = false := by simp [BitVec.ult, hlenEq, hflen]
        have hcapFitL : cap ≤ 2 ^ 64 := by omega
        clear ih2; refine ⟨fun h => (by rw [hult] at h; cases h), fun _ => ?_⟩
        rw [htailEq] at hm2 htot
        have hCh0 := hOk raw regs1 cap bs1 m2 hgeom hraw0 hal hle8 hac hcapFitL
          hnone hbs1Len hm2
        -- Loop 3: build `Level.param` list right-to-left
        refine wp_while_record (ts := [i64, i64])
          (α := BitVec 64 × BitVec 64 × List (BitVec 64) × List UInt8)
          (fun st => (st.1, st.2.1, ())) (fun st => st.2.2.1.length)
          (fun st => st.2.2.1.length = st.1.toNat)
          (fun st => fun mx => sfLevelLparamsBuildChain rt raw cap st.2.2.1 st.2.2.2 st.2.1 mx Q)
          emp
          (fun _L3 hL3 => hL3 (len, 1#64, nms0.reverse, bs1.drop (8 * nms0.length)) m2
            (by simp [hlenEq]) (by rw [sep_emp]; exact hCh0))
          fun _L3 ⟨remLen, acc, revNms, tail3⟩ m3 hplen hCh3 ih3 => ?_
        rw [sep_emp] at hCh3; dsimp only [Blocks.get] at hplen hCh3 ⊢
        simp only [Blocks.get_here, wp_let_cmp_eq, wp_jnz, Arg.val_var,
          Arg.val_imm, evalBits_ugt_eq, liftCmp, cast_eq]
        cases revNms with
        | nil =>
          have hremZ : remLen = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hplen.symm)
          subst hremZ; clear ih3
          rcases hCh3 with ⟨htlen, regs3, live3, F3, hlv3, hm3, hQ3⟩
          refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
          exact free_bytes_L hraw0 hlv3 htlen hm3 fun regs' m' hg hm' => by
            simp only [wp_ret, vals_nil, vals_cons, Arg.val_var]; exact hQ3 regs' m' hg hm'
        | cons nm revRest =>
          have hpos : 0 < remLen.toNat := by simp at hplen; omega
          have hugt : (0#64 : BitVec 64).ult remLen = true := by unfold BitVec.ult; simp [hpos]
          have hsub : (remLen - 1#64).toNat = revRest.length := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
              show (1#64 : BitVec 64).toNat = 1 from rfl]; simp at hplen; omega
          rcases hCh3 with ⟨htot3, ⟨F0, hbuf3⟩, hStep3⟩
          have hfit3 : 8 * (revRest.reverse.length + 1) + tail3.length ≤ 2 ^ 64 := by
            rw [List.length_reverse]; omega
          have hm3_pop := bytes_u64_pop_split (stk := raw) (x := nm) (xs := revRest.reverse)
            (tail := tail3) (F := F0) hfit3 hbuf3
          refine jnz_tL hugt ?_
          simp only [wp_let_sub_eq, wp_let_mul_eq, wp_let_add_eq, Arg.val_var, Arg.val_imm, lift2]
          refine load_cell64_L hm3_pop (by
            change raw + (remLen - 1#64) * 8#64 = _
            rw [bv64_mul8_L (remLen - 1#64) (by rw [hsub]; omega), hsub, List.length_reverse]) ?_
          refine wp_call_m hInc lkIncSpec_mono hStep3 fun () m4 h4 => ?_
          refine wp_call_m hMkParam lkLevelMkParamGenSpec_mono h4 fun ⟨p, ⟨⟩⟩ m5 h5 => ?_
          dsimp only at h5
          simp only [wp_let_cmp_eq, wp_jnz, Arg.val_var, Arg.val_imm,
            evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
          by_cases hp0 : p = 0#64
          · rw [ite_eq_left hp0] at h5; subst hp0; clear ih3
            refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            refine wp_call_m hDec sfDecGenSpec_mono' h5
              fun _ m6 ⟨regs6, live6, F6, hlv6, hm6, hQ6⟩ => ?_
            have hlen6 : (bytes64 revRest.reverse ++ (Int.toBytes 8 nm.toInt ++ tail3)).length =
                cap := by
              rw [List.length_append, bytes64_length, List.length_reverse,
                List.length_append, Int.toBytes_length]; omega
            apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
            exact free_bytes_L hraw0 hlv6 hlen6 hm6 fun regs' m' hg hm' => by
              simp only [wp_ret, vals_nil, vals_cons, Arg.val_imm]; exact hQ6 regs' m' hg hm'
          · rw [ite_eq_right hp0] at h5
            refine ⟨fun h => absurd h hp0, fun _ => ?_⟩
            refine wp_call_m hCons lkListConsGenSpec_mono h5 fun ⟨node, ⟨⟩⟩ m6 h6 => ?_
            dsimp only at h6
            simp only [wp_let_cmp_eq, wp_jnz, Arg.val_var, Arg.val_imm,
              evalBits_eq_beq, liftCmp, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
            by_cases hn0 : node = 0#64
            · rw [ite_eq_left hn0] at h6; subst hn0; clear ih3
              rcases h6 with ⟨regs6, live6, F6, hlv6, hm6, hQ6⟩
              have hlen6 : (bytes64 revRest.reverse ++ (Int.toBytes 8 nm.toInt ++ tail3)).length =
                  cap := by
                rw [List.length_append, bytes64_length, List.length_reverse,
                  List.length_append, Int.toBytes_length]; omega
              refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
              exact free_bytes_L hraw0 hlv6 hlen6 hm6 fun regs' m' hg hm' => by
                simp only [wp_ret, vals_nil, vals_cons, Arg.val_imm]; exact hQ6 regs' m' hg hm'
            · rw [ite_eq_right hn0] at h6
              refine ⟨fun h => absurd h hn0, fun _ => ?_⟩
              simp only [wp_jump, vals_nil, vals_cons, Arg.val_var]
              exact ih3 (remLen - 1#64, node, revRest, Int.toBytes 8 nm.toInt ++ tail3) m6
                (by simp) hsub.symm (by rw [sep_emp]; exact h6)

/-! ## 2. Concrete Frame-Preserving Corollaries (`nil` & Singleton `[nm]`) -/

/-- Tagged-scalar `lparams` (`1#64`, covering `False`, `Nat`, `String`, `UInt64`, `ByteArray`):
`sfLevelLparamsToLevelsGenSpec` returns `1#64` immediately preserving ANY predicate `P m`! -/
theorem sfLevelLparamsToLevelsGen_nil_pres {rt lp0 : BitVec 64} {P : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hSc : isTaggedScalar lp0 = true) (hP : P m)
    (hSpec : sfLevelLparamsToLevelsGenSpec (rt, lp0, ()) m Q X) :
    sfLevelLparamsToLevelsGenSpec (rt, lp0, ()) m
      (fun (r, ()) m' => Q (r, ()) m' ∧ r = 1#64 ∧ P m') X := by
  dsimp only [sfLevelLparamsToLevelsGenSpec] at hSpec ⊢
  rw [ite_eq_left hSc] at hSpec ⊢
  exact ⟨hSpec, rfl, hP⟩

/-- Singleton `lparams = [nm]` exact-RC constructor for `sfLevelLparamsToLevelsGenSpec` under
arbitrary live non-heap blocks (`st`, `kept`) with tagged-scalar `nm` (`isTaggedScalar nm = true`):
allocates `Level.param nm` + `List.cons`, frees temp array `raw`, and preserves ALL disjoint memory
`F` (or cleanly returns `0#64` on any OOM with `F` intact)! -/
theorem sfLevelLparamsToLevelsGen_singleton_scalar_ok {rt lp0 nm : BitVec 64}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hlpNs : isTaggedScalar lp0 = false)
    (hnmSc : isTaggedScalar nm = true)
    (hdel0 : rm.delLen = 0) (hloLt : rm.liveObjs + 2 < 2 ^ 64)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
           cell64 (lp0 + 8#64) nm ⋆ cell64 (lp0 + 16#64) 1#64 ⋆ F) m)
    (hOomQ : ∀ regs' m', SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆
       cell64 (lp0 + 8#64) nm ⋆ cell64 (lp0 + 16#64) 1#64 ⋆ F) m' → Q (0#64, ()) m')
    (hOkQ : ∀ (node p : BitVec 64) (capN capP : Nat) (regs' : List RegionEntry) (m' : Mem 64),
      SameRegionsGeom regs regs' →
      node ≠ 0#64 → isTaggedScalar node = false → p ≠ 0#64 → isTaggedScalar p = false →
      24 ≤ capN → capN ≤ 2 ^ 64 → 24 ≤ capP → capP ≤ 2 ^ 64 →
      live p = none → (live.insert p capP) node = none →
      (MultiHeapInv rt regs' ((live.insert p capP).insert node capN) ⋆
       lkRtMetaMem rt { rm with liveObjs := rm.liveObjs + 2 } ⋆
       LeanObjHdr.bytesRep.atPtr node (lkMkCtorHdr 1 2 0) ⋆
       cell64 (node + 8#64) p ⋆ cell64 (node + 16#64) 1#64 ⋆
       region (node + 24#64) (capN - 24) ⋆
       LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆
       cell64 (p + 8#64) nm ⋆
       cell64 (p + 16#64) (lkLevelMkData (lkMixHash 2239#64 1723#64) 0 false true) ⋆
       region (p + 24#64) (capP - 24) ⋆
       cell64 (lp0 + 8#64) nm ⋆ cell64 (lp0 + 16#64) 1#64 ⋆ F) m' →
      Q (node, ()) m') :
    sfLevelLparamsToLevelsGenSpec (rt, lp0, ()) m Q X := by
  have hlpF : ¬ (isTaggedScalar lp0 = true) := by simp [hlpNs]
  dsimp only [sfLevelLparamsToLevelsGenSpec]; rw [ite_eq_right hlpF]
  have hmf0 : (MultiHeapInv rt regs live ⋆ (lkRtMetaMem rt rm ⋆
      cell64 (lp0 + 8#64) nm ⋆ cell64 (lp0 + 16#64) 1#64 ⋆ F)) m := by fperm hm
  obtain ⟨mMh, mF, hu0, hd0, hMh, hmF⟩ := sep_iff.mp hmf0
  have hmEq : (MultiHeapInv rt regs live ⋆ Eq mF) m := sep_iff.mpr ⟨mMh, mF, hu0, hd0, hMh, rfl⟩
  refine ⟨[nm], regs, live, mF, by simp, hmEq,
    ⟨hlpNs, ⟨_, by fperm hmF⟩, 1#64, _, by fperm hmF, by simp [LkNameListReadAt]; decide⟩, ?_⟩
  rw [ite_eq_right (by simp)]
  refine ⟨fun m1 _ hm1 => hOomQ regs m1 (sameRegionsGeom_refl_i7 regs)
    (by
      have h := sep_mono_r (P := MultiHeapInv rt regs live) (Q := Eq mF)
        (fun _ h => h ▸ hmF) hm1
      fperm h),
    fun raw regs1 cap bs m2 hg1 hrawNe _ hcap8 _ hcapFit hrawNone hbsLen hm2 => ?_⟩
  have htot1 : 8 * (0 + 1) + (bs.drop 8).length = cap := by
    simp only [List.length_singleton] at hcap8
    simp only [List.length_drop, hbsLen]; omega
  refine ⟨htot1, ⟨_, by simpa [List.reverse_singleton] using (by fperm hm2)⟩, ?_⟩
  -- `lk_inc(nm)`: no-op for scalar `nm`
  dsimp only [lkCps, lkIncSpec]; rw [ite_eq_left (Or.inr hnmSc)]
  -- `lk_level_mk_param(rt, nm)` via `lkLevelMkParamGenSpec`
  have hm2F : (MultiHeapInv rt regs1 (live.insert raw cap) ⋆ lkRtMetaMem rt rm ⋆
      (bytes raw (bytes64 [nm] ++ bs.drop 8) ⋆
       cell64 (lp0 + 8#64) nm ⋆ cell64 (lp0 + 16#64) 1#64 ⋆ F)) m2 := by
    have h := sep_mono_r (fun _ h => h ▸ hmF) (by fperm hm2 :
      ((MultiHeapInv rt regs1 (live.insert raw cap) ⋆
        bytes raw (bytes64 [nm] ++ bs.drop 8)) ⋆ Eq mF) m2)
    fperm h
  have hnh2 : lkNameHashAt nm 1723#64 m2 := by
    dsimp only [lkNameHashAt]; rw [ite_eq_left hnmSc]
  refine ⟨1723#64, regs1, live.insert raw cap, rm, _, hnh2, hm2F, ?_, ?_⟩
  · -- OOM in `lk_level_mk_param`: `sfDecGenSpec (rt, nm)` no-op, `sfDecGenSpec (rt, 1#64)` no-op,
    -- free `raw`, call `hOomQ`!
    intro m3 _ hm3
    refine sfDecGen_scalar (Or.inr hnmSc) ?_
    dsimp only; rw [ite_eq_left rfl]
    refine sfDecGen_scalar (Or.inr (by decide)) ?_
    refine ⟨regs1, live.insert raw cap, _, by simp [AllocMap.insert],
      by simpa [bytes64] using (by fperm hm3), fun regs2 m4 hg2 hm4 => ?_⟩
    rw [allocMap_erase_insert_L hrawNone] at hm4
    exact hOomQ regs2 m4 (sameRegionsGeom_trans_i7 hg1 hg2) (by fperm hm4)
  · -- Success in `lk_level_mk_param`: got `p`, now call `lk_list_cons(rt, p, 1#64)`!
    rintro p m3 ⟨regs2, capP, hg2, hpNe, hpAl, hpNs, hcapP24, _, hcapPFit, hpNone, hm3⟩
    dsimp only; rw [ite_eq_right hpNe]
    have hpNeRaw : p ≠ raw := fun h => by subst h; simp [AllocMap.insert] at hpNone
    have hliveP : live p = none := by simpa [AllocMap.insert, hpNeRaw] using hpNone
    let rm1 : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    have hrm1Lo : rm1.liveObjs = rm.liveObjs + 1 := by
      dsimp [rm1]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    refine ⟨regs2, (live.insert raw cap).insert p capP, rm1, _, by fperm hm3, ?_, ?_⟩
    · -- OOM in `lk_list_cons`: `sfDecGenSpec (rt, p)` frees `p` (since `nm` is scalar!),
      -- `sfDecGenSpec (rt, 1#64)` no-op, free `raw`, call `hOomQ`!
      intro m4 _ hm4
      refine Or.inr ⟨hpNe, hpNs, lkMkCtorHdr 4 1 8, _, 1, rfl, by fperm hm4, ?_⟩
      dsimp only [sfDecDrainLoopSpec, sfCps, sfDropChildrenGenSpec]
      refine ⟨lkMkCtorHdr 4 1 8, _, by fperm hm4, ?_⟩
      rw [ite_eq_right (by decide : (lkMkCtorHdr 4 1 8).tag ≠ 249#8)]
      refine ⟨by decide, [nm], rfl, ?_⟩
      dsimp only [sfDropChildrenLoopSpec, sfCps, sfDecChildGenSpec]
      have ha0 : p + 8#64 + BitVec.ofNat 64 (0 * 8) = p + 8#64 := by bv_omega
      refine ⟨⟨_, by rw [ha0]; fperm hm4⟩, ?_⟩
      rw [ite_eq_left (Or.inr hnmSc)]
      refine ⟨rfl, _, by rw [ha0]; fperm hm4, fun m5 hm5 => ?_⟩
      rw [ha0] at hm5
      have hm5a : (cell64 (p + 8#64) 1#64 ⋆
          (cell64 (p + 16#64) (lkLevelMkData (lkMixHash 2239#64 1723#64) 0 false true) ⋆
           region (p + 24#64) (capP - 24) ⋆
           MultiHeapInv rt regs2 ((live.insert raw cap).insert p capP) ⋆ lkRtMetaMem rt rm1 ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆
           bytes raw (bytes64 [nm] ++ bs.drop 8) ⋆
           cell64 (lp0 + 8#64) nm ⋆ cell64 (lp0 + 16#64) 1#64 ⋆ F)) m5 := by fperm hm5
      have h1 := sep_mono (P := cell64 (p + 8#64) 1#64) (P' := region (p + 8#64) 8)
        (fun _ hc => cell64_to_region8 hc) hm5a
      have h2 := sep_mono (P := cell64 (p + 16#64)
          (lkLevelMkData (lkMixHash 2239#64 1723#64) 0 false true))
        (P' := region (p + 16#64) 8) (fun _ hc => cell64_to_region8 hc) (by fperm h1)
      have hA : (region (p + 8#64) 8 ⋆ region (p + 16#64) 8) = region (p + 8#64) 16 := by
        have e : p + 16#64 = p + 8#64 + BitVec.ofNat 64 8 := by bv_omega
        rw [e]; exact region_merge_eq rfl (by decide)
      have hB : (region (p + 8#64) 16 ⋆ region (p + 24#64) (capP - 24)) =
          region (p + 8#64) (capP - 8) := by
        have e : p + 24#64 = p + 8#64 + BitVec.ofNat 64 16 := by bv_omega
        rw [e]; exact region_merge_eq (by omega) (by omega)
      have h3 : (((region (p + 8#64) 8 ⋆ region (p + 16#64) 8) ⋆
          region (p + 24#64) (capP - 24)) ⋆
          (MultiHeapInv rt regs2 ((live.insert raw cap).insert p capP) ⋆ lkRtMetaMem rt rm1 ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆
           bytes raw (bytes64 [nm] ++ bs.drop 8) ⋆
           cell64 (lp0 + 8#64) nm ⋆ cell64 (lp0 + 16#64) 1#64 ⋆ F)) m5 := by fperm h2
      rw [hA, hB] at h3
      have hH : (LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆
          (region (p + 8#64) (capP - 8) ⋆
           MultiHeapInv rt regs2 ((live.insert raw cap).insert p capP) ⋆
           lkRtMetaMem rt rm1 ⋆ bytes raw (bytes64 [nm] ++ bs.drop 8) ⋆
           cell64 (lp0 + 8#64) nm ⋆ cell64 (lp0 + 16#64) 1#64 ⋆ F)) m5 := by fperm h3
      have hm5' : (cell64 p (lkMkCtorHdr 4 1 8).toWord ⋆ region (p + 8#64) (capP - 8) ⋆
          MultiHeapInv rt regs2 ((live.insert raw cap).insert p capP) ⋆ lkRtMetaMem rt rm1 ⋆
          (bytes raw (bytes64 [nm] ++ bs.drop 8) ⋆
           cell64 (lp0 + 8#64) nm ⋆ cell64 (lp0 + 16#64) 1#64 ⋆ F)) m5 := by
        have hC : (cell64 p (lkMkCtorHdr 4 1 8).toWord ⋆ _) m5 := hH; fperm hC
      refine ⟨rfl, (lkMkCtorHdr 4 1 8).toWord, capP, regs2, (live.insert raw cap).insert p capP,
        rm1, _, hpNe, by omega, hcapPFit, by simp [AllocMap.insert], by omega, by omega, hm5',
        fun regs3 m6 hg3 => ?_⟩
      rw [dite_eq_left (by dsimp [rm1]; exact hdel0), allocMap_erase_insert_L hpNone]
      intro hm6
      have hrmBack : { rm1 with liveObjs := rm1.liveObjs - 1 } = rm := by
        cases rm; dsimp [rm1] at hrm1Lo ⊢; congr 1; omega
      rw [hrmBack] at hm6
      refine sfDecGen_scalar (Or.inr (by decide)) ?_
      rw [ite_eq_left rfl]
      refine ⟨regs3, live.insert raw cap, _, by simp [AllocMap.insert],
        by simpa [bytes64] using (by fperm hm6), fun regs4 m7 hg4 hm7 => ?_⟩
      rw [allocMap_erase_insert_L hrawNone] at hm7
      exact hOomQ regs4 m7
        (sameRegionsGeom_trans_i7 hg1 (sameRegionsGeom_trans_i7 hg2
          (sameRegionsGeom_trans_i7 hg3 hg4))) (by fperm hm7)
    · -- Success in `lk_list_cons`: got `node`, free temp `raw`, call `hOkQ`!
      rintro node m4 ⟨regs3, capN, hg3, hnNe, hnAl, hnNs, hcapN24, _, hcapNFit, hnNone, hm4⟩
      dsimp only; rw [ite_eq_right hnNe]
      have hnNeP : node ≠ p := fun h => by subst h; simp [AllocMap.insert] at hnNone
      have hnNeRaw : node ≠ raw := fun h => by subst h; simp [AllocMap.insert, hnNeP] at hnNone
      have hliveN : (live.insert p capP) node = none := by
        simpa [AllocMap.insert, hnNeP, hnNeRaw] using hnNone
      have hlenT : (Int.toBytes 8 nm.toInt ++ bs.drop 8).length = cap := by
        simp only [List.length_singleton] at hcap8
        rw [List.length_append, Int.toBytes_length, List.length_drop, hbsLen]; omega
      have hliveRaw : (((live.insert raw cap).insert p capP).insert node capN) raw = some cap := by
        simp [AllocMap.insert, Ne.symm hnNeRaw, Ne.symm hpNeRaw]
      refine ⟨hlenT, regs3, ((live.insert raw cap).insert p capP).insert node capN, _, hliveRaw,
        by simpa [bytes64] using (by fperm hm4), fun regs4 m5 hg4 hm5 => ?_⟩
      rw [allocMap_erase_insert2_comm_L (Ne.symm hpNeRaw) (Ne.symm hnNeRaw) hrawNone] at hm5
      have hrm2 : { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } =
          { rm with liveObjs := rm.liveObjs + 2 } := by
        have hlo2 : (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat = rm.liveObjs + 2 := by
          rw [hrm1Lo, BitVec.toNat_add, BitVec.toNat_ofNat,
            show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hlo2]
      rw [hrm2] at hm5
      exact hOkQ node p capN capP regs4 m5
        (sameRegionsGeom_trans_i7 hg1 (sameRegionsGeom_trans_i7 hg2
          (sameRegionsGeom_trans_i7 hg3 hg4)))
        hnNe hnNs hpNe hpNs hcapN24 hcapNFit hcapP24 hcapPFit hliveP hliveN (by fperm hm5)

/-! ## 3. Upgraded Compiled Nested-Tail Environment (`MR 78` `envOr` Pattern, `0` Mocks) -/

/-- Exact `11`-function upgraded spec table replacing legacy `LkBaseWorld` & `LkTwoZoneInv`-bound
specs in `lkFullBase0Env` / `lkFullLayer1Env` strictly via `envOr` (`0` mocks, `0` new C0
functions — EVERY function is literally in `lkAddDeclIndFullMod.fns`), parameterized by the
exact-RC `lk_expr_instantiate1` spec (`inst1Spec`, instantiated with `UnivAlgExprWpInst`'s
`lkExprInstantiate1RcSpec` without blowing up LSP RAM)! -/
@[expose] def lkIndNestedTailCloseExtraSpecs (inst1Spec : Spec [i64, i64, i64] [i64]) :
    List SpecEntry :=
  [ ⟨"lk_dec", [i64, i64], [i32], sfDecGenSpec, false⟩
  , ⟨"lk_ngen_destroy", [i64, i64], [], sfNgenDestroyGenSpec, false⟩
  , ⟨"lk_lctx_destroy", [i64, i64], [], lkLctxDestroyGenSpec, false⟩
  , ⟨"lk_ind_objvec_destroy", [i64, i64], [], lkIndObjVecDestroyGenSpec, false⟩
  , ⟨"lk_ind_objvec_push_owned", [i64, i64, i64], [i32], lkIndObjVecPushOwnedGenSpec, false⟩
  , ⟨"lk_ind_objvec_push_borrowed", [i64, i64, i64], [i32], lkIndObjVecPushBorrowedGenSpec, false⟩
  , ⟨"lk_list_cons", [i64, i64, i64], [i64], lkListConsGenSpec, false⟩
  , ⟨"lk_level_mk_param", [i64, i64], [i64], lkLevelMkParamGenSpec, false⟩
  , ⟨"lk_level_lparams_to_levels", [i64, i64], [i64], sfLevelLparamsToLevelsGenSpec, false⟩
  , ⟨"lk_expr_instantiate1", [i64, i64, i64], [i64], inst1Spec, false⟩
  , ⟨"lk_nested_state_destroy", [i64, i32], [], lkNestedStateDestroyGenSpec, false⟩ ]

/-- Upgraded compiled nested-tail environment extending ANY `Γbase` strictly via `envOr` (`0`
mocks, `0` `Env.override`) with exact-RC / `sfDecGenSpec` specs for all `11` nested-tail callees! -/
@[expose] def lkIndNestedTailCloseEnv (inst1Spec : Spec [i64, i64, i64] [i64]) (Γbase : Env) :
    Env :=
  envOr Γbase (Env.ofTable (lkIndNestedTailCloseExtraSpecs inst1Spec))

private theorem ofTable_has_L {tbl : List SpecEntry} {e : SpecEntry}
    (hMem : e ∈ tbl) (hNd : (tbl.map (·.name)).Nodup)
    (hNoEx : e.noExit = false) :
    (Env.ofTable tbl).Has e.name e.spec := by
  intro xs m Q X hs
  induction tbl with
  | nil => cases hMem
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at hNd
    dsimp only [Env.ofTable]
    rcases List.mem_cons.mp hMem with rfl | hR
    · exact Or.inl ⟨⟨rfl, rfl, rfl⟩, by
        dsimp only [SpecEntry.cast, SpecEntry.eff]; rw [hNoEx]; exact hs⟩
    · have hne : e.name ≠ a.name := fun h => hNd.1 (h ▸ List.mem_map_of_mem hR)
      exact Or.inr ⟨fun h => hne h.1.symm, ih hR hNd.2⟩

private theorem tailCloseExtra_nodup (inst1Spec : Spec [i64, i64, i64] [i64]) :
    ((lkIndNestedTailCloseExtraSpecs inst1Spec).map (·.name)).Nodup := by
  have hEq : (lkIndNestedTailCloseExtraSpecs inst1Spec).map (·.name) =
      ["lk_dec", "lk_ngen_destroy", "lk_lctx_destroy", "lk_ind_objvec_destroy",
       "lk_ind_objvec_push_owned", "lk_ind_objvec_push_borrowed", "lk_list_cons",
       "lk_level_mk_param", "lk_level_lparams_to_levels", "lk_expr_instantiate1",
       "lk_nested_state_destroy"] := rfl
  rw [hEq]; decide

theorem lkIndNestedTailCloseEnv_sub (inst1Spec : Spec [i64, i64, i64] [i64]) (Γbase : Env) :
    EnvSub Γbase (lkIndNestedTailCloseEnv inst1Spec Γbase) :=
  fun _ _ _ _ _ _ _ h => Or.inl h

theorem lkIndNestedTailCloseEnv_has_dec (inst1Spec : Spec [i64, i64, i64] [i64]) (Γbase : Env) :
    (lkIndNestedTailCloseEnv inst1Spec Γbase).Has "lk_dec" sfDecGenSpec :=
  fun xs m Q X h => Or.inr (ofTable_has_L (e := ⟨"lk_dec", [i64, i64], [i32], sfDecGenSpec, false⟩)
    (by simp [lkIndNestedTailCloseExtraSpecs]) (tailCloseExtra_nodup inst1Spec) rfl xs m Q X h)

theorem lkIndNestedTailCloseEnv_has_ngenDestroy (inst1Spec : Spec [i64, i64, i64] [i64])
    (Γbase : Env) :
    (lkIndNestedTailCloseEnv inst1Spec Γbase).Has "lk_ngen_destroy" sfNgenDestroyGenSpec :=
  fun xs m Q X h => Or.inr (ofTable_has_L
    (e := ⟨"lk_ngen_destroy", [i64, i64], [], sfNgenDestroyGenSpec, false⟩)
    (by simp [lkIndNestedTailCloseExtraSpecs]) (tailCloseExtra_nodup inst1Spec) rfl xs m Q X h)

theorem lkIndNestedTailCloseEnv_has_lctxDestroy (inst1Spec : Spec [i64, i64, i64] [i64])
    (Γbase : Env) :
    (lkIndNestedTailCloseEnv inst1Spec Γbase).Has "lk_lctx_destroy" lkLctxDestroyGenSpec :=
  fun xs m Q X h => Or.inr (ofTable_has_L
    (e := ⟨"lk_lctx_destroy", [i64, i64], [], lkLctxDestroyGenSpec, false⟩)
    (by simp [lkIndNestedTailCloseExtraSpecs]) (tailCloseExtra_nodup inst1Spec) rfl xs m Q X h)

theorem lkIndNestedTailCloseEnv_has_objvecDestroy (inst1Spec : Spec [i64, i64, i64] [i64])
    (Γbase : Env) :
    (lkIndNestedTailCloseEnv inst1Spec Γbase).Has "lk_ind_objvec_destroy"
      lkIndObjVecDestroyGenSpec :=
  fun xs m Q X h => Or.inr (ofTable_has_L
    (e := ⟨"lk_ind_objvec_destroy", [i64, i64], [], lkIndObjVecDestroyGenSpec, false⟩)
    (by simp [lkIndNestedTailCloseExtraSpecs]) (tailCloseExtra_nodup inst1Spec) rfl xs m Q X h)

theorem lkIndNestedTailCloseEnv_has_pushOwned (inst1Spec : Spec [i64, i64, i64] [i64])
    (Γbase : Env) :
    (lkIndNestedTailCloseEnv inst1Spec Γbase).Has "lk_ind_objvec_push_owned"
      lkIndObjVecPushOwnedGenSpec :=
  fun xs m Q X h => Or.inr (ofTable_has_L
    (e := ⟨"lk_ind_objvec_push_owned", [i64, i64, i64], [i32], lkIndObjVecPushOwnedGenSpec, false⟩)
    (by simp [lkIndNestedTailCloseExtraSpecs]) (tailCloseExtra_nodup inst1Spec) rfl xs m Q X h)

theorem lkIndNestedTailCloseEnv_has_pushBorrowed (inst1Spec : Spec [i64, i64, i64] [i64])
    (Γbase : Env) :
    (lkIndNestedTailCloseEnv inst1Spec Γbase).Has "lk_ind_objvec_push_borrowed"
      lkIndObjVecPushBorrowedGenSpec :=
  fun xs m Q X h => Or.inr (ofTable_has_L
    (e := ⟨"lk_ind_objvec_push_borrowed", [i64, i64, i64], [i32],
      lkIndObjVecPushBorrowedGenSpec, false⟩)
    (by simp [lkIndNestedTailCloseExtraSpecs]) (tailCloseExtra_nodup inst1Spec) rfl xs m Q X h)

theorem lkIndNestedTailCloseEnv_has_listCons (inst1Spec : Spec [i64, i64, i64] [i64])
    (Γbase : Env) :
    (lkIndNestedTailCloseEnv inst1Spec Γbase).Has "lk_list_cons" lkListConsGenSpec :=
  fun xs m Q X h => Or.inr (ofTable_has_L
    (e := ⟨"lk_list_cons", [i64, i64, i64], [i64], lkListConsGenSpec, false⟩)
    (by simp [lkIndNestedTailCloseExtraSpecs]) (tailCloseExtra_nodup inst1Spec) rfl xs m Q X h)

theorem lkIndNestedTailCloseEnv_has_levelMkParam (inst1Spec : Spec [i64, i64, i64] [i64])
    (Γbase : Env) :
    (lkIndNestedTailCloseEnv inst1Spec Γbase).Has "lk_level_mk_param" lkLevelMkParamGenSpec :=
  fun xs m Q X h => Or.inr (ofTable_has_L
    (e := ⟨"lk_level_mk_param", [i64, i64], [i64], lkLevelMkParamGenSpec, false⟩)
    (by simp [lkIndNestedTailCloseExtraSpecs]) (tailCloseExtra_nodup inst1Spec) rfl xs m Q X h)

theorem lkIndNestedTailCloseEnv_has_lparamsToLevels (inst1Spec : Spec [i64, i64, i64] [i64])
    (Γbase : Env) :
    (lkIndNestedTailCloseEnv inst1Spec Γbase).Has "lk_level_lparams_to_levels"
      sfLevelLparamsToLevelsGenSpec :=
  fun xs m Q X h => Or.inr (ofTable_has_L
    (e := ⟨"lk_level_lparams_to_levels", [i64, i64], [i64], sfLevelLparamsToLevelsGenSpec, false⟩)
    (by simp [lkIndNestedTailCloseExtraSpecs]) (tailCloseExtra_nodup inst1Spec) rfl xs m Q X h)

theorem lkIndNestedTailCloseEnv_has_inst1 (inst1Spec : Spec [i64, i64, i64] [i64]) (Γbase : Env) :
    (lkIndNestedTailCloseEnv inst1Spec Γbase).Has "lk_expr_instantiate1" inst1Spec :=
  fun xs m Q X h => Or.inr (ofTable_has_L
    (e := ⟨"lk_expr_instantiate1", [i64, i64, i64], [i64], inst1Spec, false⟩)
    (by simp [lkIndNestedTailCloseExtraSpecs]) (tailCloseExtra_nodup inst1Spec) rfl xs m Q X h)

theorem lkIndNestedTailCloseEnv_has_stateDestroy (inst1Spec : Spec [i64, i64, i64] [i64])
    (Γbase : Env) :
    (lkIndNestedTailCloseEnv inst1Spec Γbase).Has "lk_nested_state_destroy"
      lkNestedStateDestroyGenSpec :=
  fun xs m Q X h => Or.inr (ofTable_has_L
    (e := ⟨"lk_nested_state_destroy", [i64, i32], [], lkNestedStateDestroyGenSpec, false⟩)
    (by simp [lkIndNestedTailCloseExtraSpecs]) (tailCloseExtra_nodup inst1Spec) rfl xs m Q X h)

/-- **Real C0 AST Soundness of ALL `9/9` Local Upgraded Nested-Tail Specs
(`lkIndNestedTailCloseExtra_sound`)**: verifies EVERY `sfDecGenSpec` /
`sfLevelLparamsToLevelsGenSpec` entry directly against its real compiled C0 AST body (`lk_dec`,
`lk_lctx_destroy`, `lk_ind_objvec_destroy`, `lk_ind_objvec_push_owned`,
`lk_ind_objvec_push_borrowed`, `lk_list_cons`, `lk_level_mk_param`, `lk_level_lparams_to_levels`,
`lk_nested_state_destroy`)! -/
theorem lkIndNestedTailCloseExtra_sound (inst1Spec : Spec [i64, i64, i64] [i64]) (Γ : Env)
    (hSub : EnvSub (Env.ofTable (lkIndNestedTailCloseExtraSpecs inst1Spec)) Γ)
    (hDrop : Γ.Has "lk_drop_children" sfDropChildrenGenSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hAllocCtor : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hEraseVec : Γ.Has "lk_env_erase_vec" lkEnvEraseVecSpec) :
    (∀ xs m Q X, sfDecGenSpec xs m Q X → Func.wp Γ lk_dec.body xs m Q X) ∧
    (∀ xs m Q X, lkLctxDestroyGenSpec xs m Q X → Func.wp Γ lk_lctx_destroy.body xs m Q X) ∧
    (∀ xs m Q X, lkIndObjVecDestroyGenSpec xs m Q X →
      Func.wp Γ lk_ind_objvec_destroy.body xs m Q X) ∧
    (∀ xs m Q X, lkIndObjVecPushOwnedGenSpec xs m Q X →
      Func.wp Γ lk_ind_objvec_push_owned.body xs m Q X) ∧
    (∀ xs m Q X, lkIndObjVecPushBorrowedGenSpec xs m Q X →
      Func.wp Γ lk_ind_objvec_push_borrowed.body xs m Q X) ∧
    (∀ xs m Q X, lkListConsGenSpec xs m Q X → Func.wp Γ lk_list_cons.body xs m Q X) ∧
    (∀ xs m Q X, lkLevelMkParamGenSpec xs m Q X → Func.wp Γ lk_level_mk_param.body xs m Q X) ∧
    (∀ xs m Q X, sfLevelLparamsToLevelsGenSpec xs m Q X →
      Func.wp Γ lk_level_lparams_to_levels.body xs m Q X) ∧
    (∀ xs m Q X, lkNestedStateDestroyGenSpec xs m Q X →
      Func.wp Γ lk_nested_state_destroy.body xs m Q X) := by
  have hNd := tailCloseExtra_nodup inst1Spec
  have hDec : Γ.Has "lk_dec" sfDecGenSpec := fun xs m Q X h => hSub _ _ _ _ _ _ _
    (ofTable_has_L (e := ⟨"lk_dec", [i64, i64], [i32], sfDecGenSpec, false⟩)
      (by simp [lkIndNestedTailCloseExtraSpecs]) hNd rfl xs m Q X h)
  have hNgen : Γ.Has "lk_ngen_destroy" sfNgenDestroyGenSpec := fun xs m Q X h => hSub _ _ _ _ _ _ _
    (ofTable_has_L (e := ⟨"lk_ngen_destroy", [i64, i64], [], sfNgenDestroyGenSpec, false⟩)
      (by simp [lkIndNestedTailCloseExtraSpecs]) hNd rfl xs m Q X h)
  have hLctx : Γ.Has "lk_lctx_destroy" lkLctxDestroyGenSpec := fun xs m Q X h => hSub _ _ _ _ _ _ _
    (ofTable_has_L (e := ⟨"lk_lctx_destroy", [i64, i64], [], lkLctxDestroyGenSpec, false⟩)
      (by simp [lkIndNestedTailCloseExtraSpecs]) hNd rfl xs m Q X h)
  have hOvD : Γ.Has "lk_ind_objvec_destroy" lkIndObjVecDestroyGenSpec := fun xs m Q X h =>
    hSub _ _ _ _ _ _ _
      (ofTable_has_L (e := ⟨"lk_ind_objvec_destroy", [i64, i64], [],
        lkIndObjVecDestroyGenSpec, false⟩)
        (by simp [lkIndNestedTailCloseExtraSpecs]) hNd rfl xs m Q X h)
  have hPushO : Γ.Has "lk_ind_objvec_push_owned" lkIndObjVecPushOwnedGenSpec := fun xs m Q X h =>
    hSub _ _ _ _ _ _ _
      (ofTable_has_L (e := ⟨"lk_ind_objvec_push_owned", [i64, i64, i64], [i32],
        lkIndObjVecPushOwnedGenSpec, false⟩)
        (by simp [lkIndNestedTailCloseExtraSpecs]) hNd rfl xs m Q X h)
  have hCons : Γ.Has "lk_list_cons" lkListConsGenSpec := fun xs m Q X h => hSub _ _ _ _ _ _ _
    (ofTable_has_L (e := ⟨"lk_list_cons", [i64, i64, i64], [i64], lkListConsGenSpec, false⟩)
      (by simp [lkIndNestedTailCloseExtraSpecs]) hNd rfl xs m Q X h)
  have hMkP : Γ.Has "lk_level_mk_param" lkLevelMkParamGenSpec := fun xs m Q X h =>
    hSub _ _ _ _ _ _ _
    (ofTable_has_L (e := ⟨"lk_level_mk_param", [i64, i64], [i64], lkLevelMkParamGenSpec, false⟩)
      (by simp [lkIndNestedTailCloseExtraSpecs]) hNd rfl xs m Q X h)
  exact ⟨lk_dec_gen_wp Γ hDrop hFree,
    lk_lctx_destroy_gen_wp Γ hDec,
    lk_ind_objvec_destroy_gen_wp Γ hDec hFree,
    lk_ind_objvec_push_owned_gen_wp Γ hDec hMalloc hRealloc,
    lk_ind_objvec_push_borrowed_gen_wp Γ hInc hPushO,
    lk_list_cons_gen_wp Γ hAllocCtor hDec hSet,
    lk_level_mk_param_gen_wp Γ hNH hMix hMkData hAllocCtor hDec hSet hSetU64,
    lk_level_lparams_to_levels_gen_wp Γ hMalloc hFree hInc hDec hGet hMkP hCons,
    lk_nested_state_destroy_gen_wp Γ hEraseVec hOvD hDec hLctx hNgen hFree⟩

end

#assert_std3 LkNameListReadAt
#assert_std3 lkNameListReadAt_of_sep
#assert_std3 sfLevelLparamsBuildChain
#assert_std3 sfLevelLparamsBuildChain_mono
#assert_std3 sfLevelLparamsToLevelsGenSpec
#assert_std3 sfLevelLparamsToLevelsGenSpec_mono
#assert_std3 lk_level_lparams_to_levels_gen_wp
#assert_std3 sfLevelLparamsToLevelsGen_nil_pres
#assert_std3 sfLevelLparamsToLevelsGen_singleton_scalar_ok
#assert_std3 lkIndNestedTailCloseExtraSpecs
#assert_std3 lkIndNestedTailCloseEnv
#assert_std3 lkIndNestedTailCloseEnv_sub
#assert_std3 lkIndNestedTailCloseEnv_has_dec
#assert_std3 lkIndNestedTailCloseEnv_has_ngenDestroy
#assert_std3 lkIndNestedTailCloseEnv_has_lctxDestroy
#assert_std3 lkIndNestedTailCloseEnv_has_objvecDestroy
#assert_std3 lkIndNestedTailCloseEnv_has_pushOwned
#assert_std3 lkIndNestedTailCloseEnv_has_pushBorrowed
#assert_std3 lkIndNestedTailCloseEnv_has_listCons
#assert_std3 lkIndNestedTailCloseEnv_has_levelMkParam
#assert_std3 lkIndNestedTailCloseEnv_has_lparamsToLevels
#assert_std3 lkIndNestedTailCloseEnv_has_inst1
#assert_std3 lkIndNestedTailCloseEnv_has_stateDestroy
#assert_std3 lkIndNestedTailCloseExtra_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndNestedTailCloseLevel
