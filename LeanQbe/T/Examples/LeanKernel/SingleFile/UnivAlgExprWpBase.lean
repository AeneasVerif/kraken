/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.Replace
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Exact-RC Algebraic Expr/Level Foundation (`SingleFile/UnivAlgExprWpBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) foundation for exact-`LkRcInv`
`LkTwoZoneExtInv` WPs compatible with `SF-D3`'s `SfUnifiedTcInvAt`:

1. **`LkAlgRcState M H R` & Exact RC Multiset Algebra**:
   - Unified heap + exact ST refcount invariant (`LkHeapWf`, `LkHeapNoDanglingH`, `LkHeapTcWf M`,
     `LkHeapMpzWf`, `LkHeapMpzBoundWf`, `LkObjCsSzWf`, `LkRcInv H R`, `rcSupp R ⊆ LkLiveObjAtH`),
     matching `SfUnifiedTcInvAt` field-for-field.
   - `rcAddList`, `lkRcAcc_alloc_steal3`, `lkRcAcc_alloc_steal4`, `lkRcInv_add_scalar`,
     `lkAlgRc_inc`, unconditional OOM-safe `lkAlgRc_dec`, `lkAlgRc_split_multiHeap`,
     `lkAlgRc_insert_fresh_steal{0,1,2,3,4}`, and bidirectional `SfUnifiedTcInvAt` bridges.
2. **Real Compiled `lkDecExtCoreSpec` Constructor WPs (`8` `Core` fns, `0` mocks)**:
   - `lk_expr_mk_bvar`, `lk_expr_mk_lam`, `lk_expr_mk_forall`, `lk_expr_mk_let`,
     `lk_expr_mk_mdata`, `lk_expr_mk_proj`, `lk_level_mk_max_raw`, `lk_level_mk_imax_raw`.
   (Pointer-sharing `Core/Replace` updaters live in `UnivAlgExprWpCache`.)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgExprWpBase leaked arch imports: {arch.toList}"

/-! ## 0. Private Address, BitVec, & `lkInDeg` Helpers -/

private theorem bv64_off0_ae (p : BitVec 64) :
    p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
  change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]

private theorem bv64_off1_ae (p : BitVec 64) :
    p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_off2_ae (p : BitVec 64) :
    p + 8#64 + ((2 : BitVec 32).setWidth 64 <<< 3) = p + 24#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_off3_ae (p : BitVec 64) :
    p + 8#64 + ((3 : BitVec 32).setWidth 64 <<< 3) = p + 32#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem ugt_max_join_ae {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {w : Nat} {a b : BitVec w} {J : Cont [.bits w]}
    (hJ : ∀ (v : BitVec w) (m' : Mem 64),
      v = (if b.toNat < a.toNat then a else b) ∧ m = m' → J (v, ()) m') :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .ugt (.bits w) .bool rfl) (.var a, .var b, ())) fun c =>
        .jnz (.var c.1) (.jump J (.var a, ())) (.jump J (.var b, ()))) m := by
  by_cases hgt : b.toNat < a.toNat
  · have hult : b.ult a = true := by unfold BitVec.ult; exact decide_eq_true hgt
    exact FC.Head.head_wp_cmp_ugt rfl rfl
      ⟨fun _ => FC.Head.head_wp_jump rfl rfl (hJ a m ⟨by rw [ite_eq_left hgt], rfl⟩),
       fun hf => absurd (hult.symm.trans hf) (by decide)⟩
  · have hult : b.ult a = false := by unfold BitVec.ult; exact decide_eq_false hgt
    exact FC.Head.head_wp_cmp_ugt rfl rfl
      ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
       fun _ => FC.Head.head_wp_jump rfl rfl (hJ b m ⟨by rw [ite_eq_right hgt], rfl⟩)⟩

private theorem ugt_pred_join_ae {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x : BitVec 64} {J : Cont [i64]}
    (hJ : ∀ (v : BitVec 64) (m' : Mem 64),
      v = (if 0 < x.toNat then x - 1#64 else 0#64) ∧ m = m' → J (v, ()) m') :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (.var x, .imm 0#64, ())) fun c =>
        .jnz (.var c.1)
          (.let_ (Op.mk (.sub i64) (.var x, .imm 1#64, ())) fun s => .jump J (.var s.1, ()))
          (.jump J (.imm 0#64, ()))) m := by
  by_cases hgt : 0 < x.toNat
  · have hult : (0#64 : BitVec 64).ult x = true := by unfold BitVec.ult; exact decide_eq_true hgt
    exact FC.Head.head_wp_cmp_ugt rfl rfl
      ⟨fun _ => FC.Head.head_wp_sub rfl rfl
          (FC.Head.head_wp_jump rfl rfl (hJ (x - 1#64) m ⟨by rw [ite_eq_left hgt], rfl⟩)),
       fun hf => absurd (hult.symm.trans hf) (by decide)⟩
  · have hult : (0#64 : BitVec 64).ult x = false := by unfold BitVec.ult; exact decide_eq_false hgt
    exact FC.Head.head_wp_cmp_ugt rfl rfl
      ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
       fun _ => FC.Head.head_wp_jump rfl rfl (hJ 0#64 m ⟨by rw [ite_eq_right hgt], rfl⟩)⟩

private theorem bv64_sc_ae (p : BitVec 64) (off : BitVec 32) :
    p + 8#64 + off.setWidth 64 = p + (8#64 + off.setWidth 64) :=
  BitVec.add_assoc p 8#64 (off.setWidth 64)

private theorem bv64_depth_lt_256_ae (d : BitVec 64) : lkDataApproxDepth d < 256 := by
  unfold lkDataApproxDepth
  rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 255 from rfl]
  have := Nat.and_le_right (n := (d >>> (32 : Nat)).toNat) (m := 255); omega

private theorem bv64_depth_sw32_toNat_ae (d : BitVec 64) :
    (((d >>> (32 : BitVec 64)) &&& 255#64).setWidth 32).toNat = lkDataApproxDepth d := by
  unfold lkDataApproxDepth
  have hle := bv64_depth_lt_256_ae d; unfold lkDataApproxDepth at hle
  change (((d >>> (32 : Nat)) &&& 255#64).setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_pred_toNat_ae (x : BitVec 64) :
    (if 0 < x.toNat then x - 1#64 else 0#64).toNat = x.toNat - 1 := by
  by_cases hx : 0 < x.toNat
  · rw [ite_eq_left hx, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ x.toNat; omega)]
    rfl
  · rw [ite_eq_right hx]; change 0 = x.toNat - 1; omega

private theorem bv64_max_toNat_ae (x y : BitVec 64) :
    (if y.toNat < x.toNat then x else y).toNat = Nat.max x.toNat y.toNat := by
  simp only [Nat.max_def]; by_cases h : y.toNat < x.toNat
  · rw [ite_eq_left h]; split <;> omega
  · rw [ite_eq_right h]; split <;> omega

private theorem bv32_max_toNat_ae (x y : BitVec 32) :
    (if y.toNat < x.toNat then x else y).toNat = Nat.max x.toNat y.toNat := by
  simp only [Nat.max_def]; by_cases h : y.toNat < x.toNat
  · rw [ite_eq_left h]; split <;> omega
  · rw [ite_eq_right h]; split <;> omega

private theorem bv64_shift40_lt_ae (d : BitVec 64) : (d >>> (40 : Nat)).toNat < 2 ^ 24 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := d.isLt; omega

private theorem bv64_max_shift40_ae (ud vd : BitVec 64) :
    let du := ud >>> (40 : BitVec 64)
    let dv := vd >>> (40 : BitVec 64)
    let md := if du.toNat > dv.toNat then du else dv
    (md + 1#64).toNat = Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1 := by
  dsimp only; have hu := bv64_shift40_lt_ae ud; have hv := bv64_shift40_lt_ae vd
  unfold lkLvlDataDepth Nat.max
  change ((if (ud >>> (40 : Nat)).toNat > (vd >>> (40 : Nat)).toNat
      then ud >>> (40 : Nat) else vd >>> (40 : Nat)) + 1#64).toNat = _
  by_cases h : (ud >>> (40 : Nat)).toNat > (vd >>> (40 : Nat)).toNat
  · simp only [h, ↓reduceIte]; rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [h, ↓reduceIte]; rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_bit_and1_eq_ae (d : BitVec 64) (k : Nat) :
    ((((d >>> k) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) = (((d >>> k) &&& 1#64) == 1#64) := by
  have hlt : ((d >>> k) &&& 1#64).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]; omega
  by_cases h1 : ((d >>> k) &&& 1#64) = 1#64
  · rw [h1]; decide
  · have h0 : ((d >>> k) &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      have hne1 : ((d >>> k) &&& 1#64).toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
      have hz : (0#64 : BitVec 64).toNat = 0 := rfl; omega
    rw [h0]; decide

private theorem bv64_or_bit_and1_ae (u v : BitVec 64) (k : Nat) (hk : k < 64) :
    (((((u ||| v) >>> k) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) =
    ((((u >>> k) &&& 1#64) == 1#64) || (((v >>> k) &&& 1#64) == 1#64)) := by
  rw [bv64_bit_and1_eq_ae (u ||| v) k]
  have bit1 : ∀ x : BitVec 64, (((x >>> k) &&& 1#64) == 1#64) = x.getLsbD k := by
    intro x; by_cases hb : x.getLsbD k = true
    · have h1 : ((x >>> k) &&& 1#64) = 1#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        cases i with
        | zero => simp [hk, hb]
        | succ _ => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      rw [h1, hb]; rfl
    · have hbf : x.getLsbD k = false := Bool.eq_false_iff.mpr hb
      have h0 : ((x >>> k) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        cases i with
        | zero =>
          rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.add_zero, hbf, Bool.false_and]
          rfl
        | succ _ => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      rw [h0, hbf]; rfl
  rw [bit1 (u ||| v), bit1 u, bit1 v, BitVec.getLsbD_or]

private theorem lkInDeg_congr_ae {H1 H2 : LkHeapMap} :
    ∀ (addrs : List (BitVec 64)) (q : BitVec 64),
      (∀ p ∈ addrs, ∀ o1, H1 p = some o1 → ∃ o2, H2 p = some o2 ∧ o2.pay = o1.pay) →
      (∀ p ∈ addrs, H1 p = none → H2 p = none) →
      lkInDeg H1 addrs q = lkInDeg H2 addrs q
  | [], _, _, _ => rfl
  | p :: ps, q, hs, hn => by
    dsimp only [lkInDeg]
    rw [lkInDeg_congr_ae ps q (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (fun x hx => hn x (List.mem_cons_of_mem _ hx))]
    cases h1 : H1 p with
    | none => rw [hn p List.mem_cons_self h1]
    | some o1 =>
      obtain ⟨o2, h2, hp⟩ := hs p List.mem_cons_self o1 h1; rw [h2]; dsimp only; rw [hp]

private theorem lkInDeg_insert_fresh_ae {H : LkHeapMap} {r : BitVec 64} {eo : LkHeapObj}
    {addrs : List (BitVec 64)} (hr : r ∉ addrs) (q : BitVec 64) :
    lkInDeg (H.insert r eo) (r :: addrs) q = eo.pay.children.count q + lkInDeg H addrs q := by
  dsimp only [lkInDeg]; simp only [LkHeapMap.insert, ↓reduceIte]; congr 1
  refine lkInDeg_congr_ae addrs q (fun p hp o1 h1 => ?_) (fun p hp h1 => ?_)
  · have hne : p ≠ r := fun h => hr (h ▸ hp)
    simp only [LkHeapMap.insert, hne, ↓reduceIte] at h1; exact ⟨o1, h1, rfl⟩
  · have hne : p ≠ r := fun h => hr (h ▸ hp)
    simp only [LkHeapMap.insert, hne, ↓reduceIte] at h1; exact h1

private theorem lkInDeg_zero_of_fresh_ae {H : LkHeapMap} {addrs : List (BitVec 64)} {r : BitVec 64}
    (hnd : LkHeapNoDanglingH H) (hr0 : r ≠ 0#64) (hrns : isTaggedScalar r = false)
    (hfresh : H r = none) : lkInDeg H addrs r = 0 := by
  induction addrs with
  | nil => rfl
  | cons a tl ih =>
    simp only [lkInDeg]; cases ha : H a with
    | none => simp [ih]
    | some oa =>
      have hc0 : oa.pay.children.count r = 0 := List.count_eq_zero.mpr fun hmem => by
        rcases hnd a oa ha r hmem with h0 | hsc | ⟨_, hHr⟩
        · exact hr0 h0
        · rw [hrns] at hsc; exact Bool.noConfusion hsc
        · rw [hfresh] at hHr; cases hHr
      simp [hc0, ih]

private theorem lkHeapSub_liveExpr_back_ae {H H' : LkHeapMap}
    (hsub : ∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
      o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
      o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap) :
    ∀ {p e}, LiveExprIn H' p e → LiveExprIn H p e := by
  have hleBack : H' ⊆_heap H := fun p o' _ hp =>
    let ⟨o0, ho0, hp1, ht1, ho1, hcs1, _⟩ := hsub p o' hp
    ⟨o0, ho0, hp1.symm, ht1.symm, ho1.symm, hcs1.symm⟩
  exact fun _ _ he => liveExprIn_mono hleBack he

private theorem lkHeap_incAtN_preserve_ae {M : Nat} {H : LkHeapMap} (x : BitVec 64)
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H) (htc : LkHeapTcWf M H)
    (hmpz : LkHeapMpzWf H) (hmpzB : LkHeapMpzBoundWf H)
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o) :
    LkHeapWf (H.incAtN x 1) ∧ LkHeapNoDanglingH (H.incAtN x 1) ∧
    LkHeapTcWf M (H.incAtN x 1) ∧ LkHeapMpzWf (H.incAtN x 1) ∧
    LkHeapMpzBoundWf (H.incAtN x 1) ∧
    (∀ p o, (H.incAtN x 1) p = some o → LkObjCsSzWf o) := by
  have hle := lkHeapLe_of_incAtN H x 1
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN x 1) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
      let ⟨o', ho', _⟩ := hle q o trivial ho; Or.inr (Or.inr ⟨o', ho'⟩)
  have hsub : ∀ p o, (H.incAtN x 1) p = some o → ∃ o0, H p = some o0 ∧ o.pay = o0.pay := by
    intro p o hp; unfold LkHeapMap.incAtN at hp
    cases hx : H x with
    | none => rw [hx] at hp; exact ⟨o, hp, rfl⟩
    | some ox =>
      rw [hx] at hp; by_cases hpx : p = x
      · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        exact ⟨ox, hx, rfl⟩
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact ⟨o, hp, rfl⟩
  exact ⟨fun p o hp => let ⟨o0, ho0, _⟩ := hsub p o hp; hwf p o0 ho0,
    fun p o hp c hc => let ⟨o0, ho0, hpe⟩ := hsub p o hp; hup c (hnd p o0 ho0 c (hpe ▸ hc)),
    lkHeapTcWf_incAtN htc x 1,
    fun p o a s d ls c hp hpay => let ⟨o0, ho0, hpe⟩ := hsub p o hp
      hmpz p o0 a s d ls c ho0 (hpe ▸ hpay),
    fun p o a s d ls c hp hpay => let ⟨o0, ho0, hpe⟩ := hsub p o hp
      hmpzB p o0 a s d ls c ho0 (hpe ▸ hpay),
    lkObjCsSzWf_incAtN hcs x 1⟩

private theorem lkHeap_decSharedAt_preserve_ae {M : Nat} {H : LkHeapMap} (x : BitVec 64)
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H) (htc : LkHeapTcWf M H)
    (hmpz : LkHeapMpzWf H) (hmpzB : LkHeapMpzBoundWf H)
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o) :
    LkHeapWf (H.decSharedAt x) ∧ LkHeapNoDanglingH (H.decSharedAt x) ∧
    LkHeapTcWf M (H.decSharedAt x) ∧ LkHeapMpzWf (H.decSharedAt x) ∧
    LkHeapMpzBoundWf (H.decSharedAt x) ∧
    (∀ p o, (H.decSharedAt x) p = some o → LkObjCsSzWf o) := by
  have hle := lkHeapLe_of_decSharedAt H x
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.decSharedAt x) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
      let ⟨o', ho', _⟩ := hle q o trivial ho; Or.inr (Or.inr ⟨o', ho'⟩)
  have hsub : ∀ p o, (H.decSharedAt x) p = some o → ∃ o0, H p = some o0 ∧ o.pay = o0.pay := by
    intro p o hp; unfold LkHeapMap.decSharedAt at hp
    cases hx : H x with
    | none => rw [hx] at hp; exact ⟨o, hp, rfl⟩
    | some ox =>
      rw [hx] at hp; by_cases hpx : p = x
      · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        exact ⟨ox, hx, rfl⟩
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp; exact ⟨o, hp, rfl⟩
  exact ⟨fun p o hp => let ⟨o0, ho0, _⟩ := hsub p o hp; hwf p o0 ho0,
    fun p o hp c hc => let ⟨o0, ho0, hpe⟩ := hsub p o hp; hup c (hnd p o0 ho0 c (hpe ▸ hc)),
    lkHeapTcWf_decSharedAt htc x,
    fun p o a s d ls c hp hpay => let ⟨o0, ho0, hpe⟩ := hsub p o hp
      hmpz p o0 a s d ls c ho0 (hpe ▸ hpay),
    fun p o a s d ls c hp hpay => let ⟨o0, ho0, hpe⟩ := hsub p o hp
      hmpzB p o0 a s d ls c ho0 (hpe ▸ hpay),
    lkObjCsSzWf_decSharedAt hcs x⟩

private theorem lkExprBinderInfoSpec_mono_ae {e : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : lkExprBinderInfoSpec (e, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprBinderInfoSpec (e, ()) m Q2 X2 := by
  rcases h with ⟨hns, hdr, R, hbr⟩; refine ⟨hns, hdr, R, ?_⟩
  by_cases hbi : hdr.tag = 6#8 ∨ hdr.tag = 7#8
  · rw [ite_eq_left hbi] at hbr ⊢; rcases hbr with ⟨bi, hm, hQ⟩; exact ⟨bi, hm, himp _ _ hQ⟩
  · rw [ite_eq_right hbi] at hbr ⊢; exact ⟨hbr.1, himp _ _ hbr.2⟩

private theorem lkExprLetNondepSpec_mono_ae {e : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : lkExprLetNondepSpec (e, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprLetNondepSpec (e, ()) m Q2 X2 := by
  rcases h with ⟨hns, hdr, R, hbr⟩; refine ⟨hns, hdr, R, ?_⟩
  by_cases h8 : hdr.tag = 8#8
  · rw [ite_eq_left h8] at hbr ⊢; rcases hbr with ⟨nd, hm, hQ⟩; exact ⟨nd, hm, himp _ _ hQ⟩
  · rw [ite_eq_right h8] at hbr ⊢; exact ⟨hbr.1, himp _ _ hbr.2⟩

public section

/-! ## 1. `LkAlgRcState` & Exact RC Multiset Algebra -/

/-- Exact heap + ST refcount invariant matching `SfUnifiedTcInvAt` field-for-field. -/
@[expose] def LkAlgRcState (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) : Prop :=
  LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkHeapTcWf M H ∧
  LkHeapMpzWf H ∧ LkHeapMpzBoundWf H ∧
  (∀ p o, H p = some o → LkObjCsSzWf o) ∧
  LkRcInv H R ∧
  (∀ p, rcSupp R p → LkLiveObjAtH H p)

/-- Add a list of owned pointer references onto an RC multiset `R`. -/
@[expose] def rcAddList (R : BitVec 64 → Nat) : List (BitVec 64) → BitVec 64 → Nat
  | [] => R
  | x :: xs => rcAdd1 (rcAddList R xs) x

theorem rcAddList_nil (R : BitVec 64 → Nat) : rcAddList R [] = R := rfl

theorem rcAddList_cons (R : BitVec 64 → Nat) (x : BitVec 64) (xs : List (BitVec 64)) :
    rcAddList R (x :: xs) = rcAdd1 (rcAddList R xs) x := rfl

theorem rcAddList_eval (R : BitVec 64 → Nat) (xs : List (BitVec 64)) (p : BitVec 64) :
    rcAddList R xs p = R p + xs.count p := by
  induction xs with
  | nil => simp [rcAddList]
  | cons a tl ih =>
    simp only [rcAddList, rcAdd1, ih, List.count_cons, beq_iff_eq]
    by_cases hpa : p = a
    · subst hpa; simp; omega
    · have hne : a ≠ p := Ne.symm hpa; simp [hpa, hne]

theorem rcAddList_append (R : BitVec 64 → Nat) (xs ys : List (BitVec 64)) :
    rcAddList R (xs ++ ys) = rcAddList (rcAddList R ys) xs := by
  funext p; simp only [rcAddList_eval, List.count_append]; omega

theorem rcAddList_ge_base (R : BitVec 64 → Nat) (xs : List (BitVec 64)) (p : BitVec 64) :
    R p ≤ rcAddList R xs p := by
  rw [rcAddList_eval]; exact Nat.le_add_right _ _

/-- Adding a null or tagged-scalar pointer to `R` leaves `LkRcInv H R` unchanged. -/
theorem lkRcInv_add_scalar {H : LkHeapMap} {R : BitVec 64 → Nat} {x : BitVec 64}
    (hwf : LkHeapWf H) (hsc : x = 0#64 ∨ isTaggedScalar x = true) (h : LkRcInv H R) :
    LkRcInv H (rcAdd1 R x) := by
  obtain ⟨addrs, hacc⟩ := h
  refine ⟨addrs, hacc.1, hacc.2.1, fun p o hp => ?_⟩
  have hne : p ≠ x := fun heq => by
    subst heq; rcases hsc with rfl | hs
    · exact (hwf 0#64 o hp).1 rfl
    · rw [(hwf p o hp).2] at hs; cases hs
  unfold rcAdd1; rw [ite_eq_right hne, Nat.add_zero]; exact hacc.2.2 p o hp

/-- Removing a null or tagged-scalar pointer from `rcAdd1 R x` leaves `LkRcInv H R` unchanged. -/
theorem lkRcInv_sub_scalar {H : LkHeapMap} {R : BitVec 64 → Nat} {x : BitVec 64}
    (h : LkRcInv H (rcAdd1 R x)) : LkRcInv H R :=
  lkRcInv_weaken_R (rc_le_add1 R x) h

/-- Exact `LkAlgRcState` monotonicity in `M1 ≤ M2`. -/
theorem lkAlgRcState_mono_M {M1 M2 : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    (hle : M1 ≤ M2) (h : LkAlgRcState M1 H R) : LkAlgRcState M2 H R :=
  ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2.1, fun p e he =>
      let ⟨h1, h2⟩ := h.2.2.1.2.2 p e he; ⟨Nat.le_trans h1 hle, h2⟩⟩,
   h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Exact `LkAlgRcState` weakening in `R1 ≤ R2`. -/
theorem lkAlgRcState_weaken_R {M : Nat} {H : LkHeapMap} {R1 R2 : BitVec 64 → Nat}
    (hle : ∀ p, R1 p ≤ R2 p) (h : LkAlgRcState M H R2) : LkAlgRcState M H R1 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
   lkRcInv_weaken_R hle h.2.2.2.2.2.2.1,
   fun p hp => h.2.2.2.2.2.2.2 p (Nat.lt_of_lt_of_le hp (hle p))⟩

/-- Pinned heap relation: `H0 ⊆_heap H` AND every sticky-frozen object in `H0` remains sticky in
`H`. Preserved across `lk_inc`, fresh allocations, and `lk_dec` of caller-extra refs! -/
@[expose] def LkHeapPin (H0 H : LkHeapMap) : Prop :=
  H0 ⊆_heap H ∧
  ∀ p o0 o, H0 p = some o0 → H p = some o → o0.hdr.rc = lkRcStuckSt → o.hdr.rc = lkRcStuckSt

/-- Exact-RC pinned root witness for `H0`: every live non-sticky object in `H0` has positive
`inDeg(H0) + R_pin0`, so no `lk_dec` of extra refs (`R ≥ R_pin0`) can ever free any object of
`H0` (including sticky or unowned/slack-RC objects!). -/
@[expose] def LkPinBase (H0 : LkHeapMap) (R_pin0 : BitVec 64 → Nat) : Prop :=
  ∃ addrs0, LkRcAcc H0 addrs0 R_pin0 ∧
    ∀ p o0, H0 p = some o0 → o0.hdr.rc = lkRcStuckSt ∨ 0 < lkInDeg H0 addrs0 p + R_pin0 p

theorem lkHeapPin_refl (H : LkHeapMap) : LkHeapPin H H :=
  ⟨LkHeapLe.refl H, fun _ _ _ h1 h2 hs => (Option.some.inj (h1.symm.trans h2)) ▸ hs⟩

theorem lkHeapPin_trans {H0 H1 H2 : LkHeapMap} (h01 : LkHeapPin H0 H1) (h12 : LkHeapPin H1 H2) :
    LkHeapPin H0 H2 :=
  ⟨h01.1.trans h12.1, fun p o0 o2 h0 h2 hs =>
    let ⟨o1, h1, _⟩ := h01.1 p o0 trivial h0
    h12.2 p o1 o2 h1 h2 (h01.2 p o0 o1 h0 h1 hs)⟩

theorem lkHeapPin_empty (H : LkHeapMap) : LkHeapPin LkHeapMap.empty H :=
  ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩

theorem lkPinBase_empty : LkPinBase LkHeapMap.empty (fun _ => 0) :=
  ⟨[], ⟨List.nodup_nil, fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩,
    (fun _ _ h => by cases h)⟩, (fun _ _ h => by cases h)⟩

theorem lkHeapPin_incAtN {H0 H : LkHeapMap} (x : BitVec 64) (h : LkHeapPin H0 H) :
    LkHeapPin H0 (H.incAtN x 1) := by
  refine ⟨h.1.trans (lkHeapLe_of_incAtN H x 1), fun p o0 o' h0 ho' hs => ?_⟩
  obtain ⟨o, ho, _⟩ := h.1 p o0 trivial h0
  have hso := h.2 p o0 o h0 ho hs
  unfold LkHeapMap.incAtN at ho'; cases hx : H x with
  | none => rw [hx] at ho'; exact (Option.some.inj (ho.symm.trans ho')) ▸ hso
  | some ox =>
    rw [hx] at ho'; by_cases hpx : p = x
    · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'
      have heq : ox = o := Option.some.inj (hx.symm.trans ho)
      subst ho'; subst heq; dsimp only; unfold lkIncRcN; rw [hso]
      simp only [show ¬(1 = 0 ∨ lkRcStuckSt = 0#32) by decide,
        show ¬(lkRcStuckSt.toNat < 2 ^ 31) by decide,
        show lkRcStuckSt.toNat ≤ lkRcSticky.toNat by decide, ↓reduceIte]; exact hso
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at ho'
      exact (Option.some.inj (ho.symm.trans ho')) ▸ hso

theorem lkHeapPin_insert_fresh {H0 H : LkHeapMap} {p : BitVec 64} {eo : LkHeapObj}
    (h : LkHeapPin H0 H) (hfr : H p = none) : LkHeapPin H0 (H.insert p eo) := by
  refine ⟨h.1.trans (lkHeapLe_of_alloc hfr), fun q o0 o' h0 hq' hs => ?_⟩
  obtain ⟨o, ho, _⟩ := h.1 q o0 trivial h0
  have hne : q ≠ p := fun heq => by rw [heq, hfr] at ho; cases ho
  simp only [LkHeapMap.insert, hne, ↓reduceIte] at hq'
  exact h.2 q o0 o' h0 hq' hs

theorem lkHeapPin_decSharedAt {H0 H : LkHeapMap} (x : BitVec 64) (h : LkHeapPin H0 H) :
    LkHeapPin H0 (H.decSharedAt x) := by
  refine ⟨h.1.trans (lkHeapLe_of_decSharedAt H x), fun p o0 o' h0 ho' hs => ?_⟩
  obtain ⟨o, ho, _⟩ := h.1 p o0 trivial h0
  have hso := h.2 p o0 o h0 ho hs
  unfold LkHeapMap.decSharedAt at ho'; cases hx : H x with
  | none => rw [hx] at ho'; exact (Option.some.inj (ho.symm.trans ho')) ▸ hso
  | some ox =>
    rw [hx] at ho'; by_cases hpx : p = x
    · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'
      have heq : ox = o := Option.some.inj (hx.symm.trans ho)
      subst ho'; subst heq; dsimp only; unfold lkDecRc1; rw [hso]
      simp only [show ¬(1 < lkRcStuckSt.toNat ∧ lkRcStuckSt.toNat < 2 ^ 31) by decide,
        show ¬(lkRcStickyDrop.toNat < lkRcStuckSt.toNat ∧ lkRcStuckSt.toNat < 0xFFFFFFFF) by decide,
        ↓reduceIte]; exact hso
    · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at ho'
      exact (Option.some.inj (ho.symm.trans ho')) ▸ hso

/-- Augment `R0` with per-object RC slack so EVERY live non-sticky object in `H0` has positive
`inDeg(H0) + R_pin0` (`LkPinBase H0 R_pin0`), while preserving `LkAlgRcState M H0 R_pin0`! -/
theorem lkPinBase_of_algRc {M : Nat} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    (hSt : LkAlgRcState M H0 R0) :
    ∃ R_pin0 : BitVec 64 → Nat,
      (∀ p, R0 p ≤ R_pin0 p) ∧ LkPinBase H0 R_pin0 ∧
      LkAlgRcState M H0 R_pin0 ∧ LkHeapPin H0 H0 := by
  rcases hSt with ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, ⟨addrs0, hacc0⟩, hRlive⟩
  let R_pin0 : BitVec 64 → Nat := fun p =>
    R0 p + match H0 p with
      | none => 0
      | some o0 => if o0.hdr.rc = lkRcStuckSt then 0
                   else o0.hdr.rc.toNat - (lkInDeg H0 addrs0 p + R0 p)
  have haccPin : LkRcAcc H0 addrs0 R_pin0 := ⟨hacc0.1, hacc0.2.1, fun p o0 h0 => by
    rcases hacc0.2.2 p o0 h0 with hsk | ⟨hb, hpos, hub⟩
    · exact Or.inl hsk
    · right; dsimp only [R_pin0]; rw [h0]; dsimp only
      rw [ite_eq_right (fun h => by rw [h] at hub; revert hub; decide)]; omega⟩
  have hposPin : ∀ p o0, H0 p = some o0 →
      o0.hdr.rc = lkRcStuckSt ∨ 0 < lkInDeg H0 addrs0 p + R_pin0 p := fun p o0 h0 => by
    rcases hacc0.2.2 p o0 h0 with hsk | ⟨hb, hpos, hub⟩
    · exact Or.inl hsk
    · right; dsimp only [R_pin0]; rw [h0]; dsimp only
      rw [ite_eq_right (fun h => by rw [h] at hub; revert hub; decide)]; omega
  have hRlivePin : ∀ p, rcSupp R_pin0 p → LkLiveObjAtH H0 p := fun p hp => by
    unfold rcSupp at hp; dsimp only [R_pin0] at hp
    cases h0 : H0 p with
    | none => rw [h0, Nat.add_zero] at hp; exact hRlive p hp
    | some o0 => exact Or.inr (Or.inr ⟨o0, h0⟩)
  exact ⟨R_pin0, fun p => Nat.le_add_right _ _, ⟨addrs0, haccPin, hposPin⟩,
    ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, ⟨addrs0, haccPin⟩, hRlivePin⟩, lkHeapPin_refl H0⟩

/-- Exact `LkAlgRcState` scalar addition `R → rcAdd1 R x` for null / tagged scalars. -/
theorem lkAlgRcState_add_scalar {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat} {x : BitVec 64}
    (hsc : x = 0#64 ∨ isTaggedScalar x = true) (h : LkAlgRcState M H R) :
    LkAlgRcState M H (rcAdd1 R x) := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    lkRcInv_add_scalar h.1 hsc h.2.2.2.2.2.2.1, fun p hp => ?_⟩
  unfold rcSupp rcAdd1 at hp; by_cases hpx : p = x
  · subst hpx; exact hsc.elim Or.inl (Or.inr ∘ Or.inl)
  · rw [ite_eq_right hpx, Nat.add_zero] at hp; exact h.2.2.2.2.2.2.2 p hp

/-- General exact `k`-child stealing allocation under `LkRcAcc`: steals caller's refs on `cs`
(`rcAddList R cs`) into fresh `rc = 1` object `eo` at `r` (`eo.pay.children = cs`), yielding
`rcAdd1 R r`! Covers 0, 1, 2, 3, and 4-child stealing constructors uniformly. -/
theorem lkRcAcc_alloc_steal_list {H : LkHeapMap} {addrs : List (BitVec 64)} {R : BitVec 64 → Nat}
    {cs : List (BitVec 64)} {r : BitVec 64} {eo : LkHeapObj}
    (h : LkRcAcc H addrs (rcAddList R cs)) (hnd : LkHeapNoDanglingH H)
    (hRlive : ∀ p, rcSupp R p → LkLiveObjAtH H p)
    (hr0 : r ≠ 0#64) (hrns : isTaggedScalar r = false) (hfresh : H r = none)
    (hrc1 : eo.hdr.rc = 1#32) (hch : eo.pay.children = cs) (hNe : ∀ c ∈ cs, c ≠ r) :
    LkRcAcc (H.insert r eo) (r :: addrs) (rcAdd1 R r) := by
  have hrNotMem : r ∉ addrs := fun hm => by
    obtain ⟨o, ho⟩ := (h.2.1 r).mpr hm; rw [hfresh] at ho; cases ho
  have hRr0 : R r = 0 := by
    by_cases hz : R r = 0
    · exact hz
    · exfalso; rcases hRlive r (Nat.pos_of_ne_zero hz) with h0 | hsc | ⟨_, hHr⟩
      · exact hr0 h0
      · rw [hrns] at hsc; exact Bool.noConfusion hsc
      · rw [hfresh] at hHr; cases hHr
  have hindR0 : lkInDeg H addrs r = 0 := lkInDeg_zero_of_fresh_ae hnd hr0 hrns hfresh
  refine ⟨List.nodup_cons.mpr ⟨hrNotMem, h.1⟩, fun p => ?_, fun p o hp => ?_⟩
  · by_cases hpr : p = r
    · subst hpr; simp [LkHeapMap.insert]
    · simp only [LkHeapMap.insert, hpr, ↓reduceIte, List.mem_cons, false_or]; exact h.2.1 p
  · rw [lkInDeg_insert_fresh_ae hrNotMem p, hch]
    by_cases hpr : p = r
    · subst hpr; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
      right; rw [hrc1, hindR0]; unfold rcAdd1
      have hc0 : cs.count p = 0 := List.count_eq_zero.mpr fun hm => hNe p hm rfl
      rw [hc0, ite_eq_left rfl, hRr0]; decide
    · simp only [LkHeapMap.insert, hpr, ↓reduceIte] at hp
      rcases h.2.2 p o hp with hsk | ⟨hb, hpos, hub⟩
      · exact Or.inl hsk
      · right; rw [rcAddList_eval] at hb; unfold rcAdd1; rw [ite_eq_right hpr, Nat.add_zero]; omega

/-- Exact 3-child stealing allocation (`lk_expr_mk_{lam,forall,proj}`) under `LkRcAcc`. -/
theorem lkRcAcc_alloc_steal3 {H : LkHeapMap} {addrs : List (BitVec 64)} {R : BitVec 64 → Nat}
    {a b c r : BitVec 64} {eo : LkHeapObj}
    (h : LkRcAcc H addrs (rcAdd1 (rcAdd1 (rcAdd1 R a) b) c)) (hnd : LkHeapNoDanglingH H)
    (hRlive : ∀ p, rcSupp R p → LkLiveObjAtH H p)
    (hr0 : r ≠ 0#64) (hrns : isTaggedScalar r = false) (hfresh : H r = none)
    (hrc1 : eo.hdr.rc = 1#32) (hch : eo.pay.children = [a, b, c])
    (haNe : a ≠ r) (hbNe : b ≠ r) (hcNe : c ≠ r) :
    LkRcAcc (H.insert r eo) (r :: addrs) (rcAdd1 R r) := by
  have hR : rcAdd1 (rcAdd1 (rcAdd1 R a) b) c = rcAddList R [a, b, c] := by
    funext p; simp only [rcAddList, rcAdd1]; omega
  exact lkRcAcc_alloc_steal_list (hR ▸ h) hnd hRlive hr0 hrns hfresh hrc1 hch fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption

/-- Exact 4-child stealing allocation (`lk_expr_mk_let`) under `LkRcAcc`. -/
theorem lkRcAcc_alloc_steal4 {H : LkHeapMap} {addrs : List (BitVec 64)} {R : BitVec 64 → Nat}
    {a b c d r : BitVec 64} {eo : LkHeapObj}
    (h : LkRcAcc H addrs (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R a) b) c) d)) (hnd : LkHeapNoDanglingH H)
    (hRlive : ∀ p, rcSupp R p → LkLiveObjAtH H p)
    (hr0 : r ≠ 0#64) (hrns : isTaggedScalar r = false) (hfresh : H r = none)
    (hrc1 : eo.hdr.rc = 1#32) (hch : eo.pay.children = [a, b, c, d])
    (haNe : a ≠ r) (hbNe : b ≠ r) (hcNe : c ≠ r) (hdNe : d ≠ r) :
    LkRcAcc (H.insert r eo) (r :: addrs) (rcAdd1 R r) := by
  have hR : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R a) b) c) d = rcAddList R [a, b, c, d] := by
    funext p; simp only [rcAddList, rcAdd1]; omega
  exact lkRcAcc_alloc_steal_list (hR ▸ h) hnd hRlive hr0 hrns hfresh hrc1 hch fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption

/-- Exact `lk_inc` step on `LkAlgRcState M H R` + `LkTwoZoneExtInv`. -/
theorem lkAlgRc_inc {M : Nat} {rt o : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hSt : LkAlgRcState M H R) (ho : LkLiveObjAtH H o)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ m', H ⊆_heap H.incAtN o 1 → LkAlgRcState M (H.incAtN o 1) (rcAdd1 R o) →
      (LkTwoZoneExtInv rt (H.incAtN o 1) LkPersistMap.empty ext ⋆ F) m' → Q () m') :
    lkIncSpec (o, ()) m Q X := by
  rcases hSt with ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, hrc, hRlive⟩
  have hle := lkHeapLe_of_incAtN H o 1
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN o 1) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hPres := lkHeap_incAtN_preserve_ae o hwf hnd htc hmpz hmpzB hcs
  have hRlive' : ∀ p, rcSupp (rcAdd1 R o) p → LkLiveObjAtH (H.incAtN o 1) p := fun p hp => by
    unfold rcSupp rcAdd1 at hp; by_cases hpo : p = o
    · subst hpo; exact hup p ho
    · rw [ite_eq_right hpo, Nat.add_zero] at hp; exact hup p (hRlive p hp)
  exact lkTwoZoneExt_inc_step hm ho fun m' hm' =>
    hQ m' hle ⟨hPres.1, hPres.2.1, hPres.2.2.1, hPres.2.2.2.1, hPres.2.2.2.2.1, hPres.2.2.2.2.2,
      lkRcInv_inc hrc o, hRlive'⟩ hm'

end

private theorem lkInDeg_perm_ae {H : LkHeapMap} {xs ys : List (BitVec 64)}
    (hperm : xs.Perm ys) (q : BitVec 64) : lkInDeg H xs q = lkInDeg H ys q := by
  induction hperm with
  | nil => rfl
  | cons _ _ ih => simp only [lkInDeg, ih]
  | swap _ _ _ => simp only [lkInDeg]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem lkInDeg_erase_eq_ae {H : LkHeapMap} {o : BitVec 64} {eo : LkHeapObj}
    (ho : H o = some eo) (q : BitVec 64) {addrs : List (BitVec 64)}
    (hnd : addrs.Nodup) (hmem : o ∈ addrs) :
    lkInDeg H addrs q = eo.pay.children.count q + lkInDeg (H.erase o) (addrs.erase o) q := by
  rw [lkInDeg_perm_ae (List.perm_cons_erase hmem), lkInDeg, ho]; dsimp only; congr 1
  refine lkInDeg_congr_ae (addrs.erase o) q (fun p hp o1 h1 => ?_) (fun p hp h1 => ?_)
  · have hne : p ≠ o := fun h => (List.Nodup.not_mem_erase hnd) (h ▸ hp)
    exact ⟨o1, by simp [LkHeapMap.erase, hne, h1], rfl⟩
  · have hne : p ≠ o := fun h => (List.Nodup.not_mem_erase hnd) (h ▸ hp)
    simp [LkHeapMap.erase, hne, h1]

private theorem lkInDeg_le_of_heapLe_ae {H0 H : LkHeapMap} (hle : H0 ⊆_heap H) (c : BitVec 64) :
    ∀ {xs ys : List (BitVec 64)}, xs.Nodup → (∀ x ∈ xs, ∃ o0, H0 x = some o0) →
      (∀ x ∈ xs, x ∈ ys) → lkInDeg H0 xs c ≤ lkInDeg H ys c
  | [], _, _, _, _ => Nat.zero_le _
  | a :: tl, ys, hnd, hdom, hsub => by
    obtain ⟨o0, ho0⟩ := hdom a List.mem_cons_self
    obtain ⟨o, ho, hpay, _⟩ := hle a o0 trivial ho0
    have haMem : a ∈ ys := hsub a List.mem_cons_self
    have hndC := List.nodup_cons.mp hnd
    rw [lkInDeg_perm_ae (List.perm_cons_erase haMem) c]
    simp only [lkInDeg, ho0, ho, hpay]
    have htl := lkInDeg_le_of_heapLe_ae hle c hndC.2
      (fun x hx => hdom x (List.mem_cons_of_mem _ hx))
      (fun x hx => by
        have hne : x ≠ a := fun h => hndC.1 (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx)))
    omega

private theorem lkHeapPin_erase_none_ae {H0 H : LkHeapMap} {addrs : List (BitVec 64)}
    {R_pin0 R_cur : BitVec 64 → Nat} {c : BitVec 64} {ec : LkHeapObj}
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H)
    (hacc : LkRcAcc H addrs R_cur) (hHc : H c = some ec)
    (hlast : lkRcIsLastRef ec.hdr.rc = true) (hRgt : R_pin0 c < R_cur c) : H0 c = none := by
  cases h0 : H0 c with
  | none => rfl
  | some o0 =>
    exfalso; obtain ⟨addrs0, hacc0, hpos0⟩ := hPinBase
    rcases hpos0 c o0 h0 with hsk0 | hpos
    · have hsk := hPin.2 c o0 ec h0 hHc hsk0; rw [hsk] at hlast; exact absurd hlast (by decide)
    · rcases hacc.2.2 c ec hHc with hsk | ⟨hb, _, hub⟩
      · rw [hsk] at hlast; exact absurd hlast (by decide)
      · have hdeg := lkInDeg_le_of_heapLe_ae hPin.1 c hacc0.1 (fun x hx => (hacc0.2.1 x).mpr hx)
          (fun x hx => let ⟨ox, hox⟩ := (hacc0.2.1 x).mpr hx
            let ⟨ox', hox', _⟩ := hPin.1 x ox trivial hox; (hacc.2.1 x).mp ⟨ox', hox'⟩)
        unfold lkRcIsLastRef at hlast; simp only [Bool.or_eq_true, beq_iff_eq] at hlast
        rcases hlast with h1 | hmt
        · rw [h1] at hb; change _ ≤ 1 at hb; omega
        · rw [hmt] at hub; exact absurd hub (by decide)

private theorem lkHeapPin_erase_of_none_ae {H0 H : LkHeapMap} {c : BitVec 64}
    (hPin : LkHeapPin H0 H) (hnone : H0 c = none) : LkHeapPin H0 (H.erase c) := by
  refine ⟨fun p o0 _ h0 => ?_, fun p o0 o' h0 ho' hs => ?_⟩
  · have hne : p ≠ c := fun h => by rw [h, hnone] at h0; cases h0
    obtain ⟨o, ho, hr⟩ := hPin.1 p o0 trivial h0
    exact ⟨o, by simp [LkHeapMap.erase, hne, ho], hr⟩
  · have hne : p ≠ c := fun h => by rw [h, hnone] at h0; cases h0
    simp only [LkHeapMap.erase, hne, ↓reduceIte] at ho'
    exact hPin.2 p o0 o' h0 ho' hs

private def lkQChildCnt_ae (Hq : LkHeapMap) : List (BitVec 64) → BitVec 64 → Nat
  | [], _ => 0
  | q :: qs, p =>
    (match Hq q with | some o => o.pay.children.count p | none => 0) + lkQChildCnt_ae Hq qs p

private theorem lkQChildCnt_congr_ae {Hq1 Hq2 : LkHeapMap} :
    ∀ (Q : List (BitVec 64)) (p : BitVec 64),
      (∀ q ∈ Q, Hq1 q = Hq2 q) → lkQChildCnt_ae Hq1 Q p = lkQChildCnt_ae Hq2 Q p
  | [], _, _ => rfl
  | q :: qs, p, heq => by
    dsimp only [lkQChildCnt_ae]
    rw [heq q List.mem_cons_self,
      lkQChildCnt_congr_ae qs p fun x hx => heq x (List.mem_cons_of_mem _ hx)]

private theorem lkQChildCnt_append_ae (Hq : LkHeapMap) :
    ∀ (Q1 Q2 : List (BitVec 64)) (p : BitVec 64),
      lkQChildCnt_ae Hq (Q1 ++ Q2) p = lkQChildCnt_ae Hq Q1 p + lkQChildCnt_ae Hq Q2 p
  | [], _, _ => by simp [lkQChildCnt_ae]
  | _ :: qs, Q2, p => by
    simp only [List.cons_append, lkQChildCnt_ae, lkQChildCnt_append_ae Hq qs]; omega

private def PinDropInv_ae (H0 : LkHeapMap) (R : BitVec 64 → Nat) (H Hq : LkHeapMap)
    (addrs Q rem : List (BitVec 64)) : Prop :=
  LkHeapPin H0 H ∧ Q.Nodup ∧ (∀ q, (∃ o, Hq q = some o) ↔ q ∈ Q) ∧
  (∀ p, H p = none ∨ Hq p = none) ∧
  LkRcAcc H addrs (fun p => R p + rem.count p + lkQChildCnt_ae Hq Q p)

private theorem pinDropInv_child_ae {H0 H Hq : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {addrs Q cs : List (BitVec 64)} {c : BitVec 64}
    {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hPinBase : LkPinBase H0 R_pin0) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hinv : PinDropInv_ae H0 R H Hq addrs Q (c :: cs))
    (hstep : LkDecChildOomPost H Hq LkPersistMap.empty Q c P) :
    LkDecChildOomPost H Hq LkPersistMap.empty Q c fun H1 Q1 Hq1 =>
      P H1 Q1 Hq1 ∧ ∃ addrs1, PinDropInv_ae H0 R H1 Hq1 addrs1 Q1 cs := by
  obtain ⟨hPin, hqnd, hdomQ, hdisj, hacc⟩ := hinv
  unfold LkDecChildOomPost at hstep ⊢
  by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hskip] at hstep ⊢
    exact ⟨hstep, addrs, hPin, hqnd, hdomQ, hdisj,
      lkRcAcc_weaken_R (fun p => by simp only [List.count_cons]; split <;> omega) hacc⟩
  · rw [ite_eq_right hskip] at hstep ⊢; dsimp only [LkPersistMap.empty] at hstep ⊢
    cases hHc : H c with
    | none => rw [hHc] at hstep; exact False.elim hstep
    | some ec =>
      rw [hHc] at hstep; dsimp only at hstep ⊢
      by_cases hlast : lkRcIsLastRef ec.hdr.rc = true
      · rw [ite_eq_left hlast] at hstep ⊢; rcases hstep with ⟨hp1, hp2⟩; constructor
        · refine ⟨hp1, addrs.erase c, ?_, ?_, ?_, ?_, ?_⟩
          · have hRgt : R_pin0 c < R c + (c :: cs).count c + lkQChildCnt_ae Hq Q c := by
              have := hRge c; simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]; omega
            exact lkHeapPin_erase_of_none_ae hPin
              (lkHeapPin_erase_none_ae hPinBase hPin hacc hHc hlast hRgt)
          · have hcNotQ : c ∉ Q := fun hm =>
              let ⟨oq, hoq⟩ := (hdomQ c).mpr hm
              (hdisj c).elim (fun hn => by rw [hHc] at hn; cases hn)
                (fun hn => by rw [hoq] at hn; cases hn)
            rw [List.nodup_append]; exact ⟨hqnd, List.Pairwise.cons (fun _ h => by cases h) .nil,
              fun x hx y hy heq => by simp at hy; subst hy; subst heq; exact hcNotQ hx⟩
          · intro q; by_cases hqc : q = c
            · subst hqc; simp [LkHeapMap.insert]
            · simp only [LkHeapMap.insert, hqc, ↓reduceIte, List.mem_append, List.mem_singleton,
                or_false]; exact hdomQ q
          · intro p; by_cases hpc : p = c
            · subst hpc; exact Or.inl (by simp [LkHeapMap.erase])
            · simp only [LkHeapMap.erase, LkHeapMap.insert, hpc, ↓reduceIte]; exact hdisj p
          · have hcMem : c ∈ addrs := (hacc.2.1 c).mp ⟨ec, hHc⟩
            have hcNotQ : c ∉ Q := fun hm =>
              let ⟨oq, hoq⟩ := (hdomQ c).mpr hm
              (hdisj c).elim (fun hn => by rw [hHc] at hn; cases hn)
                (fun hn => by rw [hoq] at hn; cases hn)
            refine ⟨List.Nodup.erase c hacc.1, fun p => ?_, fun p o ho => ?_⟩
            · by_cases hpc : p = c
              · subst hpc; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
                  fun hm => absurd hm (List.Nodup.not_mem_erase hacc.1)⟩
              · simp only [LkHeapMap.erase, hpc, ↓reduceIte, List.mem_erase_of_ne hpc]
                exact hacc.2.1 p
            · have hpc : p ≠ c := fun h => by subst h; simp [LkHeapMap.erase] at ho
              simp only [LkHeapMap.erase, hpc, ↓reduceIte] at ho
              have hindEq := lkInDeg_erase_eq_ae hHc p hacc.1 hcMem
              have hqEq : lkQChildCnt_ae (Hq.insert c ec) (Q ++ [c]) p =
                  lkQChildCnt_ae Hq Q p + ec.pay.children.count p := by
                rw [lkQChildCnt_append_ae]
                have h1 := lkQChildCnt_congr_ae (Hq1 := Hq.insert c ec) (Hq2 := Hq) Q p
                  fun q hq => by simp [LkHeapMap.insert, show q ≠ c from fun h => hcNotQ (h ▸ hq)]
                rw [h1]; dsimp only [lkQChildCnt_ae]; simp [LkHeapMap.insert]
              rcases hacc.2.2 p o ho with hsk | ⟨hb, hpos, hub⟩
              · exact Or.inl hsk
              · right; dsimp only at hb ⊢; rw [hqEq]
                have hcntC : (c :: cs).count p = cs.count p := by
                  rw [List.count_cons, beq_false_of_ne (Ne.symm hpc)]; simp
                rw [hcntC] at hb; omega
        · let ecF : LkHeapObj := { ec with hdr := { ec.hdr with rc := lkRcStuckSt } }
          let H1 : LkHeapMap := H.insert c ecF
          have hdomF : ∀ p, (∃ x, H1 p = some x) ↔ (∃ x, H p = some x) := fun p => by
            by_cases hpc : p = c
            · subst hpc; simp [H1, LkHeapMap.insert, hHc]
            · simp [H1, LkHeapMap.insert, hpc]
          have hdegF : ∀ p, lkInDeg H1 addrs p = lkInDeg H addrs p := fun p =>
            lkInDeg_congr_ae addrs p
              (fun q _ o1 h1 => by
                by_cases hqc : q = c
                · subst hqc; simp only [H1, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1
                  subst h1; exact ⟨ec, hHc, rfl⟩
                · simp only [H1, LkHeapMap.insert, hqc, ↓reduceIte] at h1; exact ⟨o1, h1, rfl⟩)
              (fun q _ h1 => by
                by_cases hqc : q = c
                · subst hqc; simp [H1, LkHeapMap.insert] at h1
                · simp only [H1, LkHeapMap.insert, hqc, ↓reduceIte] at h1; exact h1)
          refine ⟨hp2, addrs, ⟨fun p o0 _ h0 => ?_, fun p o0 o' h0 ho' hs => ?_⟩, hqnd, hdomQ,
            fun p => (hdisj p).imp (fun hn => by
              cases h1 : H1 p with
              | none => exact h1
              | some x => obtain ⟨y, hy⟩ := (hdomF p).mp ⟨x, h1⟩; rw [hn] at hy; cases hy) id,
            ⟨hacc.1, fun p => (hdomF p).trans (hacc.2.1 p), fun p o ho => ?_⟩⟩
          · obtain ⟨o, ho, hr⟩ := hPin.1 p o0 trivial h0
            by_cases hpc : p = c
            · subst hpc; have heq : ec = o := Option.some.inj (hHc.symm.trans ho)
              subst heq; exact ⟨ecF, by simp [LkHeapMap.insert]; rfl, hr⟩
            · exact ⟨o, by simp [LkHeapMap.insert, hpc, ho], hr⟩
          · by_cases hpc : p = c
            · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'
              subst ho'; rfl
            · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at ho'; exact hPin.2 p o0 o' h0 ho' hs
          · by_cases hpc : p = c
            · subst hpc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho
              subst ho; exact Or.inl rfl
            · simp only [LkHeapMap.insert, hpc, ↓reduceIte] at ho; rw [hdegF p]
              have hcntC : (c :: cs).count p = cs.count p := by
                rw [List.count_cons, beq_false_of_ne (Ne.symm hpc)]; simp
              rcases hacc.2.2 p o ho with hsk | ⟨hb, hpos, hub⟩
              · exact Or.inl hsk
              · right; dsimp only at hb ⊢; rw [hcntC] at hb; exact ⟨hb, hpos, hub⟩
      · have hnf : lkRcIsLastRef ec.hdr.rc = false := Bool.eq_false_iff.mpr hlast
        rw [ite_eq_right hlast] at hstep ⊢
        have hdecAcc := lkRcAcc_dec_shared
          (R := fun p => R p + cs.count p + lkQChildCnt_ae Hq Q p)
          (by have hEq : rcAdd1 (fun p => R p + cs.count p + lkQChildCnt_ae Hq Q p) c =
                  (fun p => R p + (c :: cs).count p + lkQChildCnt_ae Hq Q p) := by
                funext p; unfold rcAdd1; rw [List.count_cons]; by_cases hpc : p = c
                · subst hpc; simp; omega
                · rw [beq_false_of_ne (Ne.symm hpc), ite_eq_right hpc]; simp
              rwa [hEq]) hHc hnf
        refine ⟨hstep, addrs, lkHeapPin_decSharedAt c hPin, hqnd, hdomQ, fun p =>
          (hdisj p).imp (fun hn => by
            cases hd : (H.decSharedAt c) p with
            | none => rfl
            | some x => obtain ⟨y, hy⟩ := (hacc.2.1 p).mpr ((hdecAcc.2.1 p).mp ⟨x, hd⟩)
                        rw [hn] at hy; cases hy) id, hdecAcc⟩

private theorem pinDropInv_children_ae {H0 : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    (hPinBase : LkPinBase H0 R_pin0) (hRge : ∀ q, R_pin0 q ≤ R q) :
    ∀ {cs : List (BitVec 64)} {H Hq : LkHeapMap} {addrs Q : List (BitVec 64)}
      {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      PinDropInv_ae H0 R H Hq addrs Q cs →
      LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs P →
      LkDecChildrenOomPost LkPersistMap.empty H Q Hq cs fun H1 Q1 Hq1 =>
        P H1 Q1 Hq1 ∧ ∃ addrs1, PinDropInv_ae H0 R H1 Hq1 addrs1 Q1 []
  | [], _, _, addrs, _, _, hinv, hstep => ⟨hstep, addrs, hinv⟩
  | _ :: _, _, _, _, _, _, hinv, hstep =>
    lkDecChildOomPost_mono (pinDropInv_child_ae hPinBase hRge hinv hstep) fun _ _ _ ⟨hp, _, hi⟩ =>
      pinDropInv_children_ae hPinBase hRge hi hp

private theorem lkWorklistDropOomSafe_conj_pin_ae {H0 : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {PostH : LkHeapMap → Prop} (hPinBase : LkPinBase H0 R_pin0) (hRge : ∀ q, R_pin0 q ≤ R q) :
    ∀ {k : Nat} {cur : BitVec 64} {oc : LkHeapObj} {H Hq : LkHeapMap} {addrs Q : List (BitVec 64)},
      PinDropInv_ae H0 R H Hq addrs Q oc.pay.children →
      LkWorklistDropOomSafe LkPersistMap.empty PostH k cur oc H Q Hq →
      LkWorklistDropOomSafe LkPersistMap.empty (fun H' => PostH H' ∧ LkHeapPin H0 H')
        k cur oc H Q Hq
  | 0, _, _, _, _, _, _, hinv, hdrop =>
    lkDecChildrenOomPost_mono (pinDropInv_children_ae hPinBase hRge hinv hdrop)
      fun _ _ _ ⟨⟨hq, hhq, hP⟩, _, hinv1⟩ => ⟨hq, hhq, hP, hinv1.1⟩
  | _ + 1, _, _, _, _, _, _, hinv, hdrop =>
    lkDecChildrenOomPost_mono (pinDropInv_children_ae hPinBase hRge hinv hdrop)
      fun H1 Q1 Hq1 ⟨hbr, addrs1, hinv1⟩ => by
      rcases hbr with ⟨hq, hhq, hP⟩ | ⟨Q1', nxt, onxt, hQ1eq, hqnxt, hnext⟩
      · exact Or.inl ⟨hq, hhq, hP, hinv1.1⟩
      · refine Or.inr ⟨Q1', nxt, onxt, hQ1eq, hqnxt, ?_⟩
        obtain ⟨hPin1, hqnd1, hdomQ1, hdisj1, hacc1⟩ := hinv1
        subst hQ1eq
        have hqndSplit : Q1'.Nodup ∧ nxt ∉ Q1' := by
          rw [List.nodup_append] at hqnd1
          exact ⟨hqnd1.1, fun hm => hqnd1.2.2 nxt hm nxt List.mem_cons_self rfl⟩
        have hqPopEq : ∀ p, lkQChildCnt_ae Hq1 (Q1' ++ [nxt]) p =
            onxt.pay.children.count p + lkQChildCnt_ae (Hq1.erase nxt) Q1' p := fun p => by
          rw [lkQChildCnt_append_ae]
          have h1 := lkQChildCnt_congr_ae (Hq1 := Hq1) (Hq2 := Hq1.erase nxt) Q1' p fun q hq => by
            simp [LkHeapMap.erase, show q ≠ nxt from fun h => hqndSplit.2 (h ▸ hq)]
          rw [h1]; dsimp only [lkQChildCnt_ae]; rw [hqnxt]; dsimp only; omega
        have hinvNext : PinDropInv_ae H0 R H1 (Hq1.erase nxt) addrs1 Q1' onxt.pay.children := by
          refine ⟨hPin1, hqndSplit.1, fun q => ?_, fun p => ?_,
            ⟨hacc1.1, hacc1.2.1, fun p o ho => ?_⟩⟩
          · by_cases hqn : q = nxt
            · subst hqn; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
                fun hm => absurd hm hqndSplit.2⟩
            · simp only [LkHeapMap.erase, hqn, ↓reduceIte]
              have h0 := hdomQ1 q
              simp only [List.mem_append, List.mem_singleton, hqn, or_false] at h0; exact h0
          · by_cases hpn : p = nxt
            · subst hpn; exact Or.inr (by simp [LkHeapMap.erase])
            · simp only [LkHeapMap.erase, hpn, ↓reduceIte]; exact hdisj1 p
          · rcases hacc1.2.2 p o ho with hsk | ⟨hb, hpos, hub⟩
            · exact Or.inl hsk
            · right; simp only [List.count_nil, Nat.add_zero] at hb; rw [hqPopEq p] at hb
              dsimp only at hb ⊢; omega
        exact lkWorklistDropOomSafe_conj_pin_ae hPinBase hRge hinvNext hnext

public section

/-- Pinned unconditional OOM-safe `lk_dec` step on `LkAlgRcState M H (rcAdd1 R o)` +
`LkTwoZoneExtInv`: preserves BOTH `LkHeapPin H0 H'` (hence `H0 ⊆_heap H'` unconditionally!) AND
`LkHeapLeOn (HeapReach H (rcSupp R)) H H'` whenever `R_pin0 ≤ R`! -/
theorem lkAlgRc_dec_pin {M : Nat} {rt o : BitVec 64} {H0 H : LkHeapMap}
    {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgRcState M H (rcAdd1 R o))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, o, ()) m Q X := by
  rcases hSt with ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, hrc, hRlive⟩
  have hR0live : ∀ p, rcSupp R p → LkLiveObjAtH H p := fun p hp =>
    hRlive p (rcSupp_sub_add1 R o p hp)
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · have hnf : LkDecNonFreeAt H o := hskip.elim Or.inl (Or.inr ∘ Or.inl)
    have hEq : H.decSharedAt o = H := by
      unfold LkHeapMap.decSharedAt; cases ho : H o with
      | none => rfl
      | some eo =>
        rcases hskip with rfl | hsc
        · exact False.elim ((hwf 0#64 eo ho).1 rfl)
        · rw [(hwf o eo ho).2] at hsc; cases hsc
    refine lkTwoZoneExt_dec_nonfree_step hFr hm hnf fun m' hm' => ?_
    rw [hEq] at hm'
    exact hQ 0#32 H m' hPin (LkHeapLeOn.refl _ H)
      ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, lkRcInv_weaken_R (rc_le_add1 R o) hrc, hR0live⟩ hm'
  · have hoLive : LkLiveObjAtH H o := hRlive o (rcAdd1_self_pos R o)
    obtain ⟨eo, heo⟩ : ∃ eo, H o = some eo := by
      rcases hoLive with rfl | hsc | h
      · exact absurd (Or.inl rfl) hskip
      · exact absurd (Or.inr hsc) hskip
      · exact h
    obtain ⟨addrs, hacc⟩ := hrc
    by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
    · have hdrop0 := lkRcAcc_drop_oom_safe hwf hnd hacc heo hlast
      have hoNone0 : H0 o = none := lkHeapPin_erase_none_ae hPinBase hPin hacc heo hlast
        (by have := hRge o; unfold rcAdd1; rw [ite_eq_left rfl]; omega)
      have hoMem : o ∈ addrs := (hacc.2.1 o).mp ⟨eo, heo⟩
      have hpinInv0 : PinDropInv_ae H0 R (H.erase o) LkHeapMap.empty (addrs.erase o) []
          eo.pay.children := by
        refine ⟨lkHeapPin_erase_of_none_ae hPin hoNone0, List.nodup_nil,
          fun q => ⟨(fun ⟨_, h⟩ => by cases h), (fun hm => by cases hm)⟩, fun _ => Or.inr rfl,
          ⟨List.Nodup.erase o hacc.1, fun p => ?_, fun p op hp => ?_⟩⟩
        · by_cases hpo : p = o
          · subst hpo; exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
              fun hm => absurd hm (List.Nodup.not_mem_erase hacc.1)⟩
          · simp only [LkHeapMap.erase, hpo, ↓reduceIte, List.mem_erase_of_ne hpo]; exact hacc.2.1 p
        · have hpo : p ≠ o := fun h => by subst h; simp [LkHeapMap.erase] at hp
          simp only [LkHeapMap.erase, hpo, ↓reduceIte] at hp
          have hindEq := lkInDeg_erase_eq_ae heo p hacc.1 hoMem
          rcases hacc.2.2 p op hp with hsk | ⟨hb, hpos, hub⟩
          · exact Or.inl hsk
          · right; unfold rcAdd1 at hb; rw [ite_eq_right hpo, Nat.add_zero] at hb
            dsimp only [lkQChildCnt_ae]; omega
      have hdrop := lkWorklistDropOomSafe_conj_pin_ae hPinBase hRge hpinInv0 hdrop0
      refine lkTwoZoneExt_dec_free_step hFr hm heo hlast hdrop fun H' m' ⟨hPost, hPin'⟩ hm' => ?_
      obtain ⟨hwf', hnd', hrc', hsub', hleR⟩ := hPost
      have hRlive' : ∀ p, rcSupp R p → LkLiveObjAtH H' p := fun p hp =>
        (hR0live p hp).elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hleR p oq (TwoZoneReach.root hp) hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      have htc' : LkHeapTcWf M H' :=
        ⟨fun p o' a s d ls c hp' hpay =>
            let ⟨o0, ho0, hpe, _⟩ := hsub' p o' hp'; htc.1 p o0 a s d ls c ho0 (hpe ▸ hpay),
         hnd', fun p e he => htc.2.2 p e (lkHeapSub_liveExpr_back_ae hsub' he)⟩
      have hmpz' : LkHeapMpzWf H' := fun p o' a s d ls c hp' hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hsub' p o' hp'; hmpz p o0 a s d ls c ho0 (hpe ▸ hpay)
      have hmpzB' : LkHeapMpzBoundWf H' := fun p o' a s d ls c hp' hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hsub' p o' hp'; hmpzB p o0 a s d ls c ho0 (hpe ▸ hpay)
      have hcs' : ∀ p o', H' p = some o' → LkObjCsSzWf o' := fun p o' hp' objs sc hpay => by
        obtain ⟨o0, ho0, hpe, _, _, hcse, hcape⟩ := hsub' p o' hp'
        rw [hcse, hcape]; exact hcs p o0 ho0 objs sc (hpe ▸ hpay)
      exact hQ 1#32 H' m' hPin' hleR ⟨hwf', hnd', htc', hmpz', hmpzB', hcs', hrc', hRlive'⟩ hm'
    · have hnf : lkRcIsLastRef eo.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      have hle := lkHeapLe_of_decSharedAt H o
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.decSharedAt o) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      have hPres := lkHeap_decSharedAt_preserve_ae o hwf hnd htc hmpz hmpzB hcs
      refine lkTwoZoneExt_dec_nonfree_step hFr hm (Or.inr (Or.inr ⟨eo, heo, hnf⟩)) fun m' hm' => ?_
      exact hQ 0#32 (H.decSharedAt o) m' (lkHeapPin_decSharedAt o hPin) hle.to_on
        ⟨hPres.1, hPres.2.1, hPres.2.2.1, hPres.2.2.2.1, hPres.2.2.2.2.1, hPres.2.2.2.2.2,
          ⟨addrs, lkRcAcc_dec_shared hacc heo hnf⟩, fun q hq => hup q (hR0live q hq)⟩ hm'

/-- Unconditional OOM-safe `lk_dec` step on `LkAlgRcState M H (rcAdd1 R o)` + `LkTwoZoneExtInv`
via `lkDecExtCoreSpec` (`0` `LkDecDropSafe`, `0` `delCap`!). -/
theorem lkAlgRc_dec {M : Nat} {rt o : BitVec 64} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hSt : LkAlgRcState M H (rcAdd1 R o))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgRcState M H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, o, ()) m Q X :=
  lkAlgRc_dec_pin hFr lkPinBase_empty (lkHeapPin_empty H) (fun _ => Nat.zero_le _) hSt hm
    fun r H' m' _ hle hSt' hm' => hQ r H' m' hle hSt' hm'

/-- Split `MultiHeapInv rt regs live ⋆ Eq mR` out of `LkTwoZoneExtInv rt H .empty ext ⋆ F` for
read-only `MultiHeap`-allocating Core specs (`lk_level_is_never_zero`, `lk_level_eq`,
`lk_level_subsumes`), with exact repack across any `SameRegionsGeom regs regs'` step. -/
theorem lkAlgRc_split_multiHeap {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (addrs : List (BitVec 64))
      (mR : Mem 64) (F0 : Mem 64 → Prop),
      addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
      (∀ p o, H p = some o → o.pay.Wf o.hdr o.cap) ∧
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkHeapObjsMem H addrs ⋆ F0) mR ∧
      (∀ regs' m', (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m') := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  let F0 : Mem 64 → Prop :=
    lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW; dsimp only [F0]; fperm hmW :
    (MultiHeapInv rt w.regs w.live ⋆ (lkHeapObjsMem H w.addrs ⋆ F0)) m)
  refine ⟨w.regs, w.live, w.addrs, mR, F0, w.nd, w.domH,
    fun p o hp => (w.objWf p o (Or.inl hp)).2.2.2.2.2.1,
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR, fun regs' m' hm' => ?_⟩
  have h2 := sep_mono_r (fun _ hx => hx ▸ hmR) hm'
  let w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0 := { w with regs := regs' }
  have hcore := lkZoneCore_pack w' (F := LkPersistMem LkPersistMap.empty ⋆ F)
    (by dsimp only [LkZoneCoreData.mem, w', F0] at h2 ⊢; fperm h2)
  exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩

/-- Generic fresh non-mpz ctor insertion into `LkAlgRcState M H (rcAddList R cs)` stealing `cs`
into fresh `rc = 1` object `eo` at `p`, returning `LkAlgRcState M (H.insert p eo) (rcAdd1 R p)`. -/
theorem lkAlgRc_insert_fresh_steal {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {cs : List (BitVec 64)} {p : BitVec 64} {eo : LkHeapObj}
    (hSt : LkAlgRcState M H (rcAddList R cs))
    (hp0 : p ≠ 0#64) (hns : isTaggedScalar p = false) (hfresh : H p = none)
    (hrc1 : eo.hdr.rc = 1#32) (hch : eo.pay.children = cs)
    (hnm : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c) (hcsEo : LkObjCsSzWf eo)
    (hchLive : ∀ c ∈ cs, LkLiveObjAtH H c)
    (hMdAtP : ∀ e, LiveExprIn (H.insert p eo) p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e) :
    H ⊆_heap H.insert p eo ∧ LkAlgRcState M (H.insert p eo) (rcAdd1 R p) := by
  rcases hSt with ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, ⟨addrs, hacc⟩, hRlive⟩
  have hle := lkHeapLe_of_alloc (obj := eo) hfresh
  have hR0live : ∀ q, rcSupp R q → LkLiveObjAtH H q := fun q hq =>
    hRlive q (Nat.lt_of_lt_of_le hq (rcAddList_ge_base R cs q))
  have hNe : ∀ c ∈ cs, c ≠ p := fun c hc =>
    lkLiveObjAt_ne_of_fresh hfresh hp0 hns (hchLive c hc)
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  refine ⟨hle,
    (fun q o hq => by
      by_cases hqp : q = p
      · subst hqp; exact ⟨hp0, hns⟩
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q o hq),
    (fun q o hq c hc => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        rw [hch] at hc; exact hup c (hchLive c hc)
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hup c (hnd q o hq c hc)),
    lkHeapTcWf_of_fresh_insert htc hfresh hp0 hns hnm (fun c hc => hchLive c (hch ▸ hc)) hMdAtP,
    (fun q o a s d ls c hq hpay => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact absurd hpay (hnm a s d ls c)
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hmpz q o a s d ls c hq hpay),
    (fun q o a s d ls c hq hpay => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact absurd hpay (hnm a s d ls c)
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hmpzB q o a s d ls c hq hpay),
    (fun q o hq => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact hcsEo
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hcs q o hq),
    ⟨p :: addrs, lkRcAcc_alloc_steal_list hacc hnd hR0live hp0 hns hfresh hrc1 hch hNe⟩,
    fun q hq => by
      unfold rcSupp rcAdd1 at hq; by_cases hqp : q = p
      · subst hqp; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
      · rw [ite_eq_right hqp, Nat.add_zero] at hq; exact hup q (hR0live q hq)⟩

/-- Extract `LkAlgRcState` and `LkTwoZoneExtInv` directly from `SfUnifiedTcInvAt`, with clean
repack across both monotonic (`H ⊆_heap H'`) and drop (`LkHeapLeOn (HeapReach H (rcSupp R_tot))`)
transitions! -/
theorem sfUnifiedTcInvAt_unpack_algRc {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R A F Δ lps k m}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m) :
    ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat) (Frest : Mem 64 → Prop),
      let R_loc : BitVec 64 → Nat := fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p
      let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
      let ext : AllocMap := allocMapUnion cs.bufLive A
      LkExtFramed ext Frest ∧
      LkAlgRcState cfg.base.M H R_tot ∧
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty ext ⋆ Frest) m ∧
      (∀ (R' : BitVec 64 → Nat) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (fun p => R_loc p + cfg.R_env p))) H H' →
        LkAlgRcState cfg.base.M H' (fun p => R_loc p + rcFull cfg.R_env R' p) →
        (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty ext ⋆ Frest) m' →
        SfUnifiedTcInvAt cfg Ψ fvSt H' (R', A, F) Δ lps k m') := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  let R_loc : BitVec 64 → Nat := fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  refine ⟨dyn, cs, R_pin, Frest, sfu_extFramed hFr hcs,
    ⟨hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive⟩, by dsimp only [Frest]; fperm hmem,
    fun R' H' m' hleLoc ⟨hwf', hnd', htc', hmpz', hmpzB', hcs0', hrc', hRlive'⟩ hm' => ?_⟩
  have hRlocLive : ∀ q, rcSupp (fun p => R_loc p + cfg.R_env p) q → LkLiveObjAtH H q := fun q hq =>
    hRlive q (by
      unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; unfold rcFull; omega)
  have hleCs : LkHeapLeOn (HeapReach H (rcSupp (fun q => sfTcCachesMapRc cs q + R_pin q))) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega) hleLoc
  have hcs' := sfUnifiedCachesWf_mono_on hndH
    (fun q hq => hRlocLive q (by unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega))
    hleCs hcs
  have hheadR : HeapReach H (rcSupp (fun p => R_loc p + cfg.R_env p)) dyn.head :=
    TwoZoneReach.root (by
      unfold rcSupp; dsimp only [R_loc]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hch' := liveVLCtxChainWfCastB_mono_on hleLoc (heapClosed_reach H _) hheadR hch
  have hlePinEnv : LkHeapLeOn (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega) hleLoc
  have hfpPinEnv : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    liveFootprint_reach hndH fun q hq =>
      hRlocLive q (by unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega)
  have hlp' : LiveLpsIn H' dyn.lpP lps := by
    rcases hrlp with h1 | hhr
    · cases lps with
      | nil => exact hlp
      | cons _ _ =>
        rcases hlp with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
    · exact liveLpsIn_mono_on hlePinEnv (heapClosed_reach H _) hhr hlp
  have hrlp' :
      dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hhr =>
      heapReach_of_heapLeOn hfpPinEnv hlePinEnv (fun _ hp => TwoZoneReach.root hp) dyn.lpP hhr
  have hleEnv : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_loc]; omega) hleLoc
  have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ F)) m' :=
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
      (fun q hq => hRlocLive q (by unfold rcSupp at hq ⊢; dsimp only [R_loc]; omega)) hleEnv hx)
      (by dsimp only [Frest] at hm'; fperm hm')
  exact ⟨hFr, dyn, cs, R_pin, hdisjA, hwf', hnd', htc', hmpz', hmpzB', hcs0', hrc', hRlive',
    hcs', hfl, hcompat, hndV, hch', hlp', hrlp', by fperm hmEnv⟩

/-! ## 2. Real Compiled `lkDecExtCoreSpec` Constructor WPs (`8` `Core` fns) -/

@[expose] def lkExprMkBVarExtSpec : Spec [i64, i64] [i64] :=
  fun (rt, idx, ()) m Q _ =>
    if isTaggedScalar idx = false then
      lkDecExtCoreSpec (rt, idx, ()) m (fun _ m1 => Q (0#64, ()) m1) (fun _ _ _ _ => False)
    else if lkExprMaxBvr ≤ (lkUnbox idx).toNat then
      Q (0#64, ()) m
    else
      ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
        ∀ p m',
          ((p = 0#64 ∧ MultiMayOom regs 24 ∧
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m') ∨
           (∃ (regs' : List RegionEntry) (cap : Nat),
             SameRegionsGeom regs regs' ∧
             p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
             24 ≤ cap ∧ cap = allocCap 24 ∧ live p = none ∧
             (MultiHeapInv rt regs' (live.insert p cap) ⋆
              lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 8) ⋆
              cell64 (p + 8#64) idx ⋆
              cell64 (p + 16#64) (LkExpr.bvar (lkUnbox idx).toNat).data ⋆
              region (p + 24#64) (cap - 24) ⋆ R) m')) →
          Q (p, ()) m'

theorem lkExprMkBVarExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprMkBVarExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMkBVarExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, idx, ⟨⟩⟩; dsimp only [lkExprMkBVarExtSpec] at h ⊢
  by_cases hns : isTaggedScalar idx = false
  · rw [ite_eq_left hns] at h ⊢; exact lkDecExtCoreSpec_mono h fun _ m1 h1 => himp _ _ h1
  · rw [ite_eq_right hns] at h ⊢
    by_cases hge : lkExprMaxBvr ≤ (lkUnbox idx).toNat
    · rw [ite_eq_left hge] at h ⊢; exact himp _ _ h
    · rw [ite_eq_right hge] at h ⊢
      rcases h with ⟨regs, live, rm, R, hm, hQ⟩
      exact ⟨regs, live, rm, R, hm, fun p m' hp => himp _ _ (hQ p m' hp)⟩

theorem lk_expr_mk_bvar_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkExprMkBVarExtSpec xs m Q X → Func.wp Γ lk_expr_mk_bvar.body xs m Q X := by
  dsimp [lk_expr_mk_bvar]; rintro ⟨rt, idx, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_expr_mk_bvar_body; dsimp only [lkExprMkBVarExtSpec] at hspec
  by_cases hns : isTaggedScalar idx = false
  · rw [ite_eq_left hns] at hspec
    have hand0 := (isTaggedScalar_false_iff_and1_eq idx).mp hns
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecExtCoreSpec_mono hspec fun _ _ _ => by sym => fsteps
  · rw [ite_eq_right hns] at hspec
    have hsc : isTaggedScalar idx = true := by cases h : isTaggedScalar idx <;> simp_all
    have hand := (isTaggedScalar_iff_and1_ne idx).mp hsc
    by_cases hge : lkExprMaxBvr ≤ (lkUnbox idx).toNat
    · rw [ite_eq_left hge] at hspec
      have hge' : (0xFFFFF#64 : BitVec 64).ule (idx >>> (1 : BitVec 64)) = true := by
        unfold BitVec.ule; unfold lkExprMaxBvr lkUnbox at hge
        exact decide_eq_true hge
      sym => fsteps
    · rw [ite_eq_right hge] at hspec; rcases hspec with ⟨regs, live, rm, R, hm, hQ⟩
      have hlt : (lkUnbox idx).toNat < 0xFFFFF := by unfold lkExprMaxBvr at hge; omega
      have hge' : (0xFFFFF#64 : BitVec 64).ule (idx >>> (1 : BitVec 64)) = false := by
        unfold BitVec.ule; unfold lkUnbox at hlt
        change decide (1048575 ≤ (idx >>> (1 : Nat)).toNat) = false
        exact decide_eq_false (by omega)
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
          have hdata_eq :
              lkExprMkDataFlags ((lkMixHash 7#64 (idx >>> 1)).setWidth 32)
                ((idx >>> 1) + 1#64).toNat (0#32 : BitVec 32).toNat 0#32 =
              (LkExpr.bvar (lkUnbox idx).toNat).data := by
            unfold LkExpr.data lkExprMkData lkExprFlagsWord lkUnbox
            have h1 : ((idx >>> (1 : Nat)) + 1#64).toNat = (idx >>> (1 : Nat)).toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by unfold lkUnbox at hlt; omega)]
            have h2 : BitVec.ofNat 64 (idx >>> (1 : Nat)).toNat = idx >>> (1 : Nat) :=
              BitVec.eq_of_toNat_eq
                (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
            rw [h1]; change lkExprMkDataFlags ((lkMixHash 7#64 (idx >>> (1 : Nat))).setWidth 32)
              ((idx >>> (1 : Nat)).toNat + 1) 0 0#32 =
              lkExprMkDataFlags
                ((lkMixHash 7#64 (BitVec.ofNat 64 (idx >>> (1 : Nat)).toNat)).setWidth 32)
                ((idx >>> (1 : Nat)).toNat + 1) 0 0#32
            rw [h2]
          apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
          rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
          refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
          rcases hres with ⟨rfl, hoom, hm1⟩ |
              ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, _, hnone, hm1⟩
          · sym => fsteps; tactic => exact Or.inl ⟨rfl, hoom, hm1⟩
          · have hcap_ge : 24 ≤ cap := hal_le
            let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
            change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆
              region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
            obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16)
              (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆ R)
              (by omega) (by omega) (by fperm hm1)
            simp only [array64, sep_emp] at hm2
            let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 8) ⋆ region (p + 24#64) (cap - 24) ⋆ R
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
              refine ⟨1#64, cell64 (p + 16#64) wd ⋆ FKeep, by
                rw [bv64_off0_ae]; dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
              rw [bv64_off0_ae] at hm3
              apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
              refine ⟨wd, cell64 (p + 8#64) idx ⋆ FKeep, by
                rw [bv64_sc_ae]; change (cell64 (p + 16#64) wd ⋆ _) m2; framecalc using hm3,
                fun m3 hm4 => ?_⟩
              rw [bv64_sc_ae] at hm4
              sym => fsteps; tactic =>
                exact Or.inr ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone,
                  by rw [← hdata_eq]; dsimp only [FKeep] at hm4; fperm hm4⟩

@[expose] def lkExprMkBinderExtSpec (tag : Nat) (seed : BitVec 32) :
    Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, nm, ty, body, bi, ()) m Q _ =>
    ∃ (tHdr bHdr : LeanObjHdr) (td bd : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkExprObjDataAt ty tHdr td m ∧ lkExprObjDataAt body bHdr bd m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 48 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecExtCoreSpec (rt, nm, ()) m1
          (fun _ m2 => lkDecExtCoreSpec (rt, ty, ()) m2
            (fun _ m3 => lkDecExtCoreSpec (rt, body, ()) m3
              (fun _ m4 => Q (0#64, ()) m4) (fun _ _ _ _ => False))
            (fun _ _ _ _ => False)) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          48 ≤ cap ∧ cap = allocCap 48 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 3 9) ⋆
           cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆ cell64 (p + 24#64) body ⋆
           cell64 (p + 32#64) (lkExprBinderData seed td bd) ⋆
           cell (t := i8) (p + 40#64) ((bi &&& 3#32).setWidth 8) ⋆
           region (p + 41#64) (cap - 41) ⋆ R) m') → Q (p, ()) m')

theorem lkExprMkBinderExtSpec_mono {tag : Nat} {seed : BitVec 32} {xs m}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprMkBinderExtSpec tag seed xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMkBinderExtSpec tag seed xs m Q2 X2 := by
  rcases xs with ⟨rt, nm, ty, body, bi, ⟨⟩⟩
  rcases h with ⟨tH, bH, td, bd, regs, live, rm, R, hT, hB, hm, hOom, hQ⟩
  exact ⟨tH, bH, td, bd, regs, live, rm, R, hT, hB, hm,
    fun m1 ho hm1 => lkDecExtCoreSpec_mono (hOom m1 ho hm1) fun _ m2 h2 =>
      lkDecExtCoreSpec_mono h2 fun _ m3 h3 =>
        lkDecExtCoreSpec_mono h3 fun _ m4 h4 => himp _ _ h4,
    fun p m' hp => himp _ _ (hQ p m' hp)⟩

private theorem binder_finish_ext_wp {Γ : Env} {rt nm ty body : BitVec 64} {bi : BitVec 32}
    {tag : Nat} {seed : BitVec 32} {td bd : BitVec 64}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec)
    (htag : tag = 6 ∨ tag = 7) (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m)
    {vbvr : BitVec 64} {vmd : BitVec 32}
    (hdeq : lkExprMkDataFlags (lkMixHash32 (lkMixHash32 seed (td.setWidth 32)) (bd.setWidth 32))
      vbvr.toNat (vmd + 1#32).toNat (((td ||| bd) >>> (40 : BitVec 64) &&& 15#64).setWidth 32) =
      lkExprBinderData seed td bd)
    (hOom : ∀ m1, MultiMayOom regs 48 →
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
      lkDecExtCoreSpec (rt, nm, ()) m1 (fun _ m2 => lkDecExtCoreSpec (rt, ty, ()) m2
        (fun _ m3 => lkDecExtCoreSpec (rt, body, ()) m3
          (fun _ m4 => Q (0#64, ()) m4) (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
    (hQ : ∀ p m',
      (∃ (regs' : List RegionEntry) (cap : Nat),
        SameRegionsGeom regs regs' ∧ p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
        48 ≤ cap ∧ cap = allocCap 48 ∧ live p = none ∧
        (MultiHeapInv rt regs' (live.insert p cap) ⋆
         lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
         LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 3 9) ⋆
         cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆ cell64 (p + 24#64) body ⋆
         cell64 (p + 32#64) (lkExprBinderData seed td bd) ⋆
         cell (t := i8) (p + 40#64) ((bi &&& 3#32).setWidth 8) ⋆
         region (p + 41#64) (cap - 41) ⋆ R) m') → Q (p, ()) m') :
    wp Γ Q X
      (.let_ (Op.mk (.add i32) (.var vmd, .imm 1#32, ())) fun dp =>
       .let_ (Op.mk (.or i64) (.var td, .var bd, ())) fun or1 =>
       .let_ (Op.mk (.lshr i64) (.var or1.1, .imm 40#64, ())) fun sh =>
       .let_ (Op.mk (.and i64) (.var sh.1, .imm 15#64, ())) fun an =>
       .let_ (Op.mk (.trunc 64 32) (.var an.1, ())) fun fl =>
       .call "lk_expr_mk_data" (as := [i32, i64, i32, i32]) (bs := [i64])
         (.var (lkMixHash32 (lkMixHash32 seed (td.setWidth 32)) (bd.setWidth 32)),
          .var vbvr, .var dp.1, .var fl.1, ()) fun d =>
       .call "lk_alloc_ctor" (as := [i64, i32, i32, i32]) (bs := [i64])
         (.var rt, .imm (BitVec.ofNat 32 tag), .imm 3#32, .imm 9#32, ()) fun o =>
       .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (.var o.1, .imm 0#64, ())) fun c0 =>
       .jnz (.var c0.1)
         (.call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var nm, ()) fun _ =>
          .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var ty, ()) fun _ =>
          .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var body, ()) fun _ =>
          .ret (.imm 0#64, ()))
         (.call "lk_ctor_set" (as := [i64, i32, i64]) (bs := []) (.var o.1, .imm 0, .var nm, ())
            fun _ =>
          .call "lk_ctor_set" (as := [i64, i32, i64]) (bs := [])
            (.var o.1, .imm 1, .var ty, ()) fun _ =>
          .call "lk_ctor_set" (as := [i64, i32, i64]) (bs := [])
            (.var o.1, .imm 2, .var body, ()) fun _ =>
          .call "lk_ctor_set_uint64" (as := [i64, i32, i64]) (bs := [])
            (.var o.1, .imm 24, .var d.1, ()) fun _ =>
          .let_ (Op.mk (.and i32) (.var bi, .imm 3, ())) fun bi3 =>
          .call "lk_ctor_set_uint8" (as := [i64, i32, i32]) (bs := [])
            (.var o.1, .imm 32, .var bi3.1, ()) fun _ => .ret (.var o.1, ()))) m := by
  have htagOk : ¬ (lkMaxCtorTag < (BitVec.ofNat 32 tag).toNat ∨
      lkMaxCtorNumObjs < (3#32 : BitVec 32).toNat ∨
      lkMaxCtorScalarsSize < (9#32 : BitVec 32).toNat) := by
    rcases htag with rfl | rfl <;> unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize <;>
      decide
  have htagEq : (BitVec.ofNat 32 tag).toNat = tag := by rcases htag with rfl | rfl <;> rfl
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
    rw [ite_eq_right htagOk]; refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
    rcases hres with ⟨rfl, hoom, hm1⟩ |
        ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, _, hnone, hm1⟩
    · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 h2 => ?_
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecExtCoreSpec_mono h2 fun _ m3 h3 => ?_
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        exact lkDecExtCoreSpec_mono h3 fun _ _ _ => by clear hQ; sym => fsteps
    · have hcap_ge : 48 ≤ cap := hal_le
      let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
      rw [htagEq] at hm1
      change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 3 9) ⋆ array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
        region (p + 32#64) (cap - 32) ⋆ R) m1 at hm1
      obtain ⟨wd, b8, hm2⟩ := lkCtorRegion_split9 (p := p) (off := 32) (cap := cap)
        (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 3 9) ⋆
          array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆ R) (by omega) (by omega) (by fperm hm1)
      simp only [array64, sep_emp, BitVec.add_assoc,
        show (8#64 : BitVec 64) + 8 = 16#64 by decide,
        show (16#64 : BitVec 64) + 8 = 24#64 by decide] at hm2
      let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 3 9) ⋆ region (p + 41#64) (cap - 41) ⋆ R
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆ cell64 (p + 32#64) wd ⋆
          cell (t := i8) (p + 40#64) b8 ⋆ FKeep, by
            rw [bv64_off0_ae]; dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
        rw [bv64_off0_ae] at hm3
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 24#64) 1#64 ⋆ cell64 (p + 32#64) wd ⋆
          cell (t := i8) (p + 40#64) b8 ⋆ FKeep, by
            rw [bv64_off1_ae]; framecalc using hm3, fun m3 hm4 => ?_⟩
        rw [bv64_off1_ae] at hm4
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆ cell64 (p + 32#64) wd ⋆
          cell (t := i8) (p + 40#64) b8 ⋆ FKeep, by
            rw [bv64_off2_ae]; framecalc using hm4, fun m4 hm5 => ?_⟩
        rw [bv64_off2_ae] at hm5
        apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
        refine ⟨wd, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆ cell64 (p + 24#64) body ⋆
          cell (t := i8) (p + 40#64) b8 ⋆ FKeep, by
            rw [bv64_sc_ae]; change (cell64 (p + 32#64) wd ⋆ _) m4; framecalc using hm5,
          fun m5 hm6 => ?_⟩
        rw [bv64_sc_ae] at hm6; change (cell64 (p + 32#64) _ ⋆ _) m5 at hm6
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨b8, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆ cell64 (p + 24#64) body ⋆
            cell64 (p + 32#64) _ ⋆ FKeep, by
              rw [bv64_sc_ae]; change (cell (t := i8) (p + 40#64) b8 ⋆ _) m5; framecalc using hm6,
            fun m6 hm7 => ?_⟩
          rw [bv64_sc_ae] at hm7; change (cell (t := i8) (p + 40#64) _ ⋆ _) m6 at hm7
          sym => fsteps; tactic =>
            exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone,
              by dsimp only [FKeep] at hm7; rw [← hdeq]; fperm hm7⟩

theorem lk_expr_mk_lam_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkBinderExtSpec 6 29#32 xs m Q X →
      Func.wp Γ lk_expr_mk_lam.body xs m Q X := by
  dsimp [lk_expr_mk_lam]
  rintro ⟨rt, nm, ty, body, bi, ⟨⟩⟩ m Q X ⟨tH, bH, td, bd, regs, live, rm, R, ⟨Ft, hmT⟩, ⟨Fb, hmB⟩,
    hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_lam_body
  let bbBv : BitVec 64 :=
    if 0 < (bd >>> (44 : BitVec 64)).toNat then (bd >>> (44 : BitVec 64)) - 1#64 else 0#64
  let bvrBv : BitVec 64 :=
    if bbBv.toNat < (td >>> (44 : BitVec 64)).toNat then td >>> (44 : BitVec 64) else bbBv
  let tdd : BitVec 32 := ((td >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let bdd : BitVec 32 := ((bd >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let mdBv : BitVec 32 := if bdd.toNat < tdd.toNat then tdd else bdd
  have hbvr_tn : bvrBv.toNat = Nat.max (lkDataLooseBVarRange td) (lkDataLooseBVarRange bd - 1) := by
    dsimp only [bvrBv, bbBv]; rw [bv64_max_toNat_ae, bv64_pred_toNat_ae]; rfl
  have hdp_tn :
      (mdBv + 1#32).toNat = Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) + 1 := by
    have hlt1 := bv64_depth_lt_256_ae td; have hlt2 := bv64_depth_lt_256_ae bd
    have hm_tn : mdBv.toNat = Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) := by
      dsimp only [mdBv, tdd, bdd]
      rw [bv32_max_toNat_ae, bv64_depth_sw32_toNat_ae, bv64_depth_sw32_toNat_ae]
    rw [BitVec.toNat_add, hm_tn, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by simp only [Nat.max_def]; split <;> omega)]
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨tH, td, Ft, hmT, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨bH, bd, Fb, hmB, ?_⟩
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
          (fun v m1 => v = bbBv ∧ m = m1) ?_ ?_
        · rintro _J1 vbb _ ⟨hvbb, rfl⟩
          refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
            (fun v m2 => v = bvrBv ∧ m = m2) ?_ ?_
          · rintro _J2 vbvr _ ⟨hvbvr, rfl⟩
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                (fun v m3 => v = mdBv ∧ m = m3) ?_ ?_
              · rintro _J3 vmd _ ⟨hvmd, rfl⟩
                exact binder_finish_ext_wp hDec hAlloc hSet hSetU8 hSetU64 hMkData (Or.inl rfl) hm
                  (by rw [hvbvr, hvmd, hbvr_tn, hdp_tn]; unfold lkExprBinderData lkDataHash; rfl)
                  hOom hQ
              · intro J3 hJ3; exact ugt_max_join_ae hJ3
          · intro J2 hJ2; rw [hvbb]; exact ugt_max_join_ae hJ2
        · intro J1 hJ1; exact ugt_pred_join_ae hJ1

theorem lk_expr_mk_forall_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkBinderExtSpec 7 31#32 xs m Q X →
      Func.wp Γ lk_expr_mk_forall.body xs m Q X := by
  dsimp [lk_expr_mk_forall]
  rintro ⟨rt, nm, ty, body, bi, ⟨⟩⟩ m Q X ⟨tH, bH, td, bd, regs, live, rm, R, ⟨Ft, hmT⟩, ⟨Fb, hmB⟩,
    hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_forall_body
  let bbBv : BitVec 64 :=
    if 0 < (bd >>> (44 : BitVec 64)).toNat then (bd >>> (44 : BitVec 64)) - 1#64 else 0#64
  let bvrBv : BitVec 64 :=
    if bbBv.toNat < (td >>> (44 : BitVec 64)).toNat then td >>> (44 : BitVec 64) else bbBv
  let tdd : BitVec 32 := ((td >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let bdd : BitVec 32 := ((bd >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let mdBv : BitVec 32 := if bdd.toNat < tdd.toNat then tdd else bdd
  have hbvr_tn : bvrBv.toNat = Nat.max (lkDataLooseBVarRange td) (lkDataLooseBVarRange bd - 1) := by
    dsimp only [bvrBv, bbBv]; rw [bv64_max_toNat_ae, bv64_pred_toNat_ae]; rfl
  have hdp_tn :
      (mdBv + 1#32).toNat = Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) + 1 := by
    have hlt1 := bv64_depth_lt_256_ae td; have hlt2 := bv64_depth_lt_256_ae bd
    have hm_tn : mdBv.toNat = Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) := by
      dsimp only [mdBv, tdd, bdd]
      rw [bv32_max_toNat_ae, bv64_depth_sw32_toNat_ae, bv64_depth_sw32_toNat_ae]
    rw [BitVec.toNat_add, hm_tn, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by simp only [Nat.max_def]; split <;> omega)]
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨tH, td, Ft, hmT, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨bH, bd, Fb, hmB, ?_⟩
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
          (fun v m1 => v = bbBv ∧ m = m1) ?_ ?_
        · rintro _J1 vbb _ ⟨hvbb, rfl⟩
          refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
            (fun v m2 => v = bvrBv ∧ m = m2) ?_ ?_
          · rintro _J2 vbvr _ ⟨hvbvr, rfl⟩
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                (fun v m3 => v = mdBv ∧ m = m3) ?_ ?_
              · rintro _J3 vmd _ ⟨hvmd, rfl⟩
                exact binder_finish_ext_wp hDec hAlloc hSet hSetU8 hSetU64 hMkData (Or.inr rfl) hm
                  (by rw [hvbvr, hvmd, hbvr_tn, hdp_tn]; unfold lkExprBinderData lkDataHash; rfl)
                  hOom hQ
              · intro J3 hJ3; exact ugt_max_join_ae hJ3
          · intro J2 hJ2; rw [hvbb]; exact ugt_max_join_ae hJ2
        · intro J1 hJ1; exact ugt_pred_join_ae hJ1

@[expose] def lkExprMkLetExtSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, nm, ty, val, body, nondep, ()) m Q _ =>
    ∃ (tHdr vHdr bHdr : LeanObjHdr) (td vd bd : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkExprObjDataAt ty tHdr td m ∧ lkExprObjDataAt val vHdr vd m ∧
      lkExprObjDataAt body bHdr bd m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 56 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecExtCoreSpec (rt, nm, ()) m1
          (fun _ m2 => lkDecExtCoreSpec (rt, ty, ()) m2
            (fun _ m3 => lkDecExtCoreSpec (rt, val, ()) m3
              (fun _ m4 => lkDecExtCoreSpec (rt, body, ()) m4
                (fun _ m5 => Q (0#64, ()) m5) (fun _ _ _ _ => False))
              (fun _ _ _ _ => False)) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          56 ≤ cap ∧ cap = allocCap 56 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 8 4 9) ⋆
           cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆ cell64 (p + 24#64) val ⋆
           cell64 (p + 32#64) body ⋆ cell64 (p + 40#64) (lkExprLetData td vd bd nondep) ⋆
           cell (t := i8) (p + 48#64) (if nondep != 0#32 then 1#8 else 0#8) ⋆
           region (p + 49#64) (cap - 49) ⋆ R) m') → Q (p, ()) m')

theorem lkExprMkLetExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprMkLetExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMkLetExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, nm, ty, val, body, nondep, ⟨⟩⟩
  rcases h with ⟨tH, vH, bH, td, vd, bd, regs, live, rm, R, hT, hV, hB, hm, hOom, hQ⟩
  exact ⟨tH, vH, bH, td, vd, bd, regs, live, rm, R, hT, hV, hB, hm,
    fun m1 ho hm1 => lkDecExtCoreSpec_mono (hOom m1 ho hm1) fun _ m2 h2 =>
      lkDecExtCoreSpec_mono h2 fun _ m3 h3 => lkDecExtCoreSpec_mono h3 fun _ m4 h4 =>
        lkDecExtCoreSpec_mono h4 fun _ m5 h5 => himp _ _ h5,
    fun p m' hp => himp _ _ (hQ p m' hp)⟩

theorem lk_expr_mk_let_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkLetExtSpec xs m Q X → Func.wp Γ lk_expr_mk_let.body xs m Q X := by
  dsimp [lk_expr_mk_let]
  rintro ⟨rt, nm, ty, val, body, nondep, ⟨⟩⟩ m Q X
    ⟨tH, vH, bH, td, vd, bd, regs, live, rm, R, ⟨Ft, hmT⟩, ⟨Fv, hmV⟩, ⟨Fb, hmB⟩, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_let_body
  let ndBv : BitVec 32 := if nondep != 0#32 then 1#32 else 0#32
  let seedBv : BitVec 32 := if nondep != 0#32 then 41#32 else 37#32
  let bbBv : BitVec 64 :=
    if 0 < (bd >>> (44 : BitVec 64)).toNat then (bd >>> (44 : BitVec 64)) - 1#64 else 0#64
  let m1Bv : BitVec 64 := if (vd >>> (44 : BitVec 64)).toNat < (td >>> (44 : BitVec 64)).toNat
    then td >>> (44 : BitVec 64) else vd >>> (44 : BitVec 64)
  let bvrBv : BitVec 64 := if bbBv.toNat < m1Bv.toNat then m1Bv else bbBv
  let tdd : BitVec 32 := ((td >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let vdd : BitVec 32 := ((vd >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let bdd : BitVec 32 := ((bd >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let d1Bv : BitVec 32 := if vdd.toNat < tdd.toNat then tdd else vdd
  let mdBv : BitVec 32 := if bdd.toNat < d1Bv.toNat then d1Bv else bdd
  have hbvr_tn : bvrBv.toNat =
      Nat.max (Nat.max (lkDataLooseBVarRange td) (lkDataLooseBVarRange vd))
        (lkDataLooseBVarRange bd - 1) := by
    dsimp only [bvrBv, m1Bv, bbBv]; rw [bv64_max_toNat_ae, bv64_max_toNat_ae, bv64_pred_toNat_ae]
    rfl
  have hdp_tn : (mdBv + 1#32).toNat =
      Nat.max (Nat.max (lkDataApproxDepth td) (lkDataApproxDepth vd))
        (lkDataApproxDepth bd) + 1 := by
    have hlt1 := bv64_depth_lt_256_ae td; have hlt2 := bv64_depth_lt_256_ae vd
    have hlt3 := bv64_depth_lt_256_ae bd
    have hm_tn : mdBv.toNat =
        Nat.max (Nat.max (lkDataApproxDepth td) (lkDataApproxDepth vd))
          (lkDataApproxDepth bd) := by
      dsimp only [mdBv, d1Bv, tdd, vdd, bdd]
      rw [bv32_max_toNat_ae, bv32_max_toNat_ae, bv64_depth_sw32_toNat_ae,
        bv64_depth_sw32_toNat_ae, bv64_depth_sw32_toNat_ae]
    rw [BitVec.toNat_add, hm_tn, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by simp only [Nat.max_def]; split <;> (try split) <;> omega)]
  have hnd8 : ndBv.setWidth 8 = (if nondep != 0#32 then 1#8 else 0#8) := by
    dsimp only [ndBv]; cases (nondep != 0#32) <;> rfl
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨tH, td, Ft, hmT, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨vH, vd, Fv, hmV, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨bH, bd, Fb, hmB, ?_⟩
  refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
    (fun v m1 => v = ndBv ∧ m = m1) ?_ ?_
  · rintro _J0 vnd _ ⟨hvnd, rfl⟩
    refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
      (fun v m2 => v = seedBv ∧ m = m2) ?_ ?_
    · rintro _Js vseed _ ⟨hvseed, rfl⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                (fun v m3 => v = bbBv ∧ m = m3) ?_ ?_
              · rintro _J1 vbb _ ⟨hvbb, rfl⟩
                refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                  (fun v m4 => v = m1Bv ∧ m = m4) ?_ ?_
                · rintro _J2 vm1 _ ⟨hvm1, rfl⟩
                  refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                    (fun v m5 => v = bvrBv ∧ m = m5) ?_ ?_
                  · rintro _J3 vbvr _ ⟨hvbvr, rfl⟩
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                        (fun v m6 => v = d1Bv ∧ m = m6) ?_ ?_
                      · rintro _J4 vd1 _ ⟨hvd1, rfl⟩
                        refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                          (fun v m7 => v = mdBv ∧ m = m7) ?_ ?_
                        · rintro _J5 vmd _ ⟨hvmd, rfl⟩
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hMkData
                            dsimp only [vals, Arg.val, lkExprMkDataSpec]
                            apply wp_call_of_spec; apply hAlloc
                            dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
                            rw [ite_eq_right (by
                              unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
                            refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                            rcases hres with ⟨rfl, hoom, hm1⟩ |
                                ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, _,
                                 hnone, hm1⟩
                            · sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 h2 => ?_
                                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                refine lkDecExtCoreSpec_mono h2 fun _ m3 h3 => ?_
                                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                refine lkDecExtCoreSpec_mono h3 fun _ m4 h4 => ?_
                                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                exact lkDecExtCoreSpec_mono h4 fun _ _ _ => by
                                  clear hQ; sym => fsteps
                            · have hcap_ge : 56 ≤ cap := hal_le
                              let rm' : LkRtMeta :=
                                { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                              change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                lkRtMetaMem rt rm' ⋆
                                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 8 4 9) ⋆
                                array64 (p + 8#64) [1#64, 1#64, 1#64, 1#64] ⋆
                                region (p + 40#64) (cap - 40) ⋆ R) m1 at hm1
                              obtain ⟨wd, b8, hm2⟩ := lkCtorRegion_split9 (p := p) (off := 40)
                                (cap := cap)
                                (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                  lkRtMetaMem rt rm' ⋆
                                  LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 8 4 9) ⋆
                                  array64 (p + 8#64) [1#64, 1#64, 1#64, 1#64] ⋆ R)
                                (by omega) (by omega) (by fperm hm1)
                              simp only [array64, sep_emp, BitVec.add_assoc,
                                show (8#64 : BitVec 64) + 8 = 16#64 by decide,
                                show (16#64 : BitVec 64) + 8 = 24#64 by decide,
                                show (24#64 : BitVec 64) + 8 = 32#64 by decide] at hm2
                              let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                lkRtMetaMem rt rm' ⋆
                                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 8 4 9) ⋆
                                region (p + 49#64) (cap - 49) ⋆ R
                              sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; apply hSet
                                dsimp only [vals, Arg.val, lkCtorSetSpec]
                                refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆
                                  cell64 (p + 32#64) 1#64 ⋆ cell64 (p + 40#64) wd ⋆
                                  cell (t := i8) (p + 48#64) b8 ⋆ FKeep, by
                                    rw [bv64_off0_ae]; dsimp only [FKeep]; framecalc using hm2,
                                  fun m2 hm3 => ?_⟩
                                rw [bv64_off0_ae] at hm3
                                apply wp_call_of_spec; apply hSet
                                dsimp only [vals, Arg.val, lkCtorSetSpec]
                                refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 24#64) 1#64 ⋆
                                  cell64 (p + 32#64) 1#64 ⋆ cell64 (p + 40#64) wd ⋆
                                  cell (t := i8) (p + 48#64) b8 ⋆ FKeep, by
                                    rw [bv64_off1_ae]; framecalc using hm3, fun m3 hm4 => ?_⟩
                                rw [bv64_off1_ae] at hm4
                                apply wp_call_of_spec; apply hSet
                                dsimp only [vals, Arg.val, lkCtorSetSpec]
                                refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                                  cell64 (p + 32#64) 1#64 ⋆ cell64 (p + 40#64) wd ⋆
                                  cell (t := i8) (p + 48#64) b8 ⋆ FKeep, by
                                    rw [bv64_off2_ae]; framecalc using hm4, fun m4 hm5 => ?_⟩
                                rw [bv64_off2_ae] at hm5
                                apply wp_call_of_spec; apply hSet
                                dsimp only [vals, Arg.val, lkCtorSetSpec]
                                refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                                  cell64 (p + 24#64) val ⋆ cell64 (p + 40#64) wd ⋆
                                  cell (t := i8) (p + 48#64) b8 ⋆ FKeep, by
                                    rw [bv64_off3_ae]; framecalc using hm5, fun m5 hm6 => ?_⟩
                                rw [bv64_off3_ae] at hm6
                                apply wp_call_of_spec; apply hSetU64
                                dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                                refine ⟨wd, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                                  cell64 (p + 24#64) val ⋆ cell64 (p + 32#64) body ⋆
                                  cell (t := i8) (p + 48#64) b8 ⋆ FKeep, by
                                    rw [bv64_sc_ae]; change (cell64 (p + 40#64) wd ⋆ _) m5
                                    framecalc using hm6, fun m6 hm7 => ?_⟩
                                rw [bv64_sc_ae] at hm7; change (cell64 (p + 40#64) _ ⋆ _) m6 at hm7
                                apply wp_call_of_spec; apply hSetU8
                                dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                                refine ⟨b8, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                                  cell64 (p + 24#64) val ⋆ cell64 (p + 32#64) body ⋆
                                  cell64 (p + 40#64) _ ⋆ FKeep, by
                                    rw [bv64_sc_ae]; change (cell (t := i8) (p + 48#64) b8 ⋆ _) m6
                                    framecalc using hm7, fun m7 hm8 => ?_⟩
                                rw [bv64_sc_ae] at hm8
                                change (cell (t := i8) (p + 48#64) _ ⋆ _) m7 at hm8
                                sym => fsteps; tactic =>
                                  have hdeq : lkExprMkDataFlags
                                      (lkMixHash32 (lkMixHash32 (lkMixHash32 vseed
                                        (td.setWidth 32)) (vd.setWidth 32)) (bd.setWidth 32))
                                      vbvr.toNat (vmd + 1#32).toNat
                                      ((((td ||| vd) ||| bd) >>> (40 : BitVec 64) &&&
                                        15#64).setWidth 32) =
                                      lkExprLetData td vd bd nondep := by
                                    rw [hvseed, hvbvr, hvmd, hbvr_tn, hdp_tn]
                                    unfold lkExprLetData lkDataHash; rfl
                                  exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                                    hnone, by dsimp only [FKeep] at hm8; rw [← hdeq, ← hnd8, ← hvnd]
                                              fperm hm8⟩
                        · intro J5 hJ5; rw [hvd1]; exact ugt_max_join_ae hJ5
                      · intro J4 hJ4; exact ugt_max_join_ae hJ4
                  · intro J3 hJ3; rw [hvbb, hvm1]; exact ugt_max_join_ae hJ3
                · intro J2 hJ2; exact ugt_max_join_ae hJ2
              · intro J1 hJ1; exact ugt_pred_join_ae hJ1
    · intro Js hJs; by_cases hnd : nondep ≠ 0#32
      · have hne : (nondep != 0#32) = true := bne_iff_ne.mpr hnd
        have hvne : vnd ≠ 0#32 := by rw [hvnd]; dsimp only [ndBv]; rw [hne]; decide
        sym => fsteps_nogrp; tactic => exact ⟨by dsimp only [seedBv]; rw [hne]; rfl, rfl⟩
      · have hne : (nondep != 0#32) = false := by
          have := Classical.not_not.mp hnd; simp [this]
        have hveq : vnd = 0#32 := by rw [hvnd]; dsimp only [ndBv]; rw [hne]; rfl
        sym => fsteps_nogrp; tactic => exact ⟨by dsimp only [seedBv]; rw [hne]; rfl, rfl⟩
  · intro J0 hJ0; by_cases hnd : nondep ≠ 0#32
    · have hne : (nondep != 0#32) = true := bne_iff_ne.mpr hnd
      sym => fsteps_nogrp; tactic => exact ⟨by dsimp only [ndBv]; rw [hne]; rfl, rfl⟩
    · have heq : nondep = 0#32 := Classical.not_not.mp hnd
      have hne : (nondep != 0#32) = false := by simp [heq]
      sym => fsteps_nogrp; tactic => exact ⟨by dsimp only [ndBv]; rw [hne]; rfl, rfl⟩

@[expose] def lkExprMkMDataExtSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, md, e, ()) m Q _ =>
    ∃ (eHdr : LeanObjHdr) (ed : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkExprObjDataAt e eHdr ed m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 32 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecExtCoreSpec (rt, md, ()) m1
          (fun _ m2 => lkDecExtCoreSpec (rt, e, ()) m2
            (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          32 ≤ cap ∧ cap = allocCap 32 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 10 2 8) ⋆
           cell64 (p + 8#64) md ⋆ cell64 (p + 16#64) e ⋆
           cell64 (p + 24#64) (lkExprMDataData ed) ⋆
           region (p + 32#64) (cap - 32) ⋆ R) m') → Q (p, ()) m')

theorem lkExprMkMDataExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprMkMDataExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMkMDataExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, md, e, ⟨⟩⟩; rcases h with ⟨eH, ed, regs, live, rm, R, hE, hm, hOom, hQ⟩
  exact ⟨eH, ed, regs, live, rm, R, hE, hm,
    fun m1 ho hm1 => lkDecExtCoreSpec_mono (hOom m1 ho hm1) fun _ m2 h2 =>
      lkDecExtCoreSpec_mono h2 fun _ m3 h3 => himp _ _ h3,
    fun p m' hp => himp _ _ (hQ p m' hp)⟩

theorem lk_expr_mk_mdata_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkMDataExtSpec xs m Q X → Func.wp Γ lk_expr_mk_mdata.body xs m Q X := by
  dsimp [lk_expr_mk_mdata]
  rintro ⟨rt, md, e, ⟨⟩⟩ m Q X ⟨eH, ed, regs, live, rm, R, ⟨Fe, hmE⟩, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_mdata_body
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨eH, ed, Fe, hmE, ?_⟩
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
      have hdeq : lkExprMkDataFlags (lkMixHash32 19#32 (ed.setWidth 32))
          (ed >>> (44 : BitVec 64)).toNat
          ((((ed >>> (32 : BitVec 64)) &&& 255#64).setWidth 32) + 1#32).toNat
          (((ed >>> (40 : BitVec 64)) &&& 15#64).setWidth 32) = lkExprMDataData ed := by
        unfold lkExprMDataData lkDataHash lkDataLooseBVarRange
        have hdlt := bv64_depth_lt_256_ae ed
        have hdp : ((((ed >>> (32 : BitVec 64)) &&& 255#64).setWidth 32) + 1#32).toNat =
            lkDataApproxDepth ed + 1 := by
          rw [BitVec.toNat_add, bv64_depth_sw32_toNat_ae ed,
            show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        rw [hdp]; rfl
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
      rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
      refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
      rcases hres with ⟨rfl, hoom, hm1⟩ |
          ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, _, hnone, hm1⟩
      · sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 h2 => ?_
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          exact lkDecExtCoreSpec_mono h2 fun _ _ _ => by clear hQ; sym => fsteps
      · have hcap_ge : 32 ≤ cap := hal_le
        let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
        change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 10 2 8) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
          region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
        obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24)
          (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
            LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 10 2 8) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆ R)
          (by omega) (by omega) (by fperm hm1)
        simp only [array64, sep_emp, BitVec.add_assoc,
          show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm2
        let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 10 2 8) ⋆ region (p + 32#64) (cap - 32) ⋆ R
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) wd ⋆ FKeep, by
            rw [bv64_off0_ae]; dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
          rw [bv64_off0_ae] at hm3
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, cell64 (p + 8#64) md ⋆ cell64 (p + 24#64) wd ⋆ FKeep, by
            rw [bv64_off1_ae]; framecalc using hm3, fun m3 hm4 => ?_⟩
          rw [bv64_off1_ae] at hm4
          apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
          refine ⟨wd, cell64 (p + 8#64) md ⋆ cell64 (p + 16#64) e ⋆ FKeep, by
            rw [bv64_sc_ae]; change (cell64 (p + 24#64) wd ⋆ _) m3; framecalc using hm4,
            fun m4 hm5 => ?_⟩
          rw [bv64_sc_ae] at hm5; change (cell64 (p + 24#64) _ ⋆ _) m4 at hm5
          sym => fsteps; tactic =>
            exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone,
              by dsimp only [FKeep] at hm5; rw [← hdeq]; fperm hm5⟩

@[expose] def lkExprMkProjExtSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, sname, idx, e, ()) m Q _ =>
    ∃ (snH idxH : BitVec 64) (eHdr : LeanObjHdr) (ed : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkNameHashAt sname snH m ∧ lkNatModU64At idx idxH m ∧ lkExprObjDataAt e eHdr ed m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 40 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecExtCoreSpec (rt, sname, ()) m1
          (fun _ m2 => lkDecExtCoreSpec (rt, idx, ()) m2
            (fun _ m3 => lkDecExtCoreSpec (rt, e, ()) m3
              (fun _ m4 => Q (0#64, ()) m4) (fun _ _ _ _ => False))
            (fun _ _ _ _ => False)) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          40 ≤ cap ∧ cap = allocCap 40 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 11 3 8) ⋆
           cell64 (p + 8#64) sname ⋆ cell64 (p + 16#64) idx ⋆ cell64 (p + 24#64) e ⋆
           cell64 (p + 32#64) (lkExprProjData snH idxH ed) ⋆
           region (p + 40#64) (cap - 40) ⋆ R) m') → Q (p, ()) m')

theorem lkExprMkProjExtSpec_mono {xs m} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprMkProjExtSpec xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMkProjExtSpec xs m Q2 X2 := by
  rcases xs with ⟨rt, sn, idx, e, ⟨⟩⟩
  rcases h with ⟨snH, idxH, eH, ed, regs, live, rm, R, hSn, hIx, hE, hm, hOom, hQ⟩
  exact ⟨snH, idxH, eH, ed, regs, live, rm, R, hSn, hIx, hE, hm,
    fun m1 ho hm1 => lkDecExtCoreSpec_mono (hOom m1 ho hm1) fun _ m2 h2 =>
      lkDecExtCoreSpec_mono h2 fun _ m3 h3 => lkDecExtCoreSpec_mono h3 fun _ m4 h4 => himp _ _ h4,
    fun p m' hp => himp _ _ (hQ p m' hp)⟩

theorem lk_expr_mk_proj_ext_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkProjExtSpec xs m Q X → Func.wp Γ lk_expr_mk_proj.body xs m Q X := by
  dsimp [lk_expr_mk_proj]
  rintro ⟨rt, sname, idx, e, ⟨⟩⟩ m Q X
    ⟨snH, idxH, eH, ed, regs, live, rm, R, hSnAt, hIdxAt, ⟨Fe, hmE⟩, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_proj_body
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨eH, ed, Fe, hmE, ?_⟩
  refine wp_join_state1 (t := i64) (α := Unit) (fun _ => idxH) (fun _ m1 => m1 = m)
    (fun _ _ m1 hm1 => ?_) (fun Jidx hJidx => ?_)
  · subst hm1
    apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
    refine lkNameHashSpec_of_at hSnAt ?_
    apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
    apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
        have hdeq : lkExprMkDataFlags
            (lkMixHash32 ((lkMixHash 23#64 (lkMixHash snH idxH)).setWidth 32) (ed.setWidth 32))
            (ed >>> (44 : BitVec 64)).toNat
            ((((ed >>> (32 : BitVec 64)) &&& 255#64).setWidth 32) + 1#32).toNat
            (((ed >>> (40 : BitVec 64)) &&& 15#64).setWidth 32) = lkExprProjData snH idxH ed := by
          unfold lkExprProjData lkDataHash lkDataLooseBVarRange
          have hdlt := bv64_depth_lt_256_ae ed
          have hdp : ((((ed >>> (32 : BitVec 64)) &&& 255#64).setWidth 32) + 1#32).toNat =
              lkDataApproxDepth ed + 1 := by
            rw [BitVec.toNat_add, bv64_depth_sw32_toNat_ae ed,
              show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
          rw [hdp]; rfl
        apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
        rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
        refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
        rcases hres with ⟨rfl, hoom, hm1⟩ |
            ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, _, hnone, hm1⟩
        · sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 h2 => ?_
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecExtCoreSpec_mono h2 fun _ m3 h3 => ?_
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            exact lkDecExtCoreSpec_mono h3 fun _ _ _ => by clear hQ; sym => fsteps
        · have hcap_ge : 40 ≤ cap := hal_le
          let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
          change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
            LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 11 3 8) ⋆
            array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆ region (p + 32#64) (cap - 32) ⋆ R) m1 at hm1
          obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 32)
            (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 11 3 8) ⋆
              array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆ R) (by omega) (by omega) (by fperm hm1)
          simp only [array64, sep_emp, BitVec.add_assoc,
            show (8#64 : BitVec 64) + 8 = 16#64 by decide,
            show (16#64 : BitVec 64) + 8 = 24#64 by decide] at hm2
          let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
            LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 11 3 8) ⋆ region (p + 40#64) (cap - 40) ⋆ R
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆
              cell64 (p + 32#64) wd ⋆ FKeep, by
                rw [bv64_off0_ae]; dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
            rw [bv64_off0_ae] at hm3
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, cell64 (p + 8#64) sname ⋆ cell64 (p + 24#64) 1#64 ⋆
              cell64 (p + 32#64) wd ⋆ FKeep, by
                rw [bv64_off1_ae]; framecalc using hm3, fun m3 hm4 => ?_⟩
            rw [bv64_off1_ae] at hm4
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, cell64 (p + 8#64) sname ⋆ cell64 (p + 16#64) idx ⋆
              cell64 (p + 32#64) wd ⋆ FKeep, by
                rw [bv64_off2_ae]; framecalc using hm4, fun m4 hm5 => ?_⟩
            rw [bv64_off2_ae] at hm5
            apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
            refine ⟨wd, cell64 (p + 8#64) sname ⋆ cell64 (p + 16#64) idx ⋆
              cell64 (p + 24#64) e ⋆ FKeep, by
                rw [bv64_sc_ae]; change (cell64 (p + 32#64) wd ⋆ _) m4; framecalc using hm5,
              fun m5 hm6 => ?_⟩
            rw [bv64_sc_ae] at hm6; change (cell64 (p + 32#64) _ ⋆ _) m5 at hm6
            sym => fsteps; tactic =>
              exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone,
                by dsimp only [FKeep] at hm6; rw [← hdeq]; fperm hm6⟩
  · dsimp only [lkNatModU64At] at hIdxAt
    by_cases hsc : isTaggedScalar idx = true
    · have hand := (isTaggedScalar_iff_and1_ne idx).mp hsc
      rw [ite_eq_left hsc] at hIdxAt; unfold lkUnbox at hIdxAt; subst hIdxAt
      sym => fsteps; tactic => exact hJidx () m rfl
    · have hand0 := (isTaggedScalar_false_iff_and1_eq idx).mp (Bool.eq_false_iff.mpr hsc)
      rw [ite_eq_right hsc] at hIdxAt; rcases hIdxAt with ⟨mpSize, mpD, Fidx, hbr⟩
      by_cases hz : mpSize = 0#32
      · rw [ite_eq_left hz] at hbr; rcases hbr with ⟨hmi, rfl⟩
        sym => fsteps; tactic => exact hJidx () m rfl
      · rw [ite_eq_right hz] at hbr
        sym => fsteps; tactic => exact hJidx () m rfl

@[expose] def lkLevelMkBinExtSpec (tag : Nat) (seed : BitVec 64) : Spec [i64, i64, i64] [i64] :=
  fun (rt, u, v, ()) m Q _ =>
    ∃ (ud vd : BitVec 64),
      lkLevelDataAt u ud m ∧ lkLevelDataAt v vd m ∧
      if lkLevelMaxDepth < Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1 then
        lkDecExtCoreSpec (rt, u, ()) m
          (fun _ m1 => lkDecExtCoreSpec (rt, v, ()) m1
            (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)
      else
        ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
          (∀ m1, MultiMayOom regs 32 →
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
            lkDecExtCoreSpec (rt, u, ()) m1
              (fun _ m2 => lkDecExtCoreSpec (rt, v, ()) m2
                (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)) ∧
          (∀ p m',
            (∃ (regs' : List RegionEntry) (cap : Nat),
              SameRegionsGeom regs regs' ∧
              p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
              32 ≤ cap ∧ cap = allocCap 32 ∧ live p = none ∧
              (MultiHeapInv rt regs' (live.insert p cap) ⋆
               lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
               LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 2 8) ⋆
               cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) v ⋆
               cell64 (p + 24#64) (lkLevelBinData seed ud vd) ⋆
               region (p + 32#64) (cap - 32) ⋆ R) m') → Q (p, ()) m')

theorem lkLevelMkBinExtSpec_mono {tag : Nat} {seed : BitVec 64} {xs m}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkLevelMkBinExtSpec tag seed xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLevelMkBinExtSpec tag seed xs m Q2 X2 := by
  rcases xs with ⟨rt, u, v, ⟨⟩⟩; rcases h with ⟨ud, vd, hU, hV, hbr⟩
  refine ⟨ud, vd, hU, hV, ?_⟩
  by_cases hgt : lkLevelMaxDepth < Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1
  · rw [ite_eq_left hgt] at hbr ⊢
    exact lkDecExtCoreSpec_mono hbr fun _ m1 h1 =>
      lkDecExtCoreSpec_mono h1 fun _ m2 h2 => himp _ _ h2
  · rw [ite_eq_right hgt] at hbr ⊢; rcases hbr with ⟨regs, live, rm, R, hm, hOom, hQ⟩
    exact ⟨regs, live, rm, R, hm,
      fun m1 ho hm1 => lkDecExtCoreSpec_mono (hOom m1 ho hm1) fun _ m2 h2 =>
        lkDecExtCoreSpec_mono h2 fun _ m3 h3 => himp _ _ h3,
      fun p m' hp => himp _ _ (hQ p m' hp)⟩

private theorem level_mk_bin_ext_core_wp {Γ : Env} {rt u v ud vd : BitVec 64}
    {tag : Nat} {seed : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hLD : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (htag : tag = 2 ∨ tag = 3)
    (hAtU : lkLevelDataAt u ud m) (hAtV : lkLevelDataAt v vd m)
    (hbr :
      if lkLevelMaxDepth < Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1 then
        lkDecExtCoreSpec (rt, u, ()) m
          (fun _ m1 => lkDecExtCoreSpec (rt, v, ()) m1
            (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)
      else
        ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
          (∀ m1, MultiMayOom regs 32 →
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
            lkDecExtCoreSpec (rt, u, ()) m1
              (fun _ m2 => lkDecExtCoreSpec (rt, v, ()) m2
                (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)) ∧
          (∀ p m',
            (∃ (regs' : List RegionEntry) (cap : Nat),
              SameRegionsGeom regs regs' ∧
              p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
              32 ≤ cap ∧ cap = allocCap 32 ∧ live p = none ∧
              (MultiHeapInv rt regs' (live.insert p cap) ⋆
               lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
               LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 2 8) ⋆
               cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) v ⋆
               cell64 (p + 24#64) (lkLevelBinData seed ud vd) ⋆
               region (p + 32#64) (cap - 32) ⋆ R) m') → Q (p, ()) m')) :
    wp Γ Q X
      (.call "lk_level_data" (as := [i64]) (bs := [i64]) (.var u, ()) fun p =>
       .call "lk_level_data" (as := [i64]) (bs := [i64]) (.var v, ()) fun p1 =>
       .let_ (Op.mk (.lshr i64) (.var p.1, .imm 40#64, ())) fun p2 =>
       .let_ (Op.mk (.lshr i64) (.var p1.1, .imm 40#64, ())) fun p3 =>
       .group (sig := [[i64]])
         (fun _ => .cons (fun p4 =>
           .let_ (Op.mk (.add i64) (.var p4.1, .imm 1#64, ())) fun p5 =>
           .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (.var p5.1, .imm 16777215#64, ()))
             fun p6 =>
           .jnz (.var p6.1)
             (.call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var u, ()) fun _ =>
              .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var v, ()) fun _ =>
              .ret (.imm 0#64, ()))
             (.let_ (Op.mk (.and i64) (.var p.1, .imm 4294967295#64, ())) fun p7 =>
              .let_ (Op.mk (.and i64) (.var p1.1, .imm 4294967295#64, ())) fun p8 =>
              .call "lk_mix_hash" (as := [i64, i64]) (bs := [i64]) (.var p7.1, .var p8.1, ())
                fun p9 =>
              .call "lk_mix_hash" (as := [i64, i64]) (bs := [i64]) (.imm seed, .var p9.1, ())
                fun p10 =>
              .let_ (Op.mk (.or i64) (.var p.1, .var p1.1, ())) fun p11 =>
              .let_ (Op.mk (.lshr i64) (.var p11.1, .imm 32#64, ())) fun p12 =>
              .let_ (Op.mk (.and i64) (.var p12.1, .imm 1#64, ())) fun p13 =>
              .let_ (Op.mk (.trunc 64 32) (.var p13.1, ())) fun p14 =>
              .let_ (Op.mk (.or i64) (.var p.1, .var p1.1, ())) fun p15 =>
              .let_ (Op.mk (.lshr i64) (.var p15.1, .imm 33#64, ())) fun p16 =>
              .let_ (Op.mk (.and i64) (.var p16.1, .imm 1#64, ())) fun p17 =>
              .let_ (Op.mk (.trunc 64 32) (.var p17.1, ())) fun p18 =>
              .call "lk_level_mk_data" (as := [i64, i64, i32, i32]) (bs := [i64])
                (.var p10.1, .var p5.1, .var p14.1, .var p18.1, ()) fun p19 =>
              .call "lk_alloc_ctor" (as := [i64, i32, i32, i32]) (bs := [i64])
                (.var rt, .imm (BitVec.ofNat 32 tag), .imm 2#32, .imm 8#32, ()) fun p20 =>
              .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (.var p20.1, .imm 0#64, ())) fun p21 =>
              .jnz (.var p21.1)
                (.call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var u, ()) fun _ =>
                 .call "lk_dec" (as := [i64, i64]) (bs := [i32]) (.var rt, .var v, ()) fun _ =>
                 .ret (.imm 0#64, ()))
                (.call "lk_ctor_set" (as := [i64, i32, i64]) (bs := [])
                   (.var p20.1, .imm 0, .var u, ()) fun _ =>
                 .call "lk_ctor_set" (as := [i64, i32, i64]) (bs := [])
                   (.var p20.1, .imm 1, .var v, ()) fun _ =>
                 .call "lk_ctor_set_uint64" (as := [i64, i32, i64]) (bs := [])
                   (.var p20.1, .imm 16, .var p19.1, ()) fun _ => .ret (.var p20.1, ())))) .nil)
         fun Js =>
           .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (.var p2.1, .var p3.1, ())) fun p4 =>
           .jnz (.var p4.1) (.jump Js.1 (.var p2.1, ())) (.jump Js.1 (.var p3.1, ()))) m := by
  let du := ud >>> (40 : BitVec 64); let dv := vd >>> (40 : BitVec 64)
  let md := if du.toNat > dv.toNat then du else dv
  have hdp_tn : (md + 1#64).toNat = Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1 :=
    bv64_max_shift40_ae ud vd
  have htagOk : ¬ (lkMaxCtorTag < (BitVec.ofNat 32 tag).toNat ∨
      lkMaxCtorNumObjs < (2#32 : BitVec 32).toNat ∨
      lkMaxCtorScalarsSize < (8#32 : BitVec 32).toNat) := by
    rcases htag with rfl | rfl <;> unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize <;>
      decide
  have htagEq : (BitVec.ofNat 32 tag).toNat = tag := by rcases htag with rfl | rfl <;> rfl
  apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
  refine lkLevelDataSpec_of_at hAtU ?_
  apply wp_call_of_spec; apply hLD; dsimp only [vals, Arg.val]
  refine lkLevelDataSpec_of_at hAtV ?_
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_state1 (α := BitVec 64) (t := i64) (fun x => x)
      (fun x m0 => x = md ∧ m = m0) ?_ ?_
    · rintro _J x _ ⟨hx, rfl⟩
      have hx_tn : (x + 1#64).toNat = Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1 := by
        rw [hx]; exact hdp_tn
      by_cases hgt : lkLevelMaxDepth < Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1
      · rw [ite_eq_left hgt] at hbr
        have hult : (0xFFFFFF#64 : BitVec 64).ult (x + 1#64) = true := by
          unfold BitVec.ult; unfold lkLevelMaxDepth at hgt
          exact decide_eq_true (by rw [hx_tn]; change 16777215 < _; omega)
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecExtCoreSpec_mono hbr fun _ m1 h1 => ?_
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          exact lkDecExtCoreSpec_mono h1 fun _ _ _ => by sym => fsteps
      · rw [ite_eq_right hgt] at hbr; rcases hbr with ⟨regs, live, rm, R, hm, hOom, hQ⟩
        have hult : (0xFFFFFF#64 : BitVec 64).ult (x + 1#64) = false := by
          unfold BitVec.ult; unfold lkLevelMaxDepth at hgt
          exact decide_eq_false (by rw [hx_tn]; change ¬ (16777215 < _); omega)
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
          apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkLevelMkDataSpec]
            have hdata_eq :
                lkLevelMkData (lkMixHash seed (lkMixHash (ud &&& 0xFFFFFFFF#64)
                    (vd &&& 0xFFFFFFFF#64))) (x + 1#64).toNat
                  (((((ud ||| vd) >>> (32 : BitVec 64)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32)
                  (((((ud ||| vd) >>> (33 : BitVec 64)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) =
                lkLevelBinData seed ud vd := by
              unfold lkLevelBinData lkLvlDataHash lkLvlDataHasMVar lkLvlDataHasParam
              rw [hx_tn]
              change lkLevelMkData _ _
                (((((ud ||| vd) >>> (32 : Nat)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32)
                (((((ud ||| vd) >>> (33 : Nat)) &&& 1#64).setWidth 32 &&& 1#32) == 1#32) = _
              rw [bv64_or_bit_and1_ae ud vd 32 (by decide),
                bv64_or_bit_and1_ae ud vd 33 (by decide)]
            apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
            rw [ite_eq_right htagOk]; refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
            rcases hres with ⟨rfl, hoom, hm1⟩ |
                ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, _, hnone, hm1⟩
            · sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine lkDecExtCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 h2 => ?_
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                exact lkDecExtCoreSpec_mono h2 fun _ _ _ => by clear hQ; sym => fsteps
            · have hcap_ge : 32 ≤ cap := hal_le
              let rm' : LkRtMeta :=
                { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
              rw [htagEq] at hm1
              change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 2 8) ⋆
                array64 (p + 8#64) [1#64, 1#64] ⋆ region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
              obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24)
                (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
                  LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 2 8) ⋆
                  array64 (p + 8#64) [1#64, 1#64] ⋆ R) (by omega) (by omega) (by fperm hm1)
              simp only [array64, sep_emp, BitVec.add_assoc,
                show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm2
              let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 2 8) ⋆
                region (p + 32#64) (cap - 32) ⋆ R
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) wd ⋆ FKeep, by
                  rw [bv64_off0_ae]; dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
                rw [bv64_off0_ae] at hm3
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                refine ⟨1#64, cell64 (p + 8#64) u ⋆ cell64 (p + 24#64) wd ⋆ FKeep, by
                  rw [bv64_off1_ae]; framecalc using hm3, fun m3 hm4 => ?_⟩
                rw [bv64_off1_ae] at hm4
                apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                refine ⟨wd, cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) v ⋆ FKeep, by
                  rw [bv64_sc_ae]; change (cell64 (p + 24#64) wd ⋆ _) m3; framecalc using hm4,
                  fun m4 hm5 => ?_⟩
                rw [bv64_sc_ae] at hm5; change (cell64 (p + 24#64) _ ⋆ _) m4 at hm5
                sym => fsteps; tactic =>
                  exact ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone,
                    by rw [← hdata_eq]; dsimp only [FKeep] at hm5; fperm hm5⟩
    · intro J hJ; exact ugt_max_join_ae hJ

theorem lk_level_mk_max_raw_ext_wp (Γ : Env)
    (hLD : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkLevelMkBinExtSpec 2 2251#64 xs m Q X →
      Func.wp Γ lk_level_mk_max_raw.body xs m Q X := by
  dsimp [lk_level_mk_max_raw]; rintro ⟨rt, u, v, ⟨⟩⟩ m Q X ⟨ud, vd, hU, hV, hbr⟩
  unfold Func.wp lk_level_mk_max_raw_body
  exact level_mk_bin_ext_core_wp hLD hDec hMix hMkData hAlloc hSet hSetU64 (Or.inl rfl) hU hV hbr

theorem lk_level_mk_imax_raw_ext_wp (Γ : Env)
    (hLD : Γ.Has "lk_level_data" lkLevelDataSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkLevelMkBinExtSpec 3 2267#64 xs m Q X →
      Func.wp Γ lk_level_mk_imax_raw.body xs m Q X := by
  dsimp [lk_level_mk_imax_raw]; rintro ⟨rt, u, v, ⟨⟩⟩ m Q X ⟨ud, vd, hU, hV, hbr⟩
  unfold Func.wp lk_level_mk_imax_raw_body
  exact level_mk_bin_ext_core_wp hLD hDec hMix hMkData hAlloc hSet hSetU64 (Or.inr rfl) hU hV hbr

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 LkAlgRcState
#assert_std3 rcAddList
#assert_std3 rcAddList_nil
#assert_std3 rcAddList_cons
#assert_std3 rcAddList_eval
#assert_std3 rcAddList_append
#assert_std3 rcAddList_ge_base
#assert_std3 lkRcInv_add_scalar
#assert_std3 lkRcInv_sub_scalar
#assert_std3 lkAlgRcState_mono_M
#assert_std3 lkAlgRcState_weaken_R
#assert_std3 LkHeapPin
#assert_std3 LkPinBase
#assert_std3 lkHeapPin_refl
#assert_std3 lkHeapPin_trans
#assert_std3 lkHeapPin_empty
#assert_std3 lkPinBase_empty
#assert_std3 lkHeapPin_incAtN
#assert_std3 lkHeapPin_insert_fresh
#assert_std3 lkHeapPin_decSharedAt
#assert_std3 lkPinBase_of_algRc
#assert_std3 lkAlgRcState_add_scalar
#assert_std3 lkRcAcc_alloc_steal_list
#assert_std3 lkRcAcc_alloc_steal3
#assert_std3 lkRcAcc_alloc_steal4
#assert_std3 lkAlgRc_inc
#assert_std3 lkAlgRc_dec_pin
#assert_std3 lkAlgRc_dec
#assert_std3 lkAlgRc_split_multiHeap
#assert_std3 lkAlgRc_insert_fresh_steal
#assert_std3 sfUnifiedTcInvAt_unpack_algRc
#assert_std3 lkExprMkBVarExtSpec
#assert_std3 lkExprMkBVarExtSpec_mono
#assert_std3 lk_expr_mk_bvar_ext_wp
#assert_std3 lkExprMkBinderExtSpec
#assert_std3 lkExprMkBinderExtSpec_mono
#assert_std3 lk_expr_mk_lam_ext_wp
#assert_std3 lk_expr_mk_forall_ext_wp
#assert_std3 lkExprMkLetExtSpec
#assert_std3 lkExprMkLetExtSpec_mono
#assert_std3 lk_expr_mk_let_ext_wp
#assert_std3 lkExprMkMDataExtSpec
#assert_std3 lkExprMkMDataExtSpec_mono
#assert_std3 lk_expr_mk_mdata_ext_wp
#assert_std3 lkExprMkProjExtSpec
#assert_std3 lkExprMkProjExtSpec_mono
#assert_std3 lk_expr_mk_proj_ext_wp
#assert_std3 lkLevelMkBinExtSpec
#assert_std3 lkLevelMkBinExtSpec_mono
#assert_std3 lk_level_mk_max_raw_ext_wp
#assert_std3 lk_level_mk_imax_raw_ext_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
