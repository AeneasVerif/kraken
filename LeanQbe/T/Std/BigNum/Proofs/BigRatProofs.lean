/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Std.BigNum.Proofs.BigIntProofs
public import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
public import LeanQbe.T.Std.BigNum.Proofs.BigRatOps
public import LeanQbe.T.Std.BigNum.Proofs.QDeltaOps
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Closed `BigInt` + `BigRat` + `QDelta` Module Certificate (`Std/BigNum/Proofs/BigRatProofs.lean`)

Assembles the closed whole-module soundness certificate for `bigNumMod` (`44` acyclic C0 functions:
`14` unsigned limb primitives + `16` signed `BigInt` operations + `9` `BigRat` operations + `5`
`QDelta` infinitesimal simplex operations, `0` externs, `0` exits, `<= std3`):
- `bigNumSegCert : SegCert [] bigNumMod.fns bigNumSpecs`
- `bigNumEnv`, `bigNumEnv_sat`, `bigNumMod_allFns_wf`, `bigNumMod_tableImpl`, `bigNumMod_moduleOk`
- Closed `<fn>_sound` theorems for all `14` `br_*`/`qd_*` operations
- `Rat`-typed `AtRat` corollaries linking `br_add`, `br_mul`, `br_floor` directly to Lean core `Rat`
- Concrete `Mem 64` non-vacuity witness (`nv_bigNum_nonvacuous`)
- `#assert_std3` guards on every exported certificate and soundness theorem.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.BigNum.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat
open scoped LeanQbe.T.FC

/-! ## 1. Segment Certificate & Closed `ModuleOk` for `bigNumMod` -/

@[expose] public section

/-- Canonical closed specification environment for `bigNumMod` (`44` rows). -/
abbrev bigNumEnv : Env := Env.ofTable bigNumSpecs

end

private theorem tableImpl_append {Γ : Env} {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry}
    (hlen : fs1.length = ss1.length)
    (h1 : TableImpl Γ fs1 ss1) (h2 : TableImpl Γ fs2 ss2) :
    TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2) := by
  induction fs1 generalizing ss1 with
  | nil =>
    cases ss1 with
    | nil => exact h2
    | cons _ _ => simp at hlen
  | cons f fs ih =>
    cases ss1 with
    | nil => simp at hlen
    | cons s ss => exact ⟨h1.1, ih (by simpa using hlen) h1.2⟩

private theorem allFns_append {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h1 : AllFns P fs1) (h2 : AllFns P fs2) : AllFns P (fs1 ++ fs2) := by
  induction fs1 with
  | nil => exact h2
  | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩

public section

/-- Canonical segment certificate for `bigNumMod` (`44` functions, `deps = []`). -/
theorem bigNumSegCert : SegCert [] bigNumMod.fns bigNumSpecs := by
  intro Γ hDeps hOwn
  have hBi : Γ.Sat biSpecs := sat_biSpecs_of_bigNumSpecs hOwn
  have hBiImpl : TableImpl Γ (biLimbPrims ++ biCore_fns) biSpecs :=
    biSegCert Γ hDeps hBi
  have hIsNeg := has_bi_is_neg hBi
  have hFrom := has_bi_from_i64 hBi
  have hCmp := has_bi_cmp hBi
  have hNeg := has_bi_neg hBi
  have hAdd := has_bi_add hBi
  have hSub := has_bi_sub hBi
  have hMul := has_bi_mul hBi
  have hDiv := has_bi_divmod hBi
  have hGcd := has_bi_gcd hBi
  have hNorm := has_br_normalize hOwn
  have hBrAdd := has_br_add hOwn
  have hBrSub := has_br_sub hOwn
  have hBrMul := has_br_mul hOwn
  have hBrCmp := has_br_cmp hOwn
  have hBrFloor := has_br_floor hOwn
  have hBrImpl : TableImpl Γ brCore_fns brCoreSpecs := by
    dsimp only [TableImpl, brCore_fns, brCoreSpecs]
    refine ⟨⟨⟨rfl, rfl, rfl⟩, br_normalize_wp Γ hIsNeg hNeg hGcd hDiv⟩,
      ⟨⟨rfl, rfl, rfl⟩, br_from_i64_wp Γ hFrom⟩,
      ⟨⟨rfl, rfl, rfl⟩, br_from_i64_pair_wp Γ hFrom hNorm⟩,
      ⟨⟨rfl, rfl, rfl⟩, br_add_wp Γ hAdd hMul hNorm⟩,
      ⟨⟨rfl, rfl, rfl⟩, br_sub_wp Γ hSub hMul hNorm⟩,
      ⟨⟨rfl, rfl, rfl⟩, br_mul_wp Γ hMul hNorm⟩,
      ⟨⟨rfl, rfl, rfl⟩, br_div_wp Γ hMul hNorm⟩,
      ⟨⟨rfl, rfl, rfl⟩, br_cmp_wp Γ hCmp hMul⟩,
      ⟨⟨rfl, rfl, rfl⟩, br_floor_wp Γ hDiv⟩,
      ⟨⟨rfl, rfl, rfl⟩, qd_add_wp Γ hBrAdd⟩,
      ⟨⟨rfl, rfl, rfl⟩, qd_sub_wp Γ hBrSub⟩,
      ⟨⟨rfl, rfl, rfl⟩, qd_cmp_wp Γ hBrCmp⟩,
      ⟨⟨rfl, rfl, rfl⟩, qd_mul_rat_wp Γ hBrMul⟩,
      ⟨⟨rfl, rfl, rfl⟩, qd_floor_wp Γ hIsNeg hSub hBrFloor⟩,
      trivial⟩
  change TableImpl Γ ((biLimbPrims ++ biCore_fns) ++ brCore_fns)
    ((limbPrimSpecs ++ biCoreSpecs) ++ brCoreSpecs)
  exact tableImpl_append rfl hBiImpl hBrImpl

/-- `bigNumEnv` satisfies every row of `bigNumSpecs`. -/
theorem bigNumEnv_sat : bigNumEnv.Sat bigNumSpecs :=
  Env.Sat.ofTable_self bigNumSpecs_nodup

/-- `bigNumEnv` satisfies every row of `biSpecs`. -/
theorem bigNumEnv_sat_bi : bigNumEnv.Sat biSpecs :=
  sat_biSpecs_of_bigNumSpecs bigNumEnv_sat

/-- Every function in `bigNumMod` is structurally well-formed. -/
theorem bigNumMod_allFns_wf : AllFns Fn.Wf bigNumMod.fns := by
  have hBrWf : AllFns Fn.Wf brCore_fns := by
    dsimp only [AllFns, brCore_fns]
    exact ⟨br_normalize_wf, br_from_i64_wf, br_from_i64_pair_wf, br_add_wf, br_sub_wf,
      br_mul_wf, br_div_wf, br_cmp_wf, br_floor_wf, qd_add_wf, qd_sub_wf, qd_cmp_wf,
      qd_mul_rat_wf, qd_floor_wf, trivial⟩
  exact allFns_append biMod_allFns_wf hBrWf

/-- Table implementation witness for `bigNumMod` under canonical `bigNumEnv`. -/
theorem bigNumMod_tableImpl : TableImpl bigNumEnv bigNumMod.fns bigNumSpecs :=
  bigNumSegCert bigNumEnv (Env.Sat.nil bigNumEnv) bigNumEnv_sat

/-- Whole-module soundness proof for `bigNumMod` under canonical `bigNumEnv`. -/
theorem bigNumMod_moduleOk : ModuleOk bigNumEnv bigNumMod :=
  ModuleOk.ofCanonicalSigs bigNumMod_checkAcyclic bigNumMod_allFns_wf bigNumSpecs_sigs
    (fun Γ hOwn => bigNumSegCert Γ (Env.Sat.nil Γ) hOwn)

/-- Per-function soundness lookup for any function in `bigNumMod` under `bigNumEnv`. -/
theorem bigNumMod_fn_sound {fn : Fn} (hfn : fn ∈ bigNumMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : bigNumEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp bigNumEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic bigNumMod_checkAcyclic)
    bigNumMod_tableImpl fn hfn xs m Q X hspec

/-! ## 2. Closed Per-Function Soundness Theorems (`14` `br_*` / `qd_*` Operations) -/

theorem br_normalize_sound :
    ∀ xs m Q X, brNormalizeSpec xs m Q X → Func.wp bigNumEnv br_normalize.body xs m Q X :=
  br_normalize_wp bigNumEnv (has_bi_is_neg bigNumEnv_sat_bi) (has_bi_neg bigNumEnv_sat_bi)
    (has_bi_gcd bigNumEnv_sat_bi) (has_bi_divmod bigNumEnv_sat_bi)

theorem br_from_i64_sound :
    ∀ xs m Q X, brFromI64Spec xs m Q X → Func.wp bigNumEnv br_from_i64.body xs m Q X :=
  br_from_i64_wp bigNumEnv (has_bi_from_i64 bigNumEnv_sat_bi)

theorem br_from_i64_pair_sound :
    ∀ xs m Q X, brFromI64PairSpec xs m Q X → Func.wp bigNumEnv br_from_i64_pair.body xs m Q X :=
  br_from_i64_pair_wp bigNumEnv (has_bi_from_i64 bigNumEnv_sat_bi)
    (has_br_normalize bigNumEnv_sat)

theorem br_add_sound :
    ∀ xs m Q X, brAddSpec xs m Q X → Func.wp bigNumEnv br_add.body xs m Q X :=
  br_add_wp bigNumEnv (has_bi_add bigNumEnv_sat_bi) (has_bi_mul bigNumEnv_sat_bi)
    (has_br_normalize bigNumEnv_sat)

theorem br_sub_sound :
    ∀ xs m Q X, brSubSpec xs m Q X → Func.wp bigNumEnv br_sub.body xs m Q X :=
  br_sub_wp bigNumEnv (has_bi_sub bigNumEnv_sat_bi) (has_bi_mul bigNumEnv_sat_bi)
    (has_br_normalize bigNumEnv_sat)

theorem br_mul_sound :
    ∀ xs m Q X, brMulSpec xs m Q X → Func.wp bigNumEnv br_mul.body xs m Q X :=
  br_mul_wp bigNumEnv (has_bi_mul bigNumEnv_sat_bi) (has_br_normalize bigNumEnv_sat)

theorem br_div_sound :
    ∀ xs m Q X, brDivSpec xs m Q X → Func.wp bigNumEnv br_div.body xs m Q X :=
  br_div_wp bigNumEnv (has_bi_mul bigNumEnv_sat_bi) (has_br_normalize bigNumEnv_sat)

theorem br_cmp_sound :
    ∀ xs m Q X, brCmpSpec xs m Q X → Func.wp bigNumEnv br_cmp.body xs m Q X :=
  br_cmp_wp bigNumEnv (has_bi_cmp bigNumEnv_sat_bi) (has_bi_mul bigNumEnv_sat_bi)

theorem br_floor_sound :
    ∀ xs m Q X, brFloorSpec xs m Q X → Func.wp bigNumEnv br_floor.body xs m Q X :=
  br_floor_wp bigNumEnv (has_bi_divmod bigNumEnv_sat_bi)

theorem qd_add_sound :
    ∀ xs m Q X, qdAddSpec xs m Q X → Func.wp bigNumEnv qd_add.body xs m Q X :=
  qd_add_wp bigNumEnv (has_br_add bigNumEnv_sat)

theorem qd_sub_sound :
    ∀ xs m Q X, qdSubSpec xs m Q X → Func.wp bigNumEnv qd_sub.body xs m Q X :=
  qd_sub_wp bigNumEnv (has_br_sub bigNumEnv_sat)

theorem qd_cmp_sound :
    ∀ xs m Q X, qdCmpSpec xs m Q X → Func.wp bigNumEnv qd_cmp.body xs m Q X :=
  qd_cmp_wp bigNumEnv (has_br_cmp bigNumEnv_sat)

theorem qd_mul_rat_sound :
    ∀ xs m Q X, qdMulRatSpec xs m Q X → Func.wp bigNumEnv qd_mul_rat.body xs m Q X :=
  qd_mul_rat_wp bigNumEnv (has_br_mul bigNumEnv_sat)

theorem qd_floor_sound :
    ∀ xs m Q X, qdFloorSpec xs m Q X → Func.wp bigNumEnv qd_floor.body xs m Q X :=
  qd_floor_wp bigNumEnv (has_bi_is_neg bigNumEnv_sat_bi) (has_bi_sub bigNumEnv_sat_bi)
    (has_br_floor bigNumEnv_sat)

/-! ## 3. Lean Core `Rat` (`BigRat.AtRat`) Corollaries -/

theorem br_add_atRat_sound {pool out a b : BitVec 64} {st : PoolState} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf)
    (hsLim : max (BigRat.ofRat qa).size (BigRat.ofRat qb).size ≤ brSizeLimit)
    (hfree : 20 * max (BigRat.ofRat qa).size (BigRat.ofRat qb).size + 18 ≤ st.freeLimbs)
    (hscr : 12 * max (BigRat.ofRat qa).size (BigRat.ofRat qb).size + 7 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆
      BigRat.AtRat st b qb ⋆ R) m)
    (hQ : ∀ st' m', st'.Wf → st.Extends st' →
      st'.len ≤ st.len + 20 * max (BigRat.ofRat qa).size (BigRat.ofRat qb).size + 18 →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa + qb) ⋆
       BigRat.AtRat st' a qa ⋆ BigRat.AtRat st' b qb ⋆ R) m' → Q (1#64, ()) m') :
    Func.wp bigNumEnv br_add.body (pool, out, a, b, ()) m Q X := by
  refine br_add_sound (pool, out, a, b, ()) m Q X
    ⟨st, BigRat.ofRat qa, BigRat.ofRat qb, R, hwf, hsLim, hfree, hscr, hm, ?_⟩
  intro st' m' hwf' hExt' hlen' hm'
  have hsum : (BigRat.ofRat qa).add (BigRat.ofRat qb) = BigRat.ofRat (qa + qb) := by
    have h1 := BigRat.toRat_add (BigRat.ofRat qa) (BigRat.ofRat qb)
    rw [BigRat.toRat_ofRat, BigRat.toRat_ofRat] at h1
    have h2 := congrArg BigRat.ofRat h1
    simpa [BigRat.ofRat_toRat] using h2
  rw [hsum] at hm'
  exact hQ st' m' hwf' hExt' hlen' hm'

theorem br_mul_atRat_sound {pool out a b : BitVec 64} {st : PoolState} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf)
    (hsLim : max (BigRat.ofRat qa).size (BigRat.ofRat qb).size ≤ brSizeLimit)
    (hfree : 16 * max (BigRat.ofRat qa).size (BigRat.ofRat qb).size + 12 ≤ st.freeLimbs)
    (hscr : 12 * max (BigRat.ofRat qa).size (BigRat.ofRat qb).size + 7 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆
      BigRat.AtRat st b qb ⋆ R) m)
    (hQ : ∀ st' m', st'.Wf → st.Extends st' →
      st'.len ≤ st.len + 16 * max (BigRat.ofRat qa).size (BigRat.ofRat qb).size + 12 →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa * qb) ⋆
       BigRat.AtRat st' a qa ⋆ BigRat.AtRat st' b qb ⋆ R) m' → Q (1#64, ()) m') :
    Func.wp bigNumEnv br_mul.body (pool, out, a, b, ()) m Q X := by
  refine br_mul_sound (pool, out, a, b, ()) m Q X
    ⟨st, BigRat.ofRat qa, BigRat.ofRat qb, R, hwf, hsLim, hfree, hscr, hm, ?_⟩
  intro st' m' hwf' hExt' hlen' hm'
  have hprod : (BigRat.ofRat qa).mul (BigRat.ofRat qb) = BigRat.ofRat (qa * qb) := by
    have h1 := BigRat.toRat_mul (BigRat.ofRat qa) (BigRat.ofRat qb)
    rw [BigRat.toRat_ofRat, BigRat.toRat_ofRat] at h1
    have h2 := congrArg BigRat.ofRat h1
    simpa [BigRat.ofRat_toRat] using h2
  rw [hprod] at hm'
  exact hQ st' m' hwf' hExt' hlen' hm'

theorem br_floor_atRat_sound {pool a : BitVec 64} {st : PoolState} {qa : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf)
    (hsLim : (BigRat.ofRat qa).size ≤ brSizeLimit)
    (hfree : 2 * (BigRat.ofRat qa).size + 2 ≤ st.freeLimbs)
    (hscr : 6 * (BigRat.ofRat qa).size + 1 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ BigRat.AtRat st a qa ⋆ R) m)
    (hQ : ∀ res st' m', st'.Wf → st.Extends st' →
      st'.len ≤ st.len + 2 * (BigRat.ofRat qa).size + 2 →
      res ≠ 0#64 → BigInt.Denotes st' res qa.floor →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' a qa ⋆ R) m' → Q (res, ()) m') :
    Func.wp bigNumEnv br_floor.body (pool, a, ()) m Q X := by
  refine br_floor_sound (pool, a, ()) m Q X
    ⟨st, BigRat.ofRat qa, R, hwf, hsLim, hfree, hscr, hm, ?_⟩
  intro res st' m' hwf' hExt' hlen' hne hden hm'
  have hfl : (BigRat.ofRat qa).floor = qa.floor := by
    rw [BigRat.toRat_floor, BigRat.toRat_ofRat]
  rw [hfl] at hden
  exact hQ res st' m' hwf' hExt' hlen' hne hden hm'

/-! ## 4. Concrete `Mem 64` Non-Vacuity Witness -/

/-- Non-vacuity: constructs a concrete raw 80-byte `Mem 64` buffer, initializes a `BiPool` via
`bi_pool_init`, and runs `br_from_i64_sound` end-to-end to produce `BigRat.AtRat st' out 42`. -/
theorem nv_bigNum_nonvacuous :
    let pool : BitVec 64 := 0x1000#64
    let buf : BitVec 64 := pool + 40#64
    let out : BitVec 64 := pool + 64#64
    let m0 : Mem 64 := (List.replicate 80 (0 : UInt8)).At pool
    Func.wp bigNumEnv bi_pool_init.body (pool, buf, 3#64, 1#64, ()) m0
      (fun r m1 => r = (1#64, ()) ∧
        ∃ st, st.Wf ∧ 2 ≤ st.freeLimbs ∧ (BiPool.At pool st ⋆ BigRat.Slot out) m1 ∧
        Func.wp bigNumEnv br_from_i64.body (pool, out, 42#64, ()) m1
          (fun r2 m2 => r2 = (1#64, ()) ∧
            ∃ st', st'.Wf ∧ (BiPool.At pool st' ⋆ BigRat.AtRat st' out (42 : Rat)) m2)
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only
  let pool : BitVec 64 := 0x1000#64
  let buf : BitVec 64 := pool + 40#64
  let out : BitVec 64 := pool + 64#64
  let m0 : Mem 64 := (List.replicate 80 (0 : UInt8)).At pool
  have hreg : region pool (8 * 10) m0 := ⟨List.replicate 80 (0 : UInt8), by decide, rfl⟩
  obtain ⟨xs, hxsL, harr⟩ := region_to_array64 10 (by decide) hreg
  have h5 : (xs.take 5).length = 5 := List.length_take_of_le (by omega)
  have h3 : ((xs.drop 5).take 3).length = 3 := by simp [List.length_take, List.length_drop, hxsL]
  have h2 : (xs.drop 8).length = 2 := by simp [List.length_drop, hxsL]
  have hsp : xs = xs.take 5 ++ (xs.drop 5).take 3 ++ xs.drop 8 := by
    rw [List.append_assoc, show xs.drop 8 = (xs.drop 5).drop 3 by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  rw [hsp, array64_append, array64_append, h5,
    show (xs.take 5 ++ (xs.drop 5).take 3).length = 8 by simp [h5, h3]] at harr
  rcases hhdr : xs.take 5 with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;>
    simp [hhdr] at h5
  rcases hout : xs.drop 8 with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> simp [hout] at h2
  rw [hhdr, hout] at harr
  have hslot : ∀ m', array64 (pool + BitVec.ofNat 64 (8 * 8)) [w0, w1] m' →
      BigRat.Slot out m' := by
    intro m' h
    dsimp only [array64] at h; simp only [sep_emp] at h
    have h8 : pool + BitVec.ofNat 64 (8 * 8) = out := by decide
    have h8b : out + 8 = out + 8#64 := rfl
    rw [h8, h8b] at h
    exact ⟨w0, w1, h⟩
  have hm0' : (cell64 pool p0 ⋆ cell64 (pool + 8#64) p1 ⋆ cell64 (pool + 16#64) p2 ⋆
      cell64 (pool + 24#64) p3 ⋆ cell64 (pool + 32#64) p4 ⋆
      array64 buf ((xs.drop 5).take 3) ⋆ BigRat.Slot out) m0 := by
    have h1 : (array64 pool [p0, p1, p2, p3, p4] ⋆
        array64 (pool + BitVec.ofNat 64 (8 * 5)) ((xs.drop 5).take 3) ⋆
        BigRat.Slot out) m0 := by sep_frame harr using [hslot]
    dsimp only [array64] at h1; simp only [sep_emp] at h1
    have hbuf : pool + BitVec.ofNat 64 (8 * 5) = buf := by decide
    have ha1 : pool + 8 = pool + 8#64 := rfl
    have ha2 : pool + 8#64 + 8 = pool + 16#64 := by decide
    have ha3 : pool + 16#64 + 8 = pool + 24#64 := by decide
    have ha4 : pool + 24#64 + 8 = pool + 32#64 := by decide
    rw [hbuf, ha1, ha2, ha3, ha4] at h1
    fperm h1
  refine bi_pool_init_wp bigNumEnv (pool, buf, 3#64, 1#64, ()) m0 _ _
    ⟨p0, p1, p2, p3, p4, (xs.drop 5).take 3, BigRat.Slot out,
      by rw [h3]; rfl, by rw [h3]; decide, hm0',
      fun hgt => absurd hgt (by decide), fun _ m1 hwf1 hm1 => ?_⟩
  let st1 : PoolState :=
    PoolState.mk buf 0 (((xs.drop 5).take 3).take (3 - 1))
      (buf + BitVec.ofNat 64 (8 * (3 - 1))) (((xs.drop 5).take 3).drop (3 - 1))
  have hfree1 : 2 ≤ st1.freeLimbs := by
    dsimp only [st1]; unfold PoolState.freeLimbs; simp [h3]
  refine ⟨rfl, st1, hwf1, hfree1, hm1, ?_⟩
  refine br_from_i64_sound (pool, out, 42#64, ()) m1 _ _
    ⟨st1, emp, hwf1, hfree1, by rwa [sep_emp], ?_⟩
  intro st' m2 hwf2 _ _ hm2
  rw [sep_emp] at hm2
  have h42 : BigRat.ofInt (42#64 : BitVec 64).toInt = BigRat.ofRat (42 : Rat) := rfl
  rw [h42] at hm2
  exact ⟨rfl, st', hwf2, hm2⟩

end

/-! ## 5. `<= std3` Axiom Hygiene Guards -/

#assert_std3 bigNumSegCert
#assert_std3 bigNumMod_moduleOk
#assert_std3 br_normalize_sound
#assert_std3 br_from_i64_sound
#assert_std3 br_from_i64_pair_sound
#assert_std3 br_add_sound
#assert_std3 br_sub_sound
#assert_std3 br_mul_sound
#assert_std3 br_div_sound
#assert_std3 br_cmp_sound
#assert_std3 br_floor_sound
#assert_std3 qd_add_sound
#assert_std3 qd_sub_sound
#assert_std3 qd_cmp_sound
#assert_std3 qd_mul_rat_sound
#assert_std3 qd_floor_sound
#assert_std3 br_add_atRat_sound
#assert_std3 br_mul_atRat_sound
#assert_std3 br_floor_atRat_sound
#assert_std3 nv_bigNum_nonvacuous

end LeanQbe.T.Std.BigNum.Proofs
