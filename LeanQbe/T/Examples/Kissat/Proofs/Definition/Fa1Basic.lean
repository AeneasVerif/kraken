/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.Arith

/-!
# Shared Pure Helpers for `Proofs.Definition` DFa1 (`Proofs.Definition.Fa1Basic`)

Pure BitVec, arithmetic, index-calculation, and `FidK6BufOk` preservation lemmas shared
across the DFa1 FrameCalc proofs (`0` `Proof.*` imports, `0` `Src.*` imports, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. `fidK6MaxV` BitVec 64 Equivalence -/

public theorem fidK6MaxV_bv64_eq {cap : Nat} (hlt : cap < 2 ^ 64) :
    let cap64 := BitVec.ofNat 64 cap
    let r64 : BitVec 64 :=
      if cap64 < 16384#64 then 0#64
      else if 524288#64 ≤ cap64 then 8192#64
      else
        let raw := ((cap64 - 4224#64) / 64#64) &&& 0xFFFFFFFFFFFFFFC0#64
        if raw < 256#64 then 256#64 else if 8192#64 < raw then 8192#64 else raw
    r64 = BitVec.ofNat 64 (fidK6MaxV cap) := by
  grind [fidK6MaxV]

/-! ## 2. BitVec & Arithmetic Helpers -/

public theorem fa1_bv32_lshr1 (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  grind

public theorem fa1_bv32_shl1 {x : BitVec 32} (hx : 2 * x.toNat < 2 ^ 32) :
    (x <<< 1#32).toNat = 2 * x.toNat := by
  grind

public theorem fa1_bv32_shl2 {x : BitVec 32} (hx : 4 * x.toNat < 2 ^ 32) :
    (x <<< 2#32).toNat = 4 * x.toNat := by
  grind

public theorem fa1_bv32_shl1_or1 {x : BitVec 32} (hx : 2 * x.toNat + 1 < 2 ^ 32) :
    ((x <<< 1#32) ||| 1#32).toNat = 2 * x.toNat + 1 := by
  have : 2 * x.toNat ||| 1 = 2 * x.toNat + 1 :=
    (Nat.two_pow_add_eq_or_of_lt (i := 1) (by omega) x.toNat).symm
  grind

public theorem fa1_bv32_xor1_toNat (l : BitVec 32) :
    (l ^^^ 1#32).toNat = l.toNat + 1 - 2 * (l.toNat % 2) :=
  Nat.eq_of_testBit_eq fun i => by cases i <;> grind

public theorem fa1_bv32_xor1_lt {n : Nat} (l : BitVec 32) (hl : l.toNat < 2 * n) :
    (l ^^^ 1#32).toNat < 2 * n := by
  grind [fa1_bv32_xor1_toNat]

public theorem fa1_bv32_add1 {x : BitVec 32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  grind

public theorem fa1_bv32_sub1 {x : BitVec 32} (hx : 0 < x.toNat) :
    (x - 1#32).toNat = x.toNat - 1 := by
  grind

public theorem fa1_bv32_and_ffff (x : BitVec 32) :
    (x &&& 0xFFFF#32).toNat = x.toNat % 65536 := by
  grind

public theorem fa1_bv32_and_ffff_le (x : BitVec 32) :
    (x &&& 0xFFFF#32).toNat ≤ 65535 := by
  grind

public theorem fa1_bv32_and_litMask (x : BitVec 32) :
    (x &&& 0x7FFFFFFF#32).toNat = x.toNat % 2 ^ 31 := by
  grind

public theorem fa1_slot_xor1_lt (w : BitVec 32) :
    ((w &&& 1#32) ^^^ 1#32).toNat < 2 := by
  grind [fa1_bv32_xor1_toNat]

public theorem fa1_arr32_mul4_div4 (idx : BitVec 32) :
    (idx.setWidth 64 * 4#64).toNat / 4 = idx.toNat := by
  grind

public theorem fa1_k6_off_k (mv : BitVec 32) {k : Nat}
    (hmv : mv.toNat ≤ 8192) (hk : k ≤ 47) :
    (4224#32 + BitVec.ofNat 32 k * mv).toNat = 4224 + k * mv.toNat := by
  have := Nat.mul_le_mul hk hmv; grind

public theorem fa1_k6_off_add (mv : BitVec 32) {k : Nat} (x : BitVec 32)
    (hmv : mv.toNat ≤ 8192) (hk : k ≤ 47) (hx : x.toNat < 2 ^ 30) :
    (4224#32 + BitVec.ofNat 32 k * mv + x).toNat = 4224 + k * mv.toNat + x.toNat := by
  have := Nat.mul_le_mul hk hmv; grind

public theorem fa1_k6_off_add2 (mv x y : BitVec 32) {k : Nat}
    (hmv : mv.toNat ≤ 8192) (hk : k ≤ 47) (hxy : x.toNat + y.toNat < 2 ^ 30) :
    (4224#32 + BitVec.ofNat 32 k * mv + x + y).toNat =
      4224 + k * mv.toNat + x.toNat + y.toNat := by
  have := Nat.mul_le_mul hk hmv; grind

/-! ## 3. Pure `DefK6Inv` Congruence, Pigeonhole, Watch, Assign, & Backtrack Lemmas -/

public theorem fa1_nat_xor1_eq (l : Nat) : l ^^^ 1 = l + 1 - 2 * (l % 2) :=
  Nat.eq_of_testBit_eq fun i => by cases i <;> grind

public theorem fa1_nat_xor1_inv (l : Nat) : (l ^^^ 1) ^^^ 1 = l := by
  have h1 := fa1_nat_xor1_eq l; have h2 := fa1_nat_xor1_eq (l ^^^ 1); omega

public theorem fa1_nat_xor1_div2 (l : Nat) : (l ^^^ 1) / 2 = l / 2 := by
  have h := fa1_nat_xor1_eq l; omega

public theorem fa1_nat_xor1_lt {l n : Nat} (h : l < 2 * n) : l ^^^ 1 < 2 * n := by
  have h1 := fa1_nat_xor1_eq l; omega

public theorem fa1_evalLitVal_xor1 (β : Nat → Bool) (l : Nat) :
    Ref.evalLitVal β (l ^^^ 1) = !Ref.evalLitVal β l := by
  have h1 := fa1_nat_xor1_eq l
  have hdiv : (l ^^^ 1) / 2 = l / 2 := by omega
  have hmod : (l ^^^ 1) % 2 = 1 - l % 2 := by omega
  simp only [Ref.evalLitVal, Ref.litVar, Ref.litSign, hdiv, hmod]
  cases β (l / 2) <;> (have : l % 2 = 0 ∨ l % 2 = 1 := by omega) <;> rcases this with h | h <;>
    simp [h]

public theorem fa1_nodup_lt_length_le :
    ∀ {n : Nat} {L : List Nat}, L.Nodup → (∀ x ∈ L, x < n) → L.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x (List.mem_cons_self ..)) (by omega)
  | n + 1, L, hnd, hlt => by
    let L' := L.filter (· != n)
    have hnd' : L'.Nodup := hnd.filter _
    have hlt' : ∀ x ∈ L', x < n := fun x hx => by
      have ⟨hm, hne⟩ := List.mem_filter.mp hx
      have hx1 := hlt x hm
      have hne' : x ≠ n := by simpa using hne
      omega
    have ih := fa1_nodup_lt_length_le hnd' hlt'
    have hcnt : (L.filter (· == n)).length ≤ 1 := by
      clear ih hlt' hnd' L' hlt
      induction L with
      | nil => simp
      | cons a tl ihL =>
        rw [List.nodup_cons] at hnd
        by_cases ha : a = n
        · subst ha
          have h0 : (tl.filter (· == a)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro x hx; simp only [beq_iff_eq]; exact fun h => hnd.1 (h ▸ hx)
          simp [h0]
        · simp [ha, ihL hnd.2]
    have hsum : L.length = (L.filter (· == n)).length + L'.length := by
      clear ih hcnt hlt' hnd' hlt hnd
      induction L with
      | nil => simp [L']
      | cons a tl ihL =>
        by_cases ha : a = n <;> simp [L', ha] at ihL ⊢ <;> omega
    omega

public theorem fa1_nodup_range_map {f : Nat → Nat} :
    ∀ {n : Nat}, (∀ i j, i < j → j < n → f i ≠ f j) → ((List.range n).map f).Nodup
  | 0, _ => by simp
  | n + 1, hinj => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨fa1_nodup_range_map fun i j hij hj => hinj i j hij (by omega),
      by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb
    rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact hinj i n hi (Nat.lt_succ_self n)

public theorem dk6_te_lt_nv_of_unass {scr : List (BitVec 32)} {k : Nat} {lit : Nat}
    (htr : DefK6TrailOkAt scr k)
    (hlit : lit < 2 * (scr[fkhNv]?.getD 0#32).toNat)
    (hun : scr[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + lit]?.getD 0#32 = 0#32) :
    (scr[fkhTrlEnd]?.getD 0#32).toNat < (scr[fkhNv]?.getD 0#32).toNat := by
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nv := (scr[fkhNv]?.getD 0#32).toNat
  let te := (scr[fkhTrlEnd]?.getD 0#32).toNat
  let vs := (List.range te).map fun i => (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2
  have hvs_nd : vs.Nodup :=
    fa1_nodup_range_map fun i j hij hj => (htr.2.2.2.2.2.2.1 i j hij hj).1
  have hnotmem : lit / 2 ∉ vs := by
    intro hm
    rcases List.mem_map.mp hm with ⟨i, hi, heq⟩
    rw [List.mem_range] at hi
    exact ((htr.2.2.2.2.1 lit hlit).mpr ⟨i, hi, heq⟩) hun
  have hnd : (lit / 2 :: vs).Nodup := List.nodup_cons.mpr ⟨hnotmem, hvs_nd⟩
  have hlt : ∀ x ∈ lit / 2 :: vs, x < nv := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · omega
    · rcases List.mem_map.mp hm with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      have h1 := (htr.2.2.2.2.2.1 i hi).1
      dsimp only [mv, nv] at h1 ⊢; omega
  have hle := fa1_nodup_lt_length_le hnd hlt
  simp only [List.length_cons, List.length_map, List.length_range, vs] at hle
  omega

public theorem dk6_getElem_eq_of_eq {scr scr' : List (BitVec 32)} {i : Nat}
    (h : scr'[i]? = scr[i]?) : scr'[i]?.getD 0#32 = scr[i]?.getD 0#32 := by rw [h]

public theorem dk6_clauses_congr {scr scr' : List (BitVec 32)}
    (hmv : scr'[fkhMaxV]? = scr[fkhMaxV]?)
    (hnv : scr'[fkhNv]? = scr[fkhNv]?)
    (hnc : scr'[fkhNc]? = scr[fkhNc]?)
    (honc : scr'[fkhOrigNc]? = scr[fkhOrigNc]?)
    (halen : scr'[fkhAlen]? = scr[fkhAlen]?)
    (hcl : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? ∧
      scr'[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? ∧
      scr'[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]?)
    (har : ∀ k < (scr[fkhAlen]?.getD 0#32).toNat,
      scr'[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]? =
        scr[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]?)
    (hc : DefK6ClausesOk scr) : DefK6ClausesOk scr' := by
  have hmv' : (scr'[fkhMaxV]?.getD 0#32).toNat = (scr[fkhMaxV]?.getD 0#32).toNat := by rw [hmv]
  have hnv' : (scr'[fkhNv]?.getD 0#32).toNat = (scr[fkhNv]?.getD 0#32).toNat := by rw [hnv]
  have hnc' : (scr'[fkhNc]?.getD 0#32).toNat = (scr[fkhNc]?.getD 0#32).toNat := by rw [hnc]
  have honc' : (scr'[fkhOrigNc]?.getD 0#32).toNat = (scr[fkhOrigNc]?.getD 0#32).toNat := by
    rw [honc]
  have halen' : (scr'[fkhAlen]?.getD 0#32).toNat = (scr[fkhAlen]?.getD 0#32).toNat := by rw [halen]
  have hoff : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6Off scr' cid = dk6Off scr cid :=
    fun cid h => by dsimp only [dk6Off]; rw [hmv', (hcl cid h).1]
  have hmeta : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6Meta scr' cid = dk6Meta scr cid :=
    fun cid h => by dsimp only [dk6Meta]; rw [hmv', (hcl cid h).2.1]
  have hsz : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' cid = dk6Sz scr cid :=
    fun cid h => by dsimp only [dk6Sz]; rw [hmeta cid h]
  have haux : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6Aux scr' cid = dk6Aux scr cid :=
    fun cid h => by dsimp only [dk6Aux]; rw [hmv', (hcl cid h).2.2]
  have hend : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6End scr' cid = dk6End scr cid :=
    fun cid h => by dsimp only [dk6End]; rw [hoff cid h, hsz cid h, hmeta cid h, haux cid h]
  have hlit : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr cid,
      dk6Lit scr' cid k = dk6Lit scr cid k := fun cid h k hk => by
    have hlt := (hc.2.2.1 cid h).1
    have hka : dk6Off scr cid + k < (scr[fkhAlen]?.getD 0#32).toNat := by
      unfold dk6End at hlt; split at hlt <;> omega
    dsimp only [dk6Lit]
    rw [hmv', hoff cid h]
    have heq : 4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + dk6Off scr cid + k =
        4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + (dk6Off scr cid + k) := by omega
    rw [heq, har _ hka]
  have hant : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6IsLrn scr cid →
      ∀ j < dk6Aux scr cid, dk6Ant scr' cid j = dk6Ant scr cid j := fun cid h hlrn j hj => by
    have hlt := (hc.2.2.1 cid h).1
    have hka : dk6Off scr cid + dk6Sz scr cid + j < (scr[fkhAlen]?.getD 0#32).toNat := by
      unfold dk6End at hlt
      split at hlt
      · omega
      · exact absurd hlrn ‹_›
    dsimp only [dk6Ant]
    rw [hmv', hoff cid h, hsz cid h]
    have heq : 4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + dk6Off scr cid + dk6Sz scr cid + j =
        4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + (dk6Off scr cid + dk6Sz scr cid + j) := by
      omega
    rw [heq, har _ hka]
  have hsat : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, ∀ β,
      dk6Sat β scr' cid ↔ dk6Sat β scr cid := fun cid h β => by
    simp only [dk6Sat, hsz cid h]
    exact exists_congr fun k => and_congr_right fun hk => by rw [hlit cid h k hk]
  dsimp only [DefK6ClausesOk]
  rw [hmv', hnv', hnc', honc', halen']
  refine ⟨hc.1, hc.2.1, fun cid h => ?_, fun c1 c2 h12 h2 => ?_⟩
  · have hci := hc.2.2.1 cid h
    rw [hend cid h, hsz cid h]
    refine ⟨hci.1, fun k hk => by rw [hlit cid h k hk]; exact hci.2.1 k hk, ?_, ?_⟩
    · simp only [dk6IsLrn, hmeta cid h]; exact hci.2.2.1
    · intro hlrn'
      have hlrn : dk6IsLrn scr cid := by simpa only [dk6IsLrn, hmeta cid h] using hlrn'
      rw [haux cid h]
      refine ⟨fun j hj => by rw [hant cid h hlrn j hj]; exact (hci.2.2.2 hlrn).1 j hj, ?_⟩
      intro β hβ
      rw [hsat cid h]
      apply (hci.2.2.2 hlrn).2 β
      intro j hj
      have hlt := (hci.2.2.2 hlrn).1 j hj
      have := hβ j hj
      rwa [hant cid h hlrn j hj, hsat _ (Nat.lt_trans hlt h)] at this
  · rw [hend c1 (Nat.lt_trans h12 h2), hoff c2 h2]
    exact hc.2.2.2 c1 c2 h12 h2

public theorem dk6_units_congr {scr scr' : List (BitVec 32)}
    (hmv : scr'[fkhMaxV]? = scr[fkhMaxV]?)
    (hnc : (scr[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat)
    (hnu : scr'[fkhNunits]? = scr[fkhNunits]?)
    (huni : ∀ ui < (scr[fkhNunits]?.getD 0#32).toNat,
      scr'[4224 + 41 * (scr[fkhMaxV]?.getD 0#32).toNat + ui]? =
        scr[4224 + 41 * (scr[fkhMaxV]?.getD 0#32).toNat + ui]?)
    (hmeta : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      (scr'[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]?.getD 0#32 &&& 0xFFFF#32) =
        (scr[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]?.getD 0#32 &&& 0xFFFF#32))
    (hu : DefK6UnitsOk scr) : DefK6UnitsOk scr' := by
  have hmv' : (scr'[fkhMaxV]?.getD 0#32).toNat = (scr[fkhMaxV]?.getD 0#32).toNat := by rw [hmv]
  have hnu' : (scr'[fkhNunits]?.getD 0#32).toNat = (scr[fkhNunits]?.getD 0#32).toNat := by rw [hnu]
  dsimp only [DefK6UnitsOk]
  rw [hmv', hnu']
  refine ⟨hu.1, fun ui hui => ?_⟩
  rw [huni ui hui]
  have ⟨hlt, hsz⟩ := hu.2 ui hui
  refine ⟨Nat.lt_of_lt_of_le hlt hnc, ?_⟩
  dsimp only [dk6Sz, dk6Meta]
  rw [hmv', hmeta _ hlt]
  exact hsz

public theorem dk6_wchain_congr {scr scr' : List (BitVec 32)} {mv : Nat}
    {head : BitVec 32} {ws : List Nat}
    (hwn : ∀ w ∈ ws, scr'[4224 + 13 * mv + w]? = scr[4224 + 13 * mv + w]?)
    (hc : DefK6WChain scr mv head ws) : DefK6WChain scr' mv head ws := by
  induction hc with
  | nil => exact .nil
  | cons hw hrest ih =>
    refine .cons hw ?_
    rw [hwn _ (List.mem_cons_self ..)]
    exact ih fun w hw' => hwn w (List.mem_cons_of_mem _ hw')

public theorem dk6_watches_congr {scr scr' : List (BitVec 32)} {chains : List (List Nat)}
    (hmv : scr'[fkhMaxV]? = scr[fkhMaxV]?)
    (hnv : scr'[fkhNv]? = scr[fkhNv]?)
    (hnc : (scr[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat)
    (hwh : ∀ l < 2 * (scr[fkhNv]?.getD 0#32).toNat,
      scr'[4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat + l]? =
        scr[4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat + l]? ∧
      scr'[4224 + 45 * (scr[fkhMaxV]?.getD 0#32).toNat + l]? =
        scr[4224 + 45 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?)
    (hwn : ∀ w < 2 * (scr[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 13 * (scr[fkhMaxV]?.getD 0#32).toNat + w]? =
        scr[4224 + 13 * (scr[fkhMaxV]?.getD 0#32).toNat + w]? ∧
      scr'[4224 + 21 * (scr[fkhMaxV]?.getD 0#32).toNat + w]? =
        scr[4224 + 21 * (scr[fkhMaxV]?.getD 0#32).toNat + w]?)
    (hcl : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      dk6Sz scr' cid = dk6Sz scr cid ∧
      (2 ≤ dk6Sz scr cid →
        dk6Lit scr' cid 0 = dk6Lit scr cid 0 ∧ dk6Lit scr' cid 1 = dk6Lit scr cid 1))
    (hw : DefK6WatchesOkWith scr chains) : DefK6WatchesOkWith scr' chains := by
  have hmv' : (scr'[fkhMaxV]?.getD 0#32).toNat = (scr[fkhMaxV]?.getD 0#32).toNat := by rw [hmv]
  have hnv' : (scr'[fkhNv]?.getD 0#32).toNat = (scr[fkhNv]?.getD 0#32).toNat := by rw [hnv]
  dsimp only [DefK6WatchesOkWith]
  rw [hmv', hnv']
  refine ⟨hw.1, hw.2.1, fun l hl => ?_, fun l hl w hmem => ?_,
    fun l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv => ?_⟩
  · have ⟨hch, htl⟩ := hw.2.2.1 l hl
    rw [(hwh l hl).1, (hwh l hl).2]
    exact ⟨dk6_wchain_congr (fun w hmem => (hwn w (hw.2.2.2.1 l hl w hmem).1).1) hch, htl⟩
  · have hw' := hw.2.2.2.1 l hl w hmem
    have hcid : w / 2 < (scr[fkhNc]?.getD 0#32).toNat := by omega
    have ⟨hsz, hlits⟩ := hcl (w / 2) hcid
    have ⟨hl0, hl1⟩ := hlits hw'.2.1
    rw [hsz, hl0, hl1, (hwn w hw'.1).2]
    exact ⟨by omega, hw'.2.1, hw'.2.2.1, hw'.2.2.2⟩
  · have hw1' := hw.2.2.2.1 l1 hl1 w1 hw1
    have hcid : w1 / 2 < (scr[fkhNc]?.getD 0#32).toNat := by omega
    have ⟨_, hlits⟩ := hcl (w1 / 2) hcid
    have ⟨hl0, hl1'⟩ := hlits hw1'.2.1
    rw [hl0, hl1']
    exact hw.2.2.2.2 l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv

public theorem dk6_trail_congr {scr scr' : List (BitVec 32)} {k : Nat}
    (hmv : scr'[fkhMaxV]? = scr[fkhMaxV]?)
    (hnv : scr'[fkhNv]? = scr[fkhNv]?)
    (hnc : (scr[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat)
    (hlvl : scr'[fkhLvl]? = scr[fkhLvl]?)
    (hte : scr'[fkhTrlEnd]? = scr[fkhTrlEnd]?)
    (hinc : scr'[fkhIncons]? = scr[fkhIncons]?)
    (hvar : ∀ v < (scr[fkhNv]?.getD 0#32).toNat,
      scr'[4224 + v]? = scr[4224 + v]? ∧
      scr'[4224 + (scr[fkhMaxV]?.getD 0#32).toNat + v]? =
        scr[4224 + (scr[fkhMaxV]?.getD 0#32).toNat + v]?)
    (htrl : ∀ i < (scr[fkhTrlEnd]?.getD 0#32).toNat,
      scr'[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + i]? =
        scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + i]?)
    (hval : ∀ l < 2 * (scr[fkhNv]?.getD 0#32).toNat,
      scr'[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]? =
        scr[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?)
    (hcl : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      dk6Sz scr' cid = dk6Sz scr cid ∧
      (∀ j < dk6Sz scr cid, ∃ j' < dk6Sz scr cid, dk6Lit scr' cid j = dk6Lit scr cid j') ∧
      (∀ l, (∃ m < dk6Sz scr cid, dk6Lit scr cid m = l) →
        ∃ m' < dk6Sz scr' cid, dk6Lit scr' cid m' = l))
    (ht : DefK6TrailOkAt scr k) : DefK6TrailOkAt scr' k := by
  have hmv' : (scr'[fkhMaxV]?.getD 0#32).toNat = (scr[fkhMaxV]?.getD 0#32).toNat := by rw [hmv]
  have hnv' : (scr'[fkhNv]?.getD 0#32).toNat = (scr[fkhNv]?.getD 0#32).toNat := by rw [hnv]
  have hlvl' : (scr'[fkhLvl]?.getD 0#32).toNat = (scr[fkhLvl]?.getD 0#32).toNat := by rw [hlvl]
  have hte' : (scr'[fkhTrlEnd]?.getD 0#32).toNat = (scr[fkhTrlEnd]?.getD 0#32).toNat := by rw [hte]
  have hinc' : scr'[fkhIncons]?.getD 0xFFFFFFFF#32 = scr[fkhIncons]?.getD 0xFFFFFFFF#32 := by
    rw [hinc]
  dsimp only [DefK6TrailOkAt]
  rw [hmv', hnv', hlvl', hte', hinc']
  refine ⟨ht.1, ht.2.1, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun i hi => ?_,
    fun i j hij hj => ?_, fun v hv => ?_, fun i j hji hi => ?_, fun i hi => ?_, fun hne => ?_⟩
  · rw [hval l hl]; exact ht.2.2.1 l hl
  · rw [hval l hl, hval (l ^^^ 1) (fa1_nat_xor1_lt hl)]; exact ht.2.2.2.1 l hl
  · rw [hval l hl]
    exact (ht.2.2.2.2.1 l hl).trans (exists_congr fun i => and_congr_right fun hi => by
      rw [htrl i hi])
  · rw [htrl i hi]
    have hi0 := ht.2.2.2.2.2.1 i hi
    have hl0 := hi0.1
    rw [hval _ hl0, hval _ (fa1_nat_xor1_lt hl0), (hvar _ (by omega)).1]
    exact hi0
  · rw [htrl i (Nat.lt_trans hij hj), htrl j hj]
    have hli := (ht.2.2.2.2.2.1 i (Nat.lt_trans hij hj)).1
    have hlj := (ht.2.2.2.2.2.1 j hj).1
    rw [(hvar _ (by omega)).1, (hvar _ (by omega)).1]
    exact ht.2.2.2.2.2.2.1 i j hij hj
  · rw [hval (2 * v) (by omega), (hvar v hv).1, (hvar v hv).2]
    exact ht.2.2.2.2.2.2.2.1 v hv
  · rw [htrl i hi, htrl j (Nat.lt_trans hji hi)]
    have hli := (ht.2.2.2.2.2.1 i hi).1
    have hlj := (ht.2.2.2.2.2.1 j (Nat.lt_trans hji hi)).1
    rw [(hvar _ (by omega)).1, (hvar _ (by omega)).1, (hvar _ (by omega)).2]
    exact ht.2.2.2.2.2.2.2.2.1 i j hji hi
  · rw [htrl i hi]
    have hli := (ht.2.2.2.2.2.1 i hi).1
    rw [(hvar _ (by omega)).1, (hvar _ (by omega)).2]
    rcases ht.2.2.2.2.2.2.2.2.2.1 i hi with hdec | ⟨hrlt, hmem, hoth⟩
    · exact Or.inl hdec
    · right
      have ⟨hsz, hfwd, hrev⟩ := hcl _ hrlt
      refine ⟨Nat.lt_of_lt_of_le hrlt hnc, hrev _ hmem, ?_⟩
      intro k0 hk0 hne'
      rw [hsz] at hk0
      rcases hfwd k0 hk0 with ⟨k1, hk1, hlk⟩
      rw [hlk] at hne' ⊢
      rcases hoth k1 hk1 hne' with ⟨j, hji, hj⟩
      exact ⟨j, hji, by rw [htrl j (Nat.lt_trans hji hi)]; exact hj⟩
  · have ⟨hielt, hiall⟩ := ht.2.2.2.2.2.2.2.2.2.2 hne
    have ⟨hsz, hfwd, _⟩ := hcl _ hielt
    refine ⟨Nat.lt_of_lt_of_le hielt hnc, fun k0 hk0 => ?_⟩
    rw [hsz] at hk0
    rcases hfwd k0 hk0 with ⟨k1, hk1, hlk⟩
    rw [hlk]
    rcases hiall k1 hk1 with ⟨i, hi, hti, hl0⟩
    have hli := (ht.2.2.2.2.2.1 i hi).1
    have hdv : dk6Lit scr (scr[fkhIncons]?.getD 0xFFFFFFFF#32).toNat k1 / 2 =
        (scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + i]?.getD 0#32).toNat / 2 := by
      rw [hti, fa1_nat_xor1_div2]
    refine ⟨i, hi, by rw [htrl i hi]; exact hti, ?_⟩
    rw [(hvar _ (by omega)).1]; exact hl0

public theorem dk6_flagsClean_congr {scr scr' : List (BitVec 32)}
    (hmv : scr'[fkhMaxV]? = scr[fkhMaxV]?)
    (hnv : scr'[fkhNv]? = scr[fkhNv]?)
    (hfl : ∀ v < (scr[fkhNv]?.getD 0#32).toNat,
      (scr'[4224 + 6 * (scr[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) =
        (scr[4224 + 6 * (scr[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32))
    (hc : DefK6FlagsClean scr) : DefK6FlagsClean scr' := by
  dsimp only [DefK6FlagsClean] at hc ⊢
  rw [hmv, hnv]
  intro v hv; rw [hfl v hv]; exact hc v hv

public theorem dk6_origPres_refl (scr : List (BitVec 32)) : DefK6OrigPres scr scr :=
  ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl, fun k hk => ⟨k, hk, rfl⟩⟩⟩

public theorem dk6_origPres_trans {s1 s2 s3 : List (BitVec 32)}
    (h12 : DefK6OrigPres s1 s2) (h23 : DefK6OrigPres s2 s3) : DefK6OrigPres s1 s3 := by
  refine ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, fun cid hcid => ?_⟩
  have hcid2 : cid < (s2[fkhOrigNc]?.getD 0#32).toNat := by rw [h12.1]; exact hcid
  have ⟨ha1, hs1, hl1⟩ := h12.2.2 cid hcid
  have ⟨ha2, hs2, hl2⟩ := h23.2.2 cid hcid2
  refine ⟨ha2.trans ha1, hs2.trans hs1, fun k hk => ?_⟩
  rcases hl1 k hk with ⟨k1, hk1, heq1⟩
  rcases hl2 k1 hk1 with ⟨k2, hk2, heq2⟩
  exact ⟨k2, hk2, heq2.trans heq1⟩

public theorem dk6_inv_of_set_ticks {scr : List (BitVec 32)} {tk : BitVec 32}
    (hok : FidK6BufOk scr) (hinv : DefK6Inv scr) :
    DefK6Inv (scr.set fkhTicks tk) ∧ DefK6OrigPres scr (scr.set fkhTicks tk) := by
  have hne : ∀ idx, idx ≠ fkhTicks → (scr.set fkhTicks tk)[idx]? = scr[idx]? :=
    fun _ h => List.getElem?_set_ne h.symm
  have hcl_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      (scr.set fkhTicks tk)[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? ∧
      (scr.set fkhTicks tk)[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? ∧
      (scr.set fkhTicks tk)[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? :=
    fun cid _ => ⟨hne _ (by unfold fkhTicks; omega), hne _ (by unfold fkhTicks; omega),
      hne _ (by unfold fkhTicks; omega)⟩
  have har_eq : ∀ k, (scr.set fkhTicks tk)[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]? =
      scr[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]? :=
    fun _ => hne _ (by unfold fkhTicks; omega)
  have hsz_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      dk6Sz (scr.set fkhTicks tk) cid = dk6Sz scr cid := fun cid h => by
    dsimp only [dk6Sz, dk6Meta]; rw [hne fkhMaxV (by decide), (hcl_eq cid h).2.1]
  have hlit_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, ∀ k,
      dk6Lit (scr.set fkhTicks tk) cid k = dk6Lit scr cid k := fun cid h k => by
    dsimp only [dk6Lit, dk6Off]; rw [hne fkhMaxV (by decide), (hcl_eq cid h).1]
    have : 4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat +
        (scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]?.getD 0#32).toNat + k ≠
        fkhTicks := by unfold fkhTicks; omega
    exact congrArg (fun o => (o.getD 0#32).toNat) (hne _ this)
  have hbuf' : FidK6BufOk (scr.set fkhTicks tk) :=
    fidK6BufOk_of_pres hok List.length_set (hne fkhMaxV (by decide)) (hne fkhNc (by decide))
      (hne fkhAlen (by decide)) (hne fkhAcap (by decide))
      (fun cid h => ⟨(hcl_eq cid h).1, by rw [(hcl_eq cid h).2.1], by rw [(hcl_eq cid h).2.1],
        (hcl_eq cid h).2.2⟩)
  refine ⟨⟨hbuf',
    dk6_clauses_congr (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
      (hne _ (by decide)) (hne _ (by decide)) hcl_eq (fun k _ => har_eq k) hinv.2.1,
    dk6_units_congr (hne _ (by decide))
      (by rw [hne fkhNc (by decide)]; exact Nat.le_refl _) (hne _ (by decide))
      (fun _ _ => hne _ (by unfold fkhTicks; omega))
      (fun cid h => by rw [(hcl_eq cid h).2.1]) hinv.2.2.1,
    let ⟨chs, hch⟩ := hinv.2.2.2.1
    ⟨chs, dk6_watches_congr (hne _ (by decide)) (hne _ (by decide))
      (by rw [hne fkhNc (by decide)]; exact Nat.le_refl _)
      (fun _ _ => ⟨hne _ (by unfold fkhTicks; omega), hne _ (by unfold fkhTicks; omega)⟩)
      (fun _ _ => ⟨hne _ (by unfold fkhTicks; omega), hne _ (by unfold fkhTicks; omega)⟩)
      (fun cid h => ⟨hsz_eq cid h, fun _ => ⟨hlit_eq cid h 0, hlit_eq cid h 1⟩⟩) hch⟩,
    dk6_trail_congr (hne _ (by decide)) (hne _ (by decide))
      (by rw [hne fkhNc (by decide)]; exact Nat.le_refl _)
      (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
      (fun _ _ => ⟨hne _ (by unfold fkhTicks; omega), hne _ (by unfold fkhTicks; omega)⟩)
      (fun _ _ => hne _ (by unfold fkhTicks; omega))
      (fun _ _ => hne _ (by unfold fkhTicks; omega))
      (fun cid h => ⟨hsz_eq cid h, fun j hj => ⟨j, hj, hlit_eq cid h j⟩, fun l ⟨m, hm, hlm⟩ =>
        ⟨m, by rw [hsz_eq cid h]; exact hm, by rw [hlit_eq cid h m]; exact hlm⟩⟩)
      hinv.2.2.2.2.1,
    dk6_flagsClean_congr (hne _ (by decide)) (hne _ (by decide))
      (fun _ _ => by rw [hne _ (by unfold fkhTicks; omega)]) hinv.2.2.2.2.2⟩,
    ⟨hne fkhOrigNc (by decide), hne fkhMaxV (by decide), fun cid hcid => by
      have hcid_nc : cid < (scr[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hcid hinv.2.1.2.1
      refine ⟨by dsimp only [dk6Aux]; rw [hne fkhMaxV (by decide), (hcl_eq cid hcid_nc).2.2],
        hsz_eq cid hcid_nc, fun k hk => ⟨k, by rw [hsz_eq cid hcid_nc]; exact hk,
          hlit_eq cid hcid_nc k⟩⟩⟩⟩

public theorem dk6_inv_of_mtf {scr scr' : List (BitVec 32)}
    (hinv : DefK6Inv scr) (hlen : scr'.length = scr.length)
    (hpres : ∀ idx < scr.length,
      (idx < 4200 ∨ idx = 4202 ∨ (4204 ≤ idx ∧ idx < 4224 + 2 * (scr[fkhMaxV]?.getD 0#32).toNat) ∨
        4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      scr'[idx]? = scr[idx]?) :
    DefK6Inv scr' ∧ DefK6OrigPres scr scr' := by
  have hok := hinv.1
  have hmv_lo := fidK6BufOk_mv_lo hok
  have hfit := fidK6BufOk_fit hok
  have hlo : ∀ idx < 4200, scr'[idx]? = scr[idx]? :=
    fun idx h => hpres idx (by omega) (Or.inl h)
  have hmid : ∀ idx, 4204 ≤ idx → idx < 4224 + 2 * (scr[fkhMaxV]?.getD 0#32).toNat →
      scr'[idx]? = scr[idx]? :=
    fun idx h1 h2 => hpres idx (by omega) (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  have hhi : ∀ idx, 4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ idx → idx < scr.length →
      scr'[idx]? = scr[idx]? :=
    fun idx h1 h2 => hpres idx h2 (Or.inr (Or.inr (Or.inr h1)))
  have hcl_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? ∧
      scr'[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? ∧
      scr'[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? := fun cid h => by
    have hnc_le := hok.2.2.2.2.1
    exact ⟨hhi _ (by omega) (by omega), hhi _ (by omega) (by omega), hhi _ (by omega) (by omega)⟩
  have har_eq : ∀ k < (scr[fkhAlen]?.getD 0#32).toNat,
      scr'[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]? =
        scr[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]? := fun k hk => by
    have hal := hok.2.2.2.2.2.1
    exact hhi _ (by omega) (by omega)
  have hsz_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' cid = dk6Sz scr cid :=
    fun cid h => by
      dsimp only [dk6Sz, dk6Meta]
      rw [hmid fkhMaxV (by decide) (by unfold fkhMaxV; omega), (hcl_eq cid h).2.1]
  have hlit_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr cid,
      dk6Lit scr' cid k = dk6Lit scr cid k := fun cid h k hk => by
    have hlt := (hinv.2.1.2.2.1 cid h).1
    have hka : dk6Off scr cid + k < (scr[fkhAlen]?.getD 0#32).toNat := by
      unfold dk6End at hlt; split at hlt <;> omega
    dsimp only [dk6Lit, dk6Off]
    rw [hmid fkhMaxV (by decide) (by unfold fkhMaxV; omega), (hcl_eq cid h).1]
    have heq : 4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat +
        (scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]?.getD 0#32).toNat + k =
        4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + (dk6Off scr cid + k) := by
      dsimp only [dk6Off]; omega
    rw [heq, har_eq _ hka]
  have hbuf' : FidK6BufOk scr' :=
    fidK6BufOk_of_pres hok hlen (hmid fkhMaxV (by decide) (by unfold fkhMaxV; omega))
      (hlo fkhNc (by decide)) (hmid fkhAlen (by decide) (by unfold fkhAlen; omega))
      (hmid fkhAcap (by decide) (by unfold fkhAcap; omega))
      (fun cid h => ⟨(hcl_eq cid h).1, by rw [(hcl_eq cid h).2.1], by rw [(hcl_eq cid h).2.1],
        (hcl_eq cid h).2.2⟩)
  have hnv_le := hinv.2.1.1
  have hnc_le := hok.2.2.2.2.1
  have hte_le := hinv.2.2.2.2.1.1
  refine ⟨⟨hbuf',
    dk6_clauses_congr (hmid fkhMaxV (by decide) (by unfold fkhMaxV; omega)) (hlo fkhNv (by decide))
      (hlo fkhNc (by decide)) (hlo fkhOrigNc (by decide))
      (hmid fkhAlen (by decide) (by unfold fkhAlen; omega)) hcl_eq har_eq hinv.2.1,
    dk6_units_congr (hmid fkhMaxV (by decide) (by unfold fkhMaxV; omega))
      (by rw [hlo fkhNc (by decide)]; exact Nat.le_refl _)
      (hmid fkhNunits (by decide) (by unfold fkhNunits; omega))
      (fun ui hui => by have := hinv.2.2.1.1; exact hhi _ (by omega) (by omega))
      (fun cid h => by rw [(hcl_eq cid h).2.1]) hinv.2.2.1,
    let ⟨chs, hch⟩ := hinv.2.2.2.1
    ⟨chs, dk6_watches_congr (hmid fkhMaxV (by decide) (by unfold fkhMaxV; omega))
      (hlo fkhNv (by decide)) (by rw [hlo fkhNc (by decide)]; exact Nat.le_refl _)
      (fun l hl => ⟨hhi _ (by omega) (by omega), hhi _ (by omega) (by omega)⟩)
      (fun w hw => ⟨hhi _ (by omega) (by omega), hhi _ (by omega) (by omega)⟩)
      (fun cid h => ⟨hsz_eq cid h, fun h2 =>
        ⟨hlit_eq cid h 0 (by omega), hlit_eq cid h 1 (by omega)⟩⟩) hch⟩,
    dk6_trail_congr (hmid fkhMaxV (by decide) (by unfold fkhMaxV; omega)) (hlo fkhNv (by decide))
      (by rw [hlo fkhNc (by decide)]; exact Nat.le_refl _) (hlo fkhLvl (by decide))
      (hlo fkhTrlEnd (by decide))
      (hlo fkhIncons (by decide))
      (fun v hv => ⟨hmid _ (by omega) (by omega), hmid _ (by omega) (by omega)⟩)
      (fun i hi => hhi _ (by omega) (by omega))
      (fun l hl => hhi _ (by omega) (by omega))
      (fun cid h => ⟨hsz_eq cid h, fun j hj => ⟨j, hj, hlit_eq cid h j hj⟩, fun l ⟨m, hm, hlm⟩ =>
        ⟨m, by rw [hsz_eq cid h]; exact hm, by rw [hlit_eq cid h m hm]; exact hlm⟩⟩)
      hinv.2.2.2.2.1,
    dk6_flagsClean_congr (hmid fkhMaxV (by decide) (by unfold fkhMaxV; omega))
      (hlo fkhNv (by decide)) (fun v hv => by rw [hhi _ (by omega) (by omega)])
      hinv.2.2.2.2.2⟩,
    ⟨hlo fkhOrigNc (by decide), hmid fkhMaxV (by decide) (by unfold fkhMaxV; omega),
      fun cid hcid => by
        have hcid_nc : cid < (scr[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hcid hinv.2.1.2.1
        refine ⟨by dsimp only [dk6Aux]; rw [hmid fkhMaxV (by decide) (by unfold fkhMaxV; omega),
            (hcl_eq cid hcid_nc).2.2],
          hsz_eq cid hcid_nc, fun k hk => ⟨k, by rw [hsz_eq cid hcid_nc]; exact hk,
            hlit_eq cid hcid_nc k hk⟩⟩⟩⟩

public theorem dk6_wchain_append {scr scr' : List (BitVec 32)} {mv : Nat}
    {head : BitVec 32} {ws : List Nat} {w : Nat}
    (hw_lt : w < 8 * mv) (hnd : ws.Nodup) (hnot : w ∉ ws)
    (hwn_w : scr'[4224 + 13 * mv + w]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hlast : ∀ t, ws.getLast? = some t →
      scr'[4224 + 13 * mv + t]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 w)
    (hmid : ∀ u ∈ ws, ws.getLast? ≠ some u →
      scr'[4224 + 13 * mv + u]? = scr[4224 + 13 * mv + u]?)
    (hc : DefK6WChain scr mv head ws) (hne : ws ≠ []) :
    DefK6WChain scr' mv head (ws ++ [w]) := by
  induction hc with
  | nil => exact absurd rfl hne
  | @cons u us hu hrest ih =>
    cases us with
    | nil =>
      simp only [List.cons_append, List.nil_append]
      refine .cons hu ?_
      rw [hlast u (by simp)]
      exact .cons hw_lt (by rw [hwn_w]; exact .nil)
    | cons u2 us2 =>
      simp only [List.cons_append]
      have hnd' := List.nodup_cons.mp hnd
      have hgl : (u :: u2 :: us2).getLast? = (u2 :: us2).getLast? := by simp
      have hne_last : (u :: u2 :: us2).getLast? ≠ some u := fun h => by
        rw [hgl] at h; exact hnd'.1 (List.mem_of_getLast? h)
      refine .cons hu ?_
      rw [hmid u (List.mem_cons_self ..) hne_last]
      exact ih hnd'.2 (fun h => hnot (List.mem_cons_of_mem _ h))
        (fun t ht => hlast t (hgl.trans ht))
        (fun x hx hxne => hmid x (List.mem_cons_of_mem _ hx) (by rwa [hgl]))
        (by simp)

public theorem dk6_chains_flatten_nodup_append {chains : List (List Nat)} {l w : Nat}
    (hl : l < chains.length) (hnd : chains.flatten.Nodup) (hnot : w ∉ chains.flatten) :
    (chains.set l (chains[l]?.getD [] ++ [w])).flatten.Nodup := by
  have hmem_l : ∀ x ∈ chains[l]?.getD [], x ∈ chains.flatten := fun x hx => by
    rw [List.getElem?_eq_getElem hl, Option.getD_some] at hx
    exact List.mem_flatten.mpr ⟨chains[l]'hl, List.getElem_mem hl, hx⟩
  have hflat : ∀ (xs : List (List Nat)) (i : Nat), i < xs.length →
      xs.flatten.Nodup → w ∉ xs.flatten →
      (xs.set i (xs[i]?.getD [] ++ [w])).flatten.Nodup := by
    intro xs
    induction xs with
    | nil => intro i hi; simp at hi
    | cons hd tl ih =>
      intro i hi hnd_x hnot_x
      cases i with
      | zero =>
        simp only [List.set_cons_zero, List.getElem?_cons_zero, Option.getD_some,
          List.flatten_cons, List.append_assoc, List.singleton_append]
        rw [List.flatten_cons, List.nodup_append] at hnd_x
        rw [List.flatten_cons, List.mem_append, not_or] at hnot_x
        rw [List.nodup_append]
        refine ⟨hnd_x.1, List.nodup_cons.mpr ⟨hnot_x.2, hnd_x.2.1⟩, fun a ha b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact fun heq => hnot_x.1 (heq ▸ ha)
        · exact hnd_x.2.2 a ha b hb'
      | succ i' =>
        simp only [List.set_cons_succ, List.getElem?_cons_succ, List.flatten_cons]
        rw [List.flatten_cons, List.nodup_append] at hnd_x
        rw [List.flatten_cons, List.mem_append, not_or] at hnot_x
        rw [List.nodup_append]
        refine ⟨hnd_x.1, ih i' (by simpa using hi) hnd_x.2.1 hnot_x.2, fun a ha b hb => ?_⟩
        rcases List.mem_flatten.mp hb with ⟨c, hc, hbc⟩
        rcases List.mem_iff_getElem.mp hc with ⟨j, hj, rfl⟩
        rw [List.length_set] at hj
        by_cases hji : j = i'
        · subst hji
          rw [List.getElem_set_self] at hbc
          rcases List.mem_append.mp hbc with hb1 | hb2
          · rw [List.getElem?_eq_getElem (l := tl) (by simpa [List.length_set] using hj),
              Option.getD_some] at hb1
            exact hnd_x.2.2 a ha b (List.mem_flatten.mpr
              ⟨tl[j]'(by simpa [List.length_set] using hj),
               List.getElem_mem (by simpa [List.length_set] using hj), hb1⟩)
          · simp only [List.mem_singleton] at hb2; subst hb2
            exact fun heq => hnot_x.1 (heq ▸ ha)
        · rw [List.getElem_set_ne (Ne.symm hji)] at hbc
          exact hnd_x.2.2 a ha b (List.mem_flatten.mpr ⟨tl[j]'hj, List.getElem_mem hj, hbc⟩)
  exact hflat chains l hl hnd hnot

public theorem dk6_chains_nodup_at :
    ∀ {chains : List (List Nat)} {l : Nat},
      l < chains.length → chains.flatten.Nodup → (chains[l]?.getD []).Nodup
  | [], _, hl, _ => absurd hl (by simp)
  | hd :: tl, 0, _, hnd => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    simpa using hnd.1
  | hd :: tl, l + 1, hl, hnd => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    simpa using dk6_chains_nodup_at (chains := tl) (l := l) (by simpa using hl) hnd.2.1

public theorem dk6_chains_disjoint_at :
    ∀ {chains : List (List Nat)} {l1 l2 : Nat},
      l1 < chains.length → l2 < chains.length → l1 ≠ l2 →
      chains.flatten.Nodup → ∀ {x : Nat},
      x ∈ chains[l1]?.getD [] → x ∈ chains[l2]?.getD [] → False
  | [], _, _, hl1, _, _, _, _, _, _ => absurd hl1 (by simp)
  | hd :: tl, 0, 0, _, _, hne, _, _, _, _ => absurd rfl hne
  | hd :: tl, 0, l2 + 1, _, hl2, _, hnd, x, hx1, hx2 => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    simp only [List.getElem?_cons_zero, Option.getD_some] at hx1
    have hl2' : l2 < tl.length := by simpa using hl2
    simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hl2', Option.getD_some] at hx2
    exact hnd.2.2 x hx1 x (List.mem_flatten.mpr ⟨tl[l2]'hl2', List.getElem_mem hl2', hx2⟩) rfl
  | hd :: tl, l1 + 1, 0, hl1, _, _, hnd, x, hx1, hx2 => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    simp only [List.getElem?_cons_zero, Option.getD_some] at hx2
    have hl1' : l1 < tl.length := by simpa using hl1
    simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hl1', Option.getD_some] at hx1
    exact hnd.2.2 x hx2 x (List.mem_flatten.mpr ⟨tl[l1]'hl1', List.getElem_mem hl1', hx1⟩) rfl
  | hd :: tl, l1 + 1, l2 + 1, hl1, hl2, hne, hnd, x, hx1, hx2 => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    exact dk6_chains_disjoint_at (chains := tl) (l1 := l1) (l2 := l2)
      (by simpa using hl1) (by simpa using hl2) (by omega) hnd.2.1 (by simpa using hx1)
      (by simpa using hx2)

public theorem dk6_watch_step_ok {scr scr' : List (BitVec 32)} {chains : List (List Nat)}
    {l w : Nat} {val : BitVec 32}
    (hok : FidK6BufOk scr) (hw : DefK6WatchesOkWith scr chains)
    (hnv_le : (scr[fkhNv]?.getD 0#32).toNat ≤ (scr[fkhMaxV]?.getD 0#32).toNat)
    (hl : l < 2 * (scr[fkhNv]?.getD 0#32).toNat)
    (hw_lt : w < 2 * (scr[fkhNc]?.getD 0#32).toNat)
    (hw_fresh : w ∉ chains.flatten)
    (hsz2 : 2 ≤ dk6Sz scr (w / 2))
    (hl_in : l = dk6Lit scr (w / 2) 0 ∨ l = dk6Lit scr (w / 2) 1)
    (hval : (val &&& 0x80000000#32) ≠ 0#32 →
      dk6Sz scr (w / 2) = 2 ∧
      ((l = dk6Lit scr (w / 2) 0 ∧ (val &&& 0x7FFFFFFF#32).toNat = dk6Lit scr (w / 2) 1) ∨
       (l = dk6Lit scr (w / 2) 1 ∧ (val &&& 0x7FFFFFFF#32).toNat = dk6Lit scr (w / 2) 0)))
    (hpair : ∀ l' < 2 * (scr[fkhNv]?.getD 0#32).toNat, ∀ u ∈ chains[l']?.getD [],
      u / 2 = w / 2 →
      (l = dk6Lit scr (w / 2) 0 ∧ l' = dk6Lit scr (w / 2) 1) ∨
      (l = dk6Lit scr (w / 2) 1 ∧ l' = dk6Lit scr (w / 2) 0))
    (hlen : scr'.length = scr.length)
    (hpres : ∀ idx < scr.length,
      (idx < 4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat ∨
        (4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ idx ∧
          idx < 4224 + 45 * (scr[fkhMaxV]?.getD 0#32).toNat) ∨
        4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      scr'[idx]? = scr[idx]?)
    (hwblit : scr'[4224 + 21 * (scr[fkhMaxV]?.getD 0#32).toNat + w]?.getD 0#32 = val)
    (hwblit_o : ∀ u < 8 * (scr[fkhMaxV]?.getD 0#32).toNat, u ≠ w →
      scr'[4224 + 21 * (scr[fkhMaxV]?.getD 0#32).toNat + u]? =
        scr[4224 + 21 * (scr[fkhMaxV]?.getD 0#32).toNat + u]?)
    (hwnext_w : scr'[4224 + 13 * (scr[fkhMaxV]?.getD 0#32).toNat + w]?.getD 0xFFFFFFFF#32 =
      0xFFFFFFFF#32)
    (hwtail_l : scr'[4224 + 45 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?.getD 0xFFFFFFFF#32 =
      BitVec.ofNat 32 w)
    (hwtail_o : ∀ l' < 2 * (scr[fkhNv]?.getD 0#32).toNat, l' ≠ l →
      scr'[4224 + 45 * (scr[fkhMaxV]?.getD 0#32).toNat + l']? =
        scr[4224 + 45 * (scr[fkhMaxV]?.getD 0#32).toNat + l']?)
    (hlink :
      ((chains[l]?.getD [] = [] ∧
        scr'[4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?.getD 0xFFFFFFFF#32 =
          BitVec.ofNat 32 w ∧
        (∀ l' < 2 * (scr[fkhNv]?.getD 0#32).toNat, l' ≠ l →
          scr'[4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat + l']? =
            scr[4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat + l']?) ∧
        (∀ u < 8 * (scr[fkhMaxV]?.getD 0#32).toNat, u ≠ w →
          scr'[4224 + 13 * (scr[fkhMaxV]?.getD 0#32).toNat + u]? =
            scr[4224 + 13 * (scr[fkhMaxV]?.getD 0#32).toNat + u]?)) ∨
       (∃ t, (chains[l]?.getD []).getLast? = some t ∧ t < 8 * (scr[fkhMaxV]?.getD 0#32).toNat ∧
        (∀ l' < 2 * (scr[fkhNv]?.getD 0#32).toNat,
          scr'[4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat + l']? =
            scr[4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat + l']?) ∧
        scr'[4224 + 13 * (scr[fkhMaxV]?.getD 0#32).toNat + t]?.getD 0xFFFFFFFF#32 =
          BitVec.ofNat 32 w ∧
        (∀ u < 8 * (scr[fkhMaxV]?.getD 0#32).toNat, u ≠ w → u ≠ t →
          scr'[4224 + 13 * (scr[fkhMaxV]?.getD 0#32).toNat + u]? =
            scr[4224 + 13 * (scr[fkhMaxV]?.getD 0#32).toNat + u]?)))) :
    DefK6WatchesOkWith scr' (chains.set l (chains[l]?.getD [] ++ [w])) := by
  have hmv_lo := fidK6BufOk_mv_lo hok
  have hfit := fidK6BufOk_fit hok
  have hnc_le := hok.2.2.2.2.1
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  have hmv' : scr'[fkhMaxV]? = scr[fkhMaxV]? :=
    hpres fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega))
  have hnv' : scr'[fkhNv]? = scr[fkhNv]? :=
    hpres fkhNv (by unfold fkhNv; omega) (Or.inl (by unfold fkhNv; omega))
  have hnc' : scr'[fkhNc]? = scr[fkhNc]? :=
    hpres fkhNc (by unfold fkhNc; omega) (Or.inl (by unfold fkhNc; omega))
  have hmv_n : (scr'[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hmv']
  have hnv_n : (scr'[fkhNv]?.getD 0#32).toNat = (scr[fkhNv]?.getD 0#32).toNat := by rw [hnv']
  have hnc_n : (scr'[fkhNc]?.getD 0#32).toNat = (scr[fkhNc]?.getD 0#32).toNat := by rw [hnc']
  have hcl_sz : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' cid = dk6Sz scr cid :=
    fun cid hcid => by
      dsimp only [dk6Sz, dk6Meta]
      rw [hmv_n, hpres (4224 + 33 * mv + cid) (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  have hcl_lit : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr cid,
      dk6Lit scr' cid k = dk6Lit scr cid k := fun cid hcid k hk => by
    have hcb := (hok.2.2.2.2.2.2 cid hcid).1
    dsimp only [dk6Lit, dk6Off]
    rw [hmv_n, hpres (4224 + 29 * mv + cid) (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
    have hlt_ar :
        4224 + 47 * mv + (scr[4224 + 29 * mv + cid]?.getD 0#32).toNat + k < scr.length := by
      have hsz_eq :
          (scr[4224 + 33 * mv + cid]?.getD 0#32 &&& 0xFFFF#32).toNat = dk6Sz scr cid := rfl
      dsimp only [mv] at hcb hfit hsz_eq ⊢; omega
    rw [hpres _ hlt_ar (Or.inr (Or.inr (by omega)))]
  have hl_ch : l < chains.length := by rw [hw.1]; exact hl
  have hnot_l : w ∉ chains[l]?.getD [] := fun hm => by
    rw [List.getElem?_eq_getElem hl_ch, Option.getD_some] at hm
    exact hw_fresh (List.mem_flatten.mpr ⟨chains[l]'hl_ch, List.getElem_mem hl_ch, hm⟩)
  dsimp only [DefK6WatchesOkWith]
  rw [hmv_n, hnv_n, hnc_n]
  refine ⟨by rw [List.length_set, hw.1], dk6_chains_flatten_nodup_append hl_ch hw.2.1 hw_fresh,
    fun l' hl' => ?_, fun l' hl' u hu => ?_, fun l1 hl1 l2 hl2 u1 hu1 u2 hu2 hne hdiv => ?_⟩
  · by_cases hll : l' = l
    · subst hll
      rw [List.getElem?_set_self hl_ch, Option.getD_some, hwtail_l, List.getLast?_append]
      · simp only [List.getLast?_singleton]
        refine ⟨?_, rfl⟩
        rcases hlink with ⟨hemp, hwh_l, _, _⟩ | ⟨t, ht_last, ht_lt, hwh_all, hwn_t, hwn_o⟩
        · rw [hemp, List.nil_append, hwh_l]
          exact .cons (by omega) (by rw [hwnext_w]; exact .nil)
        · have hne : chains[l']?.getD [] ≠ [] := by intro h; rw [h] at ht_last; simp at ht_last
          rw [hwh_all l' hl']
          refine dk6_wchain_append (by omega) (dk6_chains_nodup_at hl_ch hw.2.1) hnot_l hwnext_w
            (fun t' ht' => by
              have : t' = t := Option.some.inj (ht'.symm.trans ht_last)
              subst this; exact hwn_t)
            (fun u hu hne_u => by
              have hu_lt : u < 8 * mv := by
                have := (hw.2.2.2.1 l' hl' u hu).1; omega
              have hu_w : u ≠ w := fun h => hnot_l (h ▸ hu)
              have hu_t : u ≠ t := fun h => hne_u (by rw [ht_last, h])
              exact hwn_o u hu_lt hu_w hu_t)
            (hw.2.2.1 l' hl').1 hne
    · rw [List.getElem?_set_ne (Ne.symm hll), hwtail_o l' hl' hll]
      refine ⟨?_, (hw.2.2.1 l' hl').2⟩
      have hl'_ch : l' < chains.length := by rw [hw.1]; exact hl'
      rcases hlink with ⟨_, _, hwh_o, hwn_o⟩ | ⟨t, ht_last, _, hwh_all, _, hwn_o⟩
      · rw [hwh_o l' hl' hll]
        refine dk6_wchain_congr (fun u hu => ?_) (hw.2.2.1 l' hl').1
        have hu_lt : u < 8 * mv := by have := (hw.2.2.2.1 l' hl' u hu).1; omega
        have hu_w : u ≠ w := fun h => by
          rw [List.getElem?_eq_getElem hl'_ch, Option.getD_some] at hu
          exact hw_fresh (List.mem_flatten.mpr ⟨chains[l']'hl'_ch, List.getElem_mem hl'_ch, h ▸ hu⟩)
        exact hwn_o u hu_lt hu_w
      · rw [hwh_all l' hl']
        refine dk6_wchain_congr (fun u hu => ?_) (hw.2.2.1 l' hl').1
        have hu_lt : u < 8 * mv := by have := (hw.2.2.2.1 l' hl' u hu).1; omega
        have hu_w : u ≠ w := fun h => by
          rw [List.getElem?_eq_getElem hl'_ch, Option.getD_some] at hu
          exact hw_fresh (List.mem_flatten.mpr ⟨chains[l']'hl'_ch, List.getElem_mem hl'_ch, h ▸ hu⟩)
        have hu_t : u ≠ t := fun h =>
          dk6_chains_disjoint_at hl'_ch hl_ch hll hw.2.1 hu (h ▸ List.mem_of_getLast? ht_last)
        exact hwn_o u hu_lt hu_w hu_t
  · by_cases hll : l' = l
    · subst hll
      rw [List.getElem?_set_self hl_ch, Option.getD_some] at hu
      rcases List.mem_append.mp hu with hu1 | hu2
      · have hwo := hw.2.2.2.1 l' hl' u hu1
        have hcid : u / 2 < (scr[fkhNc]?.getD 0#32).toNat := by omega
        have hu_w : u ≠ w := fun h => hnot_l (h ▸ hu1)
        rw [hcl_sz _ hcid, hcl_lit _ hcid 0 (by omega), hcl_lit _ hcid 1 (by omega),
          hwblit_o u (by omega) hu_w]
        exact hwo
      · simp only [List.mem_singleton] at hu2; subst hu2
        have hcid : u / 2 < (scr[fkhNc]?.getD 0#32).toNat := by omega
        rw [hcl_sz _ hcid, hcl_lit _ hcid 0 (by omega), hcl_lit _ hcid 1 (by omega), hwblit]
        exact ⟨hw_lt, hsz2, hl_in, hval⟩
    · rw [List.getElem?_set_ne (Ne.symm hll)] at hu
      have hwo := hw.2.2.2.1 l' hl' u hu
      have hcid : u / 2 < (scr[fkhNc]?.getD 0#32).toNat := by omega
      have hl'_ch : l' < chains.length := by rw [hw.1]; exact hl'
      have hu_w : u ≠ w := fun h => by
        rw [List.getElem?_eq_getElem hl'_ch, Option.getD_some] at hu
        exact hw_fresh (List.mem_flatten.mpr ⟨chains[l']'hl'_ch, List.getElem_mem hl'_ch, h ▸ hu⟩)
      rw [hcl_sz _ hcid, hcl_lit _ hcid 0 (by omega), hcl_lit _ hcid 1 (by omega),
        hwblit_o u (by omega) hu_w]
      exact hwo
  · have hmem_split : ∀ {li u}, li < 2 * (scr[fkhNv]?.getD 0#32).toNat →
        u ∈ (chains.set l (chains[l]?.getD [] ++ [w]))[li]?.getD [] →
        u ∈ chains[li]?.getD [] ∨ (li = l ∧ u = w) := fun {li u} _ hm => by
      by_cases hli : li = l
      · subst hli; rw [List.getElem?_set_self hl_ch, Option.getD_some] at hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact Or.inl h1
        · simp only [List.mem_singleton] at h2; exact Or.inr ⟨rfl, h2⟩
      · rw [List.getElem?_set_ne (Ne.symm hli)] at hm; exact Or.inl hm
    rcases hmem_split hl1 hu1 with hm1 | ⟨rfl, rfl⟩
    · rcases hmem_split hl2 hu2 with hm2 | ⟨rfl, rfl⟩
      · have hu1_o := hw.2.2.2.1 l1 hl1 u1 hm1
        have hcid : u1 / 2 < (scr[fkhNc]?.getD 0#32).toNat := by omega
        rw [hcl_lit _ hcid 0 (by omega), hcl_lit _ hcid 1 (by omega)]
        exact hw.2.2.2.2 l1 hl1 l2 hl2 u1 hm1 u2 hm2 hne hdiv
      · have hcid : u2 / 2 < (scr[fkhNc]?.getD 0#32).toNat := by omega
        rw [hdiv, hcl_lit _ hcid 0 (by omega), hcl_lit _ hcid 1 (by omega)]
        rcases hpair l1 hl1 u1 hm1 hdiv with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · exact Or.inr ⟨h1, h0⟩
        · exact Or.inl ⟨h0, h1⟩
    · rcases hmem_split hl2 hu2 with hm2 | ⟨_, rfl⟩
      · have hcid : u1 / 2 < (scr[fkhNc]?.getD 0#32).toNat := by omega
        rw [hcl_lit _ hcid 0 (by omega), hcl_lit _ hcid 1 (by omega)]
        exact hpair l2 hl2 u2 hm2 hdiv.symm
      · exact absurd rfl hne

/-- Pure backtrack-finish lemma: if `scr'` agrees with `scr` outside the popped suffix
`[te' .. te0)` and sets `FKH_TRL_END = te'`, `FKH_LVL = target_lvl`, clearing `vals`/`lvl`/`rsn`
on every popped variable `trl[i]/2` (`te' ≤ i < te0`, all with `lvl > target_lvl`) and stopping
when `te' = 0` or `lvl[trl[te'-1]/2] ≤ target_lvl`, then `DefK6BtPost scr target_lvl scr'`. -/
public theorem dk6_bt_finish_ok {scr scr' : List (BitVec 32)} {target_lvl : BitVec 32}
    {te' : Nat}
    (hok : FidK6BufOk scr) (hcl : DefK6ClausesOk scr) (htr : DefK6TrailOk scr)
    (htgt : target_lvl = 0#32 ∨
      ∃ i < (scr[fkhTrlEnd]?.getD 0#32).toNat,
        scr[4224 + (scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat +
            i]?.getD 0#32).toNat / 2]?.getD 0#32 =
          target_lvl)
    (hte'_le : te' ≤ (scr[fkhTrlEnd]?.getD 0#32).toNat)
    (hpop_gt : ∀ i, te' ≤ i → i < (scr[fkhTrlEnd]?.getD 0#32).toNat →
      target_lvl.toNat <
        (scr[4224 + (scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat +
            i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hstop : 0 < te' →
      (scr[4224 + (scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat +
          (te' - 1)]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
        target_lvl.toNat)
    (hlen : scr'.length = scr.length)
    (hpres : ∀ idx < scr.length,
      (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4202) ∨ (4203 ≤ idx ∧ idx < 4224) ∨
        (4224 + 2 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ idx ∧
          idx < 4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat) ∨
        4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      scr'[idx]? = scr[idx]?)
    (hlvl' : scr'[fkhLvl]?.getD 0#32 = target_lvl)
    (hte_eq : (scr'[fkhTrlEnd]?.getD 0#32).toNat = te')
    (hcleared : ∀ i, te' ≤ i → i < (scr[fkhTrlEnd]?.getD 0#32).toNat →
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      let l := (scr[4224 + 5 * mv + i]?.getD 0#32).toNat
      scr'[4224 + l / 2]?.getD 0#32 = 0#32 ∧
      scr'[4224 + mv + l / 2]?.getD 0#32 = 0xFFFFFFFF#32 ∧
      scr'[4224 + 9 * mv + l]?.getD 0#32 = 0#32 ∧
      scr'[4224 + 9 * mv + (l ^^^ 1)]?.getD 0#32 = 0#32)
    (hkept : ∀ v < (scr[fkhNv]?.getD 0#32).toNat,
      (∀ i, te' ≤ i → i < (scr[fkhTrlEnd]?.getD 0#32).toNat →
        (scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + i]?.getD 0#32).toNat / 2 ≠ v) →
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      scr'[4224 + v]? = scr[4224 + v]? ∧
      scr'[4224 + mv + v]? = scr[4224 + mv + v]? ∧
      scr'[4224 + 9 * mv + 2 * v]? = scr[4224 + 9 * mv + 2 * v]? ∧
      scr'[4224 + 9 * mv + (2 * v + 1)]? = scr[4224 + 9 * mv + (2 * v + 1)]?) :
    DefK6TrailOk scr' ∧
    scr'[fkhLvl]?.getD 0#32 = target_lvl ∧
    (scr'[fkhTrlEnd]?.getD 0#32).toNat ≤ (scr[fkhTrlEnd]?.getD 0#32).toNat ∧
    (∀ i < (scr'[fkhTrlEnd]?.getD 0#32).toNat,
      scr'[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + i]? =
        scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + i]?) ∧
    (∀ i < (scr[fkhTrlEnd]?.getD 0#32).toNat,
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      let l := (scr[4224 + 5 * mv + i]?.getD 0#32).toNat
      (scr[4224 + l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat ↔
        i < (scr'[fkhTrlEnd]?.getD 0#32).toNat) ∧
    (∀ v < (scr[fkhNv]?.getD 0#32).toNat,
      (scr[4224 + v]?.getD 0#32).toNat > target_lvl.toNat →
        scr'[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + 2 * v]?.getD 0#32 = 0#32 ∧
        scr'[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + 2 * v + 1]?.getD 0#32 = 0#32) := by
  have hmv_lo := fidK6BufOk_mv_lo hok
  have hfit := fidK6BufOk_fit hok
  have hnc_le := hok.2.2.2.2.1
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nv := (scr[fkhNv]?.getD 0#32).toNat
  let te := (scr[fkhTrlEnd]?.getD 0#32).toNat
  have hmv' : scr'[fkhMaxV]? = scr[fkhMaxV]? :=
    hpres fkhMaxV (by unfold fkhMaxV; omega) (Or.inr (Or.inr (Or.inl (by unfold fkhMaxV; omega))))
  have hnv' : scr'[fkhNv]? = scr[fkhNv]? :=
    hpres fkhNv (by unfold fkhNv; omega) (Or.inl (by unfold fkhNv; omega))
  have hnc' : scr'[fkhNc]? = scr[fkhNc]? :=
    hpres fkhNc (by unfold fkhNc; omega) (Or.inl (by unfold fkhNc; omega))
  have hinc' : scr'[fkhIncons]? = scr[fkhIncons]? :=
    hpres fkhIncons (by unfold fkhIncons; omega)
      (Or.inr (Or.inl (by unfold fkhIncons; omega)))
  have hmv_n : (scr'[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hmv']
  have hnv_n : (scr'[fkhNv]?.getD 0#32).toNat = nv := by rw [hnv']
  have hnc_n : (scr'[fkhNc]?.getD 0#32).toNat = (scr[fkhNc]?.getD 0#32).toNat := by rw [hnc']
  have htrl_eq : ∀ i < te, scr'[4224 + 5 * mv + i]? = scr[4224 + 5 * mv + i]? := fun i hi => by
    have hte_nv := htr.1; have hnv_mv := hcl.1
    exact hpres _ (by dsimp only [mv, nv, te] at *; omega)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by dsimp only [mv, nv, te] at *; omega⟩))))
  have hsz_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' cid = dk6Sz scr cid :=
    fun cid hcid => by
      dsimp only [dk6Sz, dk6Meta]
      rw [hmv_n, hpres _ (by dsimp only [mv] at *; omega)
        (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))]
  have hlit_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr cid,
      dk6Lit scr' cid k = dk6Lit scr cid k := fun cid hcid k hk => by
    have hcb := (hok.2.2.2.2.2.2 cid hcid).1
    have hsz_d : (scr[4224 + 33 * mv + cid]?.getD 0#32 &&& 0xFFFF#32).toNat = dk6Sz scr cid := rfl
    have hoff_eq : scr'[4224 + 29 * mv + cid]? = scr[4224 + 29 * mv + cid]? :=
      hpres (4224 + 29 * mv + cid) (by dsimp only [mv] at *; omega)
        (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
    dsimp only [dk6Lit, dk6Off]
    rw [hmv_n, hoff_eq]
    have hlt_ar :
        4224 + 47 * mv + (scr[4224 + 29 * mv + cid]?.getD 0#32).toNat + k < scr.length := by
      dsimp only [mv] at hcb hfit hsz_d ⊢; omega
    rw [hpres _ hlt_ar (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))]
  have hle_iff : ∀ i < te,
      (scr[4224 + (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
        target_lvl.toNat ↔ i < te' := by
    intro i hi
    constructor
    · intro hle
      by_cases hlt : i < te'
      · exact hlt
      · have h1 := hpop_gt i (by omega) hi; dsimp only [mv] at hle h1; omega
    · intro hlt
      have hpos : 0 < te' := by omega
      have hs := hstop hpos
      by_cases heq : i = te' - 1
      · subst heq; exact hs
      · have hmono := (htr.2.2.2.2.2.2.1 i (te' - 1) (by omega) (by omega)).2
        dsimp only [mv] at hmono hs ⊢; omega
  have hkept_l : ∀ v < nv, (∀ i, te' ≤ i → i < te →
      (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 ≠ v) →
      ∀ l, l / 2 = v → scr'[4224 + 9 * mv + l]? = scr[4224 + 9 * mv + l]? := by
    intro v hv hnot l hl
    have hk := hkept v hv hnot
    have hpar : l = 2 * v ∨ l = 2 * v + 1 := by omega
    rcases hpar with rfl | rfl
    · exact hk.2.2.1
    · exact hk.2.2.2
  have hcleared_l : ∀ i, te' ≤ i → i < te → ∀ l,
      l / 2 = (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 →
      scr'[4224 + 9 * mv + l]?.getD 0#32 = 0#32 := by
    intro i hi1 hi2 l hl
    have hc := hcleared i hi1 hi2
    have hli := (htr.2.2.2.2.2.1 i hi2).1
    have hpar : l = (scr[4224 + 5 * mv + i]?.getD 0#32).toNat ∨
        l = (scr[4224 + 5 * mv + i]?.getD 0#32).toNat ^^^ 1 := by
      have hx := fa1_nat_xor1_eq (scr[4224 + 5 * mv + i]?.getD 0#32).toNat
      have hmod : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat % 2 = 0 ∨
          (scr[4224 + 5 * mv + i]?.getD 0#32).toNat % 2 = 1 := by omega
      dsimp only [mv] at hl hx hmod ⊢; omega
    rcases hpar with rfl | rfl
    · exact hc.2.2.1
    · exact hc.2.2.2
  have hnot_pop_of_lt : ∀ i < te', ∀ j, te' ≤ j → j < te →
      (scr[4224 + 5 * mv + j]?.getD 0#32).toNat / 2 ≠
        (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 := fun i hi j hj1 hj2 heq =>
    (htr.2.2.2.2.2.2.1 i j (by omega) hj2).1 heq.symm
  have htlvl_le : target_lvl.toNat ≤ te' := by
    rcases htgt with rfl | ⟨i, hi, heq⟩
    · exact Nat.zero_le _
    · have hi_lt : i < te' := (hle_iff i hi).mp (by rw [heq]; exact Nat.le_refl _)
      have hi_le := (htr.2.2.2.2.2.1 i hi).2.2.2.2
      rw [heq] at hi_le; omega
  refine ⟨?_, hlvl', by rw [hte_eq]; exact hte'_le,
    fun i hi => htrl_eq i (by omega),
    fun i hi => by rw [hte_eq]; exact hle_iff i hi,
    fun v hv hgt => ?_⟩
  · dsimp only [DefK6TrailOk, DefK6TrailOkAt]
    rw [hmv_n, hnv_n, hnc_n, hlvl', hte_eq, hinc']
    refine ⟨by have := htr.1; dsimp only [te, nv] at *; omega, by omega,
      fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun i hi => ?_,
      fun i j hij hj => ?_, fun v hv => ?_, fun i j hji hi => ?_, fun i hi => ?_,
      fun hne => ?_⟩
    · by_cases hp : ∃ i, te' ≤ i ∧ i < te ∧
          (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 = l / 2
      · rcases hp with ⟨i, hi1, hi2, heq⟩
        exact Or.inl (hcleared_l i hi1 hi2 l heq.symm)
      · have hp' : ∀ i, te' ≤ i → i < te →
            (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 ≠ l / 2 :=
          fun i hi1 hi2 heq => hp ⟨i, hi1, hi2, heq⟩
        rw [hkept_l (l / 2) (by omega) hp' l rfl]
        exact htr.2.2.1 l hl
    · by_cases hp : ∃ i, te' ≤ i ∧ i < te ∧
          (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 = l / 2
      · rcases hp with ⟨i, hi1, hi2, heq⟩
        rw [hcleared_l i hi1 hi2 l heq.symm,
          hcleared_l i hi1 hi2 (l ^^^ 1) (by rw [fa1_nat_xor1_div2]; exact heq.symm)]
        simp
      · have hp' : ∀ i, te' ≤ i → i < te →
            (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 ≠ l / 2 :=
          fun i hi1 hi2 heq => hp ⟨i, hi1, hi2, heq⟩
        rw [hkept_l (l / 2) (by omega) hp' l rfl,
          hkept_l (l / 2) (by omega) hp' (l ^^^ 1) (fa1_nat_xor1_div2 l)]
        exact htr.2.2.2.1 l hl
    · by_cases hp : ∃ i, te' ≤ i ∧ i < te ∧
          (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 = l / 2
      · rcases hp with ⟨i, hi1, hi2, heq⟩
        rw [hcleared_l i hi1 hi2 l heq.symm]
        constructor
        · intro h; exact absurd rfl h
        · rintro ⟨j, hj, hj_eq⟩
          rw [htrl_eq j (by omega)] at hj_eq
          exact absurd (hj_eq.trans heq.symm) (htr.2.2.2.2.2.2.1 j i (by omega) hi2).1
      · have hp' : ∀ i, te' ≤ i → i < te →
            (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 ≠ l / 2 :=
          fun i hi1 hi2 heq => hp ⟨i, hi1, hi2, heq⟩
        rw [hkept_l (l / 2) (by omega) hp' l rfl]
        constructor
        · intro hnz
          rcases (htr.2.2.2.2.1 l hl).mp hnz with ⟨i, hi, hi_eq⟩
          have hi_lt : i < te' := by
            by_cases hlt : i < te'
            · exact hlt
            · exact absurd hi_eq (hp' i (by omega) hi)
          exact ⟨i, hi_lt, by rw [htrl_eq i hi]; exact hi_eq⟩
        · rintro ⟨i, hi, hi_eq⟩
          rw [htrl_eq i (by omega)] at hi_eq
          exact (htr.2.2.2.2.1 l hl).mpr ⟨i, by omega, hi_eq⟩
    · rw [htrl_eq i (by omega)]
      have hi0 := htr.2.2.2.2.2.1 i (by omega)
      have hl0 : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat < 2 * nv := hi0.1
      have hnp := hnot_pop_of_lt i hi
      have hkv := hkept _ (by omega) hnp
      rw [hkept_l _ (by omega) hnp _ rfl,
        hkept_l _ (by omega) hnp _ (fa1_nat_xor1_div2 _), hkv.1]
      exact ⟨hl0, hi0.2.1, hi0.2.2.1, (hle_iff i (by omega)).mpr hi, hi0.2.2.2.2⟩
    · rw [htrl_eq i (by omega), htrl_eq j (by omega)]
      have hli : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat < 2 * nv :=
        (htr.2.2.2.2.2.1 i (by omega)).1
      have hlj : (scr[4224 + 5 * mv + j]?.getD 0#32).toNat < 2 * nv :=
        (htr.2.2.2.2.2.1 j (by omega)).1
      rw [(hkept _ (by omega) (hnot_pop_of_lt i (by omega))).1,
        (hkept _ (by omega) (hnot_pop_of_lt j hj)).1]
      exact htr.2.2.2.2.2.2.1 i j hij (by omega)
    · by_cases hp : ∃ i, te' ≤ i ∧ i < te ∧
          (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 = v
      · rcases hp with ⟨i, hi1, hi2, heq⟩
        have hc := hcleared i hi1 hi2
        rw [← heq]; exact fun _ => ⟨hc.1, hc.2.1⟩
      · have hp' : ∀ i, te' ≤ i → i < te →
            (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 ≠ v :=
          fun i hi1 hi2 heq => hp ⟨i, hi1, hi2, heq⟩
        have hk := hkept v hv hp'
        rw [hk.2.2.1, hk.1, hk.2.1]
        exact htr.2.2.2.2.2.2.2.1 v hv
    · rw [htrl_eq i (by omega), htrl_eq j (by omega)]
      have hli : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat < 2 * nv :=
        (htr.2.2.2.2.2.1 i (by omega)).1
      have hlj : (scr[4224 + 5 * mv + j]?.getD 0#32).toNat < 2 * nv :=
        (htr.2.2.2.2.2.1 j (by omega)).1
      have hki := hkept _ (by omega) (hnot_pop_of_lt i hi)
      have hkj := hkept _ (by omega) (hnot_pop_of_lt j (by omega))
      rw [hki.1, hkj.1, hki.2.1]
      exact htr.2.2.2.2.2.2.2.2.1 i j hji (by omega)
    · rw [htrl_eq i (by omega)]
      have hli : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat < 2 * nv :=
        (htr.2.2.2.2.2.1 i (by omega)).1
      have hki := hkept _ (by omega) (hnot_pop_of_lt i hi)
      rw [hki.1, hki.2.1]
      rcases htr.2.2.2.2.2.2.2.2.2.1 i (by omega) with hdec | ⟨hrlt, hmem, hoth⟩
      · exact Or.inl hdec
      · right
        refine ⟨hrlt, ?_, ?_⟩
        · rcases hmem with ⟨k, hk, hlk⟩
          exact ⟨k, by rw [hsz_eq _ hrlt]; exact hk, by rw [hlit_eq _ hrlt k hk]; exact hlk⟩
        · intro k hk hne'
          rw [hsz_eq _ hrlt] at hk
          rw [hlit_eq _ hrlt k hk] at hne' ⊢
          rcases hoth k hk hne' with ⟨j, hji, hj⟩
          exact ⟨j, hji, by rw [htrl_eq j (by omega)]; exact hj⟩
    · have ⟨hielt, hiall⟩ := htr.2.2.2.2.2.2.2.2.2.2 hne
      refine ⟨hielt, fun k hk => ?_⟩
      rw [hsz_eq _ hielt] at hk
      rw [hlit_eq _ hielt k hk]
      rcases hiall k hk with ⟨i, hi, hti, hl0⟩
      have hdv : dk6Lit scr (scr[fkhIncons]?.getD 0xFFFFFFFF#32).toNat k / 2 =
          (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 := by
        rw [hti, fa1_nat_xor1_div2]
      have hi_lt : i < te' := (hle_iff i hi).mp (by rw [← hdv, hl0]; exact Nat.zero_le _)
      have hli : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat < 2 * nv := (htr.2.2.2.2.2.1 i hi).1
      refine ⟨i, hi_lt, by rw [htrl_eq i hi]; exact hti, ?_⟩
      rw [hdv, (hkept _ (by omega) (hnot_pop_of_lt i hi_lt)).1, ← hdv]
      exact hl0
  · have hnz : scr[4224 + 9 * mv + 2 * v]?.getD 0#32 ≠ 0#32 := fun h0 => by
      have h1 := (htr.2.2.2.2.2.2.2.1 v hv h0).1; rw [h1] at hgt; simp at hgt
    rcases (htr.2.2.2.2.1 (2 * v) (by omega)).mp hnz with ⟨i, hi, hi_eq⟩
    have hv_eq : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 = v := by
      dsimp only [mv] at *; omega
    have hi_ge : te' ≤ i := by
      by_cases hlt : i < te'
      · have := (hle_iff i hi).mpr hlt
        rw [hv_eq] at this; omega
      · omega
    exact ⟨hcleared_l i hi_ge hi (2 * v) (by omega),
      by
        have h1 := hcleared_l i hi_ge hi (2 * v + 1) (by omega)
        simpa [Nat.add_assoc] using h1⟩

/-- Pure `D7b` level-0 learned unit creation lemma: appending learned unit clause `nc = [lit]`
with antecedents `[rsn_cid, orsn_1, ...]` preserves `FidK6BufOk`, `DefK6ClausesOk`, `DefK6UnitsOk`,
`DefK6WatchesOk`, `DefK6TrailOkAt scr 0`, `DefK6FlagsClean`, and yields
`DefK6AssignPre scr1 lit nc`. -/
public theorem dk6_assign_lvl0_unit_ok {scr scr1 : List (BitVec 32)} {lit rsn_cid : BitVec 32}
    {nant : Nat}
    (hok : FidK6BufOk scr) (hpre : DefK6AssignPre scr lit rsn_cid)
    (hlvl0 : scr[fkhLvl]?.getD 0#32 = 0#32)
    (hrsn_ne : rsn_cid ≠ 0xFFFFFFFF#32)
    (hnc_lt : (scr[fkhNc]?.getD 0#32).toNat < 4 * (scr[fkhMaxV]?.getD 0#32).toNat)
    (hnant_pos : 1 ≤ nant)
    (hnant_fit : (scr[fkhAlen]?.getD 0#32).toNat + 1 + nant ≤ (scr[fkhAcap]?.getD 0#32).toNat)
    (hlen : scr1.length = scr.length)
    (hpres : ∀ idx < scr.length,
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      let nc := (scr[fkhNc]?.getD 0#32).toNat
      let off := (scr[fkhAlen]?.getD 0#32).toNat
      let nu := (scr[fkhNunits]?.getD 0#32).toNat
      idx ≠ fkhNc → idx ≠ fkhTicks → idx ≠ fkhAlen → idx ≠ fkhNunits →
      idx ≠ 4224 + 29 * mv + nc → idx ≠ 4224 + 33 * mv + nc → idx ≠ 4224 + 37 * mv + nc →
      idx ≠ 4224 + 41 * mv + nu → idx < 4224 + 47 * mv + off →
      scr1[idx]? = scr[idx]?)
    (hnc1 : scr1[fkhNc]?.getD 0#32 = scr[fkhNc]?.getD 0#32 + 1#32)
    (halen1 : scr1[fkhAlen]?.getD 0#32 = scr[fkhAlen]?.getD 0#32 + BitVec.ofNat 32 (1 + nant))
    (hoff1 : scr1[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat +
      (scr[fkhNc]?.getD 0#32).toNat]?.getD 0#32 = scr[fkhAlen]?.getD 0#32)
    (hmeta1 : scr1[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat +
      (scr[fkhNc]?.getD 0#32).toNat]?.getD 0#32 = 1#32 ||| 0x40000000#32)
    (haux1 : scr1[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat +
      (scr[fkhNc]?.getD 0#32).toNat]?.getD 0#32 = BitVec.ofNat 32 nant)
    (hlit1 : scr1[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat +
      (scr[fkhAlen]?.getD 0#32).toNat]?.getD 0#32 = lit)
    (hant0 : scr1[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat +
      (scr[fkhAlen]?.getD 0#32).toNat + 1]?.getD 0#32 = rsn_cid)
    (hant_lt : ∀ j < nant,
      (scr1[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat +
        (scr[fkhAlen]?.getD 0#32).toNat + 1 + j]?.getD 0#32).toNat <
        (scr[fkhNc]?.getD 0#32).toNat)
    (hant_cov : ∀ k < dk6Sz scr rsn_cid.toNat, dk6Lit scr rsn_cid.toNat k ≠ lit.toNat →
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      let ol := dk6Lit scr rsn_cid.toNat k
      let orsn := scr[4224 + mv + ol / 2]?.getD 0xFFFFFFFF#32
      orsn.toNat < (scr[fkhNc]?.getD 0#32).toNat ∧ dk6Sz scr orsn.toNat = 1 ∧
      ∃ j < nant,
        scr1[4224 + 47 * mv + (scr[fkhAlen]?.getD 0#32).toNat + 1 + j]?.getD 0#32 = orsn)
    (hnu1 :
      (scr1[fkhNunits]? = scr[fkhNunits]?) ∨
      ((scr[fkhNunits]?.getD 0#32).toNat < 2 * (scr[fkhMaxV]?.getD 0#32).toNat ∧
       scr1[fkhNunits]?.getD 0#32 = scr[fkhNunits]?.getD 0#32 + 1#32 ∧
       scr1[4224 + 41 * (scr[fkhMaxV]?.getD 0#32).toNat +
         (scr[fkhNunits]?.getD 0#32).toNat]?.getD 0#32 = scr[fkhNc]?.getD 0#32)) :
    FidK6BufOk scr1 ∧ DefK6AssignPre scr1 lit (scr[fkhNc]?.getD 0#32) := by
  have hmv_lo := fidK6BufOk_mv_lo hok
  have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok
  have hlen_lt := fidK6BufOk_len_lt hok
  have hcl := hpre.1
  have hu := hpre.2.1
  have hw := hpre.2.2.1
  have hfl := hpre.2.2.2.1
  have htr : DefK6TrailOkAt scr 0 := by simpa [hrsn_ne] using hpre.2.2.2.2.1
  have hlit_lt := hpre.2.2.2.2.2.1
  have hlit_un := hpre.2.2.2.2.2.2.1
  have hrsn_ok : rsn_cid.toNat < (scr[fkhNc]?.getD 0#32).toNat ∧
      (∃ k < dk6Sz scr rsn_cid.toNat, dk6Lit scr rsn_cid.toNat k = lit.toNat) ∧
      ∀ k < dk6Sz scr rsn_cid.toNat, dk6Lit scr rsn_cid.toNat k ≠ lit.toNat →
        ∃ j < (scr[fkhTrlEnd]?.getD 0#32).toNat,
          (scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat =
            dk6Lit scr rsn_cid.toNat k ^^^ 1 := by
    rcases hpre.2.2.2.2.2.2.2 with ⟨h1, _⟩ | ⟨_, h2, h3, h4⟩
    · exact absurd h1 hrsn_ne
    · exact ⟨h2, h3, h4⟩
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nc := (scr[fkhNc]?.getD 0#32).toNat
  let off := (scr[fkhAlen]?.getD 0#32).toNat
  have hmv1 : scr1[fkhMaxV]? = scr[fkhMaxV]? :=
    hpres fkhMaxV (by unfold fkhMaxV; omega) (by decide) (by decide) (by decide) (by decide)
      (by unfold fkhMaxV; omega) (by unfold fkhMaxV; omega) (by unfold fkhMaxV; omega)
      (by unfold fkhMaxV; omega) (by unfold fkhMaxV; omega)
  have hnv1 : scr1[fkhNv]? = scr[fkhNv]? :=
    hpres fkhNv (by unfold fkhNv; omega) (by decide) (by decide) (by decide) (by decide)
      (by unfold fkhNv; omega) (by unfold fkhNv; omega) (by unfold fkhNv; omega)
      (by unfold fkhNv; omega) (by unfold fkhNv; omega)
  have honc1 : scr1[fkhOrigNc]? = scr[fkhOrigNc]? :=
    hpres fkhOrigNc (by unfold fkhOrigNc; omega) (by decide) (by decide) (by decide) (by decide)
      (by unfold fkhOrigNc; omega) (by unfold fkhOrigNc; omega) (by unfold fkhOrigNc; omega)
      (by unfold fkhOrigNc; omega) (by unfold fkhOrigNc; omega)
  have hlvl1 : scr1[fkhLvl]? = scr[fkhLvl]? :=
    hpres fkhLvl (by unfold fkhLvl; omega) (by decide) (by decide) (by decide) (by decide)
      (by unfold fkhLvl; omega) (by unfold fkhLvl; omega) (by unfold fkhLvl; omega)
      (by unfold fkhLvl; omega) (by unfold fkhLvl; omega)
  have hte1 : scr1[fkhTrlEnd]? = scr[fkhTrlEnd]? :=
    hpres fkhTrlEnd (by unfold fkhTrlEnd; omega) (by decide) (by decide) (by decide) (by decide)
      (by unfold fkhTrlEnd; omega) (by unfold fkhTrlEnd; omega) (by unfold fkhTrlEnd; omega)
      (by unfold fkhTrlEnd; omega) (by unfold fkhTrlEnd; omega)
  have hinc1 : scr1[fkhIncons]? = scr[fkhIncons]? :=
    hpres fkhIncons (by unfold fkhIncons; omega) (by decide) (by decide) (by decide) (by decide)
      (by unfold fkhIncons; omega) (by unfold fkhIncons; omega) (by unfold fkhIncons; omega)
      (by unfold fkhIncons; omega) (by unfold fkhIncons; omega)
  have hacap1 : scr1[fkhAcap]? = scr[fkhAcap]? :=
    hpres fkhAcap (by unfold fkhAcap; omega) (by decide) (by decide) (by decide) (by decide)
      (by unfold fkhAcap; omega) (by unfold fkhAcap; omega) (by unfold fkhAcap; omega)
      (by unfold fkhAcap; omega) (by unfold fkhAcap; omega)
  have hmv_n : (scr1[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hmv1]
  have hnc_n : (scr1[fkhNc]?.getD 0#32).toNat = nc + 1 := by
    rw [hnc1, fa1_bv32_add1 (by omega)]
  have halen_n : (scr1[fkhAlen]?.getD 0#32).toNat = off + 1 + nant := by
    rw [halen1, BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : 1 + nant < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
    omega
  have hcl_old : ∀ cid < nc,
      scr1[4224 + 29 * mv + cid]? = scr[4224 + 29 * mv + cid]? ∧
      scr1[4224 + 33 * mv + cid]? = scr[4224 + 33 * mv + cid]? ∧
      scr1[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]? := fun cid hcid => by
    have hnu_le := hu.1
    refine ⟨hpres _ (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
      (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
      (by omega) (by omega),
      hpres _ (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
      (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
      (by omega) (by omega),
      hpres _ (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
      (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)⟩
  have har_old : ∀ k < off, scr1[4224 + 47 * mv + k]? = scr[4224 + 47 * mv + k]? := fun k hk => by
    have hnu_le := hu.1
    have hal_le := hok.2.2.2.2.2.1
    exact hpres _ (by dsimp only [off, mv] at *; omega) (by unfold fkhNc; omega)
      (by unfold fkhTicks; omega) (by unfold fkhAlen; omega) (by unfold fkhNunits; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsz_old : ∀ cid < nc, dk6Sz scr1 cid = dk6Sz scr cid := fun cid hcid => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_n, (hcl_old cid hcid).2.1]
  have hoff_old : ∀ cid < nc, dk6Off scr1 cid = dk6Off scr cid := fun cid hcid => by
    dsimp only [dk6Off]; rw [hmv_n, (hcl_old cid hcid).1]
  have hmeta_old : ∀ cid < nc, dk6Meta scr1 cid = dk6Meta scr cid := fun cid hcid => by
    dsimp only [dk6Meta]; rw [hmv_n, (hcl_old cid hcid).2.1]
  have haux_old : ∀ cid < nc, dk6Aux scr1 cid = dk6Aux scr cid := fun cid hcid => by
    dsimp only [dk6Aux]; rw [hmv_n, (hcl_old cid hcid).2.2]
  have hend_old : ∀ cid < nc, dk6End scr1 cid = dk6End scr cid := fun cid hcid => by
    dsimp only [dk6End]; rw [hoff_old cid hcid, hsz_old cid hcid, hmeta_old cid hcid,
      haux_old cid hcid]
  have hlit_old : ∀ cid < nc, ∀ k < dk6Sz scr cid, dk6Lit scr1 cid k = dk6Lit scr cid k :=
    fun cid hcid k hk => by
      have hlt := (hcl.2.2.1 cid hcid).1
      have hka : dk6Off scr cid + k < off := by
        unfold dk6End at hlt; split at hlt <;> dsimp only [off] <;> omega
      dsimp only [dk6Lit]; rw [hmv_n, hoff_old cid hcid]
      have heq : 4224 + 47 * mv + dk6Off scr cid + k = 4224 + 47 * mv + (dk6Off scr cid + k) := by
        omega
      rw [heq, har_old _ hka]
  have hant_old : ∀ cid < nc, dk6IsLrn scr cid → ∀ j < dk6Aux scr cid,
      dk6Ant scr1 cid j = dk6Ant scr cid j := fun cid hcid hlrn j hj => by
    have hlt := (hcl.2.2.1 cid hcid).1
    have hka : dk6Off scr cid + dk6Sz scr cid + j < off := by
      unfold dk6End at hlt; split at hlt
      · dsimp only [off]; omega
      · exact absurd hlrn ‹_›
    dsimp only [dk6Ant]; rw [hmv_n, hoff_old cid hcid, hsz_old cid hcid]
    have heq : 4224 + 47 * mv + dk6Off scr cid + dk6Sz scr cid + j =
        4224 + 47 * mv + (dk6Off scr cid + dk6Sz scr cid + j) := by omega
    rw [heq, har_old _ hka]
  have hsat_old : ∀ cid < nc, ∀ β, dk6Sat β scr1 cid ↔ dk6Sat β scr cid := fun cid hcid β => by
    simp only [dk6Sat, hsz_old cid hcid]
    exact exists_congr fun k => and_congr_right fun hk => by rw [hlit_old cid hcid k hk]
  have hnew_off : dk6Off scr1 nc = off := by dsimp only [dk6Off]; rw [hmv_n, hoff1]
  have hnew_meta : dk6Meta scr1 nc = (1#32 ||| 0x40000000#32) := by
    dsimp only [dk6Meta]; rw [hmv_n, hmeta1]
  have hnew_sz : dk6Sz scr1 nc = 1 := by dsimp only [dk6Sz]; rw [hnew_meta]; decide
  have hnew_aux : dk6Aux scr1 nc = nant := by
    dsimp only [dk6Aux]; rw [hmv_n, haux1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnew_lrn : dk6IsLrn scr1 nc := by dsimp only [dk6IsLrn]; rw [hnew_meta]; decide
  have hnew_end : dk6End scr1 nc = off + 1 + nant := by
    dsimp only [dk6End]; rw [hnew_off, hnew_sz, hnew_meta, hnew_aux]
    have hne : ((1#32 ||| 0x40000000#32) &&& 0x40000000#32) ≠ 0#32 := by decide
    split
    · rfl
    · exact absurd hne ‹_›
  have hnew_lit0 : dk6Lit scr1 nc 0 = lit.toNat := by
    dsimp only [dk6Lit]; rw [hmv_n, hnew_off, Nat.add_zero, hlit1]
  have hnc_ne_inv : scr[fkhNc]?.getD 0#32 ≠ 0xFFFFFFFF#32 := fun h => by
    have : nc = 0xFFFFFFFF := by dsimp only [nc]; rw [h]; decide
    omega
  have hbuf1 : FidK6BufOk scr1 := by
    dsimp only [FidK6BufOk]
    rw [hmv_n, hnc_n, halen_n, hacap1, hlen]
    refine ⟨hmv_lo, hmv_hi, hfit, hlen_lt, by omega, hnant_fit, fun cid hcid => ?_⟩
    by_cases hlt : cid < nc
    · rw [(hcl_old cid hlt).1, (hcl_old cid hlt).2.1, (hcl_old cid hlt).2.2]
      exact hok.2.2.2.2.2.2 cid hlt
    · have heq : cid = nc := by omega
      subst heq
      rw [hoff1, hmeta1, haux1]
      have hsz1 : ((1#32 ||| 0x40000000#32) &&& 0xFFFF#32).toNat = 1 := by decide
      rw [hsz1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨by omega, fun _ => hnant_fit⟩
  have hcl1 : DefK6ClausesOk scr1 := by
    dsimp only [DefK6ClausesOk]
    rw [hmv_n, hnv1, hnc_n, honc1, halen_n]
    refine ⟨hcl.1, by have := hcl.2.1; dsimp only [nc] at *; omega, fun cid hcid => ?_,
      fun c1 c2 h12 h2 => ?_⟩
    · by_cases hlt : cid < nc
      · have hci := hcl.2.2.1 cid hlt
        rw [hend_old cid hlt, hsz_old cid hlt]
        refine ⟨by dsimp only [off] at hci ⊢; omega,
          fun k hk => by rw [hlit_old cid hlt k hk]; exact hci.2.1 k hk, ?_, ?_⟩
        · dsimp only [dk6IsLrn]; rw [hmeta_old cid hlt]; exact hci.2.2.1
        · intro hlrn1
          have hlrn : dk6IsLrn scr cid := by
            dsimp only [dk6IsLrn] at hlrn1 ⊢; rwa [hmeta_old cid hlt] at hlrn1
          rw [haux_old cid hlt]
          refine ⟨fun j hj => by rw [hant_old cid hlt hlrn j hj]; exact (hci.2.2.2 hlrn).1 j hj,
            fun β hβ => ?_⟩
          rw [hsat_old cid hlt]
          apply (hci.2.2.2 hlrn).2 β
          intro j hj
          have hja := (hci.2.2.2 hlrn).1 j hj
          have := hβ j hj
          rwa [hant_old cid hlt hlrn j hj, hsat_old _ (Nat.lt_trans hja hlt)] at this
      · have heq : cid = nc := by omega
        subst heq
        rw [hnew_end, hnew_sz]
        refine ⟨Nat.le_refl _, fun k hk => by
          have : k = 0 := by omega
          subst this; rw [hnew_lit0]; exact hlit_lt, ?_, ?_⟩
        · constructor
          · intro h; have := hcl.2.1; dsimp only [nc] at *; omega
          · intro h; exact absurd hnew_lrn h
        · intro _
          rw [hnew_aux]
          refine ⟨fun j hj => by
            dsimp only [dk6Ant]; rw [hmv_n, hnew_off, hnew_sz]; exact hant_lt j hj,
            fun β hβ => ?_⟩
          have hrsn_sat : dk6Sat β scr rsn_cid.toNat := by
            have h0 := hβ 0 (by omega)
            have hant0' : dk6Ant scr1 nc 0 = rsn_cid.toNat := by
              dsimp only [dk6Ant]; rw [hmv_n, hnew_off, hnew_sz, Nat.add_zero, hant0]
            rw [hant0', hsat_old _ hrsn_ok.1] at h0; exact h0
          rcases hrsn_sat with ⟨k, hk, hlk_t⟩
          by_cases heq_l : dk6Lit scr rsn_cid.toNat k = lit.toNat
          · exact ⟨0, by rw [hnew_sz]; omega, by rw [hnew_lit0, ← heq_l]; exact hlk_t⟩
          · rcases hrsn_ok.2.2 k hk heq_l with ⟨ti, hti, htrl_ti⟩
            rcases hant_cov k hk heq_l with ⟨horsn_lt, horsn_sz, j, hj, hj_eq⟩
            have hj_sat := hβ j hj
            have hantj : dk6Ant scr1 nc j =
                (scr[4224 + mv + dk6Lit scr rsn_cid.toNat k / 2]?.getD 0xFFFFFFFF#32).toNat := by
              dsimp only [dk6Ant]; rw [hmv_n, hnew_off, hnew_sz, hj_eq]
            rw [hantj, hsat_old _ horsn_lt] at hj_sat
            rcases hj_sat with ⟨m, hm, hm_t⟩
            have hm0 : m = 0 := by omega
            subst hm0
            have hti_lvl :
                (scr[4224 + (scr[4224 + 5 * mv + ti]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
                  0 := by
              have hle := (htr.2.2.2.2.2.1 ti hti).2.2.2.1
              rw [hlvl0] at hle; simp at hle; exact hle
            have hdv : (scr[4224 + 5 * mv + ti]?.getD 0#32).toNat / 2 =
                dk6Lit scr rsn_cid.toNat k / 2 := by
              rw [htrl_ti, fa1_nat_xor1_div2]
            rcases htr.2.2.2.2.2.2.2.2.2.1 ti hti with ⟨_, hpos⟩ | ⟨_, ⟨k0, hk0, hlk0⟩, _⟩
            · dsimp only [mv] at hti_lvl; omega
            · rw [hdv] at hk0 hlk0
              have hk0_0 : k0 = 0 := by omega
              subst hk0_0
              rw [hlk0, htrl_ti, fa1_evalLitVal_xor1, hlk_t] at hm_t
              simp at hm_t
    · by_cases h2lt : c2 < nc
      · rw [hend_old c1 (Nat.lt_trans h12 h2lt), hoff_old c2 h2lt]
        exact hcl.2.2.2 c1 c2 h12 h2lt
      · have heq : c2 = nc := by omega
        subst heq
        rw [hend_old c1 h12, hnew_off]
        exact (hcl.2.2.1 c1 h12).1
  have hu1 : DefK6UnitsOk scr1 := by
    have hnu_le := hu.1
    rcases hnu1 with hnu_eq | ⟨hnu_lt, hnu_add, hnu_set⟩
    · refine dk6_units_congr hmv1 (by rw [hnc_n]; omega) hnu_eq (fun ui hui => ?_)
        (fun cid hcid => by rw [(hcl_old cid hcid).2.1]) hu
      exact hpres _ (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
        (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
    · dsimp only [DefK6UnitsOk]
      rw [hmv_n, hnc_n, hnu_add, fa1_bv32_add1 (by omega)]
      refine ⟨by omega, fun ui hui => ?_⟩
      by_cases hlt : ui < (scr[fkhNunits]?.getD 0#32).toNat
      · have heq_u : scr1[4224 + 41 * mv + ui]? = scr[4224 + 41 * mv + ui]? :=
          hpres _ (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
            (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
        rw [heq_u]
        have ⟨hc_lt, hc_sz⟩ := hu.2 ui hlt
        exact ⟨Nat.lt_succ_of_lt hc_lt, by rw [hsz_old _ hc_lt]; exact hc_sz⟩
      · have heq : ui = (scr[fkhNunits]?.getD 0#32).toNat := by omega
        subst heq
        rw [hnu_set]
        exact ⟨Nat.lt_succ_self nc, hnew_sz⟩
  have hlo_arr : ∀ idx < 4224 + 29 * mv, 4224 ≤ idx → scr1[idx]? = scr[idx]? := fun idx h1 h2 =>
    hpres idx (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
      (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have hwt_arr : ∀ l < 2 * mv, scr1[4224 + 45 * mv + l]? = scr[4224 + 45 * mv + l]? :=
    fun l hl => by
    have hnu_le := hu.1
    exact hpres _ (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
      (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have hw1 : DefK6WatchesOk scr1 := by
    rcases hw with ⟨chs, hch⟩
    refine ⟨chs, dk6_watches_congr hmv1 hnv1 (by rw [hnc_n]; omega)
      (fun l hl => ⟨hlo_arr _ (by have := hcl.1; omega) (by omega),
        hwt_arr l (by have := hcl.1; omega)⟩)
      (fun w hw' => ⟨hlo_arr _ (by omega) (by omega), hlo_arr _ (by omega) (by omega)⟩)
      (fun cid hcid => ⟨hsz_old cid hcid, fun h2 =>
        ⟨hlit_old cid hcid 0 (by omega), hlit_old cid hcid 1 (by omega)⟩⟩) hch⟩
  have htr1 : DefK6TrailOkAt scr1 0 :=
    dk6_trail_congr hmv1 hnv1 (by rw [hnc_n]; omega) hlvl1 hte1 hinc1
      (fun v hv => ⟨hlo_arr _ (by have := hcl.1; omega) (by omega),
        hlo_arr _ (by have := hcl.1; omega) (by omega)⟩)
      (fun i hi => hlo_arr _ (by have := htr.1; have := hcl.1; omega) (by omega))
      (fun l hl => hlo_arr _ (by have := hcl.1; omega) (by omega))
      (fun cid hcid => ⟨hsz_old cid hcid, fun j hj => ⟨j, hj, hlit_old cid hcid j hj⟩,
        fun l ⟨m, hm, hlm⟩ => ⟨m, by rw [hsz_old cid hcid]; exact hm,
          by rw [hlit_old cid hcid m hm]; exact hlm⟩⟩) htr
  have hfl1 : DefK6FlagsClean scr1 :=
    dk6_flagsClean_congr hmv1 hnv1 (fun v hv => by
      rw [hlo_arr _ (by have := hcl.1; omega) (by omega)]) hfl
  refine ⟨hbuf1, hcl1, hu1, hw1, hfl1, by simpa [hnc_ne_inv] using htr1,
    by rw [hnv1]; exact hlit_lt,
    by rw [hmv_n, hlo_arr _ (by have := hcl.1; omega) (by omega)]; exact hlit_un,
    Or.inr ⟨hnc_ne_inv, by rw [hnc_n]; omega, ⟨0, by rw [hnew_sz]; omega, hnew_lit0⟩,
      fun k hk hne => by
        rw [hnew_sz] at hk
        have : k = 0 := by omega
        subst this; exact absurd hnew_lit0 hne⟩⟩

/-- Pure commit lemma for `kissat_def_kitten_assign`: given `DefK6AssignPre scr lit rsn_cid`,
setting `vals[lit] := 1`, `vals[lit^1] := 2`, `lvl[v] := FKH_LVL`, `rsn[v] := rsn_cid`,
`trl[te] := lit`, `FKH_TRL_END := te + 1`, updating `FKH_UNASS`, and updating `flags[v]` bit 0
produces `DefK6Inv scr'`. -/
public theorem dk6_assign_commit_ok {scr scr' : List (BitVec 32)} {lit rsn_cid : BitVec 32}
    (hok : FidK6BufOk scr) (hpre : DefK6AssignPre scr lit rsn_cid)
    (hlen : scr'.length = scr.length)
    (hpres : ∀ idx < scr.length,
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      let v := lit.toNat / 2
      let te := (scr[fkhTrlEnd]?.getD 0#32).toNat
      idx ≠ fkhTrlEnd → idx ≠ fkhUnass →
      idx ≠ 4224 + v → idx ≠ 4224 + mv + v → idx ≠ 4224 + 5 * mv + te →
      idx ≠ 4224 + 6 * mv + v → idx ≠ 4224 + 9 * mv + lit.toNat →
      idx ≠ 4224 + 9 * mv + (lit.toNat ^^^ 1) →
      scr'[idx]? = scr[idx]?)
    (hv1 : scr'[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + lit.toNat]?.getD 0#32 = 1#32)
    (hv2 : scr'[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + (lit.toNat ^^^ 1)]?.getD 0#32 = 2#32)
    (hlv : scr'[4224 + lit.toNat / 2]?.getD 0#32 = scr[fkhLvl]?.getD 0#32)
    (hrs : scr'[4224 + (scr[fkhMaxV]?.getD 0#32).toNat + lit.toNat / 2]? = some rsn_cid)
    (htr_w : scr'[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat +
      (scr[fkhTrlEnd]?.getD 0#32).toNat]?.getD 0#32 = lit)
    (hte' : scr'[fkhTrlEnd]?.getD 0#32 = scr[fkhTrlEnd]?.getD 0#32 + 1#32)
    (hfl_bit2 :
      (scr'[4224 + 6 * (scr[fkhMaxV]?.getD 0#32).toNat + lit.toNat / 2]?.getD 0#32 &&& 2#32) =
      (scr[4224 + 6 * (scr[fkhMaxV]?.getD 0#32).toNat + lit.toNat / 2]?.getD 0#32 &&& 2#32)) :
    DefK6Inv scr' := by
  have hmv_lo := fidK6BufOk_mv_lo hok
  have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok
  have hcl := hpre.1
  have hu := hpre.2.1
  have hw := hpre.2.2.1
  have hfl := hpre.2.2.2.1
  have htr := hpre.2.2.2.2.1
  have hlit_lt := hpre.2.2.2.2.2.1
  have hlit_un := hpre.2.2.2.2.2.2.1
  have hrsn_c := hpre.2.2.2.2.2.2.2
  have hte_lt_nv := dk6_te_lt_nv_of_unass htr hlit_lt hlit_un
  have hnv_le := hcl.1
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nv := (scr[fkhNv]?.getD 0#32).toNat
  let te := (scr[fkhTrlEnd]?.getD 0#32).toNat
  have hhdr : ∀ idx < 4224, idx ≠ fkhTrlEnd → idx ≠ fkhUnass → scr'[idx]? = scr[idx]? :=
    fun idx hlt h1 h2 => hpres idx (by omega) h1 h2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have hhi11 : ∀ idx, 4224 + 11 * mv ≤ idx → idx < scr.length → scr'[idx]? = scr[idx]? :=
    fun idx h1 h2 => hpres idx h2 (by unfold fkhTrlEnd; omega) (by unfold fkhUnass; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by have := fa1_nat_xor1_lt hlit_lt; omega)
  have hmv' : scr'[fkhMaxV]? = scr[fkhMaxV]? := hhdr fkhMaxV (by decide) (by decide) (by decide)
  have hnv' : scr'[fkhNv]? = scr[fkhNv]? := hhdr fkhNv (by decide) (by decide) (by decide)
  have hnc' : scr'[fkhNc]? = scr[fkhNc]? := hhdr fkhNc (by decide) (by decide) (by decide)
  have honc' : scr'[fkhOrigNc]? = scr[fkhOrigNc]? :=
    hhdr fkhOrigNc (by decide) (by decide) (by decide)
  have hlvl' : scr'[fkhLvl]? = scr[fkhLvl]? := hhdr fkhLvl (by decide) (by decide) (by decide)
  have hinc' : scr'[fkhIncons]? = scr[fkhIncons]? :=
    hhdr fkhIncons (by decide) (by decide) (by decide)
  have halen' : scr'[fkhAlen]? = scr[fkhAlen]? := hhdr fkhAlen (by decide) (by decide) (by decide)
  have hacap' : scr'[fkhAcap]? = scr[fkhAcap]? := hhdr fkhAcap (by decide) (by decide) (by decide)
  have hnu' : scr'[fkhNunits]? = scr[fkhNunits]? :=
    hhdr fkhNunits (by decide) (by decide) (by decide)
  have hmv_n : (scr'[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hmv']
  have hnv_n : (scr'[fkhNv]?.getD 0#32).toNat = nv := by rw [hnv']
  have hnc_n : (scr'[fkhNc]?.getD 0#32).toNat = (scr[fkhNc]?.getD 0#32).toNat := by rw [hnc']
  have hte_n : (scr'[fkhTrlEnd]?.getD 0#32).toNat = te + 1 := by
    rw [hte', fa1_bv32_add1 (by dsimp only [te, nv, mv] at *; omega)]
  have hcl_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 29 * mv + cid]? = scr[4224 + 29 * mv + cid]? ∧
      scr'[4224 + 33 * mv + cid]? = scr[4224 + 33 * mv + cid]? ∧
      scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]? := fun cid h => by
    have := hok.2.2.2.2.1
    exact ⟨hhi11 _ (by omega) (by omega), hhi11 _ (by omega) (by omega),
      hhi11 _ (by omega) (by omega)⟩
  have har_eq : ∀ k < (scr[fkhAlen]?.getD 0#32).toNat,
      scr'[4224 + 47 * mv + k]? = scr[4224 + 47 * mv + k]? := fun k hk => by
    have := hok.2.2.2.2.2.1; exact hhi11 _ (by omega) (by omega)
  have hsz_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' cid = dk6Sz scr cid :=
    fun cid h => by dsimp only [dk6Sz, dk6Meta]; rw [hmv_n, (hcl_eq cid h).2.1]
  have hlit_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr cid,
      dk6Lit scr' cid k = dk6Lit scr cid k := fun cid h k hk => by
    have hlt := (hcl.2.2.1 cid h).1
    have hka : dk6Off scr cid + k < (scr[fkhAlen]?.getD 0#32).toNat := by
      unfold dk6End at hlt; split at hlt <;> omega
    dsimp only [dk6Lit, dk6Off]; rw [hmv_n, (hcl_eq cid h).1]
    have heq : 4224 + 47 * mv + (scr[4224 + 29 * mv + cid]?.getD 0#32).toNat + k =
        4224 + 47 * mv + (dk6Off scr cid + k) := by dsimp only [dk6Off, mv]; omega
    rw [heq, har_eq _ hka]
  have hbuf' : FidK6BufOk scr' :=
    fidK6BufOk_of_pres hok hlen hmv' hnc' halen' hacap' fun cid h =>
      ⟨(hcl_eq cid h).1, by rw [(hcl_eq cid h).2.1], by rw [(hcl_eq cid h).2.1], (hcl_eq cid h).2.2⟩
  have hcl' : DefK6ClausesOk scr' := dk6_clauses_congr hmv' hnv' hnc' honc' halen' hcl_eq har_eq hcl
  have hu' : DefK6UnitsOk scr' :=
    dk6_units_congr hmv' (by rw [hnc_n]; exact Nat.le_refl _) hnu'
      (fun ui hui => by have := hu.1; exact hhi11 _ (by omega) (by omega))
      (fun cid h => by rw [(hcl_eq cid h).2.1]) hu
  have hw' : DefK6WatchesOk scr' := by
    rcases hw with ⟨chs, hch⟩
    refine ⟨chs, dk6_watches_congr hmv' hnv' (by rw [hnc_n]; exact Nat.le_refl _)
      (fun l hl => ⟨hhi11 _ (by omega) (by omega), hhi11 _ (by omega) (by omega)⟩)
      (fun w hw' => by have := hok.2.2.2.2.1; exact ⟨hhi11 _ (by omega) (by omega),
        hhi11 _ (by omega) (by omega)⟩)
      (fun cid h => ⟨hsz_eq cid h, fun h2 => ⟨hlit_eq cid h 0 (by omega),
        hlit_eq cid h 1 (by omega)⟩⟩) hch⟩
  have hfl' : DefK6FlagsClean scr' := by
    refine dk6_flagsClean_congr hmv' hnv' (fun v hv => ?_) hfl
    by_cases hveq : v = lit.toNat / 2
    · subst hveq; exact hfl_bit2
    · rw [hpres (4224 + 6 * mv + v) (by omega) (by unfold fkhTrlEnd; omega)
        (by unfold fkhUnass; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by have := fa1_nat_xor1_lt hlit_lt; omega)]
  have htrl_old : ∀ i < te, scr'[4224 + 5 * mv + i]? = scr[4224 + 5 * mv + i]? := fun i hi =>
    hpres _ (by omega) (by unfold fkhTrlEnd; omega) (by unfold fkhUnass; omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by have := fa1_nat_xor1_lt hlit_lt; omega)
  have htrl_ne_v : ∀ i < te, (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 :=
    fun i hi heq => ((htr.2.2.2.2.1 lit.toNat hlit_lt).mpr ⟨i, hi, heq⟩) hlit_un
  have hvar_old : ∀ v < nv, v ≠ lit.toNat / 2 →
      scr'[4224 + v]? = scr[4224 + v]? ∧ scr'[4224 + mv + v]? = scr[4224 + mv + v]? :=
    fun v hv hne =>
      ⟨hpres _ (by omega) (by unfold fkhTrlEnd; omega) (by unfold fkhUnass; omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by have := fa1_nat_xor1_lt hlit_lt; omega),
       hpres _ (by omega) (by unfold fkhTrlEnd; omega) (by unfold fkhUnass; omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by have := fa1_nat_xor1_lt hlit_lt; omega)⟩
  have hval_old : ∀ l < 2 * nv, l / 2 ≠ lit.toNat / 2 →
      scr'[4224 + 9 * mv + l]? = scr[4224 + 9 * mv + l]? := fun l hl hne =>
    hpres _ (by omega) (by unfold fkhTrlEnd; omega) (by unfold fkhUnass; omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by
        intro heq; have : l = lit.toNat ^^^ 1 := by omega
        have := fa1_nat_xor1_div2 lit.toNat; omega)
  have hlvl_le_te1 : (scr[fkhLvl]?.getD 0#32).toNat ≤ te + 1 := by
    have h2 := htr.2.1; split at h2 <;> dsimp only [te] at * <;> omega
  have htr' : DefK6TrailOk scr' := by
    dsimp only [DefK6TrailOk, DefK6TrailOkAt]
    rw [hmv_n, hnv_n, hnc_n, hlvl', hte_n, hinc']
    refine ⟨by omega, hlvl_le_te1, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun i hi => ?_,
      fun i j hij hj => ?_, fun v hv => ?_, fun i j hji hi => ?_, fun i hi => ?_,
      fun hne => ?_⟩
    · by_cases hdv : l / 2 = lit.toNat / 2
      · have hx := fa1_nat_xor1_eq lit.toNat
        have hpar : l = lit.toNat ∨ l = lit.toNat ^^^ 1 := by omega
        rcases hpar with rfl | rfl
        · exact Or.inr (Or.inl hv1)
        · exact Or.inr (Or.inr hv2)
      · rw [hval_old l hl hdv]; exact htr.2.2.1 l hl
    · by_cases hdv : l / 2 = lit.toNat / 2
      · have hx := fa1_nat_xor1_eq lit.toNat
        have hpar : l = lit.toNat ∨ l = lit.toNat ^^^ 1 := by omega
        rcases hpar with rfl | rfl
        · rw [hv1, hv2]; simp
        · rw [fa1_nat_xor1_inv, hv2, hv1]; simp
      · rw [hval_old l hl hdv, hval_old (l ^^^ 1) (fa1_nat_xor1_lt hl)
          (by rw [fa1_nat_xor1_div2]; exact hdv)]
        exact htr.2.2.2.1 l hl
    · by_cases hdv : l / 2 = lit.toNat / 2
      · have hx := fa1_nat_xor1_eq lit.toNat
        have hpar : l = lit.toNat ∨ l = lit.toNat ^^^ 1 := by omega
        constructor
        · intro _; exact ⟨te, Nat.lt_succ_self te, by rw [htr_w]; exact hdv.symm⟩
        · intro _; rcases hpar with rfl | rfl
          · rw [hv1]; decide
          · rw [hv2]; decide
      · rw [hval_old l hl hdv]
        constructor
        · intro hnz
          rcases (htr.2.2.2.2.1 l hl).mp hnz with ⟨i, hi, hi_eq⟩
          exact ⟨i, by omega, by rw [htrl_old i hi]; exact hi_eq⟩
        · rintro ⟨i, hi, hi_eq⟩
          by_cases hlt : i < te
          · rw [htrl_old i hlt] at hi_eq
            exact (htr.2.2.2.2.1 l hl).mpr ⟨i, hlt, hi_eq⟩
          · have heq : i = te := by omega
            subst heq; rw [htr_w] at hi_eq; exact absurd hi_eq.symm hdv
    · by_cases hlt : i < te
      · rw [htrl_old i hlt]
        have hi0 := htr.2.2.2.2.2.1 i hlt
        have hli : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat < 2 * nv := hi0.1
        have hne := htrl_ne_v i hlt
        rw [hval_old _ hli hne, hval_old _ (fa1_nat_xor1_lt hli)
          (by rw [fa1_nat_xor1_div2]; exact hne), (hvar_old _ (by omega) hne).1]
        exact hi0
      · have heq : i = te := by omega
        subst heq; rw [htr_w, hv1, hv2, hlv]
        exact ⟨hlit_lt, rfl, rfl, Nat.le_refl _, hlvl_le_te1⟩
    · by_cases hjlt : j < te
      · rw [htrl_old i (Nat.lt_trans hij hjlt), htrl_old j hjlt]
        have hli : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat < 2 * nv :=
          (htr.2.2.2.2.2.1 i (Nat.lt_trans hij hjlt)).1
        have hlj : (scr[4224 + 5 * mv + j]?.getD 0#32).toNat < 2 * nv :=
          (htr.2.2.2.2.2.1 j hjlt).1
        rw [(hvar_old _ (by omega) (htrl_ne_v i (Nat.lt_trans hij hjlt))).1,
          (hvar_old _ (by omega) (htrl_ne_v j hjlt)).1]
        exact htr.2.2.2.2.2.2.1 i j hij hjlt
      · have heq : j = te := by omega
        subst heq; rw [htrl_old i (by omega), htr_w, hlv]
        have hli : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat < 2 * nv :=
          (htr.2.2.2.2.2.1 i (by omega)).1
        rw [(hvar_old _ (by omega) (htrl_ne_v i (by omega))).1]
        exact ⟨htrl_ne_v i (by omega), (htr.2.2.2.2.2.1 i (by omega)).2.2.2.1⟩
    · intro h0
      by_cases hveq : v = lit.toNat / 2
      · subst hveq
        have hx := fa1_nat_xor1_eq lit.toNat
        have hpar : 2 * (lit.toNat / 2) = lit.toNat ∨ 2 * (lit.toNat / 2) = lit.toNat ^^^ 1 := by
          omega
        rcases hpar with h | h
        · rw [h, hv1] at h0; cases h0
        · rw [h, hv2] at h0; cases h0
      · rw [hval_old (2 * v) (by omega) (by omega)] at h0
        rw [(hvar_old v hv hveq).1, (hvar_old v hv hveq).2]
        exact htr.2.2.2.2.2.2.2.1 v hv h0
    · by_cases hilt : i < te
      · rw [htrl_old i hilt, htrl_old j (Nat.lt_trans hji hilt)]
        have hli : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat < 2 * nv :=
          (htr.2.2.2.2.2.1 i hilt).1
        have hlj : (scr[4224 + 5 * mv + j]?.getD 0#32).toNat < 2 * nv :=
          (htr.2.2.2.2.2.1 j (Nat.lt_trans hji hilt)).1
        rw [(hvar_old _ (by omega) (htrl_ne_v i hilt)).1,
          (hvar_old _ (by omega) (htrl_ne_v j (Nat.lt_trans hji hilt))).1,
          (hvar_old _ (by omega) (htrl_ne_v i hilt)).2]
        exact htr.2.2.2.2.2.2.2.2.1 i j hji hilt
      · have heq : i = te := by omega
        subst heq; rw [htr_w, htrl_old j (by omega), hlv, hrs, Option.getD_some]
        have hlj : (scr[4224 + 5 * mv + j]?.getD 0#32).toNat < 2 * nv :=
          (htr.2.2.2.2.2.1 j (by omega)).1
        rw [(hvar_old _ (by omega) (htrl_ne_v j (by omega))).1]
        intro _ hlv_eq
        rcases hrsn_c with ⟨_, _, hall_lt⟩ | ⟨hne_r, _⟩
        · have := hall_lt j (by omega); rw [hlv_eq] at this; omega
        · exact hne_r
    · by_cases hilt : i < te
      · rw [htrl_old i hilt]
        have hli : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat < 2 * nv :=
          (htr.2.2.2.2.2.1 i hilt).1
        rw [(hvar_old _ (by omega) (htrl_ne_v i hilt)).1,
          (hvar_old _ (by omega) (htrl_ne_v i hilt)).2]
        rcases htr.2.2.2.2.2.2.2.2.2.1 i hilt with hdec | ⟨hrlt, hmem, hoth⟩
        · exact Or.inl hdec
        · right
          refine ⟨hrlt, ?_, ?_⟩
          · rcases hmem with ⟨k, hk, hlk⟩
            exact ⟨k, by rw [hsz_eq _ hrlt]; exact hk, by rw [hlit_eq _ hrlt k hk]; exact hlk⟩
          · intro k hk hne'
            rw [hsz_eq _ hrlt] at hk
            rw [hlit_eq _ hrlt k hk] at hne' ⊢
            rcases hoth k hk hne' with ⟨j, hji, hj⟩
            exact ⟨j, hji, by rw [htrl_old j (Nat.lt_trans hji hilt)]; exact hj⟩
      · have heq : i = te := by omega
        subst heq; rw [htr_w, hlv, hrs, Option.getD_some]
        rcases hrsn_c with ⟨hinv, hpos, _⟩ | ⟨_, hrlt, hmem, hoth⟩
        · exact Or.inl ⟨hinv, hpos⟩
        · right
          refine ⟨hrlt, ?_, ?_⟩
          · rcases hmem with ⟨k, hk, hlk⟩
            exact ⟨k, by rw [hsz_eq _ hrlt]; exact hk, by rw [hlit_eq _ hrlt k hk]; exact hlk⟩
          · intro k hk hne'
            rw [hsz_eq _ hrlt] at hk
            rw [hlit_eq _ hrlt k hk] at hne' ⊢
            rcases hoth k hk hne' with ⟨j, hj, hj_eq⟩
            exact ⟨j, hj, by rw [htrl_old j hj]; exact hj_eq⟩
    · have ⟨hielt, hiall⟩ := htr.2.2.2.2.2.2.2.2.2.2 hne
      refine ⟨hielt, fun k hk => ?_⟩
      rw [hsz_eq _ hielt] at hk
      rw [hlit_eq _ hielt k hk]
      rcases hiall k hk with ⟨i, hi, hti, hl0⟩
      have hli : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat < 2 * nv := (htr.2.2.2.2.2.1 i hi).1
      have hdv : dk6Lit scr (scr[fkhIncons]?.getD 0xFFFFFFFF#32).toNat k / 2 =
          (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 := by rw [hti, fa1_nat_xor1_div2]
      refine ⟨i, by omega, by rw [htrl_old i hi]; exact hti, ?_⟩
      rw [hdv, (hvar_old _ (by omega) (htrl_ne_v i hi)).1, ← hdv]; exact hl0
  exact ⟨hbuf', hcl', hu', hw', htr', hfl'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition