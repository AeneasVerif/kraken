/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.WebPki
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki.Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof for `asym_atv_val_eq_canon`

Proves `asym_atv_val_eq_canon_wp` against `asymAtvValEqCanonSpec ro` (RFC 5280 §7.1 streaming
canonicalized ATV value comparison using `canonStream_eq_normalizeDirBytes`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.WebPki
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem lt_len_of_getElem?_some {xs : List UInt8} {i : Nat} {x : UInt8}
    (h : xs[i]? = some x) : i < xs.length :=
  Nat.lt_of_not_ge fun hge => by rw [List.getElem?_eq_none hge] at h; cases h

private theorem skipSpacesFrom_bounds_local (bs : List UInt8) :
    ∀ fuel pos, pos ≤ bs.length → bs.length - pos ≤ fuel →
      pos ≤ skipSpacesFrom fuel bs pos ∧ skipSpacesFrom fuel bs pos ≤ bs.length ∧
      bs[skipSpacesFrom fuel bs pos]? ≠ some 0x20
  | 0, pos, hle, hfuel => by
    have heq : pos = bs.length := by omega
    subst heq; refine ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩; simp [skipSpacesFrom]
  | fuel + 1, pos, hle, hfuel => by
    dsimp only [skipSpacesFrom]
    split
    · rename_i hget
      have hlt : pos < bs.length := lt_len_of_getElem?_some hget
      obtain ⟨h1, h2, hne⟩ := skipSpacesFrom_bounds_local bs fuel (pos + 1) (by omega) (by omega)
      exact ⟨by omega, h2, hne⟩
    · rename_i hne
      exact ⟨Nat.le_refl _, hle, fun h => hne h⟩

private theorem nextCanonByte_bounds {bs : List UInt8} {pos : Nat} {started : Bool}
    (hle : pos ≤ bs.length) :
    let step := nextCanonByte bs pos started
    step.2.1 ≤ bs.length ∧ step.2.2 = true ∧ (∀ b, step.1 = some b → pos < step.2.1) := by
  unfold nextCanonByte
  have hbd0 : pos ≤ (if !started then skipSpacesFrom (bs.length - pos) bs pos else pos) ∧
      (if !started then skipSpacesFrom (bs.length - pos) bs pos else pos) ≤ bs.length := by
    cases started
    · obtain ⟨h1, h2, _⟩ := skipSpacesFrom_bounds_local bs (bs.length - pos) pos hle (Nat.le_refl _)
      exact ⟨h1, h2⟩
    · exact ⟨Nat.le_refl _, hle⟩
  generalize hp0 :
    (if !started then skipSpacesFrom (bs.length - pos) bs pos else pos) = p0 at hbd0 ⊢
  dsimp only
  cases hget : bs[p0]? with
  | none => exact ⟨hbd0.2, rfl, fun _ h => by cases h⟩
  | some c =>
    have hp0lt : p0 < bs.length := lt_len_of_getElem?_some hget
    by_cases hsp : c = 0x20
    · subst hsp; simp only [beq_self_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, hne⟩ :=
        skipSpacesFrom_bounds_local bs (bs.length - p0) p0 (by omega) (Nat.le_refl _)
      have hlt1 : p0 < skipSpacesFrom (bs.length - p0) bs p0 :=
        Nat.lt_of_le_of_ne h1 (fun heq => hne (heq ▸ hget))
      split
      · exact ⟨h2, rfl, fun _ h => by cases h⟩
      · exact ⟨h2, rfl, fun _ _ => by dsimp only; omega⟩
    · simp only [beq_eq_false_iff_ne.mpr hsp, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, trivial, fun _ _ => by omega⟩

private theorem canonStreamAux_fuel_indep (bs : List UInt8) :
    ∀ f1 f2 pos started, pos ≤ bs.length → bs.length - pos < f1 → bs.length - pos < f2 →
      canonStreamAux f1 bs pos started = canonStreamAux f2 bs pos started
  | 0, _, _, _, _, h1, _ => by omega
  | _, 0, _, _, _, _, h2 => by omega
  | f1 + 1, f2 + 1, pos, started, hle, h1, h2 => by
    unfold canonStreamAux
    obtain ⟨hpos', hst', hinc⟩ :=
      nextCanonByte_bounds (bs := bs) (pos := pos) (started := started) hle
    cases hstep : nextCanonByte bs pos started with
    | mk opt rest =>
      rcases rest with ⟨pos', started'⟩
      cases opt with
      | none => rfl
      | some b =>
        rw [hstep] at hpos' hst' hinc
        dsimp only at hpos' hst' hinc ⊢
        have hlt : pos < pos' := hinc b rfl
        congr 1
        exact canonStreamAux_fuel_indep bs f1 f2 pos' started' hpos' (by omega) (by omega)

private theorem canonStreamAux_unfold {bs : List UInt8} {pos : Nat} {started : Bool}
    (hle : pos ≤ bs.length) :
    canonStreamAux (bs.length - pos + 1) bs pos started =
      match nextCanonByte bs pos started with
      | (none, _, _) => []
      | (some b, pos', started') =>
        b :: canonStreamAux (bs.length - pos' + 1) bs pos' started' := by
  conv => lhs; unfold canonStreamAux
  obtain ⟨hpos', _, hinc⟩ := nextCanonByte_bounds (bs := bs) (pos := pos) (started := started) hle
  cases hstep : nextCanonByte bs pos started with
  | mk opt rest =>
    rcases rest with ⟨pos', started'⟩
    cases opt with
    | none => rfl
    | some b =>
      rw [hstep] at hpos' hinc
      dsimp only at hpos' hinc ⊢
      have hlt : pos < pos' := hinc b rfl
      congr 1
      exact canonStreamAux_fuel_indep bs (bs.length - pos) (bs.length - pos' + 1)
        pos' started' hpos' (by omega) (by omega)

private theorem sep_eq_eq_iff {m1 m2 m m' : Mem 64} (h : (Eq m1 ⋆ Eq m2) m) :
    (Eq m1 ⋆ Eq m2) m' ↔ m' = m := by
  obtain ⟨a, b, hu, hd, rfl, rfl⟩ := sep_iff.mp h
  constructor
  · intro h'; obtain ⟨a', b', hu', _, rfl, rfl⟩ := sep_iff.mp h'; rw [← hu', hu]
  · rintro rfl; exact sep_iff.mpr ⟨m1, m2, hu, hd, rfl, rfl⟩

private theorem wpRoInd_sa_cell64_zero {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64),
      (cell64 p 0#64 ⋆ H) m1 →
      (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 8) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 8) m_out) (body p done) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc 8 8 (fun p done =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p) (body p done)) k) m := by
  refine wpRoInd_sa_region hm ⟨by decide, ⟨2, rfl⟩, by decide⟩
    fun p m0 hm0 hDisj0 _ _ _ done hdone => ?_
  obtain ⟨v0, hm0c⟩ := region_to_cell64 hm0
  obtain ⟨hSt, hm1⟩ := store_cell64 0#64 hm0c
  refine ⟨hSt, hbody p _ hm1 (fun hd => storeMem_inter_eq_empty_of_disjoint (hDisj0 hd) hSt)
    done hdone⟩

private theorem wpRoInd_sa_cell8_zero {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64),
      (cell8 p 0#8 ⋆ H) m1 →
      (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 1) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p 1) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 1) m_out) (body p done) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc 1 1 (fun p done =>
      .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0#32, ()) } fun z =>
      .store (t := i8) (Arg.var z.fst) (Arg.var p) (body p done)) k) m := by
  refine wpRoInd_sa_region hm ⟨by decide, ⟨16, rfl⟩, by decide⟩
    fun p m0 hm0 hDisj0 _ _ _ done hdone => ?_
  obtain ⟨v0, hm0c⟩ := region_to_cell8 hm0
  obtain ⟨hSt, hm1⟩ := store_cell (t := i8) 0#8 (by decide) hm0c
  refine ⟨hSt, hbody p _ hm1 (fun hd => storeMem_inter_eq_empty_of_disjoint (hDisj0 hd) hSt)
    done hdone⟩

private theorem cell64_same_dom {p v1 v2 : BitVec 64} {m1 m2 : Mem 64}
    (h1 : cell64 p v1 m1) (h2 : cell64 p v2 m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 :=
  region_same_dom (cell_to_region (b := 8) h1) (cell_to_region (b := 8) h2)

private theorem cell8_same_dom {p : BitVec 64} {v1 v2 : BitVec 8} {m1 m2 : Mem 64}
    (h1 : cell8 p v1 m1) (h2 : cell8 p v2 m2) : ∀ k, k ∈ m1 ↔ k ∈ m2 :=
  region_same_dom (cell_to_region (b := 1) h1) (cell_to_region (b := 1) h2)

private theorem eq_same_dom {m0 m1 m2 : Mem 64} (h1 : Eq m0 m1) (h2 : Eq m0 m2) :
    ∀ k, k ∈ m1 ↔ k ∈ m2 := fun _ => by subst h1; subst h2; rfl

private theorem wpRoInd_call_next_canon {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m mBase : Mem 64} {sPtr posPtr stPtr outPtr : BitVec 64}
    {cbs : CBS} {bs : List UInt8} {pos : Nat} {started : BitVec 8}
    {Rs Rother : Mem 64 → Prop} {k : Tup Val [i32] → Expr Val Cont rs}
    (hNext : Γ.Has "asym_next_canon_byte" (asymNextCanonByteSpec ro))
    (hbsLen : bs.length = cbs.len.toNat) (hposLe : pos ≤ bs.length)
    (hmBase : (Eq (cbs.At sPtr) ⋆ Rs) mBase)
    (hFbBase : WebPkiFrameBytesReadable ro mBase Rs cbs.data bs)
    (hm : (Eq mBase ⋆ cell64 posPtr (BitVec.ofNat 64 pos) ⋆ cell8 stPtr started ⋆
      region outPtr 1 ⋆ Rother) m)
    (hInter : mBase.inter ro.mem = ∅ → m.inter ro.mem = ∅)
    (hkNone : (nextCanonByte bs pos (started != 0#8)).1 = none →
      ∀ m', (Eq mBase ⋆
        cell64 posPtr (BitVec.ofNat 64 (nextCanonByte bs pos (started != 0#8)).2.1) ⋆
        cell8 stPtr (if started = 0#8 then 1#8 else started) ⋆ region outPtr 1 ⋆ Rother) m' →
      (mBase.inter ro.mem = ∅ → m'.inter ro.mem = ∅) →
      wpRoInd ro Γ Ψ Q X (k (0#32, ())) m')
    (hkSome : ∀ b m', (nextCanonByte bs pos (started != 0#8)).1 = some b →
      (Eq mBase ⋆ cell64 posPtr (BitVec.ofNat 64 (nextCanonByte bs pos (started != 0#8)).2.1) ⋆
        cell8 stPtr (if started = 0#8 then 1#8 else started) ⋆ cell8 outPtr b.toBitVec ⋆ Rother)
        m' →
      (mBase.inter ro.mem = ∅ → m'.inter ro.mem = ∅) →
      wpRoInd ro Γ Ψ Q X (k (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i32]) "asym_next_canon_byte"
      (Arg.var sPtr, Arg.var posPtr, Arg.var stPtr, Arg.var outPtr, ()) k) m := by
  obtain ⟨mRs, hmBaseSplit, hRs⟩ :=
    sep_exists_split (by fperm hmBase : (Rs ⋆ Eq (cbs.At sPtr)) mBase)
  obtain ⟨mOth, hmOthSplit, hOth⟩ := sep_exists_split (by fperm hm :
    (Rother ⋆ (Eq mBase ⋆ cell64 posPtr (BitVec.ofNat 64 pos) ⋆ cell8 stPtr started ⋆
      region outPtr 1)) m)
  have hmUnpack : (Eq (cbs.At sPtr) ⋆ cell64 posPtr (BitVec.ofNat 64 pos) ⋆ cell8 stPtr started ⋆
      region outPtr 1 ⋆ (Eq mRs ⋆ Eq mOth)) m := by
    have h1 := sep_subst_eq_l (by fperm hmOthSplit : (Eq mBase ⋆ _) m) hmBaseSplit
    fperm h1
  have hfit : bs.length < 2 ^ 64 := hbsLen ▸ cbs.len.isLt
  have hposToNat : (BitVec.ofNat 64 pos).toNat = pos := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hFbCall : WebPkiFrameBytesReadable ro m (Eq mRs ⋆ Eq mOth) cbs.data bs := by
    rcases hFbBase with hram | ⟨hdisj, hro⟩
    · refine Or.inl fun mr hmr => ?_
      obtain ⟨m1, m2, hu, hd, rfl, rfl⟩ := sep_iff.mp hmr
      obtain ⟨R', hR'⟩ := hram mRs hRs
      have h12 : (Eq mRs ⋆ Eq mOth) mr := sep_iff.mpr ⟨mRs, mOth, hu, hd, rfl, rfl⟩
      exact ⟨R' ⋆ Eq mOth, by have h := sep_subst_eq_l h12 hR'; fperm h⟩
    · exact Or.inr ⟨hInter hdisj, hro⟩
  let step := nextCanonByte bs pos (started != 0#8)
  let pos' := BitVec.ofNat 64 step.2.1
  let st' : BitVec 8 := if started = 0#8 then 1#8 else started
  let PostN : Post [i32] := fun r m' =>
    match step.1 with
    | none =>
      r.1 = 0#32 ∧ (Eq (cbs.At sPtr) ⋆ cell64 posPtr pos' ⋆ cell8 stPtr st' ⋆
        region outPtr 1 ⋆ (Eq mRs ⋆ Eq mOth)) m'
    | some b =>
      r.1 = 1#32 ∧ (Eq (cbs.At sPtr) ⋆ cell64 posPtr pos' ⋆ cell8 stPtr st' ⋆
        cell8 outPtr b.toBitVec ⋆ (Eq mRs ⋆ Eq mOth)) m'
  refine wpRoInd_call_has hNext PostN ?_ ?_
  · dsimp only [asymNextCanonByteSpec, vals, Arg.val]
    refine ⟨cbs, BitVec.ofNat 64 pos, started, bs, Eq mRs ⋆ Eq mOth, hbsLen,
      by rw [hposToNat]; exact hposLe, hmUnpack, hFbCall, ?_⟩
    rw [hposToNat]
    cases hs1 : step.1 with
    | none =>
      intro m' hm'; dsimp only [PostN]; rw [hs1]; exact ⟨rfl, hm'⟩
    | some b =>
      intro m' hm'; dsimp only [PostN]; rw [hs1]; exact ⟨rfl, hm'⟩
  · rintro ⟨rc, ⟨⟩⟩ m' hPost
    dsimp only [PostN] at hPost
    have hmBase' : (Eq (cbs.At sPtr) ⋆ Eq mRs) mBase := by fperm hmBaseSplit
    have hpack : ∀ (Pout : Mem 64 → Prop),
        (Eq (cbs.At sPtr) ⋆ cell64 posPtr pos' ⋆ cell8 stPtr st' ⋆ Pout ⋆ (Eq mRs ⋆ Eq mOth)) m' →
        (Eq mBase ⋆ cell64 posPtr pos' ⋆ cell8 stPtr st' ⋆ Pout ⋆ Rother) m' := fun Pout h' => by
      have h1 : ((Eq (cbs.At sPtr) ⋆ Eq mRs) ⋆
          (cell64 posPtr pos' ⋆ cell8 stPtr st' ⋆ Pout ⋆ Eq mOth)) m' := by fperm h'
      have h2 : (Eq mBase ⋆ (cell64 posPtr pos' ⋆ cell8 stPtr st' ⋆ Pout ⋆ Eq mOth)) m' :=
        sep_mono (fun _ h => ((sep_eq_eq_iff hmBase').mp h).symm) h1
      have h3 := sep_subst_eq_l (by fperm h2 : (Eq mOth ⋆ _) m') hOth
      fperm h3
    have hRdom : ∀ mr1 mr2, (Eq mRs ⋆ Eq mOth) mr1 → (Eq mRs ⋆ Eq mOth) mr2 →
        ∀ k, k ∈ mr1 ↔ k ∈ mr2 :=
      same_dom_sep_2 (fun _ _ => eq_same_dom) (fun _ _ => eq_same_dom)
    cases hs1 : step.1 with
    | none =>
      rw [hs1] at hPost; obtain ⟨rfl, hm'⟩ := hPost
      have hdom : ∀ a, a ∈ m ↔ a ∈ m' :=
        sep_same_dom
          (same_dom_sep_2
            (same_dom_sep_2
              (same_dom_sep_2 (fun _ _ => cbs_At_same_dom) (fun _ _ => cell64_same_dom))
              (fun _ _ => cell8_same_dom))
            (fun _ _ => region_same_dom))
          hRdom hmUnpack hm'
      exact hkNone hs1 m' (hpack _ hm') (fun hd => mem_inter_ro_of_same_dom hdom (hInter hd))
    | some b =>
      rw [hs1] at hPost; obtain ⟨rfl, hm'⟩ := hPost
      have hdom : ∀ a, a ∈ m ↔ a ∈ m' :=
        sep_same_dom
          (same_dom_sep_2
            (same_dom_sep_2
              (same_dom_sep_2 (fun _ _ => cbs_At_same_dom) (fun _ _ => cell64_same_dom))
              (fun _ _ => cell8_same_dom))
            (fun _ _ => cell8_region_same_dom))
          hRdom hmUnpack hm'
      exact hkSome b m' hs1 (hpack _ hm') (fun hd => mem_inter_ro_of_same_dom hdom (hInter hd))

/-- Canonical FrameCalc V2.9 WP proof for `asym_atv_val_eq_canon`. -/
public theorem asym_atv_val_eq_canon_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNormTag : Γ.Has "asym_is_norm_dir_tag" asymIsNormDirTagSpec)
    (hCharset : Γ.Has "asym_check_dir_charset" (asymCheckDirCharsetSpec ro))
    (hNext : Γ.Has "asym_next_canon_byte" (asymNextCanonByteSpec ro))
    (hMemeq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro)) :
    ∀ a m Q X, asymAtvValEqCanonSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ asym_atv_val_eq_canon_body a m Q X := by
  rintro ⟨aPtr, tagA, bPtr, tagB, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd asym_atv_val_eq_canon_body
  dsimp only [asymAtvValEqCanonSpec] at hspec
  obtain ⟨_, ca, cb, Ra, Rb, aBs, bBs, hmA, hmB, haLen, hbLen, hFbA, hFbB, hQ⟩ := hspec
  let tA := UInt8.ofBitVec tagA
  let tB := UInt8.ofBitVec tagB
  have hBrA : BytesReadable ro m ca.data aBs :=
    bytesReadable_of_frame (by fperm hmA : (Eq (ca.At aPtr) ⋆ Ra) m) hFbA
  have hBrB : BytesReadable ro m cb.data bBs :=
    bytesReadable_of_frame (by fperm hmB : (Eq (cb.At bPtr) ⋆ Rb) m) hFbB
  -- Outer join group: fallback when `!(isNormalizableDirTag tA && isNormalizableDirTag tB)`
  refine wpRoInd_join_group
    (fun () m' => m' = m ∧ (isNormalizableDirTag tA && isNormalizableDirTag tB) = false) ?_ ?_
  · rintro _ ⟨⟩ m' ⟨rfl, hNotNorm⟩
    have hAtvEq : atvValMatchesCanon aBs tA bBs tB = (tA == tB && aBs == bBs) := by
      unfold atvValMatchesCanon; simp [hNotNorm]
    rw [hAtvEq] at hQ
    dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
      liftCmp, CmpOp.evalBits, i8, i32, i64]
    by_cases htEq : tA = tB
    · have hzv : (BitVec.setWidth 32 tagA != BitVec.setWidth 32 tagB) = false := by
        have htBv : tagA = tagB := by
          have := congrArg UInt8.toBitVec htEq; simpa [tA, tB] using this
        rw [htBv]; simp
      refine ⟨fun ht => absurd (hzv.symm.trans ht) (by decide), fun _ => ?_⟩
      refine ⟨ca.len, load_cbs_len_ro hmA, cb.len, load_cbs_len_ro hmB, ?_⟩
      by_cases hLenEq : ca.len = cb.len
      · have hNeLF : (ca.len != cb.len) = false := by rw [hLenEq]; simp
        refine ⟨fun ht => absurd (hNeLF.symm.trans ht) (by decide), fun _ => ?_⟩
        refine ⟨ca.len, load_cbs_len_ro hmA, ?_⟩
        by_cases hL0 : ca.len = 0#64
        · have hEq0T : (ca.len == 0#64) = true := by rw [hL0]; rfl
          refine ⟨fun _ => ?_, fun hf => absurd (hEq0T.symm.trans hf) (by decide)⟩
          have haNil : aBs = [] := List.eq_nil_of_length_eq_zero (by rw [haLen, hL0]; rfl)
          have hbNil : bBs = [] :=
            List.eq_nil_of_length_eq_zero (by rw [hbLen, ← hLenEq, hL0]; rfl)
          subst haNil; subst hbNil; rw [htEq] at hQ
          change Q (1#32, ()) m'; simpa using hQ
        · have hEq0F : (ca.len == 0#64) = false := beq_eq_false_iff_ne.mpr hL0
          refine ⟨fun ht => absurd (hEq0F.symm.trans ht) (by decide), fun _ => ?_⟩
          refine wpRoInd_join_group (fun r m'' => m'' = m' ∧
              r.1 = (if aBs = bBs then 1#32 else 0#32)) ?_ ?_
          · rintro _ ⟨rc, ⟨⟩⟩ m'' ⟨rfl, rfl⟩
            change Q (if aBs = bBs then 1#32 else 0#32, ()) m''
            rw [htEq] at hQ; simp only [beq_self_eq_true, Bool.true_and] at hQ
            by_cases hEq : aBs = bBs <;> simpa [hEq] using hQ
          · intro Jr hJr
            refine ⟨ca.data, load_cbs_data_ro hmA, cb.data, load_cbs_data_ro hmB,
              ca.len, load_cbs_len_ro hmA, ?_⟩
            refine wpRoInd_call_ct_memeq hMemeq haLen (by rw [hbLen, ← hLenEq]; rfl) hBrA hBrB ?_
            dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
              CmpOp.evalBits, i64]
            by_cases hEq : aBs = bBs
            · rw [ite_eq_left hEq]
              exact ⟨fun _ => hJr (1#32, ()) m' ⟨rfl, by simp [hEq]⟩,
                fun hf => absurd hf (by decide)⟩
            · rw [ite_eq_right hEq]
              exact ⟨fun ht => absurd ht (by decide),
                fun _ => hJr (0#32, ()) m' ⟨rfl, by simp [hEq]⟩⟩
      · have hNeL : (ca.len != cb.len) = true := bne_iff_ne.mpr hLenEq
        refine ⟨fun _ => ?_, fun hf => absurd (hNeL.symm.trans hf) (by decide)⟩
        have hNeBs : aBs ≠ bBs := fun heq => hLenEq (BitVec.eq_of_toNat_eq (by
          rw [← haLen, ← hbLen, heq]))
        rw [beq_eq_false_iff_ne.mpr hNeBs] at hQ
        dsimp only [wpRoInd, vals, Arg.val]; simpa using hQ
    · have hzv : (BitVec.setWidth 32 tagA != BitVec.setWidth 32 tagB) = true := by
        rw [bne_iff_ne]; intro heq
        exact htEq ((bv8_zext32_eq_iff tA tB).mp (by simpa [tA, tB] using heq))
      refine ⟨fun _ => ?_, fun hf => absurd (hzv.symm.trans hf) (by decide)⟩
      rw [beq_eq_false_iff_ne.mpr htEq] at hQ
      dsimp only [wpRoInd, vals, Arg.val]; simpa using hQ
  · intro Jf hJf
    -- 1) `asym_is_norm_dir_tag(tag_a)`
    refine wpRoInd_call_has hNormTag
      (fun r m' => r.1 = (if isNormalizableDirTag tA then 1#32 else 0#32) ∧ m' = m)
      ⟨rfl, rfl⟩ fun ⟨ra, ⟨⟩⟩ m' ⟨hra, hm'⟩ => ?_
    subst hra; subst m'
    cases hNa : isNormalizableDirTag tA with
    | false =>
      exact wpRoInd_jnz_ne0_0 (hJf () m ⟨rfl, by simp [hNa]⟩)
    | true =>
      refine wpRoInd_jnz_ne0_1 ?_
      -- 2) `asym_is_norm_dir_tag(tag_b)`
      refine wpRoInd_call_has hNormTag
        (fun r m' => r.1 = (if isNormalizableDirTag tB then 1#32 else 0#32) ∧ m' = m)
        ⟨rfl, rfl⟩ fun ⟨rb, ⟨⟩⟩ m' ⟨hrb, hm'⟩ => ?_
      subst hrb; subst m'
      cases hNb : isNormalizableDirTag tB with
      | false =>
        exact wpRoInd_jnz_ne0_0 (hJf () m ⟨rfl, by simp [hNb]⟩)
      | true =>
        refine wpRoInd_jnz_ne0_1 ?_
        -- 3) `asym_check_dir_charset(a, tag_a)`
        refine wpRoInd_call_has hCharset
          (fun r m' => r.1 = (if checkDirCharset aBs tA then 1#32 else 0#32) ∧ m' = m)
          ⟨ca, Ra, hmA, aBs, haLen, hBrA, rfl, rfl⟩ fun ⟨rca, ⟨⟩⟩ m' ⟨hrca, hm'⟩ => ?_
        subst hrca; subst m'
        cases hCa : checkDirCharset aBs tA with
        | false =>
          refine wpRoInd_jnz_ne0_0 ?_
          have hF : atvValMatchesCanon aBs tA bBs tB = false := by
            simp [atvValMatchesCanon, normalizeDirString, hNa, hNb, hCa]
          rw [hF] at hQ; exact hQ
        | true =>
          refine wpRoInd_jnz_ne0_1 ?_
          -- 4) `asym_check_dir_charset(b, tag_b)`
          refine wpRoInd_call_has hCharset
            (fun r m' => r.1 = (if checkDirCharset bBs tB then 1#32 else 0#32) ∧ m' = m)
            ⟨cb, Rb, hmB, bBs, hbLen, hBrB, rfl, rfl⟩ fun ⟨rcb, ⟨⟩⟩ m' ⟨hrcb, hm'⟩ => ?_
          subst hrcb; subst m'
          cases hCb : checkDirCharset bBs tB with
          | false =>
            refine wpRoInd_jnz_ne0_0 ?_
            have hF : atvValMatchesCanon aBs tA bBs tB = false := by
              simp [atvValMatchesCanon, normalizeDirString, hNa, hNb, hCa, hCb]
            rw [hF] at hQ; exact hQ
          | true =>
            refine wpRoInd_jnz_ne0_1 ?_
            have hAtvCanon : atvValMatchesCanon aBs tA bBs tB =
                (canonStream aBs == canonStream bBs) := by
              simp only [atvValMatchesCanon, hNa, hNb, Bool.and_self, ↓reduceIte,
                normalizeDirString, hCa, hCb, Bool.not_true, Bool.false_eq_true,
                canonStream_eq_normalizeDirBytes]
            rw [hAtvCanon] at hQ
            -- 5) 6 stack allocations: pa, pb, sa, sb, ba, bb
            refine wpRoInd_sa_cell64_zero (H := Eq m) rfl fun pPa m1 hm1 hD1 dPa hdPa => ?_
            refine wpRoInd_sa_cell64_zero hm1 fun pPb m2 hm2 hD2 dPb hdPb => ?_
            refine wpRoInd_sa_cell8_zero hm2 fun pSa m3 hm3 hD3 dSa hdSa => ?_
            refine wpRoInd_sa_cell8_zero hm3 fun pSb m4 hm4 hD4 dSb hdSb => ?_
            refine wpRoInd_sa_cell8_zero hm4 fun pBa m5 hm5 hD5 dBa hdBa => ?_
            refine wpRoInd_sa_cell8_zero hm5 fun pBb m6 hm6 hD6 dBb hdBb => ?_
            have hRet : ∀ (rc : BitVec 32) (mOut : Mem 64),
                (Eq m ⋆ region pPa 8 ⋆ region pPb 8 ⋆ region pSa 1 ⋆ region pSb 1 ⋆
                  region pBa 1 ⋆ region pBb 1) mOut → Q (rc, ()) m → dBb (rc, ()) mOut :=
              fun rc mOut hmO hq =>
              hdBb (rc, ()) mOut
                (Eq m ⋆ region pPa 8 ⋆ region pPb 8 ⋆ region pSa 1 ⋆ region pSb 1 ⋆ region pBa 1)
                (by fperm hmO) fun m5' h5' =>
              hdBa (rc, ()) m5'
                (Eq m ⋆ region pPa 8 ⋆ region pPb 8 ⋆ region pSa 1 ⋆ region pSb 1)
                (by fperm h5') fun m4' h4' =>
              hdSb (rc, ()) m4' (Eq m ⋆ region pPa 8 ⋆ region pPb 8 ⋆ region pSa 1)
                (by fperm h4') fun m3' h3' =>
              hdSa (rc, ()) m3' (Eq m ⋆ region pPa 8 ⋆ region pPb 8)
                (by fperm h3') fun m2' h2' =>
              hdPb (rc, ()) m2' (Eq m ⋆ region pPa 8)
                (by fperm h2') fun m1' h1' =>
              hdPa (rc, ()) m1' (Eq m) (by fperm h1') fun m0' h0' => h0' ▸ hq
            have hToReg : ∀ {pa pb : BitVec 64} {sa sb : BitVec 8} {mCur : Mem 64},
                (Eq m ⋆ cell64 pPa pa ⋆ cell64 pPb pb ⋆ cell8 pSa sa ⋆ cell8 pSb sb ⋆
                  region pBa 1 ⋆ region pBb 1) mCur →
                (Eq m ⋆ region pPa 8 ⋆ region pPb 8 ⋆ region pSa 1 ⋆ region pSb 1 ⋆
                  region pBa 1 ⋆ region pBb 1) mCur := fun {pa pb sa sb mCur} hmC => by
              have h1 := sep_mono (fun _ h => cell_to_region (b := 8) h) (by fperm hmC :
                (cell64 pPa pa ⋆ (Eq m ⋆ cell64 pPb pb ⋆ cell8 pSa sa ⋆ cell8 pSb sb ⋆
                  region pBa 1 ⋆ region pBb 1)) mCur)
              have h2 := sep_mono (fun _ h => cell_to_region (b := 8) h) (by fperm h1 :
                (cell64 pPb pb ⋆ (Eq m ⋆ region pPa 8 ⋆ cell8 pSa sa ⋆ cell8 pSb sb ⋆
                  region pBa 1 ⋆ region pBb 1)) mCur)
              have h3 := sep_mono (fun _ h => cell_to_region (b := 1) h) (by fperm h2 :
                (cell8 pSa sa ⋆ (Eq m ⋆ region pPa 8 ⋆ region pPb 8 ⋆ cell8 pSb sb ⋆
                  region pBa 1 ⋆ region pBb 1)) mCur)
              have h4 := sep_mono (fun _ h => cell_to_region (b := 1) h) (by fperm h3 :
                (cell8 pSb sb ⋆ (Eq m ⋆ region pPa 8 ⋆ region pPb 8 ⋆ region pSa 1 ⋆
                  region pBa 1 ⋆ region pBb 1)) mCur)
              fperm h4
            let LoopInv : Nat → Tup Val [] → Mem 64 → Prop := fun n () ml =>
              ∃ (pa pb : Nat) (sa sb : BitVec 8),
                aBs.length - pa = n ∧ pa ≤ aBs.length ∧ pb ≤ bBs.length ∧
                (Eq m ⋆ cell64 pPa (BitVec.ofNat 64 pa) ⋆ cell64 pPb (BitVec.ofNat 64 pb) ⋆
                  cell8 pSa sa ⋆ cell8 pSb sb ⋆ region pBa 1 ⋆ region pBb 1) ml ∧
                (m.inter ro.mem = ∅ → ml.inter ro.mem = ∅) ∧
                (canonStreamAux (aBs.length - pa + 1) aBs pa (sa != 0#8) ==
                 canonStreamAux (bBs.length - pb + 1) bBs pb (sb != 0#8)) =
                (canonStream aBs == canonStream bBs)
            have hm6Reg : (Eq m ⋆ cell64 pPa 0#64 ⋆ cell64 pPb 0#64 ⋆ cell8 pSa 0#8 ⋆
                cell8 pSb 0#8 ⋆ region pBa 1 ⋆ region pBb 1) m6 := by
              have h1 := sep_mono (fun _ h => cell_to_region (b := 1) h) (by fperm hm6 :
                (cell8 pBa 0#8 ⋆ _) m6)
              have h2 := sep_mono (fun _ h => cell_to_region (b := 1) h) (by fperm h1 :
                (cell8 pBb 0#8 ⋆ _) m6)
              fperm h2
            refine wpRoInd_loop_group LoopInv ?_ fun Jl hJl =>
              hJl aBs.length () m6 ⟨0, 0, 0#8, 0#8, by omega, Nat.zero_le _, Nat.zero_le _,
                hm6Reg, fun hd => hD6 (hD5 (hD4 (hD3 (hD2 (hD1 hd))))), rfl⟩
            intro Jl n () ml ih ⟨pa, pb, sa, sb, hMeas, hpaLe, hpbLe, hmL, hInterL, hEqStr⟩
            refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
            have hUnfA := canonStreamAux_unfold (bs := aBs) (pos := pa) (started := sa != 0#8) hpaLe
            have hUnfB := canonStreamAux_unfold (bs := bBs) (pos := pb) (started := sb != 0#8) hpbLe
            have hBdA := nextCanonByte_bounds (bs := aBs) (pos := pa) (started := sa != 0#8) hpaLe
            have hBdB := nextCanonByte_bounds (bs := bBs) (pos := pb) (started := sb != 0#8) hpbLe
            let stA' : BitVec 8 := if sa = 0#8 then 1#8 else sa
            let stB' : BitVec 8 := if sb = 0#8 then 1#8 else sb
            have hStABool : (stA' != 0#8) = true := by
              dsimp only [stA']; by_cases h : sa = 0#8
              · rw [ite_eq_left h]; rfl
              · rw [ite_eq_right h]; exact bne_iff_ne.mpr h
            have hStBBool : (stB' != 0#8) = true := by
              dsimp only [stB']; by_cases h : sb = 0#8
              · rw [ite_eq_left h]; rfl
              · rw [ite_eq_right h]; exact bne_iff_ne.mpr h
            -- Call `asym_next_canon_byte(a, &pa, &sa, &ba)`
            refine wpRoInd_call_next_canon hNext haLen hpaLe hmA hFbA
              (by fperm hmL) hInterL ?_ ?_
            · intro hA0 mA hmA' hInterA
              -- Call `asym_next_canon_byte(b, &pb, &sb, &bb)`
              refine wpRoInd_call_next_canon hNext hbLen hpbLe hmB hFbB
                (by fperm hmA') hInterA ?_ ?_
              · intro hB0 mB hmB' _
                refine ⟨fun ht => absurd ht (by decide), fun _ =>
                  ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩⟩
                have hT : (canonStream aBs == canonStream bBs) = true := by
                  rw [← hEqStr, hUnfA, hUnfB]
                  cases h1 : nextCanonByte aBs pa (sa != 0#8) with
                  | mk o1 r1 =>
                    rw [h1] at hA0; dsimp only at hA0; subst hA0
                    cases h2 : nextCanonByte bBs pb (sb != 0#8) with
                    | mk o2 r2 =>
                      rw [h2] at hB0; dsimp only at hB0; subst hB0; rfl
                rw [hT] at hQ; simp only [↓reduceIte] at hQ
                exact hRet 1#32 mB (hToReg (by fperm hmB')) hQ
              · intro bB mB hB1 hmB' _
                refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
                have hF : (canonStream aBs == canonStream bBs) = false := by
                  rw [← hEqStr, hUnfA, hUnfB]
                  cases h1 : nextCanonByte aBs pa (sa != 0#8) with
                  | mk o1 r1 =>
                    rw [h1] at hA0; dsimp only at hA0; subst hA0
                    cases h2 : nextCanonByte bBs pb (sb != 0#8) with
                    | mk o2 r2 =>
                      rw [h2] at hB1; dsimp only at hB1; subst hB1; rfl
                rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                have hmBReg := sep_mono (fun _ h => cell_to_region (b := 1) h) (by fperm hmB' :
                  (cell8 pBb bB.toBitVec ⋆ _) mB)
                exact hRet 0#32 mB (hToReg (by fperm hmBReg)) hQ
            · intro bA mA hA1 hmA' hInterA
              -- Call `asym_next_canon_byte(b, &pb, &sb, &bb)`
              refine wpRoInd_call_next_canon hNext hbLen hpbLe hmB hFbB
                (by fperm hmA') hInterA ?_ ?_
              · intro hB0 mB hmB' _
                refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
                have hF : (canonStream aBs == canonStream bBs) = false := by
                  rw [← hEqStr, hUnfA, hUnfB]
                  cases h1 : nextCanonByte aBs pa (sa != 0#8) with
                  | mk o1 r1 =>
                    rw [h1] at hA1; dsimp only at hA1; subst hA1
                    cases h2 : nextCanonByte bBs pb (sb != 0#8) with
                    | mk o2 r2 =>
                      rw [h2] at hB0; dsimp only at hB0; subst hB0; rfl
                rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                have hmBReg := sep_mono (fun _ h => cell_to_region (b := 1) h) (by fperm hmB' :
                  (cell8 pBa bA.toBitVec ⋆ _) mB)
                exact hRet 0#32 mB (hToReg (by fperm hmBReg)) hQ
              · intro bB mB hB1 hmB' hInterB
                refine ⟨fun ht => absurd ht (by decide), fun _ =>
                  ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩⟩
                refine ⟨bA.toBitVec, load_cell8_ro (by fperm hmB'),
                  bB.toBitVec, load_cell8_ro (by fperm hmB'), ?_⟩
                have hmBReg : (Eq m ⋆
                    cell64 pPa (BitVec.ofNat 64 (nextCanonByte aBs pa (sa != 0#8)).2.1) ⋆
                    cell64 pPb (BitVec.ofNat 64 (nextCanonByte bBs pb (sb != 0#8)).2.1) ⋆
                    cell8 pSa stA' ⋆ cell8 pSb stB' ⋆ region pBa 1 ⋆ region pBb 1) mB := by
                  have h1 := sep_mono (fun _ h => cell_to_region (b := 1) h) (by fperm hmB' :
                    (cell8 pBa bA.toBitVec ⋆ _) mB)
                  have h2 := sep_mono (fun _ h => cell_to_region (b := 1) h) (by fperm h1 :
                    (cell8 pBb bB.toBitVec ⋆ _) mB)
                  fperm h2
                by_cases hbEq : bA = bB
                · subst hbEq
                  have hNeF : (BitVec.setWidth 32 bA.toBitVec !=
                      BitVec.setWidth 32 bA.toBitVec) = false := by simp
                  refine ⟨fun ht => absurd (hNeF.symm.trans ht) (by decide), fun _ => ?_⟩
                  have hpaInc : pa < (nextCanonByte aBs pa (sa != 0#8)).2.1 := hBdA.2.2 bA hA1
                  have hEqNext :
                      (canonStreamAux (aBs.length - (nextCanonByte aBs pa (sa != 0#8)).2.1 + 1)
                         aBs (nextCanonByte aBs pa (sa != 0#8)).2.1 (stA' != 0#8) ==
                       canonStreamAux (bBs.length - (nextCanonByte bBs pb (sb != 0#8)).2.1 + 1)
                         bBs (nextCanonByte bBs pb (sb != 0#8)).2.1 (stB' != 0#8)) =
                      (canonStream aBs == canonStream bBs) := by
                    rw [← hEqStr, hUnfA, hUnfB, hStABool, hStBBool]
                    cases h1 : nextCanonByte aBs pa (sa != 0#8) with
                    | mk o1 r1 =>
                      rcases r1 with ⟨pa', sta'⟩
                      rw [h1] at hA1 hBdA; dsimp only at hA1 hBdA; subst hA1
                      have hsta' : sta' = true := hBdA.2.1; subst hsta'
                      cases h2 : nextCanonByte bBs pb (sb != 0#8) with
                      | mk o2 r2 =>
                        rcases r2 with ⟨pb', stb'⟩
                        rw [h2] at hB1 hBdB; dsimp only at hB1 hBdB; subst hB1
                        have hstb' : stb' = true := hBdB.2.1; subst hstb'
                        simp
                  exact ih (aBs.length - (nextCanonByte aBs pa (sa != 0#8)).2.1) () mB
                    (by omega) ⟨(nextCanonByte aBs pa (sa != 0#8)).2.1,
                      (nextCanonByte bBs pb (sb != 0#8)).2.1, stA', stB', rfl,
                      hBdA.1, hBdB.1, hmBReg, hInterB, hEqNext⟩
                · have hNeT : (BitVec.setWidth 32 bA.toBitVec !=
                      BitVec.setWidth 32 bB.toBitVec) = true := by
                    rw [bne_iff_ne]; intro heq; exact hbEq ((bv8_zext32_eq_iff bA bB).mp heq)
                  refine ⟨fun _ => ?_, fun hf => absurd (hNeT.symm.trans hf) (by decide)⟩
                  have hF : (canonStream aBs == canonStream bBs) = false := by
                    rw [← hEqStr, hUnfA, hUnfB]
                    cases h1 : nextCanonByte aBs pa (sa != 0#8) with
                    | mk o1 r1 =>
                      rw [h1] at hA1; dsimp only at hA1; subst hA1
                      cases h2 : nextCanonByte bBs pb (sb != 0#8) with
                      | mk o2 r2 =>
                        rw [h2] at hB1; dsimp only at hB1; subst hB1
                        simp [hbEq]
                  rw [hF] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
                  exact hRet 0#32 mB (hToReg hmBReg) hQ

#assert_std3 asym_atv_val_eq_canon_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.WebPki
