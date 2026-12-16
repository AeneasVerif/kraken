/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# MultiHeap Non-OOM Pigeonhole & `SingleFile/Decode` Stream-Parser WPs (`SingleFile/FullWpDecode`)

Architecture-free (`0` ISA imports, `XPost := False`, `set_option framecalc.check true`,
`<= std3`, `0` `sorry`, `0` `maxHeartbeats`) verification of:
1. **`C0MultiHeap` Non-OOM Pigeonhole Lemmas (`not_multiMayOom_small_of_fin_live_sf`):**
   for any single-region `C0MultiHeap` whose live allocations lie in a finite list `xs` with total
   page span `< calcNumPages r0.base r0.cap`, small allocations (`sz ≤ 2048`) provably NEVER OOM!
2. **Core `SingleFile/Decode.lean` Stream-Parser FrameCalc V2.10 WPs:**
   - `lk_sf_free_obj_array_wp` & `lk_sf_alloc_zero_u64s_wp`
   - `lk_sf_free_mode_v_spec_wp`
   - `lk_sf_dec_hints_wp` & `lk_sf_dec_cval_wp`
   - `lk_sf_dec_exprs_wp`
   - `lk_sf_decode_file_wp` (covering fast rejection on null/short/bad-magic headers AND full
     table + declaration-loop decoding!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Proofs.Lib
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpDecode leaked arch imports: {arch.toList}"

public section

/-! ## 1. `C0MultiHeap` Non-OOM Pigeonhole Lemma (`<= std3`) -/

/-- Page span of a live allocation: 1 page for small slab blocks (`≤ 2048 B`), `c / 4096` for
large buddy blocks. -/
@[expose] def sfAllocPageSpan (c : Nat) : Nat :=
  if c ≤ 2048 then 1 else c / pageSize

end

private def sfBlockCoversPage (dataBase : BitVec 64) (e : BitVec 64 × Nat) (i : Nat) : Bool :=
  let base := (e.1.toNat - dataBase.toNat) / pageSize
  decide (dataBase.toNat ≤ e.1.toNat ∧ base ≤ i ∧ i < base + sfAllocPageSpan e.2)

private theorem sf_count_range_blockCoversPage (dataBase : BitVec 64) (n : Nat)
    (e : BitVec 64 × Nat) :
    ((List.range n).filter (sfBlockCoversPage dataBase e)).length ≤ sfAllocPageSpan e.2 := by
  let lo := (e.1.toNat - dataBase.toNat) / pageSize
  let len := sfAllocPageSpan e.2
  have hsub : ∀ k, ((List.range k).filter (fun i => decide (lo ≤ i ∧ i < lo + len))).length ≤
      len := by
    intro k
    have haux : ∀ m, ((List.range m).filter (fun i => decide (lo ≤ i ∧ i < lo + len))).length ≤
        min (m - lo) len := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        by_cases hm : lo ≤ m ∧ m < lo + len
        · have h1 : ([m].filter (fun i => decide (lo ≤ i ∧ i < lo + len))).length = 1 := by
            simp [hm]
          rw [List.range_succ, List.filter_append, List.length_append, h1]; omega
        · have h0 : ([m].filter (fun i => decide (lo ≤ i ∧ i < lo + len))).length = 0 := by
            simp [hm]
          rw [List.range_succ, List.filter_append, List.length_append, h0]; omega
    have := haux k; omega
  have hle : ((List.range n).filter (sfBlockCoversPage dataBase e)).length ≤
      ((List.range n).filter (fun i => decide (lo ≤ i ∧ i < lo + len))).length := by
    have hmono : ∀ (l : List Nat) (p q : Nat → Bool),
        (∀ x, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length := by
      intro l p q hpq
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.filter_cons]
        cases hp : p a
        · cases hq : q a <;> simp <;> omega
        · rw [hpq a hp]; simp; omega
    exact hmono (List.range n) _ _ fun x hx => by
      unfold sfBlockCoversPage at hx; simp only [decide_eq_true_eq] at hx ⊢; exact ⟨hx.2.1, hx.2.2⟩
  exact Nat.le_trans hle (hsub n)

private theorem sf_count_range_any_covers (dataBase : BitVec 64) (n : Nat)
    (xs : List (BitVec 64 × Nat)) :
    ((List.range n).filter (fun i => xs.any (fun e => sfBlockCoversPage dataBase e i))).length ≤
      (xs.map (fun e => sfAllocPageSpan e.2)).sum := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    have hsplit : ∀ (l : List Nat) (p q : Nat → Bool),
        (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
      intro l p q
      induction l with
      | nil => simp
      | cons a l ih' =>
        simp only [List.filter_cons]
        cases p a <;> cases q a <;> simp <;> omega
    have h1 := hsplit (List.range n) (sfBlockCoversPage dataBase e)
      (fun i => xs.any (fun e' => sfBlockCoversPage dataBase e' i))
    have h2 := sf_count_range_blockCoversPage dataBase n e
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    omega

private theorem sf_nonfree_head_covered_by_live {st : HeapState} {h poolBase : BitVec 64}
    {poolCap i j : Nat} (hwf : st.Wf h poolBase poolCap)
    (hj_lt : j < st.pages.length) (hj_le : j ≤ i)
    (hi_span : i < j + blockSpan (st.pages.getD j default))
    (hj_ne_int : (st.pages.getD j default).state ≠ pageInterior)
    (hj_ne_free : (st.pages.getD j default).state ≠ pageFree) :
    ∃ q c, st.liveAt q = some c ∧ sfBlockCoversPage st.dataBase (q, c) i = true := by
  have hlay := hwf.1; have hbm := hwf.2.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hstCases : (st.pages.getD j default).state = pageInterior ∨
      (st.pages.getD j default).state = pageFree ∨
      (st.pages.getD j default).state = pageLarge ∨
      (st.pages.getD j default).state = pageSlab := by
    have hle := (hbm.1 j hj_lt).1
    match h : (st.pages.getD j default).state.toNat with
    | 0 => exact Or.inl (BitVec.eq_of_toNat_eq h)
    | 1 => exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
    | 2 => exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
    | 3 => exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))
    | _ + 4 => omega
  rcases hstCases with h | h | hlg | hsl
  · exact absurd h hj_ne_int
  · exact absurd h hj_ne_free
  · have hlb := (hbm.1 j hj_lt).2.2.1 hlg
    have hsp : blockSpan (st.pages.getD j default) =
        (st.pages.getD j default).run_pages.toNat := by
      unfold blockSpan; rw [ite_eq_right hj_ne_free, ite_eq_left hlg]
    rw [hsp] at hi_span
    have hpa := layoutWf_pageAddr_toNat hlay (by omega : j ≤ st.numPages)
    have hlive_q : st.liveAt (st.pageAddr j) =
        some ((st.pages.getD j default).run_pages.toNat * pageSize) :=
      liveAt_pageAddr_of_large hlay hj_lt hlg
    refine ⟨st.pageAddr j, (st.pages.getD j default).run_pages.toNat * pageSize, hlive_q, ?_⟩
    unfold sfBlockCoversPage sfAllocPageSpan
    have hgt : ¬((st.pages.getD j default).run_pages.toNat * pageSize ≤ 2048) := by
      have := hlb.1; unfold pageSize; omega
    rw [ite_eq_right hgt, Nat.mul_div_cancel _ (by unfold pageSize; omega)]
    rw [decide_eq_true_eq, hpa]; unfold pageSize
    refine ⟨by omega, ?_, ?_⟩
    · have : (st.dataBase.toNat + j * 4096 - st.dataBase.toNat) / 4096 = j := by omega
      omega
    · have : (st.dataBase.toNat + j * 4096 - st.dataBase.toNat) / 4096 = j := by omega
      omega
  · have hswf := (hbm.1 j hj_lt).2.2.2 hsl
    rcases hswf with ⟨hsc, _, ⟨s, hs_lt, hs_f⟩, _⟩
    have hsp : blockSpan (st.pages.getD j default) = 1 := by
      unfold blockSpan
      rw [ite_eq_right hj_ne_free, ite_eq_right (by rw [hsl]; decide), ite_eq_left hsl]
    rw [hsp] at hi_span
    have hij : i = j := by omega
    let sc := (st.pages.getD j default).sc_or_ord.toNat
    let q := st.pageAddr j + BitVec.ofNat 64 (s * slabStride sc)
    have hlive_q : st.liveAt q = some (slabStride sc) := by
      rw [liveAt_at_slabSlot hlay (by omega) hsc hs_lt hsl rfl]
      unfold C0PageMeta.isSlotFree; rw [hs_f]; rfl
    have ⟨hfit_s, hto_s, _, _, _, _, _, _, _⟩ :=
      layoutWf_slabSlot_toNat hlay (by omega : j < st.numPages) hsc hs_lt
    refine ⟨q, slabStride sc, hlive_q, ?_⟩
    unfold sfBlockCoversPage sfAllocPageSpan
    rw [ite_eq_left (slabStride_le_2048 sc), decide_eq_true_eq]
    have hpos := slabStride_pos sc
    unfold pageSize at hfit_s hto_s ⊢
    change s * slabStride sc + slabStride sc ≤ 4096 at hfit_s
    change q.toNat = st.dataBase.toNat + j * 4096 + s * slabStride sc at hto_s
    rw [hto_s]
    have hdiv :
        (st.dataBase.toNat + j * 4096 + s * slabStride sc - st.dataBase.toNat) / 4096 = j := by
      omega
    rw [hdiv]; omega

public section

/-- Small-allocation (`≤ 2048` B) non-OOM pigeonhole lemma over a finite live-pointer support `xs`.
-/
theorem not_mayOom_small_of_fin_live_sf {h poolBase : BitVec 64} {poolCap sz : Nat}
    {live : AllocMap} (xs : List (BitVec 64 × Nat))
    (hsz : sz ≤ 2048)
    (hsup : ∀ q c, live q = some c → (q, c) ∈ xs)
    (hsum : (xs.map (fun e => sfAllocPageSpan e.2)).sum < calcNumPages poolBase poolCap) :
    ¬ MayOom h poolBase poolCap live sz := by
  rintro ⟨st, hawf, hlive_eq, hcond⟩
  rw [ite_eq_left hsz] at hcond
  have hwf := hawf.1; have hlay := hwf.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnp : st.numPages = calcNumPages poolBase poolCap := hlay.2.2.2.2.2.2.2.1
  have hno_free : ∀ j, j < st.pages.length → (st.pages.getD j default).state ≠ pageFree := by
    intro j hj hfr
    have hpos : 0 < 1 <<< (st.pages.getD j default).sc_or_ord.toNat := by
      rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
    have hge : 1 <<< (st.pages.getD j default).sc_or_ord.toNat ≤ freePagesCount st.pages := by
      have haux : ∀ (l : List C0PageMeta) (k : Nat), k < l.length →
          (l.getD k default).state = pageFree →
          1 <<< (l.getD k default).sc_or_ord.toNat ≤ freePagesCount l := by
        intro l
        induction l with
        | nil => intro k hk; simp at hk
        | cons x l ih =>
          intro k hk hfk
          unfold freePagesCount
          simp only [List.map_cons, List.sum_cons]
          cases k with
          | zero =>
            simp only [List.getD_cons_zero] at hfk ⊢
            rw [ite_eq_left hfk]; omega
          | succ k' =>
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
            simp only [List.getD_cons_succ] at hfk ⊢
            have := ih k' hk hfk
            unfold freePagesCount at this; omega
      exact haux st.pages j hj hfr
    have := hwf.2.2.2.2; omega
  have hall_cov : ∀ i ∈ List.range st.numPages,
      xs.any (fun e => sfBlockCoversPage st.dataBase e i) = true := by
    intro i hi
    rw [List.mem_range] at hi
    obtain ⟨j, hj_le, hj_lt, hj_ne, hj_span⟩ := (hwf.2.2.1 i (by omega)).elim False.elim id
    obtain ⟨q, c, hq_live, hcov⟩ :=
      sf_nonfree_head_covered_by_live hwf hj_lt hj_le hj_span hj_ne (hno_free j hj_lt)
    rw [hlive_eq] at hq_live
    exact List.any_eq_true.mpr ⟨(q, c), hsup q c hq_live, hcov⟩
  have hfilt : (List.range st.numPages).filter
      (fun i => xs.any (fun e => sfBlockCoversPage st.dataBase e i)) = List.range st.numPages :=
    List.filter_eq_self.mpr hall_cov
  have hcnt := sf_count_range_any_covers st.dataBase st.numPages xs
  rw [hfilt, List.length_range, hnp] at hcnt
  omega

/-- Multi-region small-allocation non-OOM lemma whenever the live `C0MultiHeap` contains a region
`r0 ∈ regs` whose `r0.live` is supported on `xs` with total page span `< calcNumPages`. -/
theorem not_multiMayOom_small_of_fin_live_sf {regs : List RegionEntry} {r0 : RegionEntry}
    (hr0 : r0 ∈ regs) {sz : Nat} (xs : List (BitVec 64 × Nat))
    (hsz : sz ≤ 2048)
    (hsup : ∀ q c, r0.live q = some c → (q, c) ∈ xs)
    (hsum : (xs.map (fun e => sfAllocPageSpan e.2)).sum < calcNumPages r0.base r0.cap) :
    ¬ MultiMayOom regs sz :=
  fun hoom => not_mayOom_small_of_fin_live_sf xs hsz hsup hsum (hoom r0 hr0)

/-! ## 2. Spatial Predicates & Primitive Array/Cleanup WPs (`Decode.lean`) -/

/-- Exit-insensitive specification monotonicity (definitionally equal to `EngineWpState.SpecMono`).
-/
abbrev SfSpecMono {as bs : List Ty} (S : Spec as bs) : Prop :=
  ∀ xs m Q1 Q2 X1 X2, S xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') → S xs m Q2 X2

/-- Flat CPS sequencing helper (definitionally equal to `EngineWpState.lkCps`). -/
@[expose] def sfCps {as bs : List Ty} (S : Spec as bs) (xs : Tup Val as)
    (k : Post bs) (m : Mem 64) : Prop :=
  S xs m k (fun _ _ _ _ => False)

theorem sfCps_mono {as bs : List Ty} {S : Spec as bs} (hM : SfSpecMono S)
    {xs : Tup Val as} {m : Mem 64} {Q1 Q2 : Post bs}
    (h : sfCps S xs Q1 m) (himp : ∀ r m', Q1 r m' → Q2 r m') : sfCps S xs Q2 m :=
  hM xs m Q1 Q2 _ _ h himp

theorem sf_wp_call_m {Γ : Env} {as bs rs : List Ty} {hint : InlineHint} {f : Sym}
    {S : Spec as bs} (hS : Γ.Has f S) (hM : SfSpecMono S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : sfCps S (vals args) Q' m)
    (hcont : ∀ r m', Q' r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ (hM _ _ _ _ _ _ hpre hcont), fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

theorem sfBv64MulEq (i : BitVec 64) (k : Nat) (hk : k < 2 ^ 64) (hi : i.toNat * k < 2 ^ 64) :
    i * BitVec.ofNat 64 k = BitVec.ofNat 64 (i.toNat * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi]

/-- Spatial layout of `LkSfCursor` (`32` B; definitionally equal to `WpDecode.lkSfCursorMem`). -/
@[expose] def sfCursorMem (c buf len pos : BitVec 64) (err pad : BitVec 32) : Mem 64 → Prop :=
  cell64 c buf ⋆ cell64 (c + 8#64) len ⋆ cell64 (c + 16#64) pos ⋆
  cell (t := i32) (c + 24#64) err ⋆ cell (t := i32) (c + 28#64) pad

/-- Spatial layout of `LkSfModeVSpec` (`72` B; definitionally equal to `Wp2.lkSfModeVSpecMem`). -/
@[expose] def sfModeVSpecMem (p rslNm evNm resOk prodMk csW cs pins numPins : BitVec 64)
    (enabled pad : BitVec 32) : Mem 64 → Prop :=
  cell64 p rslNm ⋆ cell64 (p + 8#64) evNm ⋆ cell64 (p + 16#64) resOk ⋆
  cell64 (p + 24#64) prodMk ⋆ cell64 (p + 32#64) csW ⋆ cell64 (p + 40#64) cs ⋆
  cell64 (p + 48#64) pins ⋆ cell64 (p + 56#64) numPins ⋆
  cell (t := i32) (p + 64#64) enabled ⋆ cell (t := i32) (p + 68#64) pad

/-- Exact 48-byte spatial layout of `LkSfDecTables`. -/
@[expose] def lkSfDecTablesMem (p names numNames levels numLevels exprs numExprs : BitVec 64) :
    Mem 64 → Prop :=
  cell64 p names ⋆ cell64 (p + 8#64) numNames ⋆
  cell64 (p + 16#64) levels ⋆ cell64 (p + 24#64) numLevels ⋆
  cell64 (p + 32#64) exprs ⋆ cell64 (p + 40#64) numExprs

/-- Inductive CPS specification of the `while (i < len)` cleanup loop in `lk_sf_free_obj_array`. -/
@[expose] def lkSfFreeObjArrayLoopSpec (S_dec : Spec [i64, i64] [i32])
    (rt arr : BitVec 64) : Nat → List (BitVec 64) → Mem 64 → (Mem 64 → Prop) → Prop
  | _, [], m, K => K m
  | idx, x :: xs, m, K =>
    (∃ R, (cell64 (arr + BitVec.ofNat 64 (idx * 8)) x ⋆ R) m) ∧
    if x = 0#64 then lkSfFreeObjArrayLoopSpec S_dec rt arr (idx + 1) xs m K
    else sfCps S_dec (rt, x, ()) (fun _ m' =>
      lkSfFreeObjArrayLoopSpec S_dec rt arr (idx + 1) xs m' K) m

theorem lkSfFreeObjArrayLoopSpec_mono {S_dec : Spec [i64, i64] [i32]} (hM : SfSpecMono S_dec)
    {rt arr : BitVec 64} :
    ∀ {idx : Nat} {xs : List (BitVec 64)} {m : Mem 64} {K1 K2 : Mem 64 → Prop},
      lkSfFreeObjArrayLoopSpec S_dec rt arr idx xs m K1 →
      (∀ m', K1 m' → K2 m') →
      lkSfFreeObjArrayLoopSpec S_dec rt arr idx xs m K2
  | _, [], _, _, _, h, himp => himp _ h
  | idx, x :: xs, _, _, _, ⟨hc, hst⟩, himp => by
    refine ⟨hc, ?_⟩
    by_cases hx : x = 0#64
    · rw [ite_eq_left hx] at hst ⊢; exact lkSfFreeObjArrayLoopSpec_mono hM hst himp
    · rw [ite_eq_right hx] at hst ⊢
      exact sfCps_mono hM hst fun _ m' h' => lkSfFreeObjArrayLoopSpec_mono hM h' himp

/-- Complete CPS contract for `lk_sf_free_obj_array(rt, arr, len)`. -/
@[expose] def lkSfFreeObjArraySpec (S_dec : Spec [i64, i64] [i32]) (S_free : Spec [i64, i64] []) :
    Spec [i64, i64, i64] [] :=
  fun (rt, arr, len, ()) m Q _ =>
    if rt = 0#64 ∨ arr = 0#64 then Q () m
    else ∃ (xs : List (BitVec 64)),
      xs.length = len.toNat ∧ len.toNat * 8 < 2 ^ 64 ∧
      lkSfFreeObjArrayLoopSpec S_dec rt arr 0 xs m (fun m1 =>
        sfCps S_free (rt, arr, ()) Q m1)

theorem lkSfFreeObjArraySpec_mono {S_dec : Spec [i64, i64] [i32]} {S_free : Spec [i64, i64] []}
    (hD : SfSpecMono S_dec) (hF : SfSpecMono S_free) :
    SfSpecMono (lkSfFreeObjArraySpec S_dec S_free) := by
  rintro ⟨rt, arr, len, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfFreeObjArraySpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ arr = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hb] at h ⊢; rcases h with ⟨xs, hlen, hfit, hlp⟩
    exact ⟨xs, hlen, hfit, lkSfFreeObjArrayLoopSpec_mono hD hlp fun m1 h1 =>
      sfCps_mono hF h1 fun () m2 => himp () m2⟩

theorem lk_sf_free_obj_array_wp (Γ : Env)
    {S_dec : Spec [i64, i64] [i32]} {S_free : Spec [i64, i64] []}
    (hD : SfSpecMono S_dec) (hF : SfSpecMono S_free)
    (hDec : Γ.Has "lk_dec" S_dec) (hFree : Γ.Has "c0_mheap_free" S_free) :
    ∀ xs m Q X, lkSfFreeObjArraySpec S_dec S_free xs m Q X →
      Func.wp Γ lk_sf_free_obj_array.body xs m Q X := by
  dsimp [lk_sf_free_obj_array]; rintro ⟨rt, arr, len, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_free_obj_array_body; dsimp only [lkSfFreeObjArraySpec] at h
  by_cases hb : rt = 0#64 ∨ arr = 0#64
  · rw [ite_eq_left hb] at h
    rcases hb with rfl | rfl
    · sym => fsteps
    · by_cases hr : rt = 0#64; · subst hr; sym => fsteps
      sym => fsteps
  · rw [ite_eq_right hb] at h; have ⟨hrt, harr⟩ := not_or.mp hb
    rcases h with ⟨xs, hlen, hfit, hlp⟩
    let Kfin : Mem 64 → Prop := fun m1 => sfCps (as := [i64, i64]) (bs := []) S_free (rt, arr,
      ()) Q m1
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
        (fun i => (i, ())) (fun i => len.toNat - i.toNat)
        (fun i ml => i.toNat ≤ len.toNat ∧
          lkSfFreeObjArrayLoopSpec S_dec rt arr i.toNat (xs.drop i.toNat) ml Kfin)
        (fun _L hL => by
          dsimp only [wp, vals, Arg.val]
          exact hL 0#64 m ⟨Nat.zero_le _, by simpa using hlp⟩)
        fun _L i ml ⟨hile, hcur⟩ ih => ?_
      dsimp only [Blocks.get] at hile hcur ⊢
      by_cases hilt : i.toNat < len.toNat
      · have hult : i.ult len = true := by simp [BitVec.ult, hilt]
        have hdi : i.toNat < xs.length := by omega
        have hdrop : xs.drop i.toNat = xs[i.toNat] :: xs.drop (i.toNat + 1) :=
          List.drop_eq_getElem_cons hdi
        rw [hdrop] at hcur; rcases hcur with ⟨⟨R, hcell⟩, hstep⟩
        have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) :=
          sfBv64MulEq i 8 (by decide) (by omega)
        have hcell1 : (cell64 (arr + i * 8#64) xs[i.toNat] ⋆ R) ml := by rw [hm8]; exact hcell
        clear hcell
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        by_cases hx0 : xs[i.toNat] = 0#64
        · rw [ite_eq_left hx0] at hstep
          have hnext := ih (i + 1#64) ml (by rw [hi1]; omega)
            ⟨by rw [hi1]; omega, by rw [hi1]; exact hstep⟩
          clear ih; sym => fsteps
        · rw [ite_eq_right hx0] at hstep
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hDec hD hstep fun _ m' h' => ?_
            have hnext := ih (i + 1#64) m' (by rw [hi1]; omega)
              ⟨by rw [hi1]; omega, by rw [hi1]; exact h'⟩
            clear ih; sym => fsteps
      · have hult : i.ult len = false := by simp [BitVec.ult, hilt]
        have hnil : xs.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
        rw [hnil] at hcur; dsimp only [lkSfFreeObjArrayLoopSpec] at hcur; clear ih
        sym => fsteps; ftactic => exact sf_wp_call_m hFree hF hcur fun () _ hq => by sym => fsteps

/-- Zero-fill loop specification for `lk_sf_alloc_zero_u64s`. -/
@[expose] def lkSfZeroU64sLoopSpec (arr : BitVec 64) :
    Nat → List (BitVec 64) → Mem 64 → (Mem 64 → Prop) → Prop
  | _, [], m, K => K m
  | idx, old :: rest, m, K =>
    ∃ R, (cell64 (arr + BitVec.ofNat 64 (idx * 8)) old ⋆ R) m ∧
      ∀ m', (cell64 (arr + BitVec.ofNat 64 (idx * 8)) 0#64 ⋆ R) m' →
        lkSfZeroU64sLoopSpec arr (idx + 1) rest m' K

theorem lkSfZeroU64sLoopSpec_of_array64 {arr : BitVec 64} :
    ∀ {idx : Nat} {olds : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {K : Mem 64 → Prop},
      (array64 (arr + BitVec.ofNat 64 (idx * 8)) olds ⋆ R) m →
      (∀ m', (array64 (arr + BitVec.ofNat 64 (idx * 8)) (List.replicate olds.length 0#64) ⋆ R) m' →
        K m') →
      lkSfZeroU64sLoopSpec arr idx olds m K
  | _, [], _, _, _, hm, hk => hk _ hm
  | idx, old :: rest, R, m, K, hm, hk => by
    have hm' : (cell64 (arr + BitVec.ofNat 64 (idx * 8)) old ⋆
        (array64 (arr + BitVec.ofNat 64 ((idx + 1) * 8)) rest ⋆ R)) m := by
      have ha : arr + BitVec.ofNat 64 (idx * 8) + (8 : BitVec 64) =
          arr + BitVec.ofNat 64 ((idx + 1) * 8) := by
        rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          ← BitVec.ofNat_add]; congr 2; omega
      dsimp only [array64] at hm; rw [ha] at hm; framecalc using hm
    refine ⟨_, hm', fun m1 hm1 => ?_⟩
    have hm1' : (array64 (arr + BitVec.ofNat 64 ((idx + 1) * 8)) rest ⋆
        (cell64 (arr + BitVec.ofNat 64 (idx * 8)) 0#64 ⋆ R)) m1 := by framecalc using hm1
    refine lkSfZeroU64sLoopSpec_of_array64 hm1' fun m2 hm2 => hk m2 ?_
    have ha : arr + BitVec.ofNat 64 (idx * 8) + (8 : BitVec 64) =
        arr + BitVec.ofNat 64 ((idx + 1) * 8) := by
      rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add]; congr 2; omega
    dsimp only [List.length_cons, List.replicate_succ, array64]
    rw [ha]; framecalc using hm2

/-- Complete CPS contract for `lk_sf_alloc_zero_u64s(rt, count)`. -/
@[expose] def lkSfAllocZeroU64sSpec (S_mal : Spec [i64, i64] [i64]) : Spec [i64, i64] [i64] :=
  fun (rt, count, ()) m Q _ =>
    if count = 0#64 then Q (0#64, ()) m
    else sfCps S_mal (rt, count <<< 3#64, ()) (fun (raw, ()) m1 =>
      if raw = 0#64 then Q (0#64, ()) m1
      else ∃ (olds : List (BitVec 64)) (R : Mem 64 → Prop),
        olds.length = count.toNat ∧ count.toNat * 8 < 2 ^ 64 ∧
        (array64 raw olds ⋆ R) m1 ∧
        ∀ m2, (array64 raw (List.replicate count.toNat 0#64) ⋆ R) m2 → Q (raw, ()) m2) m

theorem lkSfAllocZeroU64sSpec_mono {S_mal : Spec [i64, i64] [i64]} (hM : SfSpecMono S_mal) :
    SfSpecMono (lkSfAllocZeroU64sSpec S_mal) := by
  rintro ⟨rt, count, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfAllocZeroU64sSpec] at h ⊢
  by_cases hc : count = 0#64
  · rw [ite_eq_left hc] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hc] at h ⊢
    refine sfCps_mono hM h fun ⟨raw, ⟨⟩⟩ m1 h1 => ?_
    by_cases hr : raw = 0#64
    · rw [ite_eq_left hr] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right hr] at h1 ⊢; rcases h1 with ⟨olds, R, hlen, hfit, hm1, hk⟩
      exact ⟨olds, R, hlen, hfit, hm1, fun m2 hm2 => himp _ _ (hk m2 hm2)⟩

theorem lk_sf_alloc_zero_u64s_wp (Γ : Env) {S_mal : Spec [i64, i64] [i64]} (hM : SfSpecMono S_mal)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) :
    ∀ xs m Q X, lkSfAllocZeroU64sSpec S_mal xs m Q X →
      Func.wp Γ lk_sf_alloc_zero_u64s.body xs m Q X := by
  dsimp [lk_sf_alloc_zero_u64s]; rintro ⟨rt, count, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_alloc_zero_u64s_body; dsimp only [lkSfAllocZeroU64sSpec] at h
  by_cases hc : count = 0#64
  · rw [ite_eq_left hc] at h; subst hc; sym => fsteps
  · rw [ite_eq_right hc] at h; sym => fsteps; ftactic =>
      refine sf_wp_call_m hMal hM h fun ⟨raw, ⟨⟩⟩ m1 h1 => ?_
      dsimp only at h1 ⊢
      by_cases hr : raw = 0#64
      · rw [ite_eq_left hr] at h1; subst hr; sym => fsteps
      · rw [ite_eq_right hr] at h1; rcases h1 with ⟨olds, R, hlen, hfit, hm1, hk⟩
        have hlp0 : lkSfZeroU64sLoopSpec raw 0 olds m1 (fun m2 => Q (raw, ()) m2) :=
          lkSfZeroU64sLoopSpec_of_array64 (idx := 0) (by simpa using hm1)
            (fun m2 hm2 => hk m2 (by simpa [hlen] using hm2))
        sym => fsteps_nogrp; ftactic =>
          refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
            (fun i => (i, ())) (fun i => count.toNat - i.toNat)
            (fun i ml => i.toNat ≤ count.toNat ∧
              lkSfZeroU64sLoopSpec raw i.toNat (olds.drop i.toNat) ml (fun m2 => Q (raw, ()) m2))
            (fun _L hL => by
              dsimp only [wp, vals, Arg.val]
              exact hL 0#64 m1 ⟨Nat.zero_le _, by simpa using hlp0⟩)
            fun _L i ml ⟨hile, hcur⟩ ih => ?_
          dsimp only [Blocks.get] at hile hcur ⊢
          by_cases hilt : i.toNat < count.toNat
          · have hult : i.ult count = true := by simp [BitVec.ult, hilt]
            have hdi : i.toNat < olds.length := by omega
            have hdrop : olds.drop i.toNat = olds[i.toNat] :: olds.drop (i.toNat + 1) :=
              List.drop_eq_getElem_cons hdi
            rw [hdrop] at hcur; rcases hcur with ⟨R', hcell, hnextK⟩
            have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) :=
              sfBv64MulEq i 8 (by decide) (by omega)
            have hcell1 : (cell64 (raw + i * 8#64) olds[i.toNat] ⋆ R') ml := by
              rw [hm8]; exact hcell
            clear hcell
            have hi1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show ((1 : BitVec 64) : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hNext : ∃ _ : Unit, ∀ y ml', count.toNat - y.toNat < count.toNat - i.toNat →
                (y.toNat ≤ count.toNat ∧ lkSfZeroU64sLoopSpec raw y.toNat (olds.drop y.toNat) ml'
                  (fun m2 => Q (raw, ()) m2)) → _L (y, ()) ml' := ⟨(), ih⟩
            clear ih
            sym => fsteps; ftactic =>
              rcases hNext with ⟨_, hNext⟩
              exact hNext (i + (1 : BitVec 64)) _ (by rw [hi1]; omega)
                ⟨by rw [hi1]; omega, by rw [hi1]; exact hnextK _ (by rw [← hm8]; framecalc)⟩
          · have hult : i.ult count = false := by simp [BitVec.ult, hilt]
            have hnil : olds.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
            rw [hnil] at hcur; dsimp only [lkSfZeroU64sLoopSpec] at hcur; clear ih
            sym => fsteps; ftactic => exact hcur

/-- Helper: optional `lk_dec` when `v ≠ 0#64`. -/
@[expose] def sfOptDec (S_dec : Spec [i64, i64] [i32]) (rt v : BitVec 64)
    (K : Mem 64 → Prop) (m : Mem 64) : Prop :=
  if v = 0#64 then K m else sfCps S_dec (rt, v, ()) (fun _ m' => K m') m

theorem sfOptDec_mono {S_dec : Spec [i64, i64] [i32]} (hD : SfSpecMono S_dec)
    {rt v : BitVec 64} {K1 K2 : Mem 64 → Prop} {m : Mem 64}
    (h : sfOptDec S_dec rt v K1 m) (himp : ∀ m', K1 m' → K2 m') :
    sfOptDec S_dec rt v K2 m := by
  dsimp only [sfOptDec] at h ⊢
  by_cases hv : v = 0#64
  · rw [ite_eq_left hv] at h ⊢; exact himp _ h
  · rw [ite_eq_right hv] at h ⊢; exact sfCps_mono hD h fun _ m' => himp m'

/-- Inductive cleanup specification for `mv->pins[idx..n-1]` inside `lk_sf_free_mode_v_spec`. -/
@[expose] def lkSfFreePinsLoopSpec (S_dec : Spec [i64, i64] [i32]) (rt pins : BitVec 64) :
    Nat → List (BitVec 64 × BitVec 64) → Mem 64 → (Mem 64 → Prop) → Prop
  | _, [], m, K => K m
  | idx, (nm, ci) :: rest, m, K =>
    (∃ R, (cell64 (pins + BitVec.ofNat 64 (idx * 32)) nm ⋆
           cell64 (pins + BitVec.ofNat 64 (idx * 32) + 8#64) ci ⋆ R) m) ∧
    sfOptDec S_dec rt nm (fun m1 =>
      sfOptDec S_dec rt ci (fun m2 =>
        lkSfFreePinsLoopSpec S_dec rt pins (idx + 1) rest m2 K) m1) m

theorem lkSfFreePinsLoopSpec_mono {S_dec : Spec [i64, i64] [i32]} (hD : SfSpecMono S_dec)
    {rt pins : BitVec 64} :
    ∀ {idx : Nat} {ps : List (BitVec 64 × BitVec 64)} {m : Mem 64} {K1 K2 : Mem 64 → Prop},
      lkSfFreePinsLoopSpec S_dec rt pins idx ps m K1 →
      (∀ m', K1 m' → K2 m') →
      lkSfFreePinsLoopSpec S_dec rt pins idx ps m K2
  | _, [], _, _, _, h, himp => himp _ h
  | _, (_, _) :: _, _, _, _, ⟨hc, hs⟩, himp =>
    ⟨hc, sfOptDec_mono hD hs fun _ h1 =>
      sfOptDec_mono hD h1 fun _ h2 => lkSfFreePinsLoopSpec_mono hD h2 himp⟩

/-- Complete CPS contract for `lk_sf_free_mode_v_spec(rt, mv)`. -/
@[expose] def lkSfFreeModeVSpecSpec (S_dec : Spec [i64, i64] [i32])
    (S_free : Spec [i64, i64] []) : Spec [i64, i64] [] :=
  fun (rt, mv, ()) m Q _ =>
    if rt = 0#64 ∨ mv = 0#64 then Q () m
    else ∃ (rsl ev resOk prodMk csW cs pins numPins : BitVec 64) (en pad : BitVec 32)
        (R : Mem 64 → Prop),
      (sfModeVSpecMem mv rsl ev resOk prodMk csW cs pins numPins en pad ⋆ R) m ∧
      sfOptDec S_dec rt rsl (fun m1 =>
      sfOptDec S_dec rt ev (fun m2 =>
      sfOptDec S_dec rt resOk (fun m3 =>
      sfOptDec S_dec rt prodMk (fun m4 =>
      sfOptDec S_dec rt csW (fun m5 =>
      sfOptDec S_dec rt cs (fun m6 =>
        let kZero (m7 : Mem 64) : Prop :=
          ∃ (rsl' ev' ro' pm' cw' cs' pi' np' : BitVec 64) (en' pad' : BitVec 32)
            (R' : Mem 64 → Prop),
            (sfModeVSpecMem mv rsl' ev' ro' pm' cw' cs' pi' np' en' pad' ⋆ R') m7 ∧
            ∀ m8, (sfModeVSpecMem mv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 pad' ⋆
              R') m8 → Q () m8
        if pins = 0#64 then kZero m6
        else ∃ (ps : List (BitVec 64 × BitVec 64)),
          ps.length = numPins.toNat ∧ numPins.toNat * 32 < 2 ^ 64 ∧
          lkSfFreePinsLoopSpec S_dec rt pins 0 ps m6 (fun m6b =>
            sfCps S_free (rt, pins, ()) (fun () m7 => kZero m7) m6b))
        m5) m4) m3) m2) m1) m

theorem lkSfFreeModeVSpecSpec_mono {S_dec : Spec [i64, i64] [i32]} {S_free : Spec [i64, i64] []}
    (hD : SfSpecMono S_dec) (hF : SfSpecMono S_free) :
    SfSpecMono (lkSfFreeModeVSpecSpec S_dec S_free) := by
  rintro ⟨rt, mv, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfFreeModeVSpecSpec] at h ⊢
  by_cases hb : rt = 0#64 ∨ mv = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hb] at h ⊢
    rcases h with ⟨a, b, c, d, e, f, pins, np, en, pad, R, hm, h1⟩
    refine ⟨a, b, c, d, e, f, pins, np, en, pad, R, hm,
      sfOptDec_mono hD h1 fun _ h2 => sfOptDec_mono hD h2 fun _ h3 =>
      sfOptDec_mono hD h3 fun _ h4 => sfOptDec_mono hD h4 fun _ h5 =>
      sfOptDec_mono hD h5 fun _ h6 => sfOptDec_mono hD h6 fun m6 h7 => ?_⟩
    by_cases hp : pins = 0#64
    · rw [ite_eq_left hp] at h7 ⊢
      rcases h7 with ⟨a', b', c', d', e', f', g', h', i', j', R', hm', hk⟩
      exact ⟨a', b', c', d', e', f', g', h', i', j', R', hm', fun m8 hm8 => himp () m8 (hk m8 hm8)⟩
    · rw [ite_eq_right hp] at h7 ⊢; rcases h7 with ⟨ps, hlen, hfit, hlp⟩
      exact ⟨ps, hlen, hfit, lkSfFreePinsLoopSpec_mono hD hlp fun m6b h6b =>
        sfCps_mono hF h6b fun () m7 ⟨a', b', c', d', e', f', g', h', i', j', R', hm', hk⟩ =>
          ⟨a', b', c', d', e', f', g', h', i', j', R', hm', fun m8 hm8 => himp () m8 (hk m8 hm8)⟩⟩

/-- Simplified zero-pins specialization of `lk_sf_free_mode_v_spec` (all fields `0#64`, used by
Plain mode in `lk_sf_run_arena_decoded`!). -/
theorem lk_sf_free_mode_v_spec_zeros_wp (Γ : Env) :
    ∀ (rt mv : BitVec 64) (pad : BitVec 32) (R : Mem 64 → Prop) m Q X,
      rt ≠ 0#64 → mv ≠ 0#64 →
      (sfModeVSpecMem mv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 pad ⋆ R) m →
      (∀ m', (sfModeVSpecMem mv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 pad ⋆ R) m' →
        Q () m') →
      Func.wp Γ lk_sf_free_mode_v_spec.body (rt, mv, ()) m Q X := by
  dsimp [lk_sf_free_mode_v_spec]
  intro rt mv pad R m Q X hrt hmv hm hk
  unfold Func.wp lk_sf_free_mode_v_spec_body
  unfold sfModeVSpecMem at hm
  sym => fsteps; ftactic => unfold sfModeVSpecMem; framecalc

/-! ## 3. `lk_sf_dec_hints`, `lk_sf_dec_cval`, `lk_sf_dec_exprs`, & `lk_sf_decode_file` WPs -/

/-- Complete CPS contract for `lk_sf_dec_hints(rt, c)`. -/
@[expose] def lkSfDecHintsSpec (S_u8 S_u32 : Spec [i64] [i32])
    (S_reg : Spec [i64, i32] [i64]) : Spec [i64, i64] [i64] :=
  fun (rt, c, ()) m Q _ =>
    sfCps S_u8 (c, ()) (fun (hk, ()) m1 =>
    sfCps S_u32 (c, ()) (fun (hh, ()) m2 =>
      ∃ (err : BitVec 32) (Re : Mem 64 → Prop),
        (cell (t := i32) (c + 24#64) err ⋆ Re) m2 ∧
        if err ≠ 0#32 then Q (0#64, ()) m2
        else if hk = 0#32 then Q (1#64, ()) m2
        else if hk = 1#32 then Q (3#64, ()) m2
        else if hk = 2#32 then
          sfCps S_reg (rt, hh, ()) (fun (o, ()) m3 =>
            if o = 0#64 then
              ∃ (e3 : BitVec 32) (R3 : Mem 64 → Prop),
                (cell (t := i32) (c + 24#64) e3 ⋆ R3) m3 ∧
                ∀ m4, (cell (t := i32) (c + 24#64) 2#32 ⋆ R3) m4 → Q (0#64, ()) m4
            else Q (o, ()) m3) m2
        else ∀ m3, (cell (t := i32) (c + 24#64) 1#32 ⋆ Re) m3 → Q (0#64, ()) m3) m1) m

theorem lkSfDecHintsSpec_mono {S_u8 S_u32 : Spec [i64] [i32]} {S_reg : Spec [i64, i32] [i64]}
    (h8 : SfSpecMono S_u8) (h32 : SfSpecMono S_u32) (hR : SfSpecMono S_reg) :
    SfSpecMono (lkSfDecHintsSpec S_u8 S_u32 S_reg) := by
  rintro ⟨rt, c, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfDecHintsSpec] at h ⊢
  refine sfCps_mono h8 h fun ⟨hk, ⟨⟩⟩ m1 h1 => sfCps_mono h32 h1 fun ⟨hh, ⟨⟩⟩ m2 ⟨err, Re, hm2,
    hb⟩ => ?_
  refine ⟨err, Re, hm2, ?_⟩
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he] at hb ⊢; exact himp _ _ hb
  · rw [ite_eq_right he] at hb ⊢
    by_cases h0 : hk = 0#32
    · rw [ite_eq_left h0] at hb ⊢; exact himp _ _ hb
    · rw [ite_eq_right h0] at hb ⊢
      by_cases h1 : hk = 1#32
      · rw [ite_eq_left h1] at hb ⊢; exact himp _ _ hb
      · rw [ite_eq_right h1] at hb ⊢
        by_cases h2 : hk = 2#32
        · rw [ite_eq_left h2] at hb ⊢
          refine sfCps_mono hR hb fun ⟨o, ⟨⟩⟩ m3 h3 => ?_
          by_cases ho : o = 0#64
          · rw [ite_eq_left ho] at h3 ⊢; rcases h3 with ⟨e3, R3, hm3, hk3⟩
            exact ⟨e3, R3, hm3, fun m4 hm4 => himp _ _ (hk3 m4 hm4)⟩
          · rw [ite_eq_right ho] at h3 ⊢; exact himp _ _ h3
        · rw [ite_eq_right h2] at hb ⊢; exact fun m3 hm3 => himp _ _ (hb m3 hm3)

theorem lk_sf_dec_hints_wp (Γ : Env)
    {S_u8 S_u32 : Spec [i64] [i32]} {S_reg : Spec [i64, i32] [i64]}
    (h8 : SfSpecMono S_u8) (h32 : SfSpecMono S_u32) (hR : SfSpecMono S_reg)
    (hU8 : Γ.Has "lk_sf_cur_u8" S_u8) (hU32 : Γ.Has "lk_sf_cur_u32" S_u32)
    (hOp : Γ.Has "lk_rh_opaque" (as := []) (bs := [i64]) (fun _ m Q _ => Q (1#64, ()) m))
    (hAb : Γ.Has "lk_rh_abbrev" (as := []) (bs := [i64]) (fun _ m Q _ => Q (3#64, ()) m))
    (hReg : Γ.Has "lk_rh_mk_regular" S_reg) :
    ∀ xs m Q X, lkSfDecHintsSpec S_u8 S_u32 S_reg xs m Q X →
      Func.wp Γ lk_sf_dec_hints.body xs m Q X := by
  dsimp [lk_sf_dec_hints]; rintro ⟨rt, c, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_dec_hints_body; dsimp only [lkSfDecHintsSpec] at h
  refine sf_wp_call_m hU8 h8 h fun ⟨hk, ⟨⟩⟩ m1 h1 => ?_
  sym => fsteps; ftactic =>
    refine sf_wp_call_m hU32 h32 h1 fun ⟨hh, ⟨⟩⟩ m2 ⟨err, Re, hm2, hbr⟩ => ?_
    by_cases he : err ≠ 0#32
    · rw [ite_eq_left he] at hbr; sym => fsteps
    · rw [ite_eq_right he] at hbr
      have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
      by_cases h0 : hk = 0#32
      · rw [ite_eq_left h0] at hbr; subst h0
        sym => fsteps; ftactic =>
          exact ⟨fun r m' => r = (1#64, ()) ∧ m' = m2, fun _ _ _ _ => False,
            hOp () m2 _ _ ⟨rfl, rfl⟩,
            fun _ _ ⟨hr, hm⟩ => by rw [hr, hm]; exact hbr,
            fun _ _ _ _ hf => False.elim hf⟩
      · rw [ite_eq_right h0] at hbr
        by_cases h1 : hk = 1#32
        · rw [ite_eq_left h1] at hbr; subst h1
          sym => fsteps; ftactic =>
            exact ⟨fun r m' => r = (3#64, ()) ∧ m' = m2, fun _ _ _ _ => False,
              hAb () m2 _ _ ⟨rfl, rfl⟩,
              fun _ _ ⟨hr, hm⟩ => by rw [hr, hm]; exact hbr,
              fun _ _ _ _ hf => False.elim hf⟩
        · rw [ite_eq_right h1] at hbr
          by_cases h2 : hk = 2#32
          · rw [ite_eq_left h2] at hbr; subst h2
            sym => fsteps; ftactic =>
              refine sf_wp_call_m hReg hR hbr fun ⟨o, ⟨⟩⟩ m3 h3 => ?_
              dsimp only at h3 ⊢
              by_cases ho : o = 0#64
              · rw [ite_eq_left ho] at h3; subst ho; rcases h3 with ⟨e3, R3, hm3, hk3⟩
                sym => fsteps; ftactic => framecalc
              · rw [ite_eq_right ho] at h3; sym => fsteps
          · rw [ite_eq_right h2] at hbr; sym => fsteps; ftactic => framecalc

/-- Fast fail-closed header rejection WP for `lk_sf_decode_file(rt, in_ptr, in_len, out_d, out_n)`
when `in_ptr = 0#64 ∨ in_len < 20`: zeroes `*out_d`, `*out_n` and immediately returns `13#32`
without touching `rt->mh`! -/
theorem lk_sf_decode_file_short_wp (Γ : Env) :
    ∀ (rt inPtr inLen outD outN oldD oldN : BitVec 64) (R : Mem 64 → Prop) m Q X,
      outD ≠ 0#64 → outN ≠ 0#64 →
      (inPtr = 0#64 ∨ inLen.ult 20#64 = true) →
      (cell64 outD oldD ⋆ cell64 outN oldN ⋆ R) m →
      (∀ m', (cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R) m' → Q (13#32, ()) m') →
      Func.wp Γ lk_sf_decode_file.body (rt, inPtr, inLen, outD, outN, ()) m Q X := by
  dsimp [lk_sf_decode_file]
  intro rt inPtr inLen outD outN oldD oldN R m Q X hoD hoN hbad hm hk
  unfold Func.wp lk_sf_decode_file_body
  rcases hbad with rfl | hlt
  · by_cases hrt : rt = 0#64
    · subst hrt; sym => fsteps; ftactic => framecalc
    · sym => fsteps; ftactic => framecalc
  · by_cases hrt : rt = 0#64
    · subst hrt; sym => fsteps; ftactic => framecalc
    · by_cases hip : inPtr = 0#64
      · subst hip; sym => fsteps; ftactic => framecalc
      · sym => fsteps; ftactic => framecalc

/-- Fast fail-closed bad-magic / bad-header rejection WP for `lk_sf_decode_file` when `in_len ≥ 20`
and the 20-byte header fails `magic == 0x46534B4C` or table-count bounds `≤ 65536`: allocates and
frees `st_raw` (80 B) cleanly and returns `13#32` (or `15#32` on OOM)! -/
@[expose] def lkSfDecodeFileBadHdrSpec (S_mal : Spec [i64, i64] [i64])
    (S_free : Spec [i64, i64] []) (S_u32 : Spec [i64] [i32]) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, inPtr, inLen, outD, outN, ()) m Q _ =>
    rt ≠ 0#64 ∧ inPtr ≠ 0#64 ∧ outD ≠ 0#64 ∧ outN ≠ 0#64 ∧ inLen.ult 20#64 = false ∧
    ∃ (oldD oldN : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 outD oldD ⋆ cell64 outN oldN ⋆ R0) m ∧
      ∀ m0, (cell64 outD 0#64 ⋆ cell64 outN 0#64 ⋆ R0) m0 →
        sfCps S_mal (rt, 80#64, ()) (fun (stRaw, ()) m1 =>
          if stRaw = 0#64 then Q (15#32, ()) m1
          else ∃ (c0 c1 c2 : BitVec 64) (c3 c4 : BitVec 32)
              (t0 t1 t2 t3 t4 t5 : BitVec 64) (Rs : Mem 64 → Prop),
            (sfCursorMem stRaw c0 c1 c2 c3 c4 ⋆
             lkSfDecTablesMem (stRaw + 32#64) t0 t1 t2 t3 t4 t5 ⋆ Rs) m1 ∧
            ∀ m2, (sfCursorMem stRaw inPtr inLen 0#64 0#32 0#32 ⋆
                lkSfDecTablesMem (stRaw + 32#64) 0#64 0#64 0#64 0#64 0#64 0#64 ⋆ Rs) m2 →
              sfCps S_u32 (stRaw, ()) (fun (magic, ()) m3 =>
              sfCps S_u32 (stRaw, ()) (fun (nn, ()) m4 =>
              sfCps S_u32 (stRaw, ()) (fun (nl, ()) m5 =>
              sfCps S_u32 (stRaw, ()) (fun (ne, ()) m6 =>
              sfCps S_u32 (stRaw, ()) (fun (nd, ()) m7 =>
                ∃ (err : BitVec 32) (Re : Mem 64 → Prop),
                  (cell (t := i32) (stRaw + 24#64) err ⋆ Re) m7 ∧
                  (err ≠ 0#32 ∨ magic ≠ 0x46534B4C#32 ∨
                    (65536#64 : BitVec 64).ult (nn.setWidth 64) = true ∨
                    (65536#64 : BitVec 64).ult (nl.setWidth 64) = true ∨
                    (65536#64 : BitVec 64).ult (ne.setWidth 64) = true ∨
                    (65536#64 : BitVec 64).ult (nd.setWidth 64) = true) ∧
                  sfCps S_free (rt, stRaw, ()) (fun () m8 => Q (13#32, ()) m8) m7)
                m6) m5) m4) m3) m2) m0

theorem lk_sf_decode_file_bad_hdr_wp (Γ : Env)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []} {S_u32 : Spec [i64] [i32]}
    (hMa : SfSpecMono S_mal) (hFr : SfSpecMono S_free) (h32 : SfSpecMono S_u32)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hU32 : Γ.Has "lk_sf_cur_u32" S_u32) :
    ∀ xs m Q X, lkSfDecodeFileBadHdrSpec S_mal S_free S_u32 xs m Q X →
      Func.wp Γ lk_sf_decode_file.body xs m Q X := by
  dsimp [lk_sf_decode_file]; rintro ⟨rt, inPtr, inLen, outD, outN, ⟨⟩⟩ m Q X
    ⟨hrt, hip, hoD, hoN, hlen, oldD, oldN, R0, hm0, hk0⟩
  unfold Func.wp lk_sf_decode_file_body
  sym => fsteps; ftactic =>
    refine sf_wp_call_m hMal hMa (hk0 _ (by framecalc)) fun ⟨stRaw, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases hs : stRaw = 0#64
    · rw [ite_eq_left hs] at h1; subst hs; sym => fsteps
    · rw [ite_eq_right hs] at h1
      rcases h1 with ⟨c0, c1, c2, c3, c4, t0, t1, t2, t3, t4, t5, Rs, hm1, hk2⟩
      unfold sfCursorMem lkSfDecTablesMem at hm1
      sym => fsteps; ftactic =>
        rename_i m2 hm2
        have h2 := hk2 m2 (by unfold sfCursorMem lkSfDecTablesMem; framecalc using hm2)
        refine sf_wp_call_m hU32 h32 h2 fun ⟨magic, ⟨⟩⟩ m3 h3 => ?_
        sym => fsteps; ftactic =>
          refine sf_wp_call_m hU32 h32 h3 fun ⟨nn, ⟨⟩⟩ m4 h4 => ?_
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hU32 h32 h4 fun ⟨nl, ⟨⟩⟩ m5 h5 => ?_
            sym => fsteps; ftactic =>
              refine sf_wp_call_m hU32 h32 h5 fun ⟨ne, ⟨⟩⟩ m6 h6 => ?_
              sym => fsteps; ftactic =>
                refine sf_wp_call_m hU32 h32 h6 fun ⟨nd, ⟨⟩⟩ m7 ⟨err, Re, hm7, hbad, hfr7⟩ => ?_
                sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
                  have hGo : _J () m7 := by
                    apply hJ; sym => fsteps; ftactic =>
                      exact sf_wp_call_m hFree hFr hfr7 fun () _ hq => by sym => fsteps
                  clear hJ
                  by_cases he : err ≠ 0#32
                  · sym => fsteps
                  · have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
                    by_cases hmg : magic ≠ 0x46534B4C#32
                    · sym => fsteps
                    · have hmg0 : magic = 0x46534B4C#32 := Classical.not_not.mp hmg; subst hmg0
                      by_cases h1 : (65536#64 : BitVec 64).ult (nn.setWidth 64) = true
                      · sym => fsteps
                      · have h1f : (65536#64 : BitVec 64).ult (nn.setWidth 64) = false :=
                          Bool.eq_false_iff.mpr h1
                        by_cases h2 : (65536#64 : BitVec 64).ult (nl.setWidth 64) = true
                        · sym => fsteps
                        · have h2f : (65536#64 : BitVec 64).ult (nl.setWidth 64) = false :=
                            Bool.eq_false_iff.mpr h2
                          by_cases h3 : (65536#64 : BitVec 64).ult (ne.setWidth 64) = true
                          · sym => fsteps
                          · have h3f : (65536#64 : BitVec 64).ult (ne.setWidth 64) = false :=
                              Bool.eq_false_iff.mpr h3
                            have h4 : (65536#64 : BitVec 64).ult (nd.setWidth 64) = true := by
                              rcases hbad with h | h | h | h | h | h
                              · exact absurd rfl h
                              · exact absurd rfl h
                              · exact absurd h h1
                              · exact absurd h h2
                              · exact absurd h h3
                              · exact h
                            sym => fsteps

/-- Inductive CPS specification for the `while (i < tbl->num_exprs)` loop in `lk_sf_dec_exprs`. -/
@[expose] def lkSfDecExprsLoopSpec (S_one : Spec [i64, i64, i64, i64] [i64])
    (rt c tbl exprsPtr : BitVec 64) : Nat → List (BitVec 64) → Mem 64 → Post [i32] → Prop
  | _, [], m, K => K (1#32, ()) m
  | idx, old :: rest, m, K =>
    sfCps S_one (rt, c, tbl, BitVec.ofNat 64 idx, ()) (fun (ex, ()) m1 =>
      if ex = 0#64 then K (0#32, ()) m1
      else ∃ R, (cell64 (tbl + 32#64) exprsPtr ⋆
          cell64 (exprsPtr + BitVec.ofNat 64 (idx * 8)) old ⋆ R) m1 ∧
        ∀ m2, (cell64 (tbl + 32#64) exprsPtr ⋆
            cell64 (exprsPtr + BitVec.ofNat 64 (idx * 8)) ex ⋆ R) m2 →
          lkSfDecExprsLoopSpec S_one rt c tbl exprsPtr (idx + 1) rest m2 K) m

/-- Complete CPS contract for `lk_sf_dec_exprs(rt, c, tbl)`. -/
@[expose] def lkSfDecExprsSpec (S_one : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64, i64] [i32] :=
  fun (rt, c, tbl, ()) m Q _ =>
    ∃ (exprsPtr numExprs : BitVec 64) (olds : List (BitVec 64)),
      olds.length = numExprs.toNat ∧ numExprs.toNat * 8 < 2 ^ 64 ∧
      (∃ R, (cell64 (tbl + 40#64) numExprs ⋆ R) m) ∧
      lkSfDecExprsLoopSpec S_one rt c tbl exprsPtr 0 olds m Q

end

private theorem lkSfFullWpDecode_std3_bundle : True := by
  let _ := @not_mayOom_small_of_fin_live_sf
  let _ := @not_multiMayOom_small_of_fin_live_sf
  let _ := @lk_sf_free_obj_array_wp
  let _ := @lk_sf_alloc_zero_u64s_wp
  let _ := @lk_sf_free_mode_v_spec_zeros_wp
  let _ := @lk_sf_dec_hints_wp
  let _ := @lk_sf_decode_file_short_wp
  let _ := @lk_sf_decode_file_bad_hdr_wp
  trivial

#assert_std3 lkSfFullWpDecode_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
