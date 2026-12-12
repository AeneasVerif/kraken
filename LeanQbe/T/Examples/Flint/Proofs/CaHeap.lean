/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
public import LeanQbe.T.Examples.Flint.Proofs.ArfConv
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Repack
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.FrameCalcExt.MonoPool

/-!
# Shared FrameCalc Separation-Logic & Aliasing Kit for Calcium (`Flint/Proofs/CaHeap.lean`)

Reusable zero-duplication separation-logic combinators (`set_option framecalc.check true`,
`<= std3`, `0` `sorry`) shared across all Calcium WP proof files (`CaFieldCore`, `CaCore`,
`CaArith`, `CaTrans`, `CaPoly`, `CaMat`, `CaModule`):
1. `MonoState CaCtxState`, `CaStep` algebra, `caDen`/`CaElemWf` context monotonicity, and
   `MonoHeap` instances for all `Ca*Full*` predicates.
2. `memSub` / `*Reads` / `CaReads` / `CaReadable` lifting & framing lemmas.
3. `CaHdrSlot` / `CaFullSlot` / `CaFullAt` pack, unpack, and arena-retirement combinators.
4. `CaCtxFullAt` field loaders, sub-context borrowing (`BiPool.At`, `FlintArenaAt`,
   `CaPolyCtxPtrs`, `CaArbCtxPtrs`, `CaQqbarCtxPtrs`), table index split/rejoin, and
   mark/release arena frames.
5. `CaCtxFullAt → CaCtxAt` bridge connecting `Spec/CaFull.lean` to `Spec/Ca.lean`.
6. `C0Stepper` / `C0Grind` / `MonoPool` registrations for all `CaFull` predicates.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. `CaCtxState` Monotonicity, `CaStep` Algebra, & `caDen` Stability -/

theorem CaCtxState.Extends.refl (c : CaCtxState) : c.Extends c :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
   fun i hi => ⟨c.exts[i]'hi, c.exts[i]'hi, List.getElem?_eq_getElem hi,
     List.getElem?_eq_getElem hi, rfl, rfl, rfl, fun _ _ _ => id⟩,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem CaCtxState.Extends.trans {a b c : CaCtxState}
    (h1 : a.Extends b) (h2 : b.Extends c) : a.Extends c := by
  refine ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1,
    Nat.le_trans h1.2.2.1 h2.2.2.1, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩
  · obtain ⟨ea, eb, hea, heb, hk1, ha1, hq1, hr1⟩ := h1.2.2.2.1 i hi
    obtain ⟨eb', ec, heb', hec, hk2, ha2, hq2, hr2⟩ := h2.2.2.2.1 i (Nat.lt_of_lt_of_le hi h1.1)
    have heq : eb' = eb := Option.some.inj (heb'.symm.trans heb)
    subst heq
    exact ⟨ea, ec, hea, hec, hk2.trans hk1, ha2.trans ha1, hq2.trans hq1,
      fun p z hk hr => hr2 p z (hk1 ▸ hk) (hr1 p z hk hr)⟩
  · exact (h2.2.2.2.2.1 i (Nat.lt_of_lt_of_le hi h1.2.1)).trans (h1.2.2.2.2.1 i hi)
  · exact (h2.2.2.2.2.2.1 i (Nat.lt_of_lt_of_le hi h1.2.2.1)).trans (h1.2.2.2.2.2.1 i hi)
  · exact (h2.2.2.2.2.2.2.1 i (Nat.lt_of_lt_of_le hi h1.2.2.1)).trans (h1.2.2.2.2.2.2.1 i hi)

theorem CaCtxState.Extends.precLim_eq {a b : CaCtxState} (h : a.Extends b) :
    b.precLim = a.precLim := h.2.2.2.2.2.2.2

instance : MonoState CaCtxState where
  Extends := CaCtxState.Extends
  refl := CaCtxState.Extends.refl
  trans := CaCtxState.Extends.trans

theorem CaPoolStep.refl {st : PoolState} (h : st.Wf) : CaPoolStep st st :=
  ⟨h, PoolState.Extends.refl st⟩

theorem CaPoolStep.trans {a b c : PoolState} (h1 : CaPoolStep a b) (h2 : CaPoolStep b c) :
    CaPoolStep a c :=
  ⟨h2.1, PoolState.Extends.trans h1.2 h2.2⟩

theorem CaPolyStep.refl {st : PoolState} {ar : ArenaState} (hs : st.Wf) (ha : ar.Wf) :
    CaPolyStep st st ar ar :=
  ⟨hs, PoolState.Extends.refl st, ha, ArenaState.Extends.refl ar⟩

theorem CaPolyStep.trans {st0 st1 st2 : PoolState} {ar0 ar1 ar2 : ArenaState}
    (h1 : CaPolyStep st0 st1 ar0 ar1) (h2 : CaPolyStep st1 st2 ar1 ar2) :
    CaPolyStep st0 st2 ar0 ar2 :=
  ⟨h2.1, PoolState.Extends.trans h1.2.1 h2.2.1, h2.2.2.1,
   ArenaState.Extends.trans h1.2.2.2 h2.2.2.2⟩

theorem CaStep.refl {st : PoolState} {ar : ArenaState} (cs : CaCtxState)
    (hs : st.Wf) (ha : ar.Wf) : CaStep st st ar ar cs cs :=
  ⟨hs, PoolState.Extends.refl st, ha, ArenaState.Extends.refl ar,
   CaCtxState.Extends.refl cs, id, id⟩

theorem CaStep.trans {st0 st1 st2 : PoolState} {ar0 ar1 ar2 : ArenaState}
    {cs0 cs1 cs2 : CaCtxState}
    (h1 : CaStep st0 st1 ar0 ar1 cs0 cs1) (h2 : CaStep st1 st2 ar1 ar2 cs1 cs2) :
    CaStep st0 st2 ar0 ar2 cs0 cs2 :=
  ⟨h2.1, PoolState.Extends.trans h1.2.1 h2.2.1, h2.2.2.1,
   ArenaState.Extends.trans h1.2.2.2.1 h2.2.2.2.1,
   CaCtxState.Extends.trans h1.2.2.2.2.1 h2.2.2.2.2.1,
   fun hc => h2.2.2.2.2.2.1 (h1.2.2.2.2.2.1 hc),
   fun hl => h2.2.2.2.2.2.2 (h1.2.2.2.2.2.2 hl)⟩

theorem CaStep.of_pool {st st' : PoolState} {ar : ArenaState} {cs : CaCtxState}
    (h : CaPoolStep st st') (ha : ar.Wf) : CaStep st st' ar ar cs cs :=
  ⟨h.1, h.2, ha, ArenaState.Extends.refl ar, CaCtxState.Extends.refl cs, id, id⟩

theorem CaStep.of_arena {st : PoolState} {ar ar' : ArenaState} {cs : CaCtxState}
    (hs : st.Wf) (ha : ar'.Wf) (hExt : ar.Extends ar') : CaStep st st ar ar' cs cs :=
  ⟨hs, PoolState.Extends.refl st, ha, hExt, CaCtxState.Extends.refl cs, id, id⟩

theorem CaStep.of_poly {st st' : PoolState} {ar ar' : ArenaState} {cs : CaCtxState}
    (h : CaPolyStep st st' ar ar') : CaStep st st' ar ar' cs cs :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, CaCtxState.Extends.refl cs, id, id⟩

theorem caFieldEntry_toRef_mono {c c' : CaCtxState} (hExt : c.Extends c')
    {f : CaFieldEntry} (hf : f.Wf c.exts) :
    f.toRef c'.exts = f.toRef c.exts := by
  cases f with
  | qq => rfl
  | nf e nfMod =>
    obtain ⟨_, P, z, ent, hent, _, _, _, _⟩ := hf
    have he : e < c.exts.length := by
      cases hlt : decide (e < c.exts.length)
      · rw [List.getElem?_eq_none (by simp at hlt; omega)] at hent; cases hent
      · simpa using hlt
    obtain ⟨ea, eb, hea, heb, hk, _, _, _⟩ := hExt.2.2.2.1 e he
    have heq : ea = ent := Option.some.inj (hea.symm.trans hent)
    subst heq
    simp only [CaFieldEntry.toRef, hea, heb, hk]
  | mpoly es ideal isVieta s vp =>
    obtain ⟨_, hlt, _, _, _, _⟩ := hf
    simp only [CaFieldEntry.toRef]
    split
    · congr 1; apply List.map_congr_left; intro i hi
      obtain ⟨ea, eb, hea, heb, hk, _, _, _⟩ := hExt.2.2.2.1 i (hlt i hi)
      simp only [hea, heb, hk]
    · congr 1; apply List.map_congr_left; intro i hi
      obtain ⟨ea, eb, hea, heb, hk, _, _, _⟩ := hExt.2.2.2.1 i (hlt i hi)
      simp only [hea, heb, hk]

theorem caCtxState_extends_toRef {L : CaCtxLayout} {c c' : CaCtxState}
    (hwf : c.Wf L) (hExt : c.Extends c') : caCtxExtends c.toRef c'.toRef := by
  refine ⟨by simp [CaCtxState.toRef, hExt.2.1], fun i hi => ?_⟩
  simp only [CaCtxState.toRef, List.length_map] at hi ⊢
  have hf := hExt.2.2.2.2.1 i hi
  have hfi : c.fields[i]? = some (c.fields[i]'hi) := List.getElem?_eq_getElem hi
  have hfi' : c'.fields[i]? = some (c.fields[i]'hi) := hf.trans hfi
  rw [List.getElem?_map, List.getElem?_map, hfi, hfi', Option.map_some, Option.map_some]
  exact congrArg some (caFieldEntry_toRef_mono hExt (hwf.2.2.2.2.2.2.1 _ (List.getElem_mem hi)))

theorem caDen_mono_ctx {L : CaCtxLayout} {c c' : CaCtxState} {x : CaElemRef} {z : CComplex}
    (hwf : c.Wf L) (hExt : c.Extends c') (hd : caDen c.toRef x = some z) :
    caDen c'.toRef x = some z := by
  have hRef := caCtxState_extends_toRef hwf hExt
  cases x with
  | rat q => exact hd
  | special tag => simp [caDen] at hd
  | nf fi p =>
    simp only [caDen] at hd ⊢
    cases hfi : c.toRef.fields[fi]? with
    | none => simp [hfi] at hd
    | some F =>
      have hlt : fi < c.toRef.fields.length := by
        cases h : decide (fi < c.toRef.fields.length)
        · rw [List.getElem?_eq_none (by simp at h; omega)] at hfi; cases hfi
        · simpa using h
      rw [hRef.2 fi hlt, hfi]; rw [hfi] at hd; exact hd
  | mpolyQ fi num den =>
    simp only [caDen] at hd ⊢
    cases hfi : c.toRef.fields[fi]? with
    | none => simp [hfi] at hd
    | some F =>
      have hlt : fi < c.toRef.fields.length := by
        cases h : decide (fi < c.toRef.fields.length)
        · rw [List.getElem?_eq_none (by simp at h; omega)] at hfi; cases hfi
        · simpa using h
      rw [hRef.2 fi hlt, hfi]; rw [hfi] at hd; exact hd

theorem caElemWf_mono_ctx {c c' : CaCtxState} {x : CaElemRef}
    (hExt : c.Extends c') (hx : CaElemWf c x) : CaElemWf c' x := by
  cases x with
  | rat _ => trivial
  | special _ => exact hx
  | nf fi poly =>
    obtain ⟨hlt, ⟨e, m, hfi⟩, hnorm⟩ := hx
    exact ⟨Nat.lt_of_lt_of_le hlt hExt.2.1, ⟨e, m, (hExt.2.2.2.2.1 fi hlt).trans hfi⟩, hnorm⟩
  | mpolyQ fi num den =>
    obtain ⟨es, id, iv, sc, vp, hfi, hn, hd, hc, he1, he2⟩ := hx
    have hlt : fi < c.fields.length := by
      cases h : decide (fi < c.fields.length)
      · rw [List.getElem?_eq_none (by simp at h; omega)] at hfi; cases hfi
      · simpa using h
    exact ⟨es, id, iv, sc, vp, (hExt.2.2.2.2.1 fi hlt).trans hfi, hn, hd, hc, he1, he2⟩

theorem caElemWf_to_reduceWf {cs : CaCtxState} {x : CaElemRef} (hx : CaElemWf cs x) :
    CaElemReduceWf cs x := by
  cases x with
  | rat _ | nf _ _ | special _ => exact hx
  | mpolyQ fi num den =>
    obtain ⟨es, id, iv, sc, vp, hfi, hn, hd, hc, he1, he2⟩ := hx
    exact ⟨es, id, iv, sc, vp, hfi, hn, hd, hc.2.1, hc.2.2.1, hc.2.2.2.1, he1, he2⟩

theorem caFullAt_to_caFullReduceAt {st : PoolState} {p : BitVec 64} {x : CaElemRef} {m : Mem 64}
    (hm : CaFullAt st p x m) : CaFullReduceAt st p x m := by
  cases x with
  | rat _ | nf _ _ | special _ => exact hm
  | mpolyQ fi num den =>
    dsimp only [CaFullAt, CaFullReduceAt] at hm ⊢
    have h1 := sep_mono (P' := FmpzMpolyAt st (p + 64#64) num ⋆ FmpzMpolyAt st (p + 104#64) den)
      (fun _ h => by
        have ha : p + 64#64 + 40#64 = p + 104#64 := by rw [BitVec.add_assoc]; rfl
        rw [← ha]; exact h.2)
      (by framecalc using hm : (FmpzMpolyQAt st (p + 64#64) ⟨num, den⟩ ⋆ _) m)
    framecalc using h1

theorem caFieldScale_mono_ctx {c c' : CaCtxState} {fi : Nat}
    (hExt : c.Extends c') (hlt : fi < c.fields.length) :
    caFieldScale c' fi = caFieldScale c fi := by
  unfold caFieldScale
  rw [hExt.2.2.2.2.1 fi hlt]

theorem caFieldCompatible_mono_ctx {c c' : CaCtxState} {f1 f2 : Nat}
    (hExt : c.Extends c') (h1 : f1 < c.fields.length) (h2 : f2 < c.fields.length)
    (hc : CaFieldCompatible c f1 f2) : CaFieldCompatible c' f1 f2 := by
  rcases hc with h | h | h | ⟨s1, s2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr
      ⟨by rw [caFieldScale_mono_ctx hExt h1]; exact s1,
       by rw [caFieldScale_mono_ctx hExt h2]; exact s2⟩))

/-! ## 2. `PoolState.Extends` Monotonicity & `MonoHeap` Instances -/

private theorem sep_mono2_ca {P P' Q Q' : Mem 64 → Prop} {m : Mem 64}
    (hp : ∀ m', P m' → P' m') (hq : ∀ m', Q m' → Q' m') (h : (P ⋆ Q) m) : (P' ⋆ Q') m := by
  have h1 := sep_mono hp h
  have h2 : (Q ⋆ P') m := by framecalc using h1
  have h3 := sep_mono hq h2
  framecalc using h3

theorem CaFullAt.mono {st st' : PoolState} {p : BitVec 64} {x : CaElemRef} {m : Mem 64}
    (hExt : st.Extends st') (h : CaFullAt st p x m) : CaFullAt st' p x m := by
  cases x with
  | rat q =>
    dsimp only [CaFullAt] at h ⊢
    have h1 := sep_mono (P' := BigRat.AtRat st' (p + 16#64) q)
      (fun _ hb => BigRat.AtRat.mono hExt hb)
      (by framecalc using h : (BigRat.AtRat st (p + 16#64) q ⋆ _) m)
    framecalc using h1
  | nf fi poly =>
    dsimp only [CaFullAt] at h ⊢
    have h1 := sep_mono (P' := FmpqPolyAt st' (p + 32#64) poly)
      (fun _ hp => FmpqPolyAt.mono hExt hp)
      (by framecalc using h : (FmpqPolyAt st (p + 32#64) poly ⋆ _) m)
    framecalc using h1
  | mpolyQ fi num den =>
    dsimp only [CaFullAt] at h ⊢
    have h1 := sep_mono (P' := FmpzMpolyQAt st' (p + 64#64) ⟨num, den⟩)
      (fun _ hq => FmpzMpolyQAt.mono hExt hq)
      (by framecalc using h : (FmpzMpolyQAt st (p + 64#64) ⟨num, den⟩ ⋆ _) m)
    framecalc using h1
  | special tag => exact h

theorem CaFullArrayAt.mono {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {p : BitVec 64} {xs : List CaElemRef} {m : Mem 64},
      CaFullArrayAt st p xs m → CaFullArrayAt st' p xs m
  | _, [], _, hm => hm
  | _, _ :: _, _, hm =>
    sep_mono2_ca (fun _ h1 => CaFullAt.mono hExt h1) (fun _ h2 => CaFullArrayAt.mono hExt h2) hm

theorem CaArgArrayAt.mono {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {p : BitVec 64} {xs : List CaElemRef} {snaps : Nat → Mem 64} {idx : Nat} {m : Mem 64},
      CaArgArrayAt st p xs snaps idx m → CaArgArrayAt st' p xs snaps idx m
  | _, [], _, _, _, hm => hm
  | _, _ :: _, _, _, _, hm =>
    sep_mono2_ca (fun _ ⟨heq, h1⟩ => ⟨heq, CaFullAt.mono hExt h1⟩)
      (fun _ h2 => CaArgArrayAt.mono hExt h2) hm

theorem caArgArrayAt_congr {st : PoolState} {snaps1 snaps2 : Nat → Mem 64} :
    ∀ {p : BitVec 64} {xs : List CaElemRef} {idx : Nat} {m : Mem 64},
      (∀ k, k < xs.length → snaps1 (idx + k) = snaps2 (idx + k)) →
      CaArgArrayAt st p xs snaps1 idx m → CaArgArrayAt st p xs snaps2 idx m
  | _, [], _, _, _, hm => hm
  | _, _ :: _, idx, _, hEq, hm =>
    sep_mono2_ca
      (fun _ ⟨heq, h1⟩ => ⟨heq.trans (by simpa using hEq 0 (by simp)), h1⟩)
      (fun _ h2 => caArgArrayAt_congr
        (fun k hk => by
          have h := hEq (k + 1) (by simp; omega)
          rwa [show idx + (k + 1) = idx + 1 + k by omega] at h) h2) hm

theorem CaExtFullAt.mono {st st' : PoolState} {p : BitVec 64} {e : CaExtEntry} {m : Mem 64}
    (hExt : st.Extends st') (h : CaExtFullAt st p e m) : CaExtFullAt st' p e m := by
  obtain ⟨hash, aux, hm⟩ := h
  refine ⟨hash, aux, ?_⟩
  cases e with | mk kind argIdx qEnc enc prec =>
  dsimp only at hm ⊢
  have h1 := sep_mono (P' := AcbAt st' (p + 136#64) enc) (fun _ ha => AcbAt.mono hExt ha)
    (by framecalc using hm : (AcbAt st (p + 136#64) enc ⋆ _) m)
  cases kind with
  | qqbar poly val =>
    dsimp only at h1 ⊢
    have h2 := sep_mono (P' := FmpzPolyAt st' (p + 32#64) poly)
      (fun _ hp => FmpzPolyAt.mono hExt hp)
      (by framecalc using h1 : (FmpzPolyAt st (p + 32#64) poly ⋆ _) m)
    have h3 := sep_mono (P' := AcbAt st' (p + 56#64) qEnc)
      (fun _ ha => AcbAt.mono hExt ha)
      (by framecalc using h2 : (AcbAt st (p + 56#64) qEnc ⋆ _) m)
    framecalc using h3
  | constPi | constLog2 | expOf _ | logOf _ | sqrtOf _ | atanOf _ | atanhOf _ =>
    dsimp only at h1 ⊢
    have h2 := sep_mono (P' := AcbAt st' (p + 56#64) qEnc)
      (fun _ ha => AcbAt.mono hExt ha)
      (by framecalc using h1 : (AcbAt st (p + 56#64) qEnc ⋆ _) m)
    framecalc using h2

theorem CaExtArrayAt.mono {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {p : BitVec 64} {es : List CaExtEntry} {m : Mem 64},
      CaExtArrayAt st p es m → CaExtArrayAt st' p es m
  | _, [], _, hm => hm
  | _, _ :: _, _, hm =>
    sep_mono2_ca (fun _ h1 => CaExtFullAt.mono hExt h1) (fun _ h2 => CaExtArrayAt.mono hExt h2) hm

theorem FmpzMpolyArrayAt.monoC {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {p : BitVec 64} {gs : List FmpzMpoly} {m : Mem 64},
      FmpzMpolyArrayAt st p gs m → FmpzMpolyArrayAt st' p gs m
  | _, [], _, hm => hm
  | _, _ :: _, _, hm =>
    sep_mono2_ca (fun _ h1 => FmpzMpolyAt.mono hExt h1)
      (fun _ h2 => FmpzMpolyArrayAt.monoC hExt h2) hm

theorem CaFieldFullAt.mono {st st' : PoolState} {p : BitVec 64} {f : CaFieldEntry} {m : Mem 64}
    (hExt : st.Extends st') (h : CaFieldFullAt st p f m) : CaFieldFullAt st' p f m := by
  cases f with
  | qq => exact h
  | nf extIdx nfMod =>
    obtain ⟨extPtr, hm⟩ := h
    refine ⟨extPtr, ?_⟩
    have h1 := sep_mono (P' := FmpqPolyAt st' (p + 24#64) nfMod)
      (fun _ hp => FmpqPolyAt.mono hExt hp)
      (by framecalc using hm : (FmpqPolyAt st (p + 24#64) nfMod ⋆ _) m)
    framecalc using h1
  | mpoly extIdxs ideal isVieta scale vp =>
    obtain ⟨extPtr, idealPtr, hScale, idealCap, hle, hcap, hden, hm⟩ := h
    refine ⟨extPtr, idealPtr, hScale, idealCap, hle, hcap, BigInt.Denotes.mono hExt hden, ?_⟩
    have h1 := sep_mono (P' := FmpzMpolyArrayAt st' idealPtr ideal)
      (fun _ hg => FmpzMpolyArrayAt.monoC hExt hg)
      (by framecalc using hm : (FmpzMpolyArrayAt st idealPtr ideal ⋆ _) m)
    framecalc using h1

theorem CaFieldArrayAt.mono {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {p : BitVec 64} {fs : List CaFieldEntry} {m : Mem 64},
      CaFieldArrayAt st p fs m → CaFieldArrayAt st' p fs m
  | _, [], _, hm => hm
  | _, _ :: _, _, hm =>
    sep_mono2_ca (fun _ h1 => CaFieldFullAt.mono hExt h1)
      (fun _ h2 => CaFieldArrayAt.mono hExt h2) hm

theorem CaPolyFullAt.mono {st st' : PoolState} {p : BitVec 64} {cs : List CaElemRef} {m : Mem 64}
    (hExt : st.Extends st') (h : CaPolyFullAt st p cs m) : CaPolyFullAt st' p cs m := by
  obtain ⟨cPtr, alloc, hle, hcap, hm⟩ := h
  refine ⟨cPtr, alloc, hle, hcap, ?_⟩
  have h1 := sep_mono (P' := CaFullArrayAt st' cPtr cs)
    (fun _ ha => CaFullArrayAt.mono hExt ha)
    (by framecalc using hm : (CaFullArrayAt st cPtr cs ⋆ _) m)
  framecalc using h1

theorem CaPolyAnyAt.mono {st st' : PoolState} {p : BitVec 64} {m : Mem 64}
    (hExt : st.Extends st') (h : CaPolyAnyAt st p m) : CaPolyAnyAt st' p m := by
  obtain ⟨csF, hm⟩ := h; exact ⟨csF, CaPolyFullAt.mono hExt hm⟩

theorem CaMatFullAt.mono {st st' : PoolState} {p : BitVec 64} {r c : Nat}
    {es : List CaElemRef} {m : Mem 64}
    (hExt : st.Extends st') (h : CaMatFullAt st p r c es m) : CaMatFullAt st' p r c es m := by
  obtain ⟨ePtr, hlen, hr, hc, hm⟩ := h
  refine ⟨ePtr, hlen, hr, hc, ?_⟩
  have h1 := sep_mono (P' := CaFullArrayAt st' ePtr es)
    (fun _ ha => CaFullArrayAt.mono hExt ha)
    (by framecalc using hm : (CaFullArrayAt st ePtr es ⋆ _) m)
  framecalc using h1

theorem CaDeps.QqbarQSepAt.mono {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly} {z : CComplex}
    {m : Mem 64} (hExt : st.Extends st') (h : CaDeps.QqbarQSepAt st p P z m) :
    CaDeps.QqbarQSepAt st' p P z m := by
  obtain ⟨enc, hlen, hev, hsep, hm⟩ := h
  exact ⟨enc, hlen, hev, hsep,
    sep_mono2_ca (fun _ hp => FmpzPolyAt.mono hExt hp) (fun _ ha => AcbAt.mono hExt ha) hm⟩

theorem CaDeps.QqbarQSepArrayAt.mono {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {p : BitVec 64} {rs : List (FmpzPoly × CComplex)} {m : Mem 64},
      CaDeps.QqbarQSepArrayAt st p rs m → CaDeps.QqbarQSepArrayAt st' p rs m
  | _, [], _, hm => hm
  | _, (_, _) :: _, _, hm =>
    sep_mono2_ca (fun _ h1 => CaDeps.QqbarQSepAt.mono hExt h1)
      (fun _ h2 => CaDeps.QqbarQSepArrayAt.mono hExt h2) hm

theorem CaAt.mono {st st' : PoolState} {p : BitVec 64} {x : CaElemRef} {m : Mem 64}
    (hExt : st.Extends st') (h : CaAt st p x m) : CaAt st' p x m := by
  cases x with
  | rat q =>
    dsimp only [CaAt] at h ⊢
    have h1 := sep_mono (P' := BigRat.AtRat st' (p + 16#64) q)
      (fun _ hb => BigRat.AtRat.mono hExt hb)
      (by framecalc using h : (BigRat.AtRat st (p + 16#64) q ⋆ _) m)
    framecalc using h1
  | nf fi poly =>
    dsimp only [CaAt] at h ⊢
    have h1 := sep_mono (P' := FmpqPolyAt st' (p + 32#64) poly)
      (fun _ hp => FmpqPolyAt.mono hExt hp)
      (by framecalc using h : (FmpqPolyAt st (p + 32#64) poly ⋆ _) m)
    framecalc using h1
  | mpolyQ fi num den =>
    dsimp only [CaAt] at h ⊢
    have h1 := sep_mono (P' := FmpzMpolyQAt st' (p + 64#64) ⟨num, den⟩)
      (fun _ hq => FmpzMpolyQAt.mono hExt hq)
      (by framecalc using h : (FmpzMpolyQAt st (p + 64#64) ⟨num, den⟩ ⋆ _) m)
    framecalc using h1
  | special tag => exact h

instance (p : BitVec 64) (x : CaElemRef) : MonoHeap (fun st : PoolState => CaFullAt st p x) where
  mono hExt h := CaFullAt.mono hExt h
instance (p : BitVec 64) (xs : List CaElemRef) :
    MonoHeap (fun st : PoolState => CaFullArrayAt st p xs) where
  mono hExt h := CaFullArrayAt.mono hExt h
instance (p : BitVec 64) (e : CaExtEntry) :
    MonoHeap (fun st : PoolState => CaExtFullAt st p e) where
  mono hExt h := CaExtFullAt.mono hExt h
instance (p : BitVec 64) (es : List CaExtEntry) :
    MonoHeap (fun st : PoolState => CaExtArrayAt st p es) where
  mono hExt h := CaExtArrayAt.mono hExt h
instance (p : BitVec 64) (f : CaFieldEntry) :
    MonoHeap (fun st : PoolState => CaFieldFullAt st p f) where
  mono hExt h := CaFieldFullAt.mono hExt h
instance (p : BitVec 64) (fs : List CaFieldEntry) :
    MonoHeap (fun st : PoolState => CaFieldArrayAt st p fs) where
  mono hExt h := CaFieldArrayAt.mono hExt h
instance (p : BitVec 64) (cs : List CaElemRef) :
    MonoHeap (fun st : PoolState => CaPolyFullAt st p cs) where
  mono hExt h := CaPolyFullAt.mono hExt h
instance (p : BitVec 64) : MonoHeap (fun st : PoolState => CaPolyAnyAt st p) where
  mono hExt h := CaPolyAnyAt.mono hExt h
instance (p : BitVec 64) (r c : Nat) (es : List CaElemRef) :
    MonoHeap (fun st : PoolState => CaMatFullAt st p r c es) where
  mono hExt h := CaMatFullAt.mono hExt h
instance (p : BitVec 64) (P : FmpzPoly) (z : CComplex) :
    MonoHeap (fun st : PoolState => CaDeps.QqbarQSepAt st p P z) where
  mono hExt h := CaDeps.QqbarQSepAt.mono hExt h
instance (p : BitVec 64) (rs : List (FmpzPoly × CComplex)) :
    MonoHeap (fun st : PoolState => CaDeps.QqbarQSepArrayAt st p rs) where
  mono hExt h := CaDeps.QqbarQSepArrayAt.mono hExt h
instance (p : BitVec 64) (x : CaElemRef) : MonoHeap (fun st : PoolState => CaAt st p x) where
  mono hExt h := CaAt.mono hExt h

/-! ## 3. `memSub`, `*Reads`, `CaReads`, & `CaReadable` Combinators -/

theorem memSub_refl (m : Mem 64) : memSub m m := fun _ _ h => h

theorem memSub_trans {m1 m2 m3 : Mem 64} (h12 : memSub m1 m2) (h23 : memSub m2 m3) :
    memSub m1 m3 := fun k v h => h23 k v (h12 k v h)

theorem memSub_union_left {m1 m2 : Mem 64} (hd : m1.inter m2 = ∅) :
    memSub m1 (m1.union m2) := by
  intro k v hk
  have hnot : m2[k]? = none := by
    apply Std.ExtHashMap.getElem?_eq_none
    intro hmem2
    have hmem1 : k ∈ m1 := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hk])
    have := eq_empty_iff_forall_not_mem.mp hd k
    exact this (by rw [inter_eq, mem_inter_iff]; exact ⟨hmem1, hmem2⟩)
  rw [union_eq, getElem?_union, hnot]; simp [hk]

theorem memSub_union_right {m1 m2 : Mem 64} : memSub m2 (m1.union m2) := by
  intro k v hk
  rw [union_eq, getElem?_union]; simp [hk]

theorem memSub_of_sep_left {P Q : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q) m) :
    ∃ m1 : Mem 64, memSub m1 m ∧ P m1 := by
  obtain ⟨m1, m2, rfl, hd, h1, _⟩ := sep_iff.mp h
  exact ⟨m1, memSub_union_left hd, h1⟩

theorem memSub_of_sep_right {P Q : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q) m) :
    ∃ m2 : Mem 64, memSub m2 m ∧ Q m2 := by
  obtain ⟨m1, m2, rfl, _, _, h2⟩ := sep_iff.mp h
  exact ⟨m2, memSub_union_right, h2⟩

theorem loadBytes_of_memSub {mSub m : Mem 64} (hsub : memSub mSub m)
    {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : mSub.loadBytes a n = some bs) : m.loadBytes a n = some bs := by
  have h' := h
  rw [← h, mem_loadBytes_def, mem_loadBytes_def]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hmem := Mem.mem_of_loadBytes h' (List.mem_range.mp hi)
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?]
  cases hget : mSub[a + BitVec.ofNat 64 i]? with
  | none =>
    exact absurd (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmem) (by simp [hget])
  | some v => exact hsub _ v hget

theorem loadVal_of_memSub {mSub m : Mem 64} (hsub : memSub mSub m)
    {t : Ty} {a : BitVec 64} {v : Val t} (h : loadVal mSub t a = some v) :
    loadVal m t a = some v := by
  rw [loadVal, Option.bind_eq_some_iff] at h
  obtain ⟨i, hi, hv⟩ := h
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
  obtain ⟨bs, hbs, rfl⟩ := hi
  rw [loadVal, mem_loadInt_def, loadBytes_of_memSub hsub hbs]
  exact hv

theorem BigRatReads.mono {st st' : PoolState} {m : Mem 64} {p : BitVec 64} {q : Rat}
    (hExt : st.Extends st') (h : BigRatReads st m p q) : BigRatReads st' m p q :=
  let ⟨mSub, hs, ha⟩ := h; ⟨mSub, hs, BigRat.AtRat.mono hExt ha⟩

theorem BigRatReads.mono_mem {st : PoolState} {m1 m2 : Mem 64} {p : BitVec 64} {q : Rat}
    (hsub : memSub m1 m2) (h : BigRatReads st m1 p q) : BigRatReads st m2 p q :=
  let ⟨mSub, hs, ha⟩ := h; ⟨mSub, memSub_trans hs hsub, ha⟩

theorem FmpqPolyReads.mono {st st' : PoolState} {m : Mem 64} {p : BitVec 64} {P : FmpqPoly}
    (hExt : st.Extends st') (h : FmpqPolyReads st m p P) : FmpqPolyReads st' m p P :=
  let ⟨mSub, hs, ha⟩ := h; ⟨mSub, hs, FmpqPolyAt.mono hExt ha⟩

theorem FmpqPolyReads.mono_mem {st : PoolState} {m1 m2 : Mem 64} {p : BitVec 64} {P : FmpqPoly}
    (hsub : memSub m1 m2) (h : FmpqPolyReads st m1 p P) : FmpqPolyReads st m2 p P :=
  let ⟨mSub, hs, ha⟩ := h; ⟨mSub, memSub_trans hs hsub, ha⟩

theorem FmpzMpolyReads.mono {st st' : PoolState} {m : Mem 64} {p : BitVec 64} {P : FmpzMpoly}
    (hExt : st.Extends st') (h : FmpzMpolyReads st m p P) : FmpzMpolyReads st' m p P :=
  let ⟨mSub, hs, ha⟩ := h; ⟨mSub, hs, FmpzMpolyAt.mono hExt ha⟩

theorem FmpzMpolyReads.mono_mem {st : PoolState} {m1 m2 : Mem 64} {p : BitVec 64} {P : FmpzMpoly}
    (hsub : memSub m1 m2) (h : FmpzMpolyReads st m1 p P) : FmpzMpolyReads st m2 p P :=
  let ⟨mSub, hs, ha⟩ := h; ⟨mSub, memSub_trans hs hsub, ha⟩

theorem FmpzMpolyQReads.mono {st st' : PoolState} {m : Mem 64} {p : BitVec 64} {Q : FmpzMpolyQ}
    (hExt : st.Extends st') (h : FmpzMpolyQReads st m p Q) : FmpzMpolyQReads st' m p Q :=
  ⟨h.1, FmpzMpolyReads.mono hExt h.2.1, FmpzMpolyReads.mono hExt h.2.2⟩

theorem FmpzMpolyQReads.mono_mem {st : PoolState} {m1 m2 : Mem 64} {p : BitVec 64} {Q : FmpzMpolyQ}
    (hsub : memSub m1 m2) (h : FmpzMpolyQReads st m1 p Q) : FmpzMpolyQReads st m2 p Q :=
  ⟨h.1, FmpzMpolyReads.mono_mem hsub h.2.1, FmpzMpolyReads.mono_mem hsub h.2.2⟩

theorem AcbReads.mono {st st' : PoolState} {m : Mem 64} {p : BitVec 64} {v : AcbVal}
    (hExt : st.Extends st') (h : AcbReads st m p v) : AcbReads st' m p v :=
  let ⟨mSub, hs, ha⟩ := h; ⟨mSub, hs, AcbAt.mono hExt ha⟩

theorem AcbReads.mono_mem {st : PoolState} {m1 m2 : Mem 64} {p : BitVec 64} {v : AcbVal}
    (hsub : memSub m1 m2) (h : AcbReads st m1 p v) : AcbReads st m2 p v :=
  let ⟨mSub, hs, ha⟩ := h; ⟨mSub, memSub_trans hs hsub, ha⟩

theorem CaReads.mono {st st' : PoolState} {m : Mem 64} {p : BitVec 64} {x : CaElemRef}
    (hExt : st.Extends st') (h : CaReads st m p x) : CaReads st' m p x := by
  cases x with
  | rat q => exact ⟨h.1, h.2.1, BigRatReads.mono hExt h.2.2⟩
  | nf fi poly => exact ⟨h.1, h.2.1, h.2.2.1, FmpqPolyReads.mono hExt h.2.2.2⟩
  | mpolyQ fi num den => exact ⟨h.1, h.2.1, h.2.2.1, FmpzMpolyQReads.mono hExt h.2.2.2⟩
  | special tag => exact h

theorem CaReads.mono_mem {st : PoolState} {m1 m2 : Mem 64} {p : BitVec 64} {x : CaElemRef}
    (hsub : memSub m1 m2) (h : CaReads st m1 p x) : CaReads st m2 p x := by
  cases x with
  | rat q =>
    exact ⟨loadVal_of_memSub hsub h.1, loadVal_of_memSub hsub h.2.1,
      BigRatReads.mono_mem hsub h.2.2⟩
  | nf fi poly =>
    obtain ⟨qn, qd, hqn, hqd⟩ := h.2.2.1
    exact ⟨loadVal_of_memSub hsub h.1, loadVal_of_memSub hsub h.2.1,
      ⟨qn, qd, loadVal_of_memSub hsub hqn, loadVal_of_memSub hsub hqd⟩,
      FmpqPolyReads.mono_mem hsub h.2.2.2⟩
  | mpolyQ fi num den =>
    obtain ⟨qn, qd, hqn, hqd⟩ := h.2.2.1
    exact ⟨loadVal_of_memSub hsub h.1, loadVal_of_memSub hsub h.2.1,
      ⟨qn, qd, loadVal_of_memSub hsub hqn, loadVal_of_memSub hsub hqd⟩,
      FmpzMpolyQReads.mono_mem hsub h.2.2.2⟩
  | special tag =>
    obtain ⟨qn, qd, hqn, hqd⟩ := h.2.2
    exact ⟨let ⟨fIdx, hf⟩ := h.1; ⟨fIdx, loadVal_of_memSub hsub hf⟩,
      loadVal_of_memSub hsub h.2.1,
      ⟨qn, qd, loadVal_of_memSub hsub hqn, loadVal_of_memSub hsub hqd⟩⟩

theorem CaReadable.mono {L : CaCtxLayout} {st st' : PoolState} {cs cs' : CaCtxState}
    {mR : Mem 64} {p : BitVec 64} {x : CaElemRef}
    (hSt : st.Extends st') (hCs : cs.Extends cs') (h : CaReadable L st cs mR p x) :
    CaReadable L st' cs' mR p x := by
  rcases h with hr | ⟨aidx, hlt, hp, ha⟩ |
    ⟨fi, aidx, Nx, Dx, P, hlt, ha, hP, hx, h0, h8, hq, hcan, hden, hnum⟩
  · exact Or.inl (CaReads.mono hSt hr)
  · exact Or.inr (Or.inl ⟨aidx, Nat.lt_of_lt_of_le hlt hCs.2.2.1, hp,
      (hCs.2.2.2.2.2.1 aidx hlt).trans ha⟩)
  · exact Or.inr (Or.inr ⟨fi, aidx, Nx, Dx, P, Nat.lt_of_lt_of_le hlt hCs.2.2.1,
      (hCs.2.2.2.2.2.1 aidx hlt).trans ha, hP, hx, h0, h8, hq, hcan,
      FmpzMpolyReads.mono hSt hden, fun hd => by
        rw [hCs.2.2.2.2.2.2.1 aidx hlt] at hd ⊢
        exact FmpzMpolyReads.mono hSt (hnum hd)⟩)

theorem CaReadable.mono_mem {L : CaCtxLayout} {st : PoolState} {cs : CaCtxState}
    {m1 m2 : Mem 64} {p : BitVec 64} {x : CaElemRef}
    (hsub : memSub m1 m2) (h : CaReadable L st cs m1 p x) : CaReadable L st cs m2 p x := by
  rcases h with hr | he |
    ⟨fi, aidx, Nx, Dx, P, hlt, ha, hP, hx, h0, h8, ⟨qn, qd, hqn, hqd⟩, hcan, hden, hnum⟩
  · exact Or.inl (CaReads.mono_mem hsub hr)
  · exact Or.inr (Or.inl he)
  · refine Or.inr (Or.inr ⟨fi, aidx, Nx, Dx, P, hlt, ha, hP, hx,
      loadVal_of_memSub hsub h0, loadVal_of_memSub hsub h8,
      ⟨qn, qd, loadVal_of_memSub hsub hqn, loadVal_of_memSub hsub hqd⟩,
      hcan, FmpzMpolyReads.mono_mem hsub hden, fun hd2 => ?_⟩)
    have hd1 : (cs.argSnap aidx).inter m1 = ∅ := by
      rw [inter_eq]; ext k; simp only [getElem?_inter]
      by_cases hm1 : k ∈ m1
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
          (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hm1)
        have h2 : m2[k]? = some v := hsub k v hv
        have hna : (cs.argSnap aidx)[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmA =>
          (eq_empty_iff_forall_not_mem.mp hd2 k) (by
            rw [inter_eq, mem_inter_iff]
            exact ⟨hmA, Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h2]; rfl)⟩)
        simp only [hm1, ↓reduceIte, hna, getElem?_empty]
      · simp only [hm1, ↓reduceIte, getElem?_empty]
    have hsubA : memSub ((cs.argSnap aidx).union m1) ((cs.argSnap aidx).union m2) := by
      intro k v hk; simp only [union_eq, getElem?_union] at hk ⊢
      cases h1 : m1[k]? with
      | some w =>
        rw [h1] at hk; dsimp only [Option.or] at hk; cases hk
        rw [hsub k v h1]; rfl
      | none =>
        rw [h1] at hk; dsimp only [Option.or] at hk
        have hn2 : m2[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hm2 =>
          (eq_empty_iff_forall_not_mem.mp hd2 k) (by
            rw [inter_eq, mem_inter_iff]
            exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl), hm2⟩)
        rw [hn2]; exact hk
    exact FmpzMpolyReads.mono_mem hsubA (hnum hd1)

private theorem bigRatSlot_load_words {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot p ⋆ R) m) :
    ∃ qn qd : BitVec 64, loadVal m i64 p = some qn ∧ loadVal m i64 (p + 8#64) = some qd := by
  obtain ⟨m1, m2, rfl, hd, ⟨qn, qd, hq⟩, hR⟩ := sep_iff.mp hm
  have hm' : (cell64 p qn ⋆ cell64 (p + 8#64) qd ⋆ R) (m1.union m2) := by
    have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, hq, hR⟩; framecalc using h0
  exact ⟨qn, qd, loadVal_cell64 (by framecalc using hm'), loadVal_cell64 (by framecalc using hm')⟩

theorem caFullAt_to_caReads {st : PoolState} {p : BitVec 64} {x : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (CaFullAt st p x ⋆ R) m) :
    CaReads st m p x := by
  cases x with
  | rat q =>
    dsimp only [CaFullAt] at hm
    obtain ⟨m1, hs1, hq⟩ := memSub_of_sep_left
      (by framecalc using hm : (BigRat.AtRat st (p + 16#64) q ⋆ _) m)
    exact ⟨loadVal_cell64 (by framecalc using hm), loadVal_cell64 (by framecalc using hm),
      ⟨m1, hs1, hq⟩⟩
  | nf fi poly =>
    dsimp only [CaFullAt] at hm
    obtain ⟨m1, hs1, hp⟩ := memSub_of_sep_left
      (by framecalc using hm : (FmpqPolyAt st (p + 32#64) poly ⋆ _) m)
    obtain ⟨qn, qd, hqn, hqd⟩ := bigRatSlot_load_words
      (by framecalc using hm : (BigRat.Slot (p + 16#64) ⋆ _) m)
    rw [show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at hqd
    exact ⟨loadVal_cell64 (by framecalc using hm), loadVal_cell64 (by framecalc using hm),
      ⟨qn, qd, hqn, hqd⟩, ⟨m1, hs1, hp⟩⟩
  | mpolyQ fi num den =>
    dsimp only [CaFullAt] at hm
    obtain ⟨m1, hs1, hq⟩ := memSub_of_sep_left
      (by framecalc using hm : (FmpzMpolyQAt st (p + 64#64) ⟨num, den⟩ ⋆ _) m)
    obtain ⟨hcan, hnd⟩ := hq
    obtain ⟨mn, hsn, hn⟩ := memSub_of_sep_left hnd
    obtain ⟨md, hsd, hd⟩ := memSub_of_sep_right hnd
    obtain ⟨qn, qd, hqn, hqd⟩ := bigRatSlot_load_words
      (by framecalc using hm : (BigRat.Slot (p + 16#64) ⋆ _) m)
    rw [show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at hqd
    exact ⟨loadVal_cell64 (by framecalc using hm), loadVal_cell64 (by framecalc using hm),
      ⟨qn, qd, hqn, hqd⟩, ⟨hcan, ⟨mn, memSub_trans hsn hs1, hn⟩, ⟨md, memSub_trans hsd hs1, hd⟩⟩⟩
  | special tag =>
    obtain ⟨m1, m2, hu, hd, ⟨fIdx, hf⟩, h2⟩ := sep_iff.mp hm
    have hm' : ((cell64 p fIdx ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 tag) ⋆
        region (p + 16#64) 128) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hf, h2⟩
    have hreg : (region (p + 16#64) 128 ⋆
        (cell64 p fIdx ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 tag) ⋆ R)) m := by framecalc using hm'
    rw [show (128 : Nat) = 8 + 120 by decide, region_split (by decide),
        show (120 : Nat) = 8 + 112 by decide, region_split (by decide),
        show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at hreg
    obtain ⟨mA, mB, rfl, hdA, hA, hB⟩ := sep_iff.mp
      (by framecalc using hreg :
        (region (p + 16#64) 8 ⋆ (region (p + 24#64) 8 ⋆ region (p + 24#64 + 8#64) 112 ⋆
          cell64 p fIdx ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 tag) ⋆ R)) m)
    obtain ⟨qn, hqn⟩ := region8_to_cell64 hA
    obtain ⟨mC, mD, rfl, hdC, hC, hD⟩ := sep_iff.mp
      (by framecalc using hB :
        (region (p + 24#64) 8 ⋆ (region (p + 24#64 + 8#64) 112 ⋆
          cell64 p fIdx ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 tag) ⋆ R)) mB)
    obtain ⟨qd, hqd⟩ := region8_to_cell64 hC
    have hq2 : (cell64 (p + 16#64) qn ⋆ cell64 (p + 24#64) qd ⋆
        (region (p + 24#64 + 8#64) 112 ⋆
          cell64 p fIdx ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 tag) ⋆ R))
        (mA.union (mC.union mD)) := by
      have h0 := sep_iff.mpr ⟨mA, mC.union mD, rfl, hdA, hqn,
        sep_iff.mpr ⟨mC, mD, rfl, hdC, hqd, hD⟩⟩
      framecalc using h0
    exact ⟨⟨fIdx, loadVal_cell64 (by framecalc using hm')⟩,
      loadVal_cell64 (by framecalc using hm'),
      ⟨qn, qd, loadVal_cell64 (by framecalc using hq2), loadVal_cell64 (by framecalc using hq2)⟩⟩

theorem caAt_to_caReads {st : PoolState} {p : BitVec 64} {x : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (CaAt st p x ⋆ R) m) :
    CaReads st m p x := by
  cases x with
  | rat q =>
    dsimp only [CaAt] at hm
    obtain ⟨m1, hs1, hq⟩ := memSub_of_sep_left
      (by framecalc using hm : (BigRat.AtRat st (p + 16#64) q ⋆ _) m)
    exact ⟨loadVal_cell64 (by framecalc using hm), loadVal_cell64 (by framecalc using hm),
      ⟨m1, hs1, hq⟩⟩
  | nf fi poly =>
    dsimp only [CaAt] at hm
    obtain ⟨m1, hs1, hp⟩ := memSub_of_sep_left
      (by framecalc using hm : (FmpqPolyAt st (p + 32#64) poly ⋆ _) m)
    obtain ⟨qn, qd, hqn, hqd⟩ := bigRatSlot_load_words
      (by framecalc using hm : (BigRat.Slot (p + 16#64) ⋆ _) m)
    rw [show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at hqd
    exact ⟨loadVal_cell64 (by framecalc using hm), loadVal_cell64 (by framecalc using hm),
      ⟨qn, qd, hqn, hqd⟩, ⟨m1, hs1, hp⟩⟩
  | mpolyQ fi num den =>
    dsimp only [CaAt] at hm
    obtain ⟨m1, hs1, hq⟩ := memSub_of_sep_left
      (by framecalc using hm : (FmpzMpolyQAt st (p + 64#64) ⟨num, den⟩ ⋆ _) m)
    obtain ⟨hcan, hnd⟩ := hq
    obtain ⟨mn, hsn, hn⟩ := memSub_of_sep_left hnd
    obtain ⟨md, hsd, hd⟩ := memSub_of_sep_right hnd
    obtain ⟨qn, qd, hqn, hqd⟩ := bigRatSlot_load_words
      (by framecalc using hm : (BigRat.Slot (p + 16#64) ⋆ _) m)
    rw [show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at hqd
    exact ⟨loadVal_cell64 (by framecalc using hm), loadVal_cell64 (by framecalc using hm),
      ⟨qn, qd, hqn, hqd⟩, ⟨hcan, ⟨mn, memSub_trans hsn hs1, hn⟩, ⟨md, memSub_trans hsd hs1, hd⟩⟩⟩
  | special tag =>
    dsimp only [CaAt] at hm
    obtain ⟨qn, qd, hqn, hqd⟩ := bigRatSlot_load_words
      (by framecalc using hm : (BigRat.Slot (p + 16#64) ⋆ _) m)
    rw [show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at hqd
    exact ⟨⟨0#64, loadVal_cell64 (by framecalc using hm)⟩,
      loadVal_cell64 (by framecalc using hm), ⟨qn, qd, hqn, hqd⟩⟩

/-! ## 4. Region / Slot Carving, Collapsing, & Arena Retirement -/

theorem bigRatSlot_to_region16 {p : BitVec 64} {m : Mem 64} (hm : BigRat.Slot p m) :
    region p 16 m := by
  obtain ⟨w0, w1, hsep⟩ := hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hsep
  rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, cell64_to_region h1, cell64_to_region h2⟩

theorem region16_to_bigRatSlot {p : BitVec 64} {m : Mem 64} (hm : region p 16 m) :
    BigRat.Slot p m := by
  rw [show (16 : Nat) = 8 + 8 by decide, region_split (by decide)] at hm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨v1, hv1⟩ := region8_to_cell64 h1
  obtain ⟨v2, hv2⟩ := region8_to_cell64 h2
  exact ⟨v1, v2, sep_iff.mpr ⟨m1, m2, rfl, hd, hv1, hv2⟩⟩

theorem bigRatAtRat_to_slot {st : PoolState} {p : BitVec 64} {q : Rat} {m : Mem 64}
    (hm : BigRat.AtRat st p q m) : BigRat.Slot p m := by
  obtain ⟨hn, hd, hsep, _, _⟩ := hm; exact ⟨hn, hd, hsep⟩

theorem caHdrSlot_to_caFullSlot {p : BitVec 64} {m : Mem 64} (hm : CaHdrSlot p m) :
    CaFullSlot p m := by
  refine ⟨fun _ => False, ?_⟩
  rw [memDom_empty]; framecalc using hm

theorem caHdrSlot_to_rat_slots {p : BitVec 64} {m : Mem 64} (hm : CaHdrSlot p m) :
    ∃ w0 w1 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ BigRat.Slot (p + 16#64) ⋆
       region (p + 32#64) 112) m := by
  unfold CaHdrSlot at hm
  rw [show (144 : Nat) = 8 + 136 by decide, region_split (by decide)] at hm
  rw [show (136 : Nat) = 8 + 128 by decide, region_split (by decide)] at hm
  rw [show (128 : Nat) = 16 + 112 by decide, region_split (by decide)] at hm
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 16#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl] at hm
  have h1 := sep_mono (P' := BigRat.Slot (p + 16#64)) (fun _ h => region16_to_bigRatSlot h)
    (by framecalc using hm : (region (p + 16#64) 16 ⋆ _) m)
  obtain ⟨m0, mRest0, rfl, hd0, hr0, hRest0⟩ := sep_iff.mp
    (by framecalc using h1 : (region p 8 ⋆ _) m)
  obtain ⟨w0, hw0⟩ := region8_to_cell64 hr0
  obtain ⟨m1, mRest1, rfl, hd1, hr1, hRest1⟩ := sep_iff.mp
    (by framecalc using hRest0 : (region (p + 8#64) 8 ⋆ _) mRest0)
  obtain ⟨w1, hw1⟩ := region8_to_cell64 hr1
  have h01 : (cell64 (p + 8#64) w1 ⋆ (BigRat.Slot (p + 16#64) ⋆ region (p + 32#64) 112))
      (m1.union mRest1) := sep_iff.mpr ⟨m1, mRest1, rfl, hd1, hw1, hRest1⟩
  have h00 : (cell64 p w0 ⋆
      (cell64 (p + 8#64) w1 ⋆ (BigRat.Slot (p + 16#64) ⋆ region (p + 32#64) 112)))
      (m0.union (m1.union mRest1)) := sep_iff.mpr ⟨m0, m1.union mRest1, rfl, hd0, hw0, h01⟩
  exact ⟨w0, w1, by framecalc using h00⟩

theorem caInitAt_to_rat0 {st : PoolState} {p : BitVec 64} {m : Mem 64}
    (hm : CaInitAt st p m) : CaFullAt st p (.rat 0) m := by
  unfold CaInitAt at hm
  obtain ⟨mF, mR, rfl, hd, ⟨cPtr, hd0, hf⟩, hR⟩ := sep_iff.mp
    (by framecalc using hm : (FmpqPolyEmptySlot (p + 32#64) ⋆ _) m)
  have hAll : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ BigRat.AtRat st (p + 16#64) 0 ⋆
      array64 (p + 32#64)
        [cPtr, hd0, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64])
      (mF.union mR) := by
    simp only [array64]
    have h0 := sep_iff.mpr ⟨mF, mR, rfl, hd, hf, hR⟩
    framecalc using h0
  have hreg := sep_mono (P' := region (p + 32#64) 112)
    (fun _ h => array64_to_region (by simp) h)
    (by framecalc using hAll :
      (array64 (p + 32#64)
        [cPtr, hd0, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ⋆ _)
        (mF.union mR))
  dsimp only [CaFullAt]; framecalc using hreg

theorem caFullAt_to_caFullSlot {st : PoolState} {p : BitVec 64} {x : CaElemRef} {m : Mem 64}
    (hm : CaFullAt st p x m) : CaFullSlot p m := by
  cases x with
  | rat q =>
    dsimp only [CaFullAt] at hm
    have h0 := sep_mono (P' := region p 8) (fun _ h => cell64_to_region h)
      (by framecalc using hm : (cell64 p 0#64 ⋆ _) m)
    have h1 := sep_mono (P' := region (p + 8#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using h0 : (cell64 (p + 8#64) 0#64 ⋆ _) m)
    have h2 := sep_mono (P' := region (p + 16#64) 16)
      (fun _ h => bigRatSlot_to_region16 (bigRatAtRat_to_slot h))
      (by framecalc using h1 : (BigRat.AtRat st (p + 16#64) q ⋆ _) m)
    have hm1 := region_merge_step (p := p) (a := 8) (b := 8) (by decide)
      (by framecalc using h2 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ _) m)
    have hm2 := region_merge_step (p := p) (a := 16) (b := 16) (by decide)
      (by framecalc using hm1 : (region p 16 ⋆ region (p + 16#64) 16 ⋆ _) m)
    have hm3 := region_merge_step (p := p) (a := 32) (b := 112) (by decide)
      (by framecalc using hm2 : (region p 32 ⋆ region (p + 32#64) 112 ⋆ _) m)
    exact caHdrSlot_to_caFullSlot (by unfold CaHdrSlot; framecalc using hm3)
  | nf fi poly =>
    dsimp only [CaFullAt] at hm
    obtain ⟨mF, mR, rfl, hdisj, hF, hR⟩ := sep_iff.mp
      (by framecalc using hm : (FmpqPolyAt st (p + 32#64) poly ⋆ _) m)
    obtain ⟨cs0, den0, _, _, _, _, _, cPtr0, hd0, hs0, tail0, _, _, _, _, _, hqp0⟩ := hF
    obtain ⟨Dbuf, hBuf⟩ := withDom_intro (R := cell64 (p + 32#64) cPtr0 ⋆
      cell64 (p + 32#64 + 8#64) hd0 ⋆
      cell64 (p + 32#64 + 16#64) (BitVec.ofNat 64 cs0.length) ⋆
      cell64 (p + 32#64 + 24#64) (BitVec.ofNat 64 (hs0.length + tail0.length)))
      (by framecalc using hqp0 : (array64 cPtr0 (hs0 ++ tail0) ⋆ _) mF)
    have hBufD := withDom_toMemDom hBuf
    have hAll : (cell64 p (BitVec.ofNat 64 fi) ⋆ cell64 (p + 8#64) 0#64 ⋆
        BigRat.Slot (p + 16#64) ⋆ cell64 (p + 32#64) cPtr0 ⋆
        cell64 (p + 32#64 + 8#64) hd0 ⋆
        cell64 (p + 32#64 + 16#64) (BitVec.ofNat 64 cs0.length) ⋆
        cell64 (p + 32#64 + 24#64) (BitVec.ofNat 64 (hs0.length + tail0.length)) ⋆
        region (p + 64#64) 80 ⋆ MemDom Dbuf) (mF.union mR) := by
      have h0 := sep_iff.mpr ⟨mF, mR, rfl, hdisj, hBufD, hR⟩
      framecalc using h0
    have r0 := sep_mono (P' := region p 8) (fun _ h => cell64_to_region h)
      (by framecalc using hAll : (cell64 p (BitVec.ofNat 64 fi) ⋆ _) (mF.union mR))
    have r1 := sep_mono (P' := region (p + 8#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using r0 : (cell64 (p + 8#64) 0#64 ⋆ _) (mF.union mR))
    have r2 := sep_mono (P' := region (p + 16#64) 16) (fun _ h => bigRatSlot_to_region16 h)
      (by framecalc using r1 : (BigRat.Slot (p + 16#64) ⋆ _) (mF.union mR))
    have r3 := sep_mono (P' := region (p + 32#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using r2 : (cell64 (p + 32#64) cPtr0 ⋆ _) (mF.union mR))
    have r4 := sep_mono (P' := region (p + 32#64 + 8#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using r3 : (cell64 (p + 32#64 + 8#64) hd0 ⋆ _) (mF.union mR))
    have r5 := sep_mono (P' := region (p + 32#64 + 16#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using r4 :
        (cell64 (p + 32#64 + 16#64) (BitVec.ofNat 64 cs0.length) ⋆ _) (mF.union mR))
    have r6 := sep_mono (P' := region (p + 32#64 + 24#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using r5 :
        (cell64 (p + 32#64 + 24#64) (BitVec.ofNat 64 (hs0.length + tail0.length)) ⋆ _)
          (mF.union mR))
    have m1 := region_merge_step (p := p) (a := 8) (b := 8) (by decide)
      (by framecalc using r6 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ _) (mF.union mR))
    have m2 := region_merge_step (p := p) (a := 16) (b := 16) (by decide)
      (by framecalc using m1 : (region p 16 ⋆ region (p + 16#64) 16 ⋆ _) (mF.union mR))
    have m3 := region_merge_step (p := p + 32#64) (a := 8) (b := 8) (by decide)
      (by framecalc using m2 :
        (region (p + 32#64) 8 ⋆ region (p + 32#64 + 8#64) 8 ⋆ _) (mF.union mR))
    have m4 := region_merge_step (p := p + 48#64) (a := 8) (b := 8) (by decide)
      (by rw [show p + 32#64 + 16#64 = p + 48#64 by rw [BitVec.add_assoc]; rfl,
              show p + 32#64 + 24#64 = p + 48#64 + 8#64 by
                rw [BitVec.add_assoc, BitVec.add_assoc]; rfl] at m3
          framecalc using m3 :
            (region (p + 48#64) 8 ⋆ region (p + 48#64 + 8#64) 8 ⋆ _) (mF.union mR))
    have m5 := region_merge_step (p := p + 32#64) (a := 16) (b := 16) (by decide)
      (by rw [show p + 48#64 = p + 32#64 + 16#64 by rw [BitVec.add_assoc]; rfl] at m4
          framecalc using m4 :
            (region (p + 32#64) 16 ⋆ region (p + 32#64 + 16#64) 16 ⋆ _) (mF.union mR))
    have m6 := region_merge_step (p := p) (a := 32) (b := 32) (by decide)
      (by framecalc using m5 : (region p 32 ⋆ region (p + 32#64) 32 ⋆ _) (mF.union mR))
    have m7 := region_merge_step (p := p) (a := 64) (b := 80) (by decide)
      (by framecalc using m6 : (region p 64 ⋆ region (p + 64#64) 80 ⋆ _) (mF.union mR))
    exact ⟨Dbuf, by unfold CaHdrSlot; framecalc using m7⟩
  | mpolyQ fi num den =>
    dsimp only [CaFullAt] at hm
    obtain ⟨mQ, mR, rfl, hdisj, hQ, hR⟩ := sep_iff.mp
      (by framecalc using hm : (FmpzMpolyQAt st (p + 64#64) ⟨num, den⟩ ⋆ _) m)
    obtain ⟨_, hND⟩ := hQ
    obtain ⟨mN, mD, rfl, hdisjND, hN, hD⟩ := sep_iff.mp hND
    have hmp_to_reg : ∀ (q : BitVec 64) (P : FmpzMpoly) (m0 : Mem 64),
        FmpzMpolyAt st q P m0 → ∃ D : BitVec 64 → Prop, (region q 40 ⋆ MemDom D) m0 := by
      intro q P m0 hP
      obtain ⟨cPtr, ePtr, hs, cT, eT, _, _, _, _, _, _, hc⟩ := hP
      obtain ⟨D, hD0⟩ := withDom_intro (R := cell64 q cPtr ⋆ cell64 (q + 8#64) ePtr ⋆
          cell64 (q + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
          cell64 (q + 24#64) (BitVec.ofNat 64 (hs.length + cT.length)) ⋆
          cell64 (q + 32#64) (BitVec.ofNat 64 P.nvars))
        (by framecalc using hc : ((array64 cPtr (hs ++ cT) ⋆
          array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eT)) ⋆ _) m0)
      have hDD := withDom_toMemDom hD0
      have s0 := sep_mono (P' := region q 8) (fun _ h => cell64_to_region h)
        (by framecalc using hDD : (cell64 q cPtr ⋆ _) m0)
      have s1 := sep_mono (P' := region (q + 8#64) 8) (fun _ h => cell64_to_region h)
        (by framecalc using s0 : (cell64 (q + 8#64) ePtr ⋆ _) m0)
      have s2 := sep_mono (P' := region (q + 16#64) 8) (fun _ h => cell64_to_region h)
        (by framecalc using s1 : (cell64 (q + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆ _) m0)
      have s3 := sep_mono (P' := region (q + 24#64) 8) (fun _ h => cell64_to_region h)
        (by framecalc using s2 :
          (cell64 (q + 24#64) (BitVec.ofNat 64 (hs.length + cT.length)) ⋆ _) m0)
      have s4 := sep_mono (P' := region (q + 32#64) 8) (fun _ h => cell64_to_region h)
        (by framecalc using s3 : (cell64 (q + 32#64) (BitVec.ofNat 64 P.nvars) ⋆ _) m0)
      have u1 := region_merge_step (p := q) (a := 8) (b := 8) (by decide)
        (by framecalc using s4 : (region q 8 ⋆ region (q + 8#64) 8 ⋆ _) m0)
      have u2 := region_merge_step (p := q) (a := 16) (b := 8) (by decide)
        (by framecalc using u1 : (region q 16 ⋆ region (q + 16#64) 8 ⋆ _) m0)
      have u3 := region_merge_step (p := q) (a := 24) (b := 8) (by decide)
        (by framecalc using u2 : (region q 24 ⋆ region (q + 24#64) 8 ⋆ _) m0)
      have u4 := region_merge_step (p := q) (a := 32) (b := 8) (by decide)
        (by framecalc using u3 : (region q 32 ⋆ region (q + 32#64) 8 ⋆ _) m0)
      exact ⟨D, by framecalc using u4⟩
    obtain ⟨Dn, hNn⟩ := hmp_to_reg (p + 64#64) num mN hN
    obtain ⟨Dd, hDd⟩ := hmp_to_reg (p + 64#64 + 40#64) den mD hD
    have hAll : (cell64 p (BitVec.ofNat 64 fi) ⋆ cell64 (p + 8#64) 0#64 ⋆
        BigRat.Slot (p + 16#64) ⋆ region (p + 32#64) 32 ⋆
        region (p + 64#64) 40 ⋆ region (p + 64#64 + 40#64) 40 ⋆
        MemDom Dn ⋆ MemDom Dd) ((mN.union mD).union mR) := by
      have hND' : ((region (p + 64#64) 40 ⋆ MemDom Dn) ⋆
          (region (p + 64#64 + 40#64) 40 ⋆ MemDom Dd)) (mN.union mD) :=
        sep_iff.mpr ⟨mN, mD, rfl, hdisjND, hNn, hDd⟩
      have hTot := sep_iff.mpr ⟨mN.union mD, mR, rfl, hdisj, hND', hR⟩
      framecalc using hTot
    have r0 := sep_mono (P' := region p 8) (fun _ h => cell64_to_region h)
      (by framecalc using hAll : (cell64 p (BitVec.ofNat 64 fi) ⋆ _) ((mN.union mD).union mR))
    have r1 := sep_mono (P' := region (p + 8#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using r0 : (cell64 (p + 8#64) 0#64 ⋆ _) ((mN.union mD).union mR))
    have r2 := sep_mono (P' := region (p + 16#64) 16) (fun _ h => bigRatSlot_to_region16 h)
      (by framecalc using r1 : (BigRat.Slot (p + 16#64) ⋆ _) ((mN.union mD).union mR))
    have rD := sep_mono (P' := MemDom (fun k => Dn k ∨ Dd k)) (fun _ h => memDom_sep_merge h)
      (by framecalc using r2 : ((MemDom Dn ⋆ MemDom Dd) ⋆ _) ((mN.union mD).union mR))
    have m1 := region_merge_step (p := p) (a := 8) (b := 8) (by decide)
      (by framecalc using rD : (region p 8 ⋆ region (p + 8#64) 8 ⋆ _) ((mN.union mD).union mR))
    have m2 := region_merge_step (p := p) (a := 16) (b := 16) (by decide)
      (by framecalc using m1 : (region p 16 ⋆ region (p + 16#64) 16 ⋆ _) ((mN.union mD).union mR))
    have m3 := region_merge_step (p := p) (a := 32) (b := 32) (by decide)
      (by framecalc using m2 : (region p 32 ⋆ region (p + 32#64) 32 ⋆ _) ((mN.union mD).union mR))
    have m4 := region_merge_step (p := p + 64#64) (a := 40) (b := 40) (by decide)
      (by framecalc using m3 :
        (region (p + 64#64) 40 ⋆ region (p + 64#64 + 40#64) 40 ⋆ _) ((mN.union mD).union mR))
    have m5 := region_merge_step (p := p) (a := 64) (b := 80) (m := (mN.union mD).union mR)
      (by decide)
      (by framecalc using m4 : (region p 64 ⋆ region (p + 64#64) 80 ⋆
        MemDom (fun k => Dn k ∨ Dd k)) ((mN.union mD).union mR))
    exact ⟨fun k => Dn k ∨ Dd k, by simpa only [CaHdrSlot] using m5⟩
  | special tag =>
    obtain ⟨fIdx, hm'⟩ := hm
    have r0 := sep_mono (P' := region p 8) (fun _ h => cell64_to_region h)
      (by framecalc using hm' : (cell64 p fIdx ⋆ _) m)
    have r1 := sep_mono (P' := region (p + 8#64) 8) (fun _ h => cell64_to_region h)
      (by framecalc using r0 : (cell64 (p + 8#64) (BitVec.ofNat 64 tag) ⋆ _) m)
    have m1 := region_merge_step (p := p) (a := 8) (b := 8) (by decide)
      (by framecalc using r1 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ _) m)
    have m2 := region_merge_step (p := p) (a := 16) (b := 128) (by decide)
      (by framecalc using m1 : (region p 16 ⋆ region (p + 16#64) 128 ⋆ _) m)
    exact caHdrSlot_to_caFullSlot (by unfold CaHdrSlot; framecalc using m2)

theorem caFullSlot_retire_to_hdr {arenaPtr p : BitVec 64} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (FlintArenaAt arenaPtr ar ⋆ CaFullSlot p ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (FlintArenaAt arenaPtr ar' ⋆ CaHdrSlot p ⋆ R) m := by
  obtain ⟨mS, mRest, rfl, hd, ⟨D, hSD⟩, hRest⟩ := sep_iff.mp
    (by framecalc using hm : (CaFullSlot p ⋆ _) m)
  have hm' : (FlintArenaAt arenaPtr ar ⋆ MemDom D ⋆ (CaHdrSlot p ⋆ R)) (mS.union mRest) := by
    have h0 := sep_iff.mpr ⟨mS, mRest, rfl, hd, hSD, hRest⟩
    framecalc using h0
  exact ⟨ar.retire D, ArenaState.Wf.retire har, ArenaState.Extends.retire ar D,
    by have ha := arena_absorb_memDom hm'; framecalc using ha⟩

/-! ## 5. `CaCtxFullAt` Loaders, Sub-Context Borrow/Restore, & `Spec/Ca.lean` Bridge -/

theorem caCtxFullAt_unpack {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    cs.Wf L ∧
    (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
     cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
     cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
     cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
     cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
     cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
     cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
     cell64 (ctxPtr + 72#64) L.argsPtr ⋆
     cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
     cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
     cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
     cell64 (ctxPtr + 112#64) cs.trigForm ⋆
     CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
     CaExtArrayAt st L.extsPtr cs.exts ⋆
     region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
       (224 * (L.extCap - cs.exts.length)) ⋆
     CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
     region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
       (96 * (L.fieldCap - cs.fields.length)) ⋆
     CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
     region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
       (144 * (L.argCap - cs.args.length)) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hwf, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h12 := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact ⟨hwf, by framecalc using h12⟩

theorem caCtxFullAt_pack {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : cs.Wf L)
    (hm : (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
     cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
     cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
     cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
     cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
     cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
     cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
     cell64 (ctxPtr + 72#64) L.argsPtr ⋆
     cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
     cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
     cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
     cell64 (ctxPtr + 112#64) cs.trigForm ⋆
     CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
     CaExtArrayAt st L.extsPtr cs.exts ⋆
     region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
       (224 * (L.extCap - cs.exts.length)) ⋆
     CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
     region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
       (96 * (L.fieldCap - cs.fields.length)) ⋆
     CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
     region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
       (144 * (L.argCap - cs.args.length)) ⋆ R) m) :
    (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m := by
  have h0 : ((cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
     cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
     cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
     cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
     cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
     cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
     cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
     cell64 (ctxPtr + 72#64) L.argsPtr ⋆
     cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
     cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
     cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
     cell64 (ctxPtr + 112#64) cs.trigForm ⋆
     CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
     CaExtArrayAt st L.extsPtr cs.exts ⋆
     region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
       (224 * (L.extCap - cs.exts.length)) ⋆
     CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
     region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
       (96 * (L.fieldCap - cs.fields.length)) ⋆
     CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
     region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
       (144 * (L.argCap - cs.args.length))) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hwf, hm1⟩, hm2⟩

theorem caQqbarCtxPtrs_unpack {qctx poly arb pool arena scr : BitVec 64} {cap : Nat}
    {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st ar ⋆ R) m) :
    cap < 2 ^ 58 ∧ 0 < scr.toNat ∧ scr.toNat + cap < 2 ^ 64 ∧
    (cell64 qctx poly ⋆ cell64 (qctx + 8#64) arb ⋆
     cell64 poly pool ⋆ cell64 (poly + 8#64) arena ⋆
     cell64 arb pool ⋆ cell64 (arb + 8#64) scr ⋆ cell64 (arb + 16#64) (BitVec.ofNat 64 cap) ⋆
     BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆ region scr cap ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨h1, h2, h3, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h12 := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact ⟨h1, h2, h3, by framecalc using h12⟩

theorem caQqbarCtxPtrs_pack {qctx poly arb pool arena scr : BitVec 64} {cap : Nat}
    {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : cap < 2 ^ 58) (h2 : 0 < scr.toNat) (h3 : scr.toNat + cap < 2 ^ 64)
    (hm : (cell64 qctx poly ⋆ cell64 (qctx + 8#64) arb ⋆
     cell64 poly pool ⋆ cell64 (poly + 8#64) arena ⋆
     cell64 arb pool ⋆ cell64 (arb + 8#64) scr ⋆ cell64 (arb + 16#64) (BitVec.ofNat 64 cap) ⋆
     BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆ region scr cap ⋆ R) m) :
    (CaQqbarCtxPtrs qctx poly arb pool arena scr cap st ar ⋆ R) m := by
  have h0 : ((cell64 qctx poly ⋆ cell64 (qctx + 8#64) arb ⋆
     cell64 poly pool ⋆ cell64 (poly + 8#64) arena ⋆
     cell64 arb pool ⋆ cell64 (arb + 8#64) scr ⋆ cell64 (arb + 16#64) (BitVec.ofNat 64 cap) ⋆
     BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆ region scr cap) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨h1, h2, h3, hm1⟩, hm2⟩

theorem caCtxFullAt_split_arena {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (FlintArenaAt L.arenaPtr ar ⋆ F ⋆ R) m ∧
      ∀ (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (FlintArenaAt L.arenaPtr ar' ⋆ F ⋆ R') m' → (CaCtxFullAt L ctxPtr st ar' cs ⋆ R') m' := by
  obtain ⟨hwf, _⟩ := caCtxFullAt_unpack hm
  obtain ⟨mCtx, mR, rfl, hdisjR, hCtx, hR⟩ := sep_iff.mp hm
  obtain ⟨_, hu0⟩ := hCtx
  obtain ⟨mQ, mT, rfl, hdisjQT, hQ, hT⟩ := sep_iff.mp
    (by framecalc using hu0 :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
        cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
        cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
        cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
        cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
        cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
        cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
        cell64 (ctxPtr + 72#64) L.argsPtr ⋆
        cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
        cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
        cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
        cell64 (ctxPtr + 112#64) cs.trigForm ⋆
        CaExtArrayAt st L.extsPtr cs.exts ⋆
        region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
          (224 * (L.extCap - cs.exts.length)) ⋆
        CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
        region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
          (96 * (L.fieldCap - cs.fields.length)) ⋆
        CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
        region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
          (144 * (L.argCap - cs.args.length)))) mCtx)
  obtain ⟨h1, h2, h3, hQm⟩ := hQ
  let F : Mem 64 → Prop :=
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
    cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
    cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
    BiPool.At L.poolPtr st ⋆ region L.scrPtr L.scrCap ⋆
    cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
    cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
    cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
    cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
    cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
    cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
    cell64 (ctxPtr + 112#64) cs.trigForm ⋆
    CaExtArrayAt st L.extsPtr cs.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆
    CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length))
  refine ⟨F, ?_, fun ar' R' m' hm' => ?_⟩
  · have hAll := sep_iff.mpr ⟨mQ.union mT, mR, rfl, hdisjR,
      sep_iff.mpr ⟨mQ, mT, rfl, hdisjQT, hQm, hT⟩, hR⟩
    dsimp only [F]; framecalc using hAll
  · dsimp only [F] at hm'
    have hq' := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap)
      h1 h2 h3 (by framecalc using hm' : (cell64 L.qctxPtr L.polyPtr ⋆
        cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆ cell64 L.polyPtr L.poolPtr ⋆
        cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ cell64 L.arbPtr L.poolPtr ⋆
        cell64 (L.arbPtr + 8#64) L.scrPtr ⋆ cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
        BiPool.At L.poolPtr st ⋆ FlintArenaAt L.arenaPtr ar' ⋆ region L.scrPtr L.scrCap ⋆ _) m')
    exact caCtxFullAt_pack hwf (by framecalc using hq')

theorem caCtxFullAt_retire_slot {L : CaCtxLayout} {ctxPtr p : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot p ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctxPtr st ar' cs ⋆ CaHdrSlot p ⋆ R) m := by
  obtain ⟨F, hSp, hRe⟩ := caCtxFullAt_split_arena (R := CaFullSlot p ⋆ R)
    (by framecalc using hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ (CaFullSlot p ⋆ R)) m)
  obtain ⟨ar', har', hExt, ha'⟩ := caFullSlot_retire_to_hdr har
    (by framecalc using hSp : (FlintArenaAt L.arenaPtr ar ⋆ CaFullSlot p ⋆ (F ⋆ R)) m)
  have hRet := hRe ar' (CaHdrSlot p ⋆ R) m
    (by framecalc using ha' : (FlintArenaAt L.arenaPtr ar' ⋆ F ⋆ (CaHdrSlot p ⋆ R)) m)
  exact ⟨ar', har', hExt, by framecalc using hRet⟩

theorem caCtxFullAt_retire_region {L : CaCtxLayout} {ctxPtr a : BitVec 64} {n : Nat}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hn : n ≤ 2 ^ 64)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ region a n ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctxPtr st ar' cs ⋆ R) m := by
  obtain ⟨F, hSp, hRe⟩ := caCtxFullAt_split_arena (R := region a n ⋆ R)
    (by framecalc using hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ (region a n ⋆ R)) m)
  have ha' := arena_absorb_region hn
    (by framecalc using hSp : (FlintArenaAt L.arenaPtr ar ⋆ region a n ⋆ (F ⋆ R)) m)
  exact ⟨ar.retire (inRange a n), ArenaState.Wf.retire har, ArenaState.Extends.retire ar _,
    hRe _ R m (by framecalc using ha')⟩

/-- Bridge `CaCtxFullAt` to `Spec/Ca.lean`'s opaque top-level `CaCtxAt`! -/
theorem caCtxFullAt_to_caCtxAt {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {m : Mem 64}
    (hm : CaCtxFullAt L ctxPtr st ar cs m) :
    CaCtxAt ctxPtr st ar L.scrPtr L.scrCap cs.toRef m := by
  obtain ⟨hwf, hu⟩ := hm
  have hvalid : cs.toRef.Valid := by
    intro F hF
    simp only [CaCtxState.toRef, List.mem_map] at hF
    obtain ⟨f, hf, rfl⟩ := hF
    exact (hwf.2.2.2.2.2.2.1 f hf).1
  have hlen : cs.toRef.fields.length = cs.fields.length := by simp [CaCtxState.toRef]
  obtain ⟨m1, m2, rfl, hd, hq, hRest⟩ := sep_iff.mp
    (by framecalc using hu :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr
        L.scrCap st ar ⋆ _) m)
  obtain ⟨h1, _, _, hqm⟩ := hq
  have hqAt : QqbarCtxAt L.qctxPtr st ar L.scrPtr L.scrCap m1 :=
    ⟨L.polyPtr, L.arbPtr, L.poolPtr, L.arenaPtr, h1, hqm⟩
  refine ⟨L.polyPtr, L.arbPtr, L.qctxPtr, L.extsPtr, BitVec.ofNat 64 cs.exts.length,
    BitVec.ofNat 64 L.extCap, L.fieldsPtr, BitVec.ofNat 64 L.fieldCap, L.argsPtr,
    BitVec.ofNat 64 cs.args.length, BitVec.ofNat 64 L.argCap, cs.precLim, cs.vietaLim,
    cs.trigForm,
    (CaExtArrayAt st L.extsPtr cs.exts ⋆
     region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
       (224 * (L.extCap - cs.exts.length)) ⋆
     CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
     region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
       (96 * (L.fieldCap - cs.fields.length)) ⋆
     CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
     region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
       (144 * (L.argCap - cs.args.length))),
    hvalid, ?_⟩
  rw [hlen]
  have hTot := sep_iff.mpr ⟨m1, m2, rfl, hd, hqAt, hRest⟩
  framecalc using hTot

/-! ## 6. Contiguous Array Index Split / Rejoin Helpers (`CaExt`, `CaField`, `CaFull`) -/

theorem caFullArrayAt_append {st : PoolState} {p : BitVec 64} {xs ys : List CaElemRef}
    {m : Mem 64} :
    CaFullArrayAt st p (xs ++ ys) m ↔
      (CaFullArrayAt st p xs ⋆ CaFullArrayAt st (p + BitVec.ofNat 64 (144 * xs.length)) ys) m := by
  induction xs generalizing p m with
  | nil => simp [CaFullArrayAt, emp_sep]
  | cons x xt ih =>
    simp only [List.cons_append, CaFullArrayAt, List.length_cons]
    have haddr : p + 144#64 + BitVec.ofNat 64 (144 * xt.length) =
        p + BitVec.ofNat 64 (144 * (xt.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : 144 + 144 * xt.length = 144 * (xt.length + 1) := by omega
      rw [← Nat.add_mod, this]
    constructor
    · intro h
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h
      have h2' := ih.mp h2
      rw [haddr] at h2'
      have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2'⟩
      framecalc using h0
    · intro h
      have h0 : (CaFullAt st p x ⋆
          (CaFullArrayAt st (p + 144#64) xt ⋆
           CaFullArrayAt st (p + BitVec.ofNat 64 (144 * (xt.length + 1))) ys)) m := by
        framecalc using h
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h0
      rw [← haddr] at h2
      exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ih.mpr h2⟩

theorem caExtArrayAt_append {st : PoolState} {p : BitVec 64} {xs ys : List CaExtEntry}
    {m : Mem 64} :
    CaExtArrayAt st p (xs ++ ys) m ↔
      (CaExtArrayAt st p xs ⋆ CaExtArrayAt st (p + BitVec.ofNat 64 (224 * xs.length)) ys) m := by
  induction xs generalizing p m with
  | nil => simp [CaExtArrayAt, emp_sep]
  | cons x xt ih =>
    simp only [List.cons_append, CaExtArrayAt, List.length_cons]
    have haddr : p + 224#64 + BitVec.ofNat 64 (224 * xt.length) =
        p + BitVec.ofNat 64 (224 * (xt.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : 224 + 224 * xt.length = 224 * (xt.length + 1) := by omega
      rw [← Nat.add_mod, this]
    constructor
    · intro h
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h
      have h2' := ih.mp h2; rw [haddr] at h2'
      have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2'⟩; framecalc using h0
    · intro h
      have h0 : (CaExtFullAt st p x ⋆ (CaExtArrayAt st (p + 224#64) xt ⋆
          CaExtArrayAt st (p + BitVec.ofNat 64 (224 * (xt.length + 1))) ys)) m := by
        framecalc using h
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h0
      rw [← haddr] at h2
      exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ih.mpr h2⟩

theorem caFieldArrayAt_append {st : PoolState} {p : BitVec 64} {xs ys : List CaFieldEntry}
    {m : Mem 64} :
    CaFieldArrayAt st p (xs ++ ys) m ↔
      (CaFieldArrayAt st p xs ⋆ CaFieldArrayAt st (p + BitVec.ofNat 64 (96 * xs.length)) ys) m := by
  induction xs generalizing p m with
  | nil => simp [CaFieldArrayAt, emp_sep]
  | cons x xt ih =>
    simp only [List.cons_append, CaFieldArrayAt, List.length_cons]
    have haddr : p + 96#64 + BitVec.ofNat 64 (96 * xt.length) =
        p + BitVec.ofNat 64 (96 * (xt.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : 96 + 96 * xt.length = 96 * (xt.length + 1) := by omega
      rw [← Nat.add_mod, this]
    constructor
    · intro h
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h
      have h2' := ih.mp h2; rw [haddr] at h2'
      have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2'⟩; framecalc using h0
    · intro h
      have h0 : (CaFieldFullAt st p x ⋆ (CaFieldArrayAt st (p + 96#64) xt ⋆
          CaFieldArrayAt st (p + BitVec.ofNat 64 (96 * (xt.length + 1))) ys)) m := by
        framecalc using h
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h0
      rw [← haddr] at h2
      exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ih.mpr h2⟩

theorem caFullArrayAt_getElem_reads {st : PoolState} {p : BitVec 64} {xs : List CaElemRef}
    {i : Nat} (hi : i < xs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullArrayAt st p xs ⋆ R) m) :
    CaReads st m (p + BitVec.ofNat 64 (144 * i)) (xs[i]'hi) := by
  have hsplit : xs = xs.take i ++ (xs[i]'hi) :: xs.drop (i + 1) := by
    have h1 := List.take_append_drop i xs
    have h2 : xs.drop i = (xs[i]'hi) :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [← h2]; exact h1.symm
  have htk : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  rw [hsplit] at hm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [caFullArrayAt_append, htk] at h1
  simp only [CaFullArrayAt] at h1
  have hm' : (CaFullAt st (p + BitVec.ofNat 64 (144 * i)) (xs[i]'hi) ⋆
      (CaFullArrayAt st p (xs.take i) ⋆
       CaFullArrayAt st (p + BitVec.ofNat 64 (144 * i) + 144#64) (xs.drop (i + 1)) ⋆ R))
      (m1.union m2) := by
    have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩; framecalc using h0
  exact caFullAt_to_caReads hm'

theorem caFullArrayAt_extract_mem {st : PoolState} {p : BitVec 64} {xs : List CaElemRef}
    {i : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length)
    (hm : (CaFullArrayAt st p xs ⋆ R) m) :
    ∃ mA : Mem 64, memSub mA m ∧
      CaFullAt st (p + BitVec.ofNat 64 (144 * i)) (xs[i]'hi) mA := by
  have hsplit : xs = xs.take i ++ (xs[i]'hi) :: xs.drop (i + 1) := by
    have h1 := List.take_append_drop i xs
    have h2 : xs.drop i = (xs[i]'hi) :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [← h2]; exact h1.symm
  have htk : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  rw [hsplit] at hm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [caFullArrayAt_append, htk] at h1
  simp only [CaFullArrayAt] at h1
  have hm' : (CaFullAt st (p + BitVec.ofNat 64 (144 * i)) (xs[i]'hi) ⋆
      (CaFullArrayAt st p (xs.take i) ⋆
       CaFullArrayAt st (p + BitVec.ofNat 64 (144 * i) + 144#64) (xs.drop (i + 1)) ⋆ R))
      (m1.union m2) := by
    have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩; framecalc using h0
  obtain ⟨mA, mRest, huA, hdA, hA, _⟩ := sep_iff.mp hm'
  exact ⟨mA, by rw [← huA]; exact memSub_union_left hdA, hA⟩

theorem caArgArrayAt_append {st : PoolState} {p : BitVec 64} {xs ys : List CaElemRef}
    {snaps : Nat → Mem 64} {idx : Nat} {m : Mem 64} :
    CaArgArrayAt st p (xs ++ ys) snaps idx m ↔
      (CaArgArrayAt st p xs snaps idx ⋆
       CaArgArrayAt st (p + BitVec.ofNat 64 (144 * xs.length)) ys snaps (idx + xs.length)) m := by
  induction xs generalizing p idx m with
  | nil => simp [CaArgArrayAt, emp_sep]
  | cons x xt ih =>
    simp only [List.cons_append, CaArgArrayAt, List.length_cons]
    have haddr : p + 144#64 + BitVec.ofNat 64 (144 * xt.length) =
        p + BitVec.ofNat 64 (144 * (xt.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : 144 + 144 * xt.length = 144 * (xt.length + 1) := by omega
      rw [← Nat.add_mod, this]
    have hidx : idx + 1 + xt.length = idx + (xt.length + 1) := by omega
    constructor
    · intro h
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h
      have h2' := ih.mp h2
      rw [haddr, hidx] at h2'
      have h0 : ((fun m0 => m0 = snaps idx ∧ CaFullAt st p x m0) ⋆
          (CaArgArrayAt st (p + 144#64) xt snaps (idx + 1) ⋆
           CaArgArrayAt st (p + BitVec.ofNat 64 (144 * (xt.length + 1))) ys snaps
             (idx + (xt.length + 1)))) (m1.union m2) :=
        sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2'⟩
      rw [← sep_assoc] at h0; exact h0
    · intro h
      rw [sep_assoc] at h
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h
      rw [← haddr, ← hidx] at h2
      exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ih.mpr h2⟩

theorem caArgArrayAt_extract_snap {st : PoolState} {p : BitVec 64} {xs : List CaElemRef}
    {snaps : Nat → Mem 64} {i : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length)
    (hm : (CaArgArrayAt st p xs snaps 0 ⋆ R) m) :
    memSub (snaps i) m ∧ CaFullAt st (p + BitVec.ofNat 64 (144 * i)) (xs[i]'hi) (snaps i) := by
  have hsplit : xs = xs.take i ++ (xs[i]'hi) :: xs.drop (i + 1) := by
    have h1 := List.take_append_drop i xs
    have h2 : xs.drop i = (xs[i]'hi) :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [← h2]; exact h1.symm
  have htk : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  rw [hsplit] at hm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [caArgArrayAt_append, htk, Nat.zero_add] at h1
  simp only [CaArgArrayAt] at h1
  have hm' : ((fun m0 => m0 = snaps i ∧ CaFullAt st (p + BitVec.ofNat 64 (144 * i)) (xs[i]'hi) m0) ⋆
      (CaArgArrayAt st p (xs.take i) snaps 0 ⋆
       CaArgArrayAt st (p + BitVec.ofNat 64 (144 * i) + 144#64) (xs.drop (i + 1)) snaps (i + 1) ⋆
       R)) (m1.union m2) := by
    have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩; framecalc using h0
  obtain ⟨mA, mRest, huA, hdA, ⟨rfl, hA⟩, _⟩ := sep_iff.mp hm'
  exact ⟨by rw [← huA]; exact memSub_union_left hdA, hA⟩

theorem caArgArrayAt_getElem_reads {st : PoolState} {p : BitVec 64} {xs : List CaElemRef}
    {snaps : Nat → Mem 64} {i : Nat} (hi : i < xs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaArgArrayAt st p xs snaps 0 ⋆ R) m) :
    CaReads st m (p + BitVec.ofNat 64 (144 * i)) (xs[i]'hi) := by
  obtain ⟨hsub, hA⟩ := caArgArrayAt_extract_snap hi hm
  exact CaReads.mono_mem hsub (caFullAt_to_caReads (R := emp) (by framecalc using hA))

theorem caReadable_to_caReads_full {L : CaCtxLayout} {ctxPtr xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {x : CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaReadPre L st cs xPtr x R) m) :
    CaReads st m xPtr x := by
  obtain ⟨mCtx, mR, rfl, hd, hCtx, ⟨hRead, _⟩⟩ := sep_iff.mp hm
  rcases hRead with hr | ⟨aidx, hlt, hp, ha⟩ |
    ⟨fi, aidx, Nx, Dx, P, hlt, ha, _hP, rfl, h0, h8, hq, hcan, hden, hnum⟩
  · exact CaReads.mono_mem memSub_union_right hr
  · have hmCtx : (CaCtxFullAt L ctxPtr st ar cs ⋆ emp) mCtx := by framecalc using hCtx
    obtain ⟨_, hu⟩ := caCtxFullAt_unpack hmCtx
    have harg := caArgArrayAt_getElem_reads (i := aidx) hlt
      (by framecalc using hu : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mCtx)
    have hxeq : cs.args[aidx]'hlt = x :=
      Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans ha)
    rw [hp, ← hxeq]
    exact CaReads.mono_mem (memSub_union_left hd) harg
  · have hmCtx : (CaCtxFullAt L ctxPtr st ar cs ⋆ emp) mCtx := by framecalc using hCtx
    obtain ⟨_, hu⟩ := caCtxFullAt_unpack hmCtx
    obtain ⟨hsubA, _⟩ := caArgArrayAt_extract_snap (i := aidx) hlt
      (by framecalc using hu : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mCtx)
    have hdAR : (cs.argSnap aidx).inter mR = ∅ := by
      rw [inter_eq]; ext k; simp only [getElem?_inter]
      by_cases hmR : k ∈ mR
      · have hna : (cs.argSnap aidx)[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hmA => by
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
            (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmA)
          have hc : mCtx[k]? = some v := hsubA k v hv
          exact (eq_empty_iff_forall_not_mem.mp hd k) (by
            rw [inter_eq, mem_inter_iff]
            exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hc]; rfl), hmR⟩)
        simp only [hmR, ↓reduceIte, hna, getElem?_empty]
      · simp only [hmR, ↓reduceIte, getElem?_empty]
    have hsubAR : memSub ((cs.argSnap aidx).union mR) (mCtx.union mR) := by
      intro k v hk; simp only [union_eq, getElem?_union] at hk ⊢
      cases hr : mR[k]? with
      | some w => rw [hr] at hk; exact hk
      | none => rw [hr] at hk; dsimp only [Option.or] at hk ⊢; exact hsubA k v hk
    have ha104 : xPtr + 64#64 + 40#64 = xPtr + 104#64 := by rw [BitVec.add_assoc]; rfl
    obtain ⟨qn, qd, hqn, hqd⟩ := hq
    exact ⟨loadVal_of_memSub memSub_union_right h0, loadVal_of_memSub memSub_union_right h8,
      ⟨qn, qd, loadVal_of_memSub memSub_union_right hqn, loadVal_of_memSub memSub_union_right hqd⟩,
      hcan, FmpzMpolyReads.mono_mem hsubAR (hnum hdAR),
      by rw [ha104]; exact FmpzMpolyReads.mono_mem memSub_union_right hden⟩

/-! ## 6b. `CaCtxFullAt` Field Loaders, Sub-Context Borrowers, & `ca_init` 18-Word Helper -/

theorem caCtxFullAt_load_poly {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) : loadVal m i64 ctxPtr = some L.polyPtr := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem caCtxFullAt_load_arb {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (ctxPtr + 8#64) = some L.arbPtr := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem caCtxFullAt_load_qctx {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (ctxPtr + 16#64) = some L.qctxPtr := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem caCtxFullAt_load_exts {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (ctxPtr + 24#64) = some L.extsPtr := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem caCtxFullAt_load_extLen {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (ctxPtr + 32#64) = some (BitVec.ofNat 64 cs.exts.length) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem caCtxFullAt_load_extCap {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (ctxPtr + 40#64) = some (BitVec.ofNat 64 L.extCap) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem caCtxFullAt_load_fields {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (ctxPtr + 48#64) = some L.fieldsPtr := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem caCtxFullAt_load_fieldLen {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (ctxPtr + 56#64) = some (BitVec.ofNat 64 cs.fields.length) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem caCtxFullAt_load_fieldCap {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (ctxPtr + 64#64) = some (BitVec.ofNat 64 L.fieldCap) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem caCtxFullAt_load_args {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (ctxPtr + 72#64) = some L.argsPtr := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem caCtxFullAt_load_argLen {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (ctxPtr + 80#64) = some (BitVec.ofNat 64 cs.args.length) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem caCtxFullAt_load_argCap {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (ctxPtr + 88#64) = some (BitVec.ofNat 64 L.argCap) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem caCtxFullAt_load_precLim {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (ctxPtr + 96#64) = some cs.precLim := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem caCtxFullAt_load_vietaLim {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (ctxPtr + 104#64) = some cs.vietaLim := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using hu)

theorem caCtxFullAt_load_pool {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 L.polyPtr = some L.poolPtr := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨_, _, _, hq⟩ := caQqbarCtxPtrs_unpack
    (by framecalc using hu :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr
        L.scrCap st ar ⋆ _) m)
  exact loadVal_cell64 (by framecalc using hq)

theorem caCtxFullAt_load_arena {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (L.polyPtr + 8#64) = some L.arenaPtr := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨_, _, _, hq⟩ := caQqbarCtxPtrs_unpack
    (by framecalc using hu :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr
        L.scrCap st ar ⋆ _) m)
  exact loadVal_cell64 (by framecalc using hq)

theorem caCtxFullAt_split_pool {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (BiPool.At L.poolPtr st ⋆ F st ⋆ R) m ∧
      (∀ (st1 st2 : PoolState) (m0 : Mem 64), st1.Extends st2 → F st1 m0 → F st2 m0) ∧
      ∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (BiPool.At L.poolPtr st' ⋆ F st' ⋆ R') m' → (CaCtxFullAt L ctxPtr st' ar cs ⋆ R') m' := by
  obtain ⟨hwf, _⟩ := caCtxFullAt_unpack hm
  obtain ⟨mCtx, mR, rfl, hdisjR, hCtx, hR⟩ := sep_iff.mp hm
  obtain ⟨_, hu0⟩ := hCtx
  obtain ⟨mQ, mT, rfl, hdisjQT, hQ, hT⟩ := sep_iff.mp
    (by framecalc using hu0 :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
        cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
        cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
        cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
        cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
        cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
        cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
        cell64 (ctxPtr + 72#64) L.argsPtr ⋆
        cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
        cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
        cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
        cell64 (ctxPtr + 112#64) cs.trigForm ⋆
        CaExtArrayAt st L.extsPtr cs.exts ⋆
        region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
          (224 * (L.extCap - cs.exts.length)) ⋆
        CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
        region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
          (96 * (L.fieldCap - cs.fields.length)) ⋆
        CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
        region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
          (144 * (L.argCap - cs.args.length)))) mCtx)
  obtain ⟨h1, h2, h3, hQm⟩ := hQ
  let F : PoolState → Mem 64 → Prop := fun s =>
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
    cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
    cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
    FlintArenaAt L.arenaPtr ar ⋆ region L.scrPtr L.scrCap ⋆
    cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
    cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
    cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
    cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
    cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
    cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
    cell64 (ctxPtr + 112#64) cs.trigForm ⋆
    CaExtArrayAt s L.extsPtr cs.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    CaFieldArrayAt s L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆
    CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length))
  refine ⟨F, ?_, ?_, fun st' R' m' hm' => ?_⟩
  · have hAll := sep_iff.mpr ⟨mQ.union mT, mR, rfl, hdisjR,
      sep_iff.mpr ⟨mQ, mT, rfl, hdisjQT, hQm, hT⟩, hR⟩
    dsimp only [F]; framecalc using hAll
  · intro s1 s2 m0 hExt hF0
    dsimp only [F] at hF0 ⊢
    have hE := sep_mono (P' := CaExtArrayAt s2 L.extsPtr cs.exts)
      (fun _ h => CaExtArrayAt.mono hExt h)
      (by framecalc using hF0 : (CaExtArrayAt s1 L.extsPtr cs.exts ⋆ _) m0)
    have hFi := sep_mono (P' := CaFieldArrayAt s2 L.fieldsPtr cs.fields)
      (fun _ h => CaFieldArrayAt.mono hExt h)
      (by framecalc using hE : (CaFieldArrayAt s1 L.fieldsPtr cs.fields ⋆ _) m0)
    have hA := sep_mono (P' := CaArgArrayAt s2 L.argsPtr cs.args cs.argSnap)
      (fun _ h => CaArgArrayAt.mono hExt h)
      (by framecalc using hFi : (CaArgArrayAt s1 L.argsPtr cs.args cs.argSnap ⋆ _) m0)
    framecalc using hA
  · dsimp only [F] at hm'
    have hq' := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap)
      h1 h2 h3 (by framecalc using hm' : (cell64 L.qctxPtr L.polyPtr ⋆
        cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆ cell64 L.polyPtr L.poolPtr ⋆
        cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ cell64 L.arbPtr L.poolPtr ⋆
        cell64 (L.arbPtr + 8#64) L.scrPtr ⋆ cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
        BiPool.At L.poolPtr st' ⋆ FlintArenaAt L.arenaPtr ar ⋆ region L.scrPtr L.scrCap ⋆ _) m')
    exact caCtxFullAt_pack hwf (by framecalc using hq')

theorem caCtxFullAt_split_poly {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ F st ⋆ R) m ∧
      (∀ (st1 st2 : PoolState) (m0 : Mem 64), st1.Extends st2 → F st1 m0 → F st2 m0) ∧
      ∀ (st' : PoolState) (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st' ar' ⋆ F st' ⋆ R') m' →
        (CaCtxFullAt L ctxPtr st' ar' cs ⋆ R') m' := by
  obtain ⟨hwf, _⟩ := caCtxFullAt_unpack hm
  obtain ⟨mCtx, mR, rfl, hdisjR, hCtx, hR⟩ := sep_iff.mp hm
  obtain ⟨_, hu0⟩ := hCtx
  obtain ⟨mQ, mT, rfl, hdisjQT, hQ, hT⟩ := sep_iff.mp
    (by framecalc using hu0 :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
        cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
        cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
        cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
        cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
        cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
        cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
        cell64 (ctxPtr + 72#64) L.argsPtr ⋆
        cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
        cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
        cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
        cell64 (ctxPtr + 112#64) cs.trigForm ⋆
        CaExtArrayAt st L.extsPtr cs.exts ⋆
        region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
          (224 * (L.extCap - cs.exts.length)) ⋆
        CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
        region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
          (96 * (L.fieldCap - cs.fields.length)) ⋆
        CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
        region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
          (144 * (L.argCap - cs.args.length)))) mCtx)
  obtain ⟨h1, h2, h3, hQm⟩ := hQ
  let F : PoolState → Mem 64 → Prop := fun s =>
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
    cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆ region L.scrPtr L.scrCap ⋆
    cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
    cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
    cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
    cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
    cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
    cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
    cell64 (ctxPtr + 112#64) cs.trigForm ⋆
    CaExtArrayAt s L.extsPtr cs.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    CaFieldArrayAt s L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆
    CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length))
  refine ⟨F, ?_, ?_, fun st' ar' R' m' hm' => ?_⟩
  · have hAll := sep_iff.mpr ⟨mQ.union mT, mR, rfl, hdisjR,
      sep_iff.mpr ⟨mQ, mT, rfl, hdisjQT, hQm, hT⟩, hR⟩
    unfold CaPolyCtxPtrs; dsimp only [F]; framecalc using hAll
  · intro s1 s2 m0 hExt hF0
    dsimp only [F] at hF0 ⊢
    have hE := sep_mono (P' := CaExtArrayAt s2 L.extsPtr cs.exts)
      (fun _ h => CaExtArrayAt.mono hExt h)
      (by framecalc using hF0 : (CaExtArrayAt s1 L.extsPtr cs.exts ⋆ _) m0)
    have hFi := sep_mono (P' := CaFieldArrayAt s2 L.fieldsPtr cs.fields)
      (fun _ h => CaFieldArrayAt.mono hExt h)
      (by framecalc using hE : (CaFieldArrayAt s1 L.fieldsPtr cs.fields ⋆ _) m0)
    have hA := sep_mono (P' := CaArgArrayAt s2 L.argsPtr cs.args cs.argSnap)
      (fun _ h => CaArgArrayAt.mono hExt h)
      (by framecalc using hFi : (CaArgArrayAt s1 L.argsPtr cs.args cs.argSnap ⋆ _) m0)
    framecalc using hA
  · unfold CaPolyCtxPtrs at hm'; dsimp only [F] at hm'
    have hq' := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap)
      h1 h2 h3 (by framecalc using hm' : (cell64 L.qctxPtr L.polyPtr ⋆
        cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆ cell64 L.polyPtr L.poolPtr ⋆
        cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ cell64 L.arbPtr L.poolPtr ⋆
        cell64 (L.arbPtr + 8#64) L.scrPtr ⋆ cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
        BiPool.At L.poolPtr st' ⋆ FlintArenaAt L.arenaPtr ar' ⋆ region L.scrPtr L.scrCap ⋆ _) m')
    exact caCtxFullAt_pack hwf (by framecalc using hq')

theorem caCtxFullAt_split_arb {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st ⋆ F st ⋆ R) m ∧
      (∀ (st1 st2 : PoolState) (m0 : Mem 64), st1.Extends st2 → F st1 m0 → F st2 m0) ∧
      ∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆ F st' ⋆ R') m' →
        (CaCtxFullAt L ctxPtr st' ar cs ⋆ R') m' := by
  obtain ⟨hwf, _⟩ := caCtxFullAt_unpack hm
  obtain ⟨mCtx, mR, rfl, hdisjR, hCtx, hR⟩ := sep_iff.mp hm
  obtain ⟨_, hu0⟩ := hCtx
  obtain ⟨mQ, mT, rfl, hdisjQT, hQ, hT⟩ := sep_iff.mp
    (by framecalc using hu0 :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
       (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
        cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
        cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
        cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
        cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
        cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
        cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
        cell64 (ctxPtr + 72#64) L.argsPtr ⋆
        cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
        cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
        cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
        cell64 (ctxPtr + 112#64) cs.trigForm ⋆
        CaExtArrayAt st L.extsPtr cs.exts ⋆
        region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
          (224 * (L.extCap - cs.exts.length)) ⋆
        CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
        region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
          (96 * (L.fieldCap - cs.fields.length)) ⋆
        CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
        region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
          (144 * (L.argCap - cs.args.length)))) mCtx)
  obtain ⟨h1, h2, h3, hQm⟩ := hQ
  let F : PoolState → Mem 64 → Prop := fun s =>
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
    FlintArenaAt L.arenaPtr ar ⋆
    cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
    cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
    cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
    cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
    cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
    cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
    cell64 (ctxPtr + 112#64) cs.trigForm ⋆
    CaExtArrayAt s L.extsPtr cs.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    CaFieldArrayAt s L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆
    CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length))
  refine ⟨F, ?_, ?_, fun st' R' m' hm' => ?_⟩
  · have hAll := sep_iff.mpr ⟨mQ.union mT, mR, rfl, hdisjR,
      sep_iff.mpr ⟨mQ, mT, rfl, hdisjQT, hQm, hT⟩, hR⟩
    have hArb : ((cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
        cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
        BiPool.At L.poolPtr st ⋆ region L.scrPtr L.scrCap) ⋆ (F st ⋆ R))
        ((mQ.union mT).union mR) := by dsimp only [F]; framecalc using hAll
    obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp hArb
    have h0 : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st ⋆ (F st ⋆ R))
        ((mQ.union mT).union mR) := sep_iff.mpr ⟨ma, mb, hu, hd, ⟨h1, h2, h3, hma⟩, hmb⟩
    framecalc using h0
  · intro s1 s2 m0 hExt hF0
    dsimp only [F] at hF0 ⊢
    have hE := sep_mono (P' := CaExtArrayAt s2 L.extsPtr cs.exts)
      (fun _ h => CaExtArrayAt.mono hExt h)
      (by framecalc using hF0 : (CaExtArrayAt s1 L.extsPtr cs.exts ⋆ _) m0)
    have hFi := sep_mono (P' := CaFieldArrayAt s2 L.fieldsPtr cs.fields)
      (fun _ h => CaFieldArrayAt.mono hExt h)
      (by framecalc using hE : (CaFieldArrayAt s1 L.fieldsPtr cs.fields ⋆ _) m0)
    have hA := sep_mono (P' := CaArgArrayAt s2 L.argsPtr cs.args cs.argSnap)
      (fun _ h => CaArgArrayAt.mono hExt h)
      (by framecalc using hFi : (CaArgArrayAt s1 L.argsPtr cs.args cs.argSnap ⋆ _) m0)
    framecalc using hA
  · obtain ⟨ma, mb, hu, hd, ⟨_, _, _, hma⟩, hmb⟩ := sep_iff.mp
      (by framecalc using hm' : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆
        (F st' ⋆ R')) m')
    have hAll := sep_iff.mpr ⟨ma, mb, hu, hd, hma, hmb⟩
    dsimp only [F] at hAll
    have hq' := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap)
      h1 h2 h3 (by framecalc using hAll : (cell64 L.qctxPtr L.polyPtr ⋆
        cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆ cell64 L.polyPtr L.poolPtr ⋆
        cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ cell64 L.arbPtr L.poolPtr ⋆
        cell64 (L.arbPtr + 8#64) L.scrPtr ⋆ cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
        BiPool.At L.poolPtr st' ⋆ FlintArenaAt L.arenaPtr ar ⋆ region L.scrPtr L.scrCap ⋆ _) m')
    exact caCtxFullAt_pack hwf (by framecalc using hq')

theorem region_to_array64C : ∀ (n : Nat) (p : BitVec 64), 8 * n ≤ 2 ^ 64 →
    ∀ {m : Mem 64}, region p (8 * n) m → ∃ ws : List (BitVec 64), ws.length = n ∧ array64 p ws m
  | 0, p, _, m, hm => ⟨[], rfl, by simpa [array64, region_zero] using hm⟩
  | n + 1, p, hfit, m, hm => by
    have hsum : 8 * (n + 1) = 8 + 8 * n := by omega
    rw [hsum, region_split (by omega)] at hm
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
    obtain ⟨w, hw⟩ := region8_to_cell64 h1
    obtain ⟨ws, hlen, hws⟩ := region_to_array64C n (p + 8#64) (by omega) h2
    exact ⟨w :: ws, by simp [hlen], sep_iff.mpr ⟨m1, m2, rfl, hd, hw, hws⟩⟩

end

/-! ## 7. `C0Stepper` / `C0Grind` / `MonoPool` Registrations for `CaFull` Heads -/

meta section

open Lean

private def isCaFullSpatialHead (n : Name) : Bool :=
  match n with
  | ``CaPolyCtxPtrs | ``CaArbCtxPtrs | ``CaQqbarCtxPtrs
  | ``CaHdrSlot | ``CaFullSlot | ``CaFullSlotsAt | ``CaInitAt | ``CaFullAt | ``CaFullArrayAt
  | ``CaArgArrayAt
  | ``CaExtFullAt | ``CaExtArrayAt | ``CaFieldFullAt | ``CaFieldArrayAt
  | ``CaCtxFullAt | ``CaCtxCoreAt | ``CaCtxSubPtrs | ``CaCtxBufsAt | ``CaPolyFullAt | ``CaPolyAnyAt
  | ``CaPolySlot
  | ``CaMatFullAt | ``CaMatFullSlot
  | ``CaUnaryPre | ``CaBinPre | ``CaReadPre | ``CaReadPairPre
  | ``CaDeps.QqbarQSepAt | ``CaDeps.QqbarQSepArrayAt
  | ``CaDeps.FmpzMpolyRawAt => true
  | _ => false

private def isCaFullHeavyHead (n : Name) : Bool :=
  isCaFullSpatialHead n ||
  match n with
  | ``CaCtxLayout | ``CaCtxLayout.Wf | ``CaCtxState | ``CaCtxState.Wf | ``CaCtxState.Extends
  | ``CaPoolStep | ``CaPolyStep | ``CaStep
  | ``CaElemWf | ``CaFieldCompatible | ``CaReads | ``CaReadable
  | ``BigRatReads | ``FmpqPolyReads | ``FmpzMpolyReads | ``FmpzMpolyQReads | ``AcbReads
  | ``memSub => true
  | _ => false

initialize FC.registerProtectedSpatialHead isCaFullSpatialHead
initialize LeanQbe.T.C0Grind.registerHeavyHead isCaFullHeavyHead

initialize FC.Ext.registerMonoExtRel {
  relName := ``CaCtxState.Extends
  reflThm := ``CaCtxState.Extends.refl
  transThm := ``CaCtxState.Extends.trans
}

end

end LeanQbe.T.Examples.Flint.Proofs
