/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_analyze_clause
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ana
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0StepTactics

/-!
# FrameCalc WP Proof of `kitten_analyze_clause` (`Proofs.Kitten.kitten_analyze_clause`)

Proves `Func.wp Γ kitten_analyze_clause_body` against `kittenAnalyzeClauseSpec` under
`framecalc.check true` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

@[reducible] private def K1AnaMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                    (kittenAnaRest E kPtr ks ⋆ R)))))))))

@[reducible] private def k1AnaMemState (ks0 st : KittenState) : KittenState :=
  { st with nana := ks0.nana, nkl := ks0.nkl, openCnt := ks0.openCnt, hdrTail := ks0.hdrTail }

private theorem k1a_pull1 {A0 A1 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ R)) = (A1 ⋆ (A0 ⋆ R)) := by
  rw [← sep_assoc, sep_comm A0 A1, sep_assoc]

private theorem k1a_pull2 {A0 A1 A2 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ R))) = (A2 ⋆ (A0 ⋆ (A1 ⋆ R))) := by
  rw [k1a_pull1 (A0 := A1), k1a_pull1]

private theorem k1a_pull3 {A0 A1 A2 A3 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R)))) = (A3 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ R)))) := by
  rw [k1a_pull2 (A0 := A1), k1a_pull1]

private theorem k1a_pull4 {A0 A1 A2 A3 A4 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R))))) = (A4 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ R))))) := by
  rw [k1a_pull2 (A0 := A2), k1a_pull2]

private theorem k1a_pull5 {A0 A1 A2 A3 A4 A5 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ R)))))) =
      (A5 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R)))))) := by
  rw [k1a_pull4 (A0 := A1), k1a_pull1]

private theorem k1a_pull6 {A0 A1 A2 A3 A4 A5 A6 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ R))))))) =
      (A6 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ R))))))) := by
  rw [k1a_pull5 (A0 := A1), k1a_pull1]

private theorem k1a_pull7 {A0 A1 A2 A3 A4 A5 A6 A7 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R)))))))) =
      (A7 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ R)))))))) := by
  rw [k1a_pull6 (A0 := A1), k1a_pull1]

private theorem k1a_pull8 {A0 A1 A2 A3 A4 A5 A6 A7 A8 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ R))))))))) =
      (A8 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R))))))))) := by
  rw [k1a_pull4 (A0 := A4), k1a_pull4]

private theorem k1_ana_hdr_set4 (ks st : KittenState)
    (ht_len : ks.hdrTail.length = 7)
    (ht_eq : st.hdrTail = ks.hdrTail.set 3 (st.hdrTail[3]?.getD 0#32)) :
    ((((kittenHdrWords (k1AnaMemState ks st)).set 28 (st.hdrTail[3]?.getD 0#32)).set
      17 st.nana).set 16 st.nkl).set 20 st.openCnt = kittenHdrWords st := by
  have hht : ∃ h0 h1 h2 h3 h4 h5 h6, ks.hdrTail = [h0, h1, h2, h3, h4, h5, h6] := by
    rcases h : ks.hdrTail with
      _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _⟩⟩⟩⟩⟩⟩⟩ <;> simp_all
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hht⟩ := hht
  generalize hx : st.hdrTail[3]?.getD 0#32 = x at ht_eq ⊢
  cases st; simp only at ht_eq
  simp only [kittenHdrWords, hht, ht_eq, List.cons_append, List.nil_append, List.set]

private theorem k1_ana_mem_set {E : KittenSub} {kPtr : BitVec 64} {ks0 st : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64} (fl' an' : List (BitVec 32)) (na' : BitVec 32)
    (hm : (array (t := i32) kPtr (kittenHdrWords (k1AnaMemState ks0 st)) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) st.lvlArr ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) st.rsn ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) fl' ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) an' ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) st.kl ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) st.clOff ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) st.clSz ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) st.arena ⋆
                      (kittenAnaRest E kPtr (k1AnaMemState ks0 st) ⋆ R)))))))))) m) :
    K1AnaMem E kPtr (k1AnaMemState ks0 { st with flags := fl', ana := an', nana := na' }) R m :=
  hm

private theorem k1_ana_mem_set_vlvl0 {E : KittenSub} {kPtr : BitVec 64} {ks0 st : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64} (fl' an' kl' ar' : List (BitVec 32))
    (ht' : List (BitVec 32)) (na' nk' : BitVec 32)
    (hm : (array (t := i32) kPtr (kittenHdrWords (k1AnaMemState ks0 st)) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) st.lvlArr ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) st.rsn ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) fl' ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) an' ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) kl' ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) st.clOff ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) st.clSz ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar' ⋆
                      (kittenAnaRest E kPtr (k1AnaMemState ks0 st) ⋆ R)))))))))) m) :
    K1AnaMem E kPtr (k1AnaMemState ks0 { st with
      flags := fl', ana := an', nana := na', kl := kl', nkl := nk',
      arena := ar', hdrTail := ht' }) R m :=
  hm

private theorem k1_ana_ptr_cloff (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 +
        (E.mv32 >>> (1 : Nat)) + (E.mc32 <<< (2 : Nat))) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) := by
  have := kittenSub_effV_bounds hE; have := kittenSub_maxCl_bounds hE
  have := kittenSub_mv32_toNat hE; have := kittenSub_mc32_toNat hE
  unfold KittenSub.oClOff KittenSub.oWLink; grind

private theorem k1_ana_sk_noop {E : KittenSub} {skip l : BitVec 32} {st : KittenState}
    (h1 : l >>> 1 = skip ∨ (st.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) ≠ 0#32) :
    k1AnaLit E skip st l = st := by
  unfold k1AnaLit; dsimp only
  rcases h1 with h | h
  · rw [k1a_ite_t h]
  · by_cases hs : l >>> 1 = skip
    · rw [k1a_ite_t hs]
    · rw [k1a_ite_f hs, k1a_ite_f h]

private theorem k1_anaPrologue_shapes {E : KittenSub} {ks : KittenState} {cid : BitVec 32}
    (hsh : ks.ShapesOk E) : (k1AnaPrologue E ks cid).ShapesOk E := by
  unfold k1AnaPrologue; dsimp only
  split
  · exact { hsh with
      arena_len := by simp [hsh.arena_len], hdrTail_len := by simp [hsh.hdrTail_len] }
  · exact hsh

private theorem k1_anaPrologue_hdrTail {E : KittenSub} {ks : KittenState} {cid : BitVec 32}
    (ht_len : ks.hdrTail.length = 7) :
    (k1AnaPrologue E ks cid).hdrTail =
      ks.hdrTail.set 3 ((k1AnaPrologue E ks cid).hdrTail[3]?.getD 0#32) := by
  unfold k1AnaPrologue; dsimp only
  split
  · rw [List.getElem?_set_self (by omega), Option.getD_some]
  · simp [List.getElem?_eq_getElem (by omega : 3 < ks.hdrTail.length)]

private theorem k1_anaLit_shapes {E : KittenSub} {skip : BitVec 32} {ks : KittenState}
    {l : BitVec 32} (hsh : ks.ShapesOk E) :
    (k1AnaLit E skip ks l).ShapesOk E := by
  unfold k1AnaLit; dsimp only
  by_cases hs : l >>> 1 = skip
  · rw [k1a_ite_t hs]; exact hsh
  rw [k1a_ite_f hs]
  by_cases hf : (ks.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32
  · rw [k1a_ite_t hf]
    let fl' := ks.flags.set (l >>> 1).toNat (ks.flags[(l >>> 1).toNat]?.getD 0#32 ||| 2#32)
    let ks1 : KittenState := { ks with flags := fl' }
    have hsh1 : ks1.ShapesOk E :=
      { hsh with flags_len := by rw [List.length_set]; exact hsh.flags_len }
    let ks2 : KittenState := if ks1.nana.toNat < E.effV then
        { ks1 with ana := ks1.ana.set ks1.nana.toNat (l >>> 1), nana := ks1.nana + 1#32 }
      else ks1
    have hsh2 : ks2.ShapesOk E := by
      dsimp only [ks2]; by_cases hn : ks1.nana.toNat < E.effV
      · rw [k1a_ite_t hn]; exact { hsh1 with ana_len := by simp [hsh1.ana_len] }
      · rw [k1a_ite_f hn]; exact hsh1
    change (if ks.lvlArr[(l >>> 1).toNat]?.getD 0#32 = ks.lvl then
        { ks2 with openCnt := ks2.openCnt + 1#32 }
      else
        let ks3 : KittenState := if ks2.nkl.toNat < E.effV then
            { ks2 with kl := ks2.kl.set ks2.nkl.toNat l, nkl := ks2.nkl + 1#32 }
          else ks2
        if ks.lvlArr[(l >>> 1).toNat]?.getD 0#32 = 0#32 then
          let r0 := ks3.rsn[(l >>> 1).toNat]?.getD 0#32
          let na := ks3.hdrTail[3]?.getD 0#32
          if r0 ≠ 0xFFFFFFFF#32 ∧ ks3.alen.toNat + na.toNat < E.acap then
            { ks3 with
              arena := ks3.arena.set (ks3.alen.toNat + na.toNat) r0
              hdrTail := ks3.hdrTail.set 3 (na + 1#32) }
          else ks3
        else ks3).ShapesOk E
    by_cases htop : ks.lvlArr[(l >>> 1).toNat]?.getD 0#32 = ks.lvl
    · rw [k1a_ite_t htop]; exact { hsh2 with }
    · rw [k1a_ite_f htop]; dsimp only
      let ks3 : KittenState := if ks2.nkl.toNat < E.effV then
          { ks2 with kl := ks2.kl.set ks2.nkl.toNat l, nkl := ks2.nkl + 1#32 }
        else ks2
      have hsh3 : ks3.ShapesOk E := by
        dsimp only [ks3]; by_cases hk : ks2.nkl.toNat < E.effV
        · rw [k1a_ite_t hk]; exact { hsh2 with kl_len := by simp [hsh2.kl_len] }
        · rw [k1a_ite_f hk]; exact hsh2
      by_cases hz : ks.lvlArr[(l >>> 1).toNat]?.getD 0#32 = 0#32
      · rw [k1a_ite_t hz]
        by_cases ha : ks3.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
            ks3.alen.toNat + (ks3.hdrTail[3]?.getD 0#32).toNat < E.acap
        · rw [k1a_ite_t ha]
          exact { hsh3 with
            arena_len := by rw [List.length_set]; exact hsh3.arena_len
            hdrTail_len := by rw [List.length_set]; exact hsh3.hdrTail_len }
        · rw [k1a_ite_f ha]; exact hsh3
      · rw [k1a_ite_f hz]; exact hsh3
  · rw [k1a_ite_f hf]; exact hsh

private theorem k1_anaPrefix_shapes {E : KittenSub} {skip : BitVec 32} {ks0 : KittenState}
    {off : Nat} (hsh : ks0.ShapesOk E) :
    ∀ n, (k1AnaPrefix E skip ks0 off n).ShapesOk E
  | 0 => hsh
  | n + 1 => k1_anaLit_shapes (k1_anaPrefix_shapes hsh n)

private theorem k1_anaLit_hdrTail {E : KittenSub} {skip : BitVec 32} {ks0 st : KittenState}
    {l : BitVec 32} (ht_len : ks0.hdrTail.length = 7)
    (ht_eq : st.hdrTail = ks0.hdrTail.set 3 (st.hdrTail[3]?.getD 0#32)) :
    (k1AnaLit E skip st l).hdrTail =
      ks0.hdrTail.set 3 ((k1AnaLit E skip st l).hdrTail[3]?.getD 0#32) := by
  unfold k1AnaLit; dsimp only
  by_cases hs : l >>> 1 = skip
  · rw [k1a_ite_t hs]; exact ht_eq
  rw [k1a_ite_f hs]
  by_cases hf : (st.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32
  · rw [k1a_ite_t hf]
    let fl' := st.flags.set (l >>> 1).toNat (st.flags[(l >>> 1).toNat]?.getD 0#32 ||| 2#32)
    let ks1 : KittenState := { st with flags := fl' }
    let ks2 : KittenState := if ks1.nana.toNat < E.effV then
        { ks1 with ana := ks1.ana.set ks1.nana.toNat (l >>> 1), nana := ks1.nana + 1#32 }
      else ks1
    have hks2_ht : ks2.hdrTail = st.hdrTail := by
      dsimp only [ks2, ks1]; by_cases hn : st.nana.toNat < E.effV <;> simp [hn]
    let ks3 : KittenState := if ks2.nkl.toNat < E.effV then
        { ks2 with kl := ks2.kl.set ks2.nkl.toNat l, nkl := ks2.nkl + 1#32 }
      else ks2
    have hks3_ht : ks3.hdrTail = st.hdrTail := by
      dsimp only [ks3]; by_cases hk : ks2.nkl.toNat < E.effV <;> simp [hk, hks2_ht]
    by_cases htop : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = st.lvl
    · rw [k1a_ite_t htop]; dsimp only; rw [hks2_ht]; exact ht_eq
    · rw [k1a_ite_f htop]
      by_cases hz : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = 0#32
      · rw [k1a_ite_t hz]
        by_cases ha : ks3.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
            ks3.alen.toNat + (ks3.hdrTail[3]?.getD 0#32).toNat < E.acap
        · rw [k1a_ite_t ha]; dsimp only
          have hset3 : (ks3.hdrTail.set 3 ((ks3.hdrTail[3]?.getD 0#32) + 1#32)) =
              ks0.hdrTail.set 3 ((ks3.hdrTail[3]?.getD 0#32) + 1#32) := by
            rw [hks3_ht, ht_eq]
            apply List.ext_getElem (by simp)
            intro j hj _
            by_cases h3 : j = 3 <;> simp [h3]
          rw [hset3, List.getElem?_set_self (by rw [ht_len]; omega), Option.getD_some]
        · rw [k1a_ite_f ha, hks3_ht]; exact ht_eq
      · rw [k1a_ite_f hz, hks3_ht]; exact ht_eq
  · rw [k1a_ite_f hf]; exact ht_eq

private theorem k1_anaPrefix_hdrTail {E : KittenSub} {skip : BitVec 32} {ks0 st0 : KittenState}
    {off : Nat} (ht_len : ks0.hdrTail.length = 7)
    (ht0 : st0.hdrTail = ks0.hdrTail.set 3 (st0.hdrTail[3]?.getD 0#32)) :
    ∀ n, (k1AnaPrefix E skip st0 off n).hdrTail =
      ks0.hdrTail.set 3 ((k1AnaPrefix E skip st0 off n).hdrTail[3]?.getD 0#32)
  | 0 => ht0
  | n + 1 => k1_anaLit_hdrTail ht_len (k1_anaPrefix_hdrTail ht_len ht0 n)

private theorem k1_ana_mem_cast {E : KittenSub} {kPtr : BitVec 64} {ks0 st1 st2 : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (heq : k1AnaMemState ks0 st1 = k1AnaMemState ks0 st2)
    (hm : K1AnaMem E kPtr (k1AnaMemState ks0 st1) R m) :
    K1AnaMem E kPtr (k1AnaMemState ks0 st2) R m := by
  rwa [← heq]

private theorem k1_ana_mem_fl_set {a : BitVec 64} {xs1 : List (BitVec 32)}
    {Rest : Mem 64 → Prop} {m : Mem 64} (hm : (array (t := i32) a xs1 ⋆ Rest) m)
    (xs2 : List (BitVec 32)) (h : xs1 = xs2) : (array (t := i32) a xs2 ⋆ Rest) m :=
  h ▸ hm

private def k1aHideMem (P : Prop) : Prop := P

private theorem k1_ana_mark {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks0 st : KittenState} {skip_v l vlvl klvl vLit : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (Jf : Cont [i32, i32, i32])
    (flArr : List (BitVec 32))
    (hE : E.Valid)
    (hmv : E.mv32.toNat = E.effV)
    (hsh_st : st.ShapesOk E)
    (hsk_ne : l >>> 1 ≠ skip_v)
    (hv_nz : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 ≠ 0#32)
    (hfl0 : (st.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32)
    (hvlvl : vlvl = st.lvlArr[(l >>> 1).toNat]?.getD 0#32)
    (hklvl : klvl = st.lvl)
    (hvLit : vLit = l >>> 1)
    (hflArr : flArr = st.flags.set (l >>> 1).toNat
      (st.flags[(l >>> 1).toNat]?.getD 0#32 ||| 2#32))
    (hm : K1AnaMem E kPtr (k1AnaMemState ks0 { st with flags := flArr }) R m)
    (hJf : ∀ s m', s = k1AnaLit E skip_v st l ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m' →
      Jf (s.nana, s.nkl, s.openCnt, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun _Js_1 => Blocks.cons (fun p =>
          Expr.group (sig := [[i32, i32]])
            (fun _Js_2 => Blocks.cons (fun p_69 =>
              Expr.jump Jf (Arg.var p.fst, Arg.var p_69.fst, Arg.var p_69.snd.fst, ()))
              Blocks.nil)
            fun Js =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                args := (Arg.var vlvl, Arg.var klvl, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var st.openCnt, Arg.imm 1, ()) } fun p =>
                Expr.jump Js.fst (Arg.var st.nkl, Arg.var p.fst, ()))
              (Expr.group (sig := [[i32]])
                (fun _Js_2 => Blocks.cons (fun p =>
                  Expr.jump Js.fst (Arg.var p.fst, Arg.var st.openCnt, ())) Blocks.nil)
                fun Js =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                    args := (Arg.var st.nkl, Arg.var E.mv32, ()) } fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var st.nkl, ()) }
                    fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)),
                          Arg.var p.fst, ()) } fun p =>
                    Expr.store (Arg.var (t := i32) l) (Arg.var p.fst)
                      (Expr.let_
                        { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var st.nkl, Arg.imm 1, ()) } fun p =>
                        Expr.jump Js.fst (Arg.var p.fst, ())))
                  (Expr.jump Js.fst (Arg.var st.nkl, ()))))
          Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
            args := (Arg.var st.nana, Arg.var E.mv32, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_
            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var st.nana, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAna)), Arg.var p.fst, ()) }
              fun p =>
            Expr.store (Arg.var (t := i32) vLit) (Arg.var p.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var st.nana, Arg.imm 1, ()) } fun p =>
                Expr.jump Js.fst (Arg.var p.fst, ())))
          (Expr.jump Js.fst (Arg.var st.nana, ())))
      m := by
  let st1 : KittenState := { st with flags := flArr }
  let st2 : KittenState :=
    if st1.nana.toNat < E.effV then
      { st1 with ana := st1.ana.set st1.nana.toNat (l >>> 1), nana := st1.nana + 1#32 }
    else st1
  have hkana_st2 :
      k1AnaLit E skip_v st l =
        if st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = st.lvl then
          { st2 with openCnt := st2.openCnt + 1#32 }
        else if st2.nkl.toNat < E.effV then
          { st2 with kl := st2.kl.set st2.nkl.toNat l, nkl := st2.nkl + 1#32 }
        else st2 := by
    unfold k1AnaLit; dsimp only [st2, st1]
    rw [k1a_ite_f hsk_ne, k1a_ite_t hfl0, ← hflArr]
    by_cases hna : st.nana.toNat < E.effV
    · have hc1 : ({ st with flags := flArr }.nana.toNat < E.effV) := hna
      by_cases htop : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = st.lvl
      · simp only [hc1, htop, ↓reduceIte]
      · simp only [hc1, htop, hv_nz, ↓reduceIte]
    · have hc1 : ¬ ({ st with flags := flArr }.nana.toNat < E.effV) := hna
      by_cases htop : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = st.lvl
      · simp only [hc1, htop, ↓reduceIte]
      · simp only [hc1, htop, hv_nz, ↓reduceIte]
  have hst2_nkl : st2.nkl = st.nkl := by
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp [h]
  have hst2_opn : st2.openCnt = st.openCnt := by
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp [h]
  dsimp only [K1AnaMem] at hm
  refine wp_join_state (ts := [i32]) (α := KittenState) (fun s => (s.nana, ()))
    (fun s m3 => s = st2 ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m3) ?_ ?_
  · rintro Jna _ m3 ⟨rfl, hm3⟩
    rw [Blocks.get_here]
    refine wp_join_state (ts := [i32, i32]) (α := KittenState)
      (fun s => (s.nkl, s.openCnt, ()))
      (fun s m4 => s = k1AnaLit E skip_v st l ∧
        K1AnaMem E kPtr (k1AnaMemState ks0 s) R m4) ?_ ?_
    · rintro Jvl _ m4 ⟨rfl, hm4⟩
      rw [Blocks.get_here]
      have hst2_na : st2.nana = (k1AnaLit E skip_v st l).nana := by
        rw [hkana_st2]
        split
        · rfl
        · split <;> rfl
      rw [hst2_na]
      exact hJf _ _ ⟨rfl, hm4⟩
    · intro Jvl hJvl
      sym =>
        fsteps_nogrp
        · ftactic =>
            have htop : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = st.lvl := by
              have hc : vlvl = klvl := by assumption
              rwa [hvlvl, hklvl] at hc
            let st3 : KittenState := { st2 with openCnt := st2.openCnt + 1#32 }
            have heq_k : st3 = k1AnaLit E skip_v st l := by
              dsimp only [st3]; rw [hkana_st2, k1a_ite_t htop]
            rw [← hst2_nkl, ← hst2_opn]
            exact hJvl st3 m3 ⟨heq_k, hm3⟩
        · ftactic =>
            have hntop : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 ≠ st.lvl := by
              have hc : vlvl ≠ klvl := by assumption
              rwa [hvlvl, hklvl] at hc
            refine wp_join_state (ts := [i32]) (α := KittenState)
              (fun s => (s.nkl, ()))
              (fun s m4 => s = k1AnaLit E skip_v st l ∧
                K1AnaMem E kPtr (k1AnaMemState ks0 s) R m4) ?_ ?_
            · rintro Jnkl _ m4 ⟨rfl, hm4⟩
              rw [Blocks.get_here]
              have hop : (k1AnaLit E skip_v st l).openCnt = st.openCnt := by
                rw [hkana_st2, k1a_ite_f hntop]
                by_cases hkn : st2.nkl.toNat < E.effV
                · rw [k1a_ite_t hkn]; exact hst2_opn
                · rw [k1a_ite_f hkn]; exact hst2_opn
              rw [← hop]
              exact hJvl _ m4 ⟨rfl, hm4⟩
            · intro Jnkl hJnkl_raw
              have hJnkl : Unit → ∀ s m',
                  s = k1AnaLit E skip_v st l ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m' →
                  Jnkl (s.nkl, ()) m' := fun _ => hJnkl_raw
              clear hJnkl_raw
              c0_let_simp
              refine wp_jnz_of (fun hc_lt => ?_) (fun hc_ge => ?_)
              · try simp only [Arg.val_var] at hc_lt
                c0_cond hc_lt
                have hnk_mv : st2.nkl.toNat < E.effV := by
                  have hc : st.nkl.toNat < E.mv32.toNat := by assumption
                  rw [hmv] at hc; rw [hst2_nkl]; exact hc
                have hnk_len : st.nkl.toNat < (k1AnaMemState ks0 st2).kl.length := by
                  dsimp only [k1AnaMemState]
                  have hkl_l : st2.kl.length = E.effV := by
                    dsimp only [st2, st1]
                    by_cases hn : st.nana.toNat < E.effV <;> simp [hn, hsh_st.kl_len]
                  rw [hkl_l, ← hst2_nkl]; exact hnk_mv
                c0_let_simp
                have h4b : i32.bytes = 4 := rfl
                have hptr_kl :
                    (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oKl) +
                      BitVec.setWidth 64 st.nkl * 4#64)).val =
                    (kPtr + BitVec.ofNat 64 (4 * E.oKl)) +
                      BitVec.ofNat 64 (i32.bytes * st.nkl.toNat) := by
                  simp only [Arg.val, h4b]; congr 1; apply BitVec.eq_of_toNat_eq
                  have hle_kl : st.nkl.toNat < E.effV := hst2_nkl ▸ hnk_mv
                  have := kittenSub_effV_bounds hE; unfold Ref.dimacsBound at this
                  simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                  omega
                dsimp only [K1AnaMem] at hm3
                rw [k1a_pull5] at hm3
                refine wp_store_array (by decide) hptr_kl hnk_len hm3 fun mKl hmKl => ?_
                rw [← k1a_pull5] at hmKl
                c0_let_simp
                let st3 : KittenState :=
                  { st2 with kl := st2.kl.set st2.nkl.toNat l, nkl := st2.nkl + 1#32 }
                have heq_k : st3 = k1AnaLit E skip_v st l := by
                  dsimp only [st3]; rw [hkana_st2, k1a_ite_f hntop, k1a_ite_t hnk_mv]
                have hmKl' : K1AnaMem E kPtr (k1AnaMemState ks0 st3) R mKl := by
                  dsimp only [st3, K1AnaMem]; rwa [hst2_nkl]
                change Jnkl (st.nkl + 1#32, ()) mKl
                rw [← hst2_nkl]
                exact hJnkl () st3 mKl ⟨heq_k, hmKl'⟩
              · try simp only [Arg.val_var] at hc_ge
                c0_cond hc_ge
                have hnk_ge : ¬ st2.nkl.toNat < E.effV := by
                  have hc : ¬ st.nkl.toNat < E.mv32.toNat := by assumption
                  rw [hmv] at hc; rw [hst2_nkl]; exact hc
                change Jnkl (st.nkl, ()) m3
                rw [← hst2_nkl]
                exact hJnkl () st2 m3
                  ⟨Eq.symm (by rw [hkana_st2, k1a_ite_f hntop, k1a_ite_f hnk_ge]), hm3⟩
  · intro Jna hJna_raw
    have hJna : Unit → ∀ s m',
        s = st2 ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m' → Jna (s.nana, ()) m' :=
      fun _ => hJna_raw
    clear hJna_raw
    c0_let_simp
    refine wp_jnz_of (fun hc_lt => ?_) (fun hc_ge => ?_)
    · try simp only [Arg.val_var] at hc_lt
      c0_cond hc_lt
      have hna_mv : st.nana.toNat < E.effV := by
        have hc : st.nana.toNat < E.mv32.toNat := by assumption
        rwa [hmv] at hc
      have hna_len : st.nana.toNat < (k1AnaMemState ks0 st1).ana.length := by
        dsimp only [k1AnaMemState, st1]; rw [hsh_st.ana_len]; exact hna_mv
      c0_let_simp
      have h4b : i32.bytes = 4 := rfl
      have hptr_ana :
          (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oAna) +
            BitVec.setWidth 64 st.nana * 4#64)).val =
          (kPtr + BitVec.ofNat 64 (4 * E.oAna)) +
            BitVec.ofNat 64 (i32.bytes * st.nana.toNat) := by
        simp only [Arg.val, h4b]; congr 1; apply BitVec.eq_of_toNat_eq
        have := E.mv32.isLt; have : E.effV < 2 ^ 32 := by rw [← hmv]; exact this
        simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [k1a_pull4] at hm
      refine wp_store_array (by decide) hptr_ana hna_len hm fun mNa hmNa => ?_
      rw [← k1a_pull4] at hmNa
      c0_let_simp
      let st2t : KittenState :=
        { st1 with ana := st1.ana.set st1.nana.toNat (l >>> 1), nana := st1.nana + 1#32 }
      have hst2_eq : st2 = st2t := by
        dsimp only [st2, st2t]; exact k1a_ite_t (by dsimp only [st1]; exact hna_mv)
      have hna_eq : st2.nana = st.nana + 1#32 := by rw [hst2_eq]
      change Jna (st.nana + 1#32, ()) mNa
      rw [← hna_eq]
      have hmNa' : K1AnaMem E kPtr (k1AnaMemState ks0 st2t) R mNa := by
        dsimp only [st2t]; rw [hvLit] at hmNa
        exact k1_ana_mem_set (st := st1) flArr (st1.ana.set st1.nana.toNat (l >>> 1))
          (st1.nana + 1#32) hmNa
      exact hJna () st2 mNa ⟨rfl, by rw [hst2_eq]; exact hmNa'⟩
    · try simp only [Arg.val_var] at hc_ge
      c0_cond hc_ge
      have hna_ge : ¬ st.nana.toNat < E.effV := by
        have hc : ¬ st.nana.toNat < E.mv32.toNat := by assumption
        rwa [hmv] at hc
      have hst2_eq : st2 = st1 := by
        dsimp only [st2]; exact k1a_ite_f (by dsimp only [st1]; exact hna_ge)
      change Jna (st.nana, ()) m
      rw [show st.nana = st2.nana from by rw [hst2_eq]]
      exact hJna () st2 m ⟨rfl, by rw [hst2_eq]; exact hm⟩

private theorem k1_ana_mark_vlvl0 {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks0 st : KittenState}
    {skip_v l vLit nant : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (Jf : Cont [i32, i32, i32]) (flArr : List (BitVec 32))
    (hE : E.Valid)
    (hac : E.acap < Ref.dimacsBound)
    (hmv : E.mv32.toNat = E.effV)
    (hsh_st : st.ShapesOk E)
    (hsk_ne : l >>> 1 ≠ skip_v)
    (hv_z : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = 0#32)
    (hlvl_nz : st.lvl ≠ 0#32)
    (hfl0 : (st.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32)
    (hv_mv : (l >>> 1).toNat < E.effV)
    (hvLit : vLit = l >>> 1)
    (hnant : nant = st.hdrTail[3]?.getD 0#32)
    (hacap_st : st.acap = BitVec.ofNat 32 E.acap)
    (hal_na : st.alen.toNat + nant.toNat ≤ E.acap)
    (hflArr : flArr = st.flags.set (l >>> 1).toNat
      (st.flags[(l >>> 1).toNat]?.getD 0#32 ||| 2#32))
    (hm : K1AnaMem E kPtr (k1AnaMemState ks0 { st with flags := flArr }) R m)
    (hJf : ∀ s m', s = k1AnaLit E skip_v st l ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m' →
      Jf (s.nana, s.nkl, s.hdrTail[3]?.getD 0#32, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]])
        (fun _Js_1 => Blocks.cons (fun p =>
          Expr.group (sig := [[i32]])
            (fun _Js_2 => Blocks.cons (fun p_88 =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var vLit, ()) }
                fun p_89 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_89.fst, Arg.imm 4, ()) } fun p_90 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oRsn)), Arg.var p_90.fst, ()) }
                fun p_91 =>
              Expr.load i32 (Arg.var p_91.fst) fun ld =>
              Expr.group (sig := [[i32]])
                (fun _Js_3 => Blocks.cons (fun p_92 =>
                  Expr.jump Jf (Arg.var p.fst, Arg.var p_88.fst, Arg.var p_92.fst, ())) Blocks.nil)
                fun Js =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                    args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var st.alen, Arg.var nant, ()) } fun p =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                        args := (Arg.var p.fst, Arg.var st.acap, ()) } fun p =>
                    Expr.jnz (Arg.var p.fst)
                      (Expr.let_
                        { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var st.alen, Arg.var nant, ()) } fun p =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) }
                          fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)),
                              Arg.var p.fst, ()) } fun p =>
                        Expr.store (Arg.var ld) (Arg.var p.fst)
                          (Expr.let_
                            { sig := [i32, i32], code := OpCode.add i32,
                              args := (Arg.var nant, Arg.imm 1, ()) } fun p =>
                            Expr.jump Js.fst (Arg.var p.fst, ())))
                      (Expr.jump Js.fst (Arg.var nant, ())))
                  (Expr.jump Js.fst (Arg.var nant, ())))
              Blocks.nil)
            fun Js =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                args := (Arg.var st.nkl, Arg.var E.mv32, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var st.nkl, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)),
                      Arg.var p.fst, ()) } fun p =>
                Expr.store (Arg.var (t := i32) l) (Arg.var p.fst)
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var st.nkl, Arg.imm 1, ()) } fun p =>
                    Expr.jump Js.fst (Arg.var p.fst, ())))
              (Expr.jump Js.fst (Arg.var st.nkl, ())))
          Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
            args := (Arg.var st.nana, Arg.var E.mv32, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_
            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var st.nana, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAna)),
                  Arg.var p.fst, ()) } fun p =>
            Expr.store (Arg.var (t := i32) vLit) (Arg.var p.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var st.nana, Arg.imm 1, ()) } fun p =>
                Expr.jump Js.fst (Arg.var p.fst, ())))
          (Expr.jump Js.fst (Arg.var st.nana, ())))
      m := by
  let st1 : KittenState := { st with flags := flArr }
  let st2 : KittenState :=
    if st1.nana.toNat < E.effV then
      { st1 with ana := st1.ana.set st1.nana.toNat (l >>> 1), nana := st1.nana + 1#32 }
    else st1
  let st3 : KittenState :=
    if st2.nkl.toNat < E.effV then
      { st2 with kl := st2.kl.set st2.nkl.toNat l, nkl := st2.nkl + 1#32 }
    else st2
  have hk_st3 :
      k1AnaLit E skip_v st l =
        let r0 := st3.rsn[(l >>> 1).toNat]?.getD 0#32
        let na := st3.hdrTail[3]?.getD 0#32
        if r0 ≠ 0xFFFFFFFF#32 ∧ st3.alen.toNat + na.toNat < E.acap then
          { st3 with
            arena := st3.arena.set (st3.alen.toNat + na.toNat) r0
            hdrTail := st3.hdrTail.set 3 (na + 1#32) }
        else st3 := by
    unfold k1AnaLit; dsimp only
    rw [k1a_ite_f hsk_ne, k1a_ite_t hfl0, ← hflArr]
    rw [k1a_ite_f (by rw [hv_z]; exact hlvl_nz.symm), k1a_ite_t hv_z]
  have hst2_nkl : st2.nkl = st.nkl := by
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp [h]
  have hst2_rsn : st2.rsn = st.rsn := by
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp [h]
  have hst2_ht : st2.hdrTail = st.hdrTail := by
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp [h]
  have hst2_al : st2.alen = st.alen := by
    dsimp only [st2, st1]; by_cases h : st.nana.toNat < E.effV <;> simp [h]
  have hst3_na : st3.nana = st2.nana := by
    dsimp only [st3]; by_cases h : st2.nkl.toNat < E.effV <;> simp [h]
  have hst3_rsn : st3.rsn = st.rsn := by
    dsimp only [st3]; by_cases h : st2.nkl.toNat < E.effV <;> simp [h, hst2_rsn]
  have hst3_ht : st3.hdrTail = st.hdrTail := by
    dsimp only [st3]; by_cases h : st2.nkl.toNat < E.effV <;> simp [h, hst2_ht]
  have hst3_al : st3.alen = st.alen := by
    dsimp only [st3]; by_cases h : st2.nkl.toNat < E.effV <;> simp [h, hst2_al]
  dsimp only [K1AnaMem] at hm
  refine wp_join_state (ts := [i32]) (α := KittenState) (fun s => (s.nana, ()))
    (fun s m3 => s = st2 ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m3) ?_ ?_
  · rintro Jna _ m3 ⟨rfl, hm3⟩
    rw [Blocks.get_here]
    refine wp_join_state (ts := [i32]) (α := KittenState) (fun s => (s.nkl, ()))
      (fun s m4 => s = st3 ∧ K1AnaMem E kPtr (k1AnaMemState ks0 s) R m4) ?_ ?_
    · rintro Jnkl _ m4 ⟨rfl, hm4⟩
      rw [Blocks.get_here]
      c0_let_simp
      have hv_rsn_len : (l >>> 1).toNat < (k1AnaMemState ks0 st3).rsn.length := by
        change (l >>> 1).toNat < st3.rsn.length; rw [hst3_rsn, hsh_st.rsn_len]; exact hv_mv
      have hptr_rsn :
          (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oRsn) +
            BitVec.setWidth 64 vLit * 4#64)).val =
          (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) +
            BitVec.ofNat 64 (i32.bytes * (l >>> 1).toNat) := by
        simp only [Arg.val, hvLit]
        congr 1; apply BitVec.eq_of_toNat_eq
        have := kittenSub_effV_bounds hE; unfold Ref.dimacsBound at hac
        change (l >>> 1).toNat < E.effV at hv_mv
        have h4b : i32.bytes = 4 := rfl
        simp only [h4b, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      dsimp only [K1AnaMem] at hm4
      rw [k1a_pull2] at hm4
      refine wp_load_array (by decide) hptr_rsn hv_rsn_len hm4 ?_
      rw [← k1a_pull2] at hm4
      c0_let_simp
      let r0_val := (k1AnaMemState ks0 st3).rsn[(l >>> 1).toNat]'hv_rsn_len
      have hr0_def : r0_val = st3.rsn[(l >>> 1).toNat]?.getD 0#32 := by
        dsimp only [r0_val, k1AnaMemState]
        rw [List.getElem?_eq_getElem hv_rsn_len, Option.getD_some]
      refine wp_join_state (ts := [i32]) (α := KittenState)
        (fun s => (s.hdrTail[3]?.getD 0#32, ()))
        (fun s m5 => s = k1AnaLit E skip_v st l ∧
          K1AnaMem E kPtr (k1AnaMemState ks0 s) R m5) ?_ ?_
      · rintro Jant _ m5 ⟨rfl, hm5⟩
        rw [Blocks.get_here]
        have hfin_na : st2.nana = (k1AnaLit E skip_v st l).nana := by
          rw [hk_st3]
          by_cases ha : st3.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
              st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat < E.acap
          · rw [k1a_ite_t ha]; exact hst3_na.symm
          · rw [k1a_ite_f ha]; exact hst3_na.symm
        have hfin_nk : st3.nkl = (k1AnaLit E skip_v st l).nkl := by
          rw [hk_st3]
          by_cases ha : st3.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
              st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat < E.acap
          · rw [k1a_ite_t ha]
          · rw [k1a_ite_f ha]
        rw [hfin_na, hfin_nk]
        exact hJf _ _ ⟨rfl, hm5⟩
      · intro Jant hJant
        have hac_32 : st.acap.toNat = E.acap := by
          rw [hacap_st, BitVec.toNat_ofNat]; unfold Ref.dimacsBound at hac
          exact Nat.mod_eq_of_lt (by omega)
        have hal_na32 : (st.alen + nant).toNat = st.alen.toNat + nant.toNat := by
          unfold Ref.dimacsBound at hac; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        refine wp_jnz_of (fun hr0_ne => ?_) (fun hr0_eqf => ?_)
        · try simp only [Arg.val_var, Arg.val_imm] at hr0_ne
          c0_cond hr0_ne
          have hr0_ne' : r0_val ≠ 0xFFFFFFFF#32 := by
            revert hr0_ne
            simp only [r0_val, liftCmp, CmpOp.evalBits, decide_eq_true_eq]
            exact fun h => h
          c0_let_simp
          refine wp_jnz_of (fun hal_lt_c => ?_) (fun hal_ge_c => ?_)
          · try simp only [Arg.val_var] at hal_lt_c
            c0_cond hal_lt_c
            have hal_lt : st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat < E.acap := by
              have hc : (st.alen + nant).toNat < st.acap.toNat := by assumption
              rwa [hal_na32, hac_32, hnant, ← hst3_al, ← hst3_ht] at hc
            have har_len : st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat <
                (k1AnaMemState ks0 st3).arena.length := by
              have h1 : st2.arena.length = E.acap := by
                dsimp only [st2, st1]
                by_cases hn : st.nana.toNat < E.effV
                · rw [k1a_ite_t hn]; exact hsh_st.arena_len
                · rw [k1a_ite_f hn]; exact hsh_st.arena_len
              have h2 : st3.arena.length = E.acap := by
                dsimp only [st3]
                by_cases hk : st2.nkl.toNat < E.effV
                · rw [k1a_ite_t hk]; exact h1
                · rw [k1a_ite_f hk]; exact h1
              change _ < st3.arena.length; rw [h2]; exact hal_lt
            c0_let_simp
            have hptr_ar :
                (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oArena) +
                  BitVec.setWidth 64 (st.alen + nant) * 4#64)).val =
                (kPtr + BitVec.ofNat 64 (4 * E.oArena)) +
                  BitVec.ofNat 64 (i32.bytes *
                    (st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat)) := by
              simp only [Arg.val]
              congr 1; apply BitVec.eq_of_toNat_eq
              unfold Ref.dimacsBound at hac
              have h4b : i32.bytes = 4 := rfl
              simp only [h4b, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
              rw [hal_na32, hnant, hst3_al, hst3_ht]; omega
            rw [k1a_pull8] at hm4
            refine wp_store_array (by decide) hptr_ar har_len hm4 fun mAr hmAr => ?_
            rw [← k1a_pull8] at hmAr
            c0_let_simp
            let st4 : KittenState :=
              { st3 with
                arena := st3.arena.set
                  (st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat) r0_val
                hdrTail := st3.hdrTail.set 3 ((st3.hdrTail[3]?.getD 0#32) + 1#32) }
            have heq_k : st4 = k1AnaLit E skip_v st l := by
              dsimp only [st4]; rw [hk_st3]; dsimp only
              rw [k1a_ite_t ⟨by rwa [← hr0_def], hal_lt⟩, hr0_def]
            have hm4' : K1AnaMem E kPtr (k1AnaMemState ks0 st4) R mAr := by
              dsimp only [st4]; exact hmAr
            have hht4 : st4.hdrTail[3]?.getD 0#32 = nant + 1#32 := by
              dsimp only [st4]
              have hlen : 3 < st3.hdrTail.length := by rw [hst3_ht, hsh_st.hdrTail_len]; omega
              rw [List.getElem?_set_self hlen, Option.getD_some, hst3_ht, ← hnant]
            change Jant (nant + 1#32, ()) mAr
            rw [← hht4]
            exact hJant st4 mAr ⟨heq_k, hm4'⟩
          · try simp only [Arg.val_var] at hal_ge_c
            c0_cond hal_ge_c
            have hal_ge : ¬ st3.alen.toNat + (st3.hdrTail[3]?.getD 0#32).toNat < E.acap := by
              have hc : ¬ (st.alen + nant).toNat < st.acap.toNat := by assumption
              rwa [hal_na32, hac_32, hnant, ← hst3_al, ← hst3_ht] at hc
            have heq_k : st3 = k1AnaLit E skip_v st l := by
              rw [hk_st3]; dsimp only; rw [k1a_ite_f (fun h => hal_ge h.2)]
            change Jant (nant, ()) m4
            rw [hnant, ← hst3_ht]
            exact hJant st3 m4 ⟨heq_k, hm4⟩
        · try simp only [Arg.val_var, Arg.val_imm] at hr0_eqf
          c0_cond hr0_eqf
          have hr0_eqf' : r0_val = 0xFFFFFFFF#32 := by
            revert hr0_eqf
            simp only [r0_val, liftCmp, CmpOp.evalBits, decide_eq_false_iff_not, Decidable.not_not]
            exact fun h => h
          have heq_k : st3 = k1AnaLit E skip_v st l := by
            rw [hk_st3]; dsimp only; rw [k1a_ite_f (fun h => h.1 (by rwa [← hr0_def]))]
          change Jant (nant, ()) m4
          rw [hnant, ← hst3_ht]
          exact hJant st3 m4 ⟨heq_k, hm4⟩
    · intro Jnkl hJnkl
      c0_let_simp
      refine wp_jnz_of (fun hc_lt => ?_) (fun hc_ge => ?_)
      · try simp only [Arg.val_var] at hc_lt
        c0_cond hc_lt
        have hnk_mv : st2.nkl.toNat < E.effV := by
          have hc : st.nkl.toNat < E.mv32.toNat := by assumption
          rw [hmv] at hc; rw [hst2_nkl]; exact hc
        have hnk_len : st.nkl.toNat < (k1AnaMemState ks0 st2).kl.length := by
          dsimp only [k1AnaMemState]
          have hkl_l : st2.kl.length = E.effV := by
            dsimp only [st2, st1]
            by_cases hn : st.nana.toNat < E.effV <;> simp [hn, hsh_st.kl_len]
          rw [hkl_l, ← hst2_nkl]; exact hnk_mv
        c0_let_simp
        have hptr_kl :
            (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oKl) +
              BitVec.setWidth 64 st.nkl * 4#64)).val =
            (kPtr + BitVec.ofNat 64 (4 * E.oKl)) +
              BitVec.ofNat 64 (i32.bytes * st.nkl.toNat) := by
          simp only [Arg.val]; congr 1; apply BitVec.eq_of_toNat_eq
          have := kittenSub_effV_bounds hE; unfold Ref.dimacsBound at hac
          change st2.nkl.toNat < E.effV at hnk_mv
          have h4b : i32.bytes = 4 := rfl
          simp only [h4b, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          rw [← hst2_nkl]; omega
        dsimp only [K1AnaMem] at hm3
        rw [k1a_pull5] at hm3
        refine wp_store_array (by decide) hptr_kl hnk_len hm3 fun mKl hmKl => ?_
        rw [← k1a_pull5] at hmKl
        c0_let_simp
        let st3t : KittenState :=
          { st2 with kl := st2.kl.set st2.nkl.toNat l, nkl := st2.nkl + 1#32 }
        have hst3_eq : st3 = st3t := by dsimp only [st3, st3t]; exact k1a_ite_t hnk_mv
        have hnkl_eq : st3.nkl = st.nkl + 1#32 := by rw [hst3_eq]; dsimp only [st3t]; rw [hst2_nkl]
        change Jnkl (st.nkl + 1#32, ()) mKl
        rw [← hnkl_eq]
        have hmKl' : K1AnaMem E kPtr (k1AnaMemState ks0 st3t) R mKl := by
          dsimp only [st3t, K1AnaMem]; rw [hst2_nkl]; exact hmKl
        exact hJnkl st3 mKl ⟨rfl, by rw [hst3_eq]; exact hmKl'⟩
      · try simp only [Arg.val_var] at hc_ge
        c0_cond hc_ge
        have hnk_ge : ¬ st2.nkl.toNat < E.effV := by
          have hc : ¬ st.nkl.toNat < E.mv32.toNat := by assumption
          rw [hmv] at hc; rw [hst2_nkl]; exact hc
        have hst3_eq : st3 = st2 := by dsimp only [st3]; exact k1a_ite_f hnk_ge
        change Jnkl (st.nkl, ()) m3
        rw [← hst2_nkl, ← hst3_eq]
        exact hJnkl st3 m3 ⟨rfl, by rw [hst3_eq]; exact hm3⟩
  · intro Jna hJna
    c0_let_simp
    refine wp_jnz_of (fun hc_lt => ?_) (fun hc_ge => ?_)
    · try simp only [Arg.val_var] at hc_lt
      c0_cond hc_lt
      have hna_mv : st.nana.toNat < E.effV := by
        have hc : st.nana.toNat < E.mv32.toNat := by assumption
        rwa [hmv] at hc
      have hna_len : st.nana.toNat < (k1AnaMemState ks0 st1).ana.length := by
        dsimp only [k1AnaMemState, st1]; rw [hsh_st.ana_len]; exact hna_mv
      c0_let_simp
      have hptr_ana :
          (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oAna) +
            BitVec.setWidth 64 st.nana * 4#64)).val =
          (kPtr + BitVec.ofNat 64 (4 * E.oAna)) +
            BitVec.ofNat 64 (i32.bytes * st.nana.toNat) := by
        simp only [Arg.val]; congr 1; apply BitVec.eq_of_toNat_eq
        have := kittenSub_effV_bounds hE; unfold Ref.dimacsBound at hac
        have h4b : i32.bytes = 4 := rfl
        simp only [h4b, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [k1a_pull4] at hm
      refine wp_store_array (by decide) hptr_ana hna_len hm fun mNa hmNa => ?_
      rw [← k1a_pull4] at hmNa
      c0_let_simp
      let st2t : KittenState :=
        { st1 with ana := st1.ana.set st1.nana.toNat (l >>> 1), nana := st1.nana + 1#32 }
      have hst2_eq : st2 = st2t := by
        dsimp only [st2, st2t]; exact k1a_ite_t (by dsimp only [st1]; exact hna_mv)
      have hna_eq : st2.nana = st.nana + 1#32 := by rw [hst2_eq]
      change Jna (st.nana + 1#32, ()) mNa
      rw [← hna_eq]
      have hmNa' : K1AnaMem E kPtr (k1AnaMemState ks0 st2t) R mNa := by
        dsimp only [st2t]; rw [hvLit] at hmNa
        exact k1_ana_mem_set (st := st1) flArr (st1.ana.set st1.nana.toNat (l >>> 1))
          (st1.nana + 1#32) hmNa
      exact hJna st2 mNa ⟨rfl, by rw [hst2_eq]; exact hmNa'⟩
    · try simp only [Arg.val_var] at hc_ge
      c0_cond hc_ge
      have hna_ge : ¬ st.nana.toNat < E.effV := by
        have hc : ¬ st.nana.toNat < E.mv32.toNat := by assumption
        rwa [hmv] at hc
      have hst2_eq : st2 = st1 := by
        dsimp only [st2]; exact k1a_ite_f (by dsimp only [st1]; exact hna_ge)
      change Jna (st.nana, ()) m
      rw [show st.nana = st2.nana from by rw [hst2_eq]]
      exact hJna st2 m ⟨rfl, by rw [hst2_eq]; exact hm⟩

private theorem k1_anaLit_nant_le {E : KittenSub} {skip : BitVec 32} {ks : KittenState}
    {l : BitVec 32}
    (hac : E.acap < Ref.dimacsBound) (hsh : ks.ShapesOk E)
    (hle : ks.alen.toNat + (ks.hdrTail[3]?.getD 0#32).toNat ≤ E.acap) :
    (k1AnaLit E skip ks l).alen.toNat +
      ((k1AnaLit E skip ks l).hdrTail[3]?.getD 0#32).toNat ≤ E.acap := by
  unfold k1AnaLit; dsimp only
  by_cases hs : l >>> 1 = skip
  · rw [k1a_ite_t hs]; exact hle
  rw [k1a_ite_f hs]
  by_cases hf : (ks.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32
  · rw [k1a_ite_t hf]
    by_cases htop : ks.lvlArr[(l >>> 1).toNat]?.getD 0#32 = ks.lvl
    · rw [k1a_ite_t htop]
      have hal : ∀ (stx : KittenState), stx.alen = ks.alen → stx.hdrTail = ks.hdrTail →
          ({ stx with openCnt := stx.openCnt + 1#32 }.alen.toNat +
            ({ stx with openCnt := stx.openCnt + 1#32 }.hdrTail[3]?.getD 0#32).toNat ≤ E.acap) :=
        fun stx h1 h2 => by dsimp only; rwa [h1, h2]
      refine hal _ ?_ ?_ <;> by_cases hn : ks.nana.toNat < E.effV <;> simp [hn]
    · rw [k1a_ite_f htop]
      by_cases hz : ks.lvlArr[(l >>> 1).toNat]?.getD 0#32 = 0#32
      · rw [k1a_ite_t hz]
        have hstep : ∀ (stx : KittenState), stx.alen = ks.alen → stx.hdrTail = ks.hdrTail →
            stx.alen.toNat + (stx.hdrTail[3]?.getD 0#32).toNat ≤ E.acap →
            (if stx.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                stx.alen.toNat + (stx.hdrTail[3]?.getD 0#32).toNat < E.acap then
              { stx with
                arena := stx.arena.set (stx.alen.toNat + (stx.hdrTail[3]?.getD 0#32).toNat)
                  (stx.rsn[(l >>> 1).toNat]?.getD 0#32)
                hdrTail := stx.hdrTail.set 3 ((stx.hdrTail[3]?.getD 0#32) + 1#32) }
            else stx).alen.toNat +
              ((if stx.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                  stx.alen.toNat + (stx.hdrTail[3]?.getD 0#32).toNat < E.acap then
                { stx with
                  arena := stx.arena.set (stx.alen.toNat + (stx.hdrTail[3]?.getD 0#32).toNat)
                    (stx.rsn[(l >>> 1).toNat]?.getD 0#32)
                  hdrTail := stx.hdrTail.set 3 ((stx.hdrTail[3]?.getD 0#32) + 1#32) }
              else stx).hdrTail[3]?.getD 0#32).toNat ≤ E.acap := fun stx h1 h2 hle' => by
          by_cases ha : stx.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
              stx.alen.toNat + (stx.hdrTail[3]?.getD 0#32).toNat < E.acap
          · rw [k1a_ite_t ha]; dsimp only
            have hht : 3 < stx.hdrTail.length := by rw [h2, hsh.hdrTail_len]; omega
            have hna1 : ((stx.hdrTail[3]?.getD 0#32) + 1#32).toNat =
                (stx.hdrTail[3]?.getD 0#32).toNat + 1 := by
              unfold Ref.dimacsBound at hac
              rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            rw [List.getElem?_set_self hht, Option.getD_some, hna1]; omega
          · rw [k1a_ite_f ha]; exact hle'
        refine hstep _ ?_ ?_ ?_ <;>
          by_cases hn : ks.nana.toNat < E.effV <;> by_cases hk : ks.nkl.toNat < E.effV <;>
          simp [hn, hk, hle]
      · rw [k1a_ite_f hz]
        have hal : ∀ (stx : KittenState), stx.alen = ks.alen → stx.hdrTail = ks.hdrTail →
            stx.alen.toNat + (stx.hdrTail[3]?.getD 0#32).toNat ≤ E.acap :=
          fun stx h1 h2 => by rwa [h1, h2]
        refine hal _ ?_ ?_ <;>
          by_cases hn : ks.nana.toNat < E.effV <;> by_cases hk : ks.nkl.toNat < E.effV <;>
          simp [hn, hk]
  · rw [k1a_ite_f hf]; exact hle

private theorem k1_anaPrefix_nant_le {E : KittenSub} {skip : BitVec 32} {ks0 : KittenState}
    {off : Nat} (hac : E.acap < Ref.dimacsBound) (hsh : ks0.ShapesOk E)
    (hle : ks0.alen.toNat + (ks0.hdrTail[3]?.getD 0#32).toNat ≤ E.acap) :
    ∀ n, (k1AnaPrefix E skip ks0 off n).alen.toNat +
      ((k1AnaPrefix E skip ks0 off n).hdrTail[3]?.getD 0#32).toNat ≤ E.acap
  | 0 => hle
  | n + 1 => k1_anaLit_nant_le hac (k1_anaPrefix_shapes hsh n)
      (k1_anaPrefix_nant_le hac hsh hle n)

private abbrev k1AnaStepExpr (E : KittenSub) (kPtr : BitVec 64) (ks_hdr st : KittenState)
    (skip_v off i : BitVec 32) (L1 : Cont [i32, i32, i32, i32, i32]) : Expr Val Cont [] :=
  Expr.load i32
        (Arg.var
          (kPtr + BitVec.ofNat 64 (4 * E.oArena) + BitVec.setWidth 64 (off + i) * 4, ()).fst)
        fun ld_8 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var ld_8, Arg.imm 1, ()) }
          fun p_64 =>
        Expr.group (sig := [[i32, i32, i32, i32]])
          (fun _Js_1 => Blocks.cons (fun p =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var i, Arg.imm 1, ()) }
              fun p_65 =>
            Expr.jump L1 (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
              Arg.var p.snd.snd.snd.fst, Arg.var p_65.fst, ())) Blocks.nil)
          fun Js =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
              args := (Arg.var p_64.fst, Arg.var skip_v, ()) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_64.fst, ()) }
              fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oLvl)), Arg.var p.fst, ()) }
                fun p =>
              Expr.load i32 (Arg.var p.fst) fun ld_9 =>
              Expr.group (sig := [[i32, i32, i32, i32]])
                (fun _Js_1 => Blocks.cons (fun p =>
                  Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
                    Arg.var p.snd.snd.snd.fst, ()))
                  Blocks.nil)
                fun Js =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                    args := (Arg.var ld_9, Arg.imm 0, ()) } fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.group (sig := [[i32, i32, i32]])
                    (fun _Js_1 => Blocks.cons (fun p =>
                      Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
                        Arg.var (st.hdrTail[3]?.getD 0#32), ())) Blocks.nil)
                    fun Js =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_64.fst, ()) }
                      fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                          Arg.var p.fst, ()) } fun p =>
                    Expr.load i32 (Arg.var p.fst) fun ld_10 =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.and i32,
                        args := (Arg.var ld_10, Arg.imm 2, ()) } fun p =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                        args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
                    Expr.jnz (Arg.var p.fst)
                      (Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_64.fst, ()) }
                        fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                              Arg.var p.fst, ()) } fun p =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var p_64.fst, ()) } fun p_65 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_65.fst, Arg.imm 4, ()) } fun p_66 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                              Arg.var p_66.fst, ()) } fun p_67 =>
                        Expr.load i32 (Arg.var p_67.fst) fun ld_11 =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.or i32,
                            args := (Arg.var ld_11, Arg.imm 2, ()) } fun p_68 =>
                        Expr.store (Arg.var p_68.fst) (Arg.var p.fst)
                          (Expr.group (sig := [[i32]])
                            (fun _Js_1 => Blocks.cons (fun p =>
                              Expr.group (sig := [[i32, i32]])
                                (fun _Js_2 => Blocks.cons (fun p_69 =>
                                  Expr.jump Js.fst (Arg.var p.fst, Arg.var p_69.fst,
                                    Arg.var p_69.snd.fst, ())) Blocks.nil)
                                fun Js =>
                                Expr.let_
                                  { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                    args := (Arg.var ld_9, Arg.var ks_hdr.lvl, ()) } fun p =>
                                Expr.jnz (Arg.var p.fst)
                                  (Expr.let_
                                    { sig := [i32, i32], code := OpCode.add i32,
                                      args := (Arg.var st.openCnt, Arg.imm 1, ()) } fun p =>
                                    Expr.jump Js.fst (Arg.var st.nkl, Arg.var p.fst, ()))
                                  (Expr.group (sig := [[i32]])
                                    (fun _Js_2 => Blocks.cons (fun p =>
                                      Expr.jump Js.fst (Arg.var p.fst, Arg.var st.openCnt, ()))
                                      Blocks.nil)
                                    fun Js =>
                                    Expr.let_
                                      { sig := [i32, i32],
                                        code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                                        args := (Arg.var st.nkl, Arg.var E.mv32, ()) } fun p =>
                                    Expr.jnz (Arg.var p.fst)
                                      (Expr.let_
                                        { sig := [i32], code := OpCode.zext 32 64,
                                          args := (Arg.var st.nkl, ()) } fun p =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.mul i64,
                                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)),
                                              Arg.var p.fst, ()) } fun p =>
                                        Expr.store (Arg.var ld_8) (Arg.var p.fst)
                                          (Expr.let_
                                            { sig := [i32, i32], code := OpCode.add i32,
                                              args := (Arg.var st.nkl, Arg.imm 1, ()) } fun p =>
                                            Expr.jump Js.fst (Arg.var p.fst, ())))
                                      (Expr.jump Js.fst (Arg.var st.nkl, ()))))
                              Blocks.nil)
                            fun Js =>
                            Expr.let_
                              { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                                args := (Arg.var st.nana, Arg.var E.mv32, ()) } fun p =>
                            Expr.jnz (Arg.var p.fst)
                              (Expr.let_
                                { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var st.nana, ()) } fun p =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAna)),
                                      Arg.var p.fst, ()) } fun p =>
                                Expr.store (Arg.var p_64.fst) (Arg.var p.fst)
                                  (Expr.let_
                                    { sig := [i32, i32], code := OpCode.add i32,
                                      args := (Arg.var st.nana, Arg.imm 1, ()) } fun p =>
                                    Expr.jump Js.fst (Arg.var p.fst, ())))
                              (Expr.jump Js.fst (Arg.var st.nana, ()))))
                      (Expr.jump Js.fst (Arg.var st.nana, Arg.var st.nkl, Arg.var st.openCnt, ())))
                  (Expr.group (sig := [[i32, i32, i32]])
                    (fun _Js_1 => Blocks.cons (fun p =>
                      Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var st.openCnt,
                        Arg.var p.snd.snd.fst, ())) Blocks.nil)
                    fun Js =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_64.fst, ()) }
                      fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                          Arg.var p.fst, ()) } fun p =>
                    Expr.load i32 (Arg.var p.fst) fun ld_10 =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.and i32,
                        args := (Arg.var ld_10, Arg.imm 2, ()) } fun p =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                        args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
                    Expr.jnz (Arg.var p.fst)
                      (Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_64.fst, ()) }
                        fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                              Arg.var p.fst, ()) } fun p =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var p_64.fst, ()) } fun p_65 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_65.fst, Arg.imm 4, ()) } fun p_66 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                              Arg.var p_66.fst, ()) } fun p_67 =>
                        Expr.load i32 (Arg.var p_67.fst) fun ld_11 =>
                        Expr.let_
                          { sig := [i32, i32], code := OpCode.or i32,
                            args := (Arg.var ld_11, Arg.imm 2, ()) } fun p_68 =>
                        Expr.store (Arg.var p_68.fst) (Arg.var p.fst)
                          (Expr.group (sig := [[i32]])
                            (fun _Js_1 => Blocks.cons (fun p =>
                              Expr.group (sig := [[i32]])
                                (fun _Js_2 => Blocks.cons (fun p_88 =>
                                  Expr.let_
                                    { sig := [i32], code := OpCode.zext 32 64,
                                      args := (Arg.var p_64.fst, ()) } fun p_89 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.mul i64,
                                      args := (Arg.var p_89.fst, Arg.imm 4, ()) } fun p_90 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oRsn)),
                                        Arg.var p_90.fst, ()) } fun p_91 =>
                                  Expr.load i32 (Arg.var p_91.fst) fun ld =>
                                  Expr.group (sig := [[i32]])
                                    (fun _Js_3 => Blocks.cons (fun p_92 =>
                                      Expr.jump Js.fst (Arg.var p.fst, Arg.var p_88.fst,
                                        Arg.var p_92.fst, ())) Blocks.nil)
                                    fun Js =>
                                    Expr.let_
                                      { sig := [i32, i32],
                                        code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                        args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p =>
                                    Expr.jnz (Arg.var p.fst)
                                      (Expr.let_
                                        { sig := [i32, i32], code := OpCode.add i32,
                                          args := (Arg.var ks_hdr.alen,
                                            Arg.var (st.hdrTail[3]?.getD 0#32), ()) } fun p =>
                                        Expr.let_
                                          { sig := [i32, i32],
                                            code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                                            args := (Arg.var p.fst, Arg.var ks_hdr.acap, ()) }
                                          fun p =>
                                        Expr.jnz (Arg.var p.fst)
                                          (Expr.let_
                                            { sig := [i32, i32], code := OpCode.add i32,
                                              args := (Arg.var ks_hdr.alen,
                                                Arg.var (st.hdrTail[3]?.getD 0#32), ()) } fun p =>
                                            Expr.let_
                                              { sig := [i32], code := OpCode.zext 32 64,
                                                args := (Arg.var p.fst, ()) } fun p =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.mul i64,
                                                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.add i64,
                                                args := (Arg.var (kPtr + BitVec.ofNat 64
                                                  (4 * E.oArena)), Arg.var p.fst, ()) } fun p =>
                                            Expr.store (Arg.var ld) (Arg.var p.fst)
                                              (Expr.let_
                                                { sig := [i32, i32], code := OpCode.add i32,
                                                  args := (Arg.var (st.hdrTail[3]?.getD 0#32),
                                                    Arg.imm 1, ()) } fun p =>
                                                Expr.jump Js.fst (Arg.var p.fst, ())))
                                          (Expr.jump Js.fst
                                            (Arg.var (st.hdrTail[3]?.getD 0#32), ())))
                                      (Expr.jump Js.fst
                                        (Arg.var (st.hdrTail[3]?.getD 0#32), ())))
                                  Blocks.nil)
                                fun Js =>
                                Expr.let_
                                  { sig := [i32, i32],
                                    code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                                    args := (Arg.var st.nkl, Arg.var E.mv32, ()) } fun p =>
                                Expr.jnz (Arg.var p.fst)
                                  (Expr.let_
                                    { sig := [i32], code := OpCode.zext 32 64,
                                      args := (Arg.var st.nkl, ()) } fun p =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.mul i64,
                                        args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)),
                                          Arg.var p.fst, ()) } fun p =>
                                    Expr.store (Arg.var ld_8) (Arg.var p.fst)
                                      (Expr.let_
                                        { sig := [i32, i32], code := OpCode.add i32,
                                          args := (Arg.var st.nkl, Arg.imm 1, ()) } fun p =>
                                        Expr.jump Js.fst (Arg.var p.fst, ())))
                                  (Expr.jump Js.fst (Arg.var st.nkl, ())))
                              Blocks.nil)
                            fun Js =>
                            Expr.let_
                              { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                                args := (Arg.var st.nana, Arg.var E.mv32, ()) } fun p =>
                            Expr.jnz (Arg.var p.fst)
                              (Expr.let_
                                { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var st.nana, ()) } fun p =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAna)),
                                      Arg.var p.fst, ()) } fun p =>
                                Expr.store (Arg.var p_64.fst) (Arg.var p.fst)
                                  (Expr.let_
                                    { sig := [i32, i32], code := OpCode.add i32,
                                      args := (Arg.var st.nana, Arg.imm 1, ()) } fun p =>
                                    Expr.jump Js.fst (Arg.var p.fst, ())))
                              (Expr.jump Js.fst (Arg.var st.nana, ()))))
                      (Expr.jump Js.fst (Arg.var st.nana, Arg.var st.nkl,
                        Arg.var (st.hdrTail[3]?.getD 0#32), ()))))
            (Expr.jump Js.fst (Arg.var st.nana, Arg.var st.nkl, Arg.var st.openCnt,
              Arg.var (st.hdrTail[3]?.getD 0#32), ()))

private theorem k1_ana_step {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks_hdr ks0 st : KittenState}
    {skip_v off sz i : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} (L1 : Cont [i32, i32, i32, i32, i32])
    (hE : E.Valid)
    (hac : E.acap < Ref.dimacsBound)
    (hmv : E.mv32.toNat = E.effV)
    (hi_lt : i.toNat < sz.toNat)
    (hst : st = k1AnaPrefix E skip_v ks0 off.toNat i.toNat)
    (hsh : ks0.ShapesOk E)
    (hfr0_eq : ks0.clOff = ks_hdr.clOff ∧ ks0.clSz = ks_hdr.clSz ∧
      ks0.alen = ks_hdr.alen ∧ ks0.nv = ks_hdr.nv ∧ ks0.nc = ks_hdr.nc ∧
      ks0.lvl = ks_hdr.lvl ∧ ks0.acap = ks_hdr.acap ∧
      (∀ j < ks0.alen.toNat, ks0.arena[j]? = ks_hdr.arena[j]?))
    (hspan : off.toNat + sz.toNat ≤ ks0.alen.toNat)
    (_hal : ks0.alen.toNat ≤ E.acap)
    (hacap_0 : ks0.acap = BitVec.ofNat 32 E.acap)
    (hlvl_nz : ks0.lvl ≠ 0#32)
    (hnant_0 : ks0.alen.toNat + (ks0.hdrTail[3]?.getD 0#32).toNat ≤ E.acap)
    (hlit : (ks0.arena[off.toNat + i.toNat]?.getD 0#32).toNat < 2 * ks0.nv.toNat)
    (hnv : ks0.nv.toNat ≤ E.effV)
    (hm : K1AnaMem E kPtr (k1AnaMemState ks_hdr st) R m)
    (ih : ∀ st' : BitVec 32 × KittenState, ∀ m',
      sz.toNat - st'.1.toNat < sz.toNat - i.toNat →
      st'.1.toNat ≤ sz.toNat ∧ st'.2 = k1AnaPrefix E skip_v ks0 off.toNat st'.1.toNat ∧
        K1AnaMem E kPtr (k1AnaMemState ks_hdr st'.2) R m' →
        L1 (st'.2.nana, st'.2.nkl, st'.2.openCnt, st'.2.hdrTail[3]?.getD 0#32, st'.1, ()) m') :
    wp Γ Q X (k1AnaStepExpr E kPtr ks_hdr st skip_v off i L1) m := by
  have hi1 : (i + 1#32).toNat = i.toNat + 1 := by unfold Ref.dimacsBound at hac; grind
  have hoi_cap : off.toNat + i.toNat < E.acap := by omega
  have hoi_32 : off.toNat + i.toNat < 2 ^ 32 := by unfold Ref.dimacsBound at hac; omega
  have hoi_eq : (off + i).toNat = off.toNat + i.toNat := by grind
  obtain ⟨_, _, _, _, _, _, ar, _, hfr_eq, har0⟩ := k1AnaPrefix_frame E skip_v ks0 off.toNat i.toNat
  rw [← hst] at hfr_eq
  have har : ∀ j < ks0.alen.toNat, st.arena[j]? = ks0.arena[j]? := by
    rw [hfr_eq]; exact har0
  have hsh_st : st.ShapesOk E := by rw [hst]; exact k1_anaPrefix_shapes hsh i.toNat
  have hoi_ks : off.toNat + i.toNat < ks0.arena.length := by rw [hsh.arena_len]; exact hoi_cap
  let l := ks0.arena[off.toNat + i.toNat]'hoi_ks
  have hl_get : ks0.arena[off.toNat + i.toNat]?.getD 0#32 = l := by
    rw [List.getElem?_eq_getElem hoi_ks, Option.getD_some]
  have hl : l.toNat < 2 * ks0.nv.toNat := by rw [← hl_get]; exact hlit
  have hoi_len : (off + i).toNat < st.arena.length := by
    rw [hsh_st.arena_len, hoi_eq]; exact hoi_cap
  have hl_st : st.arena[off.toNat + i.toNat]?.getD 0#32 = l := by
    rw [har (off.toNat + i.toNat) (by omega)]; exact hl_get
  have hl_st_add : st.arena[(off + i).toNat]'hoi_len = l := by
    have := hl_st
    rw [← hoi_eq, List.getElem?_eq_getElem hoi_len, Option.getD_some] at this
    exact this
  obtain ⟨hv_eq, _⟩ := k1_bv32_div2_lt hl
  have hv_mv : (l >>> 1).toNat < E.effV := by rw [hv_eq]; omega
  have hv_lvl_len : (l >>> 1).toNat < st.lvlArr.length := by rw [hsh_st.lvlArr_len]; exact hv_mv
  have hv_fl_len : (l >>> 1).toNat < st.flags.length := by rw [hsh_st.flags_len]; exact hv_mv
  have hst_lvl_eq : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = st.lvlArr[(l >>> 1).toNat]'hv_lvl_len :=
    by rw [List.getElem?_eq_getElem hv_lvl_len, Option.getD_some]
  have hst_fl_eq : st.flags[(l >>> 1).toNat]?.getD 0#32 = st.flags[(l >>> 1).toNat]'hv_fl_len := by
    rw [List.getElem?_eq_getElem hv_fl_len, Option.getD_some]
  have hal_st : st.alen = ks_hdr.alen := by rw [hfr_eq, hfr0_eq.2.2.1]
  have hac_st : st.acap = BitVec.ofNat 32 E.acap := by rw [hfr_eq, hacap_0]
  have hlvl_st_nz : st.lvl ≠ 0#32 := by rw [hfr_eq]; exact hlvl_nz
  have hnant_st : st.alen.toNat + (st.hdrTail[3]?.getD 0#32).toNat ≤ E.acap := by
    rw [hst]; exact k1_anaPrefix_nant_le hac hsh hnant_0 i.toNat
  have hnext_eq : k1AnaPrefix E skip_v ks0 off.toNat (i.toNat + 1) = k1AnaLit E skip_v st l := by
    rw [hst]
    change k1AnaLit E skip_v (k1AnaPrefix E skip_v ks0 off.toNat i.toNat)
      ((k1AnaPrefix E skip_v ks0 off.toNat i.toNat).arena[off.toNat + i.toNat]?.getD 0#32) = _
    rw [← hst]; exact congrArg (k1AnaLit E skip_v st) hl_st
  have h4b : i32.bytes = 4 := rfl
  have hptr_ld :
      (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oArena) +
        BitVec.setWidth 64 (off + i) * 4#64)).val =
      (kPtr + BitVec.ofNat 64 (4 * E.oArena)) +
        BitVec.ofNat 64 (i32.bytes * (off + i).toNat) := by
    simp only [Arg.val, h4b]; congr 1; apply BitVec.eq_of_toNat_eq
    unfold Ref.dimacsBound at hac
    simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  dsimp only [K1AnaMem] at hm
  rw [k1a_pull8] at hm
  refine wp_load_array (by decide) hptr_ld hoi_len hm ?_
  rw [← k1a_pull8] at hm
  rw [hl_st_add]
  c0_let_simp
  refine wp_join_state (ts := [i32, i32, i32, i32]) (α := KittenState)
    (fun s => (s.nana, s.nkl, s.openCnt, s.hdrTail[3]?.getD 0#32, ()))
    (fun s m3 => s = k1AnaLit E skip_v st l ∧
      K1AnaMem E kPtr (k1AnaMemState ks_hdr s) R m3) ?_ ?_
  · rintro Jv s m3 ⟨rfl, hm3⟩
    rw [Blocks.get_here]
    c0_let_simp
    exact ih (i + 1#32, k1AnaLit E skip_v st l) m3 (by dsimp only; rw [hi1]; omega)
      ⟨by dsimp only; rw [hi1]; omega, by dsimp only; rw [hi1, hnext_eq], hm3⟩
  · intro Jv hJv
    c0_let_simp
    refine wp_jnz_of (fun hsk_ne_c => ?_) (fun hsk_eq_c => ?_)
    · try simp only [Arg.val_var] at hsk_ne_c
      c0_cond hsk_ne_c
      have hsk_ne : l >>> 1 ≠ skip_v := by assumption
      c0_let_simp
      have hptr_lvl :
          (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oLvl) +
            BitVec.setWidth 64 (l >>> 1) * 4#64)).val =
          (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) +
            BitVec.ofNat 64 (i32.bytes * (l >>> 1).toNat) := by
        simp only [Arg.val, h4b]; congr 1; apply BitVec.eq_of_toNat_eq
        have := kittenSub_effV_bounds hE; unfold Ref.dimacsBound at this
        simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [k1a_pull1] at hm
      refine wp_load_array (by decide) hptr_lvl hv_lvl_len hm ?_
      rw [← k1a_pull1] at hm
      let vlvl := (k1AnaMemState ks_hdr st).lvlArr[(l >>> 1).toNat]'hv_lvl_len
      have hvlvl_eq : vlvl = st.lvlArr[(l >>> 1).toNat]?.getD 0#32 := by
        dsimp only [vlvl, k1AnaMemState]; exact hst_lvl_eq.symm
      refine wp_join_state (ts := [i32, i32, i32, i32]) (α := KittenState)
        (fun s => (s.nana, s.nkl, s.openCnt, s.hdrTail[3]?.getD 0#32, ()))
        (fun s m3 => s = k1AnaLit E skip_v st l ∧
          K1AnaMem E kPtr (k1AnaMemState ks_hdr s) R m3) ?_ ?_
      · rintro Jlvl s m3 ⟨rfl, hm3⟩
        rw [Blocks.get_here]; exact hJv _ _ ⟨rfl, hm3⟩
      · intro Jlvl hJlvl
        c0_let_simp
        have hptr_fl :
            (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oFlags) +
              BitVec.setWidth 64 (l >>> 1) * 4#64)).val =
            (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) +
              BitVec.ofNat 64 (i32.bytes * (l >>> 1).toNat) := by
          simp only [Arg.val, h4b]; congr 1; apply BitVec.eq_of_toNat_eq
          have := kittenSub_effV_bounds hE; unfold Ref.dimacsBound at this
          simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        refine wp_jnz_of (fun hvnz_c => ?_) (fun hvz_c => ?_)
        · try simp only [Arg.val_var] at hvnz_c
          c0_cond hvnz_c
          have hv_nz : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 ≠ 0#32 := by
            have hc : 0 < vlvl.toNat := by assumption
            rw [hvlvl_eq] at hc; intro hz; rw [hz] at hc; exact absurd hc (by decide)
          refine wp_join_state (ts := [i32, i32, i32]) (α := KittenState)
            (fun s => (s.nana, s.nkl, s.openCnt, ()))
            (fun s m3 => s = k1AnaLit E skip_v st l ∧
              K1AnaMem E kPtr (k1AnaMemState ks_hdr s) R m3) ?_ ?_
          · rintro Jf s m3 ⟨rfl, hm3⟩
            rw [Blocks.get_here]
            have hna_nt : (k1AnaLit E skip_v st l).hdrTail[3]?.getD 0#32 =
                st.hdrTail[3]?.getD 0#32 := by
              unfold k1AnaLit; dsimp only
              rw [k1a_ite_f hsk_ne]
              by_cases hf : (st.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32
              · rw [k1a_ite_t hf]
                by_cases ht : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = st.lvl
                · rw [k1a_ite_t ht]; dsimp only
                  by_cases hn : st.nana.toNat < E.effV <;> simp [hn]
                · rw [k1a_ite_f ht, k1a_ite_f hv_nz]
                  by_cases hn : st.nana.toNat < E.effV
                  · rw [k1a_ite_t hn]; dsimp only
                    by_cases hk : st.nkl.toNat < E.effV <;> simp [hk]
                  · rw [k1a_ite_f hn]
                    by_cases hk : st.nkl.toNat < E.effV <;> simp [hk]
              · rw [k1a_ite_f hf]
            dsimp only [wp, vals, Arg.val]
            rw [← hna_nt]; exact hJlvl _ _ ⟨rfl, hm3⟩
          · intro Jf hJf
            c0_let_simp
            rw [k1a_pull3] at hm
            refine wp_load_array (by decide) hptr_fl hv_fl_len hm ?_
            rw [← k1a_pull3] at hm
            c0_let_simp
            refine wp_jnz_of (fun hfl0_c => ?_) (fun hfl_nz_c => ?_)
            · try simp only [Arg.val_var] at hfl0_c
              c0_cond hfl0_c
              have hfl0 : (st.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32 := by
                have hv_fl_st : (l >>> 1).toNat < st.flags.length := hv_fl_len
                rw [List.getElem?_eq_getElem hv_fl_st, Option.getD_some]
                exact hfl0_c
              c0_let_simp
              rw [k1a_pull3] at hm
              refine wp_load_array (by decide) hptr_fl hv_fl_len hm ?_
              c0_let_simp
              refine wp_store_array (by decide) hptr_fl hv_fl_len hm fun mFl hmFl => ?_
              let flArr := st.flags.set (l >>> 1).toNat
                (st.flags[(l >>> 1).toNat]?.getD 0#32 ||| 2#32)
              have hmFl_s := k1_ana_mem_fl_set hmFl flArr (by
                dsimp only [flArr, k1AnaMemState, Arg.val]
                rw [List.getElem?_eq_getElem (by exact hv_fl_len), Option.getD_some]
                simp only [BitVec.toNat_ushiftRight]; rfl)
              rw [← k1a_pull3] at hmFl_s
              have hmFl' :
                  K1AnaMem E kPtr (k1AnaMemState ks_hdr { st with flags := flArr }) R mFl :=
                k1_ana_mem_set (st := st) flArr st.ana st.nana hmFl_s
              have hst_lvl : ks_hdr.lvl = st.lvl := by rw [hfr_eq, hfr0_eq.2.2.2.2.2.1]
              exact k1_ana_mark Jf flArr hE hmv hsh_st hsk_ne hv_nz hfl0
                hvlvl_eq hst_lvl rfl rfl hmFl' hJf
            · try simp only [Arg.val_var] at hfl_nz_c
              c0_cond hfl_nz_c
              have hfl_nz : (st.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
                have hv_fl_st : (l >>> 1).toNat < st.flags.length := hv_fl_len
                rw [List.getElem?_eq_getElem hv_fl_st, Option.getD_some]
                exact hfl_nz_c
              change Jf (st.nana, st.nkl, st.openCnt, ()) m
              rw [← k1_ana_sk_noop (Or.inr hfl_nz)]
              exact hJf _ _ ⟨rfl, by rw [k1_ana_sk_noop (Or.inr hfl_nz)]; exact hm⟩
        · try simp only [Arg.val_var] at hvz_c
          c0_cond hvz_c
          have hv0 : st.lvlArr[(l >>> 1).toNat]?.getD 0#32 = 0#32 := by
            have hc : ¬ 0 < vlvl.toNat := by assumption
            have h0 : vlvl.toNat = 0 := by omega
            exact BitVec.eq_of_toNat_eq (by rw [← hvlvl_eq, h0]; rfl)
          refine wp_join_state (ts := [i32, i32, i32]) (α := KittenState)
            (fun s => (s.nana, s.nkl, s.hdrTail[3]?.getD 0#32, ()))
            (fun s m3 => s = k1AnaLit E skip_v st l ∧
              K1AnaMem E kPtr (k1AnaMemState ks_hdr s) R m3) ?_ ?_
          · rintro Jf s m3 ⟨rfl, hm3⟩
            rw [Blocks.get_here]
            have hop : (k1AnaLit E skip_v st l).openCnt = st.openCnt := by
              unfold k1AnaLit; dsimp only
              rw [k1a_ite_f hsk_ne]
              by_cases hf : (st.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32
              · rw [k1a_ite_t hf, k1a_ite_f (by rw [hv0]; exact hlvl_st_nz.symm), k1a_ite_t hv0]
                by_cases hn : st.nana.toNat < E.effV
                · rw [k1a_ite_t hn]; dsimp only
                  by_cases hk : st.nkl.toNat < E.effV
                  · rw [k1a_ite_t hk]; dsimp only
                    by_cases ha : st.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                        st.alen.toNat + (st.hdrTail[3]?.getD 0#32).toNat < E.acap
                    · rw [k1a_ite_t ha]
                    · rw [k1a_ite_f ha]
                  · rw [k1a_ite_f hk]
                    by_cases ha : st.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                        st.alen.toNat + (st.hdrTail[3]?.getD 0#32).toNat < E.acap
                    · rw [k1a_ite_t ha]
                    · rw [k1a_ite_f ha]
                · rw [k1a_ite_f hn]
                  by_cases hk : st.nkl.toNat < E.effV
                  · rw [k1a_ite_t hk]; dsimp only
                    by_cases ha : st.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                        st.alen.toNat + (st.hdrTail[3]?.getD 0#32).toNat < E.acap
                    · rw [k1a_ite_t ha]
                    · rw [k1a_ite_f ha]
                  · rw [k1a_ite_f hk]
                    by_cases ha : st.rsn[(l >>> 1).toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 ∧
                        st.alen.toNat + (st.hdrTail[3]?.getD 0#32).toNat < E.acap
                    · rw [k1a_ite_t ha]
                    · rw [k1a_ite_f ha]
              · rw [k1a_ite_f hf]
            dsimp only [wp, vals, Arg.val]
            rw [← hop]
            exact hJlvl _ _ ⟨rfl, hm3⟩
          · intro Jf hJf
            c0_let_simp
            rw [k1a_pull3] at hm
            refine wp_load_array (by decide) hptr_fl hv_fl_len hm ?_
            rw [← k1a_pull3] at hm
            c0_let_simp
            refine wp_jnz_of (fun hfl0_c => ?_) (fun hfl_nz_c => ?_)
            · try simp only [Arg.val_var] at hfl0_c
              c0_cond hfl0_c
              have hfl0 : (st.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) = 0#32 := by
                have hv_fl_st : (l >>> 1).toNat < st.flags.length := hv_fl_len
                rw [List.getElem?_eq_getElem hv_fl_st, Option.getD_some]
                exact hfl0_c
              c0_let_simp
              rw [k1a_pull3] at hm
              refine wp_load_array (by decide) hptr_fl hv_fl_len hm ?_
              c0_let_simp
              refine wp_store_array (by decide) hptr_fl hv_fl_len hm fun mFl hmFl => ?_
              let flArr := st.flags.set (l >>> 1).toNat
                (st.flags[(l >>> 1).toNat]?.getD 0#32 ||| 2#32)
              have hmFl_s := k1_ana_mem_fl_set hmFl flArr (by
                dsimp only [flArr, k1AnaMemState, Arg.val]
                rw [List.getElem?_eq_getElem (by exact hv_fl_len), Option.getD_some]
                simp only [BitVec.toNat_ushiftRight]; rfl)
              rw [← k1a_pull3] at hmFl_s
              have hmFl' :
                  K1AnaMem E kPtr (k1AnaMemState ks_hdr { st with flags := flArr }) R mFl :=
                k1_ana_mem_set (st := st) flArr st.ana st.nana hmFl_s
              have hacap_hdr : ks_hdr.acap = BitVec.ofNat 32 E.acap := by
                rw [← hfr0_eq.2.2.2.2.2.2.1]; exact hacap_0
              have hal_st_na : ks_hdr.alen.toNat + (st.hdrTail[3]?.getD 0#32).toNat ≤ E.acap := by
                rw [← hal_st]; exact hnant_st
              rw [show ks_hdr.alen = st.alen from hal_st.symm,
                show ks_hdr.acap = st.acap from by rw [hac_st, hacap_hdr]]
              exact k1_ana_mark_vlvl0 Jf flArr hE hac hmv hsh_st hsk_ne hv0
                hlvl_st_nz hfl0 hv_mv rfl rfl hac_st hnant_st rfl hmFl' hJf
            · try simp only [Arg.val_var] at hfl_nz_c
              c0_cond hfl_nz_c
              have hfl_nz : (st.flags[(l >>> 1).toNat]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
                have hv_fl_st : (l >>> 1).toNat < st.flags.length := hv_fl_len
                rw [List.getElem?_eq_getElem hv_fl_st, Option.getD_some]
                exact hfl_nz_c
              dsimp only [wp, vals, Arg.val]
              have hsk :=
                k1_ana_sk_noop (E := E) (skip := skip_v) (st := st) (l := l) (Or.inr hfl_nz)
              rw [← hsk]
              exact hJf _ _ ⟨rfl, by rw [hsk]; exact hm⟩
    · simp only [Arg.val_var, bne_eq_false_iff_eq] at hsk_eq_c
      dsimp only [wp, vals, Arg.val]
      have hsk := k1_ana_sk_noop (E := E) (skip := skip_v) (st := st) (l := l) (Or.inl hsk_eq_c)
      rw [← hsk]
      exact hJv _ _ ⟨rfl, by rw [hsk]; exact hm⟩

private theorem k1_ana_exit_mem {E : KittenSub} {kPtr : BitVec 64} {ks st : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ht_len : ks.hdrTail.length = 7)
    (ht_eq : st.hdrTail = ks.hdrTail.set 3 (st.hdrTail[3]?.getD 0#32))
    (hm : (array (t := i32) kPtr
      (((((kittenHdrWords (k1AnaMemState ks st)).set 28 (st.hdrTail[3]?.getD 0#32)).set
        17 st.nana).set 16 st.nkl).set 20 st.openCnt) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) (k1AnaMemState ks st).lvlArr ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) (k1AnaMemState ks st).rsn ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) (k1AnaMemState ks st).flags ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) (k1AnaMemState ks st).ana ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) (k1AnaMemState ks st).kl ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
                  (k1AnaMemState ks st).clOff ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
                    (k1AnaMemState ks st).clSz ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena))
                      (k1AnaMemState ks st).arena ⋆
                      (kittenAnaRest E kPtr (k1AnaMemState ks st) ⋆ R)))))))))) m) :
    (kittenMem E kPtr st ⋆ R) m := by
  rw [k1_ana_hdr_set4 ks st ht_len ht_eq] at hm
  have heq_lvl : (k1AnaMemState ks st).lvlArr = st.lvlArr := rfl
  have heq_rsn : (k1AnaMemState ks st).rsn = st.rsn := rfl
  have heq_fl : (k1AnaMemState ks st).flags = st.flags := rfl
  have heq_an : (k1AnaMemState ks st).ana = st.ana := rfl
  have heq_kl : (k1AnaMemState ks st).kl = st.kl := rfl
  have heq_co : (k1AnaMemState ks st).clOff = st.clOff := rfl
  have heq_cs : (k1AnaMemState ks st).clSz = st.clSz := rfl
  have heq_ar : (k1AnaMemState ks st).arena = st.arena := rfl
  have heq_rst : kittenAnaRest E kPtr (k1AnaMemState ks st) = kittenAnaRest E kPtr st := rfl
  rw [heq_lvl, heq_rsn, heq_fl, heq_an, heq_kl, heq_co, heq_cs, heq_ar, heq_rst] at hm
  rw [kittenMem_eq_ana E kPtr st]; simpa only [sep_assoc] using hm

private theorem k1_ana_exit {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks st : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hkh_st : (kittenHdrWords (k1AnaMemState ks st)).length = 32)
    (ht_len : ks.hdrTail.length = 7)
    (ht_eq : st.hdrTail = ks.hdrTail.set 3 (st.hdrTail[3]?.getD 0#32))
    (hm : K1AnaMem E kPtr (k1AnaMemState ks st) R m)
    (hret : ∀ m', (kittenMem E kPtr st ⋆ R) m' → Q () m') :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 28, ()) } fun p_79 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_79.fst, Arg.imm 4, ()) }
          fun p_80 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var kPtr, Arg.var p_80.fst, ()) } fun p_81 =>
        Expr.store (Arg.var (t := i32) (st.hdrTail[3]?.getD 0#32)) (Arg.var p_81.fst)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 17, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
              fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
            Expr.store (Arg.var (t := i32) st.nana) (Arg.var p.fst)
              (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 16, ()) }
                fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
                Expr.store (Arg.var (t := i32) st.nkl) (Arg.var p.fst)
                  (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 20, ()) }
                    fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var kPtr, Arg.var p.fst, ()) } fun p =>
                    Expr.store (Arg.var (t := i32) st.openCnt) (Arg.var p.fst) (Expr.ret ())))))
      m := by
  dsimp only [K1AnaMem] at hm
  c0_let_simp
  have h28 : 28 < (kittenHdrWords (k1AnaMemState ks st)).length := by rw [hkh_st]; omega
  have h17 : 17 < ((kittenHdrWords (k1AnaMemState ks st)).set 28
      (st.hdrTail[3]?.getD 0#32)).length := by simp [hkh_st]
  have h16 : 16 < (((kittenHdrWords (k1AnaMemState ks st)).set 28
      (st.hdrTail[3]?.getD 0#32)).set 17 st.nana).length := by simp [hkh_st]
  have h20 : 20 < ((((kittenHdrWords (k1AnaMemState ks st)).set 28
      (st.hdrTail[3]?.getD 0#32)).set 17 st.nana).set 16 st.nkl).length := by simp [hkh_st]
  refine wp_store_array (by decide) (by rfl) h28 hm fun m1 hm1 => ?_
  c0_let_simp
  refine wp_store_array (by decide) (by rfl) h17 hm1 fun m2 hm2 => ?_
  c0_let_simp
  refine wp_store_array (by decide) (by rfl) h16 hm2 fun m3 hm3 => ?_
  c0_let_simp
  refine wp_store_array (by decide) (by rfl) h20 hm3 fun m4 hm4 => ?_
  c0_let_simp
  exact hret m4 (k1_ana_exit_mem ht_len ht_eq hm4)

/-- FrameCalc `Func.wp` proof for `kitten_analyze_clause`. -/
public theorem kitten_analyze_clause_wp (Γ : Env) :
    ∀ args m Q X, kittenAnalyzeClauseSpec args m Q X →
      Func.wp Γ kitten_analyze_clause_body args m Q X := by
  rintro ⟨kPtr, cid, skip_v, ⟨⟩⟩ m Q X
    ⟨E, P, ks, idx, R, ⟨hE, hinv, hcid, hvdec, hlits, hskip⟩, hm, hQ⟩
  have hev := kittenSub_effV_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hsh := hinv.shapes; have hnv := hinv.nv_le; have hnc := hinv.nc_le
  have hmv : ks.max_v = E.mv32 := hinv.max_v_eq
  have hmc : ks.max_cl = E.mc32 := hinv.max_cl_eq
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h2 : (kittenHdrWords ks)[2]'(by omega) = ks.lvl := rfl
  have h13 : (kittenHdrWords ks)[13]'(by omega) = ks.alen := rfl
  have h14 : (kittenHdrWords ks)[14]'(by omega) = ks.acap := rfl
  have h16 : (kittenHdrWords ks)[16]'(by omega) = ks.nkl := rfl
  have h17 : (kittenHdrWords ks)[17]'(by omega) = ks.nana := rfl
  have h20 : (kittenHdrWords ks)[20]'(by omega) = ks.openCnt := rfl
  have h21 : (kittenHdrWords ks)[21]'(by omega) = E.mv32 := by rw [← hmv]; rfl
  have h23 : (kittenHdrWords ks)[23]'(by omega) = E.mc32 := by rw [← hmc]; rfl
  have h28 : (kittenHdrWords ks)[28]'(by omega) = ks.hdrTail[3]?.getD 0#32 := by
    have : 3 < ks.hdrTail.length := by rw [hsh.hdrTail_len]; omega
    simp only [kittenHdrWords]
    rw [List.getElem_append_right (by decide : 25 ≤ 28)]
    rw [List.getElem?_eq_getElem this, Option.getD_some]; rfl
  have hcid_co : cid.toNat < ks.clOff.length := by rw [hsh.clOff_len]; omega
  have hcid_cs : cid.toNat < ks.clSz.length := by rw [hsh.clSz_len]; omega
  let off := ks.clOff[cid.toNat]'hcid_co
  let sz := (ks.clSz[cid.toNat]'hcid_cs) &&& 16383#32
  have hsz_nat : sz.toNat = kittenClauseSize ks cid.toNat := by
    dsimp only [sz, kittenClauseSize]
    rw [List.getElem?_eq_getElem hcid_cs, Option.getD_some]
  have hwf := hinv.cl_wf cid.toNat hcid
  have hspan : off.toNat + sz.toNat ≤ ks.alen.toNat := by
    have := hwf.1
    dsimp only [off, kittenClauseOff] at this ⊢
    rw [hsz_nat]
    rw [List.getElem?_eq_getElem hcid_co, Option.getD_some] at this; exact this
  have hal := hinv.alen_le
  have hbd : kittenClauseOff ks cid.toNat + kittenClauseSize ks cid.toNat ≤ ks.arena.length := by
    rw [hsh.arena_len]; exact Nat.le_trans hwf.1 hal
  have hlit_lt : ∀ n < sz.toNat,
      (ks.arena[off.toNat + n]?.getD 0#32).toNat < 2 * ks.nv.toNat := fun n hn => by
    have hmem : (ks.arena[off.toNat + n]?.getD 0#32).toNat ∈
        kittenClauseLits ks cid.toNat := (kitten_mem_clauseLits_iff hbd).mpr ⟨n, by
      rw [hsz_nat] at hn; exact hn, by
      simp only [off, kittenClauseOff, List.getElem?_eq_getElem hcid_co, Option.getD_some]⟩
    exact hwf.2.1 _ hmem
  have hptr_lv : kPtr + BitVec.ofNat 64 32 * 4 = kPtr + BitVec.ofNat 64 (4 * E.oLvl) := rfl
  have hptr_rs := k1_ptr_rsn kPtr hE
  have hptr_fl := k1_ptr_flags kPtr hE
  have hptr_an := k1_ptr_ana kPtr hE
  have hptr_kl := k1_ptr_kl kPtr hE
  have hptr_co := k1_ana_ptr_cloff kPtr hE
  have hptr_cs := k1_ptr_clsz_step kPtr hE
  have hptr_ar := k1_ptr_arena_step kPtr hE
  let st0 := k1AnaPrologue E ks cid
  obtain ⟨ar0, ht0, hst0_fr, har0⟩ := k1AnaPrologue_frame E ks cid
  have hsh0 : st0.ShapesOk E := k1_anaPrologue_shapes hsh
  have hht0 : st0.hdrTail = ks.hdrTail.set 3 (st0.hdrTail[3]?.getD 0#32) :=
    k1_anaPrologue_hdrTail hsh.hdrTail_len
  have hnant_0 : st0.alen.toNat + (st0.hdrTail[3]?.getD 0#32).toNat ≤ E.acap := by
    dsimp only [st0, k1AnaPrologue]
    by_cases hal_na : ks.alen.toNat + (ks.hdrTail[3]?.getD 0#32).toNat < E.acap
    · rw [k1a_ite_t hal_na]
      have hna1 : ((ks.hdrTail[3]?.getD 0#32) + 1#32).toNat =
          (ks.hdrTail[3]?.getD 0#32).toNat + 1 := by
        unfold Ref.dimacsBound at hac
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hlen : 3 < ks.hdrTail.length := by rw [hsh.hdrTail_len]; omega
      dsimp only; rw [List.getElem?_set_self hlen, Option.getD_some, hna1]; omega
    · rw [k1a_ite_f hal_na]; exact hinv.nant_le
  have hlvl_nz : st0.lvl ≠ 0#32 := by
    dsimp only [st0]; rw [hst0_fr]; intro hz
    have h0 : ks.lvl = 0#32 := hz
    have := hinv.lvl_pos
    rw [h0] at this; exact absurd this (by decide)
  have hac_ks : ks.acap.toNat = E.acap := by
    rw [hinv.acap_eq, BitVec.toNat_ofNat]; unfold Ref.dimacsBound at hac
    exact Nat.mod_eq_of_lt (by omega)
  have hfr0_eq : st0.clOff = ks.clOff ∧ st0.clSz = ks.clSz ∧ st0.alen = ks.alen ∧
      st0.nv = ks.nv ∧ st0.nc = ks.nc ∧ st0.lvl = ks.lvl ∧ st0.acap = ks.acap ∧
      (∀ j < st0.alen.toNat, st0.arena[j]? = ks.arena[j]?) := by
    dsimp only [st0]; rw [hst0_fr]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, har0⟩
  have har0_lit : ∀ n < sz.toNat,
      (st0.arena[off.toNat + n]?.getD 0#32).toNat < 2 * st0.nv.toNat := fun n hn => by
    have harj := hfr0_eq.2.2.2.2.2.2.2 (off.toNat + n) (by rw [hfr0_eq.2.2.1]; omega)
    rw [harj, hfr0_eq.2.2.2.1]; exact hlit_lt n hn
  have h4b : i32.bytes = 4 := rfl
  have hptr_co_cid :
      (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oClOff) +
        BitVec.setWidth 64 cid * 4#64)).val =
      (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) +
        BitVec.ofNat 64 (i32.bytes * cid.toNat) := by
    simp only [Arg.val, h4b]; congr 1; apply BitVec.eq_of_toNat_eq
    unfold Ref.dimacsBound at hmc_b
    simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hptr_cs_cid :
      (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oClSz) +
        BitVec.setWidth 64 cid * 4#64)).val =
      (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) +
        BitVec.ofNat 64 (i32.bytes * cid.toNat) := by
    simp only [Arg.val, h4b]; congr 1; apply BitVec.eq_of_toNat_eq
    unfold Ref.dimacsBound at hmc_b
    simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  unfold Func.wp kitten_analyze_clause_body
  rw [kittenMem_eq_ana] at hm; simp only [sep_assoc] at hm
  change k1aHideMem _ at hm; c0_hsteps_nogrp
  dsimp only [k1aHideMem] at hm
  refine wp_load_array (t := i32) (i := 21) (by decide) ?_ ?_ hm ?_
  · rfl
  · omega
  rw [h21]; change k1aHideMem _ at hm; c0_hsteps_nogrp
  dsimp only [k1aHideMem] at hm
  refine wp_load_array (t := i32) (i := 23) (by decide) ?_ ?_ hm ?_
  · rfl
  · omega
  rw [h23]; change k1aHideMem _ at hm; c0_hsteps_nogrp
  dsimp only [k1aHideMem] at hm
  refine wp_load_array (t := i32) (i := 2) (by decide) ?_ ?_ hm ?_
  · rfl
  · omega
  rw [h2]; change k1aHideMem _ at hm; c0_hsteps_nogrp
  dsimp only [k1aHideMem] at hm
  rw [k1a_pull6] at hm
  rw [hptr_co]
  refine wp_load_array (t := i32) (by decide) hptr_co_cid hcid_co hm ?_
  rw [← k1a_pull6] at hm; change k1aHideMem _ at hm; c0_hsteps_nogrp
  dsimp only [k1aHideMem] at hm
  rw [k1a_pull7] at hm
  rw [hptr_cs]
  refine wp_load_array (t := i32) (by decide) hptr_cs_cid hcid_cs hm ?_
  rw [← k1a_pull7] at hm; change k1aHideMem _ at hm; c0_hsteps_nogrp
  dsimp only [k1aHideMem] at hm
  refine wp_load_array (t := i32) (i := 17) (by decide) ?_ ?_ hm ?_
  · rfl
  · omega
  rw [h17]; change k1aHideMem _ at hm; c0_hsteps_nogrp
  dsimp only [k1aHideMem] at hm
  refine wp_load_array (t := i32) (i := 16) (by decide) ?_ ?_ hm ?_
  · rfl
  · omega
  rw [h16]; change k1aHideMem _ at hm; c0_hsteps_nogrp
  dsimp only [k1aHideMem] at hm
  refine wp_load_array (t := i32) (i := 20) (by decide) ?_ ?_ hm ?_
  · rfl
  · omega
  rw [h20]; change k1aHideMem _ at hm; c0_hsteps_nogrp
  dsimp only [k1aHideMem] at hm
  refine wp_load_array (t := i32) (i := 28) (by decide) ?_ ?_ hm ?_
  · rfl
  · omega
  rw [h28]; change k1aHideMem _ at hm; c0_hsteps_nogrp
  dsimp only [k1aHideMem] at hm
  refine wp_load_array (t := i32) (i := 13) (by decide) ?_ ?_ hm ?_
  · rfl
  · omega
  rw [h13]; change k1aHideMem _ at hm; c0_hsteps_nogrp
  dsimp only [k1aHideMem] at hm
  refine wp_load_array (t := i32) (i := 14) (by decide) ?_ ?_ hm ?_
  · rfl
  · omega
  rw [h14]; change k1aHideMem _ at hm; c0_hsteps_nogrp
  dsimp only [k1aHideMem] at hm
  rw [hptr_lv, hptr_rs, hptr_fl, hptr_an, hptr_kl, hptr_ar]
  refine wp_join_state (ts := [i32]) (α := KittenState)
    (fun s => (s.hdrTail[3]?.getD 0#32, ()))
    (fun s m1 => s = st0 ∧ K1AnaMem E kPtr (k1AnaMemState ks s) R m1) ?_ ?_
  · rintro Jpro _ m1 ⟨rfl, hm1⟩
    rw [Blocks.get_here]
    change k1aHideMem _ at hm1; c0_hsteps_nogrp
    dsimp only [k1aHideMem] at hm1
    refine wp_while_state (ts := [i32, i32, i32, i32, i32])
      (α := BitVec 32 × KittenState)
      (fun st => (st.2.nana, st.2.nkl, st.2.openCnt, st.2.hdrTail[3]?.getD 0#32,
        st.1, ()))
      (fun st => sz.toNat - st.1.toNat)
      (fun st m' =>
        st.1.toNat ≤ sz.toNat ∧
        st.2 = k1AnaPrefix E skip_v st0 off.toNat st.1.toNat ∧
        K1AnaMem E kPtr (k1AnaMemState ks st.2) R m')
      ?_ ?_
    · intro L1 hL
      have hm1' := k1_ana_mem_cast (st1 := st0) (st2 := k1AnaPrefix E skip_v st0 off.toNat 0)
        rfl hm1
      have hst0_na : ks.nana = st0.nana := by dsimp only [st0]; rw [hst0_fr]
      have hst0_nk : ks.nkl = st0.nkl := by dsimp only [st0]; rw [hst0_fr]
      have hst0_op : ks.openCnt = st0.openCnt := by dsimp only [st0]; rw [hst0_fr]
      dsimp only [wp, vals, Arg.val]
      rw [hst0_na, hst0_nk, hst0_op, show (0 : BitVec 32) = 0#32 from rfl]
      exact hL (0#32, st0) m1 ⟨Nat.zero_le _, rfl, hm1'⟩
    · rintro L1 ⟨i, st⟩ m'' ⟨hi_le, hst, hm''⟩ ih
      rw [Blocks.get_here]
      dsimp only at hi_le hst hm'' ⊢
      c0_hstep
      refine wp_jnz_of (fun hi_lt_c => ?_) (fun hi_ge_c => ?_)
      · try simp only [Arg.val_var] at hi_lt_c
        c0_cond hi_lt_c
        have hi_lt : i.toNat < sz.toNat := by assumption
        change k1aHideMem _ at hm''; c0_hsteps_nogrp; dsimp only [k1aHideMem] at hm''
        exact k1_ana_step L1 hE hac.2 (kittenSub_mv32_toNat hE) hi_lt hst hsh0
          hfr0_eq (by rw [hfr0_eq.2.2.1]; exact hspan)
          (by rw [hfr0_eq.2.2.1]; exact hal)
          (by rw [hfr0_eq.2.2.2.2.2.2.1]; exact hinv.acap_eq)
          hlvl_nz hnant_0 (har0_lit i.toNat hi_lt)
          (by rw [hfr0_eq.2.2.2.1]; exact hnv) hm'' ih
      · try simp only [Arg.val_var] at hi_ge_c
        c0_cond hi_ge_c
        have hi_eq : i.toNat = sz.toNat := by
          have hc : ¬ i.toNat < sz.toNat := by assumption
          omega
        have hkh_st : (kittenHdrWords (k1AnaMemState ks st)).length = 32 :=
          kittenHdrWords_length hsh.hdrTail_len
        have hht_st : st.hdrTail = ks.hdrTail.set 3 (st.hdrTail[3]?.getD 0#32) := by
          rw [hst]; exact k1_anaPrefix_hdrTail hsh.hdrTail_len hht0 i.toNat
        exact k1_ana_exit hkh_st hsh.hdrTail_len hht_st hm'' fun mFin hmFin' => by
          have ⟨hinv0, hp0, htl0, hfl0, hres0⟩ :=
            k1AnaPrologue_preserves hE hinv hcid
          have hst0_nv : st0.nv = ks.nv := by dsimp only [st0]; rw [hst0_fr]
          have hst0_nc : st0.nc = ks.nc := by dsimp only [st0]; rw [hst0_fr]
          have hst0_la : st0.lvlArr = ks.lvlArr := by dsimp only [st0]; rw [hst0_fr]
          have hst0_lv : st0.lvl = ks.lvl := by dsimp only [st0]; rw [hst0_fr]
          have hst0_co_arr : st0.clOff = ks.clOff := by dsimp only [st0]; rw [hst0_fr]
          have hst0_cs_arr : st0.clSz = ks.clSz := by dsimp only [st0]; rw [hst0_fr]
          have hst0_va : st0.vals = ks.vals := by dsimp only [st0]; rw [hst0_fr]
          have hst0_tr : st0.trl = ks.trl := by dsimp only [st0]; rw [hst0_fr]
          have hst0_fl : st0.flags = ks.flags := by dsimp only [st0]; rw [hst0_fr]
          have hst0_al : st0.alen = ks.alen := by dsimp only [st0]; rw [hst0_fr]
          have hst0_ar : ∀ j < ks.alen.toNat, st0.arena[j]? = ks.arena[j]? := fun j hj => by
            dsimp only [st0]; rw [hst0_fr]; exact har0 j hj
          have hvdec0 : ∃ v_dec < st0.nv.toNat, st0.lvlArr[v_dec]?.getD 0#32 = st0.lvl := by
            rw [hst0_nv, hst0_la, hst0_lv]; exact hvdec
          have hco0 : kittenClauseOff st0 cid.toNat = kittenClauseOff ks cid.toNat := by
            unfold kittenClauseOff; rw [hst0_co_arr]
          have hcs0 : kittenClauseSize st0 cid.toNat = kittenClauseSize ks cid.toNat := by
            unfold kittenClauseSize; rw [hst0_cs_arr]
          have hcl0 : kittenClauseLits st0 cid.toNat = kittenClauseLits ks cid.toNat :=
            k1a_clauseLits_eq_of_arena_prefix hst0_co_arr hst0_cs_arr hst0_ar
              (by rw [hsh0.arena_len]; exact Nat.le_trans hwf.1 hal) hbd hwf.1
          have hlits0 : ∀ l ∈ kittenClauseLits st0 cid.toNat, l / 2 ≠ skip_v.toNat →
              st0.vals[l]? = some 2#8 ∧
              (st0.lvlArr[l / 2]?.getD 0#32 = st0.lvl →
                ∃ j < idx, (st0.trl[j]?.getD 0#32).toNat = l ^^^ 1) := by
            rw [hcl0, hst0_va, hst0_la, hst0_lv, hst0_tr]; exact hlits
          have hskip0 : skip_v ≠ 0xFFFFFFFF#32 →
              ∃ l ∈ kittenClauseLits st0 cid.toNat, l / 2 = skip_v.toNat ∧
                (∀ l' ∈ kittenClauseLits st0 cid.toNat, l' / 2 = skip_v.toNat → l' = l) ∧
                (st0.flags[skip_v.toNat]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
                st0.lvlArr[skip_v.toNat]?.getD 0#32 = st0.lvl ∧
                kittenSemEntails P ((l ^^^ 1) :: kittenResolventLits st0 idx) := by
            intro hne
            obtain ⟨l, hl, hlv, huniq, hfl_s, hlvl_s, hent_s⟩ := hskip hne
            refine ⟨l, hcl0 ▸ hl, hlv, fun l' hl' => huniq l' (hcl0 ▸ hl'),
              by rw [hst0_fl]; exact hfl_s,
              by rw [hst0_la, hst0_lv]; exact hlvl_s, ?_⟩
            intro β hP
            obtain ⟨x, hx, hxsat⟩ := (Ref.clause_sat_cnfClause_iff β _).mp (hent_s β hP)
            rcases List.mem_cons.mp hx with rfl | hx_old
            · exact (Ref.clause_sat_cnfClause_iff β _).mpr ⟨l ^^^ 1, List.mem_cons_self, hxsat⟩
            · exact (Ref.clause_sat_cnfClause_iff β _).mpr
                ⟨x, List.mem_cons_of_mem _ (hres0 x hx_old), hxsat⟩
          have hent := k1AnaPrefix_entails hE hinv0 (by rw [hst0_nc]; exact hcid)
            hvdec0 hlits0 hskip0
          have hst_fin : st = k1AnaPrefix E skip_v st0 (kittenClauseOff st0 cid.toNat)
              (kittenClauseSize st0 cid.toNat) := by
            rw [hst, hi_eq, hco0, hcs0, ← hsz_nat]
            simp only [off, kittenClauseOff, List.getElem?_eq_getElem hcid_co,
              Option.getD_some]
          rw [hst_fin] at hmFin'
          refine hQ _ _ ⟨hent.1, kittenAnaPreserved_trans hp0 hent.2.1,
            kittenTailEq_trans htl0 hent.2.2.1, hent.2.2.2.1,
            fun v hv hfl => hent.2.2.2.2 v (by rw [hst0_nv]; exact hv)
              (hfl0 v hv hfl)⟩ hmFin'
  · intro Jpro hJpro
    have hnant_ks := hinv.nant_le
    have hal_na32 : (ks.alen + (ks.hdrTail[3]?.getD 0#32)).toNat =
        ks.alen.toNat + (ks.hdrTail[3]?.getD 0#32).toNat := by
      unfold Ref.dimacsBound at hac
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    c0_let_simp
    refine wp_jnz_of (fun hal_na_c => ?_) (fun hal_ge_c => ?_)
    · try simp only [Arg.val_var] at hal_na_c
      c0_cond hal_na_c
      have hal_na : ks.alen.toNat + (ks.hdrTail[3]?.getD 0#32).toNat < E.acap := by
        have hc : (ks.alen + (ks.hdrTail[3]?.getD 0#32)).toNat < ks.acap.toNat := by assumption
        rwa [hal_na32, hac_ks] at hc
      have har_len : ks.alen.toNat + (ks.hdrTail[3]?.getD 0#32).toNat <
          ks.arena.length := by rw [hsh.arena_len]; exact hal_na
      c0_let_simp
      have hptr_ar_pro :
          (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oArena) +
            BitVec.setWidth 64 (ks.alen + (ks.hdrTail[3]?.getD 0#32)) * 4#64)).val =
          (kPtr + BitVec.ofNat 64 (4 * E.oArena)) +
            BitVec.ofNat 64 (i32.bytes * (ks.alen.toNat + (ks.hdrTail[3]?.getD 0#32).toNat)) := by
        simp only [Arg.val, h4b]; congr 1; apply BitVec.eq_of_toNat_eq
        unfold Ref.dimacsBound at hac
        simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hal_na32]; omega
      rw [k1a_pull8] at hm
      refine wp_store_array (by decide) hptr_ar_pro har_len hm fun mAr hmAr => ?_
      rw [← k1a_pull8] at hmAr
      c0_let_simp
      have hst0_eq : st0 =
          { ks with
            arena := ks.arena.set
              (ks.alen.toNat + (ks.hdrTail[3]?.getD 0#32).toNat) cid
            hdrTail := ks.hdrTail.set 3 ((ks.hdrTail[3]?.getD 0#32) + 1#32) } := by
        dsimp only [st0, k1AnaPrologue]; exact k1a_ite_t hal_na
      have hm1 : K1AnaMem E kPtr (k1AnaMemState ks st0) R mAr := by
        rw [hst0_eq]; dsimp only [k1AnaMemState, K1AnaMem]; exact hmAr
      have hht_eq : st0.hdrTail[3]?.getD 0#32 =
          (ks.hdrTail[3]?.getD 0#32) + 1#32 := by
        rw [hst0_eq]
        have hlen : 3 < ks.hdrTail.length := by rw [hsh.hdrTail_len]; omega
        rw [List.getElem?_set_self hlen, Option.getD_some]
      change Jpro _ mAr
      rw [show ks.hdrTail[3]?.getD 0#32 + 1 = st0.hdrTail[3]?.getD 0#32 from hht_eq.symm]
      exact hJpro st0 mAr ⟨rfl, hm1⟩
    · try simp only [Arg.val_var] at hal_ge_c
      c0_cond hal_ge_c
      have hal_ge : ¬ ks.alen.toNat + (ks.hdrTail[3]?.getD 0#32).toNat < E.acap := by
        have hc : ¬ (ks.alen + (ks.hdrTail[3]?.getD 0#32)).toNat < ks.acap.toNat := by assumption
        rwa [hal_na32, hac_ks] at hc
      have hst0_eq : st0 = ks := by
        dsimp only [st0, k1AnaPrologue]; exact k1a_ite_f hal_ge
      change Jpro _ m
      rw [show ks.hdrTail[3]?.getD 0#32 = st0.hdrTail[3]?.getD 0#32 from by rw [hst0_eq]]
      exact hJpro st0 m ⟨rfl, by rw [hst0_eq]; exact hm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
