module

public import RegexC0.Specs
import RegexC0.Lemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# `RegexC0.Proofs.Node`: `rx_node` satisfies `nodeSpec`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace RegexC0

open Std LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 RegexSpec
open scoped LeanQbe.T.FC

/-! ## Word-list helpers -/

private theorem getD_set_ne {l : List (BitVec 64)} {i j : Nat} {v : BitVec 64} (h : i ≠ j) :
    (l.set i v).getD j 0#64 = l.getD j 0#64 := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem getD_set_eq {l : List (BitVec 64)} {i : Nat} {v : BitVec 64} (h : i < l.length) :
    (l.set i v).getD i 0#64 = v := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem getD_of_getElem {ws : List (BitVec 64)} {i j : Nat} {h : i < ws.length}
    {v : BitVec 64} (hv : ws[i] = v) (hij : i = j) : ws.getD j 0#64 = v := by
  subst hij; simp [List.getD_eq_getElem?_getD, h, hv]

private theorem toNat_and_le (x y : BitVec 64) : (x &&& y).toNat ≤ y.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_right

private theorem bit_of {w : BitVec 64} {c : Bool} (h : w.toNat = if c then 1 else 0) :
    w = if c then 1#64 else 0#64 := by
  cases c <;> apply BitVec.eq_of_toNat_eq <;> simp_all

/-- The nullable word of an existing node, as a `0`/`1` word. -/
private theorem nulw {ws : List (BitVec 64)} {n cap : Nat} (har : ArenaOk ws n cap) {i j : Nat}
    {h : i < ws.length} (hj : j < n) (hij : i = 4 * j + 3) :
    ws[i] = if (den ws j).nullable then 1#64 else 0#64 := by
  have := (har.nodes j hj).nul
  subst hij
  apply bit_of
  rw [← this]; simp [wd, List.getD_eq_getElem?_getD, h]

private theorem idx3 {n cap : Nat} {x : BitVec 64} (hx : x.toNat < n) (hn : n ≤ cap)
    (hc : cap < 2 ^ 40) : ((4#64 * x + 3#64) * 8#64).toNat / 8 = 4 * x.toNat + 3 := by
  bv_omega

private theorem nul_and {ws : List (BitVec 64)} {n cap : Nat} (har : ArenaOk ws n cap)
    {x y : BitVec 64} {hi hj} (hx : x.toNat < n) (hy : y.toNat < n) :
    (ws[((4#64 * x + 3#64) * 8#64).toNat / 8]'hi &&& ws[((4#64 * y + 3#64) * 8#64).toNat /
        8]'hj).toNat =
      if ((den ws x.toNat).nullable && (den ws y.toNat).nullable) then 1 else 0 := by
  rw [nulw har hx (idx3 hx har.le_cap har.cap_lt), nulw har hy (idx3 hy har.le_cap har.cap_lt)]
  cases (den ws x.toNat).nullable <;> cases (den ws y.toNat).nullable <;> rfl

private theorem nul_or {ws : List (BitVec 64)} {n cap : Nat} (har : ArenaOk ws n cap)
    {x y : BitVec 64} {hi hj} (hx : x.toNat < n) (hy : y.toNat < n) :
    (ws[((4#64 * x + 3#64) * 8#64).toNat / 8]'hi ||| ws[((4#64 * y + 3#64) * 8#64).toNat /
        8]'hj).toNat =
      if ((den ws x.toNat).nullable || (den ws y.toNat).nullable) then 1 else 0 := by
  rw [nulw har hx (idx3 hx har.le_cap har.cap_lt), nulw har hy (idx3 hy har.le_cap har.cap_lt)]
  cases (den ws x.toNat).nullable <;> cases (den ws y.toNat).nullable <;> rfl

private theorem nul_not {ws : List (BitVec 64)} {n cap : Nat} (har : ArenaOk ws n cap)
    {x : BitVec 64} {hi} (hx : x.toNat < n) :
    (1#64 - ws[((4#64 * x + 3#64) * 8#64).toNat / 8]'hi).toNat =
      if (!(den ws x.toNat).nullable) then 1 else 0 := by
  rw [nulw har hx (idx3 hx har.le_cap har.cap_lt)]
  cases (den ws x.toNat).nullable <;> rfl

/-! ## Context updates -/

/-- The context after `c->h.oom = 1`. -/
private abbrev oomCx (cx : RxCtx) : RxCtx := { cx with h := { cx.h with oom := 1#64 } }

/-- The context after `c->h.n = v`. -/
private abbrev bumpCx (cx : RxCtx) (v : BitVec 64) : RxCtx := { cx with h := { cx.h with n := v } }

private theorem oom_post {cx : RxCtx} {ws hts : List (BitVec 64)} (hinv : Inv cx ws hts) :
    Inv (oomCx cx) ws hts ∧ Grows cx ws (oomCx cx) ws ∧ nOf (oomCx cx) = nOf cx ∧
      oomOf (oomCx cx) ≠ 0 :=
  ⟨⟨hinv.arena, hinv.htlen, hinv.hmask_lt, hinv.cmask_lt, hinv.tcap_lt, hinv.kcap_lt⟩,
    ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ => by simp [oomOf]⟩, rfl, by simp [oomOf]⟩

/-! ## Appending node `n` -/

private theorem nodeRE_restrict (t a b n : Nat) (d : Nat → RE) (ht : t ≤ 7)
    (hbin : (t = 3 ∨ t = 4 ∨ t = 5) → a < n ∧ b < n) (hun : (t = 6 ∨ t = 7) → a < n) :
    nodeRE t a b (fun j => if j < n then d j else .empty) = nodeRE t a b d := by
  unfold nodeRE
  split <;> (try rfl)
  all_goals first
    | (have := hbin (by omega); simp [this.1, this.2])
    | (have := hun (by omega); simp [this])

private theorem append_ok {cx : RxCtx} {ws hts hts' : List (BitVec 64)} {tag a b nul v : BitVec 64}
    {i0 i1 i2 i3 : Nat}
    (hinv : Inv cx ws hts) (ht7 : tag.toNat ≤ 7)
    (hbin : (tag.toNat = 3 ∨ tag.toNat = 4 ∨ tag.toNat = 5) → a.toNat < nOf cx ∧ b.toNat < nOf cx)
    (hun : (tag.toNat = 6 ∨ tag.toNat = 7) → a.toNat < nOf cx)
    (hlt : nOf cx < capOf cx) (hv : v.toNat = nOf cx + 1)
    (hi0 : i0 = 4 * nOf cx) (hi1 : i1 = 4 * nOf cx + 1) (hi2 : i2 = 4 * nOf cx + 2)
    (hi3 : i3 = 4 * nOf cx + 3) (htl : hts'.length = hts.length)
    (hnul : nul.toNat = if (nodeRE tag.toNat a.toNat b.toNat (den ws)).nullable then 1 else 0) :
    Inv (bumpCx cx v) ((((ws.set i0 tag).set i1 a).set i2 b).set i3 nul) hts' ∧
      Grows cx ws (bumpCx cx v) ((((ws.set i0 tag).set i1 a).set i2 b).set i3 nul) ∧
      nOf cx < nOf (bumpCx cx v) ∧
      den ((((ws.set i0 tag).set i1 a).set i2 b).set i3 nul) (nOf cx) =
        nodeRE tag.toNat a.toNat b.toNat (den ws) := by
  subst hi0 hi1 hi2 hi3
  have har := hinv.arena
  have hwl := har.len
  have hn2 := har.two_le
  have e0 : nOf (bumpCx cx v) = nOf cx + 1 := hv
  have e2 : capOf (bumpCx cx v) = capOf cx := rfl
  have e3 : hmaskOf (bumpCx cx v) = hmaskOf cx := rfl
  generalize hn : nOf cx = n at *
  generalize hw : (((ws.set (4 * n) tag).set (4 * n + 1) a).set (4 * n + 2) b).set (4 * n + 3) nul
    = ws' at *
  have hlen' : ws'.length = ws.length := by subst hw; simp
  have hget : ∀ j, ws'.getD j 0#64 =
      if j = 4 * n then tag else if j = 4 * n + 1 then a else if j = 4 * n + 2 then b
      else if j = 4 * n + 3 then nul else ws.getD j 0#64 := by
    intro j; subst hw
    have hb : 4 * n + 3 < ws.length := by omega
    by_cases h3 : 4 * n + 3 = j
    · subst h3; rw [getD_set_eq (by simp; omega)]; simp
    rw [getD_set_ne h3]
    by_cases h2 : 4 * n + 2 = j
    · subst h2; rw [getD_set_eq (by simp; omega)]; simp
    rw [getD_set_ne h2]
    by_cases h1 : 4 * n + 1 = j
    · subst h1; rw [getD_set_eq (by simp; omega)]; simp
    rw [getD_set_ne h1]
    by_cases h0 : 4 * n = j
    · subst h0; rw [getD_set_eq (by omega)]; simp
    rw [getD_set_ne h0]
    simp [Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  have hold : ∀ j, j < 4 * n → ws'.getD j 0#64 = ws.getD j 0#64 := fun j hj => by
    rw [hget]; simp [show j ≠ 4 * n by omega, show j ≠ 4 * n + 1 by omega,
      show j ≠ 4 * n + 2 by omega, show j ≠ 4 * n + 3 by omega]
  have hdold : ∀ i, i < n → den ws' i = den ws i := fun i hi =>
    den_congr ws ws' i fun j hj => hold j (by omega)
  have hwd : ∀ j, j < 4 * n → wd ws' j = wd ws j := fun j hj => by simp only [wd]; rw [hold j hj]
  have hw0 : wd ws' (4 * n) = tag.toNat := by simp only [wd]; rw [hget]; simp
  have hw1 : wd ws' (4 * n + 1) = a.toNat := by simp only [wd]; rw [hget]; simp
  have hw2 : wd ws' (4 * n + 2) = b.toNat := by simp only [wd]; rw [hget]; simp
  have hw3 : wd ws' (4 * n + 3) = nul.toNat := by simp only [wd]; rw [hget]; simp
  have hdn : den ws' n = nodeRE tag.toNat a.toNat b.toNat (den ws) := by
    rw [den_eq, hw0, hw1, hw2]
    rw [show (fun j => if j < n then den ws' j else RE.empty) =
        (fun j => if j < n then den ws j else RE.empty) from funext fun j => by
          split <;> simp_all]
    exact nodeRE_restrict _ _ _ _ _ ht7 hbin hun
  refine ⟨⟨?_, by rw [e3, htl]; exact hinv.htlen, hinv.hmask_lt, hinv.cmask_lt, hinv.tcap_lt,
    hinv.kcap_lt⟩,
    ⟨by omega, fun j hj => hold j (hn ▸ hj), hlen', rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl,
      rfl, fun h => h⟩, by omega, hdn⟩
  rw [e0, e2]
  refine ⟨by rw [hlen', hwl], by omega, by omega, har.cap_lt,
    by rw [hwd 0 (by omega)]; exact har.tag0, by rw [hwd 4 (by omega)]; exact har.tag1, ?_⟩
  intro i hi
  by_cases hin : i < n
  · have hok := har.nodes i hin
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hwd _ (by omega)]; exact hok.tag_le
    · rw [hwd _ (by omega), hwd _ (by omega), hwd _ (by omega)]; exact hok.bin
    · rw [hwd _ (by omega), hwd _ (by omega)]; exact hok.un
    · rw [hwd _ (by omega), hdold i hin]; exact hok.nul
  · have hi' : i = n := by omega
    subst hi'
    refine ⟨by rw [hw0]; exact ht7, fun h => ?_, fun h => ?_, ?_⟩
    · rw [hw0] at h; rw [hw1, hw2]; exact hbin h
    · rw [hw0] at h; rw [hw1]; exact hun h
    · rw [hw3, hdn]; exact hnul

private theorem append_post {c : BitVec 64} {R : Mem 64 → Prop}
    {Q' : BitVec 64 × PUnit → Mem 64 → Prop}
    {cx : RxCtx} {ws hts : List (BitVec 64)} {tag a b : BitVec 64}
    (hinv : Inv cx ws hts) (ht7 : tag.toNat ≤ 7)
    (hbin : (tag.toNat = 3 ∨ tag.toNat = 4 ∨ tag.toNat = 5) → a.toNat < nOf cx ∧ b.toNat < nOf cx)
    (hun : (tag.toNat = 6 ∨ tag.toNat = 7) → a.toNat < nOf cx)
    (hQ : ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' : List (BitVec 64)) (m' : Mem 64),
      Inv cx' ws' hts' → Grows cx ws cx' ws' → k.toNat < nOf cx' →
        (oomOf cx' = 0 → den ws' k.toNat = nodeRE tag.toNat a.toNat b.toNat (den ws)) →
          ctxMem c cx' ws' hts' R m' → Q' (k, PUnit.unit) m')
    {k v nul : BitVec 64} {i0 i1 i2 i3 : Nat} {hts' : List (BitVec 64)} {m' : Mem 64}
    {cx' : RxCtx}
    (hm' : (Eq (cx'.toBytes.At c) ⋆
      (array64 cx.ar ((((ws.set i0 tag).set i1 a).set i2 b).set i3 nul) ⋆
        (array64 cx.ht hts' ⋆ R))) m')
    (hcx : cx' = bumpCx cx v)
    (hk : k.toNat = nOf cx) (hlt : nOf cx < capOf cx) (hv : v.toNat = nOf cx + 1)
    (hi0 : i0 = 4 * nOf cx) (hi1 : i1 = 4 * nOf cx + 1) (hi2 : i2 = 4 * nOf cx + 2)
    (hi3 : i3 = 4 * nOf cx + 3) (htl : hts'.length = hts.length)
    (hnul : nul.toNat = if (nodeRE tag.toNat a.toNat b.toNat (den ws)).nullable then 1 else 0) :
    Q' (k, ()) m' := by
  subst hcx
  obtain ⟨h1, h2, h3, h4⟩ := append_ok hinv ht7 hbin hun hlt hv hi0 hi1 hi2 hi3 htl hnul
  exact hQ k _ _ _ m' h1 h2 (hk ▸ h3) (fun _ => hk ▸ h4) (by unfold ctxMem; framecalc using hm')

/-- `bv_omega` on the goal only (the stepped contexts carry large continuation hypotheses). -/
local fc_recipe! bvoR := "(try simp -implicitDefEqProofs only [bitvec_to_nat]) <;> omega"

private theorem ht_hit_post {c : BitVec 64} {cx : RxCtx} {ws hts : List (BitVec 64)}
    {tag a b s : BitVec 64} {R : Mem 64 → Prop} {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    {m : Mem 64} (hinv : Inv cx ws hts) (hm : ctxMem c cx ws hts R m) (hsl : s.toNat ≤ hmaskOf cx)
    (hQ : ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' : List (BitVec 64)) (m' : Mem 64),
      Inv cx' ws' hts' → Grows cx ws cx' ws' → k.toNat < nOf cx' →
        (oomOf cx' = 0 → den ws' k.toNat = nodeRE tag.toNat a.toNat b.toNat (den ws)) →
          ctxMem c cx' ws' hts' R m' → Q (k, PUnit.unit) m')
    {hs hs' hi0 hi1 hi2}
    (hkn : (2 ^ 64 - BitVec.toNat (1 : BitVec 64) +
        (hts[s.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'hs').toNat) % 2 ^ 64 < cx.h.n.toNat)
    (h0 : ws[4 % 2 ^ 64 * ((2 ^ 64 - 1 % 2 ^ 64 +
        (hts[s.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'hs').toNat) % 2 ^ 64) % 2 ^ 64 *
        (8 % 2 ^ 64) % 2 ^ 64 / 8]'hi0 = tag)
    (h1 : ws[(4 % 2 ^ 64 * ((2 ^ 64 - 1 % 2 ^ 64 +
        (hts[s.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'hs').toNat) % 2 ^ 64) + 1) % 2 ^ 64 *
        (8 % 2 ^ 64) % 2 ^ 64 / 8]'hi1 = a)
    (h2 : ws[(4 % 2 ^ 64 * ((2 ^ 64 - 1 % 2 ^ 64 +
        (hts[s.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'hs').toNat) % 2 ^ 64) + 2) % 2 ^ 64 *
        (8 % 2 ^ 64) % 2 ^ 64 / 8]'hi2 = b) :
    Q (hts[(s * 8#64).toNat / 8]'hs - 1, ()) m := by
  have hle := hinv.arena.le_cap; have hcap := hinv.arena.cap_lt; have hmk := hinv.hmask_lt
  have hsi : s.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = s.toNat := by omega
  have hsi' : (s * 8#64).toNat / 8 = s.toNat := by bv_omega
  simp only [hsi, hsi'] at hkn h0 h1 h2 ⊢
  have hk' : (hts[s.toNat]'(by omega) - 1).toNat < nOf cx := by
    have h1n : BitVec.toNat (1 : BitVec 64) = 1 := rfl
    rw [h1n] at hkn; simp -implicitDefEqProofs only [bitvec_to_nat]; change _ < cx.h.n.toNat; omega
  have hkv : (2 ^ 64 - 1 % 2 ^ 64 + (hts[s.toNat]'(by omega)).toNat) % 2 ^ 64 =
      (hts[s.toNat]'(by omega) - 1).toNat := by
    simp -implicitDefEqProofs only [bitvec_to_nat]; omega
  have g0 := getD_of_getElem h0 (j := 4 * (hts[s.toNat]'(by omega) - 1).toNat) (by omega)
  have g1 := getD_of_getElem h1 (j := 4 * (hts[s.toNat]'(by omega) - 1).toNat + 1) (by omega)
  have g2 := getD_of_getElem h2 (j := 4 * (hts[s.toNat]'(by omega) - 1).toNat + 2) (by omega)
  refine hQ _ cx ws hts m hinv (Grows.refl _ _) hk' (fun _ => ?_) hm
  rw [den_of_record ws _ (hinv.arena.nodes _ hk')]; simp only [wd, g0, g1, g2]

/-- Zero-quotation FrameCalc V2.9 proof recipe for `rx_node_wp` at any fixed tag `2..7`. -/
local fc_recipe! nodeProofR := "
  rintro mem Q X ⟨cx, ws, hts, R, hinv, ht2, ht7, hbin, hun, hm, hQ⟩
  have hwl := hinv.arena.len; have htl := hinv.htlen
  have hle := hinv.arena.le_cap; have hcap := hinv.arena.cap_lt
  have hmk := hinv.hmask_lt; have hn2 := hinv.arena.two_le
  have hn0 : cx.h.n.toNat = nOf cx := rfl
  have hc2 : cx.h.cap.toNat = capOf cx := rfl
  have hm3 : cx.h.hmask.toNat = hmaskOf cx := rfl
  unfold Func.wp rx_node_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64, i64]) (fun _ ml => ml = mem) (fun _ _ => 0)
        (fun J hJ => ?_) (fun J (_, w, _, ()) ml hi _ => ?_)
      · sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv (ts := [i64, i64])
              (fun (s, p, ()) ml => ml = mem ∧ s.toNat ≤ hmaskOf cx ∧ p.toNat ≤ hmaskOf cx + 1)
              (fun (_, p, ()) _ => hmaskOf cx + 1 - p.toNat) (fun J' hJ' => ?_)
              (fun J' (s, p, ()) ml hi ih => ?_)
            · sym => fsteps; tactic => exact ⟨rfl, hm3 ▸ toNat_and_le _ _, Nat.zero_le _⟩
            · rcases hi with ⟨rfl, hsl, hpl⟩
              sym =>
                fsteps
                all_goals tactic =>
                  first
                    | rfl
                    | exact ⟨rfl, hm3 ▸ toNat_and_le _ _, by frecipe bvoR⟩
                    | frecipe bvoR
                    | (rename_i _ _ hkn h0 h1; exact ht_hit_post hinv hm hsl hQ hkn h0 h1 hc)
      · subst hi
        sym =>
          fsteps
          · tactic =>
              subst_vars; rename_i hmf; obtain ⟨i1, g1, e0, o1⟩ := oom_post hinv
              exact hQ _ _ _ _ _ i1 g1 (by rw [e0]; frecipe bvoR) (fun h => absurd h o1)
                (by framecalc using hmf)
          all_goals tactic =>
            subst_vars; apply append_post hinv ht7 hbin hun hQ
            case hm' => assumption
            case hcx => rfl
            case hk => exact hn0
            case hlt => omega
            case hv | hi0 | hi1 | hi2 | hi3 => frecipe bvoR
            case htl => first | rfl | simp
            case hnul =>
              first
              | (simp [nodeRE, RE.nullable]; done)
              | exact (nul_and hinv.arena (hbin (by decide)).1 (hbin (by decide)).2).trans
                  (by simp [nodeRE, RE.nullable])
              | exact (nul_or hinv.arena (hbin (by decide)).1 (hbin (by decide)).2).trans
                  (by simp [nodeRE, RE.nullable])
              | exact (nul_not hinv.arena (hun (by decide))).trans
                  (by simp [nodeRE, RE.nullable])"

private theorem rx_node_wp_2 (Γ : Env) (c a b : BitVec 64) :
    ∀ m Q X, nodeSpec (c, 2#64, a, b, ()) m Q X →
      Func.wp Γ rx_node_body (c, 2#64, a, b, ()) m Q X := by frecipe nodeProofR

private theorem rx_node_wp_3 (Γ : Env) (c a b : BitVec 64) :
    ∀ m Q X, nodeSpec (c, 3#64, a, b, ()) m Q X →
      Func.wp Γ rx_node_body (c, 3#64, a, b, ()) m Q X := by frecipe nodeProofR

private theorem rx_node_wp_4 (Γ : Env) (c a b : BitVec 64) :
    ∀ m Q X, nodeSpec (c, 4#64, a, b, ()) m Q X →
      Func.wp Γ rx_node_body (c, 4#64, a, b, ()) m Q X := by frecipe nodeProofR

private theorem rx_node_wp_5 (Γ : Env) (c a b : BitVec 64) :
    ∀ m Q X, nodeSpec (c, 5#64, a, b, ()) m Q X →
      Func.wp Γ rx_node_body (c, 5#64, a, b, ()) m Q X := by frecipe nodeProofR

private theorem rx_node_wp_6 (Γ : Env) (c a b : BitVec 64) :
    ∀ m Q X, nodeSpec (c, 6#64, a, b, ()) m Q X →
      Func.wp Γ rx_node_body (c, 6#64, a, b, ()) m Q X := by frecipe nodeProofR

private theorem rx_node_wp_7 (Γ : Env) (c a b : BitVec 64) :
    ∀ m Q X, nodeSpec (c, 7#64, a, b, ()) m Q X →
      Func.wp Γ rx_node_body (c, 7#64, a, b, ()) m Q X := by frecipe nodeProofR

public theorem rx_node_wp (Γ : Env) :
    ∀ xs m Q X, nodeSpec xs m Q X → Func.wp Γ rx_node_body xs m Q X := by
  rintro ⟨c, tag, a, b, ⟨⟩⟩ mem Q X h
  have ⟨_, _, _, _, _, ht2, ht7, _⟩ := h
  have htag : tag = 2#64 ∨ tag = 3#64 ∨ tag = 4#64 ∨ tag = 5#64 ∨ tag = 6#64 ∨ tag = 7#64 := by
    bv_omega
  rcases htag with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rx_node_wp_2 Γ c a b mem Q X h
  · exact rx_node_wp_3 Γ c a b mem Q X h
  · exact rx_node_wp_4 Γ c a b mem Q X h
  · exact rx_node_wp_5 Γ c a b mem Q X h
  · exact rx_node_wp_6 Γ c a b mem Q X h
  · exact rx_node_wp_7 Γ c a b mem Q X h

end RegexC0
