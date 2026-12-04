module

public import RegexC0.Specs
import RegexC0.Lemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# `RegexC0.Proofs.Load`: `rx_load` satisfies `loadSpec`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace RegexC0

open Std LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 RegexSpec
open scoped LeanQbe.T.FC

/-! ## Word indices

`fsteps` leaves the record words as `xs[e]` with byte-offset arithmetic; these lemmas turn them
into `getD` at `3 * k`, `3 * k + 1`, `3 * k + 2`, and the `im` loads into `getD` at the child. -/

private theorem getElem_getD0 (l : List (BitVec 64)) (i : Nat) (h : i < l.length) :
    l[i] = l.getD i 0#64 := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem gN0 (l : List (BitVec 64)) (k : Nat) (hk : 3 * k < 2 ^ 60) (h) :
    l[3 % 2 ^ 64 * k % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'h = l.getD (3 * k) 0#64 := by
  rw [getElem_getD0]; congr 1; omega

private theorem gB0 (l : List (BitVec 64)) (k : BitVec 64) (hk : 3 * k.toNat < 2 ^ 60) (h) :
    l[(3#64 * k * 8#64).toNat / 8]'h = l.getD (3 * k.toNat) 0#64 := by
  rw [getElem_getD0]; congr 1; bv_omega

private theorem gB1 (l : List (BitVec 64)) (k : BitVec 64) (hk : 3 * k.toNat < 2 ^ 60) (h) :
    l[((3#64 * k + 1#64) * 8#64).toNat / 8]'h = l.getD (3 * k.toNat + 1) 0#64 := by
  rw [getElem_getD0]; congr 1; bv_omega

private theorem gB2 (l : List (BitVec 64)) (k : BitVec 64) (hk : 3 * k.toNat < 2 ^ 60) (h) :
    l[((3#64 * k + 2#64) * 8#64).toNat / 8]'h = l.getD (3 * k.toNat + 2) 0#64 := by
  rw [getElem_getD0]; congr 1; bv_omega

private theorem gW (l : List (BitVec 64)) (a : BitVec 64) (ha : a.toNat < 2 ^ 60) (h) :
    l[(a * 8#64).toNat / 8]'h = l.getD a.toNat 0#64 := by
  rw [getElem_getD0]; congr 1; bv_omega

private theorem ixW (a : BitVec 64) (h : a.toNat < 2 ^ 60) : (a * 8#64).toNat / 8 = a.toNat := by
  bv_omega

private theorem tne {T c : BitVec 64} (h : ¬T = c) : T.toNat ≠ c.toNat :=
  fun e => h (BitVec.eq_of_toNat_eq e)

/-! ## The loop invariant -/

/-- What the loop knows about the records `j < k` it has built. -/
private def Built (cx : RxCtx) (ws ims xs : List (BitVec 64)) (k : Nat) : Prop :=
  ∀ j, j < k → wd ims j < nOf cx ∧ (oomOf cx = 0 → (den ws (wd ims j)).Equiv (inRE xs j))

private theorem oom_back {cx cx' : RxCtx} {ws ws' : List (BitVec 64)} (h : Grows cx ws cx' ws')
    (h0 : oomOf cx' = 0) : oomOf cx = 0 :=
  Classical.byContradiction fun hne => h.oom hne h0

private theorem Built.step {cx cx' : RxCtx} {ws ws' ims xs : List (BitVec 64)} {k : Nat}
    {x : BitVec 64}
    (hb : Built cx ws ims xs k) (hg : Grows cx ws cx' ws') (hk : k < ims.length)
    (hx : x.toNat < nOf cx')
    (hden : oomOf cx' = 0 → (den ws' x.toNat).Equiv (inRE xs k)) :
    Built cx' ws' (ims.set k x) xs (k + 1) := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk
    have : wd (ims.set j x) j = x.toNat := by simp [wd, List.getD_eq_getElem?_getD, hk]
    rw [this]; exact ⟨hx, hden⟩
  · have : wd (ims.set k x) j = wd ims j := by
      simp [wd, List.getD_eq_getElem?_getD, Ne.symm hjk]
    rw [this]
    obtain ⟨h1, h2⟩ := hb j (by omega)
    refine ⟨Nat.lt_of_lt_of_le h1 hg.n_le, fun h0 => ?_⟩
    rw [hg.den h1]; exact h2 (oom_back hg h0)

/-- A child `a < k` of the current record, read through `im`. -/
private theorem Built.child {cx cx' : RxCtx} {ws ws' ims xs : List (BitVec 64)} {k a : Nat}
    (hb : Built cx ws ims xs k) (hg : Grows cx ws cx' ws') (ha : a < k) (h0 : oomOf cx' = 0) :
    (den ws (wd ims a)).Equiv (if a < k then inRE xs a else .empty) := by
  simp only [ha, ↓reduceIte]; exact (hb a ha).2 (oom_back hg h0)

/-! ## Arithmetic on the loop counter -/

private theorem succ_toNat {k r : BitVec 64} (h : k.toNat < r.toNat) : (k + 1).toNat =
    k.toNat + 1 := by
  bv_omega

private theorem ixR (r : BitVec 64) (h0 : r.toNat ≠ 0) (h : r.toNat < 2 ^ 60) :
    ((r - 1#64) * 8#64).toNat / 8 = r.toNat - 1 := by bv_omega


/-! ## What each record denotes -/

private theorem sem_bin {cx cx' : RxCtx} {ws ws' ims xs : List (BitVec 64)} {k : Nat}
    {x : BitVec 64}
    (hb : Built cx ws ims xs k) (hg : Grows cx ws cx' ws') (t : Nat) (htw : wd xs (3 * k) = t)
    (ht : t = 3 ∨ t = 4 ∨ t = 5) (ha : wd xs (3 * k + 1) < k) (hb' : wd xs (3 * k + 2) < k)
    (hpost : oomOf cx' = 0 → (den ws' x.toNat).Equiv
      (nodeRE t (wd ims (wd xs (3 * k + 1))) (wd ims (wd xs (3 * k + 2))) (den ws))) :
    oomOf cx' = 0 → (den ws' x.toNat).Equiv (inRE xs k) := by
  intro h0
  have e1 := hb.child hg ha h0
  have e2 := hb.child hg hb' h0
  refine (hpost h0).trans ?_
  rw [inRE_eq, htw]
  rcases ht with rfl | rfl | rfl
  · exact RE.Equiv.cat e1 e2
  · exact RE.Equiv.alt e1 e2
  · exact RE.Equiv.inter e1 e2

private theorem sem_un {cx cx' : RxCtx} {ws ws' ims xs : List (BitVec 64)} {k : Nat} {x : BitVec 64}
    (hb : Built cx ws ims xs k) (hg : Grows cx ws cx' ws') (t : Nat) (htw : wd xs (3 * k) = t)
    (ht : t = 6 ∨ t = 7) (ha : wd xs (3 * k + 1) < k)
    (hpost : oomOf cx' = 0 → (den ws' x.toNat).Equiv
      (nodeRE t (wd ims (wd xs (3 * k + 1))) 0 (den ws))) :
    oomOf cx' = 0 → (den ws' x.toNat).Equiv (inRE xs k) := by
  intro h0
  have e1 := hb.child hg ha h0
  refine (hpost h0).trans ?_
  rw [inRE_eq, htw]
  rcases ht with rfl | rfl
  · exact RE.Equiv.compl e1
  · exact RE.Equiv.star e1


private theorem mem_ac {c tb inp im : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {cx : RxCtx} {ws hts tbs xs ims : List (BitVec 64)}
    (h : ctxMem c cx ws hts (array64 tb tbs ⋆ array64 inp xs ⋆ array64 im ims ⋆ R) m) :
    ctxMem c cx ws hts (array64 tb tbs ⋆ (array64 inp xs ⋆ array64 im ims ⋆ R)) m := by
  unfold ctxMem at *; framecalc

/-- One iteration re-establishes the loop invariant after `im[k] = x`. -/
private theorem inv_next {c tb inp im : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {cx cx' cx2 : RxCtx} {ws ws' ws2 hts2 tbs tbs2 ims ims' xs pk : List (BitVec 64)}
        {k r x : BitVec 64} {j : Nat}
    (hi : Inv cx2 ws2 hts2) (hg : Grows cx ws cx' ws') (hg2 : Grows cx' ws' cx2 ws2)
    (htb : tbs2.length = tbs.length) (himl : ims'.length = ims.length) (hlt : k.toNat < r.toNat)
    (hrl : r.toNat ≤ ims.length) (hb : Built cx' ws' ims' xs k.toNat)
    (hx : x.toNat < nOf cx2) (hden : oomOf cx2 = 0 → (den ws2 x.toNat).Equiv (inRE xs k.toNat))
    (hpk : pk = ims'.set j x) (hj : j = k.toNat)
    (hm : ctxMem c cx2 ws2 hts2 (array64 tb tbs2 ⋆ array64 inp xs ⋆ array64 im pk ⋆ R) m) :
    ∃ (cx' : RxCtx) (ws' hts' tbs' ims' : List (BitVec 64)),
      Inv cx' ws' hts' ∧ Grows cx ws cx' ws' ∧ tbs'.length = tbs.length ∧
      ims'.length = ims.length ∧ (k + 1).toNat ≤ r.toNat ∧
      Built cx' ws' ims' xs (k + 1).toNat ∧
      ctxMem c cx' ws' hts' (array64 tb tbs' ⋆ array64 inp xs ⋆ array64 im ims' ⋆ R) m := by
  subst hj
  subst hpk
  refine ⟨cx2, ws2, hts2, tbs2, _, hi, hg.trans hg2, htb, by simp [himl], ?_, ?_, hm⟩
  · rw [succ_toNat hlt]; omega
  · rw [succ_toNat hlt]
    exact hb.step hg2 (by omega) hx hden

private theorem mem_ac' {c tb inp im : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {cx : RxCtx} {ws hts tbs xs ims : List (BitVec 64)}
    (h : ctxMem c cx ws hts (array64 tb tbs ⋆ (array64 inp xs ⋆ array64 im ims ⋆ R)) m) :
    ctxMem c cx ws hts (array64 tb tbs ⋆ array64 inp xs ⋆ array64 im ims ⋆ R) m := by
  unfold ctxMem at *; framecalc

/-! ## The value of the current record

`Good … k x m`: from the loop state `cx' ws' tbs' ims'`, the arena grew to a state in which `x`
is a node for record `k`, and `m` holds that state. -/

private def Good (c tb inp im : BitVec 64) (R : Mem 64 → Prop)
    (cx' : RxCtx) (ws' tbs' ims' xs : List (BitVec 64)) (k : Nat) (x : BitVec 64)
        (m : Mem 64) : Prop :=
  ∃ (cx2 : RxCtx) (ws2 hts2 tbs2 : List (BitVec 64)), Inv cx2 ws2 hts2 ∧ Grows cx' ws' cx2 ws2 ∧
    tbs2.length = tbs'.length ∧ x.toNat < nOf cx2 ∧
    (oomOf cx2 = 0 → (den ws2 x.toNat).Equiv (inRE xs k)) ∧
    ctxMem c cx2 ws2 hts2 (array64 tb tbs2 ⋆ array64 inp xs ⋆ array64 im ims' ⋆ R) m

/-- The join-point invariant after the `c`-th tag test: records with tag `t ≤ c` have their
value, the others have not touched memory yet. -/
private def JP (G : BitVec 64 → Mem 64 → Prop) (ml : Mem 64) (t c : Nat) (x : BitVec 64)
    (m : Mem 64) : Prop :=
  (t ≤ c → G x m) ∧ (c < t → m = ml)

private theorem JP.skip {G : BitVec 64 → Mem 64 → Prop} {ml m : Mem 64} {t c : Nat} {x : BitVec 64}
    (h : JP G ml t c x m) (hne : t ≠ c + 1) : JP G ml t (c + 1) x m :=
  ⟨fun h1 => h.1 (by omega), fun h1 => h.2 (by omega)⟩

private theorem JP.take {G : BitVec 64 → Mem 64 → Prop} {ml m : Mem 64} {t c : Nat} {x : BitVec 64}
    (ht : t = c + 1) (hg : G x m) : JP G ml t (c + 1) x m :=
  ⟨fun _ => hg, fun h => absurd ht (by omega)⟩

/-! ## The calls, one lemma per record tag -/

section calls

variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {c tb inp im : BitVec 64}
  {R : Mem 64 → Prop} {ml : Mem 64} {cx' : RxCtx} {ws' hts' tbs' ims' xs : List
      (BitVec 64)} {k : Nat}
  {A B : BitVec 64} {kk : Tup Val [i64] → Expr Val Cont rs}

private theorem call_node (hNode : Γ.Has "rx_node" nodeSpec) (hinv' : Inv cx' ws' hts')
    (htw : wd xs (3 * k) = 2) (hAe : xs.getD (3 * k + 1) 0#64 = A)
    (hBe : xs.getD (3 * k + 2) 0#64 = B)
    (hml : ctxMem c cx' ws' hts' (array64 tb tbs' ⋆ array64 inp xs ⋆ array64 im ims' ⋆ R) ml)
    (hk : ∀ x m, Good c tb inp im R cx' ws' tbs' ims' xs k x m → wp Γ Q X (kk (x, ())) m) :
    wp Γ Q X (.call "rx_node" (as := [i64, i64, i64, i64]) (bs := [i64])
      (Arg.var c, Arg.imm 2, Arg.var A, Arg.var B, ()) kk) ml := by
  subst hAe hBe
  refine wp_call_of_spec _ _ (hNode _ _ _ _ ⟨cx', ws', hts', _, hinv', by decide, by decide,
    fun h => absurd h (by decide), fun h => absurd h (by decide), hml, ?_⟩)
  intro x cx2 ws2 hts2 m2 hinv2 hgr2 hx hden hm2
  exact hk x m2 ⟨cx2, ws2, hts2, tbs', hinv2, hgr2, rfl, hx,
    fun h => by rw [hden h, inRE_eq, htw]; exact RE.Equiv.refl _, hm2⟩

private theorem call_cat (hCat : Γ.Has "rx_cat" catSpec) (hinv' : Inv cx' ws' hts')
    (hb : Built cx' ws' ims' xs k) (htw : wd xs (3 * k) = 3)
    (hAe : xs.getD (3 * k + 1) 0#64 = A) (hBe : xs.getD (3 * k + 2) 0#64 = B)
    (hAk : A.toNat < k) (hBk : B.toNat < k)
    (hml : ctxMem c cx' ws' hts' (array64 tb tbs' ⋆ array64 inp xs ⋆ array64 im ims' ⋆ R) ml)
    (hk : ∀ x m, Good c tb inp im R cx' ws' tbs' ims' xs k x m → wp Γ Q X (kk (x, ())) m) :
    wp Γ Q X (.call "rx_cat" (as := [i64, i64, i64]) (bs := [i64])
      (Arg.var c, Arg.var (ims'.getD A.toNat 0#64),
        Arg.var (ims'.getD B.toNat 0#64), ()) kk) ml := by
  subst hAe hBe
  refine wp_call_of_spec _ _ (hCat _ _ _ _ ⟨cx', ws', hts', _, hinv',
    (hb _ hAk).1, (hb _ hBk).1, hml, ?_⟩)
  intro x cx2 ws2 hts2 m2 hinv2 hgr2 hx hden hm2
  exact hk x m2 ⟨cx2, ws2, hts2, tbs', hinv2, hgr2, rfl, hx,
    sem_bin hb hgr2 3 htw (Or.inl rfl) hAk hBk hden, hm2⟩

private theorem call_ac (hAc : Γ.Has "rx_ac" acSpec) (hinv' : Inv cx' ws' hts')
    (htb : tbs'.length = tcapOf cx') (htbx : cx'.tb = tb) (hb : Built cx' ws' ims' xs k)
        (op : BitVec 64)
    (hop : op.toNat = 4 ∨ op.toNat = 5) (htw : wd xs (3 * k) = op.toNat)
    (hAe : xs.getD (3 * k + 1) 0#64 = A) (hBe : xs.getD (3 * k + 2) 0#64 = B)
    (hAk : A.toNat < k) (hBk : B.toNat < k)
    (hml : ctxMem c cx' ws' hts' (array64 tb tbs' ⋆ array64 inp xs ⋆ array64 im ims' ⋆ R) ml)
    (hk : ∀ x m, Good c tb inp im R cx' ws' tbs' ims' xs k x m → wp Γ Q X (kk (x, ())) m) :
    wp Γ Q X (.call "rx_ac" (as := [i64, i64, i64, i64]) (bs := [i64])
      (Arg.var c, Arg.imm op,
        Arg.var (ims'.getD A.toNat 0#64), Arg.var (ims'.getD B.toNat 0#64), ()) kk) ml := by
  subst hAe hBe
  refine wp_call_of_spec _ _ (hAc _ _ _ _ ⟨cx', ws', hts', tbs',
    array64 inp xs ⋆ array64 im ims' ⋆ R, hinv', htb, hop, (hb _ hAk).1, (hb _ hBk).1,
    by rw [htbx]; exact mem_ac hml, ?_⟩)
  intro x cx2 ws2 hts2 tbs2 m2 hinv2 hgr2 htb2 hx hden hm2
  rw [hgr2.tb, htbx] at hm2
  exact hk x m2 ⟨cx2, ws2, hts2, tbs2, hinv2, hgr2, htb2, hx,
    sem_bin hb hgr2 op.toNat htw (by omega) hAk hBk hden, mem_ac' hm2⟩

private theorem call_compl (hCompl : Γ.Has "rx_compl" complSpec) (hinv' : Inv cx' ws' hts')
    (hb : Built cx' ws' ims' xs k) (htw : wd xs (3 * k) = 6)
    (hAe : xs.getD (3 * k + 1) 0#64 = A) (hAk : A.toNat < k)
    (hml : ctxMem c cx' ws' hts' (array64 tb tbs' ⋆ array64 inp xs ⋆ array64 im ims' ⋆ R) ml)
    (hk : ∀ x m, Good c tb inp im R cx' ws' tbs' ims' xs k x m → wp Γ Q X (kk (x, ())) m) :
    wp Γ Q X (.call "rx_compl" (as := [i64, i64]) (bs := [i64])
      (Arg.var c, Arg.var (ims'.getD A.toNat 0#64), ()) kk) ml := by
  subst hAe
  refine wp_call_of_spec _ _ (hCompl _ _ _ _ ⟨cx', ws', hts', _, hinv', (hb _ hAk).1, hml, ?_⟩)
  intro x cx2 ws2 hts2 m2 hinv2 hgr2 hx hden hm2
  exact hk x m2 ⟨cx2, ws2, hts2, tbs', hinv2, hgr2, rfl, hx,
    sem_un hb hgr2 6 htw (Or.inl rfl) hAk hden, hm2⟩

private theorem call_star (hStar : Γ.Has "rx_star" starSpec) (hinv' : Inv cx' ws' hts')
    (hb : Built cx' ws' ims' xs k) (htw : wd xs (3 * k) = 7)
    (hAe : xs.getD (3 * k + 1) 0#64 = A) (hAk : A.toNat < k)
    (hml : ctxMem c cx' ws' hts' (array64 tb tbs' ⋆ array64 inp xs ⋆ array64 im ims' ⋆ R) ml)
    (hk : ∀ x m, Good c tb inp im R cx' ws' tbs' ims' xs k x m → wp Γ Q X (kk (x, ())) m) :
    wp Γ Q X (.call "rx_star" (as := [i64, i64]) (bs := [i64])
      (Arg.var c, Arg.var (ims'.getD A.toNat 0#64), ()) kk) ml := by
  subst hAe
  refine wp_call_of_spec _ _ (hStar _ _ _ _ ⟨cx', ws', hts', _, hinv', (hb _ hAk).1, hml, ?_⟩)
  intro x cx2 ws2 hts2 m2 hinv2 hgr2 hx hden hm2
  exact hk x m2 ⟨cx2, ws2, hts2, tbs', hinv2, hgr2, rfl, hx,
    sem_un hb hgr2 7 htw (Or.inr rfl) hAk hden, hm2⟩

end calls

public theorem rx_load_wp (Γ : Env) (hNode : Γ.Has "rx_node" nodeSpec)
    (hCat : Γ.Has "rx_cat" catSpec)
    (hAc : Γ.Has "rx_ac" acSpec) (hCompl : Γ.Has "rx_compl" complSpec)
    (hStar : Γ.Has "rx_star" starSpec) :
    ∀ xs m Q X, loadSpec xs m Q X → Func.wp Γ rx_load_body xs m Q X := by
  rintro ⟨c, inp, r, im, ⟨⟩⟩ mem Q X
    ⟨cx, ws, hts, tbs, xs, ims, R, hinv, htbl, hxl, himl, hx60, him60, hm, hQ⟩
  obtain ⟨tb, htbe⟩ : ∃ tb, cx.tb = tb := ⟨_, rfl⟩
  rw [htbe] at hm
  have l1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have l2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have l3 : BitVec.toNat (3 : BitVec 64) = 3 := rfl
  have l4 : BitVec.toNat (4 : BitVec 64) = 4 := rfl
  have l6 : BitVec.toNat (6 : BitVec 64) = 6 := rfl
  have l5 : BitVec.toNat (5 : BitVec 64) = 5 := rfl
  have l7 : BitVec.toNat (7 : BitVec 64) = 7 := rfl
  unfold Func.wp rx_load_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (k, ()) ml => ∃ (cx' : RxCtx) (ws' hts' tbs' ims' : List (BitVec 64)),
          Inv cx' ws' hts' ∧ Grows cx ws cx' ws' ∧ tbs'.length = tbs.length ∧
          ims'.length = ims.length ∧ k.toNat ≤ r.toNat ∧
          Built cx' ws' ims' xs k.toNat ∧
          ctxMem c cx' ws' hts' (array64 tb tbs' ⋆ array64 inp xs ⋆ array64 im ims' ⋆ R) ml)
        (fun (k, ()) _ => r.toNat - k.toNat) (fun J hJ => ?_) (fun J (k, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨cx, ws, hts, tbs, ims, hinv, Grows.refl _ _, rfl, rfl, Nat.zero_le _,
            fun j hj => absurd hj (Nat.not_lt_zero _), hm⟩
      · rcases hi with ⟨cx', ws', hts', tbs', ims', hinv', hgr, htbl', himl', hkr, hinvk, hml⟩
        have hk60 : 3 * k.toNat < 2 ^ 60 := by omega
        have hk60' : k.toNat < 2 ^ 60 := by omega
        have htb' : tbs'.length = tcapOf cx' := htbl'.trans (htbl.trans hgr.tcapOf.symm)
        have htbx : cx'.tb = tb := hgr.tb.trans htbe
        have h0 := den_zero hinv'.arena
        have h1 := den_one hinv'.arena
        have hn2 := hinv'.arena.two_le
        sym =>
          fsteps_nogrp
          · tactic =>
                exact hQ _ cx' ws' hts' tbs' ims' ml hinv' hgr htbl' himl' (fun h => absurd rfl h)
                    (by rw [htbx]; exact hml)
          · ftactic =>
              rename_i hlt
              have h7 := hc; clear hc
              rw [gN0 _ _ hk60] at h7
              simp only [gB0 _ _ hk60, gB1 _ _ hk60, gB2 _ _ hk60]
              generalize hT : xs.getD (3 * k.toNat) 0#64 = T at h7 ⊢
              generalize hA : xs.getD (3 * k.toNat + 1) 0#64 = A
              generalize hB : xs.getD (3 * k.toNat + 2) 0#64 = B
              have htw : wd xs (3 * k.toNat) = T.toNat := by rw [wd, hT]
              rw [l7] at h7
              refine wp_join_group (ts := [i64])
                (fun (x, ()) m => JP (Good c tb inp im R cx' ws' tbs' ims' xs k.toNat) ml
                  T.toNat 1 x m)
                (fun J1 (x1, ()) m1 hj1 => ?_) (fun J1 hJ1 => ?_)
              · simp only [Blocks.get_here]
                have hj1' : JP (Good c tb inp im R cx' ws' tbs' ims' xs k.toNat) ml
                  T.toNat 1 x1 m1 := hj1
                clear hj1
                refine wp_join_group (ts := [i64])
                  (fun (x, ()) m => JP (Good c tb inp im R cx' ws' tbs' ims' xs k.toNat) ml
                    T.toNat 2 x m)
                  (fun J2 (x2, ()) m2 hj2 => ?_) (fun J2 hJ2 => ?_)
                · simp only [Blocks.get_here]
                  have hj2' : JP (Good c tb inp im R cx' ws' tbs' ims' xs k.toNat) ml
                    T.toNat 2 x2 m2 := hj2
                  clear hj2
                  refine wp_join_group (ts := [])
                    (fun _ m => m = m2 ∧ (3 ≤ T.toNat → A.toNat < k.toNat ∧
                        (T.toNat ≤ 5 → B.toNat < k.toNat)))
                    (fun J3 _ m3 hj3 => ?_) (fun J3 hJ3 => ?_)
                  · simp only [Blocks.get_here]
                    obtain ⟨hm3, hch⟩ := hj3
                    subst m3
                    refine wp_join_group (ts := [i64])
                      (fun (x, ()) m => JP (Good c tb inp im R cx' ws' tbs' ims' xs k.toNat) ml
                          T.toNat 3 x m)
                      (fun J3 (x3, ()) m3 hj3 => ?_) (fun J3 hJ3 => ?_)
                    · simp only [Blocks.get_here]
                      have hj3' : JP (Good c tb inp im R cx' ws' tbs' ims' xs k.toNat) ml T.toNat
                          3 x3 m3 := hj3
                      clear hj3
                      refine wp_join_group (ts := [i64])
                        (fun (x, ()) m => JP (Good c tb inp im R cx' ws' tbs' ims' xs k.toNat) ml
                            T.toNat 4 x m)
                        (fun J4 (x4, ()) m4 hj4 => ?_) (fun J4 hJ4 => ?_)
                      · simp only [Blocks.get_here]
                        have hj4' : JP (Good c tb inp im R cx' ws' tbs' ims' xs k.toNat) ml T.toNat
                            4 x4 m4 := hj4
                        clear hj4
                        refine wp_join_group (ts := [i64])
                          (fun (x, ()) m => JP (Good c tb inp im R cx' ws' tbs' ims' xs k.toNat) ml
                              T.toNat 5 x m)
                          (fun J5 (x5, ()) m5 hj5 => ?_) (fun J5 hJ5 => ?_)
                        · simp only [Blocks.get_here]
                          have hj5' : JP (Good c tb inp im R cx' ws' tbs' ims' xs k.toNat) ml
                              T.toNat 5 x5 m5 := hj5
                          clear hj5
                          refine wp_join_group (ts := [i64])
                            (fun (x, ()) m => JP (Good c tb inp im R cx' ws' tbs' ims' xs k.toNat)
                                ml T.toNat 6 x m)
                            (fun J6 (x6, ()) m6 hj6 => ?_) (fun J6 hJ6 => ?_)
                          · simp only [Blocks.get_here]
                            have hj6' : JP (Good c tb inp im R cx' ws' tbs' ims' xs k.toNat) ml
                                T.toNat 6 x6 m6 := hj6
                            clear hj6
                            refine wp_join_group (ts := [i64])
                              (fun (x, ()) m => JP (Good c tb inp im R cx' ws' tbs' ims' xs k.toNat)
                                  ml T.toNat 7 x m)
                              (fun J7 (x7, ()) m7 hj7 => ?_) (fun J7 hJ7 => ?_)
                            · simp only [Blocks.get_here]
                              have hj7' : JP (Good c tb inp im R cx' ws' tbs' ims' xs k.toNat) ml
                                  T.toNat 7 x7 m7 := hj7
                              clear hj7
                              obtain ⟨cx2, ws2, hts2, tbs2, hi2, hg2, htb2, hx, hden, hm2⟩ :=
                                  hj7'.1 (by omega)
                              unfold ctxMem at hm2
                              sym =>
                                fsteps_nogrp
                                · tactic => rw [succ_toNat hlt]; omega
                                · tactic =>
                                    rename_i mm pk hpkeq hpkl hmem
                                    exact inv_next hi2 hgr hg2 (htb2.trans htbl') himl' hlt
                                        (by omega) hinvk hx hden hpkeq
                                      (ixW k hk60') (by unfold ctxMem; framecalc)
                            · sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have htc : T.toNat = 7 := by rw [hc, l7]
                                    have hpm : m6 = ml := hj6'.2 (by omega)
                                    subst m6
                                    have hAk : A.toNat < k.toNat := (hch (by omega)).1
                                  fsteps_nogrp
                                  ftactic =>
                                    simp only [gW ims' A (by omega)]
                                    refine call_star hStar hinv' hinvk (by rw [htw, htc])
                                        hA hAk hml ?_
                                    exact fun x m hg => hJ7 (x, ()) m (JP.take (by omega) hg)
                                · tactic =>
                                    have hne := tne hc
                                    rw [l7] at hne
                                    exact hj6'.skip (by omega)
                          · sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have htc : T.toNat = 6 := by rw [hc, l6]
                                  have hpm : m5 = ml := hj5'.2 (by omega)
                                  subst m5
                                  have hAk : A.toNat < k.toNat := (hch (by omega)).1
                                fsteps_nogrp
                                ftactic =>
                                  simp only [gW ims' A (by omega)]
                                  refine call_compl hCompl hinv' hinvk (by rw [htw, htc])
                                      hA hAk hml ?_
                                  exact fun x m hg => hJ6 (x, ()) m (JP.take (by omega) hg)
                              · tactic =>
                                  have hne := tne hc
                                  rw [l6] at hne
                                  exact hj5'.skip (by omega)
                        · sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have htc : T.toNat = 5 := by rw [hc, l5]
                                have hpm : m4 = ml := hj4'.2 (by omega)
                                subst m4
                                have hAk : A.toNat < k.toNat := (hch (by omega)).1
                                have hBk : B.toNat < k.toNat := (hch (by omega)).2 (by omega)
                              fsteps_nogrp
                              ftactic =>
                                simp only [gW ims' A (by omega), gW ims' B (by omega)]
                                refine call_ac hAc hinv' htb' htbx hinvk 5 (Or.inr rfl)
                                    (by rw [htw, htc]; rfl) hA hB hAk hBk hml ?_
                                exact fun x m hg => hJ5 (x, ()) m (JP.take (by omega) hg)
                            · tactic =>
                                have hne := tne hc
                                rw [l5] at hne
                                exact hj4'.skip (by omega)
                      · sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have htc : T.toNat = 4 := by rw [hc, l4]
                              have hpm : m3 = ml := hj3'.2 (by omega)
                              subst m3
                              have hAk : A.toNat < k.toNat := (hch (by omega)).1
                              have hBk : B.toNat < k.toNat := (hch (by omega)).2 (by omega)
                            fsteps_nogrp
                            ftactic =>
                              simp only [gW ims' A (by omega), gW ims' B (by omega)]
                              refine call_ac hAc hinv' htb' htbx hinvk 4 (Or.inl rfl)
                                  (by rw [htw, htc]; rfl) hA hB hAk hBk hml ?_
                              exact fun x m hg => hJ4 (x, ()) m (JP.take (by omega) hg)
                          · tactic =>
                              have hne := tne hc
                              rw [l4] at hne
                              exact hj3'.skip (by omega)
                    · sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have htc : T.toNat = 3 := by rw [hc, l3]
                            have hpm : m2 = ml := hj2'.2 (by omega)
                            subst m2
                            have hAk : A.toNat < k.toNat := (hch (by omega)).1
                            have hBk : B.toNat < k.toNat := (hch (by omega)).2 (by omega)
                          fsteps_nogrp
                          ftactic =>
                            simp only [gW ims' A (by omega), gW ims' B (by omega)]
                            refine call_cat hCat hinv' hinvk (by rw [htw, htc]) hA hB hAk hBk hml ?_
                            exact fun x m hg => hJ3 (x, ()) m (JP.take (by omega) hg)
                        · tactic =>
                            have hne := tne hc
                            rw [l3] at hne
                            exact hj2'.skip (by omega)
                  · sym =>
                      fsteps
                      all_goals tactic =>
                        first
                          | exact ⟨rfl, fun h3 => ⟨by omega, fun h5 => by omega⟩⟩
                          | (have hpm : m2 = ml := hj2'.2 (by omega)
                             subst m2
                             exact hQ _ cx' ws' hts' tbs' ims' ml hinv' hgr htbl' himl'
                                 (fun h => absurd rfl h) (by rw [htbx]; exact hml))
                · sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have ht2 : T.toNat = 2 := by rw [hc, l2]
                        have hpm : m1 = ml := hj1'.2 (by omega)
                        subst m1
                        exact call_node hNode hinv' (by rw [htw, ht2]) hA hB hml
                          (fun x m hg => hJ2 (x, ()) m (JP.take (by omega) hg))
                    · tactic =>
                        have hne := tne hc
                        rw [l2] at hne
                        exact hj1'.skip (by omega)
              · sym =>
                  fsteps_nogrp
                  · tactic =>
                      have ht1 : T.toNat = 1 := by rw [hc, l1]
                      exact ⟨fun _ => ⟨cx', ws', hts', tbs', hinv', Grows.refl _ _, rfl,
                        by show 1 < nOf cx'; omega,
                        fun _ => by
                          show (den ws' 1).Equiv _
                          rw [h1, inRE_eq, htw, ht1]; exact RE.Equiv.refl _, hml⟩,
                        fun h => absurd h (by omega)⟩
                  · tactic =>
                      have hne := tne hc
                      rw [l1] at hne
                      refine ⟨fun hle => ?_, fun _ => rfl⟩
                      have ht0 : T.toNat = 0 := by omega
                      exact ⟨cx', ws', hts', tbs', hinv', Grows.refl _ _, rfl,
                        by show 0 < nOf cx'; omega,
                        fun _ => by
                          show (den ws' 0).Equiv _
                          rw [h0, inRE_eq, htw, ht0]; exact RE.Equiv.refl _, hml⟩
          · tactic =>
                exact hQ _ cx' ws' hts' tbs' ims' ml hinv' hgr htbl' himl' (fun h => absurd rfl h)
                    (by rw [htbx]; exact hml)
          · tactic =>
              rename_i hge
              have hr0 : r.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
              have hkr' : k.toNat = r.toNat := by omega
              rw [getElem_getD0, ixR r hr0 (by omega)]
              exact hQ _ cx' ws' hts' tbs' ims' ml hinv' hgr htbl' himl'
                (fun _ => hinvk _ (by omega)) (by rw [htbx]; exact hml)

end RegexC0
