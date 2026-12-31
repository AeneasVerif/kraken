/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Ref.VKernelCurvedEval
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Universal DCEL Invariants for `vkceArrangeUv2dEval`
  (`BRep/Proofs/VKernelCurvedEvalArrMath.lean`)

Universal soundness proof (`<= std3`, `0 sorry`, `100% #assert_std3`) for the 3-stage 2D
periodic-UV half-edge arrangement builder (`vkceBuildInitHes` → `vkceLinkAllVerts` →
`vkceTraceAllLoops`): whenever `vkceArrangeUv2dEval desc segs vertCap` returns `rc = vkceOk`,
every half-edge satisfies fixed-point-free twin involution (`twin[twin[h]] = h ∧ twin[h] ≠ h`),
bijective DCEL cycling (`prev[next[h]] = h ∧ next[prev[h]] = h`), and exact loop orientation
sign consistency (`lp.areaSgn = vkceIntSign (vkabI128Val lp.area2)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T.Examples.BRep.Ref

private theorem vkce_xor1_inv (h : Nat) :
    (let t := if h % 2 = 0 then h + 1 else h - 1
     if t % 2 = 0 then t + 1 else t - 1) = h := by
  dsimp only
  by_cases h0 : h % 2 = 0
  · rw [ite_eq_left h0, ite_eq_right (by omega : (h + 1) % 2 ≠ 0)]; omega
  · rw [ite_eq_right h0, ite_eq_left (by omega : (h - 1) % 2 = 0)]; omega

private theorem vkce_i128_val_ofInt_arr {x : Int} (_hx : vkceInI128 x) :
    vkabI128Val (vkabI128OfInt x) = x := by
  unfold vkabI128Val vkabI128OfInt; dsimp only
  have hModNN : 0 ≤ x % (2 ^ 64 : Int) := Int.emod_nonneg x (by decide)
  have hModToNat : ((x % (2 ^ 64 : Int)).toNat : Int) = x % (2 ^ 64 : Int) :=
    Int.toNat_of_nonneg hModNN
  rw [hModToNat]; omega

private theorem vkce_buildInitHes_inv (segs : List VkceUvSegModel) (uPeriod : Int)
    (vertCap : Nat) {verts : List VkceUvPtModel} {hes : List VkceUvHeModel}
    (hB : vkceBuildInitHes segs uPeriod vertCap = some (verts, hes)) :
    hes.length = 2 * segs.length ∧ verts.length ≤ vertCap ∧
    ∀ h < hes.length,
      let he := hes.getD h default
      he.v0 < verts.length ∧ he.v1 < verts.length ∧
      he.twin = (if h % 2 = 0 then h + 1 else h - 1) ∧
      he.twin < hes.length ∧
      (hes.getD he.twin default).v0 = he.v1 ∧
      (hes.getD he.twin default).v1 = he.v0 ∧
      he.segId = h / 2 ∧ he.segId < segs.length := by
  have hIns : ∀ (vs : List VkceUvPtModel) (pt : VkceUvPtModel) (vid : Nat)
      (vs' : List VkceUvPtModel),
      vs.length ≤ vertCap → vkceInsertVert vs vertCap pt = some (vid, vs') →
      vid < vs'.length ∧ vs.length ≤ vs'.length ∧ vs'.length ≤ vertCap := by
    intro vs pt vid vs' hCap hI
    unfold vkceInsertVert at hI
    cases hF : vkceFindVert vs pt with
    | some k =>
      simp only [hF, Option.some.injEq, Prod.mk.injEq] at hI
      obtain ⟨rfl, rfl⟩ := hI
      have hK : ∀ (n : Nat) (l : List VkceUvPtModel),
          vkceFindVert.go pt n l = some k → k < n + l.length := by
        intro n l
        induction l generalizing n with
        | nil => intro h; cases h
        | cons x xs ih =>
          intro h; unfold vkceFindVert.go at h
          by_cases heq : (x == pt) = true
          · rw [ite_eq_left heq] at h; injection h with hnk; simp only [List.length_cons]; omega
          · rw [ite_eq_right heq] at h; have := ih (n + 1) h; simp only [List.length_cons]; omega
      exact ⟨by simpa using hK 0 vs hF, Nat.le_refl _, hCap⟩
    | none =>
      simp only [hF] at hI
      split at hI
      · simp only [Option.some.injEq, Prod.mk.injEq] at hI
        obtain ⟨rfl, rfl⟩ := hI
        simp only [List.length_append, List.length_singleton]; omega
      · cases hI
  have hGo : ∀ (rest : List VkceUvSegModel) (i : Nat) (vs : List VkceUvPtModel)
      (hs : List VkceUvHeModel),
      hs.length = 2 * i → vs.length ≤ vertCap →
      (∀ h < hs.length,
        let he := hs.getD h default
        he.v0 < vs.length ∧ he.v1 < vs.length ∧
        he.twin = (if h % 2 = 0 then h + 1 else h - 1) ∧
        he.twin < hs.length ∧
        (hs.getD he.twin default).v0 = he.v1 ∧
        (hs.getD he.twin default).v1 = he.v0 ∧
        he.segId = h / 2 ∧ he.segId < i) →
      vkceBuildInitHes.go uPeriod vertCap i vs hs rest = some (verts, hes) →
      hes.length = 2 * (i + rest.length) ∧ verts.length ≤ vertCap ∧
      ∀ h < hes.length,
        let he := hes.getD h default
        he.v0 < verts.length ∧ he.v1 < verts.length ∧
        he.twin = (if h % 2 = 0 then h + 1 else h - 1) ∧
        he.twin < hes.length ∧
        (hes.getD he.twin default).v0 = he.v1 ∧
        (hes.getD he.twin default).v1 = he.v0 ∧
        he.segId = h / 2 ∧ he.segId < i + rest.length := by
    intro rest
    induction rest with
    | nil =>
      intro i vs hs hLen hCap hInv hEq
      unfold vkceBuildInitHes.go at hEq
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact ⟨by simpa using hLen, hCap, by simpa using hInv⟩
    | cons s tl ih =>
      intro i vs hs hLen hCap hInv hEq
      unfold vkceBuildInitHes.go at hEq; dsimp only at hEq
      cases hI0 : vkceInsertVert vs vertCap ⟨vkceCanonU s.u0 uPeriod, s.v0⟩ with
      | none => rw [hI0] at hEq; cases hEq
      | some r0 =>
        obtain ⟨id0, vs1⟩ := r0; rw [hI0] at hEq; dsimp only at hEq
        cases hI1 : vkceInsertVert vs1 vertCap ⟨vkceCanonU s.u1 uPeriod, s.v1⟩ with
        | none => rw [hI1] at hEq; cases hEq
        | some r1 =>
          obtain ⟨id1, vs2⟩ := r1; rw [hI1] at hEq; dsimp only at hEq
          have h0 := hIns vs _ id0 vs1 hCap hI0
          have h1 := hIns vs1 _ id1 vs2 h0.2.2 hI1
          let he0 : VkceUvHeModel := ⟨id0, id1, 2 * i + 1, 2 * i, 2 * i, 0, i, 0⟩
          let he1 : VkceUvHeModel := ⟨id1, id0, 2 * i, 2 * i + 1, 2 * i + 1, 0, i, 1⟩
          have hNewLen : (hs ++ [he0, he1]).length = 2 * (i + 1) := by
            simp only [List.length_append, List.length_cons, List.length_nil]; omega
          have hNewInv : ∀ h < (hs ++ [he0, he1]).length,
              let he := (hs ++ [he0, he1]).getD h default
              he.v0 < vs2.length ∧ he.v1 < vs2.length ∧
              he.twin = (if h % 2 = 0 then h + 1 else h - 1) ∧
              he.twin < (hs ++ [he0, he1]).length ∧
              ((hs ++ [he0, he1]).getD he.twin default).v0 = he.v1 ∧
              ((hs ++ [he0, he1]).getD he.twin default).v1 = he.v0 ∧
              he.segId = h / 2 ∧ he.segId < i + 1 := by
            intro h hh
            have hGetL : ∀ k < hs.length,
                (hs ++ [he0, he1]).getD k default = hs.getD k default := by
              intro k hk; simp [List.getD, List.getElem?_append_left hk]
            by_cases hOld : h < hs.length
            · have hi := hInv h hOld
              dsimp only
              rw [hGetL h hOld, hGetL _ hi.2.2.2.1]
              exact ⟨by omega, by omega, hi.2.2.1, by omega, hi.2.2.2.2.1, hi.2.2.2.2.2.1,
                hi.2.2.2.2.2.2.1, by omega⟩
            · have hAt0 : (hs ++ [he0, he1]).getD (2 * i) default = he0 := by
                have : 2 * i = hs.length + 0 := by omega
                rw [this]; simp [List.getD]
              have hAt1 : (hs ++ [he0, he1]).getD (2 * i + 1) default = he1 := by
                have : 2 * i + 1 = hs.length + 1 := by omega
                rw [this]; simp [List.getD]
              by_cases hIs0 : h = 2 * i
              · subst hIs0; dsimp only; rw [hAt0]; dsimp only [he0]
                have hEv : 2 * i % 2 = 0 := by omega
                rw [ite_eq_left hEv, hAt1]; dsimp only [he1]
                exact ⟨by omega, by omega, rfl, by rw [hNewLen]; omega, rfl, rfl, by omega,
                  by omega⟩
              · have hIs1 : h = 2 * i + 1 := by omega
                subst hIs1; dsimp only; rw [hAt1]; dsimp only [he1]
                have hOd : (2 * i + 1) % 2 ≠ 0 := by omega
                rw [ite_eq_right hOd, hAt0]; dsimp only [he0]
                exact ⟨by omega, by omega, by omega, by rw [hNewLen]; omega, rfl, rfl, by omega,
                  by omega⟩
          have hRes := ih (i + 1) vs2 (hs ++ [he0, he1]) hNewLen h1.2.2 hNewInv hEq
          simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hRes
  simpa using hGo segs 0 [] [] rfl (Nat.zero_le _) (fun _ h => by cases h) hB

private theorem vkce_insertAngle_perm {segs : List VkceUvSegModel} {hes : List VkceUvHeModel}
    {keyH : Nat} {xs ys : List Nat} (h : vkceInsertAngle segs hes keyH xs = some ys) :
    ys.length = xs.length + 1 ∧
    (∀ z, z ∈ ys ↔ z = keyH ∨ z ∈ xs) ∧
    (xs.Nodup → keyH ∉ xs → ys.Nodup) := by
  induction xs generalizing ys with
  | nil =>
    unfold vkceInsertAngle at h; simp only [Option.some.injEq] at h; subst h
    exact ⟨rfl, fun z => by simp, fun _ _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
  | cons hd tl ih =>
    unfold vkceInsertAngle at h; dsimp only at h
    split at h
    · cases h
    · split at h
      · cases hRec : vkceInsertAngle segs hes keyH tl with
        | none => rw [hRec] at h; cases h
        | some rest =>
          rw [hRec] at h; simp only [Option.some.injEq] at h; subst h
          obtain ⟨hL, hM, hNd⟩ := ih hRec
          refine ⟨by simp [hL], fun z => ?_, fun hN hNot => ?_⟩
          · simp only [List.mem_cons, hM]
            constructor
            · rintro (rfl | rfl | ht)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ht)
            · rintro (rfl | rfl | ht)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ht)
          · rw [List.nodup_cons] at hN ⊢
            have hNotTl : keyH ∉ tl := fun hm => hNot (List.mem_cons_of_mem hd hm)
            have hNe : hd ≠ keyH := fun heq => hNot (heq ▸ List.mem_cons_self ..)
            refine ⟨fun hm => ?_, hNd hN.2 hNotTl⟩
            rcases (hM hd).mp hm with rfl | ht
            · exact hNe rfl
            · exact hN.1 ht
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨rfl, fun z => by simp, fun hN hNot => List.nodup_cons.mpr ⟨hNot, hN⟩⟩

private theorem vkce_sortVertexStar_perm {segs : List VkceUvSegModel} {hes : List VkceUvHeModel}
    {v : Nat} {ord : List Nat} (h : vkceSortVertexStar segs hes v = some ord) :
    ord.Nodup ∧ ∀ hIdx, hIdx ∈ ord ↔ hIdx < hes.length ∧ (hes.getD hIdx default).v0 = v := by
  have hFold : ∀ (l acc res : List Nat),
      acc.Nodup → l.Nodup → (∀ z ∈ l, z ∉ acc) →
      l.foldlM (fun a x => vkceInsertAngle segs hes x a) acc = some res →
      res.Nodup ∧ ∀ z, z ∈ res ↔ z ∈ l ∨ z ∈ acc := by
    intro l
    induction l with
    | nil =>
      intro acc res hAN _ _ hF
      simp only [List.foldlM_nil, pure, Option.some.injEq] at hF; subst hF
      exact ⟨hAN, fun z => by simp⟩
    | cons x xs ih =>
      intro acc res hAN hLN hDisj hF
      simp only [List.foldlM_cons, bind, Option.bind] at hF
      cases hIns : vkceInsertAngle segs hes x acc with
      | none => rw [hIns] at hF; cases hF
      | some acc1 =>
        rw [hIns] at hF
        obtain ⟨_, hM1, hN1⟩ := vkce_insertAngle_perm hIns
        rw [List.nodup_cons] at hLN
        have hDisj1 : ∀ z ∈ xs, z ∉ acc1 := by
          intro z hz hm
          rcases (hM1 z).mp hm with rfl | ha
          · exact hLN.1 hz
          · exact hDisj z (List.mem_cons_of_mem x hz) ha
        obtain ⟨hRN, hRM⟩ := ih acc1 res (hN1 hAN (hDisj x (List.mem_cons_self ..))) hLN.2 hDisj1 hF
        refine ⟨hRN, fun z => ?_⟩
        rw [hRM, hM1]; simp only [List.mem_cons]
        constructor
        · rintro (hxs | rfl | ha)
          · exact Or.inl (Or.inr hxs)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ha
        · rintro ((rfl | hxs) | ha)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hxs
          · exact Or.inr (Or.inr ha)
  unfold vkceSortVertexStar at h
  have hFiltNd : ((List.range hes.length).filter fun x => (hes.getD x default).v0 == v).Nodup :=
    List.Pairwise.filter _ List.nodup_range
  obtain ⟨hNd, hMem⟩ := hFold _ [] ord List.nodup_nil hFiltNd (fun _ _ => by simp) h
  refine ⟨hNd, fun hIdx => ?_⟩
  rw [hMem]; simp [List.mem_filter, List.mem_range]

private theorem vkce_nodup_getElem_inj {l : List Nat} (hN : l.Nodup) :
    ∀ a b (ha : a < l.length) (hb : b < l.length), l[a] = l[b] → a = b := by
  induction l with
  | nil => intro a _ ha; cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hN
    intro a b ha hb heq
    match a, b with
    | 0, 0 => rfl
    | 0, b' + 1 =>
      have hM : x ∈ xs := by
        have h1 : x = xs[b']'(Nat.lt_of_succ_lt_succ hb) := heq
        rw [h1]; exact List.getElem_mem _
      exact absurd hM hN.1
    | a' + 1, 0 =>
      have hM : x ∈ xs := by
        have h1 : xs[a']'(Nat.lt_of_succ_lt_succ ha) = x := heq
        rw [← h1]; exact List.getElem_mem _
      exact absurd hM hN.1
    | a' + 1, b' + 1 =>
      exact congrArg Nat.succ (ih hN.2 a' b' (Nat.lt_of_succ_lt_succ ha)
        (Nat.lt_of_succ_lt_succ hb) heq)

private theorem vkce_linkStar_inv {hes : List VkceUvHeModel} {ord : List Nat} {v : Nat}
    (hNd : ord.Nodup)
    (hMem : ∀ hIdx, hIdx ∈ ord ↔ hIdx < hes.length ∧ (hes.getD hIdx default).v0 = v)
    (hBas : ∀ h < hes.length,
      let he := hes.getD h default
      he.twin < hes.length ∧ (hes.getD he.twin default).twin = h ∧
      (hes.getD he.twin default).v0 = he.v1 ∧ (hes.getD he.twin default).v1 = he.v0) :
    let hes' := vkceLinkStar hes ord
    hes'.length = hes.length ∧
    (∀ h < hes.length,
      (hes'.getD h default).v0 = (hes.getD h default).v0 ∧
      (hes'.getD h default).v1 = (hes.getD h default).v1 ∧
      (hes'.getD h default).twin = (hes.getD h default).twin ∧
      (hes'.getD h default).segId = (hes.getD h default).segId ∧
      (hes'.getD h default).dirSense = (hes.getD h default).dirSense ∧
      ((hes.getD h default).v1 ≠ v → (hes'.getD h default).next = (hes.getD h default).next) ∧
      ((hes.getD h default).v0 ≠ v → (hes'.getD h default).prev = (hes.getD h default).prev)) ∧
    (∀ k < ord.length,
      let eCur := ord.getD k 0
      let eCw := ord.getD (if k = 0 then ord.length - 1 else k - 1) 0
      let inH := (hes.getD eCur default).twin
      (hes'.getD inH default).next = eCw ∧ (hes'.getD eCw default).prev = inH) := by
  have hSetGetD : ∀ (l : List VkceUvHeModel) (idx j : Nat) (val : VkceUvHeModel),
      idx < l.length → j < l.length →
      (l.set idx val).getD j default = if j = idx then val else l.getD j default := by
    intro l idx j val hi hj
    simp only [List.getD, List.getElem?_set]
    by_cases hji : j = idx
    · subst hji; simp [hi]
    · have hij : idx ≠ j := Ne.symm hji; simp [hij, hji]
  have hInOrd : ∀ k < ord.length, ord.getD k 0 ∈ ord := by
    intro k hk; simp [List.getD, hk, List.getElem_mem]
  have hOrdInj : ∀ a b, a < ord.length → b < ord.length →
      ord.getD a 0 = ord.getD b 0 → a = b := by
    intro a b ha hb heq
    simp only [List.getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
      Option.getD_some] at heq
    exact vkce_nodup_getElem_inj hNd a b ha hb heq
  have hGo : ∀ (fuel k : Nat) (acc : List VkceUvHeModel),
      fuel + k = ord.length → acc.length = hes.length →
      (∀ h < hes.length,
        (acc.getD h default).v0 = (hes.getD h default).v0 ∧
        (acc.getD h default).v1 = (hes.getD h default).v1 ∧
        (acc.getD h default).twin = (hes.getD h default).twin ∧
        (acc.getD h default).segId = (hes.getD h default).segId ∧
        (acc.getD h default).dirSense = (hes.getD h default).dirSense ∧
        ((hes.getD h default).v1 ≠ v → (acc.getD h default).next = (hes.getD h default).next) ∧
        ((hes.getD h default).v0 ≠ v → (acc.getD h default).prev = (hes.getD h default).prev)) →
      (∀ j < k,
        let eCur := ord.getD j 0
        let eCw := ord.getD (if j = 0 then ord.length - 1 else j - 1) 0
        let inH := (hes.getD eCur default).twin
        (acc.getD inH default).next = eCw ∧ (acc.getD eCw default).prev = inH) →
      let res := vkceLinkStar.go ord ord.length fuel k acc
      res.length = hes.length ∧
      (∀ h < hes.length,
        (res.getD h default).v0 = (hes.getD h default).v0 ∧
        (res.getD h default).v1 = (hes.getD h default).v1 ∧
        (res.getD h default).twin = (hes.getD h default).twin ∧
        (res.getD h default).segId = (hes.getD h default).segId ∧
        (res.getD h default).dirSense = (hes.getD h default).dirSense ∧
        ((hes.getD h default).v1 ≠ v → (res.getD h default).next = (hes.getD h default).next) ∧
        ((hes.getD h default).v0 ≠ v → (res.getD h default).prev = (hes.getD h default).prev)) ∧
      (∀ j < ord.length,
        let eCur := ord.getD j 0
        let eCw := ord.getD (if j = 0 then ord.length - 1 else j - 1) 0
        let inH := (hes.getD eCur default).twin
        (res.getD inH default).next = eCw ∧ (res.getD eCw default).prev = inH) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k acc hSum hLen hPres hDone
      unfold vkceLinkStar.go
      exact ⟨hLen, hPres, fun j hj => hDone j (by omega)⟩
    | succ f ih =>
      intro k acc hSum hLen hPres hDone
      unfold vkceLinkStar.go; dsimp only
      have hkLt : k < ord.length := by omega
      let eCur := ord.getD k 0
      let prevIdx := if k = 0 then ord.length - 1 else k - 1
      have hpLt : prevIdx < ord.length := by dsimp only [prevIdx]; split <;> omega
      let eCw := ord.getD prevIdx 0
      have hCurM := (hMem eCur).mp (hInOrd k hkLt)
      have hCwM := (hMem eCw).mp (hInOrd prevIdx hpLt)
      have hCurB := hBas eCur hCurM.1
      have hTwinEq : (acc.getD eCur default).twin = (hes.getD eCur default).twin :=
        (hPres eCur hCurM.1).2.2.1
      let inH := (acc.getD eCur default).twin
      have hinHLt : inH < hes.length := by dsimp only [inH]; rw [hTwinEq]; exact hCurB.1
      have hinHV1 : (hes.getD inH default).v1 = v := by
        dsimp only [inH]; rw [hTwinEq, hCurB.2.2.2, hCurM.2]
      let acc1 := acc.set inH { acc.getD inH default with next := eCw }
      let acc2 := acc1.set eCw { acc1.getD eCw default with prev := inH }
      have hL1 : acc1.length = hes.length := by simp [acc1, hLen]
      have hL2 : acc2.length = hes.length := by simp [acc2, hL1]
      have hGet1 : ∀ j < hes.length,
          acc1.getD j default = if j = inH then { acc.getD inH default with next := eCw }
            else acc.getD j default := fun j hj => hSetGetD acc inH j _ (by omega) (by omega)
      have hGet2 : ∀ j < hes.length,
          acc2.getD j default = if j = eCw then { acc1.getD eCw default with prev := inH }
            else acc1.getD j default := fun j hj => hSetGetD acc1 eCw j _ (by omega) (by omega)
      have hPres2 : ∀ h < hes.length,
          (acc2.getD h default).v0 = (hes.getD h default).v0 ∧
          (acc2.getD h default).v1 = (hes.getD h default).v1 ∧
          (acc2.getD h default).twin = (hes.getD h default).twin ∧
          (acc2.getD h default).segId = (hes.getD h default).segId ∧
          (acc2.getD h default).dirSense = (hes.getD h default).dirSense ∧
          ((hes.getD h default).v1 ≠ v → (acc2.getD h default).next = (hes.getD h default).next) ∧
          ((hes.getD h default).v0 ≠ v →
            (acc2.getD h default).prev = (hes.getD h default).prev) := by
        intro h hh
        have hp := hPres h hh
        rw [hGet2 h hh]
        by_cases hEqCw : h = eCw
        · subst hEqCw; rw [ite_eq_left rfl, hGet1 eCw hCwM.1]
          by_cases hEqIn : eCw = inH
          · rw [ite_eq_left hEqIn]
            exact ⟨by rw [← hEqIn]; exact hp.1, by rw [← hEqIn]; exact hp.2.1,
              by rw [← hEqIn]; exact hp.2.2.1, by rw [← hEqIn]; exact hp.2.2.2.1,
              by rw [← hEqIn]; exact hp.2.2.2.2.1,
              fun hne => absurd (hEqIn ▸ hinHV1) hne, fun hne => absurd hCwM.2 hne⟩
          · rw [ite_eq_right hEqIn]
            exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
              hp.2.2.2.2.2.1, fun hne => absurd hCwM.2 hne⟩
        · rw [ite_eq_right hEqCw, hGet1 h hh]
          by_cases hEqIn : h = inH
          · subst hEqIn; rw [ite_eq_left rfl]
            exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
              fun hne => absurd hinHV1 hne, hp.2.2.2.2.2.2⟩
          · rw [ite_eq_right hEqIn]; exact hp
      have hDone2 : ∀ j < k + 1,
          let eCurJ := ord.getD j 0
          let eCwJ := ord.getD (if j = 0 then ord.length - 1 else j - 1) 0
          let inHJ := (hes.getD eCurJ default).twin
          (acc2.getD inHJ default).next = eCwJ ∧ (acc2.getD eCwJ default).prev = inHJ := by
        intro j hj
        by_cases hEqK : j = k
        · subst hEqK; dsimp only
          have hInEq : (hes.getD eCur default).twin = inH := hTwinEq.symm
          rw [hInEq, hGet2 inH hinHLt, hGet2 eCw hCwM.1, ite_eq_left rfl]
          constructor
          · by_cases hCI : inH = eCw
            · rw [ite_eq_left hCI, hGet1 eCw hCwM.1, ite_eq_left hCI.symm]
            · rw [ite_eq_right hCI, hGet1 inH hinHLt, ite_eq_left rfl]
          · rfl
        · have hjLt : j < k := by omega
          have hdJ := hDone j hjLt
          let eCurJ := ord.getD j 0
          let pJ := if j = 0 then ord.length - 1 else j - 1
          let eCwJ := ord.getD pJ 0
          let inHJ := (hes.getD eCurJ default).twin
          have hJM := (hMem eCurJ).mp (hInOrd j (by omega))
          have hJB := hBas eCurJ hJM.1
          have hCwJM := (hMem eCwJ).mp (hInOrd pJ (by dsimp only [pJ]; split <;> omega))
          have hInNe : inHJ ≠ inH := by
            intro hEq
            have hCurEq : eCurJ = eCur := by
              have h1 := hJB.2.1; have h2 := hCurB.2.1
              dsimp only [inHJ, inH] at hEq; rw [hTwinEq] at hEq
              rw [← h1, hEq, h2]
            exact hEqK (hOrdInj j k (by omega) hkLt hCurEq)
          have hCwNe : eCwJ ≠ eCw := by
            intro hEq
            have hpEq : pJ = prevIdx := hOrdInj pJ prevIdx
              (by dsimp only [pJ]; split <;> omega) hpLt hEq
            dsimp only [pJ, prevIdx] at hpEq
            split at hpEq <;> split at hpEq <;> omega
          constructor
          · change (acc2.getD inHJ default).next = eCwJ
            rw [hGet2 inHJ hJB.1]
            by_cases h1 : inHJ = eCw
            · rw [ite_eq_left h1, hGet1 eCw hCwM.1, ite_eq_right (h1 ▸ hInNe)]
              change (acc.getD eCw default).next = eCwJ; rw [← h1]; exact hdJ.1
            · rw [ite_eq_right h1, hGet1 inHJ hJB.1, ite_eq_right hInNe]; exact hdJ.1
          · change (acc2.getD eCwJ default).prev = inHJ
            rw [hGet2 eCwJ hCwJM.1, ite_eq_right hCwNe, hGet1 eCwJ hCwJM.1]
            by_cases h1 : eCwJ = inH
            · rw [ite_eq_left h1]; change (acc.getD inH default).prev = inHJ
              rw [← h1]; exact hdJ.2
            · rw [ite_eq_right h1]; exact hdJ.2
      exact ih (k + 1) acc2 (by omega) hL2 hPres2 hDone2
  exact hGo ord.length 0 hes (Nat.add_zero _) rfl
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩) (fun _ h => by cases h)

private theorem vkce_linkAllVerts_inv {segs : List VkceUvSegModel}
    {hes0 hes1 : List VkceUvHeModel} {nVerts : Nat}
    (hBas0 : ∀ h < hes0.length,
      let he := hes0.getD h default
      he.v0 < nVerts ∧ he.v1 < nVerts ∧
      he.twin = (if h % 2 = 0 then h + 1 else h - 1) ∧
      he.twin < hes0.length ∧
      (hes0.getD he.twin default).v0 = he.v1 ∧
      (hes0.getD he.twin default).v1 = he.v0 ∧
      he.segId < segs.length)
    (hLink : vkceLinkAllVerts segs hes0 nVerts = some hes1) :
    hes1.length = hes0.length ∧
    (∀ h < hes1.length,
      (hes1.getD h default).v0 = (hes0.getD h default).v0 ∧
      (hes1.getD h default).v1 = (hes0.getD h default).v1 ∧
      (hes1.getD h default).twin = (hes0.getD h default).twin ∧
      (hes1.getD h default).segId = (hes0.getD h default).segId ∧
      (hes1.getD h default).dirSense = (hes0.getD h default).dirSense ∧
      (hes1.getD h default).next < hes1.length ∧
      (hes1.getD h default).prev < hes1.length ∧
      (hes1.getD (hes1.getD h default).next default).prev = h ∧
      (hes1.getD (hes1.getD h default).prev default).next = h) := by
  have hTwInv0 : ∀ h < hes0.length, (hes0.getD (hes0.getD h default).twin default).twin = h := by
    intro h hh
    have hb0 := hBas0 h hh; have hTw0 := hBas0 _ hb0.2.2.2.1
    rw [hTw0.2.2.1, hb0.2.2.1]; exact vkce_xor1_inv h
  have hGo : ∀ (fuel v : Nat) (acc : List VkceUvHeModel),
      fuel + v = nVerts → acc.length = hes0.length →
      (∀ h < hes0.length,
        (acc.getD h default).v0 = (hes0.getD h default).v0 ∧
        (acc.getD h default).v1 = (hes0.getD h default).v1 ∧
        (acc.getD h default).twin = (hes0.getD h default).twin ∧
        (acc.getD h default).segId = (hes0.getD h default).segId ∧
        (acc.getD h default).dirSense = (hes0.getD h default).dirSense) →
      (∀ h < hes0.length, (hes0.getD h default).v1 < v →
        (acc.getD h default).next < hes0.length ∧
        (hes0.getD (acc.getD h default).next default).v0 = (hes0.getD h default).v1 ∧
        (acc.getD (acc.getD h default).next default).prev = h) →
      (∀ h < hes0.length, (hes0.getD h default).v0 < v →
        (acc.getD h default).prev < hes0.length ∧
        (hes0.getD (acc.getD h default).prev default).v1 = (hes0.getD h default).v0 ∧
        (acc.getD (acc.getD h default).prev default).next = h) →
      vkceLinkAllVerts.go segs fuel v acc = some hes1 →
      hes1.length = hes0.length ∧
      (∀ h < hes0.length,
        (hes1.getD h default).v0 = (hes0.getD h default).v0 ∧
        (hes1.getD h default).v1 = (hes0.getD h default).v1 ∧
        (hes1.getD h default).twin = (hes0.getD h default).twin ∧
        (hes1.getD h default).segId = (hes0.getD h default).segId ∧
        (hes1.getD h default).dirSense = (hes0.getD h default).dirSense ∧
        (hes1.getD h default).next < hes0.length ∧
        (hes1.getD h default).prev < hes0.length ∧
        (hes1.getD (hes1.getD h default).next default).prev = h ∧
        (hes1.getD (hes1.getD h default).prev default).next = h) := by
    intro fuel
    induction fuel with
    | zero =>
      intro v acc hSum hLen hBas hNxt hPrv hEq
      unfold vkceLinkAllVerts.go at hEq; simp only [Option.some.injEq] at hEq; subst hEq
      refine ⟨hLen, fun h hh => ?_⟩
      have hb0 := hBas0 h hh; have hb := hBas h hh
      have hn := hNxt h hh (by omega); have hp := hPrv h hh (by omega)
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, hn.1, hp.1, hn.2.2, hp.2.2⟩
    | succ f ih =>
      intro v acc hSum hLen hBas hNxt hPrv hEq
      unfold vkceLinkAllVerts.go at hEq
      cases hSort : vkceSortVertexStar segs acc v with
      | none => rw [hSort] at hEq; cases hEq
      | some ord =>
        rw [hSort] at hEq
        obtain ⟨hNd, hMem⟩ := vkce_sortVertexStar_perm hSort
        have hAccBas : ∀ h < acc.length,
            let he := acc.getD h default
            he.twin < acc.length ∧ (acc.getD he.twin default).twin = h ∧
            (acc.getD he.twin default).v0 = he.v1 ∧ (acc.getD he.twin default).v1 = he.v0 := by
          intro h hh
          have hh0 : h < hes0.length := by omega
          have hb0 := hBas0 h hh0; have hb := hBas h hh0
          have hTwA := hBas (hes0.getD h default).twin hb0.2.2.2.1
          dsimp only
          rw [hb.2.2.1, hTwA.2.2.1, hTwA.1, hTwA.2.1, hb.1, hb.2.1]
          exact ⟨by omega, hTwInv0 h hh0, hb0.2.2.2.2.1, hb0.2.2.2.2.2.1⟩
        have hStar := vkce_linkStar_inv hNd hMem hAccBas
        let acc' := vkceLinkStar acc ord
        have hL' : acc'.length = hes0.length := by rw [hStar.1, hLen]
        have hBas' : ∀ h < hes0.length,
            (acc'.getD h default).v0 = (hes0.getD h default).v0 ∧
            (acc'.getD h default).v1 = (hes0.getD h default).v1 ∧
            (acc'.getD h default).twin = (hes0.getD h default).twin ∧
            (acc'.getD h default).segId = (hes0.getD h default).segId ∧
            (acc'.getD h default).dirSense = (hes0.getD h default).dirSense := by
          intro h hh
          have hs := hStar.2.1 h (by omega); have hb := hBas h hh
          exact ⟨hs.1.trans hb.1, hs.2.1.trans hb.2.1, hs.2.2.1.trans hb.2.2.1,
            hs.2.2.2.1.trans hb.2.2.2.1, hs.2.2.2.2.1.trans hb.2.2.2.2⟩
        have hNxt' : ∀ h < hes0.length, (hes0.getD h default).v1 < v + 1 →
            (acc'.getD h default).next < hes0.length ∧
            (hes0.getD (acc'.getD h default).next default).v0 = (hes0.getD h default).v1 ∧
            (acc'.getD (acc'.getD h default).next default).prev = h := by
          intro h hh hv1
          have hs := hStar.2.1 h (by omega); have hb := hBas h hh
          by_cases hIsV : (hes0.getD h default).v1 = v
          · have hb0 := hBas0 h hh
            let tw := (hes0.getD h default).twin
            have hTwM : tw ∈ ord := (hMem tw).mpr
              ⟨by omega, by rw [(hBas tw hb0.2.2.2.1).1, hb0.2.2.2.2.1, hIsV]⟩
            obtain ⟨k, hk, hOrdK⟩ := List.getElem_of_mem hTwM
            have hGetK : ord.getD k 0 = tw := by simp [List.getD, hk, hOrdK]
            have hLk := hStar.2.2 k hk
            dsimp only at hLk; rw [hGetK] at hLk
            have hTwTw : (acc.getD tw default).twin = h := by
              rw [(hBas tw hb0.2.2.2.1).2.2.1]; exact hTwInv0 h hh
            rw [hTwTw] at hLk
            let pIdx := if k = 0 then ord.length - 1 else k - 1
            have hpLt : pIdx < ord.length := by dsimp only [pIdx]; split <;> omega
            have hCwMem : ord.getD pIdx 0 ∈ ord := by simp [List.getD, hpLt, List.getElem_mem]
            have hCwM := (hMem (ord.getD pIdx 0)).mp hCwMem
            have hCwLt : ord.getD pIdx 0 < hes0.length := by omega
            refine ⟨by rw [hLk.1]; exact hCwLt, ?_, by rw [hLk.1]; exact hLk.2⟩
            rw [hLk.1, ← (hBas _ hCwLt).1, hCwM.2, hIsV]
          · have hvLt : (hes0.getD h default).v1 < v := by omega
            have hn := hNxt h hh hvLt
            have hNEq : (acc'.getD h default).next = (acc.getD h default).next :=
              hs.2.2.2.2.2.1 (by rw [hb.2.1]; exact hIsV)
            have hPrvEq : (acc'.getD (acc.getD h default).next default).prev =
                (acc.getD (acc.getD h default).next default).prev :=
              (hStar.2.1 _ (by omega)).2.2.2.2.2.2
                (by rw [(hBas _ hn.1).1, hn.2.1]; exact hIsV)
            rw [hNEq]; exact ⟨hn.1, hn.2.1, hPrvEq.trans hn.2.2⟩
        have hPrv' : ∀ h < hes0.length, (hes0.getD h default).v0 < v + 1 →
            (acc'.getD h default).prev < hes0.length ∧
            (hes0.getD (acc'.getD h default).prev default).v1 = (hes0.getD h default).v0 ∧
            (acc'.getD (acc'.getD h default).prev default).next = h := by
          intro h hh hv0
          have hs := hStar.2.1 h (by omega); have hb := hBas h hh
          by_cases hIsV : (hes0.getD h default).v0 = v
          · have hInO : h ∈ ord := (hMem h).mpr ⟨by omega, by rw [hb.1, hIsV]⟩
            obtain ⟨m, hm, hOrdM⟩ := List.getElem_of_mem hInO
            let k := if m + 1 = ord.length then 0 else m + 1
            have hk : k < ord.length := by dsimp only [k]; split <;> omega
            have hpK : (if k = 0 then ord.length - 1 else k - 1) = m := by
              dsimp only [k]; split <;> split <;> omega
            have hLk := hStar.2.2 k hk
            dsimp only at hLk; rw [hpK] at hLk
            have hGetM : ord.getD m 0 = h := by simp [List.getD, hm, hOrdM]
            rw [hGetM] at hLk
            have hCurMem : ord.getD k 0 ∈ ord := by simp [List.getD, hk, List.getElem_mem]
            have hCurM := (hMem (ord.getD k 0)).mp hCurMem
            have hCurLt : ord.getD k 0 < hes0.length := by omega
            have hCurB := hBas0 (ord.getD k 0) hCurLt
            have hInEq : (acc.getD (ord.getD k 0) default).twin =
                (hes0.getD (ord.getD k 0) default).twin := (hBas _ hCurLt).2.2.1
            refine ⟨by rw [hLk.2, hInEq]; exact hCurB.2.2.2.1, ?_, by rw [hLk.2]; exact hLk.1⟩
            rw [hLk.2, hInEq, hCurB.2.2.2.2.2.1, ← (hBas _ hCurLt).1, hCurM.2, hIsV]
          · have hvLt : (hes0.getD h default).v0 < v := by omega
            have hp := hPrv h hh hvLt
            have hPEq : (acc'.getD h default).prev = (acc.getD h default).prev :=
              hs.2.2.2.2.2.2 (by rw [hb.1]; exact hIsV)
            have hNxtEq : (acc'.getD (acc.getD h default).prev default).next =
                (acc.getD (acc.getD h default).prev default).next :=
              (hStar.2.1 _ (by omega)).2.2.2.2.2.1
                (by rw [(hBas _ hp.1).2.1, hp.2.1]; exact hIsV)
            rw [hPEq]; exact ⟨hp.1, hp.2.1, hNxtEq.trans hp.2.2⟩
        exact ih (v + 1) acc' (by omega) hL' hBas' hNxt' hPrv' hEq
  have hRes := hGo nVerts 0 hes0 (Nat.add_zero _) rfl
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (fun _ _ h => by omega) (fun _ _ h => by omega) hLink
  exact ⟨hRes.1, fun h hh => by
    have hr := hRes.2 h (by omega)
    exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
      by omega, by omega, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2⟩⟩

private theorem vkce_traceAllLoops_inv {segs : List VkceUvSegModel}
    {hes1 hes2 : List VkceUvHeModel} {loopCap : Nat} {loops : List VkceUvLoopModel}
    (hLenB : hes1.length ≤ 2 * vkceMaxSegs)
    (hSegsIn : ∀ s ∈ segs, vkceInUv s.u0 ∧ vkceInUv s.v0 ∧ vkceInUv s.u1 ∧ vkceInUv s.v1)
    (hTrace : vkceTraceAllLoops segs hes1 loopCap = some (hes2, loops)) :
    hes2.length = hes1.length ∧ loops.length ≤ loopCap ∧
    (∀ h < hes1.length,
      (hes2.getD h default).v0 = (hes1.getD h default).v0 ∧
      (hes2.getD h default).v1 = (hes1.getD h default).v1 ∧
      (hes2.getD h default).twin = (hes1.getD h default).twin ∧
      (hes2.getD h default).next = (hes1.getD h default).next ∧
      (hes2.getD h default).prev = (hes1.getD h default).prev) ∧
    (∀ lp ∈ loops, lp.areaSgn = vkceIntSign (vkabI128Val lp.area2)) := by
  have hContribBnd : ∀ (he : VkceUvHeModel),
      -(4 * vkceUvBound * vkceUvBound : Int) ≤ vkceHeArea2Contrib segs he ∧
      vkceHeArea2Contrib segs he ≤ (4 * vkceUvBound * vkceUvBound : Int) := by
    intro he
    unfold vkceHeArea2Contrib vkceHePts
    have hS : vkceInUv (segs.getD he.segId default).u0 ∧
        vkceInUv (segs.getD he.segId default).v0 ∧
        vkceInUv (segs.getD he.segId default).u1 ∧
        vkceInUv (segs.getD he.segId default).v1 := by
      by_cases hi : he.segId < segs.length
      · have hEq : segs.getD he.segId default = segs[he.segId] := by simp [List.getD, hi]
        rw [hEq]; exact hSegsIn _ (List.getElem_mem hi)
      · have hEq : segs.getD he.segId default = default := by
          simp [List.getD, Nat.not_lt.mp hi]
        rw [hEq]; unfold vkceInUv vkceUvBound; exact ⟨by decide, by decide, by decide, by decide⟩
    have hMul : ∀ a b : Int, -(2 * vkceUvBound) ≤ a → a ≤ 2 * vkceUvBound →
        -(2 * vkceUvBound) ≤ b → b ≤ 2 * vkceUvBound →
        -(4 * vkceUvBound * vkceUvBound : Int) ≤ a * b ∧
        a * b ≤ (4 * vkceUvBound * vkceUvBound : Int) := by
      intro a b ha1 ha2 hb1 hb2
      have h1 : a.natAbs ≤ 2 * 268435456 := by unfold vkceUvBound at *; omega
      have h2 : b.natAbs ≤ 2 * 268435456 := by unfold vkceUvBound at *; omega
      have hm : a.natAbs * b.natAbs ≤ (2 * 268435456) * (2 * 268435456) := Nat.mul_le_mul h1 h2
      have hab : (a * b).natAbs = a.natAbs * b.natAbs := Int.natAbs_mul a b
      unfold vkceUvBound; omega
    dsimp only [vkceInUv] at hS
    by_cases hd : he.dirSense = 0
    · rw [ite_eq_left hd]; dsimp only
      exact hMul _ _ (by omega) (by omega) (by omega) (by omega)
    · rw [ite_eq_right hd]; dsimp only
      exact hMul _ _ (by omega) (by omega) (by omega) (by omega)
  have hInOfCnt : ∀ (cnt : Nat) (area2 : Int), cnt ≤ 2 * vkceMaxSegs →
      -((cnt : Int) * (4 * vkceUvBound * vkceUvBound : Int)) ≤ area2 →
      area2 ≤ (cnt : Int) * (4 * vkceUvBound * vkceUvBound : Int) → vkceInI128 area2 := by
    intro cnt area2 hc hL hH
    have hcI : (cnt : Int) ≤ 1024 := by unfold vkceMaxSegs at hc; omega
    have h1 : (cnt : Int) * (4 * vkceUvBound * vkceUvBound : Int) ≤
        1024 * (4 * vkceUvBound * vkceUvBound : Int) :=
      Int.mul_le_mul_of_nonneg_right hcI (by decide)
    unfold vkceUvBound at h1 hL hH; constructor <;> omega
  have hOne : ∀ (loopId startH fuel cur cnt : Nat) (area2 : Int)
      (vis : List Bool) (hs : List VkceUvHeModel),
      fuel + cnt ≤ 2 * vkceMaxSegs →
      -((cnt : Int) * (4 * vkceUvBound * vkceUvBound : Int)) ≤ area2 →
      area2 ≤ (cnt : Int) * (4 * vkceUvBound * vkceUvBound : Int) →
      let r := vkceTraceOneLoop segs loopId startH fuel cur vis hs cnt area2
      r.2.1.length = hs.length ∧
      (∀ h < hs.length,
        (r.2.1.getD h default).v0 = (hs.getD h default).v0 ∧
        (r.2.1.getD h default).v1 = (hs.getD h default).v1 ∧
        (r.2.1.getD h default).twin = (hs.getD h default).twin ∧
        (r.2.1.getD h default).next = (hs.getD h default).next ∧
        (r.2.1.getD h default).prev = (hs.getD h default).prev) ∧
      r.2.2.areaSgn = vkceIntSign (vkabI128Val r.2.2.area2) := by
    intro loopId startH fuel
    induction fuel with
    | zero =>
      intro cur cnt area2 vis hs hF hLo hHi
      unfold vkceTraceOneLoop; dsimp only
      rw [vkce_i128_val_ofInt_arr (hInOfCnt cnt area2 (by omega) hLo hHi)]
      exact ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    | succ f ih =>
      intro cur cnt area2 vis hs hF hLo hHi
      unfold vkceTraceOneLoop; dsimp only
      by_cases hV : vis.getD cur true = true
      · rw [ite_eq_left hV]; dsimp only
        rw [vkce_i128_val_ofInt_arr (hInOfCnt cnt area2 (by omega) hLo hHi)]
        exact ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      · rw [ite_eq_right hV]
        have hCB := hContribBnd (hs.getD cur default)
        have hAdd : ((cnt + 1 : Nat) : Int) * (4 * vkceUvBound * vkceUvBound : Int) =
            (cnt : Int) * (4 * vkceUvBound * vkceUvBound : Int) +
              (4 * vkceUvBound * vkceUvBound : Int) := by
          rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
        have hLo' : -(((cnt + 1 : Nat) : Int) * (4 * vkceUvBound * vkceUvBound : Int)) ≤
            area2 + vkceHeArea2Contrib segs (hs.getD cur default) := by rw [hAdd]; omega
        have hHi' : area2 + vkceHeArea2Contrib segs (hs.getD cur default) ≤
            ((cnt + 1 : Nat) : Int) * (4 * vkceUvBound * vkceUvBound : Int) := by rw [hAdd]; omega
        have hRec := ih (hs.getD cur default).next (cnt + 1)
          (area2 + vkceHeArea2Contrib segs (hs.getD cur default)) (vis.set cur true)
          (hs.set cur { hs.getD cur default with faceLoop := loopId })
          (by omega) hLo' hHi'
        refine ⟨by simpa using hRec.1, fun h hh => ?_, hRec.2.2⟩
        have hr := hRec.2.1 h (by simpa using hh)
        have hSet : ∀ j < hs.length,
            ((hs.set cur { hs.getD cur default with faceLoop := loopId }).getD j default).v0 =
              (hs.getD j default).v0 ∧
            ((hs.set cur { hs.getD cur default with faceLoop := loopId }).getD j default).v1 =
              (hs.getD j default).v1 ∧
            ((hs.set cur { hs.getD cur default with faceLoop := loopId }).getD j default).twin =
              (hs.getD j default).twin ∧
            ((hs.set cur { hs.getD cur default with faceLoop := loopId }).getD j default).next =
              (hs.getD j default).next ∧
            ((hs.set cur { hs.getD cur default with faceLoop := loopId }).getD j default).prev =
              (hs.getD j default).prev := by
          intro j hj
          simp only [List.getD, List.getElem?_set]
          by_cases hcj : cur = j
          · subst hcj; simp [hj]
          · simp [hcj]
        have hS := hSet h hh
        exact ⟨hr.1.trans hS.1, hr.2.1.trans hS.2.1, hr.2.2.1.trans hS.2.2.1,
          hr.2.2.2.1.trans hS.2.2.2.1, hr.2.2.2.2.trans hS.2.2.2.2⟩
  have hGo : ∀ (fuel h : Nat) (vis : List Bool) (curHes : List VkceUvHeModel)
      (accLoops : List VkceUvLoopModel),
      curHes.length = hes1.length → accLoops.length ≤ loopCap →
      (∀ k < hes1.length,
        (curHes.getD k default).v0 = (hes1.getD k default).v0 ∧
        (curHes.getD k default).v1 = (hes1.getD k default).v1 ∧
        (curHes.getD k default).twin = (hes1.getD k default).twin ∧
        (curHes.getD k default).next = (hes1.getD k default).next ∧
        (curHes.getD k default).prev = (hes1.getD k default).prev) →
      (∀ lp ∈ accLoops, lp.areaSgn = vkceIntSign (vkabI128Val lp.area2)) →
      vkceTraceAllLoops.go segs loopCap hes1.length fuel h vis curHes accLoops =
        some (hes2, loops) →
      hes2.length = hes1.length ∧ loops.length ≤ loopCap ∧
      (∀ k < hes1.length,
        (hes2.getD k default).v0 = (hes1.getD k default).v0 ∧
        (hes2.getD k default).v1 = (hes1.getD k default).v1 ∧
        (hes2.getD k default).twin = (hes1.getD k default).twin ∧
        (hes2.getD k default).next = (hes1.getD k default).next ∧
        (hes2.getD k default).prev = (hes1.getD k default).prev) ∧
      (∀ lp ∈ loops, lp.areaSgn = vkceIntSign (vkabI128Val lp.area2)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro h vis curHes accLoops hLen hCap hPres hLps hEq
      unfold vkceTraceAllLoops.go at hEq
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
      exact ⟨hLen, hCap, hPres, hLps⟩
    | succ f ih =>
      intro h vis curHes accLoops hLen hCap hPres hLps hEq
      unfold vkceTraceAllLoops.go at hEq
      by_cases hV : vis.getD h true = true
      · rw [ite_eq_left hV] at hEq; exact ih (h + 1) vis curHes accLoops hLen hCap hPres hLps hEq
      · rw [ite_eq_right hV] at hEq
        by_cases hLt : accLoops.length < loopCap
        · rw [ite_eq_left hLt] at hEq; dsimp only at hEq
          have hT := hOne accLoops.length h hes1.length h 0 0 vis curHes (by omega)
            (by simp) (by simp)
          let r := vkceTraceOneLoop segs accLoops.length h hes1.length h vis curHes 0 0
          exact ih (h + 1) r.1 r.2.1 (accLoops ++ [r.2.2])
            (by rw [hT.1, hLen]) (by simp; omega)
            (fun k hk => by
              have h1 := hT.2.1 k (by omega); have h2 := hPres k hk
              exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
                h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩)
            (fun lp hlp => by
              rcases List.mem_append.mp hlp with hOld | hNew
              · exact hLps lp hOld
              · rw [List.mem_singleton.mp hNew]; exact hT.2.2)
            hEq
        · rw [ite_eq_right hLt] at hEq; cases hEq
  exact hGo hes1.length 0 (List.replicate hes1.length false) hes1 [] rfl (Nat.zero_le _)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun _ h => by cases h) hTrace

/-- Universal DCEL soundness of `vkceArrangeUv2dEval`: whenever `rc = vkceOk`, proves exact
counts, fixed-point-free twin involution, bijective `next`/`prev` cycles, and exact loop
orientation signs `lp.areaSgn = vkceIntSign (vkabI128Val lp.area2)`. -/
public theorem vkce_arrange_uv_2d_ok_inv
    (desc : VkceUvArrDescModel) (segs : List VkceUvSegModel) (vertCap : Nat) :
    let (rc, verts, hes, loops) := vkceArrangeUv2dEval desc segs vertCap
    rc = vkceOk →
    hes.length = 2 * segs.length ∧ verts.length ≤ vertCap ∧ loops.length ≤ desc.loopCap ∧
    (∀ h < hes.length,
      let he := hes.getD h default
      he.twin < hes.length ∧ (hes.getD he.twin default).twin = h ∧ he.twin ≠ h ∧
      he.next < hes.length ∧ he.prev < hes.length ∧
      (hes.getD he.next default).prev = h ∧ (hes.getD he.prev default).next = h) ∧
    (∀ lp ∈ loops, lp.areaSgn = vkceIntSign (vkabI128Val lp.area2)) := by
  unfold vkceArrangeUv2dEval
  by_cases h1 : desc.nSegs = 0 ∨ vkceMaxSegs < desc.nSegs ∨ desc.nSegs ≠ segs.length
  · rw [ite_eq_left h1]; intro h; simp [vkceErrDegenerate, vkceOk] at h
  · rw [ite_eq_right h1]
    by_cases h2 : desc.uPeriod < 0 ∨ vkceUvBound < desc.uPeriod
    · rw [ite_eq_left h2]; intro h; simp [vkceErrDegenerate, vkceOk] at h
    · rw [ite_eq_right h2]
      by_cases h3 : desc.heCap < 2 * desc.nSegs ∨ desc.loopCap = 0
      · rw [ite_eq_left h3]; intro h; simp [vkceErrCapacity, vkceOk] at h
      · rw [ite_eq_right h3]
        by_cases h4 : (!(segs.all fun s =>
            decide (vkceInUv s.u0) && decide (vkceInUv s.v0) &&
            decide (vkceInUv s.u1) && decide (vkceInUv s.v1) &&
            !(s.u0 == s.u1 && s.v0 == s.v1) &&
            (if decide (0 < desc.uPeriod) then
               decide (0 ≤ s.u0) && decide (s.u0 ≤ desc.uPeriod) &&
               decide (0 ≤ s.u1) && decide (s.u1 ≤ desc.uPeriod)
             else true))) = true
        · rw [ite_eq_left h4]; intro h; simp [vkceErrDegenerate, vkceOk] at h
        · rw [ite_eq_right h4]; dsimp only
          by_cases h5 : (!((List.range desc.nSegs).all fun i =>
              (List.range desc.nSegs).all fun j =>
                if i < j then
                  vkceSegsNoncrossingB (segs.getD i default) (segs.getD j default) desc.uPeriod
                else true)) = true
          · rw [ite_eq_left h5]; intro h; simp [vkceErrIntersect, vkceOk] at h
          · rw [ite_eq_right h5]
            cases hBuild : vkceBuildInitHes segs desc.uPeriod vertCap with
            | none => intro h; simp [vkceErrCapacity, vkceOk] at h
            | some rB =>
              obtain ⟨verts, hes0⟩ := rB; dsimp only
              cases hLink : vkceLinkAllVerts segs hes0 verts.length with
              | none => intro h; simp [vkceErrIntersect, vkceOk] at h
              | some hes1 =>
                dsimp only
                cases hTrace : vkceTraceAllLoops segs hes1 desc.loopCap with
                | none => intro h; simp [vkceErrCapacity, vkceOk] at h
                | some rT =>
                  obtain ⟨hes2, loops⟩ := rT; dsimp only; intro _
                  have hSegsIn : ∀ s ∈ segs,
                      vkceInUv s.u0 ∧ vkceInUv s.v0 ∧ vkceInUv s.u1 ∧ vkceInUv s.v1 := by
                    have hAllT : (segs.all fun s =>
                        decide (vkceInUv s.u0) && decide (vkceInUv s.v0) &&
                        decide (vkceInUv s.u1) && decide (vkceInUv s.v1) &&
                        !(s.u0 == s.u1 && s.v0 == s.v1) &&
                        (if decide (0 < desc.uPeriod) then
                           decide (0 ≤ s.u0) && decide (s.u0 ≤ desc.uPeriod) &&
                           decide (0 ≤ s.u1) && decide (s.u1 ≤ desc.uPeriod)
                         else true)) = true := by
                      cases hE : (segs.all fun s =>
                        decide (vkceInUv s.u0) && decide (vkceInUv s.v0) &&
                        decide (vkceInUv s.u1) && decide (vkceInUv s.v1) &&
                        !(s.u0 == s.u1 && s.v0 == s.v1) &&
                        (if decide (0 < desc.uPeriod) then
                           decide (0 ≤ s.u0) && decide (s.u0 ≤ desc.uPeriod) &&
                           decide (0 ≤ s.u1) && decide (s.u1 ≤ desc.uPeriod)
                         else true)) with
                      | true => rfl
                      | false => rw [hE] at h4; exact absurd rfl h4
                    intro s hs
                    have hElem := (List.all_eq_true.mp hAllT) s hs
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hElem
                    exact ⟨hElem.1.1.1.1.1, hElem.1.1.1.1.2, hElem.1.1.1.2, hElem.1.1.2⟩
                  obtain ⟨hL0, hV0, hI0⟩ := vkce_buildInitHes_inv segs desc.uPeriod vertCap hBuild
                  obtain ⟨hL1, hI1⟩ := vkce_linkAllVerts_inv
                    (fun h hh => let hi := hI0 h hh
                      ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1,
                        hi.2.2.2.2.2.2.2⟩) hLink
                  have hLenB1 : hes1.length ≤ 2 * vkceMaxSegs := by omega
                  obtain ⟨hL2, hCap2, hI2, hLps2⟩ :=
                    vkce_traceAllLoops_inv hLenB1 hSegsIn hTrace
                  refine ⟨by omega, hV0, hCap2, fun h hh => ?_, hLps2⟩
                  have hh1 : h < hes1.length := by omega
                  have hh0 : h < hes0.length := by omega
                  have hi0 := hI0 h hh0
                  have hi1 := hI1 h hh1
                  have hi2 := hI2 h hh1
                  have hTwEq : (hes2.getD h default).twin = (hes0.getD h default).twin :=
                    hi2.2.2.1.trans hi1.2.2.1
                  have hTwLt1 : (hes2.getD h default).twin < hes1.length := by
                    rw [hTwEq]; omega
                  have hTwLt0 : (hes2.getD h default).twin < hes0.length := by omega
                  have hTwTw : (hes2.getD (hes2.getD h default).twin default).twin = h := by
                    rw [(hI2 _ hTwLt1).2.2.1, (hI1 _ hTwLt1).2.2.1, (hI0 _ hTwLt0).2.2.1,
                      hTwEq, hi0.2.2.1]
                    exact vkce_xor1_inv h
                  have hTwNe : (hes2.getD h default).twin ≠ h := by
                    rw [hTwEq, hi0.2.2.1]; split <;> omega
                  have hNxtEq : (hes2.getD h default).next = (hes1.getD h default).next :=
                    hi2.2.2.2.1
                  have hPrvEq : (hes2.getD h default).prev = (hes1.getD h default).prev :=
                    hi2.2.2.2.2
                  have hNxtLt : (hes2.getD h default).next < hes1.length := by
                    rw [hNxtEq]; exact hi1.2.2.2.2.2.1
                  have hPrvLt : (hes2.getD h default).prev < hes1.length := by
                    rw [hPrvEq]; exact hi1.2.2.2.2.2.2.1
                  refine ⟨by omega, hTwTw, hTwNe, by omega, by omega, ?_, ?_⟩
                  · rw [(hI2 _ hNxtLt).2.2.2.2, hNxtEq]; exact hi1.2.2.2.2.2.2.2.1
                  · rw [(hI2 _ hPrvLt).2.2.2.1, hPrvEq]; exact hi1.2.2.2.2.2.2.2.2

#assert_std3 vkce_arrange_uv_2d_ok_inv

end LeanQbe.T.Examples.BRep.Proofs
