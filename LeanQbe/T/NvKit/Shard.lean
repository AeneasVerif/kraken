/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.NvKit.UFlat
public import LeanQbe.T.ModuleLink
import LeanQbe.T.NvKit.UFlatLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Checkpointed Sharded Kernel-Evaluation & `Func.wp` Lifting (`NvKit.Shard`)

Arch-free (`0` ISA/Kraken imports, `<= std3`) checkpointed composition layer built on `NvKit.WTree`
and `NvKit.UFlat`:
- `USlabRun`: strictly-positive inductive relation composing arbitrary DAGs of checkpointed
  `interpUMemo` shards (where each shard caches previously certified `USlabRun` sub-calls in
  `cache : List UCallMemo`).
- Soundness (`interpUMemo_wp_sound`, `USlabRun.wp_sound`, `USlabRun.wp_pin`): mirrors
  `NvKit.InterpPin.wp_pin_of_runCall`, pinning any `Func.wp` postcondition under
  `Env.ofModule M Γ` to the concrete checkpointed `(rets, s_out)`.
- Completeness & dual-arch drop-in (`uSlabRunEnv`, `uSlabRunEnv_wp_of_mem`,
  `uSlabRunEnv_of_run_q`, `uSlabRunEnv_of_run`, `uSlabRunEnv_noExit`, `ModuleOk.or_uSlabRunEnv`):
  mirrors `slabEnv` / `slabEnv_wp_of_mem` / `slabEnv_of_runCall_q` for direct use with x86-64
  and AArch64 `fullCert.host` machine lifts.
-/

set_option autoImplicit false

namespace LeanQbe.T.NvKit

open Std.ExtHashMap
open LeanQbe.T

public section

/-! ## 1. `ValRep` / `TupValRep` Injectivity & List Helpers -/

theorem ValRep.inj {t : Ty} {v1 v2 : Val t} {n : Nat}
    (h1 : ValRep t v1 n) (h2 : ValRep t v2 n) : v1 = v2 := by
  cases t with
  | bool =>
    dsimp only [ValRep] at h1 h2
    cases v1 <;> cases v2 <;> simp_all [Bool.toNat]
  | bits w =>
    dsimp only [ValRep] at h1 h2
    exact BitVec.eq_of_toNat_eq (h1.symm.trans h2)
  | float _ => cases h1
  | pair _ _ => cases h1

theorem TupValRep.inj :
    {ts : List Ty} → {xs ys : Tup Val ts} → {ns : List Nat} →
    TupValRep xs ns → TupValRep ys ns → xs = ys
  | [], (), (), _, _, _ => rfl
  | _ :: _, (_, _), (_, _), _ :: _, ⟨h1, hr1⟩, ⟨h2, hr2⟩ =>
    Prod.ext (ValRep.inj h1 h2) (TupValRep.inj hr1 hr2)
  | _ :: _, _, _, [], h1, _ => nomatch h1

private theorem pushTypes_append {α : Type} :
    (ts acc : List α) → pushTypes ts acc = pushTypes ts [] ++ acc
  | [], _ => rfl
  | t :: ts, acc => by
    change pushTypes ts (t :: acc) = pushTypes ts [t] ++ acc
    rw [pushTypes_append ts (t :: acc), pushTypes_append ts [t]]
    simp only [List.append_assoc, List.singleton_append]

private theorem pushTup_append {α : Type} {f : α → Type} :
    {ts : List α} → (xs : Tup f ts) → (acc : List ((a : α) × f a)) →
    pushTup xs acc = pushTup xs [] ++ acc
  | [], (), _ => rfl
  | _ :: _, (x, xs), acc => by
    change pushTup xs (⟨_, x⟩ :: acc) = pushTup xs [⟨_, x⟩] ++ acc
    rw [pushTup_append xs (⟨_, x⟩ :: acc), pushTup_append xs [⟨_, x⟩]]
    simp only [List.append_assoc, List.singleton_append]

private theorem compileUBlocks_acc {sigs : List SigEntry} {Δ : List (List Ty)}
    {Γ : List Ty} {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (acc : List UFlat) →
    compileUBlocks sigs Δ Γ bodies acc =
      (compileUBlocks sigs Δ Γ bodies []).map (· ++ acc)
  | [], .nil, _ => rfl
  | _ :: _, .cons b bs, acc => by
    change (match compileU sigs Δ _ b with
      | some ub => compileUBlocks sigs Δ Γ bs (ub :: acc) | none => none) =
      (match compileU sigs Δ _ b with
      | some ub => compileUBlocks sigs Δ Γ bs [ub] | none => none).map (· ++ acc)
    cases compileU sigs Δ _ b with
    | none => rfl
    | some ub =>
      dsimp only
      rw [compileUBlocks_acc bs (ub :: acc), compileUBlocks_acc bs [ub]]
      cases compileUBlocks sigs Δ Γ bs [] <;> simp [List.append_assoc]

private theorem listGet?_append_left {α : Type} :
    ∀ (xs ys : List α) (i : Nat), i < xs.length → listGet? (xs ++ ys) i = listGet? xs i
  | [], _, _, h => nomatch h
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, i + 1, h =>
    listGet?_append_left xs ys i (Nat.lt_of_succ_lt_succ h)

private theorem listGet?_append_right {α : Type} :
    ∀ (xs ys : List α) (i : Nat), xs.length ≤ i →
      listGet? (xs ++ ys) i = listGet? ys (i - xs.length)
  | [], _, _, _ => rfl
  | _ :: _, _, 0, h => nomatch h
  | _ :: xs, ys, i + 1, h => by
    have h' : xs.length ≤ i := Nat.le_of_succ_le_succ h
    dsimp only [List.cons_append, listGet?]
    simpa [Nat.succ_sub_succ] using listGet?_append_right xs ys i h'

private theorem nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m < n, P m) → P n) (n : Nat) : P n :=
  Nat.strongRecOn n h

private theorem listGetUFlat_eq_listGet? :
    ∀ (xs : List UFlat) (i : Nat), listGetUFlat xs i = listGet? xs i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => listGetUFlat_eq_listGet? xs i

private theorem ble_succ_eq_true_iff (j n : Nat) :
    Nat.ble (Nat.add j 1) n = true ↔ j < n := by
  rw [Nat.ble_eq]; change j + 1 ≤ n ↔ j < n; omega

private theorem nodup_map_eq_of_mem {α β : Type _} {f : α → β} {xs : List α}
    (hnd : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (heq : f a = f b) :
    a = b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (heq ▸ List.mem_map_of_mem hb') hnd.1
    · exact absurd (heq.symm ▸ List.mem_map_of_mem ha') hnd.1
    · exact ih hnd.2 ha' hb'

private theorem castListTy_refl {V : List Ty → Type} (ts : List Ty) (v : V ts) :
    castListTy ts ts v = some v := by
  dsimp only [castListTy]
  cases h : listTyDecEq ts ts with
  | isFalse hne => exact absurd rfl hne
  | isTrue _ => rfl

/-- Exact memory reconstruction from `WSlab.Rel`: `m` equals the `s.len`-byte region read from
`s.tree` at `BitVec.ofNat 64 s.base`. -/
theorem WSlab.mem_eq_of_rel {s : WSlab} {m : Mem 64} (hrel : s.Rel m) :
    m = (WTree.getBytesAux s.depth s.tree 0 s.len).At (BitVec.ofNat 64 s.base) := by
  rcases hrel with ⟨_, _, hlen, _, hget⟩
  let allBs := WTree.getBytesAux s.depth s.tree 0 s.len
  have hall_len : allBs.length = s.len := WTree.getBytesAux_length s.depth s.tree s.len 0
  apply Std.ExtHashMap.ext_getElem?
  intro p
  rw [hget p, get?_At allBs (BitVec.ofNat 64 s.base) p (by rw [hall_len, ← M64_eq]; exact hlen)]
  by_cases hlt : (p - BitVec.ofNat 64 s.base).toNat < s.len
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem?_eq_getElem (by rw [hall_len]; exact hlt)]
    have hidx : allBs[(p - BitVec.ofNat 64 s.base).toNat]'(by rw [hall_len]; exact hlt) =
        WTree.getByte s.depth s.tree (p - BitVec.ofNat 64 s.base).toNat := by
      simp only [allBs, WTree.getBytesAux_eq_map, List.getElem_map, List.getElem_range,
        Nat.zero_add]
    rw [hidx]
  · simp only [hlt, ↓reduceIte]
    exact (List.getElem?_eq_none (by rw [hall_len]; omega)).symm

/-! ## 2. Checkpointed Sharded Execution Relation (`USlabRun`) -/

/-- Strictly-positive inductive relation capturing DAG-composed checkpointed untyped slab
evaluations of functions in module `M`. Each node may memoize any already-certified `USlabRun`
sub-calls in `cache`. -/
inductive USlabRun (M : Module) :
    (f : Sym) → (as bs : List Ty) → List Nat → WSlab → List Nat → WSlab → Prop where
  | of_interpUMemo {tblD sigs utbl} (htbl : UTblCompiles M tblD sigs utbl)
      {cache : List UCallMemo}
      (hcache : ∀ e ∈ cache, ∀ f as bs, sigs[e.fnId]? = some (f, as, bs) →
        USlabRun M f as bs e.args e.memIn e.rets e.memOut)
      {fuel fnId f as bs uf xs rets s s'}
      (hsig : sigs[fnId]? = some (f, as, bs))
      (hl : UTbl.get tblD utbl fnId = some uf)
      (hrun : interpUMemo tblD utbl cache fuel [] (pushListRev xs []) uf s = some (rets, s')) :
      USlabRun M f as bs xs s rets s'

/-! ## 3. Soundness (`interpUMemo_wp_sound`, `USlabRun.wp_sound`, `USlabRun.wp_pin`) -/

private def uMkJsFromTBlocks (tblD : Nat) (utbl : UTbl) (cache : List UCallMemo) (fuel : Nat)
    {rs : List Ty} (Q : Post rs) (sigs : List SigEntry) (Δ : List (List Ty)) (Γ : List Ty)
    (frame_ls : List UFrame) (uvs : List Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → Tup Cont sig
  | [], .nil => ()
  | ts :: _, .cons b bs =>
    let J : Cont ts :=
      match compileU sigs Δ (pushTypes ts Γ) b with
      | some ub =>
        fun xs m' => ∀ f ≤ fuel, ∀ ns s s' ures, TupValRep xs ns → s.Rel m' →
          interpUMemo tblD utbl cache f frame_ls (pushListRev ns uvs) ub s = some (ures, s') →
          ∃ vres m'', TupValRep vres ures ∧ s'.Rel m'' ∧ Q vres m''
      | none => fun _ _ => False
    (J, uMkJsFromTBlocks tblD utbl cache fuel Q sigs Δ Γ frame_ls uvs bs)

private inductive UEntriesRel (tblD : Nat) (utbl : UTbl) (cache : List UCallMemo) (fuel : Nat)
    {rs : List Ty} (Q : Post rs) (ls_tgt : List UFrame) (uvs_saved : List Nat) :
    List UFlat → List ((ts : List Ty) × Cont ts) → List (List Ty) → Prop where
  | nil : UEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved [] [] []
  | cons {ts : List Ty} (ub : UFlat) (J : Cont ts)
      {entries : List UFlat} {seg : List ((ts : List Ty) × Cont ts)} {Δseg : List (List Ty)} :
      (∀ f ≤ fuel, ∀ (xs : Tup Val ts) (ns : List Nat) m' s s' ures,
        TupValRep xs ns → J xs m' → s.Rel m' →
        interpUMemo tblD utbl cache f ls_tgt (pushListRev ns uvs_saved) ub s = some (ures, s') →
        ∃ vres m'', TupValRep vres ures ∧ s'.Rel m'' ∧ Q vres m'') →
      UEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved entries seg Δseg →
      UEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved
        (ub :: entries) (⟨ts, J⟩ :: seg) (ts :: Δseg)

private theorem uEntriesRel_mono {tblD utbl cache fuel fuel'} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {ls_tgt uvs_saved entries seg Δseg}
    (h : UEntriesRel tblD utbl cache fuel' Q ls_tgt uvs_saved entries seg Δseg) :
    UEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved entries seg Δseg := by
  induction h with
  | nil => exact .nil
  | cons ub J hJ _ ih => exact .cons ub J (fun f hf => hJ f (Nat.le_trans hf hle)) ih

private theorem uEntriesRel_append {tblD utbl cache fuel} {rs : List Ty} {Q : Post rs}
    {ls_tgt uvs_saved e1 e2 s1 s2 d1 d2}
    (h1 : UEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved e1 s1 d1)
    (h2 : UEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved e2 s2 d2) :
    UEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved (e1 ++ e2) (s1 ++ s2) (d1 ++ d2) := by
  induction h1 with
  | nil => exact h2
  | cons ub J hJ _ ih => simp only [List.cons_append]; exact .cons ub J hJ ih

private theorem uEntriesRel_lengths {tblD utbl cache fuel} {rs : List Ty} {Q : Post rs}
    {ls_tgt uvs_saved entries seg Δseg}
    (h : UEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved entries seg Δseg) :
    entries.length = seg.length ∧ seg.length = Δseg.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ ih => simp [ih.1, ih.2]

private theorem uEntriesRel_listGet? {tblD utbl cache fuel} {rs : List Ty} {Q : Post rs}
    {ls_tgt uvs_saved entries seg Δseg}
    (hrel : UEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved entries seg Δseg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx, listGet? Δseg idx with
      | some ub, some ⟨ts, J⟩, some ts' =>
        ∃ _ : ts = ts', ∀ f ≤ fuel, ∀ (xs : Tup Val ts) (ns : List Nat) m' s s' ures,
          TupValRep xs ns → J xs m' → s.Rel m' →
          interpUMemo tblD utbl cache f ls_tgt (pushListRev ns uvs_saved) ub s = some (ures, s') →
          ∃ vres m'', TupValRep vres ures ∧ s'.Rel m'' ∧ Q vres m''
      | none, none, none => True
      | _, _, _ => False
  | 0 => by
    cases hrel with
    | nil => trivial
    | cons _ _ hJ _ => exact ⟨rfl, hJ⟩
  | idx + 1 => by
    cases hrel with
    | nil => trivial
    | cons _ _ _ hrest => exact uEntriesRel_listGet? hrest idx

private theorem uEntriesRel_of_compileUBlocks {tblD utbl cache fuel} {rs : List Ty}
    (Q : Post rs) (sigs : List SigEntry) (Δ : List (List Ty)) (Γ : List Ty)
    (frame_ls : List UFrame) (uvs : List Nat) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → {ubodies : List UFlat} →
    compileUBlocks sigs Δ Γ bodies [] = some ubodies →
    UEntriesRel tblD utbl cache fuel Q frame_ls uvs ubodies
      (pushTup (uMkJsFromTBlocks tblD utbl cache fuel Q sigs Δ Γ frame_ls uvs bodies) [])
      (pushTypes sig [])
  | [], .nil, _, hc => by cases hc; exact .nil
  | ts :: rest, .cons b bs, ubodies, hc => by
    change (match compileU sigs Δ (pushTypes ts Γ) b with
      | some ub => compileUBlocks sigs Δ Γ bs [ub] | none => none) = some ubodies at hc
    cases hb : compileU sigs Δ (pushTypes ts Γ) b with
    | none => rw [hb] at hc; cases hc
    | some ub =>
      rw [hb] at hc; dsimp only at hc; rw [compileUBlocks_acc bs [ub]] at hc
      cases hbs : compileUBlocks sigs Δ Γ bs [] with
      | none => rw [hbs] at hc; cases hc
      | some pre =>
        rw [hbs] at hc; cases hc
        dsimp only [uMkJsFromTBlocks]
        change UEntriesRel tblD utbl cache fuel Q frame_ls uvs (pre ++ [ub])
          (pushTup (uMkJsFromTBlocks tblD utbl cache fuel Q sigs Δ Γ frame_ls uvs bs) [⟨ts, _⟩])
          (pushTypes rest [ts])
        rw [pushTup_append _ [⟨ts, _⟩], pushTypes_append rest [ts]]
        refine uEntriesRel_append (uEntriesRel_of_compileUBlocks Q sigs Δ Γ frame_ls uvs bs hbs) ?_
        refine .cons ub _ ?_ .nil
        intro f hf xs ns m' s s' ures hrep hJ hSrel hrun
        rw [hb] at hJ
        exact hJ f hf ns s s' ures hrep hSrel hrun

private theorem uClosed_of_mkJs {tblD utbl cache fuel} {rs : List Ty}
    (Γe : Env) (Q : Post rs) (X : XPost) (sigs : List SigEntry) (Δ : List (List Ty))
    (Γ : List Ty) (frame_ls : List UFrame) (vs : List ((t : Ty) × Val t)) (uvs : List Nat)
    (ls_d' : List ((ts : List Ty) × Cont ts)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → {ubodies : List UFlat} →
    compileUBlocks sigs Δ Γ bodies [] = some ubodies →
    (∀ {ts : List Ty} (b : TFlat rs) (ub : UFlat),
      compileU sigs Δ (pushTypes ts Γ) b = some ub →
      ∀ (xs : Tup Val ts) (ns : List Nat) (m' : Mem 64),
        TupValRep xs ns →
        wp Γe Q X (denote Val Cont b (pushTup xs vs) ls_d') m' →
        ∀ f ≤ fuel, ∀ s s' ures, s.Rel m' →
          interpUMemo tblD utbl cache f frame_ls (pushListRev ns uvs) ub s = some (ures, s') →
          ∃ vres m'', TupValRep vres ures ∧ s'.Rel m'' ∧ Q vres m'') →
    Closed Γe Q X (denoteB Val Cont bodies vs ls_d')
      (uMkJsFromTBlocks tblD utbl cache fuel Q sigs Δ Γ frame_ls uvs bodies)
  | [], .nil, _, _, _ => trivial
  | ts :: _, .cons b bs, _, hc, hIH => by
    change (match compileU sigs Δ (pushTypes ts Γ) b with
      | some ub => compileUBlocks sigs Δ Γ bs [ub] | none => none) = some _ at hc
    cases hb : compileU sigs Δ (pushTypes ts Γ) b with
    | none => rw [hb] at hc; cases hc
    | some ub =>
      rw [hb] at hc; dsimp only at hc; rw [compileUBlocks_acc bs [ub]] at hc
      cases hbs : compileUBlocks sigs Δ Γ bs [] with
      | none => rw [hbs] at hc; cases hc
      | some pre =>
        dsimp only [Closed, denoteB]
        refine ⟨?_, uClosed_of_mkJs Γe Q X sigs Δ Γ frame_ls vs uvs ls_d' bs hbs hIH⟩
        intro xs m' hwp
        change (match compileU sigs Δ (pushTypes ts Γ) b with
          | some ub => fun xs m' => ∀ f ≤ fuel, ∀ (ns : List Nat) (s s' : WSlab) ures,
              TupValRep xs ns → s.Rel m' →
              interpUMemo tblD utbl cache f frame_ls (pushListRev ns uvs) ub s = some (ures, s') →
              ∃ vres m'', TupValRep vres ures ∧ s'.Rel m'' ∧ Q vres m''
          | none => fun _ _ => False) xs m'
        rw [hb]
        intro f hf ns s s' ures hrep hSrel hrun
        exact hIH b ub hb xs ns m' hrep hwp f hf s s' ures hSrel hrun

private inductive UFramesRel (tblD : Nat) (utbl : UTbl) (cache : List UCallMemo) (fuel : Nat)
    {rs : List Ty} (Q : Post rs) :
    List UFrame → List ((ts : List Ty) × Cont ts) → List (List Ty) → Prop where
  | nil : UFramesRel tblD utbl cache fuel Q [] [] []
  | cons (frame : UFrame) (rest : List UFrame)
      (seg ls_d' : List ((ts : List Ty) × Cont ts)) (Δseg Δ' : List (List Ty)) :
      UEntriesRel tblD utbl cache fuel Q (frame :: rest) frame.vs frame.entries seg Δseg →
      UFramesRel tblD utbl cache fuel Q rest ls_d' Δ' →
      UFramesRel tblD utbl cache fuel Q (frame :: rest) (seg ++ ls_d') (Δseg ++ Δ')

private theorem uFramesRel_mono {tblD utbl cache fuel fuel'} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {ls_i ls_d Δ}
    (h : UFramesRel tblD utbl cache fuel' Q ls_i ls_d Δ) :
    UFramesRel tblD utbl cache fuel Q ls_i ls_d Δ := by
  induction h with
  | nil => exact .nil
  | cons frame rest seg ls_d' Δseg Δ' hE _ ih =>
    exact .cons frame rest seg ls_d' Δseg Δ' (uEntriesRel_mono hle hE) ih

private theorem uFramesRel_lookup {tblD utbl cache fuel} {rs : List Ty} {Q : Post rs}
    {ls_i ls_d Δ} (hrel : UFramesRel tblD utbl cache fuel Q ls_i ls_d Δ) :
    ∀ {ts : List Ty} {j : Nat} {j' : Cont ts},
      listGet? Δ j = some ts →
      lookupL ls_d ts j = some j' →
      ∃ ub uvs_tgt ls_tgt,
        lookupULabel ls_i j = some (ub, uvs_tgt, ls_tgt) ∧
        ∀ f ≤ fuel, ∀ (xs : Tup Val ts) (ns : List Nat) m' s s' ures,
          TupValRep xs ns → j' xs m' → s.Rel m' →
          interpUMemo tblD utbl cache f ls_tgt (pushListRev ns uvs_tgt) ub s = some (ures, s') →
          ∃ vres m'', TupValRep vres ures ∧ s'.Rel m'' ∧ Q vres m'' := by
  induction hrel with
  | nil => intro _ j _ hΔ _; cases j <;> cases hΔ
  | cons frame rest seg ls_d' Δseg Δ' hE _ ih =>
    intro ts j j' hΔ hj
    obtain ⟨hl1, hl2⟩ := uEntriesRel_lengths hE
    dsimp only [lookupULabel]
    cases hble : Nat.ble (Nat.add j 1) frame.entries.length
    · dsimp only
      have hge : frame.entries.length ≤ j := by
        have hiff := ble_succ_eq_true_iff j frame.entries.length
        rw [hble] at hiff
        have hnot : ¬ (j < frame.entries.length) := fun hlt => by cases hiff.mpr hlt
        omega
      rw [listGet?_append_right Δseg Δ' j (by omega)] at hΔ
      dsimp only [lookupL] at hj
      rw [listGet?_append_right seg ls_d' j (by omega)] at hj
      have hsub1 : j - Δseg.length = j - frame.entries.length := by omega
      have hsub2 : j - seg.length = j - frame.entries.length := by omega
      rw [hsub1] at hΔ; rw [hsub2] at hj
      exact ih hΔ hj
    · dsimp only
      have hlt : j < frame.entries.length := (ble_succ_eq_true_iff j frame.entries.length).mp hble
      rw [listGet?_append_left Δseg Δ' j (by omega)] at hΔ
      dsimp only [lookupL] at hj
      rw [listGet?_append_left seg ls_d' j (by omega)] at hj
      have hget := uEntriesRel_listGet? hE j
      rw [listGetUFlat_eq_listGet?]
      cases hg1 : listGet? frame.entries j with
      | none =>
        cases hg2 : listGet? seg j with
        | none => rw [hg2] at hj; cases hj
        | some _ => rw [hg1, hg2, hΔ] at hget; exact hget.elim
      | some ub =>
        cases hg2 : listGet? seg j with
        | none => rw [hg1, hg2, hΔ] at hget; exact hget.elim
        | some entry' =>
          rcases entry' with ⟨ts_s, J⟩
          rw [hg1, hg2, hΔ] at hget
          rcases hget with ⟨rfl, hJ⟩
          rw [hg2] at hj; dsimp only at hj; rw [castListTy_refl] at hj; cases hj
          exact ⟨ub, frame.vs, frame :: rest, rfl, hJ⟩

private theorem interpUMemoStep_wp_sound {Γ : Env} {M : Module} (hM : ModuleOk Γ M)
    {tblD : Nat} {sigs : List SigEntry} {utbl : UTbl}
    (htbl : UTblCompiles M tblD sigs utbl)
    {cache : List UCallMemo}
    (hcache_sound : ∀ e ∈ cache, ∀ f as bs, sigs[e.fnId]? = some (f, as, bs) →
      ∀ (vxs : Tup Val as) (m : Mem 64) (P : Post bs) (E : XPost),
        TupValRep vxs e.args → e.memIn.Rel m → Env.ofModule M Γ f as bs vxs m P E →
        ∃ (vrets : Tup Val bs) (m' : Mem 64),
          TupValRep vrets e.rets ∧ e.memOut.Rel m' ∧ P vrets m')
    {fuel : Nat}
    (hih : ∀ f ≤ fuel, ∀ {rs : List Ty} (Q : Post rs) (X : XPost)
      (Δ : List (List Ty)) (Γt : List Ty) (ls_i : List UFrame)
      (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (uvs : List Nat) (tf : TFlat rs) (uf : UFlat)
      (s s' : WSlab) (ures : List Nat) (m : Mem 64),
      compileU sigs Δ Γt tf = some uf →
      UFramesRel tblD utbl cache f Q ls_i ls_d Δ →
      EnvRel Γt vs uvs → s.Rel m →
      wp (Env.ofModule M Γ) Q X (denote Val Cont tf vs ls_d) m →
      interpUMemo tblD utbl cache f ls_i uvs uf s = some (ures, s') →
      ∃ vres m', TupValRep vres ures ∧ s'.Rel m' ∧ Q vres m') :
    ∀ {rs : List Ty} (tf : TFlat rs) (Q : Post rs) (X : XPost)
      (Δ : List (List Ty)) (Γt : List Ty) (ls_i : List UFrame)
      (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (uvs : List Nat) (uf : UFlat)
      (s s' : WSlab) (ures : List Nat) (m : Mem 64),
      compileU sigs Δ Γt tf = some uf →
      UFramesRel tblD utbl cache fuel Q ls_i ls_d Δ →
      EnvRel Γt vs uvs → s.Rel m →
      wp (Env.ofModule M Γ) Q X (denote Val Cont tf vs ls_d) m →
      interpUMemoStep tblD utbl cache (interpUMemo tblD utbl cache fuel) ls_i uvs uf s =
        some (ures, s') →
      ∃ vres m', TupValRep vres ures ∧ s'.Rel m' ∧ Q vres m'
  | _, .let_ op k, Q, X, Δ, Γt, ls_i, ls_d, vs, uvs, uf, s, s', ures, m,
      hcomp, hFrel, henv, hSrel, hwp, hrun => by
    dsimp only [compileU] at hcomp
    cases hop : compileOp Γt op with
    | none => rw [hop] at hcomp; cases hcomp
    | some mk =>
      rw [hop] at hcomp; dsimp only at hcomp
      cases hk : compileU sigs Δ _ k with
      | none => rw [hk] at hcomp; cases hcomp
      | some uk =>
        rw [hk] at hcomp; cases hcomp
        obtain ⟨dargs, r, ns, hdargs, hrep, hrun', hop_iff⟩ := compileOp_step hop henv hrun
        dsimp only [denote] at hwp; rw [hdargs] at hwp; dsimp only [wp, Op.wp] at hwp
        have hwp_k := (hop_iff _).mp hwp
        exact interpUMemoStep_wp_sound hM htbl hcache_sound hih k Q X Δ _ ls_i ls_d
          (pushTup r vs) (pushListRev ns uvs) uk s s' ures m
          hk hFrel (EnvRel.pushTup hrep henv) hSrel hwp_k hrun'
  | _, .load t a k, Q, X, Δ, Γt, ls_i, ls_d, vs, uvs, uf, s, s', ures, m,
      hcomp, hFrel, henv, hSrel, hwp, hrun => by
    dsimp only [compileU] at hcomp
    cases hcode : scalarMemCode t with
    | none => rw [hcode] at hcomp; cases hcomp
    | some nb =>
      cases ha : compileUArg Γt i64 a with
      | none => rw [hcode, ha] at hcomp; cases hcomp
      | some ua =>
        rw [hcode, ha] at hcomp; dsimp only at hcomp
        cases hk : compileU sigs Δ (t :: Γt) k with
        | none => rw [hk] at hcomp; cases hcomp
        | some uk =>
          rw [hk] at hcomp; cases hcomp
          obtain ⟨da, av, hda, hua, hrepa⟩ := compileUArg_eval henv ha
          dsimp only [interpUMemoStep] at hrun; rw [hua] at hrun; dsimp only at hrun
          cases hl : s.load nb av with
          | none => rw [hl] at hrun; cases hrun
          | some rv =>
            rw [hl] at hrun; dsimp only at hrun
            obtain ⟨v, hlv, hvrep⟩ := WSlab.load_sound hSrel hcode hrepa hl
            dsimp only [denote] at hwp; rw [hda] at hwp; dsimp only [wp] at hwp
            rcases hwp with ⟨v0, hlv0, hwp_k⟩
            rw [hlv, Option.some.injEq] at hlv0; subst hlv0
            exact interpUMemoStep_wp_sound hM htbl hcache_sound hih k Q X Δ (t :: Γt) ls_i ls_d
              (⟨t, v⟩ :: vs) (rv :: uvs) uk s s' ures m
              hk hFrel (.cons hvrep henv) hSrel hwp_k hrun
  | _, .store v a k, Q, X, Δ, Γt, ls_i, ls_d, vs, uvs, uf, s, s', ures, m,
      hcomp, hFrel, henv, hSrel, hwp, hrun => by
    dsimp only [compileU] at hcomp
    cases hcode : scalarMemCode _ with
    | none => rw [hcode] at hcomp; cases hcomp
    | some nb =>
      cases hv : compileUArg Γt _ v with
      | none => rw [hcode, hv] at hcomp; cases hcomp
      | some uv =>
        cases ha : compileUArg Γt i64 a with
        | none => rw [hcode, hv, ha] at hcomp; cases hcomp
        | some ua =>
          rw [hcode, hv, ha] at hcomp; dsimp only at hcomp
          cases hk : compileU sigs Δ Γt k with
          | none => rw [hk] at hcomp; cases hcomp
          | some uk =>
            rw [hk] at hcomp; cases hcomp
            obtain ⟨dv, vv, hdv, huv, hrepv⟩ := compileUArg_eval henv hv
            obtain ⟨da, av, hda, hua, hrepa⟩ := compileUArg_eval henv ha
            dsimp only [interpUMemoStep] at hrun; rw [huv, hua] at hrun; dsimp only at hrun
            cases hst : s.store nb av vv with
            | none => rw [hst] at hrun; cases hrun
            | some s1 =>
              rw [hst] at hrun; dsimp only at hrun
              obtain ⟨_, hrel1⟩ := WSlab.store_sound hSrel hcode hrepa hrepv hst
              dsimp only [denote] at hwp; rw [hdv, hda] at hwp; dsimp only [wp] at hwp
              exact interpUMemoStep_wp_sound hM htbl hcache_sound hih k Q X Δ Γt ls_i ls_d
                vs uvs uk s1 s' ures (LeanQbe.T.storeMem m _ da.val dv.val)
                hk hFrel henv hrel1 hwp.2 hrun
  | _, .call f (as := as) bs args k, Q, X, Δ, Γt, ls_i, ls_d, vs, uvs, uf, s, s', ures, m,
      hcomp, hFrel, henv, hSrel, hwp, hrun => by
    dsimp only [compileU] at hcomp
    cases hidx : findSigIdx (f, as, bs) sigs 0 with
    | none => rw [hidx] at hcomp; cases hcomp
    | some fnId =>
      cases ha : compileUArgs Γt args with
      | none => rw [hidx, ha] at hcomp; cases hcomp
      | some uargs =>
        rw [hidx, ha] at hcomp; dsimp only at hcomp
        cases hk : compileU sigs Δ (pushTypes bs Γt) k with
        | none => rw [hk] at hcomp; cases hcomp
        | some uk =>
          rw [hk] at hcomp; cases hcomp
          have hsig : sigs[fnId]? = some (f, as, bs) := by
            have h := (findSigIdx_some hidx).2; simpa using h
          obtain ⟨dargs, vargs, hdargs, huargs, hvargs⟩ := compileUArgs_eval henv ha
          dsimp only [denote] at hwp; rw [hdargs] at hwp; dsimp only [wp] at hwp
          rcases hwp with ⟨P, E, hG, hP, _⟩
          dsimp only [interpUMemoStep] at hrun; rw [huargs] at hrun; dsimp only at hrun
          cases hmem : lookupUMemo cache fnId vargs s with
          | some p =>
            rcases p with ⟨rets, s1⟩
            rw [hmem] at hrun; dsimp only at hrun
            obtain ⟨e, he, rfl, rfl, rfl, rfl, rfl⟩ := lookupUMemo_some hmem
            obtain ⟨vrets, m1, hvr, hm1, hPr⟩ := hcache_sound e he f _ bs hsig
              (vals dargs) m P E hvargs hSrel hG
            exact interpUMemoStep_wp_sound hM htbl hcache_sound hih k Q X Δ _ ls_i ls_d
              (pushTup vrets vs) (pushListRev e.rets uvs) uk
              e.memOut s' ures m1 hk hFrel (EnvRel.pushTup hvr henv) hm1 (hP vrets m1 hPr) hrun
          | none =>
            rw [hmem] at hrun; dsimp only at hrun
            cases hl : UTbl.get tblD utbl fnId with
            | none => rw [hl] at hrun; cases hrun
            | some callee =>
              rw [hl] at hrun; dsimp only at hrun
              cases hc : interpUMemo tblD utbl cache fuel [] (pushListRev vargs []) callee s with
              | none => rw [hc] at hrun; cases hrun
              | some p =>
                rcases p with ⟨rets, s1⟩
                rw [hc] at hrun; dsimp only at hrun
                obtain ⟨fn, hfn, hfn_sig, hfn_wf, hfn_comp⟩ := htbl fnId callee hl
                rw [hsig, Option.some.injEq] at hfn_sig
                rcases fn with ⟨fname, fas, frs, fbody⟩
                dsimp only [Fn.sig] at hfn_sig
                have hfeq := Prod.mk.inj hfn_sig
                have hf2 := Prod.mk.inj hfeq.2
                rcases hfeq with ⟨rfl, _⟩; rcases hf2 with ⟨rfl, rfl⟩
                have hwp_fn : Func.wp (Env.ofModule M Γ) fbody (vals dargs) m P E :=
                  hM.ofModule.wp_mem hfn hG
                have hwp_ren := Func.renorm_spec hfn_wf hwp_fn
                obtain ⟨vrets, m1, hvr, hm1, hPr⟩ := hih fuel (Nat.le_refl _) P E []
                  (pushTypes _ []) [] [] (pushTup (vals dargs) []) (pushListRev vargs [])
                  (reifyFunc fbody) callee s s1 rets m hfn_comp .nil
                  (EnvRel.pushTup hvargs .nil) hSrel hwp_ren hc
                exact interpUMemoStep_wp_sound hM htbl hcache_sound hih k Q X Δ _ ls_i ls_d
                  (pushTup vrets vs) (pushListRev rets uvs) uk
                  s1 s' ures m1 hk hFrel (EnvRel.pushTup hvr henv) hm1 (hP vrets m1 hPr) hrun
  | _, .jnz c t e, Q, X, Δ, Γt, ls_i, ls_d, vs, uvs, uf, s, s', ures, m,
      hcomp, hFrel, henv, hSrel, hwp, hrun => by
    dsimp only [compileU] at hcomp
    cases hc : compileUArg Γt .bool c with
    | none => rw [hc] at hcomp; cases hcomp
    | some uc =>
      cases ht : compileU sigs Δ Γt t with
      | none => rw [hc, ht] at hcomp; cases hcomp
      | some ut =>
        cases he : compileU sigs Δ Γt e with
        | none => rw [hc, ht, he] at hcomp; cases hcomp
        | some ue =>
          rw [hc, ht, he] at hcomp; cases hcomp
          obtain ⟨dc, cv, hdc, huc, hrc⟩ := compileUArg_eval henv hc
          dsimp only [ValRep] at hrc; subst hrc
          dsimp only [denote] at hwp; rw [hdc] at hwp; dsimp only [wp] at hwp
          dsimp only [interpUMemoStep] at hrun; rw [huc] at hrun; dsimp only at hrun
          cases hval : dc.val with
          | true =>
            rw [hval] at hrun; dsimp only [Bool.toNat] at hrun
            exact interpUMemoStep_wp_sound hM htbl hcache_sound hih t Q X Δ Γt ls_i ls_d
              vs uvs ut s s' ures m ht hFrel henv hSrel (hwp.1 hval) hrun
          | false =>
            rw [hval] at hrun; dsimp only [Bool.toNat] at hrun
            exact interpUMemoStep_wp_sound hM htbl hcache_sound hih e Q X Δ Γt ls_i ls_d
              vs uvs ue s s' ures m he hFrel henv hSrel (hwp.2 hval) hrun
  | _, .jump j args, Q, X, Δ, Γt, ls_i, ls_d, vs, uvs, uf, s, s', ures, m,
      hcomp, hFrel, henv, hSrel, hwp, hrun => by
    dsimp only [compileU] at hcomp
    cases hΔ : listGet? Δ j with
    | none => rw [hΔ] at hcomp; cases hcomp
    | some ts' =>
      rw [hΔ] at hcomp; dsimp only at hcomp
      cases hbeq : Ty.listBeq ts' _ with
      | false => rw [hbeq] at hcomp; cases hcomp
      | true =>
        cases ha : compileUArgs Γt args with
        | none => rw [hbeq, ha] at hcomp; cases hcomp
        | some uargs =>
          rw [hbeq, ha] at hcomp; cases hcomp
          have hts : ts' = _ := Ty.listBeq_iff_eq.mp hbeq
          subst hts
          obtain ⟨dargs, vargs, hdargs, huargs, hvargs⟩ := compileUArgs_eval henv ha
          dsimp only [denote] at hwp
          cases hj : lookupL ls_d _ j with
          | none => rw [hj] at hwp; exact hwp.elim
          | some j' =>
            rw [hj, hdargs] at hwp; dsimp only [wp] at hwp
            obtain ⟨ub, uvs_tgt, ls_tgt, hlook, hcont⟩ := uFramesRel_lookup hFrel hΔ hj
            dsimp only [interpUMemoStep] at hrun
            rw [huargs, hlook] at hrun; dsimp only at hrun
            exact hcont fuel (Nat.le_refl _) (vals dargs) vargs m s s' ures hvargs hwp hSrel hrun
  | _, .ret vs', Q, X, Δ, Γt, ls_i, ls_d, vs, uvs, uf, s, s', ures, m,
      hcomp, hFrel, henv, hSrel, hwp, hrun => by
    dsimp only [compileU] at hcomp
    cases ha : compileUArgs Γt vs' with
    | none => rw [ha] at hcomp; cases hcomp
    | some uargs =>
      rw [ha] at hcomp; cases hcomp
      obtain ⟨dargs, vargs, hdargs, huargs, hvargs⟩ := compileUArgs_eval henv ha
      dsimp only [denote] at hwp; rw [hdargs] at hwp; dsimp only [wp] at hwp
      dsimp only [interpUMemoStep] at hrun; rw [huargs] at hrun; cases hrun
      exact ⟨vals dargs, m, hvargs, hSrel, hwp⟩
  | _, .exit _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcomp, _, _, _, _, _ => by cases hcomp
  | _, .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, hcomp, _, _, _, _, hrun => by
    cases hcomp; cases hrun
  | _, .group (sig := sig) bodies k, Q, X, Δ, Γt, ls_i, ls_d, vs, uvs, uf, s, s', ures, m,
      hcomp, hFrel, henv, hSrel, hwp, hrun => by
    dsimp only [compileU] at hcomp
    cases hb : compileUBlocks sigs (pushTypes sig Δ) Γt bodies [] with
    | none => rw [hb] at hcomp; cases hcomp
    | some ubodies =>
      cases hk : compileU sigs (pushTypes sig Δ) Γt k with
      | none => rw [hb, hk] at hcomp; cases hcomp
      | some uk =>
        rw [hb, hk] at hcomp; cases hcomp
        dsimp only [denote, wp] at hwp
        let frame : UFrame := ⟨ubodies, uvs⟩
        let Δ' := pushTypes sig Δ
        let Js := uMkJsFromTBlocks tblD utbl cache fuel Q sigs Δ' Γt (frame :: ls_i) uvs bodies
        have hE := uEntriesRel_of_compileUBlocks (tblD := tblD) (utbl := utbl) (cache := cache)
          (fuel := fuel) Q sigs Δ' Γt (frame :: ls_i) uvs bodies hb
        have hrel' : UFramesRel tblD utbl cache fuel Q (frame :: ls_i) (pushTup Js ls_d) Δ' := by
          dsimp only [Δ']
          rw [pushTup_append Js ls_d, pushTypes_append sig Δ]
          exact .cons frame ls_i (pushTup Js []) ls_d (pushTypes sig []) Δ hE hFrel
        have hclosed : Closed (Env.ofModule M Γ) Q X
            (denoteB Val Cont bodies vs (pushTup Js ls_d)) Js := by
          apply uClosed_of_mkJs (Env.ofModule M Γ) Q X sigs Δ' Γt (frame :: ls_i) vs uvs
            (pushTup Js ls_d) bodies hb
          intro ts b' ub' hcb xs ns m' hrep hwp_b f hf s0 s0' ures0 hSrel0 hr0
          exact hih f hf Q X Δ' (pushTypes ts Γt) (frame :: ls_i) (pushTup Js ls_d)
            (pushTup xs vs) (pushListRev ns uvs) b' ub' s0 s0' ures0 m'
            hcb (uFramesRel_mono hf hrel') (EnvRel.pushTup hrep henv) hSrel0 hwp_b hr0
        dsimp only [interpUMemoStep] at hrun
        exact interpUMemoStep_wp_sound hM htbl hcache_sound hih k Q X Δ' Γt
          (frame :: ls_i) (pushTup Js ls_d) vs uvs uk s s' ures m
          hk hrel' henv hSrel (hwp Js hclosed) hrun

/-- Soundness of `interpUMemo` against `Func.wp` under `Env.ofModule M Γ`. -/
private theorem interpUMemo_wp_sound {Γ : Env} {M : Module} (hM : ModuleOk Γ M)
    {tblD : Nat} {sigs : List SigEntry} {utbl : UTbl}
    (htbl : UTblCompiles M tblD sigs utbl)
    {cache : List UCallMemo}
    (hcache_sound : ∀ e ∈ cache, ∀ f as bs, sigs[e.fnId]? = some (f, as, bs) →
      ∀ (vxs : Tup Val as) (m : Mem 64) (P : Post bs) (E : XPost),
        TupValRep vxs e.args → e.memIn.Rel m → Env.ofModule M Γ f as bs vxs m P E →
        ∃ (vrets : Tup Val bs) (m' : Mem 64),
          TupValRep vrets e.rets ∧ e.memOut.Rel m' ∧ P vrets m') :
    (fuel : Nat) → ∀ {rs : List Ty} (Q : Post rs) (X : XPost)
      (Δ : List (List Ty)) (Γt : List Ty) (ls_i : List UFrame)
      (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (uvs : List Nat) (tf : TFlat rs) (uf : UFlat)
      (s s' : WSlab) (ures : List Nat) (m : Mem 64),
      compileU sigs Δ Γt tf = some uf →
      UFramesRel tblD utbl cache fuel Q ls_i ls_d Δ →
      EnvRel Γt vs uvs → s.Rel m →
      wp (Env.ofModule M Γ) Q X (denote Val Cont tf vs ls_d) m →
      interpUMemo tblD utbl cache fuel ls_i uvs uf s = some (ures, s') →
      ∃ vres m', TupValRep vres ures ∧ s'.Rel m' ∧ Q vres m' := by
  intro fuel
  induction fuel using nat_strong_ind with
  | h fuel ih =>
    intro rs Q X Δ Γt ls_i ls_d vs uvs tf uf s s' ures m hcomp hFrel henv hSrel hwp hrun
    cases fuel with
    | zero => rw [interpUMemo_zero] at hrun; cases hrun
    | succ fuel' =>
      rw [interpUMemo_succ] at hrun
      exact interpUMemoStep_wp_sound hM htbl hcache_sound
        (fun f hf => ih f (Nat.lt_succ_of_le hf))
        tf Q X Δ Γt ls_i ls_d vs uvs uf s s' ures m hcomp
        (uFramesRel_mono (Nat.le_succ fuel') hFrel) henv hSrel hwp hrun

/-- Soundness of any checkpointed DAG `USlabRun` against `Env.ofModule M Γ`. -/
theorem USlabRun.wp_sound {Γ : Env} {M : Module} (hM : ModuleOk Γ M)
    {f : Sym} {as bs : List Ty} {xs rets : List Nat} {s s' : WSlab}
    (hrun : USlabRun M f as bs xs s rets s') :
    ∀ {vxs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost},
      TupValRep vxs xs → s.Rel m → Env.ofModule M Γ f as bs vxs m Q X →
      ∃ (vrets : Tup Val bs) (m' : Mem 64),
        TupValRep vrets rets ∧ s'.Rel m' ∧ Q vrets m' := by
  induction hrun with
  | @of_interpUMemo tblD sigs utbl htbl cache _ fuel fnId f as bs uf xs rets s s'
      hsig hl hinterp ih_cache =>
    intro vxs m Q X hvxs hSrel hG
    obtain ⟨fn, hfn, hfn_sig, hfn_wf, hfn_comp⟩ := htbl fnId uf hl
    rw [hsig, Option.some.injEq] at hfn_sig
    rcases fn with ⟨fname, fas, frs, fbody⟩
    dsimp only [Fn.sig] at hfn_sig
    have hfeq := Prod.mk.inj hfn_sig
    have hf2 := Prod.mk.inj hfeq.2
    rcases hfeq with ⟨rfl, _⟩; rcases hf2 with ⟨rfl, rfl⟩
    have hwp_fn : Func.wp (Env.ofModule M Γ) fbody vxs m Q X := hM.ofModule.wp_mem hfn hG
    have hwp_ren := Func.renorm_spec hfn_wf hwp_fn
    exact interpUMemo_wp_sound hM htbl
      (fun e he f' as' bs' hs' vxs' m' P' E' hr' hm' hG' =>
        ih_cache e he f' as' bs' hs' hr' hm' hG')
      fuel Q X [] (pushTypes as []) [] [] (pushTup vxs []) (pushListRev xs [])
      (reifyFunc fbody) uf s s' rets m hfn_comp .nil (EnvRel.pushTup hvxs .nil)
      hSrel hwp_ren hinterp

/-- **`Func.wp` pin for checkpointed sharded runs:** mirrors `NvKit.InterpPin.wp_pin_of_runCall`.
Every postcondition `Q` valid for `fn.body` under `Env.ofModule M Γ` holds at the concrete
result `(vrets, m')` represented by `(rets, s')`. -/
theorem USlabRun.wp_pin {Γ : Env} {M : Module} (hM : ModuleOk Γ M)
    (hnd : (M.fns.map Fn.name).Nodup) {fn : Fn} (hfn : fn ∈ M.fns)
    {xs rets : List Nat} {s s' : WSlab}
    (hrun : USlabRun M fn.name fn.as fn.rs xs s rets s')
    {vxs : Tup Val fn.as} {m : Mem 64} (hvxs : TupValRep vxs xs) (hrel : s.Rel m)
    {Q : Post fn.rs} {X : XPost}
    (hwp : Func.wp (Env.ofModule M Γ) fn.body vxs m Q X) :
    ∃ (vrets : Tup Val fn.rs) (m' : Mem 64),
      TupValRep vrets rets ∧ s'.Rel m' ∧ Q vrets m' := by
  cases hrun with
  | @of_interpUMemo tblD sigs utbl htbl cache hcache fuel fnId _ _ _ uf _ _ _ _ hsig hl hinterp =>
    obtain ⟨fn', hfn', hfn'_sig, hfn'_wf, hfn'_comp⟩ := htbl fnId uf hl
    rw [hsig, Option.some.injEq] at hfn'_sig
    have hname : fn'.name = fn.name := ((Prod.mk.inj hfn'_sig).1).symm
    have hfeq : fn' = fn := nodup_map_eq_of_mem hnd hfn' hfn hname
    subst hfeq
    have hwp_ren := Func.renorm_spec hfn'_wf hwp
    exact interpUMemo_wp_sound hM htbl
      (fun e he f' as' bs' hs' vxs' m' P' E' hr' hm' hG' =>
        (hcache e he f' as' bs' hs').wp_sound hM hr' hm' hG')
      fuel Q X [] (pushTypes fn'.as []) [] [] (pushTup vxs []) (pushListRev xs [])
      (reifyFunc fn'.body) uf s s' rets m hfn'_comp .nil (EnvRel.pushTup hvxs .nil)
      hrel hwp_ren hinterp

/-! ## 4. Completeness & Dual-Arch `fullCert.host` Drop-In (`uSlabRunEnv`) -/

/-- Spec environment asserting a checkpointed `USlabRun` of `f` in module `M`.
Drop-in replacement for `NvKit.InterpPin.slabEnv` on dual-arch `fullCert.host` lifts. -/
@[expose] def uSlabRunEnv (M : Module) : Env :=
  fun f as bs vxs m Q _X =>
    ∃ (xs rets : List Nat) (s s' : WSlab),
      TupValRep vxs xs ∧ s.Rel m ∧
      USlabRun M f as bs xs s rets s' ∧
      ∀ vres m', TupValRep vres rets → s'.Rel m' → Q vres m'

private inductive UWpEntriesRel (tblD : Nat) (utbl : UTbl) (cache : List UCallMemo) (fuel : Nat)
    {rs : List Ty} (Q : Post rs) (ls_tgt : List UFrame) (uvs_saved : List Nat) :
    List UFlat → List ((ts : List Ty) × Cont ts) → List (List Ty) → Prop where
  | nil : UWpEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved [] [] []
  | cons {ts : List Ty} (ub : UFlat) (J : Cont ts)
      {entries : List UFlat} {seg : List ((ts : List Ty) × Cont ts)} {Δseg : List (List Ty)} :
      (∀ f < fuel, ∀ (xs : Tup Val ts) (ns : List Nat) m' s s' ures,
        TupValRep xs ns → s.Rel m' →
        interpUMemo tblD utbl cache f ls_tgt (pushListRev ns uvs_saved) ub s = some (ures, s') →
        (∀ vres m'', TupValRep vres ures → s'.Rel m'' → Q vres m'') → J xs m') →
      UWpEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved entries seg Δseg →
      UWpEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved
        (ub :: entries) (⟨ts, J⟩ :: seg) (ts :: Δseg)

private theorem uWpEntriesRel_mono {tblD utbl cache fuel fuel'} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {ls_tgt uvs_saved entries seg Δseg}
    (h : UWpEntriesRel tblD utbl cache fuel' Q ls_tgt uvs_saved entries seg Δseg) :
    UWpEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved entries seg Δseg := by
  induction h with
  | nil => exact .nil
  | cons ub J hJ _ ih => exact .cons ub J (fun f hf => hJ f (Nat.lt_of_lt_of_le hf hle)) ih

private theorem uWpEntriesRel_append {tblD utbl cache fuel} {rs : List Ty} {Q : Post rs}
    {ls_tgt uvs_saved e1 e2 s1 s2 d1 d2}
    (h1 : UWpEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved e1 s1 d1)
    (h2 : UWpEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved e2 s2 d2) :
    UWpEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved (e1 ++ e2) (s1 ++ s2) (d1 ++ d2) := by
  induction h1 with
  | nil => exact h2
  | cons ub J hJ _ ih => simp only [List.cons_append]; exact .cons ub J hJ ih

private theorem uWpEntriesRel_lengths {tblD utbl cache fuel} {rs : List Ty} {Q : Post rs}
    {ls_tgt uvs_saved entries seg Δseg}
    (h : UWpEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved entries seg Δseg) :
    entries.length = seg.length ∧ seg.length = Δseg.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ ih => simp [ih.1, ih.2]

private theorem uWpEntriesRel_listGet? {tblD utbl cache fuel} {rs : List Ty} {Q : Post rs}
    {ls_tgt uvs_saved entries seg Δseg}
    (hrel : UWpEntriesRel tblD utbl cache fuel Q ls_tgt uvs_saved entries seg Δseg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx, listGet? Δseg idx with
      | some ub, some ⟨ts, J⟩, some ts' =>
        ∃ _ : ts = ts', ∀ f < fuel, ∀ (xs : Tup Val ts) (ns : List Nat) m' s s' ures,
          TupValRep xs ns → s.Rel m' →
          interpUMemo tblD utbl cache f ls_tgt (pushListRev ns uvs_saved) ub s = some (ures, s') →
          (∀ vres m'', TupValRep vres ures → s'.Rel m'' → Q vres m'') → J xs m'
      | none, none, none => True
      | _, _, _ => False
  | 0 => by
    cases hrel with
    | nil => trivial
    | cons _ _ hJ _ => exact ⟨rfl, hJ⟩
  | idx + 1 => by
    cases hrel with
    | nil => trivial
    | cons _ _ _ hrest => exact uWpEntriesRel_listGet? hrest idx

private theorem uWpEntriesRel_of_closed {tblD utbl cache fuel} {rs : List Ty}
    {Γe : Env} {Q : Post rs} {X : XPost} {sigs : List SigEntry}
    {Δ : List (List Ty)} {Γ : List Ty} {frame_ls : List UFrame}
    {vs : List ((t : Ty) × Val t)} {uvs : List Nat}
    {ls_d' : List ((ts : List Ty) × Cont ts)} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → {ubodies : List UFlat} →
    compileUBlocks sigs Δ Γ bodies [] = some ubodies →
    (Js : Tup Cont sig) →
    Closed Γe Q X (denoteB Val Cont bodies vs ls_d') Js →
    (∀ {ts : List Ty} (b : TFlat rs) (ub : UFlat),
      compileU sigs Δ (pushTypes ts Γ) b = some ub →
      ∀ f < fuel, ∀ (xs : Tup Val ts) (ns : List Nat) m' s s' ures,
        TupValRep xs ns → s.Rel m' →
        interpUMemo tblD utbl cache f frame_ls (pushListRev ns uvs) ub s = some (ures, s') →
        (∀ vres m'', TupValRep vres ures → s'.Rel m'' → Q vres m'') →
        wp Γe Q X (denote Val Cont b (pushTup xs vs) ls_d') m') →
    UWpEntriesRel tblD utbl cache fuel Q frame_ls uvs ubodies (pushTup Js []) (pushTypes sig [])
  | [], .nil, _, hc, (), _, _ => by cases hc; exact .nil
  | ts :: rest, .cons b bs, ubodies, hc, (J, Js), hcl, hIH => by
    change (match compileU sigs Δ (pushTypes ts Γ) b with
      | some ub => compileUBlocks sigs Δ Γ bs [ub] | none => none) = some ubodies at hc
    cases hb : compileU sigs Δ (pushTypes ts Γ) b with
    | none => rw [hb] at hc; cases hc
    | some ub =>
      rw [hb] at hc; dsimp only at hc; rw [compileUBlocks_acc bs [ub]] at hc
      cases hbs : compileUBlocks sigs Δ Γ bs [] with
      | none => rw [hbs] at hc; cases hc
      | some pre =>
        rw [hbs] at hc; cases hc
        change UWpEntriesRel tblD utbl cache fuel Q frame_ls uvs (pre ++ [ub])
          (pushTup Js [⟨ts, J⟩]) (pushTypes rest [ts])
        rw [pushTup_append Js [⟨ts, J⟩], pushTypes_append rest [ts]]
        exact uWpEntriesRel_append (uWpEntriesRel_of_closed bs hbs Js hcl.2 hIH)
          (.cons ub J (fun f hf xs ns m' s s' ures hrep hrel hrun hQ =>
            hcl.1 xs m' (hIH b ub hb f hf xs ns m' s s' ures hrep hrel hrun hQ)) .nil)

private inductive UWpFramesRel (tblD : Nat) (utbl : UTbl) (cache : List UCallMemo) (fuel : Nat)
    {rs : List Ty} (Q : Post rs) :
    List UFrame → List ((ts : List Ty) × Cont ts) → List (List Ty) → Prop where
  | nil : UWpFramesRel tblD utbl cache fuel Q [] [] []
  | cons (frame : UFrame) (rest : List UFrame)
      (seg ls_d' : List ((ts : List Ty) × Cont ts)) (Δseg Δ' : List (List Ty)) :
      UWpEntriesRel tblD utbl cache fuel Q (frame :: rest) frame.vs frame.entries seg Δseg →
      UWpFramesRel tblD utbl cache fuel Q rest ls_d' Δ' →
      UWpFramesRel tblD utbl cache fuel Q (frame :: rest) (seg ++ ls_d') (Δseg ++ Δ')

private theorem uWpFramesRel_mono {tblD utbl cache fuel fuel'} (hle : fuel ≤ fuel')
    {rs : List Ty} {Q : Post rs} {ls_i ls_d Δ}
    (h : UWpFramesRel tblD utbl cache fuel' Q ls_i ls_d Δ) :
    UWpFramesRel tblD utbl cache fuel Q ls_i ls_d Δ := by
  induction h with
  | nil => exact .nil
  | cons frame rest seg ls_d' Δseg Δ' hE _ ih =>
    exact .cons frame rest seg ls_d' Δseg Δ' (uWpEntriesRel_mono hle hE) ih

private theorem uWpFramesRel_lookup {tblD utbl cache fuel} {rs : List Ty} {Q : Post rs}
    {ls_i ls_d Δ} (hrel : UWpFramesRel tblD utbl cache fuel Q ls_i ls_d Δ) :
    ∀ {ts : List Ty} {j : Nat} {ub : UFlat} {uvs_tgt : List Nat} {ls_tgt : List UFrame},
      listGet? Δ j = some ts →
      lookupULabel ls_i j = some (ub, uvs_tgt, ls_tgt) →
      ∃ J : Cont ts,
        lookupL ls_d ts j = some J ∧
        ∀ f < fuel, ∀ (xs : Tup Val ts) (ns : List Nat) m' s s' ures,
          TupValRep xs ns → s.Rel m' →
          interpUMemo tblD utbl cache f ls_tgt (pushListRev ns uvs_tgt) ub s = some (ures, s') →
          (∀ vres m'', TupValRep vres ures → s'.Rel m'' → Q vres m'') → J xs m' := by
  induction hrel with
  | nil => intro _ _ _ _ _ _ hlook; cases hlook
  | cons frame rest seg ls_d' Δseg Δ' hE _ ih =>
    intro ts j ub uvs_tgt ls_tgt hΔ hlook
    obtain ⟨hl1, hl2⟩ := uWpEntriesRel_lengths hE
    dsimp only [lookupULabel] at hlook
    cases hble : Nat.ble (Nat.add j 1) frame.entries.length
    · rw [hble] at hlook; dsimp only at hlook
      have hge : frame.entries.length ≤ j := by
        have hiff := ble_succ_eq_true_iff j frame.entries.length
        rw [hble] at hiff
        have hnot : ¬ (j < frame.entries.length) := fun hlt => by cases hiff.mpr hlt
        omega
      rw [listGet?_append_right Δseg Δ' j (by omega)] at hΔ
      have hsub1 : j - Δseg.length = j - frame.entries.length := by omega
      rw [hsub1] at hΔ
      obtain ⟨J, hl, hJ⟩ := ih hΔ hlook
      refine ⟨J, ?_, hJ⟩
      dsimp only [lookupL] at hl ⊢
      rw [listGet?_append_right seg ls_d' j (by omega)]
      have hsub2 : j - seg.length = j - frame.entries.length := by omega
      rw [hsub2]; exact hl
    · rw [hble] at hlook; dsimp only at hlook
      have hlt : j < frame.entries.length := (ble_succ_eq_true_iff j frame.entries.length).mp hble
      rw [listGet?_append_left Δseg Δ' j (by omega)] at hΔ
      rw [listGetUFlat_eq_listGet?] at hlook
      have hget := uWpEntriesRel_listGet? hE j
      cases hg1 : listGet? frame.entries j with
      | none => rw [hg1] at hlook; cases hlook
      | some ub' =>
        rw [hg1] at hlook; cases hlook
        cases hg2 : listGet? seg j with
        | none => rw [hg1, hg2, hΔ] at hget; exact hget.elim
        | some entry' =>
          rcases entry' with ⟨ts_s, J⟩
          rw [hg1, hg2, hΔ] at hget
          rcases hget with ⟨rfl, hJ⟩
          refine ⟨J, ?_, hJ⟩
          dsimp only [lookupL]
          rw [listGet?_append_left seg ls_d' j (by omega), hg2]; dsimp only
          rw [castListTy_refl]

private theorem interpUMemoStep_wp_complete {M : Module} {Γ : Env}
    (hΓ : ∀ f as bs xs m P E, uSlabRunEnv M f as bs xs m P E → Γ f as bs xs m P E)
    {tblD : Nat} {sigs : List SigEntry} {utbl : UTbl}
    (htbl : UTblCompiles M tblD sigs utbl)
    {cache : List UCallMemo}
    (hcache : ∀ e ∈ cache, ∀ f as bs, sigs[e.fnId]? = some (f, as, bs) →
      USlabRun M f as bs e.args e.memIn e.rets e.memOut)
    {fuel : Nat}
    (hih : ∀ f ≤ fuel, ∀ {rs : List Ty} (Q : Post rs) (X : XPost)
      (Δ : List (List Ty)) (Γt : List Ty) (ls_i : List UFrame)
      (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (uvs : List Nat) (tf : TFlat rs) (uf : UFlat)
      (s s' : WSlab) (ures : List Nat) (m : Mem 64),
      compileU sigs Δ Γt tf = some uf →
      UWpFramesRel tblD utbl cache f Q ls_i ls_d Δ →
      EnvRel Γt vs uvs → s.Rel m →
      interpUMemo tblD utbl cache f ls_i uvs uf s = some (ures, s') →
      (∀ vres m', TupValRep vres ures → s'.Rel m' → Q vres m') →
      wp Γ Q X (denote Val Cont tf vs ls_d) m) :
    ∀ {rs : List Ty} (tf : TFlat rs) (Q : Post rs) (X : XPost)
      (Δ : List (List Ty)) (Γt : List Ty) (ls_i : List UFrame)
      (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (uvs : List Nat) (uf : UFlat)
      (s s' : WSlab) (ures : List Nat) (m : Mem 64),
      compileU sigs Δ Γt tf = some uf →
      UWpFramesRel tblD utbl cache (fuel + 1) Q ls_i ls_d Δ →
      EnvRel Γt vs uvs → s.Rel m →
      interpUMemoStep tblD utbl cache (interpUMemo tblD utbl cache fuel) ls_i uvs uf s =
        some (ures, s') →
      (∀ vres m', TupValRep vres ures → s'.Rel m' → Q vres m') →
      wp Γ Q X (denote Val Cont tf vs ls_d) m
  | _, .let_ op k, Q, X, Δ, Γt, ls_i, ls_d, vs, uvs, uf, s, s', ures, m,
      hcomp, hFrel, henv, hSrel, hrun, hQ => by
    dsimp only [compileU] at hcomp
    cases hop : compileOp Γt op with
    | none => rw [hop] at hcomp; cases hcomp
    | some mk =>
      rw [hop] at hcomp; dsimp only at hcomp
      cases hk : compileU sigs Δ _ k with
      | none => rw [hk] at hcomp; cases hcomp
      | some uk =>
        rw [hk] at hcomp; cases hcomp
        obtain ⟨dargs, r, ns, hdargs, hrep, hrun', hop_iff⟩ := compileOp_step hop henv hrun
        dsimp only [denote]; rw [hdargs]; dsimp only [wp, Op.wp]
        exact (hop_iff _).mpr (interpUMemoStep_wp_complete hΓ htbl hcache hih k Q X Δ _
          ls_i ls_d (pushTup r vs) (pushListRev ns uvs) uk
          s s' ures m hk hFrel (EnvRel.pushTup hrep henv) hSrel hrun' hQ)
  | _, .load t a k, Q, X, Δ, Γt, ls_i, ls_d, vs, uvs, uf, s, s', ures, m,
      hcomp, hFrel, henv, hSrel, hrun, hQ => by
    dsimp only [compileU] at hcomp
    cases hcode : scalarMemCode t with
    | none => rw [hcode] at hcomp; cases hcomp
    | some nb =>
      cases ha : compileUArg Γt i64 a with
      | none => rw [hcode, ha] at hcomp; cases hcomp
      | some ua =>
        rw [hcode, ha] at hcomp; dsimp only at hcomp
        cases hk : compileU sigs Δ (t :: Γt) k with
        | none => rw [hk] at hcomp; cases hcomp
        | some uk =>
          rw [hk] at hcomp; cases hcomp
          obtain ⟨da, av, hda, hua, hrepa⟩ := compileUArg_eval henv ha
          dsimp only [interpUMemoStep] at hrun; rw [hua] at hrun; dsimp only at hrun
          cases hl : s.load nb av with
          | none => rw [hl] at hrun; cases hrun
          | some rv =>
            rw [hl] at hrun; dsimp only at hrun
            obtain ⟨v, hlv, hvrep⟩ := WSlab.load_sound hSrel hcode hrepa hl
            dsimp only [denote]; rw [hda]; dsimp only [wp]
            exact ⟨v, hlv, interpUMemoStep_wp_complete hΓ htbl hcache hih k Q X Δ (t :: Γt)
              ls_i ls_d (⟨t, v⟩ :: vs) (rv :: uvs) uk
              s s' ures m hk hFrel (.cons hvrep henv) hSrel hrun hQ⟩
  | _, .store v a k, Q, X, Δ, Γt, ls_i, ls_d, vs, uvs, uf, s, s', ures, m,
      hcomp, hFrel, henv, hSrel, hrun, hQ => by
    dsimp only [compileU] at hcomp
    cases hcode : scalarMemCode _ with
    | none => rw [hcode] at hcomp; cases hcomp
    | some nb =>
      cases hv : compileUArg Γt _ v with
      | none => rw [hcode, hv] at hcomp; cases hcomp
      | some uv =>
        cases ha : compileUArg Γt i64 a with
        | none => rw [hcode, hv, ha] at hcomp; cases hcomp
        | some ua =>
          rw [hcode, hv, ha] at hcomp; dsimp only at hcomp
          cases hk : compileU sigs Δ Γt k with
          | none => rw [hk] at hcomp; cases hcomp
          | some uk =>
            rw [hk] at hcomp; cases hcomp
            obtain ⟨dv, vv, hdv, huv, hrepv⟩ := compileUArg_eval henv hv
            obtain ⟨da, av, hda, hua, hrepa⟩ := compileUArg_eval henv ha
            dsimp only [interpUMemoStep] at hrun; rw [huv, hua] at hrun; dsimp only at hrun
            cases hst : s.store nb av vv with
            | none => rw [hst] at hrun; cases hrun
            | some s1 =>
              rw [hst] at hrun; dsimp only at hrun
              obtain ⟨hstOk, hrel1⟩ := WSlab.store_sound hSrel hcode hrepa hrepv hst
              dsimp only [denote]; rw [hdv, hda]; dsimp only [wp]
              exact ⟨hstOk, interpUMemoStep_wp_complete hΓ htbl hcache hih k Q X Δ Γt ls_i ls_d
                vs uvs uk s1 s' ures (LeanQbe.T.storeMem m _ da.val dv.val)
                hk hFrel henv hrel1 hrun hQ⟩
  | _, .call f (as := as) bs args k, Q, X, Δ, Γt, ls_i, ls_d, vs, uvs, uf, s, s', ures, m,
      hcomp, hFrel, henv, hSrel, hrun, hQ => by
    dsimp only [compileU] at hcomp
    cases hidx : findSigIdx (f, as, bs) sigs 0 with
    | none => rw [hidx] at hcomp; cases hcomp
    | some fnId =>
      cases ha : compileUArgs Γt args with
      | none => rw [hidx, ha] at hcomp; cases hcomp
      | some uargs =>
        rw [hidx, ha] at hcomp; dsimp only at hcomp
        cases hk : compileU sigs Δ (pushTypes bs Γt) k with
        | none => rw [hk] at hcomp; cases hcomp
        | some uk =>
          rw [hk] at hcomp; cases hcomp
          have hsig : sigs[fnId]? = some (f, as, bs) := by
            have h := (findSigIdx_some hidx).2; simpa using h
          obtain ⟨dargs, vargs, hdargs, huargs, hvargs⟩ := compileUArgs_eval henv ha
          dsimp only [denote]; rw [hdargs]; dsimp only [wp]
          dsimp only [interpUMemoStep] at hrun; rw [huargs] at hrun; dsimp only at hrun
          cases hmem : lookupUMemo cache fnId vargs s with
          | some p =>
            rcases p with ⟨rets, s1⟩
            rw [hmem] at hrun; dsimp only at hrun
            obtain ⟨e, he, rfl, rfl, rfl, rfl, rfl⟩ := lookupUMemo_some hmem
            have hrun_c := hcache e he f _ bs hsig
            refine ⟨fun r m1 => TupValRep r e.rets ∧ e.memOut.Rel m1, X,
              hΓ _ _ _ _ _ _ _ ⟨e.args, e.rets, e.memIn, e.memOut, hvargs, hSrel, hrun_c,
                fun vres m1 hvr hm1 => ⟨hvr, hm1⟩⟩,
              fun r m1 ⟨hvr, hm1⟩ =>
                interpUMemoStep_wp_complete hΓ htbl hcache hih k Q X Δ _ ls_i ls_d
                  (pushTup r vs) (pushListRev e.rets uvs) uk
                  e.memOut s' ures m1 hk hFrel (EnvRel.pushTup hvr henv) hm1 hrun hQ,
              fun _ _ _ _ hX => hX⟩
          | none =>
            rw [hmem] at hrun; dsimp only at hrun
            cases hl : UTbl.get tblD utbl fnId with
            | none => rw [hl] at hrun; cases hrun
            | some callee =>
              rw [hl] at hrun; dsimp only at hrun
              cases hc : interpUMemo tblD utbl cache fuel [] (pushListRev vargs []) callee s with
              | none => rw [hc] at hrun; cases hrun
              | some p =>
                rcases p with ⟨rets, s1⟩
                rw [hc] at hrun; dsimp only at hrun
                have hrun_c := USlabRun.of_interpUMemo htbl hcache hsig hl hc
                refine ⟨fun r m1 => TupValRep r rets ∧ s1.Rel m1, X,
                  hΓ _ _ _ _ _ _ _ ⟨vargs, rets, s, s1, hvargs, hSrel, hrun_c,
                    fun vres m1 hvr hm1 => ⟨hvr, hm1⟩⟩,
                  fun r m1 ⟨hvr, hm1⟩ =>
                    interpUMemoStep_wp_complete hΓ htbl hcache hih k Q X Δ _ ls_i ls_d
                      (pushTup r vs) (pushListRev rets uvs) uk
                      s1 s' ures m1 hk hFrel (EnvRel.pushTup hvr henv) hm1 hrun hQ,
                  fun _ _ _ _ hX => hX⟩
  | _, .jnz c t e, Q, X, Δ, Γt, ls_i, ls_d, vs, uvs, uf, s, s', ures, m,
      hcomp, hFrel, henv, hSrel, hrun, hQ => by
    dsimp only [compileU] at hcomp
    cases hc : compileUArg Γt .bool c with
    | none => rw [hc] at hcomp; cases hcomp
    | some uc =>
      cases ht : compileU sigs Δ Γt t with
      | none => rw [hc, ht] at hcomp; cases hcomp
      | some ut =>
        cases he : compileU sigs Δ Γt e with
        | none => rw [hc, ht, he] at hcomp; cases hcomp
        | some ue =>
          rw [hc, ht, he] at hcomp; cases hcomp
          obtain ⟨dc, cv, hdc, huc, hrc⟩ := compileUArg_eval henv hc
          dsimp only [ValRep] at hrc; subst hrc
          dsimp only [denote]; rw [hdc]; dsimp only [wp]
          dsimp only [interpUMemoStep] at hrun; rw [huc] at hrun; dsimp only at hrun
          cases hval : dc.val with
          | true =>
            rw [hval] at hrun; dsimp only [Bool.toNat] at hrun
            exact ⟨fun _ => interpUMemoStep_wp_complete hΓ htbl hcache hih t Q X Δ Γt ls_i ls_d
              vs uvs ut s s' ures m ht hFrel henv hSrel hrun hQ,
              fun h => nomatch h⟩
          | false =>
            rw [hval] at hrun; dsimp only [Bool.toNat] at hrun
            exact ⟨(fun h => nomatch h),
              fun _ => interpUMemoStep_wp_complete hΓ htbl hcache hih e Q X Δ Γt ls_i ls_d
                vs uvs ue s s' ures m he hFrel henv hSrel hrun hQ⟩
  | _, .jump j args, Q, X, Δ, Γt, ls_i, ls_d, vs, uvs, uf, s, s', ures, m,
      hcomp, hFrel, henv, hSrel, hrun, hQ => by
    dsimp only [compileU] at hcomp
    cases hΔ : listGet? Δ j with
    | none => rw [hΔ] at hcomp; cases hcomp
    | some ts' =>
      rw [hΔ] at hcomp; dsimp only at hcomp
      cases hbeq : Ty.listBeq ts' _ with
      | false => rw [hbeq] at hcomp; cases hcomp
      | true =>
        cases ha : compileUArgs Γt args with
        | none => rw [hbeq, ha] at hcomp; cases hcomp
        | some uargs =>
          rw [hbeq, ha] at hcomp; cases hcomp
          have hts : ts' = _ := Ty.listBeq_iff_eq.mp hbeq
          subst hts
          obtain ⟨dargs, vargs, hdargs, huargs, hvargs⟩ := compileUArgs_eval henv ha
          dsimp only [interpUMemoStep] at hrun; rw [huargs] at hrun; dsimp only at hrun
          cases hl : lookupULabel ls_i j with
          | none => rw [hl] at hrun; cases hrun
          | some p =>
            rcases p with ⟨ub, uvs_tgt, ls_tgt⟩
            rw [hl] at hrun; dsimp only at hrun
            obtain ⟨J, hJlook, hJ⟩ := uWpFramesRel_lookup hFrel hΔ hl
            dsimp only [denote]; rw [hJlook, hdargs]; dsimp only [wp]
            exact hJ fuel (Nat.lt_succ_self fuel) (vals dargs) vargs m s s' ures
              hvargs hSrel hrun hQ
  | _, .ret vs', Q, X, Δ, Γt, ls_i, ls_d, vs, uvs, uf, s, s', ures, m,
      hcomp, hFrel, henv, hSrel, hrun, hQ => by
    dsimp only [compileU] at hcomp
    cases ha : compileUArgs Γt vs' with
    | none => rw [ha] at hcomp; cases hcomp
    | some uargs =>
      rw [ha] at hcomp; cases hcomp
      obtain ⟨dargs, vargs, hdargs, huargs, hvargs⟩ := compileUArgs_eval henv ha
      dsimp only [interpUMemoStep] at hrun; rw [huargs] at hrun; cases hrun
      dsimp only [denote]; rw [hdargs]; dsimp only [wp]
      exact hQ (vals dargs) m hvargs hSrel
  | _, .exit _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcomp, _, _, _, _, _ => by cases hcomp
  | _, .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, hcomp, _, _, _, hrun, _ => by
    cases hcomp; cases hrun
  | _, .group (sig := sig) bodies k, Q, X, Δ, Γt, ls_i, ls_d, vs, uvs, uf, s, s', ures, m,
      hcomp, hFrel, henv, hSrel, hrun, hQ => by
    dsimp only [compileU] at hcomp
    cases hb : compileUBlocks sigs (pushTypes sig Δ) Γt bodies [] with
    | none => rw [hb] at hcomp; cases hcomp
    | some ubodies =>
      cases hk : compileU sigs (pushTypes sig Δ) Γt k with
      | none => rw [hb, hk] at hcomp; cases hcomp
      | some uk =>
        rw [hb, hk] at hcomp; cases hcomp
        dsimp only [interpUMemoStep] at hrun
        dsimp only [denote, wp]
        intro Js hclosed
        let frame : UFrame := ⟨ubodies, uvs⟩
        let Δ' := pushTypes sig Δ
        have hrel_frame : ∀ f ≤ fuel + 1,
            UWpFramesRel tblD utbl cache f Q (frame :: ls_i) (pushTup Js ls_d) Δ' := by
          intro f hf
          induction f using nat_strong_ind with
          | h f ihf =>
            have hE : UWpEntriesRel tblD utbl cache f Q (frame :: ls_i) uvs
                frame.entries (pushTup Js []) (pushTypes sig []) := by
              refine uWpEntriesRel_of_closed bodies hb Js hclosed ?_
              intro ts b' ub' hcb f' hf' xs' ns' m' s0 s0' ures0 hrep0 hSrel0 hrun0 hQ0
              exact hih f' (by omega) Q X Δ' (pushTypes ts Γt) (frame :: ls_i) (pushTup Js ls_d)
                (pushTup xs' vs) (pushListRev ns' uvs) b' ub' s0 s0' ures0 m'
                hcb (ihf f' hf' (by omega)) (EnvRel.pushTup hrep0 henv) hSrel0 hrun0 hQ0
            dsimp only [Δ']
            rw [pushTup_append Js ls_d, pushTypes_append sig Δ]
            exact .cons frame ls_i (pushTup Js []) ls_d (pushTypes sig []) Δ hE
              (uWpFramesRel_mono hf hFrel)
        exact interpUMemoStep_wp_complete hΓ htbl hcache hih k Q X Δ' Γt
          (frame :: ls_i) (pushTup Js ls_d) vs uvs uk s s' ures m
          hk (hrel_frame (fuel + 1) (Nat.le_refl _)) henv hSrel hrun hQ

/-- Completeness of `interpUMemo` against `Func.wp` for any environment `Γ` containing
`uSlabRunEnv M`. -/
private theorem interpUMemo_wp_complete {M : Module} {Γ : Env}
    (hΓ : ∀ f as bs xs m P E, uSlabRunEnv M f as bs xs m P E → Γ f as bs xs m P E)
    {tblD : Nat} {sigs : List SigEntry} {utbl : UTbl}
    (htbl : UTblCompiles M tblD sigs utbl)
    {cache : List UCallMemo}
    (hcache : ∀ e ∈ cache, ∀ f as bs, sigs[e.fnId]? = some (f, as, bs) →
      USlabRun M f as bs e.args e.memIn e.rets e.memOut) :
    (fuel : Nat) → ∀ {rs : List Ty} (Q : Post rs) (X : XPost)
      (Δ : List (List Ty)) (Γt : List Ty) (ls_i : List UFrame)
      (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (uvs : List Nat) (tf : TFlat rs) (uf : UFlat)
      (s s' : WSlab) (ures : List Nat) (m : Mem 64),
      compileU sigs Δ Γt tf = some uf →
      UWpFramesRel tblD utbl cache fuel Q ls_i ls_d Δ →
      EnvRel Γt vs uvs → s.Rel m →
      interpUMemo tblD utbl cache fuel ls_i uvs uf s = some (ures, s') →
      (∀ vres m', TupValRep vres ures → s'.Rel m' → Q vres m') →
      wp Γ Q X (denote Val Cont tf vs ls_d) m := by
  intro fuel
  induction fuel using nat_strong_ind with
  | h fuel ih =>
    intro rs Q X Δ Γt ls_i ls_d vs uvs tf uf s s' ures m hcomp hFrel henv hSrel hrun hQ
    cases fuel with
    | zero => rw [interpUMemo_zero] at hrun; cases hrun
    | succ fuel' =>
      rw [interpUMemo_succ] at hrun
      exact interpUMemoStep_wp_complete hΓ htbl hcache
        (fun f hf => ih f (Nat.lt_succ_of_le hf))
        tf Q X Δ Γt ls_i ls_d vs uvs uf s s' ures m hcomp hFrel henv hSrel hrun hQ

/-- Every function of `M` implements any environment `Γ` that contains `uSlabRunEnv M`.
Drop-in replacement for `NvKit.InterpPin.slabEnv_wp_of_mem`. -/
theorem uSlabRunEnv_wp_of_mem {M : Module} (hnd : (M.fns.map Fn.name).Nodup) {Γ : Env}
    (hΓ : ∀ f as bs xs m P E, uSlabRunEnv M f as bs xs m P E → Γ f as bs xs m P E) :
    ∀ fn ∈ M.fns, ∀ xs m Q X,
      uSlabRunEnv M fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X := by
  intro fn hfn vxs m Q X h
  rcases h with ⟨xs, rets, s, s', hvxs, hSrel, hrun, hQ⟩
  cases hrun with
  | @of_interpUMemo tblD sigs utbl htbl cache hcache fuel fnId _ _ _ uf _ _ _ _ hsig hl hinterp =>
    obtain ⟨fn', hfn', hfn'_sig, hfn'_wf, hfn'_comp⟩ := htbl fnId uf hl
    rw [hsig, Option.some.injEq] at hfn'_sig
    have hname : fn'.name = fn.name := ((Prod.mk.inj hfn'_sig).1).symm
    have hfeq : fn' = fn := nodup_map_eq_of_mem hnd hfn' hfn hname
    subst hfeq
    rw [← Func.renorm_eq_self hfn'_wf]
    exact interpUMemo_wp_complete hΓ htbl hcache fuel Q X [] (pushTypes fn'.as []) [] []
      (pushTup vxs []) (pushListRev xs []) (reifyFunc fn'.body) uf s s' rets m
      hfn'_comp .nil (EnvRel.pushTup hvxs .nil) hSrel hinterp hQ

/-- Construct a `uSlabRunEnv` witness for any postcondition `Q` implied by `(vres, m')` where
`TupValRep vres rets` and `s'.Rel m'`. -/
theorem uSlabRunEnv_of_run_q {M : Module} {f : Sym} {as bs : List Ty}
    {vxs : Tup Val as} {xs : List Nat} {vres : Tup Val bs} {rets : List Nat}
    {m : Mem 64} {s s' : WSlab}
    (hvxs : TupValRep vxs xs) (hvres : TupValRep vres rets) (hrel : s.Rel m)
    (hrun : USlabRun M f as bs xs s rets s')
    (Q : Post bs) (hQ : ∀ m', s'.Rel m' → Q vres m') (X : XPost) :
    uSlabRunEnv M f as bs vxs m Q X :=
  ⟨xs, rets, s, s', hvxs, hrel, hrun, fun vres' m' hvr' hm' => by
    have heq : vres' = vres := TupValRep.inj hvr' hvres
    subst heq; exact hQ m' hm'⟩

/-- Construct a `uSlabRunEnv` witness pinning the return value to `vres`. -/
theorem uSlabRunEnv_of_run {M : Module} {f : Sym} {as bs : List Ty}
    {vxs : Tup Val as} {xs : List Nat} {vres : Tup Val bs} {rets : List Nat}
    {m : Mem 64} {s s' : WSlab}
    (hvxs : TupValRep vxs xs) (hvres : TupValRep vres rets) (hrel : s.Rel m)
    (hrun : USlabRun M f as bs xs s rets s') (X : XPost) :
    uSlabRunEnv M f as bs vxs m (fun r _ => r = vres) X :=
  uSlabRunEnv_of_run_q hvxs hvres hrel hrun (fun r _ => r = vres) (fun _ _ => rfl) X

/-- `uSlabRunEnv` is independent of the exit postcondition `X`. -/
theorem uSlabRunEnv_noExit {M : Module} {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X X' : XPost}
    (h : uSlabRunEnv M f as bs xs m Q X) : uSlabRunEnv M f as bs xs m Q X' := by
  rcases h with ⟨uxs, rets, s, s', hvxs, hrel, hrun, hQ⟩
  exact ⟨uxs, rets, s, s', hvxs, hrel, hrun, hQ⟩

/-- Extend any `ModuleOk Γ M` with `uSlabRunEnv M` in one step (ready for dual-arch x64/Arm64
`fullCert.host` machine lifts). -/
theorem ModuleOk.or_uSlabRunEnv {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ModuleOk (fun f as bs xs m Q X => Γ f as bs xs m Q X ∨ uSlabRunEnv M f as bs xs m Q X) M := by
  have hnd : (M.fns.map Fn.name).Nodup := (List.nodup_append.mp hM.nodup).1
  refine ⟨hM.nodup, fun pre fn post hsp => ?_⟩
  have ⟨hwf, hcalls, hwp⟩ := hM.fnsOk pre fn post hsp
  refine ⟨hwf, hcalls, fun xs m Q X h => ?_⟩
  rcases h with hG | hU
  · exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hg => Or.inl hg) (hwp xs m Q X hG)
  · have hmem : fn ∈ M.fns := hsp ▸ List.mem_append_right _ List.mem_cons_self
    exact uSlabRunEnv_wp_of_mem hnd (fun _ _ _ _ _ _ _ hu => Or.inr hu) fn hmem xs m Q X hU

/-- 0-cache convenience constructor for `USlabRun.of_interpUMemo`. -/
theorem USlabRun.of_interpUMemo_nil {M : Module} {tblD : Nat} {sigs : List SigEntry} {utbl : UTbl}
    (htbl : UTblCompiles M tblD sigs utbl)
    {fuel fnId f as bs uf xs rets s s'}
    (hsig : sigs[fnId]? = some (f, as, bs))
    (hl : UTbl.get tblD utbl fnId = some uf)
    (hrun : interpUMemo tblD utbl [] fuel [] (pushListRev xs []) uf s = some (rets, s')) :
    USlabRun M f as bs xs s rets s' :=
  USlabRun.of_interpUMemo htbl (cache := []) (fun _ h => by cases h) hsig hl hrun

/-- 1-cache convenience constructor for `USlabRun.of_interpUMemo`. -/
theorem USlabRun.of_interpUMemo_singleton {M : Module} {tblD : Nat} {sigs : List SigEntry}
    {utbl : UTbl} (htbl : UTblCompiles M tblD sigs utbl)
    {e : UCallMemo} {ef : Sym} {eas ebs : List Ty}
    (hesig : sigs[e.fnId]? = some (ef, eas, ebs))
    (herun : USlabRun M ef eas ebs e.args e.memIn e.rets e.memOut)
    {fuel fnId f as bs uf xs rets s s'}
    (hsig : sigs[fnId]? = some (f, as, bs))
    (hl : UTbl.get tblD utbl fnId = some uf)
    (hrun : interpUMemo tblD utbl [e] fuel [] (pushListRev xs []) uf s = some (rets, s')) :
    USlabRun M f as bs xs s rets s' := by
  refine USlabRun.of_interpUMemo htbl (cache := [e]) ?_ hsig hl hrun
  intro e' he' f' as' bs' hsig'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
  subst he'
  rw [hesig] at hsig'
  cases hsig'
  exact herun

/-- Lift `ModuleOk Γ₀ M` onto `uSlabRunEnv rawMod` whenever `M.fns ⊆ rawMod.fns` and `rawMod`'s
function names are distinct. -/
theorem ModuleOk.of_subMod_uSlabRunEnv {Γ₀ : Env} {rawMod M : Module}
    (hndRaw : (rawMod.fns.map Fn.name).Nodup)
    (hM : ModuleOk Γ₀ M) (hsub : ∀ fn ∈ M.fns, fn ∈ rawMod.fns) :
    ModuleOk (uSlabRunEnv rawMod) M := by
  have hwpRaw := uSlabRunEnv_wp_of_mem hndRaw (fun _ _ _ _ _ _ _ h => h)
  refine ⟨hM.nodup, fun pre fn post hsp => ?_⟩
  have h0 := hM.fnsOk pre fn post hsp
  exact ⟨h0.1, h0.2.1, fun xs m Q X hu =>
    hwpRaw fn (hsub fn (hsp ▸ List.mem_append_right _ List.mem_cons_self)) xs m Q X hu⟩

end

end LeanQbe.T.NvKit
