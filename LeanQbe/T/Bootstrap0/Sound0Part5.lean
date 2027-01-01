module

public import LeanQbe.T.Bootstrap0.Sound0Part4

/-!
# Bootstrap Stage B (`Sound0Part5`): `PrePass0` Execution, Lockstep `Rega0`, & Labels

Establishes:
1. Full `PrePass0` worklist invariant (`preRunAux0_inv`, `compileFnPre0_inv`).
2. Lockstep `PrePass0` ↔ `Rega0` invariant (`SlotPoolInv0`, `CtrlInv0`, `releaseArgs0_inv`,
   `ctrl.lblSlots.size = ctrl.nextLbl.toNat`, `compileFn0_maxSlots_lt`).
3. Structural label uniqueness (`LabOk0`, `lrange0`, `Nat.repr` digit injectivity,
   `compileFn0_labelsUnique`, `compileFn0_label_mem`).
   (x64-only `Compiler0` verification targeting `LeanQbe.T.Amd64.ScalarTarg` via `Sound0Part1`.)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Bootstrap0

open LeanQbe.T
open LeanQbe.T.Amd64
open Kraken.X64

private theorem lt32_of_lt31_5 {x : Nat} (h : x < 2 ^ 31) : x < 2 ^ 32 :=
  Nat.lt_trans h (by decide)

private theorem u32_add_ofNat_toNat5 {a : UInt32} {m : Nat} (h : a.toNat + m < 2 ^ 32) :
    (a + UInt32.ofNat m).toNat = a.toNat + m := by
  rw [UInt32.toNat_add, u32_toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h), Nat.mod_eq_of_lt h]

private theorem u32_add2_toNat5 {a : UInt32} (h : a.toNat + 2 < 2 ^ 32) :
    (a + 2).toNat = a.toNat + 2 := by
  rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 from rfl, Nat.mod_eq_of_lt h]

private theorem add_succ_comm5 (a b : Nat) : a + (b + 1) = a + 1 + b := by omega
private theorem add_assoc_swap5 (a b c d : Nat) (h : b + c = d) : a + (b + c) = a + d := h ▸ rfl
private theorem le_sub1_of_add1_le5 {a b c : Nat} (h1 : a + 1 = b) (h2 : b ≤ c) : a ≤ c - 1 := by
  omega
private theorem lt_of_add1_eq5 {a b : Nat} (h : a + 1 = b) : a < b := by omega
private theorem sub_add_eq_of_add5 {a b c d : Nat} (h1 : b + a = c) : d + b + (a + d - d) = d + c :=
  by omega
private theorem sc_ub_step5 {s s' w w' r n : Nat} (h1 : r + 2 * w' ≤ s' + 2 * n)
    (h2 : s' + 2 * w ≤ s + 2 + 2 * w') : r + 2 * w ≤ s + 2 * (n + 1) := by omega
private theorem sc_jnz_ub5 {s t e r len : Nat}
    (h : s + 2 * (1 + t + e + r) < 2 ^ 31 + 2 * (len + 1))
    (ht : 1 ≤ t) (he : 1 ≤ e) (hr : len ≤ r) : s + 4 < 2 ^ 31 := by omega
private theorem sc_grp_ub5 {s b k r len blen : Nat}
    (h : s + 2 * (1 + b + k + r) < 2 ^ 31 + 2 * (len + 1))
    (hb : blen ≤ b) (hk : 1 ≤ k) (hr : len ≤ r) : s + 2 * blen + 2 < 2 ^ 31 := by omega
private theorem add_le_of_add_add_le5 {a b c d : Nat} (h : a + (b + c) ≤ d) : a + c ≤ d := by omega
private theorem add_lt_of_add_add_lt5 {a b c d : Nat} (h : a + (b + c) < d) : a + c < d := by omega
private theorem add_lt_of_add_le_lt5 {a b c d : Nat} (h1 : b ≤ c) (h2 : a + c < d) : a + b < d := by
  omega
private theorem sc_term_ub5 {s c r len : Nat} (h : s + 2 * (c + r) < 2 ^ 31 + 2 * (len + 1))
    (hc : 1 ≤ c) : s + 2 * r < 2 ^ 31 + 2 * len := by omega
private theorem sc_jnz_inv5 {s t e r len : Nat}
    (h : s + 2 * (1 + t + e + r) < 2 ^ 31 + 2 * (len + 1)) :
    s + 2 + 2 * (e + (t + r)) < 2 ^ 31 + 2 * (len + 1 + 1) := by omega
private theorem sc_grp_inv5 {s blen b k r len : Nat}
    (h : s + 2 * (1 + b + k + r) < 2 ^ 31 + 2 * (len + 1)) :
    s + blen + 1 + 2 * (k + (b + r)) < 2 ^ 31 + 2 * (blen + len + 1) := by omega
private theorem sc_grp_ub_fin5 (s blen len : Nat) :
    s + blen + 1 + 2 * (len + 1) ≤ s + 2 + 2 * (blen + len + 1) := by omega
private theorem bc_grp_inv5 {nv pl wb wk wr br : Nat} (h1 : wb + pl = br)
    (h2 : nv + (br + wk + wr) < 2 ^ 31) : nv + pl + (wk + (wb + wr)) < 2 ^ 31 := by omega
private theorem bc_grp_fin5 {nv pl wb wk wr br : Nat} (h1 : wb + pl = br) :
    wk + (wb + wr) + (nv + pl - nv) = br + wk + wr := by omega
private theorem bc_lin_inv5 {nv cnt bc k r : Nat}
    (h1 : cnt + k = bc) (h2 : nv + (bc + r) < 2 ^ 31) :
    nv + cnt + (k + r) < 2 ^ 31 := by omega
private theorem bc_lin_fin5 {nv cnt bc k r : Nat} (h1 : cnt + k = bc) :
    k + r + (nv + cnt - nv) = bc + r := by omega
private theorem ac_jnz_inv5 {u a e t r : Nat} (ha : a ≤ 1) (h : u + (1 + t + e + r) < 2 ^ 31) :
    u + a + (e + (t + r)) < 2 ^ 31 := by omega
private theorem ac_lin_inv5 {u a k r c : Nat} (ha : a + k ≤ c) (h : u + (c + r) < 2 ^ 31) :
    u + a + (k + r) < 2 ^ 31 := by omega
private theorem argUses0_le_one5 (vid : UInt32) (venv : List UInt32) (c : Arg0) :
    argUses0 vid venv c ≤ 1 := by
  cases c with
  | var _ => dsimp only [argUses0]; split; exact Nat.le_refl 1; exact Nat.zero_le 1
  | immBool _ | immBits _ _ => exact Nat.zero_le _

theorem sameScopeSpineSum0_append {vid : UInt32} {ds : Nat} {nxt : UInt32} :
    ∀ (xs ys : List PreItem0),
      sameScopeSpineSum0 vid ds nxt (xs ++ ys) =
        sameScopeSpineSum0 vid ds nxt xs + sameScopeSpineSum0 vid ds nxt ys
  | [], ys => by simp [sameScopeSpineSum0]
  | x :: rest, ys => by
    rw [List.cons_append]; dsimp only [sameScopeSpineSum0]
    rw [sameScopeSpineSum0_append rest ys, Nat.add_assoc]

theorem blocksNodeCount0_ge_len :
    ∀ (bs : List (List Ty0 × TFlat0)), bs.length ≤ blocksNodeCount0 bs
  | [] => Nat.le_refl 0
  | (_, b) :: rest => by
    rw [List.length_cons, Nat.add_comm]
    exact Nat.add_le_add (nodeCount0_pos b) (blocksNodeCount0_ge_len rest)

theorem workTaskNodeCount0_ge_len :
    ∀ (work : List RegaTask0), work.length ≤ workNodeCount0 (work.map RegaTask0.node)
  | [] => Nat.le_refl 0
  | t :: rest => by
    rw [List.length_cons, List.map_cons, Nat.add_comm]
    exact Nat.add_le_add (nodeCount0_pos t.node) (workTaskNodeCount0_ge_len rest)

@[expose] def blocksParamLen0 : List (List Ty0 × TFlat0) → Nat
  | [] => 0
  | (pts, _) :: rest => pts.length + blocksParamLen0 rest

theorem blocksParamLen0_le_binderCount0 :
    ∀ (bs : List (List Ty0 × TFlat0)), blocksParamLen0 bs ≤ blocksBinderCount0 bs
  | [] => Nat.le_refl 0
  | (pts, b) :: rest =>
    Nat.add_le_add (Nat.le_add_right pts.length (binderCount0 b))
      (blocksParamLen0_le_binderCount0 rest)

@[expose] def preBlockItems0 (venv : List UInt32) (nv sc : UInt32) :
    List (List Ty0 × TFlat0) → List PreItem0
  | [] => []
  | (pts, b) :: rest =>
    PreItem0.mk b (pushFreshVids0 pts.length nv venv) sc ::
      preBlockItems0 venv (nv + UInt32.ofNat pts.length) (sc + 1) rest

theorem preBlockItems0_counts (venv : List UInt32) :
    ∀ (nv sc : UInt32) (bodies : List (List Ty0 × TFlat0)),
      (preBlockItems0 venv nv sc bodies).length = bodies.length ∧
      workNodeCount0 ((preBlockItems0 venv nv sc bodies).map PreItem0.node) =
        blocksNodeCount0 bodies ∧
      workBinderCount0 ((preBlockItems0 venv nv sc bodies).map PreItem0.node) +
        blocksParamLen0 bodies = blocksBinderCount0 bodies ∧
      workArgCount0 ((preBlockItems0 venv nv sc bodies).map PreItem0.node) =
        blocksArgCount0 bodies
  | _, _, [] => ⟨rfl, rfl, rfl, rfl⟩
  | nv, sc, (pts, b) :: rest => by
    have ih := preBlockItems0_counts venv (nv + UInt32.ofNat pts.length) (sc + 1) rest
    simp only [preBlockItems0, List.length_cons, List.map_cons, workNodeCount0, blocksNodeCount0,
      workBinderCount0, blocksBinderCount0, blocksParamLen0, workArgCount0, blocksArgCount0]
    exact ⟨congrArg Nat.succ ih.1, congrArg (nodeCount0 b + ·) ih.2.1,
      by rw [← ih.2.2.1]; ac_rfl, congrArg (argCount0 b + ·) ih.2.2.2⟩

theorem preEnqueueGroup0_eq :
    ∀ (staged work : List PreItem0),
      preEnqueueGroup0 staged work = staged.reverse ++ work
  | [], work => rfl
  | item :: rest, work => by
    dsimp only [preEnqueueGroup0]
    rw [preEnqueueGroup0_eq rest (item :: work), List.reverse_cons, List.append_assoc,
      List.singleton_append]

theorem prePushGroup0_spec (venv : List UInt32) :
    ∀ (bodies : List (List Ty0 × TFlat0)) (st : PreSt0) (nextSc : UInt32)
      (acc : List PreItem0),
      blocksSigLensFitU32 bodies = true →
      st.nextVid.toNat + blocksParamLen0 bodies < 2 ^ 32 →
      nextSc.toNat + bodies.length < 2 ^ 32 →
      st.defScope.size = st.nextVid.toNat →
      st.uses.size = st.nextVid.toNat →
      st.escaped.size = st.nextVid.toNat →
      let out := prePushGroup0 bodies venv (PreOut0.mk st nextSc acc)
      out.work = (preBlockItems0 venv st.nextVid nextSc bodies).reverse ++ acc ∧
      out.nextScope.toNat = nextSc.toNat + bodies.length ∧
      out.st.nextVid.toNat = st.nextVid.toNat + blocksParamLen0 bodies ∧
      out.st.defScope.size = out.st.nextVid.toNat ∧
      out.st.uses.size = out.st.nextVid.toNat ∧
      out.st.escaped.size = out.st.nextVid.toNat ∧
      (∀ v < st.nextVid.toNat, out.st.defScope.getD v 0 = st.defScope.getD v 0) ∧
      (∀ v, st.nextVid.toNat ≤ v → v < out.st.nextVid.toNat →
        nextSc.toNat ≤ out.st.defScope.getD v 0 ∧
        out.st.defScope.getD v 0 < nextSc.toNat + bodies.length) ∧
      (∀ v, out.st.uses.getD v 0 = if v < st.nextVid.toNat then st.uses.getD v 0 else 0) ∧
      (∀ v, out.st.escaped.getD v 0 =
        if v < st.nextVid.toNat then st.escaped.getD v 0 else 0)
  | [], st, nextSc, acc, _, _, _, hds, hus, hes => by
    refine ⟨rfl, rfl, rfl, hds, hus, hes, fun _ _ => rfl,
      fun v h1 h2 => False.elim (Nat.not_lt.mpr h1 h2),
      fun v => by
        dsimp only [prePushGroup0]; split
        · rfl
        · rename_i hnv; simp only [Array.getD, show ¬ v < st.uses.size from hus ▸ hnv, ↓reduceDIte],
      fun v => by
        dsimp only [prePushGroup0]; split
        · rfl
        · rename_i hnv
          simp only [Array.getD, show ¬ v < st.escaped.size from hes ▸ hnv, ↓reduceDIte]⟩
  | (pts, b) :: rest, st, nextSc, acc, hfit, hnv, hsc, hds, hus, hes => by
    simp only [blocksSigLensFitU32, listLenFitsU32, Bool.and_eq_true, decide_eq_true_eq] at hfit
    dsimp only [blocksParamLen0, List.length_cons] at hnv hsc
    have hlen : (tyLenU0 pts 0).toNat = pts.length := tyLenU0_eq_of_lt hfit.1.1
    have hnv_p : st.nextVid.toNat + pts.length < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ _) _) hnv
    have hbind := preBindLoop0_spec pts.length (tyLenU0 pts 0) nextSc venv st hlen hnv_p hds hus hes
    dsimp only at hbind
    let st1 := (preBindLoop0 (tyLenU0 pts 0) nextSc venv st).2
    let item0 := PreItem0.mk b (pushFreshVids0 pts.length st.nextVid venv) nextSc
    have hnv1 : st1.nextVid = st.nextVid + UInt32.ofNat pts.length :=
      u32_eq_add_of_toNat hbind.2.1 hnv_p
    have hsc1 : (nextSc + 1).toNat = nextSc.toNat + 1 :=
      u32_add1_toNat
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _) hsc)
    have ih := prePushGroup0_spec venv rest st1 (nextSc + 1) (item0 :: acc) hfit.2
      (by rw [hbind.2.1, Nat.add_assoc]; exact hnv)
      (by rw [hsc1, ← add_succ_comm5]; exact hsc)
      (hbind.2.2.1.trans hbind.2.1.symm) (hbind.2.2.2.1.trans hbind.2.1.symm)
      (hbind.2.2.2.2.1.trans hbind.2.1.symm)
    dsimp only at ih
    have heq_start :
        prePushGroup0 rest venv (prePushOne0 (pts, b) venv (PreOut0.mk st nextSc acc)) =
        prePushGroup0 rest venv (PreOut0.mk st1 (nextSc + 1) (item0 :: acc)) := by
      dsimp only [prePushOne0]; rw [hbind.1]
    dsimp only [prePushGroup0]
    rw [heq_start]
    refine ⟨?_, ?_, ?_, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · rw [ih.1, preBlockItems0, List.reverse_cons, List.append_assoc, List.singleton_append, hnv1]
    · rw [ih.2.1, hsc1, List.length_cons, ← add_succ_comm5]
    · rw [ih.2.2.1, hbind.2.1, blocksParamLen0, Nat.add_assoc]
    · intro v hv
      rw [ih.2.2.2.2.2.2.1 v (hbind.2.1.symm ▸ Nat.lt_of_lt_of_le hv (Nat.le_add_right _ _)),
        hbind.2.2.2.2.2.1 v, ite_eq_left hv]
    · intro v h1 h2
      rw [ih.2.2.1, hbind.2.1] at h2
      by_cases hv1 : v < st1.nextVid.toNat
      · rw [ih.2.2.2.2.2.2.1 v hv1, hbind.2.2.2.2.2.1 v,
          ite_eq_right (Nat.not_lt.mpr h1), ite_eq_left (hbind.2.1 ▸ hv1)]
        exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _)⟩
      · have hm := ih.2.2.2.2.2.2.2.1 v (Nat.le_of_not_lt hv1)
          (by rw [ih.2.2.1, hbind.2.1]; exact h2)
        rw [hsc1] at hm
        exact ⟨Nat.le_trans (Nat.le_succ _) hm.1,
          by rw [List.length_cons, add_succ_comm5]; exact hm.2⟩
    · intro v
      rw [ih.2.2.2.2.2.2.2.2.1 v, hbind.2.2.2.2.2.2.1 v]
      by_cases hv1 : v < st1.nextVid.toNat
      · by_cases hv0 : v < st.nextVid.toNat
        · simp only [hv1, hv0, ↓reduceIte]
        · simp only [hv1, hv0, ↓reduceIte]
      · have hv0 : ¬ v < st.nextVid.toNat := fun h =>
          hv1 (hbind.2.1.symm ▸ Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
        simp only [hv1, hv0, ↓reduceIte]
    · intro v
      rw [ih.2.2.2.2.2.2.2.2.2 v, hbind.2.2.2.2.2.2.2 v]
      by_cases hv1 : v < st1.nextVid.toNat
      · by_cases hv0 : v < st.nextVid.toNat
        · simp only [hv1, hv0, ↓reduceIte]
        · simp only [hv1, hv0, ↓reduceIte]
      · have hv0 : ¬ v < st.nextVid.toNat := fun h =>
          hv1 (hbind.2.1.symm ▸ Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
        simp only [hv1, hv0, ↓reduceIte]

theorem preBlockItems0_ok {ctx : LegalCtx0} {vT : List Ty0} {lT' : List (List Ty0)}
    {venv : List UInt32} {maxVid : Nat} :
    ∀ {bodies : List (List Ty0 × TFlat0)} {nv sc : UInt32},
      venv.length = vT.length →
      (∀ v ∈ venv, v.toNat < nv.toNat) →
      nv.toNat + blocksParamLen0 bodies ≤ maxVid →
      maxVid < 2 ^ 32 →
      sc.toNat + bodies.length < 2 ^ 32 →
      (∀ entry ∈ bodies,
        entry.1.length < 2 ^ 32 ∧
        WfNode0 ctx (pushTys0 entry.1 vT) lT' entry.2 ∧
        entry.2.sigLensFitU32 = true ∧ entry.2.noNegBool = true) →
      (∀ p ∈ preBlockItems0 venv nv sc bodies,
        p.scope.toNat < sc.toNat + bodies.length ∧
        PreItemOk0 ctx maxVid p) ∧
      (∀ p ∈ preBlockItems0 venv nv sc bodies, sc.toNat ≤ p.scope.toNat) ∧
      ((preBlockItems0 venv nv sc bodies).map PreItem0.scope).Nodup
  | [], _, _, _, _, _, _, _, _ =>
    ⟨fun _ hm => False.elim (List.not_mem_nil hm),
     fun _ hm => False.elim (List.not_mem_nil hm), List.nodup_nil⟩
  | (pts, b) :: rest, nv, sc, hvlen, hvlt, hnv, hmax, hsc, hmem => by
    dsimp only [blocksParamLen0, List.length_cons] at hnv hsc
    have h0 := hmem (pts, b) List.mem_cons_self
    dsimp only at h0
    have hnv_p_le : nv.toNat + pts.length ≤ maxVid :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hnv
    have hnv1 : (nv + UInt32.ofNat pts.length).toNat = nv.toNat + pts.length :=
      u32_add_ofNat_toNat5 (Nat.lt_of_le_of_lt hnv_p_le hmax)
    have hsc1 : (sc + 1).toNat = sc.toNat + 1 :=
      u32_add1_toNat
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _) hsc)
    have ih := preBlockItems0_ok (lT' := lT') (bodies := rest)
      (nv := nv + UInt32.ofNat pts.length) (sc := sc + 1) hvlen
      (fun v hm => by rw [hnv1]; exact Nat.lt_of_lt_of_le (hvlt v hm) (Nat.le_add_right _ _))
      (by rw [hnv1, Nat.add_assoc]; exact hnv) hmax (by rw [hsc1, ← add_succ_comm5]; exact hsc)
      (fun e he => hmem e (List.mem_cons_of_mem _ he))
    dsimp only [preBlockItems0]
    have hp0_ok : PreItemOk0 ctx maxVid (PreItem0.mk b (pushFreshVids0 pts.length nv venv) sc) := by
      refine ⟨pushTys0 pts vT, lT', ?_, ?_, h0.2.1, h0.2.2.1, h0.2.2.2⟩
      · rw [pushFreshVids0_length, hvlen, pushTys0_eq_pushTypes, pushTypes_length]
      · intro v hm
        rcases (mem_pushFreshVids0 pts.length nv venv v).mp hm with h1 | ⟨j, hj, rfl⟩
        · exact Nat.lt_of_lt_of_le (hvlt v h1) (Nat.le_trans (Nat.le_add_right _ _) hnv_p_le)
        · have hltj : nv.toNat + j < nv.toNat + pts.length := Nat.add_lt_add_left hj _
          rw [u32_add_ofNat_toNat5 (Nat.lt_trans hltj (Nat.lt_of_le_of_lt hnv_p_le hmax))]
          exact Nat.lt_of_lt_of_le hltj hnv_p_le
    refine ⟨fun p hp => ?_, fun p hp => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, ih.2.2⟩⟩
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _), hp0_ok⟩
      · have hi := ih.1 p hp'; rw [hsc1, ← add_succ_comm5] at hi; exact hi
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact Nat.le_refl _
      · have hle := ih.2.1 p hp'; rw [hsc1] at hle; exact Nat.le_trans (Nat.le_succ _) hle
    · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      have hge := hsc1 ▸ ih.2.1 p hp
      exact Nat.not_lt.mpr (hpe ▸ hge) (Nat.lt_succ_self _)

private abbrev PreRunPost0 (N : Nat) (fuel nextSc : UInt32) (st : PreSt0)
    (work : List PreItem0) : Prop :=
  let r := preRunAux0 fuel nextSc st work
  r.2.nextVid.toNat = st.nextVid.toNat + workBinderCount0 (work.map PreItem0.node) ∧
  r.2.defScope.size = r.2.nextVid.toNat ∧
  r.2.uses.size = r.2.nextVid.toNat ∧
  r.2.escaped.size = r.2.nextVid.toNat ∧
  nextSc.toNat ≤ r.1.toNat ∧ r.1.toNat + 2 * work.length ≤ nextSc.toNat + 2 * N ∧
  (∀ v < st.nextVid.toNat, r.2.defScope.getD v 0 = st.defScope.getD v 0) ∧
  (∀ v < r.2.nextVid.toNat, r.2.defScope.getD v 0 < r.1.toNat) ∧
  (∀ v < st.nextVid.toNat, st.escaped.getD v 0 = 1 → r.2.escaped.getD v 0 = 1) ∧
  (∀ v < r.2.nextVid.toNat, r.2.escaped.getD v 0 = 0 ∨ r.2.escaped.getD v 0 = 1) ∧
  (∀ v < r.2.nextVid.toNat,
    r.2.uses.getD v 0 ≤ (if v < st.nextVid.toNat then st.uses.getD v 0 else 0) +
      workArgCount0 (work.map PreItem0.node)) ∧
  (∀ v < st.nextVid.toNat,
    r.2.uses.getD v 0 = st.uses.getD v 0 +
      sameScopeSpineSum0 (UInt32.ofNat v) (st.defScope.getD v 0) st.nextVid work)

private abbrev PreNotePost5 (cur : PreItem0) (st : PreSt0) : Prop :=
  let st1 := preNoteNode0 cur.scope cur.venv cur.node st
  st1.nextVid = st.nextVid ∧ st1.defScope = st.defScope ∧
  st1.uses.size = st.nextVid.toNat ∧ st1.escaped.size = st.nextVid.toNat ∧
  (∀ v < st.nextVid.toNat, st1.escaped.getD v 0 = 0 ∨ st1.escaped.getD v 0 = 1) ∧
  (∀ v < st.nextVid.toNat,
    if st.defScope.getD v 0 = cur.scope.toNat then
      st1.uses.getD v 0 =
        st.uses.getD v 0 + nodeArgsUses0 (UInt32.ofNat v) cur.venv cur.node ∧
      st1.escaped.getD v 0 = st.escaped.getD v 0
    else
      st1.uses.getD v 0 = st.uses.getD v 0 ∧
      st1.escaped.getD v 0 =
        if 0 < nodeArgsUses0 (UInt32.ofNat v) cur.venv cur.node then 1 else st.escaped.getD v 0)

private theorem preNotePost5_esc_mono {cur : PreItem0} {st : PreSt0} (h : PreNotePost5 cur st)
    {v : Nat} (hv : v < st.nextVid.toNat) (he : st.escaped.getD v 0 = 1) :
    (preNoteNode0 cur.scope cur.venv cur.node st).escaped.getD v 0 = 1 := by
  have hv1 := h.2.2.2.2.2 v hv
  split at hv1
  · exact hv1.2.trans he
  · rw [hv1.2, he]; split <;> rfl

private theorem preNotePost5_use_le {cur : PreItem0} {st : PreSt0} (h : PreNotePost5 cur st)
    {v : Nat} (hv : v < st.nextVid.toNat) :
    (preNoteNode0 cur.scope cur.venv cur.node st).uses.getD v 0 ≤
      st.uses.getD v 0 + nodeArgsUses0 (UInt32.ofNat v) cur.venv cur.node := by
  have hv1 := h.2.2.2.2.2 v hv
  split at hv1
  · rw [hv1.1]; exact Nat.le_refl _
  · rw [hv1.1]; exact Nat.le_add_right _ _

private theorem preRunAux0_finish_step {N : Nat} {fuel nextSc : UInt32} {st : PreSt0}
    {cur : PreItem0} {rest : List PreItem0} {st1 : PreSt0} {out : PreOut0}
    (hfne : fuel ≠ 0)
    (hst1_def : st1 = preNoteNode0 cur.scope cur.venv cur.node st)
    (hout_def : out = preStepPush0 cur st1 nextSc rest)
    (hcnt : workNodeCount0 (out.work.map PreItem0.node) + 1 = N)
    (hesc_st1 : ∀ v < st.nextVid.toNat, st.escaped.getD v 0 = 1 → st1.escaped.getD v 0 = 1)
    (huse_st1 : ∀ v < st.nextVid.toNat,
      st1.uses.getD v 0 ≤ st.uses.getD v 0 + nodeArgsUses0 (UInt32.ofNat v) cur.venv cur.node)
    (hds_eq : ∀ v < st.nextVid.toNat, out.st.defScope.getD v 0 = st.defScope.getD v 0)
    (hesc_mono : ∀ v < st.nextVid.toNat, st1.escaped.getD v 0 = 1 → out.st.escaped.getD v 0 = 1)
    (hus_eq : ∀ v < out.st.nextVid.toNat,
      out.st.uses.getD v 0 = if v < st.nextVid.toNat then st1.uses.getD v 0 else 0)
    (hbc : workBinderCount0 (out.work.map PreItem0.node) +
        (out.st.nextVid.toNat - st.nextVid.toNat) =
      workBinderCount0 ((cur :: rest).map PreItem0.node))
    (hnv_le : st.nextVid.toNat ≤ out.st.nextVid.toNat)
    (hsc_le : nextSc.toNat ≤ out.nextScope.toNat)
    (hsc_ub :
      out.nextScope.toNat + 2 * (cur :: rest).length ≤ nextSc.toNat + 2 + 2 * out.work.length)
    (hsum_u : ∀ v < st.nextVid.toNat,
      nodeArgsUses0 (UInt32.ofNat v) cur.venv cur.node +
        workArgCount0 (out.work.map PreItem0.node) ≤
      workArgCount0 ((cur :: rest).map PreItem0.node))
    (hsame_sum : ∀ v < st.nextVid.toNat,
      st1.uses.getD v 0 +
        sameScopeSpineSum0 (UInt32.ofNat v) (st.defScope.getD v 0) out.st.nextVid out.work =
      st.uses.getD v 0 +
        sameScopeSpineSum0 (UInt32.ofNat v) (st.defScope.getD v 0) st.nextVid (cur :: rest))
    (hac_le : workArgCount0 (out.work.map PreItem0.node) ≤
      workArgCount0 ((cur :: rest).map PreItem0.node))
    (ih_r : PreRunPost0 (workNodeCount0 (out.work.map PreItem0.node))
      (fuel - 1) out.nextScope out.st out.work) :
    PreRunPost0 N fuel nextSc st (cur :: rest) := by
  have hdef_out : preRunAux0 fuel nextSc st (cur :: rest) =
      preRunAux0 (fuel - 1) out.nextScope out.st out.work := by
    rw [hout_def, hst1_def]; exact preRunAux0_succ hfne nextSc st cur rest
  dsimp only [PreRunPost0] at ih_r ⊢
  rw [hdef_out]
  refine ⟨by rw [ih_r.1, ← hbc, Nat.add_comm (out.st.nextVid.toNat),
      Nat.add_comm (st.nextVid.toNat),
      Nat.add_assoc, Nat.sub_add_cancel hnv_le, Nat.add_comm],
    ih_r.2.1, ih_r.2.2.1, ih_r.2.2.2.1,
    Nat.le_trans hsc_le ih_r.2.2.2.2.1,
    hcnt ▸ sc_ub_step5 ih_r.2.2.2.2.2.1 hsc_ub,
    fun v hv => (ih_r.2.2.2.2.2.2.1 v (Nat.lt_of_lt_of_le hv hnv_le)).trans (hds_eq v hv),
    ih_r.2.2.2.2.2.2.2.1,
    fun v hv he => ih_r.2.2.2.2.2.2.2.2.1 v (Nat.lt_of_lt_of_le hv hnv_le)
      (hesc_mono v hv (hesc_st1 v hv he)),
    ih_r.2.2.2.2.2.2.2.2.2.1,
    fun v hv => ?_,
    fun v hv => ?_⟩
  · have hru := ih_r.2.2.2.2.2.2.2.2.2.2.1 v hv
    by_cases hv_out : v < out.st.nextVid.toNat
    · rw [ite_eq_left hv_out, hus_eq v hv_out] at hru
      by_cases hv0 : v < st.nextVid.toNat
      · rw [ite_eq_left hv0] at hru ⊢
        exact Nat.le_trans hru (Nat.le_trans (Nat.add_le_add_right (huse_st1 v hv0) _)
          (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (hsum_u v hv0) _))
      · rw [ite_eq_right hv0, Nat.zero_add] at hru ⊢
        exact Nat.le_trans hru hac_le
    · rw [ite_eq_right hv_out, Nat.zero_add] at hru
      have hv0 : ¬ v < st.nextVid.toNat := fun h => hv_out (Nat.lt_of_lt_of_le h hnv_le)
      rw [ite_eq_right hv0, Nat.zero_add]
      exact Nat.le_trans hru hac_le
  · rw [ih_r.2.2.2.2.2.2.2.2.2.2.2 v (Nat.lt_of_lt_of_le hv hnv_le),
      hus_eq v (Nat.lt_of_lt_of_le hv hnv_le), hds_eq v hv, ite_eq_left hv]
    exact hsame_sum v hv

private theorem preRunAux0_step_term {ctx : LegalCtx0} {N : Nat} {fuel nextSc : UInt32}
    {st : PreSt0} {cur : PreItem0} {rest : List PreItem0}
    (ih : ∀ M < N, ∀ (f ns : UInt32) (s : PreSt0) (w : List PreItem0),
      workNodeCount0 (w.map PreItem0.node) = M → M ≤ f.toNat → PreWorkInv0 ctx ns s w →
      PreRunPost0 M f ns s w)
    (hinv : PreWorkInv0 ctx nextSc st (cur :: rest))
    (hle : N ≤ fuel.toNat) (hfne : fuel ≠ 0)
    (hN1 : (fuel - 1).toNat = fuel.toNat - 1)
    (hnp : PreNotePost5 cur st)
    (hcnt : workNodeCount0
      ((preStepPush0 cur (preNoteNode0 cur.scope cur.venv cur.node st) nextSc rest).work.map
        PreItem0.node) + 1 = N)
    (hrest_nodup : (rest.map PreItem0.scope).Nodup)
    (hrest_lt : ∀ p ∈ rest, p.scope.toNat < nextSc.toNat)
    (ht : isTerm0 cur.node = true) :
    PreRunPost0 N fuel nextSc st (cur :: rest) := by
  let st1 := preNoteNode0 cur.scope cur.venv cur.node st
  let out := preStepPush0 cur st1 nextSc rest
  have ⟨hst1_nv, hst1_ds, hst1_usz, hst1_esz, hst1_eb, hst1_step⟩ := hnp
  have hout : out = PreOut0.mk st1 nextSc rest := by
    dsimp only [out, preStepPush0]; rw [ite_eq_left ht]
  have hbc0 : binderCount0 cur.node = 0 := by
    cases hnd : cur.node <;> rw [hnd] at ht <;> first | rfl | exact absurd ht Bool.false_ne_true
  have hsp_eq : ∀ vid, spineUses0 vid cur.venv st.nextVid cur.node =
      nodeArgsUses0 vid cur.venv cur.node := fun vid => by
    cases hnd : cur.node <;> rw [hnd] at ht <;> first | rfl | exact absurd ht Bool.false_ne_true
  have hac0 : workArgCount0 (rest.map PreItem0.node) ≤
      workArgCount0 ((cur :: rest).map PreItem0.node) := Nat.le_add_left _ _
  have huses_b : ∀ v < st1.nextVid.toNat,
      st1.uses.getD v 0 + workArgCount0 (rest.map PreItem0.node) < 2 ^ 31 := fun v hv => by
    have hv' : v < st.nextVid.toNat := hst1_nv ▸ hv
    have hb := hinv.uses_bound v hv'
    rw [List.map_cons] at hb; dsimp only [workArgCount0] at hb
    have hle1 : st1.uses.getD v 0 + workArgCount0 (rest.map PreItem0.node) ≤
        st.uses.getD v 0 + (argCount0 cur.node + workArgCount0 (rest.map PreItem0.node)) := by
      have h1 := Nat.add_le_add_right (preNotePost5_use_le hnp hv')
        (workArgCount0 (rest.map PreItem0.node))
      rw [Nat.add_assoc] at h1
      exact Nat.le_trans h1
        (Nat.add_le_add_left (Nat.add_le_add_right (nodeArgsUses0_le_argCount0 _ _ _) _) _)
    exact Nat.lt_of_le_of_lt hle1 hb
  have hinv' : PreWorkInv0 ctx out.nextScope out.st out.work := by
    rw [hout]; dsimp only
    refine ⟨(by rw [hst1_nv, hst1_ds]; exact hinv.defScope_sz),
      (by rw [hst1_nv]; exact hst1_usz), (by rw [hst1_nv]; exact hst1_esz),
      fun v hv => hst1_ds.symm ▸ hinv.defScope_lt v (hst1_nv ▸ hv),
      fun v hv => hst1_eb v (hst1_nv ▸ hv),
      hrest_nodup, hrest_lt,
      fun p hp => hst1_nv.symm ▸ hinv.items_ok p (List.mem_cons_of_mem _ hp),
      (by
        rw [hst1_nv]; have hb := hinv.nextVid_bound
        rw [List.map_cons] at hb; dsimp only [workBinderCount0] at hb; rw [hbc0, Nat.zero_add] at hb
        exact hb),
      ⟨sc_term_ub5 (by have hb := hinv.nextSc_bound.1; rw [List.map_cons, List.length_cons] at hb
                       exact hb) (nodeCount0_pos cur.node),
       Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (by have hb := hinv.nextSc_bound.2
                                                    rw [List.map_cons] at hb; exact hb)⟩,
      Nat.lt_of_le_of_lt hac0 hinv.argCount_bound, huses_b⟩
  have ih_r := ih _ (lt_of_add1_eq5 hcnt) (fuel - 1) out.nextScope out.st out.work rfl
    (hN1 ▸ le_sub1_of_add1_le5 hcnt hle) hinv'
  exact preRunAux0_finish_step (st1 := st1) (out := out) hfne rfl rfl hcnt
    (fun v hv he => preNotePost5_esc_mono hnp hv he)
    (fun v hv => preNotePost5_use_le hnp hv)
    (fun v _ => by rw [hout, hst1_ds])
    (fun v _ h => by rw [hout]; exact h)
    (fun v hv => by rw [hout]; rw [hout, hst1_nv] at hv; exact (ite_eq_left hv).symm)
    (by rw [hout, hst1_nv, Nat.sub_self, Nat.add_zero, List.map_cons]
        dsimp only [workBinderCount0]; rw [hbc0, Nat.zero_add])
    (by rw [hout, hst1_nv]; exact Nat.le_refl _)
    (by rw [hout]; exact Nat.le_refl _)
    (by rw [hout, List.length_cons, Nat.mul_add, Nat.add_assoc]; exact Nat.le_of_eq (by ac_rfl))
    (fun v _ => by
      rw [hout, List.map_cons]; exact Nat.add_le_add_right (nodeArgsUses0_le_argCount0 _ _ _) _)
    (fun v hv => by
      rw [hout, hst1_nv]; dsimp only [sameScopeSpineSum0]
      have hv1 := hst1_step v hv
      split at hv1
      · rename_i heq; rw [ite_eq_left heq, hsp_eq, hv1.1, Nat.add_assoc]
      · rename_i hne; rw [ite_eq_right hne, Nat.zero_add, hv1.1])
    (by rw [hout]; exact hac0) ih_r

private theorem preRunAux0_step_jnz {ctx : LegalCtx0} {N : Nat} {fuel nextSc : UInt32}
    {st : PreSt0} {cur : PreItem0} {rest : List PreItem0}
    {vT : List Ty0} {lT : List (List Ty0)} {c : Arg0} {t e : TFlat0}
    (ih : ∀ M < N, ∀ (f ns : UInt32) (s : PreSt0) (w : List PreItem0),
      workNodeCount0 (w.map PreItem0.node) = M → M ≤ f.toNat → PreWorkInv0 ctx ns s w →
      PreRunPost0 M f ns s w)
    (hinv : PreWorkInv0 ctx nextSc st (cur :: rest))
    (hle : N ≤ fuel.toNat) (hfne : fuel ≠ 0)
    (hN1 : (fuel - 1).toNat = fuel.toNat - 1)
    (hvlen : cur.venv.length = vT.length)
    (hvlt : ∀ v ∈ cur.venv, v.toNat < st.nextVid.toNat)
    (hwf : WfNode0 ctx vT lT cur.node) (hfit : cur.node.sigLensFitU32 = true)
    (hnb : cur.node.noNegBool = true)
    (hnp : PreNotePost5 cur st)
    (hcnt : workNodeCount0
      ((preStepPush0 cur (preNoteNode0 cur.scope cur.venv cur.node st) nextSc rest).work.map
        PreItem0.node) + 1 = N)
    (hrest_nodup : (rest.map PreItem0.scope).Nodup)
    (hrest_lt : ∀ p ∈ rest, p.scope.toNat < nextSc.toNat)
    (hnd_eq : cur.node = .jnz c t e) :
    PreRunPost0 N fuel nextSc st (cur :: rest) := by
  let st1 := preNoteNode0 cur.scope cur.venv cur.node st
  let out := preStepPush0 cur st1 nextSc rest
  have ⟨hst1_nv, hst1_ds, hst1_usz, hst1_esz, hst1_eb, hst1_step⟩ := hnp
  have hout : out = PreOut0.mk st1 (nextSc + 2)
      (PreItem0.mk e cur.venv (nextSc + 1) :: PreItem0.mk t cur.venv nextSc :: rest) := by
    dsimp only [out, preStepPush0]; rw [hnd_eq]; rfl
  have hsc_ub_big : nextSc.toNat + 4 < 2 ^ 31 :=
    sc_jnz_ub5 (by
      have hb := hinv.nextSc_bound.1; rw [List.map_cons, List.length_cons, hnd_eq] at hb
      exact hb) (nodeCount0_pos t) (nodeCount0_pos e) (workPreNodeCount0_ge_len rest)
  have hsc1 : (nextSc + 1).toNat = nextSc.toNat + 1 :=
    u32_add1_toNat (lt32_of_lt31_5 (add_lt_of_add_le_lt5 (by decide) hsc_ub_big))
  have hsc2 : (nextSc + 2).toNat = nextSc.toNat + 2 :=
    u32_add2_toNat5 (lt32_of_lt31_5 (add_lt_of_add_le_lt5 (by decide) hsc_ub_big))
  rw [hnd_eq] at hwf hfit hnb
  cases hwf with | jnz _ hwft hwfe =>
  dsimp only [TFlat0.sigLensFitU32] at hfit; rw [Bool.and_eq_true] at hfit
  dsimp only [TFlat0.noNegBool] at hnb; rw [Bool.and_eq_true] at hnb
  have hnd_scopes : ([nextSc + 1, nextSc] ++ rest.map PreItem0.scope).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hrest_nodup⟩⟩
    · intro hm
      rcases List.mem_cons.mp hm with h | h
      · have hn := congrArg UInt32.toNat h; rw [hsc1] at hn
        exact Nat.succ_ne_self nextSc.toNat hn
      · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
        have hlt := hrest_lt p hp; rw [hpe, hsc1] at hlt
        exact Nat.not_lt.mpr (Nat.le_succ _) hlt
    · intro hm
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      exact Nat.lt_irrefl _ (hpe ▸ hrest_lt p hp)
  have huses_b : ∀ v < st1.nextVid.toNat,
      st1.uses.getD v 0 +
        (argCount0 e + (argCount0 t + workArgCount0 (rest.map PreItem0.node))) < 2 ^ 31 := by
    intro v hv
    have hv' : v < st.nextVid.toNat := hst1_nv ▸ hv
    have hb := hinv.uses_bound v hv'
    rw [List.map_cons, hnd_eq] at hb; dsimp only [workArgCount0, argCount0] at hb
    have huse : st1.uses.getD v 0 ≤ st.uses.getD v 0 + argUses0 (UInt32.ofNat v) cur.venv c := by
      have h1 := preNotePost5_use_le hnp hv'
      dsimp only [st1]; rw [hnd_eq] at h1 ⊢; exact h1
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right huse _)
      (ac_jnz_inv5 (argUses0_le_one5 (UInt32.ofNat v) cur.venv c) hb)
  have hinv' : PreWorkInv0 ctx out.nextScope out.st out.work := by
    rw [hout]; dsimp only
    refine ⟨(by rw [hst1_nv, hst1_ds]; exact hinv.defScope_sz),
      (by rw [hst1_nv]; exact hst1_usz), (by rw [hst1_nv]; exact hst1_esz),
      fun v hv => by
        rw [hst1_ds, hsc2]
        exact Nat.lt_of_lt_of_le (hinv.defScope_lt v (hst1_nv ▸ hv)) (Nat.le_add_right _ _),
      fun v hv => hst1_eb v (hst1_nv ▸ hv),
      by simpa only [List.map_cons, List.cons_append, List.nil_append] using hnd_scopes,
      fun p hp => by
        rw [hsc2]
        rcases List.mem_cons.mp hp with rfl | hp1
        · dsimp only; rw [hsc1]; exact Nat.lt_succ_self _
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
          · exact Nat.lt_of_lt_of_le (hrest_lt p hp2) (Nat.le_add_right _ _),
      fun p hp => by
        rw [hst1_nv]
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨vT, lT, hvlen, hvlt, hwfe, hfit.2, hnb.2⟩
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · exact ⟨vT, lT, hvlen, hvlt, hwft, hfit.1, hnb.1⟩
          · exact hinv.items_ok p (List.mem_cons_of_mem _ hp2),
      (by
        rw [hst1_nv]; have hb := hinv.nextVid_bound
        rw [List.map_cons, hnd_eq] at hb; simp only [List.map_cons]
        dsimp only [workBinderCount0, binderCount0] at hb ⊢
        rw [show binderCount0 e + (binderCount0 t + workBinderCount0 (rest.map PreItem0.node)) =
          binderCount0 t + binderCount0 e + workBinderCount0 (rest.map PreItem0.node) by ac_rfl]
        exact hb),
      ⟨(by
        rw [hsc2, List.map_cons, List.map_cons, List.length_cons, List.length_cons]
        have hb := hinv.nextSc_bound.1; rw [List.map_cons, List.length_cons, hnd_eq] at hb
        exact sc_jnz_inv5 hb),
       (by
        have hb := hinv.nextSc_bound.2; rw [List.map_cons, hnd_eq] at hb
        dsimp only [workNodeCount0, nodeCount0] at hb ⊢
        rw [List.map_cons, List.map_cons]; dsimp only [workNodeCount0]
        have hle1 : nodeCount0 e + (nodeCount0 t + workNodeCount0 (rest.map PreItem0.node)) ≤
            1 + nodeCount0 t + nodeCount0 e + workNodeCount0 (rest.map PreItem0.node) := by
          rw [← Nat.add_assoc, Nat.add_comm (nodeCount0 e), Nat.add_assoc 1]
          exact Nat.add_le_add_right (Nat.le_add_left _ 1) _
        exact Nat.lt_of_le_of_lt hle1 hb)⟩,
      (by
        have hb := hinv.argCount_bound; rw [List.map_cons, hnd_eq] at hb
        rw [List.map_cons, List.map_cons]; dsimp only [workArgCount0, argCount0] at hb ⊢
        have hle1 : argCount0 e + (argCount0 t + workArgCount0 (rest.map PreItem0.node)) ≤
            1 + argCount0 t + argCount0 e + workArgCount0 (rest.map PreItem0.node) := by
          rw [← Nat.add_assoc, Nat.add_comm (argCount0 e), Nat.add_assoc 1]
          exact Nat.add_le_add_right (Nat.le_add_left _ 1) _
        exact Nat.lt_of_le_of_lt hle1 hb),
      by rw [List.map_cons]; dsimp only [workArgCount0]; exact huses_b⟩
  have ih_r := ih _ (lt_of_add1_eq5 hcnt) (fuel - 1) out.nextScope out.st out.work rfl
    (hN1 ▸ le_sub1_of_add1_le5 hcnt hle) hinv'
  exact preRunAux0_finish_step (st1 := st1) (out := out) hfne rfl rfl hcnt
    (fun v hv he => preNotePost5_esc_mono hnp hv he)
    (fun v hv => preNotePost5_use_le hnp hv)
    (fun v _ => by rw [hout, hst1_ds])
    (fun v _ h => by rw [hout]; exact h)
    (fun v hv => by rw [hout]; rw [hout, hst1_nv] at hv; exact (ite_eq_left hv).symm)
    (by rw [hout, hst1_nv, Nat.sub_self, Nat.add_zero]; simp only [List.map_cons]; rw [hnd_eq]
        dsimp only [workBinderCount0, binderCount0]; ac_rfl)
    (by rw [hout, hst1_nv]; exact Nat.le_refl _)
    (by rw [hout]; dsimp only; rw [hsc2]; exact Nat.le_add_right _ _)
    (by rw [hout]; dsimp only; rw [hsc2, List.length_cons, List.length_cons, List.length_cons]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.le_succ _)) _)
    (fun v _ => by
      rw [hout]; simp only [List.map_cons]; rw [hnd_eq]
      dsimp only [workArgCount0, nodeArgsUses0, argCount0]
      have h1 := argUses0_le_one5 (UInt32.ofNat v) cur.venv c
      rw [show argUses0 (UInt32.ofNat v) cur.venv c +
          (argCount0 e + (argCount0 t + workArgCount0 (rest.map PreItem0.node))) =
        argUses0 (UInt32.ofNat v) cur.venv c + argCount0 t + argCount0 e +
          workArgCount0 (rest.map PreItem0.node) by ac_rfl]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _) _)
    (fun v hv => by
      rw [hout, hst1_nv]
      have hdl := hinv.defScope_lt v hv
      have hne1 : st.defScope.getD v 0 ≠ (nextSc + 1).toNat :=
        Nat.ne_of_lt (hsc1 ▸ Nat.lt_succ_of_lt hdl)
      have hne0 : st.defScope.getD v 0 ≠ nextSc.toNat := Nat.ne_of_lt hdl
      dsimp only [sameScopeSpineSum0]
      rw [ite_eq_right hne1, ite_eq_right hne0, Nat.zero_add, Nat.zero_add]
      have hv1 := hst1_step v hv
      split at hv1
      · rename_i heq
        rw [hv1.1, ite_eq_left heq, hnd_eq]
        dsimp only [spineUses0, nodeArgsUses0]; rw [Nat.add_assoc]
      · rename_i hne; rw [ite_eq_right hne, Nat.zero_add, hv1.1])
    (by rw [hout]; simp only [List.map_cons]; rw [hnd_eq]
        dsimp only [workArgCount0, argCount0]
        rw [← Nat.add_assoc, Nat.add_comm (argCount0 e), Nat.add_assoc 1]
        exact Nat.add_le_add_right (Nat.le_add_left _ 1) _)
    ih_r

private theorem preRunAux0_step_group {ctx : LegalCtx0} {N : Nat} {fuel nextSc : UInt32}
    {st : PreSt0} {cur : PreItem0} {rest : List PreItem0}
    {vT : List Ty0} {lT : List (List Ty0)} {bodies : List (List Ty0 × TFlat0)} {k : TFlat0}
    (ih : ∀ M < N, ∀ (f ns : UInt32) (s : PreSt0) (w : List PreItem0),
      workNodeCount0 (w.map PreItem0.node) = M → M ≤ f.toNat → PreWorkInv0 ctx ns s w →
      PreRunPost0 M f ns s w)
    (hinv : PreWorkInv0 ctx nextSc st (cur :: rest))
    (hle : N ≤ fuel.toNat) (hfne : fuel ≠ 0)
    (hN1 : (fuel - 1).toNat = fuel.toNat - 1)
    (hvlen : cur.venv.length = vT.length)
    (hvlt : ∀ v ∈ cur.venv, v.toNat < st.nextVid.toNat)
    (hwf : WfNode0 ctx vT lT cur.node) (hfit : cur.node.sigLensFitU32 = true)
    (hnb : cur.node.noNegBool = true)
    (hcnt : workNodeCount0
      ((preStepPush0 cur (preNoteNode0 cur.scope cur.venv cur.node st) nextSc rest).work.map
        PreItem0.node) + 1 = N)
    (hrest_nodup : (rest.map PreItem0.scope).Nodup)
    (hrest_lt : ∀ p ∈ rest, p.scope.toNat < nextSc.toNat)
    (hnd_eq : cur.node = .group bodies k) :
    PreRunPost0 N fuel nextSc st (cur :: rest) := by
  let st1 := preNoteNode0 cur.scope cur.venv cur.node st
  let out := preStepPush0 cur st1 nextSc rest
  rw [hnd_eq] at hwf hfit hnb
  obtain ⟨hwfk, hfitk, hnbk, hblocks⟩ := wfNode0_group_inv hwf hfit hnb
  have hfit_bs : blocksSigLensFitU32 bodies = true := by
    dsimp only [TFlat0.sigLensFitU32] at hfit; exact (Bool.and_eq_true _ _ |>.mp hfit).1
  have hau_z : ∀ vid, nodeArgsUses0 vid cur.venv cur.node = 0 := fun vid => by rw [hnd_eq]; rfl
  have hsp_z : ∀ vid nv, spineUses0 vid cur.venv nv cur.node = 0 :=
    fun vid nv => by rw [hnd_eq]; rfl
  have hst1_eq : st1 = st := by dsimp only [st1]; rw [hnd_eq]; rfl
  have hsc_bnd : nextSc.toNat + 2 * bodies.length + 2 < 2 ^ 31 :=
    sc_grp_ub5 (by
      have hb := hinv.nextSc_bound.1; rw [List.map_cons, List.length_cons, hnd_eq] at hb
      exact hb)
      (blocksNodeCount0_ge_len bodies) (nodeCount0_pos k) (workPreNodeCount0_ge_len rest)
  have hnv_b : st.nextVid.toNat + blocksParamLen0 bodies < 2 ^ 31 := by
    have hb := hinv.nextVid_bound; rw [List.map_cons, hnd_eq] at hb
    dsimp only [workBinderCount0, binderCount0] at hb
    exact add_lt_of_add_le_lt5 (Nat.le_trans (blocksParamLen0_le_binderCount0 bodies)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hb
  have hsc_bl32 : nextSc.toNat + bodies.length < 2 ^ 32 :=
    lt32_of_lt31_5 (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (by omega) _)
      (Nat.le_add_right _ 2)) hsc_bnd)
  have hpg := prePushGroup0_spec cur.venv bodies st nextSc [] hfit_bs
    (lt32_of_lt31_5 hnv_b) hsc_bl32 hinv.defScope_sz hinv.uses_sz hinv.escaped_sz
  dsimp only at hpg
  let res := prePushGroup0 bodies cur.venv (PreOut0.mk st nextSc [])
  have hout : out = PreOut0.mk res.st (res.nextScope + 1)
      (PreItem0.mk k cur.venv res.nextScope ::
        (preBlockItems0 cur.venv st.nextVid nextSc bodies ++ rest)) := by
    dsimp only [out, preStepPush0]; rw [hnd_eq]; dsimp only [isTerm0, preStepGroup0]
    rw [hst1_eq, preEnqueueGroup0_eq]
    change PreOut0.mk res.st (res.nextScope + 1)
      (PreItem0.mk k cur.venv res.nextScope :: (res.work.reverse ++ rest)) = _
    rw [hpg.1, List.append_nil, List.reverse_reverse]
  have hsc_res : res.nextScope.toNat = nextSc.toNat + bodies.length := hpg.2.1
  have hsc_out : (res.nextScope + 1).toNat = nextSc.toNat + bodies.length + 1 := by
    rw [u32_add1_toNat (lt32_of_lt31_5 (hsc_res.symm ▸ Nat.lt_of_le_of_lt
      (by omega : nextSc.toNat + bodies.length + 1 ≤ nextSc.toNat + 2 * bodies.length + 2)
      hsc_bnd)), hsc_res]
  have hcnt_bs := preBlockItems0_counts cur.venv st.nextVid nextSc bodies
  have hbi := preBlockItems0_ok (lT' := legalAddSigs0 bodies lT)
    (nv := st.nextVid) (sc := nextSc) (maxVid := res.st.nextVid.toNat) hvlen hvlt
    (hpg.2.2.1 ▸ Nat.le_refl _) (hpg.2.2.1 ▸ lt32_of_lt31_5 hnv_b) hsc_bl32 hblocks
  have hnd_sc :
      (res.nextScope ::
        ((preBlockItems0 cur.venv st.nextVid nextSc bodies).map PreItem0.scope ++
          rest.map PreItem0.scope)).Nodup := by
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_append.mpr ⟨hbi.2.2, hrest_nodup, ?_⟩⟩
    · rcases List.mem_append.mp hm with hm1 | hm2
      · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm1
        exact Nat.lt_irrefl _ (hsc_res ▸ hpe ▸ (hbi.1 p hp).1)
      · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm2
        exact Nat.not_lt.mpr (Nat.le_add_right _ _) (hsc_res ▸ hpe ▸ hrest_lt p hp)
    · intro s hs1 s' hs2 he
      subst he
      obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp hs1
      obtain ⟨p2, hp2, he2⟩ := List.mem_map.mp hs2
      exact Nat.not_lt.mpr (hbi.2.1 p1 hp1) (he2 ▸ hrest_lt p2 hp2)
  have huses_b : ∀ v < res.st.nextVid.toNat,
      res.st.uses.getD v 0 +
        workArgCount0
          ((PreItem0.mk k cur.venv res.nextScope ::
            (preBlockItems0 cur.venv st.nextVid nextSc bodies ++ rest)).map
              PreItem0.node) < 2 ^ 31 := by
    intro v hv
    rw [hpg.2.2.2.2.2.2.2.2.1 v, List.map_cons, List.map_append]
    dsimp only [workArgCount0]
    rw [workArgCount0_append, hcnt_bs.2.2.2]
    by_cases hv0 : v < st.nextVid.toNat
    · rw [ite_eq_left hv0]
      have hb := hinv.uses_bound v hv0
      rw [List.map_cons, hnd_eq] at hb; dsimp only [workArgCount0, argCount0] at hb
      rw [show argCount0 k + (blocksArgCount0 bodies + workArgCount0 (rest.map PreItem0.node)) =
        blocksArgCount0 bodies + argCount0 k + workArgCount0 (rest.map PreItem0.node) by ac_rfl]
      exact hb
    · rw [ite_eq_right hv0, Nat.zero_add]
      have hb := hinv.argCount_bound
      rw [List.map_cons, hnd_eq] at hb; dsimp only [workArgCount0, argCount0] at hb
      rw [← Nat.add_assoc, Nat.add_comm (argCount0 k)]; exact hb
  have hinv' : PreWorkInv0 ctx out.nextScope out.st out.work := by
    rw [hout]; dsimp only
    refine ⟨hpg.2.2.2.1, hpg.2.2.2.2.1, hpg.2.2.2.2.2.1,
      fun v hv => by
        rw [hsc_out]
        by_cases hv0 : v < st.nextVid.toNat
        · rw [hpg.2.2.2.2.2.2.1 v hv0]
          exact Nat.lt_of_lt_of_le (hinv.defScope_lt v hv0)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
        · exact Nat.lt_succ_of_lt (hpg.2.2.2.2.2.2.2.1 v (Nat.le_of_not_lt hv0) hv).2,
      fun v hv => by
        rw [hpg.2.2.2.2.2.2.2.2.2 v]; split
        · rename_i hv0; exact hinv.escaped_bit v hv0
        · exact Or.inl rfl,
      by simpa only [List.map_cons, List.map_append] using hnd_sc,
      fun p hp => by
        rw [hsc_out]
        rcases List.mem_cons.mp hp with rfl | hp1
        · dsimp only; rw [hsc_res]; exact Nat.lt_succ_self _
        · rcases List.mem_append.mp hp1 with hp2 | hp3
          · exact Nat.lt_succ_of_lt (hbi.1 p hp2).1
          · exact Nat.lt_of_lt_of_le (hrest_lt p hp3)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)),
      fun p hp => by
        rw [hpg.2.2.1]
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨vT, legalAddSigs0 bodies lT, hvlen,
            fun v hm => Nat.lt_of_lt_of_le (hvlt v hm) (Nat.le_add_right _ _),
            hwfk, hfitk, hnbk⟩
        · rcases List.mem_append.mp hp1 with hp2 | hp3
          · rw [← hpg.2.2.1]; exact (hbi.1 p hp2).2
          · obtain ⟨vT', lT', hvl', hvlt', hwf', hfit', hnb'⟩ :=
              hinv.items_ok p (List.mem_cons_of_mem _ hp3)
            exact ⟨vT', lT', hvl',
              fun v hm => Nat.lt_of_lt_of_le (hvlt' v hm) (Nat.le_add_right _ _),
              hwf', hfit', hnb'⟩,
      (by
        rw [hpg.2.2.1, List.map_cons, List.map_append]; dsimp only [workBinderCount0]
        rw [workBinderCount0_append]
        have hb := hinv.nextVid_bound; rw [List.map_cons, hnd_eq] at hb
        exact bc_grp_inv5 hcnt_bs.2.2.1 hb),
      ⟨(by
        rw [hsc_out, List.map_cons, List.map_append, List.length_cons, List.length_append,
          hcnt_bs.1]
        dsimp only [workNodeCount0]; rw [workNodeCount0_append, hcnt_bs.2.1]
        have hb := hinv.nextSc_bound.1; rw [List.map_cons, List.length_cons, hnd_eq] at hb
        exact sc_grp_inv5 hb),
       (by
        rw [List.map_cons, List.map_append]; dsimp only [workNodeCount0]
        rw [workNodeCount0_append, hcnt_bs.2.1]
        have hb := hinv.nextSc_bound.2; rw [List.map_cons, hnd_eq] at hb
        dsimp only [workNodeCount0, nodeCount0] at hb
        have hle1 : nodeCount0 k +
            (blocksNodeCount0 bodies + workNodeCount0 (rest.map PreItem0.node)) ≤
            1 + blocksNodeCount0 bodies + nodeCount0 k +
              workNodeCount0 (rest.map PreItem0.node) := by
          rw [← Nat.add_assoc, Nat.add_comm (nodeCount0 k), Nat.add_assoc 1]
          exact Nat.add_le_add_right (Nat.le_add_left _ 1) _
        exact Nat.lt_of_le_of_lt hle1 hb)⟩,
      (by
        rw [List.map_cons, List.map_append]; dsimp only [workArgCount0]
        rw [workArgCount0_append, hcnt_bs.2.2.2]
        have hb := hinv.argCount_bound; rw [List.map_cons, hnd_eq] at hb
        dsimp only [workArgCount0, argCount0] at hb
        rw [← Nat.add_assoc, Nat.add_comm (argCount0 k)]; exact hb),
      by rw [List.map_cons]; exact huses_b⟩
  have ih_r := ih _ (lt_of_add1_eq5 hcnt) (fuel - 1) out.nextScope out.st out.work rfl
    (hN1 ▸ le_sub1_of_add1_le5 hcnt hle) hinv'
  exact preRunAux0_finish_step (st1 := st1) (out := out) hfne rfl rfl hcnt
    (fun v _ h => by rw [hst1_eq]; exact h)
    (fun v _ => by rw [hst1_eq]; exact Nat.le_add_right _ _)
    (fun v hv => by rw [hout]; exact hpg.2.2.2.2.2.2.1 v hv)
    (fun v hv h => by
      rw [hout]; dsimp only; rw [hpg.2.2.2.2.2.2.2.2.2 v, ite_eq_left hv]; exact hst1_eq ▸ h)
    (fun v _ => by rw [hout, hst1_eq]; exact hpg.2.2.2.2.2.2.2.2.1 v)
    (by rw [hout]; dsimp only; rw [hpg.2.2.1, List.map_cons, List.map_append]
        dsimp only [workBinderCount0]; rw [workBinderCount0_append, List.map_cons, hnd_eq]
        exact bc_grp_fin5 hcnt_bs.2.2.1)
    (by rw [hout]; dsimp only; rw [hpg.2.2.1]; exact Nat.le_add_right _ _)
    (by rw [hout]; dsimp only; rw [hsc_out]
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
    (by rw [hout]; dsimp only
        rw [hsc_out, List.length_cons, List.length_cons, List.length_append, hcnt_bs.1]
        exact sc_grp_ub_fin5 nextSc.toNat bodies.length rest.length)
    (fun v _ => by
      rw [hout]; dsimp only; rw [hau_z, Nat.zero_add, List.map_cons, List.map_append]
      dsimp only [workArgCount0]; rw [workArgCount0_append, hcnt_bs.2.2.2, List.map_cons, hnd_eq]
      dsimp only [workArgCount0, argCount0]; exact Nat.le_of_eq (by ac_rfl))
    (fun v hv => by
      rw [hout]; dsimp only; rw [hst1_eq]
      have hdl := hinv.defScope_lt v hv
      have hne_res : st.defScope.getD v 0 ≠ res.nextScope.toNat :=
        Nat.ne_of_lt (hsc_res.symm ▸ Nat.lt_of_lt_of_le hdl (Nat.le_add_right _ _))
      have hno_bs : ∀ p ∈ preBlockItems0 cur.venv st.nextVid nextSc bodies,
          p.scope.toNat ≠ st.defScope.getD v 0 := fun p hp he =>
        Nat.not_lt.mpr (he ▸ hbi.2.1 p hp) hdl
      have hzero_bs := sameScopeSpineSum0_eq_zero (vid := UInt32.ofNat v)
        (ds := st.defScope.getD v 0) (nxt := res.st.nextVid) hno_bs
      have hnv_le' : st.nextVid.toNat ≤ res.st.nextVid.toNat :=
        hpg.2.2.1 ▸ Nat.le_add_right _ _
      have hlt32 : (UInt32.ofNat v).toNat < st.nextVid.toNat := by
        rw [u32_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt _))]; exact hv
      have hrest_eq := sameScopeSpineSum0_congr_nv (vid := UInt32.ofNat v)
        (ds := st.defScope.getD v 0) (work := rest) hlt32 hnv_le'
        (by rw [hpg.2.2.1]
            have hb := hinv.nextVid_bound; rw [List.map_cons, hnd_eq] at hb
            dsimp only [workBinderCount0, binderCount0] at hb
            rw [← Nat.add_assoc] at hb
            exact lt32_of_lt31_5 (Nat.lt_of_le_of_lt
              (Nat.add_le_add_right (Nat.add_le_add_left
                (Nat.le_trans (blocksParamLen0_le_binderCount0 bodies)
                  (Nat.le_add_right _ _)) _) _) hb))
      dsimp only [sameScopeSpineSum0]
      rw [ite_eq_right hne_res, Nat.zero_add, hsp_z, sameScopeSpineSum0_append, hzero_bs,
        Nat.zero_add, hrest_eq]
      split <;> simp)
    (by rw [hout]; dsimp only; rw [List.map_cons, List.map_append]; dsimp only [workArgCount0]
        rw [workArgCount0_append, hcnt_bs.2.2.2, List.map_cons, hnd_eq]
        dsimp only [workArgCount0, argCount0]; exact Nat.le_of_eq (by ac_rfl)) ih_r

private theorem preRunAux0_step_lin {ctx : LegalCtx0} {N : Nat} {fuel nextSc : UInt32}
    {st : PreSt0} {cur : PreItem0} {rest : List PreItem0}
    {vT : List Ty0} {lT : List (List Ty0)}
    (ih : ∀ M < N, ∀ (f ns : UInt32) (s : PreSt0) (w : List PreItem0),
      workNodeCount0 (w.map PreItem0.node) = M → M ≤ f.toNat → PreWorkInv0 ctx ns s w →
      PreRunPost0 M f ns s w)
    (hinv : PreWorkInv0 ctx nextSc st (cur :: rest))
    (hle : N ≤ fuel.toNat) (hfne : fuel ≠ 0)
    (hN1 : (fuel - 1).toNat = fuel.toNat - 1)
    (hvlen : cur.venv.length = vT.length)
    (hvlt : ∀ v ∈ cur.venv, v.toNat < st.nextVid.toNat)
    (hwf : WfNode0 ctx vT lT cur.node) (hfit : cur.node.sigLensFitU32 = true)
    (hnb : cur.node.noNegBool = true)
    (hnp : PreNotePost5 cur st)
    (hcnt : workNodeCount0
      ((preStepPush0 cur (preNoteNode0 cur.scope cur.venv cur.node st) nextSc rest).work.map
        PreItem0.node) + 1 = N)
    (hrest_scopes : ∀ p ∈ rest, p.scope ≠ cur.scope)
    (hrest_nodup : (rest.map PreItem0.scope).Nodup)
    (hrest_lt : ∀ p ∈ rest, p.scope.toNat < nextSc.toNat)
    (hsc_cur_lt : cur.scope.toNat < nextSc.toNat)
    (hlin : isTerm0 cur.node = false)
    (hnj : ∀ c t e, cur.node ≠ .jnz c t e)
    (hng : ∀ bs' k', cur.node ≠ .group bs' k') :
    PreRunPost0 N fuel nextSc st (cur :: rest) := by
  let st1 := preNoteNode0 cur.scope cur.venv cur.node st
  let out := preStepPush0 cur st1 nextSc rest
  have ⟨hst1_nv, hst1_ds, hst1_usz, hst1_esz, hst1_eb, hst1_step⟩ := hnp
  obtain ⟨hcnt_lt, hvlen_l, hwfl, hfitl, hnbl, hbc_l, hac_l, hnc_l, _⟩ :=
    wfNode0_lin_inv hwf hfit hnb hlin hnj hng
  have hout : out =
      PreOut0.mk (preBindLoop0 (linCnt0 cur.node) cur.scope cur.venv st1).2 nextSc
        (PreItem0.mk (linK0 cur.node)
          (preBindLoop0 (linCnt0 cur.node) cur.scope cur.venv st1).1 cur.scope :: rest) := by
    dsimp only [out, preStepPush0]; rw [ite_eq_right (Bool.eq_false_iff.mp hlin)]
    rcases cur with ⟨nd, venv, sc⟩
    cases hnd : nd with
    | jnz c t e => exact absurd hnd (hnj c t e)
    | group bs k => exact absurd hnd (hng bs k)
    | _ => rfl
  have hnv_b : st1.nextVid.toNat + (linCnt0 cur.node).toNat < 2 ^ 32 := by
    rw [hst1_nv]; have hb := hinv.nextVid_bound; rw [List.map_cons] at hb
    dsimp only [workBinderCount0] at hb
    exact lt32_of_lt31_5 (add_lt_of_add_le_lt5 (Nat.le_trans (hbc_l ▸ Nat.le_add_left _ _)
      (Nat.le_add_right _ _)) hb)
  have hbind := preBindLoop0_spec (linCnt0 cur.node).toNat (linCnt0 cur.node) cur.scope
    cur.venv st1 rfl hnv_b (hst1_nv ▸ hst1_ds.symm ▸ hinv.defScope_sz)
    (hst1_nv ▸ hst1_usz) (hst1_nv ▸ hst1_esz)
  dsimp only at hbind
  have hnd_sc : (cur.scope :: rest.map PreItem0.scope).Nodup :=
    List.nodup_cons.mpr ⟨fun hm => by
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm; exact hrest_scopes p hp hpe, hrest_nodup⟩
  have hvlt_l : ∀ v ∈ pushFreshVids0 (linCnt0 cur.node).toNat st1.nextVid cur.venv,
      v.toNat < st1.nextVid.toNat + (linCnt0 cur.node).toNat := by
    intro v hm
    rcases (mem_pushFreshVids0 (linCnt0 cur.node).toNat st1.nextVid cur.venv v).mp hm
      with h0 | ⟨j, hj, rfl⟩
    · rw [hst1_nv]; exact Nat.lt_of_lt_of_le (hvlt v h0) (Nat.le_add_right _ _)
    · have hltj : st1.nextVid.toNat + j < st1.nextVid.toNat + (linCnt0 cur.node).toNat :=
        Nat.add_lt_add_left hj _
      rw [u32_add_ofNat_toNat5 (Nat.lt_trans hltj hnv_b)]; exact hltj
  have huses_b : ∀ v <
      (preBindLoop0 (linCnt0 cur.node) cur.scope cur.venv st1).2.nextVid.toNat,
      (preBindLoop0 (linCnt0 cur.node) cur.scope cur.venv st1).2.uses.getD v 0 +
        (argCount0 (linK0 cur.node) + workArgCount0 (rest.map PreItem0.node)) < 2 ^ 31 := by
    intro v hv
    rw [hbind.2.2.2.2.2.2.1 v, hst1_nv]
    by_cases hv0 : v < st.nextVid.toNat
    · rw [ite_eq_left hv0]
      have hb := hinv.uses_bound v hv0; rw [List.map_cons] at hb
      dsimp only [workArgCount0] at hb
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (preNotePost5_use_le hnp hv0) _)
        (ac_lin_inv5 (nodeArgsUses0_add_linK0_le (UInt32.ofNat v) cur.venv hlin hnj hng) hb)
    · rw [ite_eq_right hv0, Nat.zero_add]
      have hb := hinv.argCount_bound; rw [List.map_cons] at hb
      dsimp only [workArgCount0] at hb
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hac_l _) hb
  have hinv' : PreWorkInv0 ctx out.nextScope out.st out.work := by
    rw [hout]
    refine ⟨hbind.2.2.1.trans hbind.2.1.symm, hbind.2.2.2.1.trans hbind.2.1.symm,
      hbind.2.2.2.2.1.trans hbind.2.1.symm,
      fun v hv => by
        rw [hbind.2.1] at hv
        rw [hbind.2.2.2.2.2.1 v]; split
        · rename_i hv0; rw [hst1_ds]; exact hinv.defScope_lt v (hst1_nv ▸ hv0)
        · exact hsc_cur_lt,
      fun v hv => by
        rw [hbind.2.1] at hv
        rw [hbind.2.2.2.2.2.2.2 v]; split
        · rename_i hv0; exact hst1_eb v (hst1_nv ▸ hv0)
        · exact Or.inl rfl,
      by simpa only [List.map_cons] using hnd_sc,
      fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp1; exact hsc_cur_lt; exact hrest_lt p hp1,
      fun p hp => by
        rw [hbind.2.1]
        rcases List.mem_cons.mp hp with rfl | hp1
        · rw [hbind.1]
          exact ⟨legalNextVenv0 cur.node vT, lT,
            (pushFreshVids0_length _ _ _).trans (hvlen ▸ hvlen_l.symm), hvlt_l,
            hwfl, hfitl, hnbl⟩
        · obtain ⟨vT', lT', hvl', hvlt', hwf', hfit', hnb'⟩ :=
            hinv.items_ok p (List.mem_cons_of_mem _ hp1)
          exact ⟨vT', lT', hvl',
            fun v hm => hst1_nv.symm ▸ Nat.lt_of_lt_of_le (hvlt' v hm) (Nat.le_add_right _ _),
            hwf', hfit', hnb'⟩,
      (by
        rw [hbind.2.1, hst1_nv]; have hb := hinv.nextVid_bound
        rw [List.map_cons] at hb ⊢; dsimp only [workBinderCount0] at hb ⊢
        exact bc_lin_inv5 (Nat.add_comm _ _ ▸ hbc_l) hb),
      ⟨(by
        have hb := hinv.nextSc_bound.1; rw [List.map_cons, List.length_cons] at hb ⊢
        dsimp only [workNodeCount0] at hb ⊢
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 2
          (Nat.add_le_add_right (hnc_l ▸ Nat.le_add_right _ 1) _)) _) hb),
       (by
        have hb := hinv.nextSc_bound.2; rw [List.map_cons] at hb ⊢
        dsimp only [workNodeCount0] at hb ⊢
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (hnc_l ▸ Nat.le_add_right _ 1) _) hb)⟩,
      (by
        have hb := hinv.argCount_bound; rw [List.map_cons] at hb ⊢
        dsimp only [workArgCount0] at hb ⊢
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hac_l _) hb),
      by rw [List.map_cons]; dsimp only [workArgCount0]; exact huses_b⟩
  have ih_r := ih _ (lt_of_add1_eq5 hcnt) (fuel - 1) out.nextScope out.st out.work rfl
    (hN1 ▸ le_sub1_of_add1_le5 hcnt hle) hinv'
  exact preRunAux0_finish_step (st1 := st1) (out := out) hfne rfl rfl hcnt
    (fun v hv he => preNotePost5_esc_mono hnp hv he)
    (fun v hv => preNotePost5_use_le hnp hv)
    (fun v hv => by rw [hout, hbind.2.2.2.2.2.1 v, ite_eq_left (hst1_nv.symm ▸ hv), hst1_ds])
    (fun v hv h => by rw [hout, hbind.2.2.2.2.2.2.2 v, ite_eq_left (hst1_nv.symm ▸ hv)]; exact h)
    (fun v _ => by rw [hout, hbind.2.2.2.2.2.2.1 v, hst1_nv])
    (by rw [hout, hbind.2.1, hst1_nv]; simp only [List.map_cons]
        dsimp only [workBinderCount0]; exact bc_lin_fin5 (Nat.add_comm _ _ ▸ hbc_l))
    (by rw [hout, hbind.2.1, hst1_nv]; exact Nat.le_add_right _ _)
    (by rw [hout]; exact Nat.le_refl _)
    (by
      rw [hout]; exact Nat.le_trans (Nat.le_add_right _ 2)
        (by rw [Nat.add_right_comm]; exact Nat.le_refl _))
    (fun v _ => by
      rw [hout]; simp only [List.map_cons]; dsimp only [workArgCount0]
      rw [← Nat.add_assoc]
      exact Nat.add_le_add_right
        (nodeArgsUses0_add_linK0_le (UInt32.ofNat v) cur.venv hlin hnj hng) _)
    (fun v hv => by
      rw [hout]; dsimp only
      have hnv_b2 :
          (preBindLoop0 (linCnt0 cur.node) cur.scope cur.venv st1).2.nextVid.toNat =
          st.nextVid.toNat + (linCnt0 cur.node).toNat := by rw [hbind.2.1, hst1_nv]
      have hnv_lt32 : (UInt32.ofNat v).toNat < st.nextVid.toNat := by
        rw [u32_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt _))]; exact hv
      have hnv_out_eq :
          (preBindLoop0 (linCnt0 cur.node) cur.scope cur.venv st1).2.nextVid =
          st.nextVid + UInt32.ofNat (linCnt0 cur.node).toNat :=
        u32_eq_add_of_toNat hnv_b2 (hst1_nv ▸ hnv_b)
      have hrest_eq : sameScopeSpineSum0 (UInt32.ofNat v) (st.defScope.getD v 0)
          (preBindLoop0 (linCnt0 cur.node) cur.scope cur.venv st1).2.nextVid rest =
          sameScopeSpineSum0 (UInt32.ofNat v) (st.defScope.getD v 0) st.nextVid rest :=
        sameScopeSpineSum0_congr_nv hnv_lt32 (hnv_b2 ▸ Nat.le_add_right _ _) (by
          rw [hnv_b2]; have hb := hinv.nextVid_bound; rw [List.map_cons] at hb
          dsimp only [workBinderCount0] at hb
          exact lt32_of_lt31_5 (Nat.lt_of_le_of_lt (Nat.add_le_add_right
            (Nat.add_le_add_left (hbc_l ▸ Nat.le_add_left _ _) _) _) (Nat.add_assoc _ _ _ ▸ hb)))
      dsimp only [sameScopeSpineSum0]
      rw [hrest_eq, hbind.1, hst1_nv]
      have hsp_expand : spineUses0 (UInt32.ofNat v) cur.venv st.nextVid cur.node =
          nodeArgsUses0 (UInt32.ofNat v) cur.venv cur.node +
            spineUses0 (UInt32.ofNat v)
              (pushFreshVids0 (linCnt0 cur.node).toNat st.nextVid cur.venv)
              (preBindLoop0 (linCnt0 cur.node) cur.scope cur.venv st1).2.nextVid
              (linK0 cur.node) :=
        hnv_out_eq ▸ spineUses0_lin (UInt32.ofNat v) cur.venv st.nextVid hlin hnj hng hfit
      have hv1 := hst1_step v hv
      split at hv1
      · rename_i heq; rw [hv1.1, hsp_expand]; simp only [heq, ↓reduceIte, Nat.add_assoc]
      · rename_i hne; simp only [hne, ↓reduceIte, Nat.zero_add]; rw [hv1.1])
    (by rw [hout]; simp only [List.map_cons]; exact Nat.add_le_add_right hac_l _) ih_r

theorem preRunAux0_inv (ctx : LegalCtx0) :
    ∀ (N : Nat) (fuel nextSc : UInt32) (st : PreSt0) (work : List PreItem0),
      workNodeCount0 (work.map PreItem0.node) = N →
      N ≤ fuel.toNat →
      PreWorkInv0 ctx nextSc st work →
      let r := preRunAux0 fuel nextSc st work
      r.2.nextVid.toNat = st.nextVid.toNat + workBinderCount0 (work.map PreItem0.node) ∧
      r.2.defScope.size = r.2.nextVid.toNat ∧
      r.2.uses.size = r.2.nextVid.toNat ∧
      r.2.escaped.size = r.2.nextVid.toNat ∧
      nextSc.toNat ≤ r.1.toNat ∧ r.1.toNat + 2 * work.length ≤ nextSc.toNat + 2 * N ∧
      (∀ v < st.nextVid.toNat, r.2.defScope.getD v 0 = st.defScope.getD v 0) ∧
      (∀ v < r.2.nextVid.toNat, r.2.defScope.getD v 0 < r.1.toNat) ∧
      (∀ v < st.nextVid.toNat, st.escaped.getD v 0 = 1 → r.2.escaped.getD v 0 = 1) ∧
      (∀ v < r.2.nextVid.toNat, r.2.escaped.getD v 0 = 0 ∨ r.2.escaped.getD v 0 = 1) ∧
      (∀ v < r.2.nextVid.toNat,
        r.2.uses.getD v 0 ≤ (if v < st.nextVid.toNat then st.uses.getD v 0 else 0) +
          workArgCount0 (work.map PreItem0.node)) ∧
      (∀ v < st.nextVid.toNat,
        r.2.uses.getD v 0 = st.uses.getD v 0 +
          sameScopeSpineSum0 (UInt32.ofNat v) (st.defScope.getD v 0) st.nextVid work) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro fuel nextSc st work hN hle hinv
    cases work with
    | nil =>
      subst hN
      rw [List.map_nil] at hle ⊢
      dsimp only [workNodeCount0, workBinderCount0, workArgCount0] at hle ⊢
      simp only [Nat.add_zero, Nat.mul_zero] at *
      rw [preRunAux0_nil fuel nextSc st]
      refine ⟨rfl, hinv.defScope_sz, hinv.uses_sz, hinv.escaped_sz, Nat.le_refl _,
        Nat.le_refl _, (fun _ _ => rfl), hinv.defScope_lt, (fun _ _ h => h),
        hinv.escaped_bit, (fun v hv => by rw [ite_eq_left hv]; exact Nat.le_refl _),
        (fun v _ => by dsimp only [sameScopeSpineSum0]; exact (Nat.add_zero _).symm)⟩
    | cons cur rest =>
      have hpos : 0 < N := hN ▸ Nat.lt_of_lt_of_le (nodeCount0_pos cur.node) (Nat.le_add_right _ _)
      have hfuel_pos : 0 < fuel.toNat := Nat.lt_of_lt_of_le hpos hle
      have hfne : fuel ≠ 0 := fun h => Nat.ne_of_gt hfuel_pos (by rw [h]; rfl)
      have hN1 : (fuel - 1).toNat = fuel.toNat - 1 := u32_sub1_toNat hfuel_pos
      obtain ⟨vT, lT, hvlen, hvlt, hwf, hfit, hnb⟩ := hinv.items_ok cur List.mem_cons_self
      have hnd_vars : nodeArgsInVenv0 cur.venv.length cur.node :=
        hvlen ▸ wfNode0_nodeArgsInVenv0 hwf
      have hmax_u : ∀ v < st.nextVid.toNat, st.uses.getD v 0 + argCount0 cur.node < 2 ^ 32 := by
        intro v hv; have hb := hinv.uses_bound v hv; rw [List.map_cons] at hb
        exact lt32_of_lt31_5 (Nat.lt_of_le_of_lt
          (Nat.add_le_add_left (Nat.le_add_right _ _) _) hb)
      have hds_lt : ∀ v < st.nextVid.toNat, st.defScope.getD v 0 < 2 ^ 32 := fun v hv =>
        Nat.lt_trans (hinv.defScope_lt v hv) (UInt32.toNat_lt nextSc)
      have hst1 := preNoteNode0_spec cur.scope cur.venv cur.node st hinv.defScope_sz
        hinv.uses_sz hinv.escaped_sz hvlt hnd_vars hmax_u hds_lt hinv.escaped_bit
      have hcnt : workNodeCount0
          ((preStepPush0 cur (preNoteNode0 cur.scope cur.venv cur.node st) nextSc rest).work.map
            PreItem0.node) + 1 = N := by
        rw [← hN]
        simpa only [List.map_cons] using
          preWorkNodeCount0_children cur (preNoteNode0 cur.scope cur.venv cur.node st) nextSc rest
      have hnd_sc := List.nodup_cons.mp (List.map_cons .. ▸ hinv.scopes_nodup)
      have hrest_scopes : ∀ p ∈ rest, p.scope ≠ cur.scope := fun p hp he =>
        hnd_sc.1 (List.mem_map.mpr ⟨p, hp, he⟩)
      have hrest_lt : ∀ p ∈ rest, p.scope.toNat < nextSc.toNat := fun p hp =>
        hinv.scopes_lt p (List.mem_cons_of_mem _ hp)
      have hsc_cur_lt : cur.scope.toNat < nextSc.toNat := hinv.scopes_lt cur List.mem_cons_self
      cases hnd_eq : cur.node with
      | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _ | hlt =>
        exact preRunAux0_step_term ih hinv hle hfne hN1 hst1 hcnt hnd_sc.2 hrest_lt
          (by rw [hnd_eq]; rfl)
      | jnz c t e =>
        exact preRunAux0_step_jnz ih hinv hle hfne hN1 hvlen hvlt hwf hfit hnb hst1 hcnt
          hnd_sc.2 hrest_lt hnd_eq
      | group bodies k =>
        exact preRunAux0_step_group ih hinv hle hfne hN1 hvlen hvlt hwf hfit hnb hcnt
          hnd_sc.2 hrest_lt hnd_eq
      | let1 op args k | let2Umulw64 a b k | load t addr k | store t val addr k
      | call fnSym as bs args k =>
        exact preRunAux0_step_lin ih hinv hle hfne hN1 hvlen hvlt hwf hfit hnb hst1 hcnt
          hrest_scopes hnd_sc.2 hrest_lt hsc_cur_lt (by rw [hnd_eq]; rfl)
          (fun _ _ _ h => by rw [hnd_eq] at h; cases h)
          (fun _ _ h => by rw [hnd_eq] at h; cases h)

theorem compileFnPre0_inv {ctx : LegalCtx0} {fn : TFlatFn0}
    (hwf : WfNode0 ctx (pushTys0 fn.as []) [] fn.body)
    (hg : fn.okGuardsFull = true) :
    let preRes := compileFnPre0 fn
    let preVenv := (preInit0 fn.as).1
    preVenv = pushFreshVids0 fn.as.length 0 [] ∧
    preRes.nextVid.toNat = fn.as.length + binderCount0 fn.body ∧
    preRes.nextVid.toNat < 2 ^ 31 ∧
    preRes.defScope.size = preRes.nextVid.toNat ∧
    preRes.uses.size = preRes.nextVid.toNat ∧
    preRes.escaped.size = preRes.nextVid.toNat ∧
    (∀ v < preRes.nextVid.toNat, preRes.escaped.getD v 0 = 0 ∨ preRes.escaped.getD v 0 = 1) ∧
    (∀ v < preRes.nextVid.toNat, preRes.uses.getD v 0 ≤ argCount0 fn.body) ∧
    argCount0 fn.body < 2 ^ 31 ∧
    (∀ v < fn.as.length, preRes.defScope.getD v 0 = 0 ∧
      preRes.uses.getD v 0 =
        spineUses0 (UInt32.ofNat v) preVenv (UInt32.ofNat fn.as.length) fn.body) := by
  have hnb := TFlatFn0.okGuardsFull_noNegBool hg
  have hfit := TFlatFn0.okGuardsFull_sigLensFitU32 hg
  have hbd := TFlatFn0.okGuardsFull_boundsFitU32 hg
  simp only [TFlatFn0.sigLensFitU32, listLenFitsU32, Bool.and_eq_true, decide_eq_true_eq] at hfit
  simp only [TFlatFn0.boundsFitU32, Bool.and_eq_true, decide_eq_true_eq] at hbd
  have hlen_as : (tyLenU0 fn.as 0).toNat = fn.as.length := tyLenU0_eq_of_lt hfit.1.1
  let cap := Nat.add 32 (tyLenU0 fn.as 0).toNat
  have hinit := preBindLoop0_spec fn.as.length (tyLenU0 fn.as 0) 0 []
    (PreSt0.mk 0 (Array.emptyWithCapacity cap) (Array.emptyWithCapacity cap)
      (Array.emptyWithCapacity cap))
    hlen_as (by rw [UInt32.toNat_zero, Nat.zero_add]; exact hfit.1.1)
    (by simp) (by simp) (by simp)
  have hinit_eq : preInit0 fn.as =
      preBindLoop0 (tyLenU0 fn.as 0) 0 []
        (PreSt0.mk 0 (Array.emptyWithCapacity cap) (Array.emptyWithCapacity cap)
          (Array.emptyWithCapacity cap)) := rfl
  rw [← hinit_eq] at hinit
  simp only [UInt32.toNat_zero, Nat.zero_add, Nat.not_lt_zero, ↓reduceIte] at hinit
  have hvlen_0 : (pushFreshVids0 fn.as.length 0 []).length = (pushTys0 fn.as []).length := by
    rw [pushFreshVids0_length, List.length_nil, pushTys0_eq_pushTypes, pushTypes_length,
      List.length_nil]
  have hvlt_0 : ∀ v ∈ (preInit0 fn.as).1, v.toNat < fn.as.length := by
    intro v hm; rw [hinit.1] at hm
    rcases (mem_pushFreshVids0 fn.as.length 0 [] v).mp hm with hf | ⟨k, hk, rfl⟩
    · nomatch hf
    · rw [UInt32.zero_add, u32_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk hfit.1.1)]; exact hk
  have hnv_lt31 : fn.as.length + binderCount0 fn.body < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hbd.1.1
  have hinv0 : PreWorkInv0 ctx 1 (preInit0 fn.as).2 [PreItem0.mk fn.body (preInit0 fn.as).1 0] := by
    refine ⟨hinit.2.2.1.trans hinit.2.1.symm, hinit.2.2.2.1.trans hinit.2.1.symm,
      hinit.2.2.2.2.1.trans hinit.2.1.symm,
      fun v hv => by
        rw [hinit.2.1] at hv; rw [hinit.2.2.2.2.2.1 v, ite_eq_left hv]; exact Nat.zero_lt_one,
      fun v _ => by rw [hinit.2.2.2.2.2.2.2 v]; exact Or.inl rfl,
      List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      fun p hp => by rcases List.mem_singleton.mp hp; exact Nat.zero_lt_one,
      fun p hp => by
        rcases List.mem_singleton.mp hp; rw [hinit.2.1]
        exact ⟨pushTys0 fn.as [], [], hinit.1 ▸ hvlen_0, hvlt_0, hwf, hfit.2, hnb⟩,
      by rw [hinit.2.1, List.map_singleton]; dsimp only [workBinderCount0]
         rw [Nat.add_zero]; exact hnv_lt31,
      ⟨by rw [List.map_singleton, List.length_singleton]; dsimp only [workNodeCount0]
          rw [Nat.add_zero, UInt32.toNat_one]
          have h2 := hbd.1.2
          exact Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h2 (by decide)) 1) (by decide),
       by rw [List.map_singleton]; dsimp only [workNodeCount0]; rw [Nat.add_zero]; exact hbd.1.2⟩,
      by rw [List.map_singleton]; dsimp only [workArgCount0]; rw [Nat.add_zero]; exact hbd.2,
      fun v _ => by
        rw [hinit.2.2.2.2.2.2.1 v, List.map_singleton]; dsimp only [workArgCount0]
        rw [Nat.add_zero, Nat.zero_add]; exact hbd.2⟩
  have hrun := preRunAux0_inv ctx (nodeCount0 fn.body) 0x7fffffff 1 (preInit0 fn.as).2
    [PreItem0.mk fn.body (preInit0 fn.as).1 0]
    (by rw [List.map_singleton]; dsimp only [workNodeCount0]; exact Nat.add_zero _)
    (Nat.le_of_lt (Nat.lt_trans hbd.1.2 (by decide))) hinv0
  dsimp only [compileFnPre0]
  rw [← preRunAux0_snd_eq_preWorkLoop0]
  have hnv_init : (preInit0 fn.as).2.nextVid = UInt32.ofNat fn.as.length :=
    u32_ext_toNat (by rw [hinit.2.1, u32_toNat_ofNat, Nat.mod_eq_of_lt hfit.1.1])
  refine ⟨hinit.1,
    by rw [hrun.1, hinit.2.1, List.map_singleton]; dsimp only [workBinderCount0]; rw [Nat.add_zero],
    by rw [hrun.1, hinit.2.1, List.map_singleton]; dsimp only [workBinderCount0]
       rw [Nat.add_zero]; exact hnv_lt31,
    hrun.2.1, hrun.2.2.1, hrun.2.2.2.1, hrun.2.2.2.2.2.2.2.2.2.1,
    fun v hv => by
      have hu := hrun.2.2.2.2.2.2.2.2.2.2.1 v hv
      rw [List.map_singleton] at hu; dsimp only [workArgCount0] at hu; rw [Nat.add_zero] at hu
      by_cases hv0 : v < (preInit0 fn.as).2.nextVid.toNat
      · rw [ite_eq_left hv0, hinit.2.2.2.2.2.2.1 v, Nat.zero_add] at hu; exact hu
      · rw [ite_eq_right hv0, Nat.zero_add] at hu; exact hu,
    hbd.2,
    fun v hv => ?_⟩
  have hv_init : v < (preInit0 fn.as).2.nextVid.toNat := hinit.2.1.symm ▸ hv
  have hds0 : (preInit0 fn.as).2.defScope.getD v 0 = 0 := by
    rw [hinit.2.2.2.2.2.1 v, ite_eq_left hv]
  have hu0 : (preInit0 fn.as).2.uses.getD v 0 = 0 := hinit.2.2.2.2.2.2.1 v
  refine ⟨by rw [hrun.2.2.2.2.2.2.1 v hv_init, hds0], ?_⟩
  rw [hrun.2.2.2.2.2.2.2.2.2.2.2 v hv_init, hu0, hds0]
  dsimp only [sameScopeSpineSum0]
  simp only [UInt32.toNat_zero, ↓reduceIte, Nat.zero_add, Nat.add_zero, hnv_init]

/-! ## 2. Structural Label Uniqueness (`NoLab0`, `LabOk0`, `compileFn0_labOk0`) -/

/-- True iff `xs : List Dir0` emits no `.label` directives. -/
@[expose] def NoLab0 (xs : List Dir0) : Prop :=
  ∀ l, .label l ∉ xs

theorem noLab0_nil : NoLab0 [] := fun _ h => nomatch h

theorem noLab0_cons {d : Dir0} {xs : List Dir0} (hd : ∀ l, d ≠ .label l) (hxs : NoLab0 xs) :
    NoLab0 (d :: xs) := fun l hm =>
  (List.mem_cons.mp hm).elim (fun e => hd l e.symm) (hxs l)

theorem noLab0_reverse {xs : List Dir0} (h : NoLab0 xs) : NoLab0 xs.reverse := fun l hm =>
  h l (List.mem_reverse.mp hm)

/-- Equal labels of `xs` sit at equal indices, and every label in `xs` satisfies `S`. -/
@[expose] def LabOk0 (S : Label0 → Prop) (xs : List Dir0) : Prop :=
  (∀ (i j : Nat) l, xs[i]? = some (.label l) → xs[j]? = some (.label l) → i = j) ∧
  ∀ l, .label l ∈ xs → S l

theorem labOk0_clean {S : Label0 → Prop} {xs : List Dir0} (h : NoLab0 xs) : LabOk0 S xs :=
  ⟨fun _ _ l hi _ => absurd (List.mem_of_getElem? hi) (h l), fun l hl => absurd hl (h l)⟩

theorem labOk0_mono {S S' : Label0 → Prop} {xs : List Dir0} (h : LabOk0 S xs)
    (hs : ∀ l, S l → S' l) : LabOk0 S' xs := ⟨h.1, fun l hl => hs l (h.2 l hl)⟩

theorem labOk0_single {S : Label0 → Prop} (l : Label0) (hl : S l) : LabOk0 S [.label l] := by
  refine ⟨fun i j l' hi hj => ?_, fun l' hm => ?_⟩
  · cases i <;> cases j <;> simp_all
  · simp only [List.mem_singleton, Dir0.label.injEq] at hm; exact hm ▸ hl

theorem labOk0_append {S₁ S₂ S : Label0 → Prop} {xs ys : List Dir0}
    (hx : LabOk0 S₁ xs) (hy : LabOk0 S₂ ys)
    (hdisj : ∀ l, .label l ∈ xs → .label l ∈ ys → False)
    (hs : ∀ l, S₁ l ∨ S₂ l → S l) : LabOk0 S (xs ++ ys) := by
  refine ⟨fun i j l hi hj => ?_, fun l hm => hs l ((List.mem_append.mp hm).imp (hx.2 l) (hy.2 l))⟩
  rw [List.getElem?_append] at hi hj
  split at hi <;> split at hj
  · exact hx.1 i j l hi hj
  · exact absurd (List.mem_of_getElem? hj) (fun hm => hdisj l (List.mem_of_getElem? hi) hm)
  · exact absurd (List.mem_of_getElem? hi) (fun hm => hdisj l (List.mem_of_getElem? hj) hm)
  · have := hy.1 _ _ l hi hj; omega

theorem labOk0_prepend_noLab {S : Label0 → Prop} {a xs : List Dir0} (ha : NoLab0 a)
    (hx : LabOk0 S xs) : LabOk0 S (a ++ xs) :=
  labOk0_append (labOk0_clean ha) hx (fun l hm _ => ha l hm) (fun _ h => h.elim False.elim id)

theorem labOk0_cons_nonLab {S : Label0 → Prop} {d : Dir0} {xs : List Dir0}
    (hd : ∀ l, d ≠ .label l) (hx : LabOk0 S xs) : LabOk0 S (d :: xs) :=
  labOk0_prepend_noLab (noLab0_cons hd noLab0_nil) hx

theorem labOk0_cons_label {S : Label0 → Prop} {l : Label0} {xs : List Dir0}
    (hl : .label l ∉ xs) (hx : LabOk0 S xs) (hs : S l) : LabOk0 S (.label l :: xs) :=
  labOk0_append (labOk0_single l hs) hx
    (fun _ hm1 hm2 =>
      hl (by simp only [List.mem_singleton, Dir0.label.injEq] at hm1; exact hm1 ▸ hm2))
    (fun _ h => h.elim id id)

theorem labOk0_reverse {S : Label0 → Prop} {xs : List Dir0} (hx : LabOk0 S xs) :
    LabOk0 S xs.reverse := by
  induction xs with
  | nil => exact labOk0_clean noLab0_nil
  | cons d rest ih =>
    rw [List.reverse_cons]
    have hrest : LabOk0 S rest :=
      ⟨fun i j l hi hj => by
          have := hx.1 (i + 1) (j + 1) l (by simpa using hi) (by simpa using hj)
          omega,
        fun l hl => hx.2 l (List.mem_cons_of_mem _ hl)⟩
    have ih' := ih hrest
    by_cases hdl : ∃ l, d = .label l
    · obtain ⟨l, rfl⟩ := hdl
      have hnin : .label l ∉ rest := fun hm => by
        obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hm
        have hget : (.label l :: rest)[k + 1]? = some (.label l) := by
          simp only [List.getElem?_cons_succ]; rw [List.getElem?_eq_getElem hk, he]
        have := hx.1 0 (k + 1) l rfl hget
        omega
      refine labOk0_append ih' (labOk0_single l (hx.2 l List.mem_cons_self))
        (fun l' hm1 hm2 => ?_) (fun _ h => h.elim id id)
      simp only [List.mem_singleton, Dir0.label.injEq] at hm2
      exact hnin (hm2 ▸ List.mem_reverse.mp hm1)
    · have hdnl : NoLab0 [d] := fun l hm =>
        hdl ⟨l, (List.mem_singleton.mp hm).symm⟩
      exact labOk0_append ih' (labOk0_clean hdnl)
        (fun l _ hm2 => hdnl l hm2) (fun _ h => h.elim id False.elim)

private theorem two_mul_add_le5 {a b : Nat} : a + b ≤ a + 2 * b + 2 := by omega
private theorem add_add1_le_two_mul_add2_5 {a b : Nat} : a + b + 1 ≤ a + 2 * b + 2 := by omega
private theorem lab_step_le5 {r w w' l nl n m : Nat} (h1 : r + w ≤ l + m)
    (h2 : l + (w' + 1) ≤ nl + w + (n - m)) (h3 : m + 1 = n) : r + (w' + 1) ≤ nl + n := by omega
private theorem lab_jnz_lt5 {nl t e r len : Nat}
    (h : nl + (1 + t + e + r) < 2 ^ 31 + (len + 1)) (ht : 1 ≤ t) (he : 1 ≤ e) (hr : len ≤ r) :
    nl + 1 < 2 ^ 31 := by omega
private theorem lab_grp_lt5 {nl b k r len blen : Nat}
    (h : nl + (1 + b + k + r) < 2 ^ 31 + (len + 1)) (hb : blen ≤ b) (hk : 1 ≤ k) (hr : len ≤ r) :
    nl + blen < 2 ^ 31 := by omega
private theorem lab_term_inv5 {nl c r len : Nat} (h : nl + (c + r) < 2 ^ 31 + (len + 1))
    (hc : 1 ≤ c) : nl + r < 2 ^ 31 + len := by omega
private theorem lab_lin_inv5 {nl m n len : Nat}
    (h1 : m + 1 = n) (h2 : nl + n < 2 ^ 31 + (len + 1)) :
    nl + m < 2 ^ 31 + (len + 1) := by omega
private theorem lab_jnz_inv5 {nl t e r len : Nat}
    (h : nl + (1 + t + e + r) < 2 ^ 31 + (len + 1)) :
    nl + 1 + (e + (t + r)) < 2 ^ 31 + (len + 1 + 1) := by omega
private theorem lab_grp_inv5 {nl blen b k r len : Nat}
    (h : nl + (1 + b + k + r) < 2 ^ 31 + (len + 1)) :
    nl + blen + (k + b + r) < 2 ^ 31 + (blen + len + 1) := by omega

private theorem noLab0_pushDImm0 (t : UInt32) (rd : Reg64) (imm : UInt64) {acc : List Dir0}
    (h : NoLab0 acc) : NoLab0 (pushDImm0 t rd imm acc) := by
  dsimp only [pushDImm0]; repeat' split
  all_goals exact noLab0_cons (fun _ hc => by cases hc) h

private theorem noLab0_pushDUnary0 (t : UInt32) (w : Width) (rd rs : Reg64) {acc : List Dir0}
    (h : NoLab0 acc) : NoLab0 (pushDUnary0 t w rd rs acc) := by
  dsimp only [pushDUnary0]; repeat' split
  all_goals exact noLab0_cons (fun _ hc => by cases hc) h

private theorem noLab0_emitSpAdj0 (isSub : Bool) (bytes : UInt64) {acc : List Dir0}
    (h : NoLab0 acc) : NoLab0 (emitSpAdj0 isSub bytes acc) := by
  dsimp only [emitSpAdj0]; split
  · exact noLab0_pushDImm0 _ _ _ h
  · exact noLab0_pushDUnary0 _ _ _ _ (noLab0_pushDImm0 _ _ _ h)

private theorem patchDir0_mem_label {bytes : UInt64} {d : Dir0} {l : Label0}
    (hm : .label l ∈ patchDir0 bytes d) : d = .label l := by
  cases d
  case label l' =>
    dsimp only [patchDir0] at hm
    simp only [List.mem_singleton, Dir0.label.injEq] at hm; exact hm ▸ rfl
  case spAdd isSub imm =>
    cases isSub
    · by_cases h0 : imm = 0
      · subst h0
        dsimp only [patchDir0] at hm
        have hnl : NoLab0 (revDirAux0 (emitSpAdj0 false bytes []) []) := by
          rw [revDirAux0_eq, List.append_nil]
          exact noLab0_reverse (noLab0_emitSpAdj0 false bytes noLab0_nil)
        exact absurd hm (hnl l)
      · have hp : patchDir0 bytes (.spAdd false imm) = [.spAdd false imm] := by
          dsimp only [patchDir0]; split
          · rename_i h0'; exact absurd (Dir0.spAdd.inj h0').2 h0
          · rfl
        rw [hp] at hm; cases List.mem_singleton.mp hm
    · dsimp only [patchDir0] at hm; cases List.mem_singleton.mp hm
  all_goals (dsimp only [patchDir0] at hm; cases List.mem_singleton.mp hm)

theorem labOk0_patchEpilogues0 (bytes : UInt64) {S : Label0 → Prop} {xs : List Dir0}
    (hx : LabOk0 S xs) : LabOk0 S (patchEpilogues0 bytes xs []) := by
  rw [patchEpilogues0_eq]
  induction xs with
  | nil => exact labOk0_clean noLab0_nil
  | cons d rest ih =>
    rw [List.flatMap_cons]
    have hrest : LabOk0 S rest :=
      ⟨fun i j l hi hj => by
          have := hx.1 (i + 1) (j + 1) l (by simpa using hi) (by simpa using hj)
          omega,
        fun l hl => hx.2 l (List.mem_cons_of_mem _ hl)⟩
    have ih' := ih hrest
    by_cases hdl : ∃ l, d = .label l
    · obtain ⟨l, rfl⟩ := hdl
      dsimp only [patchDir0, List.singleton_append]
      have hnin : .label l ∉ rest := fun hm => by
        obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hm
        have hget : (.label l :: rest)[k + 1]? = some (.label l) := by
          simp only [List.getElem?_cons_succ]; rw [List.getElem?_eq_getElem hk, he]
        have := hx.1 0 (k + 1) l rfl hget
        omega
      refine labOk0_cons_label (fun hm => ?_) ih' (hx.2 l List.mem_cons_self)
      rw [List.mem_flatMap] at hm
      obtain ⟨d', hd', hdl⟩ := hm
      exact hnin (patchDir0_mem_label hdl ▸ hd')
    · have hnl : NoLab0 (patchDir0 bytes d) := fun l hm =>
        hdl ⟨l, patchDir0_mem_label hm⟩
      exact labOk0_prepend_noLab hnl ih'

private theorem labOk0_pushDRR0 {S : Label0 → Prop} (t : UInt32) (w : Width) (rd rs : Reg64)
    {acc : List Dir0} (h : LabOk0 S acc) : LabOk0 S (pushDRR0 t w rd rs acc) := by
  dsimp only [pushDRR0]; repeat' split
  all_goals exact labOk0_cons_nonLab (fun _ hc => by cases hc) h

private theorem labOk0_pushDUnary0 {S : Label0 → Prop} (t : UInt32) (w : Width) (rd rs : Reg64)
    {acc : List Dir0} (h : LabOk0 S acc) : LabOk0 S (pushDUnary0 t w rd rs acc) := by
  dsimp only [pushDUnary0]; repeat' split
  all_goals exact labOk0_cons_nonLab (fun _ hc => by cases hc) h

private theorem labOk0_pushDImm0 {S : Label0 → Prop} (t : UInt32) (rd : Reg64) (imm : UInt64)
    {acc : List Dir0} (h : LabOk0 S acc) : LabOk0 S (pushDImm0 t rd imm acc) := by
  dsimp only [pushDImm0]; repeat' split
  all_goals exact labOk0_cons_nonLab (fun _ hc => by cases hc) h

private theorem labOk0_pushDShift0 {S : Label0 → Prop} (w : Width) (sk : ShiftKind0)
    (rd : Reg64) {acc : List Dir0} (h : LabOk0 S acc) :
    LabOk0 S (pushDShift0 w sk rd acc) :=
  labOk0_cons_nonLab (fun _ hc => by cases hc) h

private theorem labOk0_pushDAlu0 {S : Label0 → Prop} (w : Width) (ak : AluKind0) (rd rs : Reg64)
    {acc : List Dir0} (h : LabOk0 S acc) : LabOk0 S (pushDAlu0 w ak rd rs acc) :=
  labOk0_cons_nonLab (fun _ hc => by cases hc) h

private theorem labOk0_pushDMovsx0 {S : Label0 → Prop} (wd : Width) (rd : Reg64) (ws : Width)
    (rs : Reg64) {acc : List Dir0} (h : LabOk0 S acc) :
    LabOk0 S (pushDMovsx0 wd rd ws rs acc) :=
  labOk0_cons_nonLab (fun _ hc => by cases hc) h

private theorem labOk0_emitCanon0 {S : Label0 → Prop} (w : Width) (r : Reg64) {acc : List Dir0}
    (h : LabOk0 S acc) : LabOk0 S (emitCanon0 w r acc) := by
  cases w <;> dsimp only [emitCanon0]
  · exact labOk0_pushDRR0 _ _ _ _ h
  · exact labOk0_pushDRR0 _ _ _ _ h
  · exact labOk0_pushDRR0 _ _ _ _ h
  · exact h

private theorem labOk0_emitSlotMem0 {S : Label0 → Prop} (isLd : Bool) (r : Reg64) (sl : UInt32)
    {acc : List Dir0} (h : LabOk0 S acc) : LabOk0 S (emitSlotMem0 isLd r sl acc) := by
  cases isLd
  · simp only [emitSlotMem0, Bool.false_eq_true, ↓reduceIte]; split
    · exact labOk0_cons_nonLab (fun _ hc => by cases hc) h
    · exact labOk0_cons_nonLab (fun _ hc => by cases hc) (labOk0_pushDImm0 _ _ _ h)
  · simp only [emitSlotMem0, ↓reduceIte]; split
    · exact labOk0_cons_nonLab (fun _ hc => by cases hc) h
    · exact labOk0_cons_nonLab (fun _ hc => by cases hc) (labOk0_pushDImm0 _ _ _ h)

private theorem labOk0_emitLoadArg0 {S : Label0 → Prop} (rd : Reg64) (a : Arg0)
    (venv : List UInt32) (vslot : Array Nat) {acc : List Dir0} (h : LabOk0 S acc) :
    LabOk0 S (emitLoadArg0 rd a venv vslot acc) := by
  cases a with
  | var _ => exact labOk0_emitSlotMem0 _ _ _ h
  | immBool _ | immBits _ _ => exact labOk0_pushDImm0 _ _ _ h

private theorem labOk0_loadRegArgs0 {S : Label0 → Prop} (cfg : LoadCfg0) :
    ∀ (ts : List Ty0) (args : List Arg0) (i : UInt32) {acc : List Dir0},
      LabOk0 S acc → LabOk0 S (loadRegArgs0 cfg ts args i acc)
  | _, [], _, _, h => h
  | ts, a :: rest, i, acc, h => by
    dsimp only [loadRegArgs0]
    have h1 := labOk0_emitLoadArg0 (abiRegAt0 cfg.useRet i) a cfg.venv cfg.vslot h
    cases ts with
    | nil => exact labOk0_loadRegArgs0 cfg [] rest (i + 1) h1
    | cons t tRest =>
      apply labOk0_loadRegArgs0 cfg tRest rest (i + 1)
      cases cfg.canon
      · exact h1
      · exact labOk0_emitCanon0 (tyWidth0 t) _ h1

private theorem labOk0_emitOp0 {S : Label0 → Prop} (op : OpCode0) {acc : List Dir0}
    (h : LabOk0 S acc) : LabOk0 S (emitOp0 op acc) := by
  cases op with
  | un u t =>
    dsimp only [emitOp0, emitUn0]
    have h1 := labOk0_pushDRR0 0 .W64 .rax .rdi h
    cases u with
    | copy => exact labOk0_emitCanon0 _ _ h1
    | neg => exact labOk0_emitCanon0 _ _ (labOk0_pushDUnary0 _ _ _ _ h1)
    | not =>
      cases t
      · exact labOk0_pushDRR0 _ _ _ _
          (labOk0_pushDUnary0 _ _ _ _ (labOk0_pushDImm0 _ _ _ h1))
      all_goals exact labOk0_emitCanon0 _ _ (labOk0_pushDUnary0 _ _ _ _ h1)
  | bin b t =>
    dsimp only [emitOp0]
    cases b <;> dsimp only [emitBinShift0, emitBinAlu0]
    case shl | lshr | ashr | rotl | rotr =>
      have h2 := labOk0_pushDRR0 0 .W64 .rcx .rsi (labOk0_pushDRR0 0 .W64 .rax .rdi h)
      refine labOk0_emitCanon0 _ _ (labOk0_pushDShift0 _ _ _ ?_)
      cases tyWidth0 t <;> first | exact labOk0_pushDImm0 _ _ _ h2 | exact h2
    all_goals
      have h1 := labOk0_pushDRR0 0 .W64 .rax .rdi h
      cases t <;> first
        | exact labOk0_pushDRR0 _ _ _ _ (labOk0_pushDAlu0 _ _ _ _ h1)
        | exact labOk0_emitCanon0 _ _ (labOk0_pushDAlu0 _ _ _ _ h1)
  | cmp co t =>
    dsimp only [emitOp0, emitCmpSelect0]
    exact labOk0_pushDRR0 1 .W8 .rax .rax
      (labOk0_cons_nonLab (fun _ hc => by cases hc)
        (labOk0_cons_nonLab (fun _ hc => by cases hc) h))
  | select t =>
    dsimp only [emitOp0, emitCmpSelect0]
    exact labOk0_cons_nonLab (fun _ hc => by cases hc)
      (labOk0_pushDRR0 _ _ _ _ (labOk0_pushDRR0 _ _ _ _ h))
  | conv c m n =>
    dsimp only [emitOp0]
    cases c <;> dsimp only [emitConvZextTrunc0, emitConvSext0]
    · exact labOk0_pushDRR0 _ _ _ _ h
    · split
      · exact labOk0_emitCanon0 _ _ (labOk0_pushDRR0 _ _ _ _ h)
      · cases m <;> exact labOk0_pushDRR0 _ _ _ _ h
    · split
      · exact labOk0_emitCanon0 _ _ (labOk0_pushDRR0 _ _ _ _ h)
      · split
        · exact labOk0_pushDMovsx0 _ _ _ _ h
        · exact labOk0_emitCanon0 _ _ (labOk0_pushDMovsx0 _ _ _ _ h)
    · exact labOk0_emitCanon0 _ _ (labOk0_pushDRR0 _ _ _ _ h)
  | div d w =>
    dsimp only [emitOp0, emitDiv0]
    have hite : ∀ (b : Bool) (x y : List Dir0), LabOk0 S x → LabOk0 S y →
        LabOk0 S (if b = true then x else y) := fun b _ _ hx hy => by cases b <;> assumption
    cases w
    · refine labOk0_emitCanon0 _ _ (hite _ _ _ (labOk0_pushDRR0 _ _ _ _ ?_) ?_) <;>
        exact labOk0_pushDUnary0 _ _ _ _ (hite _ _ _
          (labOk0_pushDMovsx0 _ _ _ _ (labOk0_pushDMovsx0 _ _ _ _ h))
          (labOk0_pushDRR0 _ _ _ _ (labOk0_pushDRR0 _ _ _ _ h)))
    · refine labOk0_emitCanon0 _ _ (hite _ _ _ (labOk0_pushDRR0 _ _ _ _ ?_) ?_) <;>
        exact labOk0_pushDUnary0 _ _ _ _ (hite _ _ _
          (labOk0_pushDMovsx0 _ _ _ _ (labOk0_pushDMovsx0 _ _ _ _ h))
          (labOk0_pushDRR0 _ _ _ _ (labOk0_pushDRR0 _ _ _ _ h)))
    · refine hite _ _ _ (labOk0_pushDRR0 _ _ _ _ ?_) ?_ <;>
        exact labOk0_pushDUnary0 _ _ _ _ (labOk0_pushDRR0 _ _ _ _ (labOk0_pushDRR0 _ _ _ _ h))
    · refine hite _ _ _ (labOk0_pushDRR0 _ _ _ _ ?_) ?_ <;>
        exact labOk0_pushDUnary0 _ _ _ _ (labOk0_pushDRR0 _ _ _ _ h)
  | umulw64 => exact h

private theorem labOk0_emitLinNode0 {S : Label0 → Prop} (cur : RegaTask0) (st : RegaSt0)
    (h : LabOk0 S st.revDirs) : LabOk0 S (emitLinNode0 cur st) := by
  dsimp only [emitLinNode0, emitLinMem0, emitLinUmulw0, emitLinStore0]
  cases cur.node with
  | let1 op args _ => exact labOk0_emitOp0 op (labOk0_loadRegArgs0 _ [] args 0 h)
  | call fnSym as _ args _ =>
    exact labOk0_cons_nonLab (fun _ hc => by cases hc) (labOk0_loadRegArgs0 _ as args 0 h)
  | let2Umulw64 a b _ =>
    exact labOk0_pushDRR0 _ _ _ _ (labOk0_pushDRR0 _ _ _ _
      (labOk0_emitLoadArg0 _ b _ _ (labOk0_emitLoadArg0 _ a _ _ h)))
  | load _ addr _ => exact labOk0_pushDRR0 _ _ _ _ (labOk0_emitLoadArg0 _ addr _ _ h)
  | store _ val addr _ =>
    exact labOk0_pushDRR0 _ _ _ _ (labOk0_emitLoadArg0 _ addr _ _ (labOk0_emitLoadArg0 _ val _ _ h))
  | _ => exact h

private theorem labOk0_bindRetsN0 {S : Label0 → Prop} (esc : Array Nat) :
    ∀ (n : Nat) (rem idx : UInt32) (bl : BindListOut0),
      rem.toNat = n → LabOk0 S bl.st.revDirs →
      LabOk0 S (bindRetsN0 esc rem idx bl).st.revDirs
  | 0, rem, idx, bl, hr, h => by
    have h0 : rem = 0 := u32_ext_toNat hr
    subst h0; rw [bindRetsN0.eq_def]; simp only [↓reduceDIte]; exact h
  | k + 1, rem, idx, bl, hr, h => by
    have hne : rem ≠ 0 := fun hz => by subst hz; simp at hr
    have hdef := bindRetsN0.eq_def esc rem idx bl
    simp only [hne, ↓reduceDIte] at hdef
    rw [hdef]
    have hsub : (rem - 1).toNat = k := by rw [u32_sub1_toNat (by omega), hr]; omega
    apply labOk0_bindRetsN0 esc k (rem - 1) (idx + 1) _ hsub
    dsimp only [bindOneSlot0]
    split <;> dsimp only
    · exact labOk0_emitSlotMem0 _ _ _ h
    · exact h

private theorem noLab0_bindEntryArgs0 :
    ∀ (ts : List Ty0) (i : UInt32) (venv : List UInt32) (st : RegaSt0),
      NoLab0 st.revDirs → NoLab0 (bindEntryArgs0 ts i venv st).st.revDirs
  | [], _, _, _, h => h
  | t :: rest, i, venv, st, h => by
    dsimp only [bindEntryArgs0, bindOneEntryArg0]
    apply noLab0_bindEntryArgs0 rest (i + 1) _ _
    have hc : LabOk0 (fun _ => False) (emitSlotMem0 false (abiRegAt0 false i) i
        (emitCanon0 (tyWidth0 t) (abiRegAt0 false i) st.revDirs)) :=
      labOk0_emitSlotMem0 _ _ _ (labOk0_emitCanon0 _ _ (labOk0_clean h))
    exact fun l hm => hc.2 l hm

private theorem bindBlockParams0_revDirs :
    ∀ (pts : List Ty0) (venv : List UInt32) (st : RegaSt0) (free : List UInt32) (nxt : UInt32),
      (bindBlockParams0 pts venv st free nxt).st.revDirs = st.revDirs
  | [], _, _, _, _ => rfl
  | _ :: rest, venv, st, free, nxt => by
    dsimp only [bindBlockParams0, bindOneBlockSlot0]
    exact bindBlockParams0_revDirs rest _ _ _ _

private theorem labOk0_jumpStageLoop0 {S : Label0 → Prop} :
    ∀ (args : List Arg0) (tmpIdx : UInt32) (venv : List UInt32) (vslot : Array Nat)
      {acc : List Dir0}, LabOk0 S acc → LabOk0 S (jumpStageLoop0 args tmpIdx venv vslot acc)
  | [], _, _, _, _, h => h
  | a :: rest, tmpIdx, venv, vslot, _, h =>
    labOk0_jumpStageLoop0 rest (tmpIdx + 1) venv vslot
      (labOk0_emitSlotMem0 _ _ _ (labOk0_emitLoadArg0 _ a venv vslot h))

private theorem labOk0_jumpCopyLoop0 {S : Label0 → Prop} :
    ∀ (tgts : List UInt32) (tmpIdx : UInt32) {acc : List Dir0},
      LabOk0 S acc → LabOk0 S (jumpCopyLoop0 tgts tmpIdx acc)
  | [], _, _, h => h
  | _ :: rest, tmpIdx, _, h =>
    labOk0_jumpCopyLoop0 rest (tmpIdx + 1)
      (labOk0_emitSlotMem0 _ _ _ (labOk0_emitSlotMem0 _ _ _ h))

private theorem labOk0_emitJump0 {S : Label0 → Prop} (j : UInt32) (args : List Arg0)
    (task : RegaTask0) (st : RegaSt0) (ctrl : CtrlSt0) (h : LabOk0 S st.revDirs) :
    LabOk0 S (emitJump0 j args task st ctrl).revDirs := by
  dsimp only [emitJump0]
  cases args with
  | nil => exact labOk0_cons_nonLab (fun _ hc => by cases hc) h
  | cons a rest =>
    cases rest with
    | nil =>
      dsimp only [emitJumpOne0, emitJumpOneDir0]
      apply labOk0_cons_nonLab (fun _ hc => by cases hc)
      split
      · exact labOk0_emitSlotMem0 _ _ _ (labOk0_emitLoadArg0 _ a task.venv st.vslot h)
      · exact h
    | cons _ _ =>
      dsimp only [emitJumpMulti0]
      exact labOk0_cons_nonLab (fun _ hc => by cases hc)
        (labOk0_jumpCopyLoop0 _ _ (labOk0_jumpStageLoop0 _ _ _ _ h))

private theorem workLbls_nodup_cons_zero {t : RegaTask0} {rest : List RegaTask0} (hz : t.lblId = 0)
    (h : ((t :: rest).filterMap fun x => if x.lblId = 0 then none else some x.lblId).Nodup) :
    (rest.filterMap fun x => if x.lblId = 0 then none else some x.lblId).Nodup := by
  simpa [hz] using h

private theorem workLbls_nodup_cons_nz {t : RegaTask0} {rest : List RegaTask0} (hnz : t.lblId ≠ 0)
    (h : ((t :: rest).filterMap fun x => if x.lblId = 0 then none else some x.lblId).Nodup) :
    (t.lblId ∉ rest.filterMap fun x => if x.lblId = 0 then none else some x.lblId) ∧
    (rest.filterMap fun x => if x.lblId = 0 then none else some x.lblId).Nodup := by
  simpa [hnz, List.nodup_cons] using h

@[expose] def WorkLabInv0 (nextLbl : UInt32) (work : List RegaTask0) : Prop :=
  1 ≤ nextLbl.toNat ∧
  (work.filterMap fun t => if t.lblId = 0 then none else some t.lblId).Nodup ∧
  (∀ t ∈ work, t.lblId ≠ 0 → 1 ≤ t.lblId.toNat ∧ t.lblId.toNat < nextLbl.toNat) ∧
  nextLbl.toNat + workNodeCount0 (work.map RegaTask0.node) < 2 ^ 31 + work.length

private theorem workNodeCount0_reverse (xs : List TFlat0) :
    workNodeCount0 xs.reverse = workNodeCount0 xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.reverse_cons, workNodeCount0_append]
    dsimp only [workNodeCount0]; rw [ih]; omega

private theorem list_filterMap_append {α β : Type _} (f : α → Option β) (xs ys : List α) :
    (xs ++ ys).filterMap f = xs.filterMap f ++ ys.filterMap f := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    dsimp only [List.cons_append, List.filterMap_cons]
    cases f x <;> simp [ih]

private theorem list_nodup_reverse {α : Type _} : ∀ {xs : List α}, xs.Nodup → xs.reverse.Nodup
  | [], h => by simp
  | x :: rest, h => by
    obtain ⟨hx, hr⟩ := List.nodup_cons.mp h
    rw [List.reverse_cons]
    exact List.nodup_append.mpr ⟨list_nodup_reverse hr,
      List.nodup_cons.mpr ⟨fun hm => False.elim (List.not_mem_nil hm), List.nodup_nil⟩,
      fun y hy z hz hye => by
        simp only [List.mem_singleton] at hz
        subst hz
        subst hye
        rw [List.mem_reverse] at hy
        exact hx hy⟩

private theorem list_filterMap_reverse {α β : Type _} (f : α → Option β) (xs : List α) :
    xs.reverse.filterMap f = (xs.filterMap f).reverse := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.reverse_cons, list_filterMap_append]
    dsimp only [List.filterMap_cons]
    cases hfx : f x with
    | none => simp [List.filterMap_nil, ih]
    | some y => simp [ih]

@[expose] def regaGroupTasks0 (metas : List GroupMeta0) (lenv' free : List UInt32)
    (nxt : UInt32) : List RegaTask0 :=
  metas.map fun gm => RegaTask0.mk gm.lbl gm.body gm.venv lenv' free nxt

theorem regaEnqueueGroup0_eq (metas : List GroupMeta0) (lenv' free : List UInt32)
    (nxt : UInt32) (work : List RegaTask0) :
    regaEnqueueGroup0 metas lenv' free nxt work =
      (regaGroupTasks0 metas lenv' free nxt).reverse ++ work := by
  induction metas generalizing work with
  | nil => rfl
  | cons gm rest ih =>
    dsimp only [regaEnqueueGroup0]
    rw [ih]
    simp only [regaGroupTasks0, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]

private theorem filterMap_regaGroupTasks0 (metas : List GroupMeta0) (lenv' free : List UInt32)
    (nxt : UInt32) (hnz : ∀ gm ∈ metas, gm.lbl ≠ 0) :
    (regaGroupTasks0 metas lenv' free nxt).filterMap
        (fun t => if t.lblId = 0 then none else some t.lblId) =
      metas.map GroupMeta0.lbl := by
  induction metas with
  | nil => rfl
  | cons gm rest ih =>
    have h0 : gm.lbl ≠ 0 := hnz gm List.mem_cons_self
    change List.filterMap (fun t => if t.lblId = 0 then none else some t.lblId)
        (RegaTask0.mk gm.lbl gm.body gm.venv lenv' free nxt ::
          regaGroupTasks0 rest lenv' free nxt) = gm.lbl :: rest.map GroupMeta0.lbl
    rw [List.filterMap_cons]
    dsimp only
    simp only [h0, ↓reduceIte, List.cons.injEq, true_and]
    exact ih fun gm' hm => hnz gm' (List.mem_cons_of_mem _ hm)

private theorem mem_regaGroupTasks0 {metas : List GroupMeta0} {lenv' free : List UInt32}
    {nxt : UInt32} {t : RegaTask0} (ht : t ∈ regaGroupTasks0 metas lenv' free nxt) :
    ∃ gm ∈ metas, t = RegaTask0.mk gm.lbl gm.body gm.venv lenv' free nxt := by
  obtain ⟨gm, hm, he⟩ := List.mem_map.mp ht
  exact ⟨gm, hm, he.symm⟩

private theorem regaPrepGroup0_labs :
    ∀ (bodies : List (List Ty0 × TFlat0)) (venv : List UInt32) (gp : GroupPrepOut0),
      gp.ctrl.nextLbl.toNat + bodies.length < 2 ^ 31 →
      1 ≤ gp.ctrl.nextLbl.toNat →
      (∀ gm ∈ gp.metas, 1 ≤ gm.lbl.toNat ∧ gm.lbl.toNat < gp.ctrl.nextLbl.toNat) →
      (gp.metas.map GroupMeta0.lbl).Nodup →
      let gp' := regaPrepGroup0 bodies venv gp
      gp'.ctrl.fnIdx = gp.ctrl.fnIdx ∧
      gp'.ctrl.nextLbl.toNat = gp.ctrl.nextLbl.toNat + bodies.length ∧
      gp'.st.revDirs = gp.st.revDirs ∧
      (∀ gm ∈ gp'.metas, 1 ≤ gm.lbl.toNat ∧ gm.lbl.toNat < gp'.ctrl.nextLbl.toNat) ∧
      (gp'.metas.map GroupMeta0.lbl).Nodup ∧
      (∀ gm ∈ gp'.metas, gm ∈ gp.metas ∨ gp.ctrl.nextLbl.toNat ≤ gm.lbl.toNat) ∧
      gp'.metas.length = gp.metas.length + bodies.length ∧
      workNodeCount0 (gp'.metas.map GroupMeta0.body) =
        blocksNodeCount0 bodies + workNodeCount0 (gp.metas.map GroupMeta0.body) := by
  intro bodies
  induction bodies with
  | nil =>
    intro venv gp _ _ hgm hnd
    exact ⟨rfl, rfl, rfl, hgm, hnd, fun _ hm => Or.inl hm, rfl, (Nat.zero_add _).symm⟩
  | cons p rest ih =>
    intro venv gp hlt h1 hgm hnd
    rcases p with ⟨pts, b⟩
    dsimp only [regaPrepGroup0, prepOneBlock0, prepOneBind0, prepFinishBlock0, prepUpdCtrl0]
    have hlbl1 : (gp.ctrl.nextLbl + 1).toNat = gp.ctrl.nextLbl.toNat + 1 :=
      u32_add1_toNat (lt32_of_lt31_5 (Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _) hlt))
    have hbb_rd := bindBlockParams0_revDirs pts venv gp.st gp.free gp.nxt
    have hnin : gp.ctrl.nextLbl ∉ gp.metas.map GroupMeta0.lbl := fun hm => by
      obtain ⟨gm, hmem, he⟩ := List.mem_map.mp hm
      exact Nat.lt_irrefl _ (he ▸ (hgm gm hmem).2)
    let bb := bindBlockParams0 pts venv gp.st gp.free gp.nxt
    let ctrl1 : CtrlSt0 :=
      { gp.ctrl with
        nextLbl := gp.ctrl.nextLbl + 1
        lblSlots := gp.ctrl.lblSlots.push
          (slotsOfVids0 (tyLenU0 pts 0) bb.venv bb.st.vslot []) }
    let gp1 : GroupPrepOut0 :=
      GroupPrepOut0.mk (gp.ctrl.nextLbl :: gp.lenv) bb.st ctrl1 bb.free bb.nxt
        (GroupMeta0.mk gp.ctrl.nextLbl b bb.venv :: gp.metas)
    have ih' := ih venv gp1
      (by dsimp only [gp1, ctrl1]; rw [hlbl1, ← add_succ_comm5]; exact hlt)
      (by dsimp only [gp1, ctrl1]; rw [hlbl1]; exact Nat.le_trans h1 (Nat.le_succ _))
      (fun gm hm => by
        dsimp only [gp1, ctrl1] at hm ⊢; rw [hlbl1]
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨h1, Nat.lt_succ_self _⟩
        · exact ⟨(hgm gm hm').1, Nat.lt_succ_of_lt (hgm gm hm').2⟩)
      (List.nodup_cons.mpr ⟨hnin, hnd⟩)
    dsimp only at ih'
    refine ⟨ih'.1,
      by rw [ih'.2.1]; dsimp only [gp1, ctrl1]; rw [hlbl1, List.length_cons, ← add_succ_comm5],
      ih'.2.2.1.trans hbb_rd, ih'.2.2.2.1, ih'.2.2.2.2.1, fun gm hm => ?_, ?_, ?_⟩
    · rcases ih'.2.2.2.2.2.1 gm hm with hmem | hge
      · rcases List.mem_cons.mp hmem with rfl | hm'
        · exact Or.inr (Nat.le_refl _)
        · exact Or.inl hm'
      · rw [hlbl1] at hge; exact Or.inr (Nat.le_trans (Nat.le_succ _) hge)
    · rw [ih'.2.2.2.2.2.2.1]; dsimp only [gp1]
      rw [List.length_cons, List.length_cons, ← add_succ_comm5]
    · rw [ih'.2.2.2.2.2.2.2]; dsimp only [gp1]; rw [List.map_cons]
      dsimp only [workNodeCount0, blocksNodeCount0]; ac_rfl

theorem regaRunAux0_labInv (fnIdx : UInt32) :
    ∀ (N : Nat) (fuel : UInt32) (esc : Array Nat) (st : RegaSt0) (ctrl : CtrlSt0)
      (work : List RegaTask0),
      workNodeCount0 (work.map RegaTask0.node) = N →
      N ≤ fuel.toNat →
      ctrl.fnIdx = fnIdx →
      WorkLabInv0 ctrl.nextLbl work →
      LabOk0 (fun l => ∃ j : UInt32, 1 ≤ j.toNat ∧ j.toNat < ctrl.nextLbl.toNat ∧
        l = .loc fnIdx j ∧ ∀ t ∈ work, t.lblId ≠ 0 → j ≠ t.lblId) st.revDirs →
      let r := regaRunAux0 fuel esc st ctrl work
      r.2.fnIdx = fnIdx ∧ r.2.nextLbl.toNat + work.length ≤ ctrl.nextLbl.toNat + N ∧
      1 ≤ r.2.nextLbl.toNat ∧
      LabOk0 (fun l => ∃ j : UInt32, 1 ≤ j.toNat ∧ j.toNat < r.2.nextLbl.toNat ∧
        l = .loc fnIdx j) r.1.revDirs := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro fuel esc st ctrl work hN hle hfn hwk hlab
    cases work with
    | nil =>
      subst hN
      rw [List.map_nil] at hle ⊢; dsimp only [workNodeCount0] at hle ⊢
      simp only [Nat.add_zero] at hle ⊢
      rw [regaRunAux0_nil fuel esc st ctrl]
      refine ⟨hfn, by simp only [List.length_nil, Nat.add_zero]; exact Nat.le_refl _,
        hwk.1, labOk0_mono hlab ?_⟩
      rintro l ⟨j, h1, h2, rfl, _⟩; exact ⟨j, h1, h2, rfl⟩
    | cons cur rest =>
      have hpos : 0 < N := hN ▸ Nat.lt_of_lt_of_le (nodeCount0_pos cur.node) (Nat.le_add_right _ _)
      have hfuel_pos : 0 < fuel.toNat := Nat.lt_of_lt_of_le hpos hle
      have hfne : fuel ≠ 0 := fun h => Nat.ne_of_gt hfuel_pos (by rw [h]; rfl)
      have hN1 : (fuel - 1).toNat = fuel.toNat - 1 := u32_sub1_toNat hfuel_pos
      have hrest_bnd : ∀ t ∈ rest, t.lblId ≠ 0 →
          1 ≤ t.lblId.toNat ∧ t.lblId.toNat < ctrl.nextLbl.toNat := fun t ht =>
        hwk.2.2.1 t (List.mem_cons_of_mem _ ht)
      have hrest_nodup :
          (rest.filterMap fun t => if t.lblId = 0 then none else some t.lblId).Nodup := by
        by_cases hcz : cur.lblId = 0
        · exact workLbls_nodup_cons_zero hcz hwk.2.1
        · exact (workLbls_nodup_cons_nz hcz hwk.2.1).2
      let st0 := regaPrependLbl0 cur st ctrl
      have hst0_lab : LabOk0 (fun l => ∃ j : UInt32, 1 ≤ j.toNat ∧ j.toNat < ctrl.nextLbl.toNat ∧
          l = .loc fnIdx j ∧ ∀ t ∈ rest, t.lblId ≠ 0 → j ≠ t.lblId) st0.revDirs := by
        dsimp only [st0, regaPrependLbl0]
        by_cases hcz : cur.lblId = 0
        · rw [ite_eq_left hcz]
          refine labOk0_mono hlab ?_
          rintro l ⟨j, h1, h2, rfl, hnex⟩
          exact ⟨j, h1, h2, rfl, fun t ht => hnex t (List.mem_cons_of_mem _ ht)⟩
        · rw [ite_eq_right hcz, hfn]
          have hcb := hwk.2.2.1 cur List.mem_cons_self hcz
          have hnin_st : .label (.loc fnIdx cur.lblId) ∉ st.revDirs := fun hm => by
            obtain ⟨j, _, _, hj, hnex⟩ := hlab.2 (.loc fnIdx cur.lblId) hm
            exact hnex cur List.mem_cons_self hcz (Label0.loc.inj hj).2.symm
          have hnin_rest : ∀ t ∈ rest, t.lblId ≠ 0 → cur.lblId ≠ t.lblId := by
            intro t ht htnz he
            exact (workLbls_nodup_cons_nz hcz hwk.2.1).1
              (List.mem_filterMap.mpr ⟨t, ht, by simp [htnz, he]⟩)
          refine labOk0_cons_label hnin_st (labOk0_mono hlab ?_)
            ⟨cur.lblId, hcb.1, hcb.2, rfl, hnin_rest⟩
          rintro l ⟨j, h1, h2, rfl, hnex⟩
          exact ⟨j, h1, h2, rfl, fun t ht => hnex t (List.mem_cons_of_mem _ ht)⟩
      let ls := regaStep0 esc cur st0 ctrl rest
      have hdef_eq : regaRunAux0 fuel esc st ctrl (cur :: rest) =
          regaRunAux0 (fuel - 1) esc ls.st ls.ctrl ls.work :=
        regaRunAux0_succ hfne esc st ctrl cur rest
      have hcnt : workNodeCount0 (ls.work.map RegaTask0.node) + 1 = N := by
        rw [← hN]
        simpa only [ls, List.map_cons] using regaWorkNodeCount0_children esc cur st0 ctrl rest
      have finish_ls : ls.ctrl.fnIdx = fnIdx →
          WorkLabInv0 ls.ctrl.nextLbl ls.work →
          ls.ctrl.nextLbl.toNat + (cur :: rest).length ≤
            ctrl.nextLbl.toNat + ls.work.length +
              (N - workNodeCount0 (ls.work.map RegaTask0.node)) →
          LabOk0 (fun l => ∃ j : UInt32, 1 ≤ j.toNat ∧ j.toNat < ls.ctrl.nextLbl.toNat ∧
            l = .loc fnIdx j ∧ ∀ t ∈ ls.work, t.lblId ≠ 0 → j ≠ t.lblId) ls.st.revDirs →
          let r := regaRunAux0 fuel esc st ctrl (cur :: rest)
          r.2.fnIdx = fnIdx ∧ r.2.nextLbl.toNat + (cur :: rest).length ≤ ctrl.nextLbl.toNat + N ∧
          1 ≤ r.2.nextLbl.toNat ∧
          LabOk0 (fun l => ∃ j : UInt32, 1 ≤ j.toNat ∧ j.toNat < r.2.nextLbl.toNat ∧
            l = .loc fnIdx j) r.1.revDirs := by
        intro hfn' hwk' hnl' hlab'
        dsimp only; rw [hdef_eq]
        have ih' := ih (workNodeCount0 (ls.work.map RegaTask0.node)) (lt_of_add1_eq5 hcnt)
          (fuel - 1) esc ls.st ls.ctrl ls.work rfl
          (hN1 ▸ le_sub1_of_add1_le5 hcnt hle) hfn' hwk' hlab'
        dsimp only at ih'
        exact ⟨ih'.1, lab_step_le5 ih'.2.1 hnl' hcnt, ih'.2.2.1, ih'.2.2.2⟩
      have finish_term : ls.ctrl = ctrl → ls.work = rest →
          LabOk0 (fun l => ∃ j : UInt32, 1 ≤ j.toNat ∧ j.toNat < ctrl.nextLbl.toNat ∧
            l = .loc fnIdx j ∧ ∀ t ∈ rest, t.lblId ≠ 0 → j ≠ t.lblId) ls.st.revDirs →
          let r := regaRunAux0 fuel esc st ctrl (cur :: rest)
          r.2.fnIdx = fnIdx ∧ r.2.nextLbl.toNat + (cur :: rest).length ≤ ctrl.nextLbl.toNat + N ∧
          1 ≤ r.2.nextLbl.toNat ∧
          LabOk0 (fun l => ∃ j : UInt32, 1 ≤ j.toNat ∧ j.toNat < r.2.nextLbl.toNat ∧
            l = .loc fnIdx j) r.1.revDirs := fun hc hw hr =>
        finish_ls (hc ▸ hfn) ⟨hc ▸ hwk.1, hw ▸ hrest_nodup,
          fun t ht htz => hc ▸ hrest_bnd t (hw ▸ ht) htz,
          by rw [hc, hw]; exact lab_term_inv5
               (by have hb := hwk.2.2.2; rw [List.length_cons, List.map_cons] at hb; exact hb)
               (nodeCount0_pos cur.node)⟩
          (by rw [hc, hw, List.length_cons, ← hw, ← hcnt, Nat.add_sub_cancel_left]
              exact Nat.le_refl _)
          (hc ▸ hw ▸ hr)
      cases hnd : cur.node with
      | tailCall fnSym as args | exit fnSym as args =>
        refine finish_term
          (by dsimp only [ls, regaStep0]; rw [hnd]; dsimp only [regaStepCtrl0]; rw [hnd])
          (by dsimp only [ls, regaStep0]; rw [hnd]; dsimp only [regaStepCtrl0]; rw [hnd])
          (by dsimp only [ls, regaStep0]; rw [hnd]; dsimp only [regaStepCtrl0]; rw [hnd]
              dsimp only [stepTail0]
              exact labOk0_cons_nonLab (fun _ hc => by cases hc)
                (labOk0_cons_nonLab (fun _ hc => by cases hc)
                  (labOk0_loadRegArgs0 _ as args 0 hst0_lab)))
      | jump j args =>
        refine finish_term
          (by dsimp only [ls, regaStep0]; rw [hnd]; dsimp only [regaStepCtrl0]; rw [hnd])
          (by dsimp only [ls, regaStep0]; rw [hnd]; dsimp only [regaStepCtrl0]; rw [hnd])
          (by dsimp only [ls, regaStep0]; rw [hnd]; dsimp only [regaStepCtrl0]; rw [hnd]
              exact labOk0_emitJump0 j args cur st0 ctrl hst0_lab)
      | ret vs =>
        refine finish_term
          (by dsimp only [ls, regaStep0]; rw [hnd]; dsimp only [regaStepCtrl0]; rw [hnd])
          (by dsimp only [ls, regaStep0]; rw [hnd]; dsimp only [regaStepCtrl0]; rw [hnd])
          (by dsimp only [ls, regaStep0]; rw [hnd]; dsimp only [regaStepCtrl0]; rw [hnd]
              dsimp only [stepRet0]
              exact labOk0_cons_nonLab (fun _ hc => by cases hc)
                (labOk0_cons_nonLab (fun _ hc => by cases hc)
                  (labOk0_loadRegArgs0 _ [] vs 0 hst0_lab)))
      | hlt =>
        refine finish_term
          (by dsimp only [ls, regaStep0]; rw [hnd]; dsimp only [regaStepCtrl0]; rw [hnd])
          (by dsimp only [ls, regaStep0]; rw [hnd]; dsimp only [regaStepCtrl0]; rw [hnd])
          (by have hr : ls.st.revDirs = st0.revDirs := by
                dsimp only [ls, regaStep0]; rw [hnd]; dsimp only [regaStepCtrl0]; rw [hnd]
              exact hr ▸ hst0_lab)
      | let1 _ _ k | let2Umulw64 _ _ k | load _ _ k | store _ _ _ k | call _ _ _ _ k =>
        have hc : ls.ctrl = ctrl := by dsimp only [ls, regaStep0]; rw [hnd]; rfl
        have hweq : ∃ t0, ls.work = t0 :: rest ∧ t0.lblId = 0 ∧ t0.node = linK0 cur.node := by
          dsimp only [ls, regaStep0, stepLinear0, stepLinBindPush0, linBindPush0]; rw [hnd]
          exact ⟨_, rfl, rfl, rfl⟩
        obtain ⟨t0, hw, ht0_z, ht0_n⟩ := hweq
        have hr : LabOk0 (fun l => ∃ j : UInt32, 1 ≤ j.toNat ∧ j.toNat < ctrl.nextLbl.toNat ∧
            l = .loc fnIdx j ∧ ∀ t ∈ rest, t.lblId ≠ 0 → j ≠ t.lblId) ls.st.revDirs := by
          dsimp only [ls, regaStep0]; rw [hnd]
          dsimp only [stepLinear0, stepLinBindPush0, linBindPush0]
          exact labOk0_bindRetsN0 esc (linCnt0 cur.node).toNat (linCnt0 cur.node) 0 _ rfl
            (labOk0_emitLinNode0 cur st0 hst0_lab)
        refine finish_ls (hc ▸ hfn) ⟨hc ▸ hwk.1,
          by rw [hw]; simp only [List.filterMap_cons, ht0_z, ↓reduceIte]; exact hrest_nodup,
          fun t ht htz => by
            rw [hw] at ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact absurd ht0_z htz
            · exact hc ▸ hrest_bnd t ht' htz,
          by rw [hc, hw, List.length_cons, ← hw]
             exact lab_lin_inv5 hcnt
               (by have hb := hwk.2.2.2; rw [List.length_cons, hN] at hb; exact hb)⟩
          (by rw [hc, hw, List.length_cons, List.length_cons, ← hw, ← hcnt, Nat.add_sub_cancel_left]
              exact Nat.le_add_right _ _) ?_
        rw [hc, hw]
        refine labOk0_mono hr ?_
        rintro l ⟨j, h1, h2, rfl, hnex⟩
        exact ⟨j, h1, h2, rfl, fun t ht htz => by
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact absurd ht0_z htz
          · exact hnex t ht' htz⟩
      | jnz c t e =>
        have hpos_nl : 1 ≤ ctrl.nextLbl.toNat := hwk.1
        have hlt_31 : ctrl.nextLbl.toNat + 1 < 2 ^ 31 :=
          lab_jnz_lt5 (by have hb := hwk.2.2.2; rw [List.map_cons, List.length_cons, hnd] at hb
                          exact hb) (nodeCount0_pos t) (nodeCount0_pos e)
                            (workTaskNodeCount0_ge_len rest)
        have hadd1 : (ctrl.nextLbl + 1).toNat = ctrl.nextLbl.toNat + 1 :=
          u32_add1_toNat (lt32_of_lt31_5 hlt_31)
        have hnz_lbl : ctrl.nextLbl ≠ 0 := fun hz =>
          Nat.not_lt.mpr hpos_nl (by rw [hz]; exact Nat.zero_lt_one)
        have hc : ls.ctrl =
            CtrlSt0.mk ctrl.fnIdx (ctrl.nextLbl + 1) (ctrl.lblSlots.push []) := by
          dsimp only [ls, regaStep0]; rw [hnd]; rfl
        have hw : ls.work =
            RegaTask0.mk 0 e cur.venv cur.lenv
              (releaseArg0 esc st0.vslot cur.venv ⟨st0.remUses, cur.freeSlots⟩ c).free
              cur.nextSlot ::
            RegaTask0.mk ctrl.nextLbl t cur.venv cur.lenv
              (releaseArg0 esc st0.vslot cur.venv ⟨st0.remUses, cur.freeSlots⟩ c).free
              cur.nextSlot :: rest := by
          dsimp only [ls, regaStep0]; rw [hnd]; rfl
        have hnin_rest : ctrl.nextLbl ∉ rest.filterMap fun x =>
            if x.lblId = 0 then none else some x.lblId := fun hm => by
          obtain ⟨q, hq, hqe⟩ := List.mem_filterMap.mp hm
          split at hqe
          · contradiction
          · rename_i hqnz
            exact Nat.lt_irrefl _ (Option.some.inj hqe ▸ (hrest_bnd q hq hqnz).2)
        have hr : LabOk0 (fun l => ∃ j : UInt32, 1 ≤ j.toNat ∧ j.toNat < ctrl.nextLbl.toNat ∧
            l = .loc fnIdx j ∧ ∀ q ∈ rest, q.lblId ≠ 0 → j ≠ q.lblId) ls.st.revDirs := by
          dsimp only [ls, regaStep0]; rw [hnd]
          dsimp only [stepJnzPush0, jnzBuildSt0, jnzWrapRes0, jnzPrep0]
          exact labOk0_cons_nonLab (fun _ hc => by cases hc)
            (labOk0_pushDRR0 _ _ _ _ (labOk0_emitLoadArg0 _ c _ _ hst0_lab))
        refine finish_ls (by rw [hc]; exact hfn)
          ⟨by rw [hc, hadd1]; exact Nat.le_trans hpos_nl (Nat.le_succ _),
           by rw [hw]; simp only [List.filterMap_cons, ↓reduceIte, hnz_lbl,
                List.nodup_cons]; exact ⟨hnin_rest, hrest_nodup⟩,
           fun q hq hqz => by
             rw [hw] at hq
             rcases List.mem_cons.mp hq with rfl | hq1
             · exact absurd rfl hqz
             · rcases List.mem_cons.mp hq1 with rfl | hq2
               · rw [hc, hadd1]; exact ⟨hpos_nl, Nat.lt_succ_self _⟩
               · have hb := hrest_bnd q hq2 hqz; rw [hc, hadd1]
                 exact ⟨hb.1, Nat.lt_succ_of_lt hb.2⟩,
           by rw [hc, hadd1, hw, List.map_cons, List.map_cons, List.length_cons, List.length_cons]
              exact lab_jnz_inv5 (by have hb := hwk.2.2.2
                                     rw [List.map_cons, List.length_cons, hnd] at hb; exact hb)⟩
          (by rw [hc, hadd1, hw, List.length_cons, List.length_cons, List.length_cons]
              exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_add_right _ _)) ?_
        rw [hc, hadd1, hw]
        refine labOk0_mono hr ?_
        rintro l ⟨j, h1, h2, rfl, hnex⟩
        refine ⟨j, h1, Nat.lt_succ_of_lt h2, rfl, fun q hq hqz => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq1
        · exact absurd rfl hqz
        · rcases List.mem_cons.mp hq1 with rfl | hq2
          · exact fun he => Nat.lt_irrefl _ (he ▸ h2)
          · exact hnex q hq2 hqz
      | group bodies k =>
        have hlt_gp : ctrl.nextLbl.toNat + bodies.length < 2 ^ 31 :=
          lab_grp_lt5 (by have hb := hwk.2.2.2; rw [List.map_cons, List.length_cons, hnd] at hb
                          exact hb)
            (blocksNodeCount0_ge_len bodies) (nodeCount0_pos k) (workTaskNodeCount0_ge_len rest)
        let gp0 : GroupPrepOut0 := ⟨cur.lenv, st0, ctrl, cur.freeSlots, cur.nextSlot, []⟩
        have hgp := regaPrepGroup0_labs bodies cur.venv gp0 hlt_gp hwk.1
          (fun _ hm => nomatch hm) List.nodup_nil
        dsimp only [gp0] at hgp
        let gp := regaPrepGroup0 bodies cur.venv gp0
        have hgp_fn : gp.ctrl.fnIdx = ctrl.fnIdx := hgp.1
        have hgp_nl : gp.ctrl.nextLbl.toNat = ctrl.nextLbl.toNat + bodies.length := hgp.2.1
        have hgp_rd : gp.st.revDirs = st0.revDirs := hgp.2.2.1
        have hgp_bnd : ∀ gm ∈ gp.metas, 1 ≤ gm.lbl.toNat ∧ gm.lbl.toNat < gp.ctrl.nextLbl.toNat :=
          hgp.2.2.2.1
        have hgp_nd : (gp.metas.map GroupMeta0.lbl).Nodup := hgp.2.2.2.2.1
        have hgp_mem :
            ∀ gm ∈ gp.metas, gm ∈ ([] : List GroupMeta0) ∨ ctrl.nextLbl.toNat ≤ gm.lbl.toNat :=
          hgp.2.2.2.2.2.1
        have hgp_len : gp.metas.length = bodies.length := by
          have := hgp.2.2.2.2.2.2.1; rw [List.length_nil, Nat.zero_add] at this; exact this
        have hgp_nc : workNodeCount0 (gp.metas.map GroupMeta0.body) = blocksNodeCount0 bodies := by
          have := hgp.2.2.2.2.2.2.2; rw [List.map_nil] at this; exact this
        have hc : ls.ctrl = gp.ctrl := by dsimp only [ls, regaStep0]; rw [hnd]; rfl
        have hs_rev : ls.st.revDirs = st0.revDirs := by
          dsimp only [ls, regaStep0]; rw [hnd]; exact hgp_rd
        let tasks := regaGroupTasks0 gp.metas gp.lenv gp.free gp.nxt
        let tK := RegaTask0.mk 0 k cur.venv gp.lenv gp.free gp.nxt
        have hw : ls.work = tK :: (tasks.reverse ++ rest) := by
          dsimp only [ls, regaStep0]; rw [hnd]
          dsimp only [stepGroupFinish0, groupEnqCont0, stepGroupPrep0]
          rw [regaEnqueueGroup0_eq]
        have hgm_nz : ∀ gm ∈ gp.metas, gm.lbl ≠ 0 := fun gm hm hz =>
          Nat.not_lt.mpr (hgp_bnd gm hm).1 (by rw [hz]; exact Nat.zero_lt_one)
        have hgm_ge : ∀ gm ∈ gp.metas, ctrl.nextLbl.toNat ≤ gm.lbl.toNat := fun gm hm =>
          (hgp_mem gm hm).elim (fun hm0 => nomatch hm0) id
        have hfm_tasks :
            tasks.reverse.filterMap (fun t => if t.lblId = 0 then none else some t.lblId) =
              (gp.metas.map GroupMeta0.lbl).reverse := by
          dsimp only [tasks]
          rw [list_filterMap_reverse, filterMap_regaGroupTasks0 gp.metas _ _ _ hgm_nz]
        have hnd_work :
            (ls.work.filterMap fun t => if t.lblId = 0 then none else some t.lblId).Nodup := by
          rw [hw, List.filterMap_cons]; simp only [tK, ↓reduceIte]
          rw [list_filterMap_append, hfm_tasks]
          refine List.nodup_append.mpr ⟨list_nodup_reverse hgp_nd, hrest_nodup, ?_⟩
          intro l hl1 l' hl2 he
          subst he; rw [List.mem_reverse] at hl1
          obtain ⟨gm, hgm_m, rfl⟩ := List.mem_map.mp hl1
          obtain ⟨q, hq_m, hqe⟩ := List.mem_filterMap.mp hl2
          split at hqe
          · contradiction
          · rename_i hqnz
            exact Nat.not_lt.mpr (hgm_ge gm hgm_m) (Option.some.inj hqe ▸ (hrest_bnd q hq_m hqnz).2)
        have hlen_tasks : tasks.length = bodies.length := by
          dsimp only [tasks, regaGroupTasks0]; rw [List.length_map, hgp_len]
        have hnc_tasks : workNodeCount0 (tasks.map RegaTask0.node) = blocksNodeCount0 bodies := by
          have hm : tasks.map RegaTask0.node = gp.metas.map GroupMeta0.body := by
            dsimp only [tasks, regaGroupTasks0]; simp only [List.map_map]; rfl
          rw [hm, hgp_nc]
        have hnc_ls : workNodeCount0 (ls.work.map RegaTask0.node) =
            nodeCount0 k + blocksNodeCount0 bodies + workNodeCount0 (rest.map RegaTask0.node) := by
          rw [hw, List.map_cons, List.map_append]; dsimp only [workNodeCount0, tK]
          rw [workNodeCount0_append, List.map_reverse, workNodeCount0_reverse,
            hnc_tasks, Nat.add_assoc]
        refine finish_ls (hc ▸ hgp_fn ▸ hfn)
          ⟨by rw [hc, hgp_nl]; exact Nat.le_trans hwk.1 (Nat.le_add_right _ _), hnd_work,
           fun q hq hqz => by
             rw [hw] at hq
             rcases List.mem_cons.mp hq with rfl | hq1
             · exact absurd rfl hqz
             · rcases List.mem_append.mp hq1 with hq2 | hq3
               · rw [List.mem_reverse] at hq2
                 obtain ⟨gm, hgm_m, rfl⟩ := mem_regaGroupTasks0 hq2
                 rw [hc]; exact hgp_bnd gm hgm_m
               · have hb := hrest_bnd q hq3 hqz; rw [hc, hgp_nl]
                 exact ⟨hb.1, Nat.lt_of_lt_of_le hb.2 (Nat.le_add_right _ _)⟩,
           by rw [hc, hgp_nl, hw, List.length_cons, List.length_append, List.length_reverse,
                hlen_tasks, ← hw, hnc_ls]
              exact lab_grp_inv5 (by have hb := hwk.2.2.2
                                     rw [List.map_cons, List.length_cons, hnd] at hb; exact hb)⟩
          (by rw [hc, hgp_nl, hw, List.length_cons, List.length_cons, List.length_append,
                List.length_reverse, hlen_tasks]
              exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_add_right _ _)) ?_
        rw [hc, hw, hs_rev]
        refine labOk0_mono hst0_lab ?_
        rintro l ⟨j, h1, h2, rfl, hnex⟩
        refine ⟨j, h1, hgp_nl.symm ▸ Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _), rfl,
          fun q hq hqz => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq1
        · exact absurd rfl hqz
        · rcases List.mem_append.mp hq1 with hq2 | hq3
          · rw [List.mem_reverse] at hq2
            obtain ⟨gm, hgm_m, rfl⟩ := mem_regaGroupTasks0 hq2
            exact fun he => Nat.not_lt.mpr (hgm_ge gm hgm_m) (congrArg UInt32.toNat he ▸ h2)
          · exact hnex q hq3 hqz

private theorem compileFn0_tail_labOk0 (fnIdx : UInt32) (fn : TFlatFn0) (r : RegaSt0)
    (nextLbl : UInt32) (hnl : nextLbl.toNat < 2 ^ 31)
    (hlab : LabOk0 (fun l => ∃ j : UInt32, 1 ≤ j.toNat ∧ j.toNat < nextLbl.toNat ∧
      l = .loc fnIdx j) r.revDirs) :
    let fSz := x64FrameSizeU0 r.maxSlots
    let body := (emitSpAdj0 true fSz []).reverse ++
      patchEpilogues0 fSz (revDirAux0 r.revDirs []) []
    LabOk0 (fun l => l = .sym fn.name ∨
      ∃ j : UInt32, 1 ≤ j.toNat ∧ j.toNat < 2 ^ 31 ∧ l = .loc fnIdx j)
      (.label (.sym fn.name) :: body) := by
  intro fSz body
  have hnl_sp : NoLab0 (emitSpAdj0 true fSz []) := noLab0_emitSpAdj0 true fSz noLab0_nil
  have hbody_lab : LabOk0 (fun l => ∃ j : UInt32, 1 ≤ j.toNat ∧ j.toNat < 2 ^ 31 ∧
      l = .loc fnIdx j) body := by
    refine labOk0_prepend_noLab (noLab0_reverse hnl_sp) ?_
    refine labOk0_patchEpilogues0 fSz ?_
    rw [revDirAux0_eq, List.append_nil]
    refine labOk0_reverse (labOk0_mono hlab ?_)
    rintro l ⟨j, h1, h2, rfl⟩
    exact ⟨j, h1, Nat.lt_trans h2 hnl, rfl⟩
  have hnin_sym : .label (.sym fn.name) ∉ body := fun hm => by
    obtain ⟨j, _, _, he⟩ := hbody_lab.2 (.sym fn.name) hm; cases he
  exact labOk0_cons_label hnin_sym (labOk0_mono hbody_lab (fun _ h => Or.inr h)) (Or.inl rfl)

private theorem compileFn0_labOk0_aux (fnIdx : UInt32) (fn : TFlatFn0) (esc uses0 : Array Nat)
    (hbd : nodeCount0 fn.body < 2 ^ 30) :
    let cap := Nat.add 32 (tyLenU0 fn.as 0).toNat
    let lblArr0 : Array (List UInt32) := (Array.emptyWithCapacity cap).push []
    let rega0 := RegaSt0.mk 0 0 (Array.emptyWithCapacity cap) uses0 []
    let ctrl0 := CtrlSt0.mk fnIdx 1 lblArr0
    let bl := bindEntryArgs0 fn.as 0 [] rega0
    let initTask := RegaTask0.mk 0 fn.body bl.venv [] bl.free bl.nxt
    let regaOut := (regaRunAux0 0x7fffffff esc bl.st ctrl0 [initTask]).1
    let fSz := x64FrameSizeU0 regaOut.maxSlots
    let bodyFwd := patchEpilogues0 fSz (revDirAux0 regaOut.revDirs []) []
    let dirs := revDirAux0 (emitSpAdj0 true fSz [.label (.sym fn.name)]) bodyFwd
    dirs[0]? = some (.label (.sym fn.name)) ∧
    LabOk0 (fun l => l = .sym fn.name ∨
      ∃ j : UInt32, 1 ≤ j.toNat ∧ j.toNat < 2 ^ 31 ∧ l = .loc fnIdx j) dirs := by
  intro cap lblArr0 rega0 ctrl0 bl initTask regaOut fSz bodyFwd dirs
  dsimp only [dirs, bodyFwd, fSz]
  rw [(emitSpAdj0_acc true fSz (Or.inl rfl) [.label (.sym fn.name)]).1,
    revDirAux0_eq, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.cons_append]
  refine ⟨List.getElem?_cons_zero, ?_⟩
  have hbl_nl : NoLab0 bl.st.revDirs := noLab0_bindEntryArgs0 fn.as 0 [] rega0 noLab0_nil
  have hwk0 : WorkLabInv0 ctrl0.nextLbl [initTask] :=
    ⟨Nat.le_refl _, by simp [initTask],
      fun t ht htz => by rcases List.mem_singleton.mp ht; exact absurd rfl htz,
      by dsimp only [ctrl0, initTask]
         rw [List.map_singleton, List.length_singleton]; dsimp only [workNodeCount0]
         rw [Nat.add_zero, UInt32.toNat_one, Nat.add_comm 1]
         exact Nat.add_lt_add_right (Nat.lt_trans hbd (by decide)) 1⟩
  have hrun := regaRunAux0_labInv fnIdx (nodeCount0 fn.body) 0x7fffffff esc bl.st
    ctrl0 [initTask]
    (by dsimp only [initTask]; rw [List.map_singleton]
        dsimp only [workNodeCount0]; exact Nat.add_zero _)
    (Nat.le_of_lt (Nat.lt_trans hbd (by decide))) rfl hwk0 (labOk0_clean hbl_nl)
  dsimp only at hrun
  exact compileFn0_tail_labOk0 fnIdx fn regaOut _ (by
    have hle := hrun.2.1; rw [List.length_singleton] at hle
    have h1 : ctrl0.nextLbl.toNat = 1 := rfl
    rw [h1, Nat.add_comm 1] at hle
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_iff_right.mp hle) (Nat.lt_trans hbd (by decide)))
    hrun.2.2.2

theorem compileFn0_labOk0 (fnIdx : UInt32) (fn : TFlatFn0) (hg : fn.okGuardsFull = true) :
    let dirs := (compileFn0 fnIdx fn).1
    dirs[0]? = some (.label (.sym fn.name)) ∧
    LabOk0 (fun l => l = .sym fn.name ∨
      ∃ j : UInt32, 1 ≤ j.toNat ∧ j.toNat < 2 ^ 31 ∧ l = .loc fnIdx j) dirs := by
  have hbd := TFlatFn0.okGuardsFull_boundsFitU32 hg
  simp only [TFlatFn0.boundsFitU32, Bool.and_eq_true, decide_eq_true_eq] at hbd
  dsimp only [compileFn0, compileFnFinish0]
  rw [← regaRunAux0_fst_eq_regaWorkLoop0]
  exact compileFn0_labOk0_aux fnIdx fn (compileFnPre0 fn).escaped (compileFnPre0 fn).uses
    hbd.1.2

end LeanQbe.T.Bootstrap0
