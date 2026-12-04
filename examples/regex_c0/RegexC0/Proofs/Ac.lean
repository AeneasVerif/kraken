module

public import RegexC0.Specs
import RegexC0.Lemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# `RegexC0.Proofs.Ac`: `rx_ac` satisfies `acSpec`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace RegexC0

open Std LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 RegexSpec
open scoped LeanQbe.T.FC

/-! ## Semantics of op-chains -/

/-- `op = 4` combines by `∨`, `op = 5` by `∧`. -/
private def opc (op : Nat) (P Q : Prop) : Prop := if op = 4 then P ∨ Q else P ∧ Q

/-- The unit of `opc op`. -/
private def opu (op : Nat) : Prop := op ≠ 4

/-- The op-fold of the terms of a list of nodes, at the word `w`. -/
private def chain (op : Nat) (d : Nat → RE) (w : List Char) (l : List Nat) : Prop :=
  l.foldr (fun x acc => opc op ((d x).lang w) acc) (opu op)

/-- What remains of a spine: nothing if `done = 1`, else the node `p`. -/
private def rem (op : Nat) (d : Nat → RE) (w : List Char) (done p : Nat) : Prop :=
  if done = 1 then opu op else (d p).lang w

/-- The first `k` words of the buffer, as node ids. -/
private def emitted (tb : List (BitVec 64)) (k : Nat) : List Nat := (List.range k).map (wd tb)

private theorem L1 {o : Nat} {E A B x A' : Prop} (h : A ↔ opc o x A') :
    (opc o E (opc o A B) ↔ opc o (opc o E x) (opc o A' B)) := by
  unfold opc at *; by_cases ho : o = 4 <;> simp only [ho, ↓reduceIte] at * <;> rw [h] <;> grind

private theorem L2 {o : Nat} {E A B x B' : Prop} (h : B ↔ opc o x B') :
    (opc o E (opc o A B) ↔ opc o (opc o E x) (opc o A B')) := by
  unfold opc at *; by_cases ho : o = 4 <;> simp only [ho, ↓reduceIte] at * <;> rw [h] <;> grind

private theorem L3 {o : Nat} {E A B x A' B' : Prop} (ha : A ↔ opc o x A') (hb : B ↔ opc o x B') :
    (opc o E (opc o A B) ↔ opc o (opc o E x) (opc o A' B')) := by
  unfold opc at *; by_cases ho : o = 4 <;> simp only [ho, ↓reduceIte] at * <;> rw [ha, hb] <;> grind

private theorem opc_unit (o : Nat) (P : Prop) : opc o P (opu o) ↔ P := by
  unfold opc opu; by_cases ho : o = 4 <;> simp [ho]

private theorem opc_unit_left (o : Nat) (P : Prop) : opc o (opu o) P ↔ P := by
  unfold opc opu; by_cases ho : o = 4 <;> simp [ho]

private theorem chain_append (o : Nat) (d : Nat → RE) (w : List Char) (l : List Nat) (x : Nat) :
    chain o d w (l ++ [x]) ↔ opc o (chain o d w l) ((d x).lang w) := by
  induction l with
  | nil =>
    simp only [chain, List.nil_append, List.foldr_cons, List.foldr_nil];
        rw [opc_unit, opc_unit_left]
  | cons y l ih =>
    simp only [chain, List.cons_append, List.foldr_cons] at *
    rw [ih]; unfold opc; by_cases ho : o = 4 <;> simp only [ho, ↓reduceIte] <;> grind

private theorem emitted_set (tb : List (BitVec 64)) (k : Nat) (v : BitVec 64) (hk : k < tb.length) :
    emitted (tb.set k v) (k + 1) = emitted tb k ++ [v.toNat] := by
  simp only [emitted, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left; intro i hi
    rw [List.mem_range] at hi
    simp only [wd, List.getD_eq_getElem?_getD, List.getElem?_set]; simp [Nat.ne_of_gt hi]
  · simp [wd, List.getD_eq_getElem?_getD, hk]

private theorem wd_set_ne (tb : List (BitVec 64)) (k j : Nat) (v : BitVec 64) (h : j ≠ k) :
    wd (tb.set k v) j = wd tb j := by
  simp only [wd, List.getD_eq_getElem?_getD, List.getElem?_set]; simp [Ne.symm h]

private theorem wd_set_eq (tb : List (BitVec 64)) (k : Nat) (v : BitVec 64) (hk : k < tb.length) :
    wd (tb.set k v) k = v.toNat := by
  simp [wd, List.getD_eq_getElem?_getD, hk]

/-- Setting the `oom` flag. -/
private theorem set_oom {cx : RxCtx} {ws hts : List (BitVec 64)} (hinv : Inv cx ws hts) :
    Inv { cx with h := { cx.h with oom := 1#64 } } ws hts ∧
      Grows cx ws { cx with h := { cx.h with oom := 1#64 } } ws ∧
      oomOf { cx with h := { cx.h with oom := 1#64 } } ≠ 0 ∧
      nOf { cx with h := { cx.h with oom := 1#64 } } = nOf cx :=
  ⟨⟨hinv.arena, hinv.htlen, hinv.hmask_lt, hinv.cmask_lt, hinv.tcap_lt, hinv.kcap_lt⟩,
    ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ => by simp [oomOf]⟩, by simp [oomOf], rfl⟩

/-- What one spine step yields: `ea` and the rest `(na, ma)` of the spine of `p`. -/
private def JI (ws : List (BitVec 64)) (n o p ea na ma : Nat) : Prop :=
  ma ≤ 1 ∧ ea < n ∧ na < n ∧ (ma = 0 → na < p) ∧
    ∀ w, (den ws p).lang w ↔ opc o ((den ws ea).lang w) (rem o (den ws) w ma na)

private theorem JI_leaf (ws : List (BitVec 64)) (n o p : Nat) (hp : p < n) (h2 : 2 ≤ n) :
    JI ws n o p p 0 1 := by
  refine ⟨by omega, hp, by omega, by omega, fun w => ?_⟩
  simp only [rem, ↓reduceIte]; exact (opc_unit _ _).symm

private theorem JI_node {cx : RxCtx} {ws hts : List (BitVec 64)} (hinv : Inv cx ws hts) {o p : Nat}
    (hp : p < nOf cx) (ho : o = 4 ∨ o = 5) (ht : wd ws (4 * p) = o) :
    JI ws (nOf cx) o p (wd ws (4 * p + 1)) (wd ws (4 * p + 2)) 0 := by
  have hok := hinv.arena.nodes p hp
  have hb := hok.bin (by omega)
  refine ⟨by omega, by omega, by omega, fun _ => hb.2, fun w => ?_⟩
  rw [den_of_record ws p hok, ht]
  simp only [rem, Nat.zero_ne_one, ↓reduceIte]
  rcases ho with rfl | rfl <;> simp [nodeRE, opc, RE.lang]

private theorem ld_wd (ws : List (BitVec 64)) {e i : Nat} (h : e < ws.length) (he : e = i) :
    ws[e].toNat = wd ws i := by
  subst he; simp [wd, List.getD_eq_getElem?_getD, h]

private theorem idx4 (p : BitVec 64) (h : p.toNat < 2 ^ 40) :
    4 % 2 ^ 64 * p.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = 4 * p.toNat := by omega

private theorem idx41 (p : BitVec 64) (h : p.toNat < 2 ^ 40) :
    ((4#64 * p + 1#64) * 8#64).toNat / 8 = 4 * p.toNat + 1 := by bv_omega

private theorem idx42 (p : BitVec 64) (h : p.toNat < 2 ^ 40) :
    ((4#64 * p + 2#64) * 8#64).toNat / 8 = 4 * p.toNat + 2 := by bv_omega

private theorem rem_zero (o : Nat) (d : Nat → RE) (w : List Char) (p : Nat) :
    rem o d w 0 p ↔ (d p).lang w := by simp [rem]

private theorem mul_cases (m x : Nat) (h : m ≤ 1) : (1 - m) * x = if m = 0 then x else 0 := by
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp

private theorem idxk (k : BitVec 64) (h : k.toNat < 2 ^ 40) : (k * 8#64).toNat / 8 = k.toNat := by
  bv_omega

private theorem emit_aux {n : Nat} {tbs' : List (BitVec 64)} {k x : BitVec 64}
    (hkl : k.toNat < tbs'.length) (hlen : tbs'.length < 2 ^ 40) (hx : x.toNat < n)
    (hel : ∀ i, i < k.toNat → wd tbs' i < n) :
    (k + 1).toNat = k.toNat + 1 ∧
      (∀ i, i < (k + 1).toNat → wd (tbs'.set ((k * 8#64).toNat / 8) x) i < n) ∧
      emitted (tbs'.set ((k * 8#64).toNat / 8) x) (k + 1).toNat = emitted tbs' k.toNat ++
          [x.toNat] := by
  have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
  rw [idxk k (by omega), hk1]
  refine ⟨rfl, fun i hi => ?_, emitted_set _ _ _ hkl⟩
  by_cases hik : i = k.toNat
  · subst hik; rw [wd_set_eq _ _ _ hkl]; exact hx
  · rw [wd_set_ne _ _ _ _ hik]; exact hel i (by omega)

/-- Emit the head of the spine of `pa`. -/
private theorem emitA {o n : Nat} {ws tbs' : List (BitVec 64)} {L : List Char → Prop}
    {k ea na ma pa pb da db : BitVec 64}
    (hkl : k.toNat < tbs'.length) (hlen : tbs'.length < 2 ^ 40)
    (hel : ∀ i, i < k.toNat → wd tbs' i < n) (hja : JI ws n o pa.toNat ea.toNat na.toNat ma.toNat)
    (hda : da.toNat = 0)
    (hsem : ∀ w, L w ↔ opc o (chain o (den ws) w (emitted tbs' k.toNat))
      (opc o (rem o (den ws) w da.toNat pa.toNat) (rem o (den ws) w db.toNat pb.toNat))) :
    (k + 1).toNat = k.toNat + 1 ∧
      (∀ i, i < (k + 1).toNat → wd (tbs'.set ((k * 8#64).toNat / 8) ea) i < n) ∧
      ∀ w, L w ↔ opc o (chain o (den ws) w (emitted (tbs'.set ((k * 8#64).toNat / 8) ea)
          (k + 1).toNat))
        (opc o (rem o (den ws) w ma.toNat na.toNat) (rem o (den ws) w db.toNat pb.toNat)) := by
  obtain ⟨hk1, hel', hem⟩ := emit_aux hkl hlen hja.2.1 hel
  refine ⟨hk1, hel', fun w => ?_⟩
  rw [hem, chain_append, hsem w, hda]
  exact L1 ((rem_zero _ _ _ _).trans (hja.2.2.2.2 w))

/-- Emit the head of the spine of `pb`. -/
private theorem emitB {o n : Nat} {ws tbs' : List (BitVec 64)} {L : List Char → Prop}
    {k eb nb mb pa pb da db : BitVec 64}
    (hkl : k.toNat < tbs'.length) (hlen : tbs'.length < 2 ^ 40)
    (hel : ∀ i, i < k.toNat → wd tbs' i < n) (hjb : JI ws n o pb.toNat eb.toNat nb.toNat mb.toNat)
    (hdb : db.toNat = 0)
    (hsem : ∀ w, L w ↔ opc o (chain o (den ws) w (emitted tbs' k.toNat))
      (opc o (rem o (den ws) w da.toNat pa.toNat) (rem o (den ws) w db.toNat pb.toNat))) :
    (k + 1).toNat = k.toNat + 1 ∧
      (∀ i, i < (k + 1).toNat → wd (tbs'.set ((k * 8#64).toNat / 8) eb) i < n) ∧
      ∀ w, L w ↔ opc o (chain o (den ws) w (emitted (tbs'.set ((k * 8#64).toNat / 8) eb)
          (k + 1).toNat))
        (opc o (rem o (den ws) w da.toNat pa.toNat) (rem o (den ws) w mb.toNat nb.toNat)) := by
  obtain ⟨hk1, hel', hem⟩ := emit_aux hkl hlen hjb.2.1 hel
  refine ⟨hk1, hel', fun w => ?_⟩
  rw [hem, chain_append, hsem w, hdb]
  exact L2 ((rem_zero _ _ _ _).trans (hjb.2.2.2.2 w))

/-- Emit the common head of both spines. -/
private theorem emitAB {o n : Nat} {ws tbs' : List (BitVec 64)} {L : List Char → Prop}
    {k ea na ma eb nb mb pa pb da db : BitVec 64}
    (hkl : k.toNat < tbs'.length) (hlen : tbs'.length < 2 ^ 40)
    (hel : ∀ i, i < k.toNat → wd tbs' i < n) (hja : JI ws n o pa.toNat ea.toNat na.toNat ma.toNat)
    (hjb : JI ws n o pb.toNat eb.toNat nb.toNat mb.toNat) (hab : eb = ea)
    (hda : da.toNat = 0) (hdb : db.toNat = 0)
    (hsem : ∀ w, L w ↔ opc o (chain o (den ws) w (emitted tbs' k.toNat))
      (opc o (rem o (den ws) w da.toNat pa.toNat) (rem o (den ws) w db.toNat pb.toNat))) :
    (k + 1).toNat = k.toNat + 1 ∧
      (∀ i, i < (k + 1).toNat → wd (tbs'.set ((k * 8#64).toNat / 8) ea) i < n) ∧
      ∀ w, L w ↔ opc o (chain o (den ws) w (emitted (tbs'.set ((k * 8#64).toNat / 8) ea)
          (k + 1).toNat))
        (opc o (rem o (den ws) w ma.toNat na.toNat) (rem o (den ws) w mb.toNat nb.toNat)) := by
  subst hab
  obtain ⟨hk1, hel', hem⟩ := emit_aux hkl hlen hja.2.1 hel
  refine ⟨hk1, hel', fun w => ?_⟩
  rw [hem, chain_append, hsem w, hda, hdb]
  exact L3 ((rem_zero _ _ _ _).trans (hja.2.2.2.2 w)) ((rem_zero _ _ _ _).trans (hjb.2.2.2.2 w))

private theorem nodeRE_opc {o : Nat} (ho : o = 4 ∨ o = 5) (x y : Nat) (d : Nat → RE)
    (w : List Char) : (nodeRE o x y d).lang w ↔ opc o ((d x).lang w) ((d y).lang w) := by
  rcases ho with rfl | rfl <;> simp [nodeRE, opc, RE.lang]

private theorem idxkm1 (k : BitVec 64) (h0 : 0 < k.toNat) (h : k.toNat < 2 ^ 40) :
    ((k - 1#64) * 8#64).toNat / 8 = k.toNat - 1 := by bv_omega

private theorem chain_single (o : Nat) (d : Nat → RE) (w : List Char) (x : Nat) :
    chain o d w [x] ↔ (d x).lang w := by
  simp only [chain, List.foldr_cons, List.foldr_nil]; exact opc_unit _ _

private theorem chain_range'_pred (o : Nat) (d : Nat → RE) (w : List Char) (T : List (BitVec 64))
    (j K : Nat) (hj : 0 < j) (hjK : j ≤ K) :
    chain o d w ((List.range' (j - 1) (K - (j - 1))).map (wd T)) ↔
      opc o ((d (wd T (j - 1))).lang w) (chain o d w ((List.range' j (K - j)).map (wd T))) := by
  have : K - (j - 1) = (K - j) + 1 := by omega
  rw [this, List.range'_succ, show j - 1 + 1 = j by omega]
  simp only [chain, List.map_cons, List.foldr_cons]

public theorem rx_ac_wp (Γ : Env) (hNode : Γ.Has "rx_node" nodeSpec) :
    ∀ xs m Q X, acSpec xs m Q X → Func.wp Γ rx_ac_body xs m Q X := by
  rintro ⟨c, op, a, b, ⟨⟩⟩ mem Q X
    ⟨cx, ws, hts, tbs, R, hinv, htbl, hop, ha, hb, hm, hQ⟩
  have h0 := den_zero hinv.arena
  have hwl := hinv.arena.len
  have hcap := hinv.arena.cap_lt
  have hncap := hinv.arena.le_cap
  have htcap := hinv.tcap_lt
  have hn2 := hinv.arena.two_le
  have hz : (0#64).toNat < nOf cx := by simp; omega
  unfold Func.wp rx_ac_body
  sym =>
    fsteps_nogrp
    · tactic =>
        subst hc
        exact hQ a cx ws hts tbs mem hinv (Grows.refl _ _) rfl ha (fun _ => by
          change (den ws a.toNat).Equiv (nodeRE op.toNat a.toNat a.toNat (den ws))
          rcases hop with h | h <;> rw [h]
          · exact (alt_self _).symm
          · exact (inter_self _).symm) hm
    · ftactic =>
        refine wp_join_group (ts := []) (fun _ ml => ml = mem) (fun J _ ml hi => ?_)
            (fun J hJ => ?_)
        · subst ml
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := []) (fun _ ml => ml = mem) (fun J _ ml hi => ?_)
                  (fun J hJ => ?_)
              · subst ml
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_loop_inv (ts := [i64, i64, i64, i64, i64])
                      (fun (k, pa, pb, da, db, ()) ml => ∃ tbs' : List (BitVec 64),
                        tbs'.length = tbs.length ∧
                        ctxMem c cx ws hts (array64 cx.tb tbs' ⋆ R) ml ∧
                        k.toNat ≤ tcapOf cx ∧ da.toNat ≤ 1 ∧ db.toNat ≤ 1 ∧
                        (da.toNat + db.toNat ≠ 0 → 0 < k.toNat) ∧
                        pa.toNat < nOf cx ∧ pb.toNat < nOf cx ∧
                        (∀ i, i < k.toNat → wd tbs' i < nOf cx) ∧
                        ∀ w, (opc op.toNat ((den ws a.toNat).lang w) ((den ws b.toNat).lang w) ↔
                          opc op.toNat (chain op.toNat (den ws) w (emitted tbs' k.toNat))
                            (opc op.toNat (rem op.toNat (den ws) w da.toNat pa.toNat)
                              (rem op.toNat (den ws) w db.toNat pb.toNat))))
                      (fun (_, pa, pb, da, db, ()) _ =>
                        (1 - da.toNat) * (pa.toNat + 1) + (1 - db.toNat) * (pb.toNat + 1))
                      (fun J' hJ' => ?_) (fun J' (k, pa, pb, da, db, ()) ml hi ih => ?_)
                    · sym =>
                        fsteps
                        tactic =>
                          refine ⟨tbs, rfl, hm, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
                            fun h => absurd rfl h, ha, hb, fun i hi => absurd hi
                                (Nat.not_lt_zero _),
                            fun w => ?_⟩
                          show _ ↔ opc op.toNat (chain op.toNat (den ws) w (emitted tbs 0))
                            (opc op.toNat (rem op.toNat (den ws) w 0 a.toNat)
                                (rem op.toNat (den ws) w 0 b.toNat))
                          simp only [emitted, List.range_zero, List.map_nil, chain,
                              List.foldr_nil, rem_zero]
                          exact (opc_unit_left _ _).symm
                    · obtain ⟨tbs', htl', hml, hk, hda, hdb, hk0, hpa, hpb, hel, hsem⟩ := hi
                      have hpa40 : pa.toNat < 2 ^ 40 := by omega
                      have hpb40 : pb.toNat < 2 ^ 40 := by omega
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            rename_i m' hmem
                            obtain ⟨i1, g1, o1, n1⟩ := set_oom hinv
                            exact hQ 0#64 _ ws hts tbs' m' i1 g1 htl' (by rw [n1]; exact hz)
                              (fun h => absurd h o1) (by framecalc)
                        · ftactic =>
                            have hkl : k.toNat < tbs'.length := by unfold tcapOf at htbl; omega
                            rename_i hlt
                            have hdd : da.toNat + db.toNat < 2 := by
                              have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl
                              omega
                            refine wp_join_group (ts := [i64, i64, i64])
                              (fun (ea, na, ma, ()) ml' => ml' = ml ∧
                                JI ws (nOf cx) op.toNat pa.toNat ea.toNat na.toNat ma.toNat)
                              (fun J2 (ea, na, ma, ()) ml2 hj => ?_) (fun J2 hJ2 => ?_)
                            · obtain ⟨rfl, hja⟩ := hj
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_join_group (ts := [i64, i64, i64])
                                    (fun (eb, nb, mb, ()) ml' => ml' = ml2 ∧
                                      JI ws (nOf cx) op.toNat pb.toNat eb.toNat nb.toNat mb.toNat)
                                    (fun J3 (eb, nb, mb, ()) ml3 hj => ?_) (fun J3 hJ3 => ?_)
                                  · obtain ⟨rfl, hjb⟩ := hj
                                    sym =>
                                      fsteps
                                      · tactic =>
                                          have := hja.1; have := hja.2.2.2.1; have := hjb.1;
                                              have := hjb.2.2.2.1
                                          simp only [mul_cases _ _ hja.1, mul_cases _ _ hda,
                                            mul_cases _ _ hdb]
                                          repeat' split
                                          all_goals bv_omega
                                      · tactic =>
                                          rename_i m' pk hpkeq hpk hmem
                                          have hda0 : da.toNat = 0 := by bv_omega
                                          obtain ⟨hk1, hel', hsem'⟩ := emitA
                                              (L := fun w => opc op.toNat ((den ws a.toNat).lang w)
                                              ((den ws b.toNat).lang w))
                                            hkl (by omega) hel hja hda0 hsem
                                          subst hpkeq
                                          exact ⟨_, by simp [htl'], by framecalc, by omega, hja.1,
                                              hdb, fun _ => by omega, hja.2.2.1, hpb,
                                            hel', hsem'⟩
                                      · tactic =>
                                          have := hja.1; have := hja.2.2.2.1; have := hjb.1;
                                              have := hjb.2.2.2.1
                                          simp only [mul_cases _ _ hjb.1, mul_cases _ _ hda,
                                            mul_cases _ _ hdb]
                                          repeat' split
                                          all_goals bv_omega
                                      · tactic =>
                                          rename_i m' pk hpkeq hpk hmem
                                          have hdb0 : db.toNat = 0 := by bv_omega
                                          obtain ⟨hk1, hel', hsem'⟩ := emitB
                                              (L := fun w => opc op.toNat ((den ws a.toNat).lang w)
                                              ((den ws b.toNat).lang w))
                                            hkl (by omega) hel hjb hdb0 hsem
                                          subst hpkeq
                                          exact ⟨_, by simp [htl'], by framecalc, by omega, hda,
                                              hjb.1, fun _ => by omega, hpa, hjb.2.2.1,
                                            hel', hsem'⟩
                                      · tactic =>
                                          have := hja.1; have := hja.2.2.2.1; have := hjb.1;
                                              have := hjb.2.2.2.1
                                          simp only [mul_cases _ _ hja.1, mul_cases _ _ hda,
                                            mul_cases _ _ hdb]
                                          repeat' split
                                          all_goals bv_omega
                                      · tactic =>
                                          rename_i m' pk hpkeq hpk hmem
                                          have hda0 : da.toNat = 0 := by bv_omega
                                          obtain ⟨hk1, hel', hsem'⟩ := emitA
                                              (L := fun w => opc op.toNat ((den ws a.toNat).lang w)
                                              ((den ws b.toNat).lang w))
                                            hkl (by omega) hel hja hda0 hsem
                                          subst hpkeq
                                          exact ⟨_, by simp [htl'], by framecalc, by omega, hja.1,
                                              hdb, fun _ => by omega, hja.2.2.1, hpb,
                                            hel', hsem'⟩
                                      · tactic =>
                                          have := hja.1; have := hja.2.2.2.1; have := hjb.1;
                                              have := hjb.2.2.2.1
                                          simp only [mul_cases _ _ hjb.1, mul_cases _ _ hda,
                                            mul_cases _ _ hdb]
                                          repeat' split
                                          all_goals bv_omega
                                      · tactic =>
                                          rename_i m' pk hpkeq hpk hmem
                                          have hdb0 : db.toNat = 0 := by bv_omega
                                          obtain ⟨hk1, hel', hsem'⟩ := emitB
                                              (L := fun w => opc op.toNat ((den ws a.toNat).lang w)
                                              ((den ws b.toNat).lang w))
                                            hkl (by omega) hel hjb hdb0 hsem
                                          subst hpkeq
                                          exact ⟨_, by simp [htl'], by framecalc, by omega, hda,
                                              hjb.1, fun _ => by omega, hpa, hjb.2.2.1,
                                            hel', hsem'⟩
                                      · tactic =>
                                          have := hja.1; have := hja.2.2.2.1; have := hjb.1;
                                              have := hjb.2.2.2.1
                                          simp only [mul_cases _ _ hja.1, mul_cases _ _ hjb.1,
                                              mul_cases _ _ hda,
                                            mul_cases _ _ hdb]
                                          repeat' split
                                          all_goals bv_omega
                                      · tactic =>
                                          rename_i m' pk hpkeq hpk hmem
                                          have hda0 : da.toNat = 0 := by bv_omega
                                          have hdb0 : db.toNat = 0 := by bv_omega
                                          have hab : eb = ea := by bv_omega
                                          obtain ⟨hk1, hel', hsem'⟩ := emitAB
                                              (L := fun w => opc op.toNat ((den ws a.toNat).lang w)
                                              ((den ws b.toNat).lang w))
                                            hkl (by omega) hel hja hjb hab hda0 hdb0 hsem
                                          subst hpkeq
                                          exact ⟨_, by simp [htl'], by framecalc, by omega, hja.1,
                                              hjb.1, fun _ => by omega, hja.2.2.1, hjb.2.2.1,
                                            hel', hsem'⟩
                                  · sym =>
                                      fsteps
                                      · tactic =>
                                          have ht := congrArg BitVec.toNat hc
                                          rw [ld_wd ws (by rw [idx4 pb hpb40]; omega)
                                              (idx4 pb hpb40)] at ht
                                          rw [ld_wd ws (by rw [idx41 pb hpb40]; omega)
                                              (idx41 pb hpb40),
                                            ld_wd ws (by rw [idx42 pb hpb40]; omega)
                                                (idx42 pb hpb40)]
                                          exact ⟨rfl, JI_node hinv hpb hop ht⟩
                                      · tactic => exact ⟨rfl, JI_leaf ws _ _ _ hpb hn2⟩
                            · sym =>
                                fsteps
                                · tactic =>
                                    have ht := congrArg BitVec.toNat hc
                                    rw [ld_wd ws (by rw [idx4 pa hpa40]; omega)
                                        (idx4 pa hpa40)] at ht
                                    rw [ld_wd ws (by rw [idx41 pa hpa40]; omega) (idx41 pa hpa40),
                                      ld_wd ws (by rw [idx42 pa hpa40]; omega) (idx42 pa hpa40)]
                                    exact ⟨rfl, JI_node hinv hpa hop ht⟩
                                · tactic => exact ⟨rfl, JI_leaf ws _ _ _ hpa hn2⟩
                        · ftactic =>
                            have hd1 : da.toNat = 1 := by
                              have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl
                              omega
                            have hdb1 : db.toNat = 1 := by
                              have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl
                              omega
                            have hK : 0 < k.toNat := hk0 (by omega)
                            have hK40 : k.toNat < 2 ^ 40 := by omega
                            have hsemF : ∀ w, opc op.toNat ((den ws a.toNat).lang w)
                                ((den ws b.toNat).lang w) ↔
                                chain op.toNat (den ws) w (emitted tbs' k.toNat) := fun w => by
                              rw [hsem w, hd1, hdb1]
                              simp only [rem, ↓reduceIte]
                              rw [opc_unit, opc_unit]
                            refine wp_loop_inv (ts := [i64, i64])
                              (fun (acc, j, ()) ml' => ∃ (cx' : RxCtx)
                                  (ws' hts' : List (BitVec 64)),
                                Inv cx' ws' hts' ∧ Grows cx ws cx' ws' ∧
                                j.toNat < k.toNat ∧ acc.toNat < nOf cx' ∧
                                (oomOf cx' = 0 → ∀ w, (den ws' acc.toNat).lang w ↔
                                  chain op.toNat (den ws) w
                                    ((List.range' j.toNat (k.toNat - j.toNat)).map (wd tbs'))) ∧
                                ctxMem c cx' ws' hts' (array64 cx.tb tbs' ⋆ R) ml')
                              (fun (_, j, ()) _ => j.toNat) (fun J4 hJ4 => ?_)
                              (fun J4 (acc, j, ()) ml4 hi ih => ?_)
                            · sym =>
                                fsteps
                                tactic =>
                                  have hk1 : (k - 1).toNat = k.toNat - 1 := by bv_omega
                                  have hidx : ((k - 1#64) * 8#64).toNat / 8 < tbs'.length := by
                                    rw [idxkm1 k hK hK40]; omega
                                  have hx : tbs'[((k - 1#64) * 8#64).toNat / 8].toNat = wd tbs'
                                      (k.toNat - 1) :=
                                    ld_wd tbs' hidx (idxkm1 k hK hK40)
                                  rw [hx, hk1]
                                  refine ⟨cx, ws, hts, hinv, Grows.refl _ _, by omega, hel
                                      _ (by omega),
                                    fun _ w => ?_, hml⟩
                                  rw [show k.toNat - (k.toNat - 1) = 1 by omega]
                                  exact (chain_single _ _ _ _).symm
                            · obtain ⟨cx', ws', hts', hinv', hgr, hjk, hacc, hsem2, hml4⟩ := hi
                              clear hm hml
                              sym =>
                                fsteps
                                · ftactic =>
                                    have hj0 : 0 < j.toNat := hc
                                    have hj40 : j.toNat < 2 ^ 40 := by omega
                                    have hidxj : ((j - 1#64) * 8#64).toNat / 8 < tbs'.length := by
                                      rw [idxkm1 j hj0 hj40]; omega
                                    have hxj : tbs'[((j - 1#64) * 8#64).toNat / 8].toNat = wd tbs'
                                        (j.toNat - 1) :=
                                      ld_wd tbs' hidxj (idxkm1 j hj0 hj40)
                                    have hxn : wd tbs' (j.toNat - 1) < nOf cx := hel _ (by omega)
                                    refine wp_call_of_spec _ _ (hNode _ _ _ _
                                      ⟨cx', ws', hts', array64 cx.tb tbs' ⋆ R, hinv', ?_, ?_,
                                          ?_, ?_, ?_, ?_⟩)
                                    · show 2 ≤ op.toNat; omega
                                    · show op.toNat ≤ 7; omega
                                    · intro _
                                      show tbs'[((j - 1#64) * 8#64).toNat / 8].toNat < nOf cx' ∧
                                          acc.toNat < nOf cx'
                                      rw [hxj]; exact ⟨Nat.lt_of_lt_of_le hxn hgr.n_le, hacc⟩
                                    · intro h
                                      change op.toNat = 6 ∨ op.toNat = 7 at h
                                      exfalso; omega
                                    · exact hml4
                                    · intro k' cx'' ws'' hts'' m' hinv'' hgr' hk' hden hm'
                                      dsimp only
                                      sym =>
                                        fsteps
                                        · tactic => bv_omega
                                        · tactic =>
                                            have hj1 : (j - 1).toNat = j.toNat - 1 := by bv_omega
                                            rw [hj1]
                                            refine ⟨cx'', ws'', hts'', hinv'', hgr.trans hgr',
                                                by omega, hk',
                                              fun h0 w => ?_, hm'⟩
                                            have h0' : oomOf cx' = 0 := by
                                              rcases Nat.eq_zero_or_pos (oomOf cx') with h | h
                                              · exact h
                                              · exact absurd h0 (hgr'.oom (by omega))
                                            have hd' := hden h0
                                            change den ws'' k'.toNat = nodeRE op.toNat
                                              tbs'[((j - 1#64) * 8#64).toNat / 8].toNat acc.toNat
                                                  (den ws') at hd'
                                            rw [hd', nodeRE_opc hop, hsem2 h0' w, hxj, hgr.den hxn,
                                              chain_range'_pred _ _ _ _ _ _ hj0 (by omega)]
                                · tactic =>
                                    have hj0 : j.toNat = 0 := by
                                      have : BitVec.toNat (0 : BitVec 64) = 0 := rfl
                                      omega
                                    refine hQ acc cx' ws' hts' tbs' ml4 hinv' hgr htl' hacc
                                        (fun h0 w => ?_)
                                      (by rw [hgr.tb]; exact hml4)
                                    change (den ws' acc.toNat).lang w ↔
                                      (nodeRE op.toNat a.toNat b.toNat (den ws)).lang w
                                    rw [hsem2 h0 w, nodeRE_opc hop, hsemF, hj0,
                                        Nat.sub_zero, emitted,
                                      ← List.range_eq_range']
              · sym =>
                  fsteps
                  · tactic =>
                      rename_i hop5
                      subst hop5 hc
                      exact hQ 0#64 cx ws hts tbs mem hinv (Grows.refl _ _) rfl hz (fun _ => by
                        change (den ws 0).Equiv (RE.inter (den ws 0) (den ws b.toNat))
                        rw [h0]; exact (inter_empty_left _).symm) hm
                  · tactic =>
                      rename_i hop5 _
                      subst hop5 hc
                      exact hQ 0#64 cx ws hts tbs mem hinv (Grows.refl _ _) rfl hz (fun _ => by
                        change (den ws 0).Equiv (RE.inter (den ws a.toNat) (den ws 0))
                        rw [h0]; exact (inter_empty_right _).symm) hm
                  all_goals tactic => rfl
        · sym =>
            fsteps
            · tactic =>
                rename_i hop4
                subst hop4 hc
                exact hQ b cx ws hts tbs mem hinv (Grows.refl _ _) rfl hb (fun _ => by
                  change (den ws b.toNat).Equiv (RE.alt (den ws 0) (den ws b.toNat))
                  rw [h0]; exact (alt_empty_left _).symm) hm
            · tactic =>
                rename_i hop4 _
                subst hop4 hc
                exact hQ a cx ws hts tbs mem hinv (Grows.refl _ _) rfl ha (fun _ => by
                  change (den ws a.toNat).Equiv (RE.alt (den ws a.toNat) (den ws 0))
                  rw [h0]; exact (alt_empty_right _).symm) hm
            all_goals tactic => rfl

end RegexC0
