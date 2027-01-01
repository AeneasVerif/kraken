module

public import LeanQbe.T.Bootstrap0.Sound0Part5

/-!
# Bootstrap Stage B (`Sound0Part6`): `astUses0` & Lockstep `PrePass0` ↔ `Rega0`

Establishes:
1. Total subtree occurrence counts (`astUses0`), congruence (`astUses0_congr`), and exact
   zero/spine-equivalence for non-escaped variables (`preRunAux0_no_esc_uses`,
   `compileFnPre0_no_esc_uses`).
2. `SlotPoolInv0` & step specifications for `allocSlot0`, `releaseArg0`, `releaseArgs0`,
   `relNodeArgs0`, `bindOneSlot0`, `bindRetsN0`, `bindEntryArgs0`, `slotsOfVids0`, and
   `bindBlockParams0`.
3. Full lockstep `PrePass0` ↔ `Rega0` worklist invariant (`LblInfo0`, `LiveInTask0`, `TaskSlotOk0`,
   `RegaStepInv0`, `regaRunAux0_lockstep`, `compileFn0_maxSlots_lt`) showing `compileFn0`
   never overflows `UInt32` slot/vid/label bounds and preserves distinctness of live, free, and
   `.group` block target slots under `fn.okGuardsFull = true`
   (x64-only `Compiler0` verification targeting `LeanQbe.T.Amd64.ScalarTarg` via `Sound0Part1`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Bootstrap0

open LeanQbe.T
open Kraken.X64

private theorem lt32_of_lt31_6 {x : Nat} (h : x < 2 ^ 31) : x < 2 ^ 32 :=
  Nat.lt_trans h (by decide)

private theorem lt32_of_bit6 {x : Nat} (h : x = 0 ∨ x = 1) : x < 2 ^ 32 :=
  h.elim (fun h0 => h0 ▸ (by decide)) (fun h1 => h1 ▸ (by decide))

private theorem u32_add_ofNat_lt6 {a : UInt32} {m : Nat} (hlt : a.toNat + m < 2 ^ 32) :
    (a + UInt32.ofNat m).toNat = a.toNat + m := by
  rw [UInt32.toNat_add, u32_toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt), Nat.mod_eq_of_lt hlt]

private theorem u32_sub1_succ6 {n : UInt32} {m : Nat} (h : n.toNat = m + 1) :
    (n - 1).toNat = m := by
  rw [u32_sub1_toNat (h ▸ Nat.zero_lt_succ m), h]; exact Nat.add_sub_cancel m 1

private theorem add_succ_comm6 (a b : Nat) : a + (b + 1) = a + 1 + b := by omega
private theorem add_lt_of_add_add_lt6 {a b c d : Nat} (h : a + (b + c) < d) : a + b < d := by omega
private theorem add_lt_right_of_add_add_lt6 {a b c d : Nat} (h : a + (b + c) < d) : a + c < d := by
  omega
private theorem add_add_lt_of_add_add_lt6 {a b c d : Nat} (h : a + (b + c) < d) : a + b + c < d :=
  by omega
private theorem add_le_of_add_succ_le6 {a b c : Nat} (h : a + (b + 1) ≤ c) : a + 1 + b ≤ c := by
  omega
private theorem le_sub1_of_add1_le6 {a b c : Nat} (h1 : a + 1 = b) (h2 : b ≤ c) : a ≤ c - 1 := by
  omega
private theorem lt_of_add1_eq6 {a b : Nat} (h : a + 1 = b) : a < b := by omega
private theorem sc_term_ub6 {s c r len : Nat} (h : s + 2 * (c + r) < 2 ^ 31 + 2 * (len + 1))
    (hc : 1 ≤ c) : s + 2 * r < 2 ^ 31 + 2 * len := by omega
private theorem sc_jnz_ub6 {s t e r len : Nat}
    (h : s + 2 * (1 + t + e + r) < 2 ^ 31 + 2 * (len + 1))
    (ht : 1 ≤ t) (he : 1 ≤ e) (hr : len ≤ r) : s + 4 < 2 ^ 31 := by omega
private theorem sc_jnz_inv6 {s t e r len : Nat}
    (h : s + 2 * (1 + t + e + r) < 2 ^ 31 + 2 * (len + 1)) :
    s + 2 + 2 * (e + (t + r)) < 2 ^ 31 + 2 * (len + 1 + 1) := by omega
private theorem sc_grp_ub6 {s b k r len blen : Nat}
    (h : s + 2 * (1 + b + k + r) < 2 ^ 31 + 2 * (len + 1))
    (hb : blen ≤ b) (hk : 1 ≤ k) (hr : len ≤ r) : s + 2 * blen + 2 < 2 ^ 31 := by omega
private theorem sc_grp_inv6 {s blen b k r len : Nat}
    (h : s + 2 * (1 + b + k + r) < 2 ^ 31 + 2 * (len + 1)) :
    s + blen + 1 + 2 * (k + (b + r)) < 2 ^ 31 + 2 * (blen + len + 1) := by omega
private theorem bc_grp_inv6 {nv pl wb wk wr br : Nat} (h1 : wb + pl = br)
    (h2 : nv + (br + wk + wr) < 2 ^ 31) : nv + pl + (wk + (wb + wr)) < 2 ^ 31 := by omega
private theorem bc_lin_inv6 {nv cnt bc k r : Nat} (h1 : k + cnt = bc)
    (h2 : nv + (bc + r) < 2 ^ 31) : nv + cnt + (k + r) < 2 ^ 31 := by omega
private theorem ac_jnz_inv6 {u a e t r : Nat} (ha : a ≤ 1) (h : u + (1 + t + e + r) < 2 ^ 31) :
    u + a + (e + (t + r)) < 2 ^ 31 := by omega
private theorem ac_lin_inv6 {u a k r c : Nat} (ha : a + k ≤ c) (h : u + (c + r) < 2 ^ 31) :
    u + a + (k + r) < 2 ^ 31 := by omega
private theorem argUses0_le_one6 (vid : UInt32) (venv : List UInt32) (c : Arg0) :
    argUses0 vid venv c ≤ 1 := by
  cases c with
  | var _ => dsimp only [argUses0]; split; exact Nat.le_refl 1; exact Nat.zero_le 1
  | immBool _ | immBits _ _ => exact Nat.zero_le _

private theorem add_lt_of_add_le_lt6 {a b c d : Nat} (h1 : b ≤ c) (h2 : a + c < d) : a + b < d := by
  omega
private theorem u32_add_assoc_one6 {a : UInt32} {k m : Nat}
    (h1 : a.toNat + (m + 1) < 2 ^ 31) (hk : k < m) :
    (a + 1) + UInt32.ofNat k = a + UInt32.ofNat (k + 1) := by
  apply u32_ext_toNat
  have h1' : a.toNat + 1 < 2 ^ 32 := lt32_of_lt31_6 (by omega)
  have ha1 : (a + 1).toNat = a.toNat + 1 := u32_add1_toNat h1'
  rw [u32_add_ofNat_lt6 (by rw [ha1]; omega), u32_add_ofNat_lt6 (by omega), ha1]; omega

theorem u32Max0_toNat (a b : UInt32) :
    (u32Max0 a b).toNat = max a.toNat b.toNat := by
  dsimp only [u32Max0]; split <;> rename_i h
  · have hlt : a.toNat < b.toNat := by simpa [UInt32.lt_iff_toNat_lt] using decide_eq_true_eq.mp h
    exact (Nat.max_eq_right (Nat.le_of_lt hlt)).symm
  · have hge : b.toNat ≤ a.toNat := by
      have hn : ¬ (a < b) := fun hl => h (decide_eq_true hl)
      rw [UInt32.lt_iff_toNat_lt] at hn; exact Nat.le_of_not_lt hn
    exact (Nat.max_eq_left hge).symm

/-! ## 1. Full Subtree Occurrence Counts (`astUses0`) & Non-Escaped Zero Lemma -/

mutual
/-- Total operand occurrences of `vid` across the entire `TFlat0` subtree (including branches). -/
@[expose] def astUses0 (vid : UInt32) (venv : List UInt32) (nextVid : UInt32) : TFlat0 → Nat
  | .let1 _ args k =>
    argsUses0 vid venv args + astUses0 vid (pushFreshVids0 1 nextVid venv) (nextVid + 1) k
  | .let2Umulw64 a b k =>
    argUses0 vid venv a + argUses0 vid venv b +
      astUses0 vid (pushFreshVids0 2 nextVid venv) (nextVid + 2) k
  | .load _ addr k =>
    argUses0 vid venv addr + astUses0 vid (pushFreshVids0 1 nextVid venv) (nextVid + 1) k
  | .store _ val addr k =>
    argUses0 vid venv val + argUses0 vid venv addr + astUses0 vid venv nextVid k
  | .call _ _ bs args k =>
    argsUses0 vid venv args +
      astUses0 vid (pushFreshVids0 bs.length nextVid venv)
        (nextVid + UInt32.ofNat bs.length) k
  | .jnz c t e =>
    argUses0 vid venv c + astUses0 vid venv nextVid t + astUses0 vid venv nextVid e
  | .group bodies k =>
    blocksAstUses0 vid venv nextVid bodies + astUses0 vid venv nextVid k
  | node => nodeArgsUses0 vid venv node

/-- Total operand occurrences of `vid` across `.group` block bodies. -/
@[expose] def blocksAstUses0 (vid : UInt32) (venv : List UInt32) (nextVid : UInt32) :
    List (List Ty0 × TFlat0) → Nat
  | [] => 0
  | (pts, b) :: rest =>
    astUses0 vid (pushFreshVids0 pts.length nextVid venv)
      (nextVid + UInt32.ofNat pts.length) b +
      blocksAstUses0 vid venv (nextVid + UInt32.ofNat pts.length) rest
end

private theorem nodeArgsUses0_congr6 {vid : UInt32} {v₁ v₂ : List UInt32}
    (h : AgreeBelow0 vid v₁ v₂) (n : TFlat0) :
    nodeArgsUses0 vid v₁ n = nodeArgsUses0 vid v₂ n := by
  have ha : ∀ a, argUses0 vid v₁ a = argUses0 vid v₂ a := fun a => by
    cases a with | var idx => simp only [argUses0, h idx] | _ => rfl
  have has : ∀ args, argsUses0 vid v₁ args = argsUses0 vid v₂ args := fun args => by
    induction args with | nil => rfl | cons a r ih => dsimp only [argsUses0]; rw [ha a, ih]
  cases n with
  | let1 _ args _ | call _ _ _ args _ | tailCall _ _ args
  | jump _ args | ret args | exit _ _ args => exact has args
  | let2Umulw64 a b _ | store _ a b _ => dsimp only [nodeArgsUses0]; rw [ha a, ha b]
  | load _ a _ | jnz a _ _ => exact ha a
  | hlt | group _ _ => rfl

mutual
theorem astUses0_congr :
    ∀ (n : TFlat0) (vid nv₁ nv₂ : UInt32) (v₁ v₂ : List UInt32),
      vid.toNat < nv₁.toNat → vid.toNat < nv₂.toNat →
      nv₁.toNat + binderCount0 n < 2 ^ 32 → nv₂.toNat + binderCount0 n < 2 ^ 32 →
      AgreeBelow0 vid v₁ v₂ →
      astUses0 vid v₁ nv₁ n = astUses0 vid v₂ nv₂ n
  | .let1 op args k, vid, nv₁, nv₂, v₁, v₂, h1, h2, hb1, hb2, hag => by
    dsimp only [binderCount0, astUses0] at hb1 hb2 ⊢
    have hu := nodeArgsUses0_congr6 hag (.let1 op args k); dsimp only [nodeArgsUses0] at hu
    have h1' : (nv₁ + 1).toNat = nv₁.toNat + 1 := u32_add1_toNat (add_lt_of_add_add_lt6 hb1)
    have h2' : (nv₂ + 1).toNat = nv₂.toNat + 1 := u32_add1_toNat (add_lt_of_add_add_lt6 hb2)
    have hag' := agreeBelow0_pushFreshVids0 1 vid nv₁ nv₂ v₁ v₂ h1 h2
      (add_lt_of_add_add_lt6 hb1) (add_lt_of_add_add_lt6 hb2) hag
    rw [hu, astUses0_congr k vid (nv₁ + 1) (nv₂ + 1) _ _
      (h1' ▸ Nat.lt_succ_of_lt h1) (h2' ▸ Nat.lt_succ_of_lt h2)
      (h1' ▸ add_add_lt_of_add_add_lt6 hb1) (h2' ▸ add_add_lt_of_add_add_lt6 hb2) hag']
  | .let2Umulw64 a b k, vid, nv₁, nv₂, v₁, v₂, h1, h2, hb1, hb2, hag => by
    dsimp only [binderCount0, astUses0] at hb1 hb2 ⊢
    have hu := nodeArgsUses0_congr6 hag (.let2Umulw64 a b k); dsimp only [nodeArgsUses0] at hu
    have h21 : (nv₁ + 2).toNat = nv₁.toNat + 2 :=
      u32_add_ofNat_lt6 (m := 2) (add_lt_of_add_add_lt6 hb1)
    have h22 : (nv₂ + 2).toNat = nv₂.toNat + 2 :=
      u32_add_ofNat_lt6 (m := 2) (add_lt_of_add_add_lt6 hb2)
    have hag' := agreeBelow0_pushFreshVids0 2 vid nv₁ nv₂ v₁ v₂ h1 h2
      (add_lt_of_add_add_lt6 hb1) (add_lt_of_add_add_lt6 hb2) hag
    rw [hu, astUses0_congr k vid (nv₁ + 2) (nv₂ + 2) _ _
      (h21 ▸ Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))
      (h22 ▸ Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _))
      (h21 ▸ add_add_lt_of_add_add_lt6 hb1) (h22 ▸ add_add_lt_of_add_add_lt6 hb2) hag']
  | .load t addr k, vid, nv₁, nv₂, v₁, v₂, h1, h2, hb1, hb2, hag => by
    dsimp only [binderCount0, astUses0] at hb1 hb2 ⊢
    have hu := nodeArgsUses0_congr6 hag (.load t addr k); dsimp only [nodeArgsUses0] at hu
    have h1' : (nv₁ + 1).toNat = nv₁.toNat + 1 := u32_add1_toNat (add_lt_of_add_add_lt6 hb1)
    have h2' : (nv₂ + 1).toNat = nv₂.toNat + 1 := u32_add1_toNat (add_lt_of_add_add_lt6 hb2)
    have hag' := agreeBelow0_pushFreshVids0 1 vid nv₁ nv₂ v₁ v₂ h1 h2
      (add_lt_of_add_add_lt6 hb1) (add_lt_of_add_add_lt6 hb2) hag
    rw [hu, astUses0_congr k vid (nv₁ + 1) (nv₂ + 1) _ _
      (h1' ▸ Nat.lt_succ_of_lt h1) (h2' ▸ Nat.lt_succ_of_lt h2)
      (h1' ▸ add_add_lt_of_add_add_lt6 hb1) (h2' ▸ add_add_lt_of_add_add_lt6 hb2) hag']
  | .store t val addr k, vid, nv₁, nv₂, v₁, v₂, h1, h2, hb1, hb2, hag => by
    dsimp only [binderCount0, astUses0] at hb1 hb2 ⊢
    have hu := nodeArgsUses0_congr6 hag (.store t val addr k); dsimp only [nodeArgsUses0] at hu
    rw [hu, astUses0_congr k vid nv₁ nv₂ v₁ v₂ h1 h2 hb1 hb2 hag]
  | .call fnSym as bs args k, vid, nv₁, nv₂, v₁, v₂, h1, h2, hb1, hb2, hag => by
    dsimp only [binderCount0, astUses0] at hb1 hb2 ⊢
    have hu := nodeArgsUses0_congr6 hag (.call fnSym as bs args k); dsimp only [nodeArgsUses0] at hu
    have hb1' : (nv₁ + UInt32.ofNat bs.length).toNat = nv₁.toNat + bs.length :=
      u32_add_ofNat_lt6 (add_lt_of_add_add_lt6 hb1)
    have hb2' : (nv₂ + UInt32.ofNat bs.length).toNat = nv₂.toNat + bs.length :=
      u32_add_ofNat_lt6 (add_lt_of_add_add_lt6 hb2)
    have hag' := agreeBelow0_pushFreshVids0 bs.length vid nv₁ nv₂ v₁ v₂ h1 h2
      (add_lt_of_add_add_lt6 hb1) (add_lt_of_add_add_lt6 hb2) hag
    rw [hu, astUses0_congr k vid (nv₁ + UInt32.ofNat bs.length) (nv₂ + UInt32.ofNat bs.length)
      (pushFreshVids0 bs.length nv₁ v₁) (pushFreshVids0 bs.length nv₂ v₂)
      (hb1' ▸ Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))
      (hb2' ▸ Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _))
      (hb1' ▸ add_add_lt_of_add_add_lt6 hb1) (hb2' ▸ add_add_lt_of_add_add_lt6 hb2) hag']
  | .jnz c t e, vid, nv₁, nv₂, v₁, v₂, h1, h2, hb1, hb2, hag => by
    dsimp only [binderCount0, astUses0] at hb1 hb2 ⊢
    have hu := nodeArgsUses0_congr6 hag (.jnz c t e); dsimp only [nodeArgsUses0] at hu
    rw [hu, astUses0_congr t vid nv₁ nv₂ v₁ v₂ h1 h2 (add_lt_of_add_add_lt6 hb1)
        (add_lt_of_add_add_lt6 hb2) hag,
      astUses0_congr e vid nv₁ nv₂ v₁ v₂ h1 h2 (add_lt_right_of_add_add_lt6 hb1)
        (add_lt_right_of_add_add_lt6 hb2) hag]
  | .group bodies k, vid, nv₁, nv₂, v₁, v₂, h1, h2, hb1, hb2, hag => by
    dsimp only [binderCount0, astUses0] at hb1 hb2 ⊢
    rw [blocksAstUses0_congr bodies vid nv₁ nv₂ v₁ v₂ h1 h2 (add_lt_of_add_add_lt6 hb1)
        (add_lt_of_add_add_lt6 hb2) hag,
      astUses0_congr k vid nv₁ nv₂ v₁ v₂ h1 h2 (add_lt_right_of_add_add_lt6 hb1)
        (add_lt_right_of_add_add_lt6 hb2) hag]
  | .tailCall _ _ _, _, _, _, _, _, _, _, _, _, hag
  | .jump _ _, _, _, _, _, _, _, _, _, _, hag
  | .ret _, _, _, _, _, _, _, _, _, _, hag
  | .exit _ _ _, _, _, _, _, _, _, _, _, _, hag
  | .hlt, _, _, _, _, _, _, _, _, _, hag => by
    dsimp only [astUses0]; exact nodeArgsUses0_congr6 hag _

theorem blocksAstUses0_congr :
    ∀ (bs : List (List Ty0 × TFlat0)) (vid nv₁ nv₂ : UInt32) (v₁ v₂ : List UInt32),
      vid.toNat < nv₁.toNat → vid.toNat < nv₂.toNat →
      nv₁.toNat + blocksBinderCount0 bs < 2 ^ 32 →
      nv₂.toNat + blocksBinderCount0 bs < 2 ^ 32 →
      AgreeBelow0 vid v₁ v₂ →
      blocksAstUses0 vid v₁ nv₁ bs = blocksAstUses0 vid v₂ nv₂ bs
  | [], _, _, _, _, _, _, _, _, _, _ => by dsimp only [blocksAstUses0]
  | (pts, b) :: rest, vid, nv₁, nv₂, v₁, v₂, h1, h2, hb1, hb2, hag => by
    dsimp only [blocksBinderCount0, blocksAstUses0] at hb1 hb2 ⊢
    have hp1 : nv₁.toNat + pts.length < 2 ^ 32 :=
      add_lt_of_add_add_lt6 (add_lt_of_add_add_lt6 hb1)
    have hp2 : nv₂.toNat + pts.length < 2 ^ 32 :=
      add_lt_of_add_add_lt6 (add_lt_of_add_add_lt6 hb2)
    have h1' : (nv₁ + UInt32.ofNat pts.length).toNat = nv₁.toNat + pts.length :=
      u32_add_ofNat_lt6 hp1
    have h2' : (nv₂ + UInt32.ofNat pts.length).toNat = nv₂.toNat + pts.length :=
      u32_add_ofNat_lt6 hp2
    have hag' := agreeBelow0_pushFreshVids0 pts.length vid nv₁ nv₂ v₁ v₂ h1 h2 hp1 hp2 hag
    rw [astUses0_congr b vid (nv₁ + UInt32.ofNat pts.length) (nv₂ + UInt32.ofNat pts.length)
        (pushFreshVids0 pts.length nv₁ v₁) (pushFreshVids0 pts.length nv₂ v₂)
        (h1' ▸ Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))
        (h2' ▸ Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _))
        (h1' ▸ add_add_lt_of_add_add_lt6 (add_lt_of_add_add_lt6 hb1))
        (h2' ▸ add_add_lt_of_add_add_lt6 (add_lt_of_add_add_lt6 hb2)) hag',
      blocksAstUses0_congr rest vid (nv₁ + UInt32.ofNat pts.length)
        (nv₂ + UInt32.ofNat pts.length) v₁ v₂
        (h1' ▸ Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))
        (h2' ▸ Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _))
        (h1' ▸ add_add_lt_of_add_add_lt6 (Nat.lt_of_le_of_lt
          (Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_add_right _ _) _) _) hb1))
        (h2' ▸ add_add_lt_of_add_add_lt6 (Nat.lt_of_le_of_lt
          (Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_add_right _ _) _) _) hb2)) hag]
end

theorem astUses0_lin (vid : UInt32) (venv : List UInt32) (nv : UInt32)
    {n : TFlat0} (hlin : isTerm0 n = false)
    (hnj : ∀ c t e, n ≠ .jnz c t e) (hng : ∀ bs k, n ≠ .group bs k)
    (hfit : n.sigLensFitU32 = true) :
    astUses0 vid venv nv n =
      nodeArgsUses0 vid venv n +
        astUses0 vid (pushFreshVids0 (linCnt0 n).toNat nv venv)
          (nv + UInt32.ofNat (linCnt0 n).toNat) (linK0 n) := by
  cases n with
  | let1 _ _ _ | let2Umulw64 _ _ _ | load _ _ _ => rfl
  | store _ _ _ _ =>
    dsimp only [astUses0, linCnt0, linK0, nodeArgsUses0, pushFreshVids0]
    rw [UInt32.toNat_zero, u32_add_zero]; rfl
  | call _ _ bs _ _ =>
    dsimp only [TFlat0.sigLensFitU32, listLenFitsU32] at hfit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
    dsimp only [astUses0, linCnt0, linK0, nodeArgsUses0]
    rw [tyLenU0_eq_of_lt hfit.1.2]
  | jnz _ _ _ => exact absurd rfl (hnj _ _ _)
  | group _ _ => exact absurd rfl (hng _ _)
  | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _ | hlt => cases hlin

theorem spineUses0_le_astUses0 :
    ∀ (n : TFlat0) (vid : UInt32) (venv : List UInt32) (nv : UInt32),
      spineUses0 vid venv nv n ≤ astUses0 vid venv nv n
  | .let1 _ _ k, vid, venv, nv =>
    Nat.add_le_add_left (spineUses0_le_astUses0 k vid (pushFreshVids0 1 nv venv) (nv + 1)) _
  | .let2Umulw64 _ _ k, vid, venv, nv =>
    Nat.add_le_add_left (spineUses0_le_astUses0 k vid (pushFreshVids0 2 nv venv) (nv + 2)) _
  | .load _ _ k, vid, venv, nv =>
    Nat.add_le_add_left (spineUses0_le_astUses0 k vid (pushFreshVids0 1 nv venv) (nv + 1)) _
  | .store _ _ _ k, vid, venv, nv =>
    Nat.add_le_add_left (spineUses0_le_astUses0 k vid venv nv) _
  | .call _ _ bs _ k, vid, venv, nv =>
    Nat.add_le_add_left
      (spineUses0_le_astUses0 k vid
        (pushFreshVids0 bs.length nv venv) (nv + UInt32.ofNat bs.length)) _
  | .jnz _ _ _, _, _, _ => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | .group _ _, _, _, _ => Nat.zero_le _
  | .tailCall _ _ _, _, _, _ | .jump _ _, _, _, _ | .ret _, _, _, _
  | .exit _ _ _, _, _, _ | .hlt, _, _, _ => Nat.le_refl _

private theorem binderCount0_le_work_of_mem {p : PreItem0} :
    ∀ {xs : List PreItem0}, p ∈ xs → binderCount0 p.node ≤ workBinderCount0 (xs.map PreItem0.node)
  | _ :: _, .head _ => Nat.le_add_right _ _
  | _ :: _, .tail _ h => Nat.le_trans (binderCount0_le_work_of_mem h) (Nat.le_add_left _ _)

theorem nodeArgsUses0_zero_of_astZero {vid : UInt32} {venv : List UInt32} {nv : UInt32}
    {n : TFlat0} (h : astUses0 vid venv nv n = 0) :
    nodeArgsUses0 vid venv n = 0 := by
  have h1 : nodeArgsUses0 vid venv n ≤ spineUses0 vid venv nv n := by
    cases n <;> dsimp only [spineUses0, nodeArgsUses0] <;>
      first | exact Nat.le_add_right _ _ | exact Nat.zero_le _ | exact Nat.le_refl _
  exact Nat.eq_zero_of_le_zero (h ▸ Nat.le_trans h1 (spineUses0_le_astUses0 n vid venv nv))

private theorem lt32_of_add_le_add_lt31_6 {a b c : Nat} (h1 : b ≤ c) (h2 : a + c < 2 ^ 31) :
    a + b + c < 2 ^ 32 := by omega

private theorem blocksAstUses0_eq_zero {vid maxVid_u : UInt32} {venv : List UInt32} :
    ∀ (bodies : List (List Ty0 × TFlat0)) (nv sc : UInt32),
      vid.toNat < nv.toNat →
      nv.toNat + blocksParamLen0 bodies ≤ maxVid_u.toNat →
      maxVid_u.toNat + blocksBinderCount0 bodies < 2 ^ 32 →
      sc.toNat + bodies.length < 2 ^ 32 →
      (∀ q ∈ preBlockItems0 venv nv sc bodies,
        astUses0 vid q.venv maxVid_u q.node = 0) →
      blocksAstUses0 vid venv nv bodies = 0
  | [], _, _, _, _, _, _, _ => rfl
  | (pts, b) :: rest, nv, sc, hvid, hmax_le, hbd, hsc, hmem => by
    dsimp only [blocksParamLen0, blocksBinderCount0, List.length_cons] at hmax_le hbd hsc
    have hnv_p_le : nv.toNat + pts.length ≤ maxVid_u.toNat :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hmax_le
    have hnv1 : (nv + UInt32.ofNat pts.length).toNat = nv.toNat + pts.length :=
      u32_add_ofNat_lt6 (Nat.lt_of_le_of_lt hnv_p_le (UInt32.toNat_lt maxVid_u))
    have hsc1 : (sc + 1).toNat = sc.toNat + 1 :=
      u32_add1_toNat
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _) hsc)
    have h0 := hmem (PreItem0.mk b (pushFreshVids0 pts.length nv venv) sc)
      (by dsimp only [preBlockItems0]; exact List.mem_cons_self)
    dsimp only at h0
    have hb_max : maxVid_u.toNat + binderCount0 b < 2 ^ 32 :=
      add_lt_right_of_add_add_lt6 (add_lt_of_add_add_lt6 hbd)
    have hb_eq : astUses0 vid (pushFreshVids0 pts.length nv venv)
        (nv + UInt32.ofNat pts.length) b =
        astUses0 vid (pushFreshVids0 pts.length nv venv) maxVid_u b :=
      astUses0_congr b vid (nv + UInt32.ofNat pts.length) maxVid_u
        (pushFreshVids0 pts.length nv venv) (pushFreshVids0 pts.length nv venv)
        (hnv1 ▸ Nat.lt_of_lt_of_le hvid (Nat.le_add_right _ _))
        (Nat.lt_of_lt_of_le hvid (Nat.le_trans (Nat.le_add_right _ _) hnv_p_le))
        (hnv1 ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right hnv_p_le _) hb_max)
        hb_max (agreeBelow0_refl _ _)
    have hrest := blocksAstUses0_eq_zero rest (nv + UInt32.ofNat pts.length) (sc + 1)
      (hnv1 ▸ Nat.lt_of_lt_of_le hvid (Nat.le_add_right _ _))
      (by rw [hnv1, Nat.add_assoc]; exact hmax_le)
      (add_lt_right_of_add_add_lt6 hbd) (by rw [hsc1, ← add_succ_comm6]; exact hsc)
      (fun q hq => hmem q (by dsimp only [preBlockItems0]; exact List.mem_cons_of_mem _ hq))
    dsimp only [blocksAstUses0]
    rw [hb_eq, h0, hrest]

private abbrev PreNoEscPost0 (fuel nextSc : UInt32) (st : PreSt0)
    (work : List PreItem0) : Prop :=
  let r := preRunAux0 fuel nextSc st work
  ∀ v < st.nextVid.toNat, r.2.escaped.getD v 0 = 0 →
    ∀ p ∈ work,
      if p.scope.toNat = st.defScope.getD v 0 then
        astUses0 (UInt32.ofNat v) p.venv st.nextVid p.node =
          spineUses0 (UInt32.ofNat v) p.venv st.nextVid p.node
      else
        astUses0 (UInt32.ofNat v) p.venv st.nextVid p.node = 0

private abbrev PreNotePost6 (cur : PreItem0) (st : PreSt0) : Prop :=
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

private theorem preNotePost6_use_le {cur : PreItem0} {st : PreSt0} (h : PreNotePost6 cur st)
    {v : Nat} (hv : v < st.nextVid.toNat) :
    (preNoteNode0 cur.scope cur.venv cur.node st).uses.getD v 0 ≤
      st.uses.getD v 0 + nodeArgsUses0 (UInt32.ofNat v) cur.venv cur.node := by
  have hv1 := h.2.2.2.2.2 v hv
  split at hv1
  · rw [hv1.1]; exact Nat.le_refl _
  · rw [hv1.1]; exact Nat.le_add_right _ _

private theorem preRunAux0_no_esc_step_post {ctx : LegalCtx0} {fuel nextSc : UInt32}
    {st : PreSt0} {cur : PreItem0} {rest : List PreItem0} {st1 : PreSt0} {out : PreOut0}
    (hfne : fuel ≠ 0)
    (hst1_def : st1 = preNoteNode0 cur.scope cur.venv cur.node st)
    (hout_def : out = preStepPush0 cur st1 nextSc rest)
    (hst1_step : ∀ v < st.nextVid.toNat,
      if st.defScope.getD v 0 = cur.scope.toNat then
        st1.uses.getD v 0 =
          st.uses.getD v 0 + nodeArgsUses0 (UInt32.ofNat v) cur.venv cur.node ∧
        st1.escaped.getD v 0 = st.escaped.getD v 0
      else
        st1.uses.getD v 0 = st.uses.getD v 0 ∧
        st1.escaped.getD v 0 =
          if 0 < nodeArgsUses0 (UInt32.ofNat v) cur.venv cur.node then 1 else st.escaped.getD v 0)
    (hinv' : PreWorkInv0 ctx out.nextScope out.st out.work)
    (hle_out : workNodeCount0 (out.work.map PreItem0.node) ≤ (fuel - 1).toNat)
    (ih_r : PreNoEscPost0 (fuel - 1) out.nextScope out.st out.work)
    (hds_eq : ∀ v < st.nextVid.toNat, out.st.defScope.getD v 0 = st.defScope.getD v 0)
    (hnv_le : st.nextVid.toNat ≤ out.st.nextVid.toNat)
    (hesc_mono : ∀ v < st.nextVid.toNat, st1.escaped.getD v 0 = 1 → out.st.escaped.getD v 0 = 1) :
    ∀ v < st.nextVid.toNat,
      (preRunAux0 fuel nextSc st (cur :: rest)).2.escaped.getD v 0 = 0 →
      (cur.scope.toNat ≠ st.defScope.getD v 0 →
        nodeArgsUses0 (UInt32.ofNat v) cur.venv cur.node = 0) ∧
      ∀ q ∈ out.work,
        if q.scope.toNat = st.defScope.getD v 0 then
          astUses0 (UInt32.ofNat v) q.venv out.st.nextVid q.node =
            spineUses0 (UInt32.ofNat v) q.venv out.st.nextVid q.node
        else
          astUses0 (UInt32.ofNat v) q.venv out.st.nextVid q.node = 0 := by
  intro v hv hre
  have hdef_out : preRunAux0 fuel nextSc st (cur :: rest) =
      preRunAux0 (fuel - 1) out.nextScope out.st out.work := by
    rw [hout_def, hst1_def]; exact preRunAux0_succ hfne nextSc st cur rest
  rw [hdef_out] at hre
  have hinv_r := preRunAux0_inv ctx (workNodeCount0 (out.work.map PreItem0.node))
    (fuel - 1) out.nextScope out.st out.work rfl hle_out hinv'
  dsimp only at hinv_r
  have he_out_ne1 : out.st.escaped.getD v 0 ≠ 1 := fun he1 => by
    have := hinv_r.2.2.2.2.2.2.2.2.1 v (Nat.lt_of_lt_of_le hv hnv_le) he1
    rw [hre] at this; cases this
  have he_st1_ne1 : st1.escaped.getD v 0 ≠ 1 := fun he1 =>
    he_out_ne1 (hesc_mono v hv he1)
  have hih_v := ih_r v (Nat.lt_of_lt_of_le hv hnv_le) hre
  refine ⟨fun hne => ?_, fun q hq => ?_⟩
  · have hv1 := hst1_step v hv
    rw [ite_eq_right (Ne.symm hne)] at hv1
    by_cases hpos_u : 0 < nodeArgsUses0 (UInt32.ofNat v) cur.venv cur.node
    · rw [ite_eq_left hpos_u] at hv1; exact absurd hv1.2 he_st1_ne1
    · exact Nat.eq_zero_of_not_pos hpos_u
  · have hq' := hih_v q hq; rwa [hds_eq v hv] at hq'

private theorem preRunAux0_no_esc_congr_nv {st : PreSt0}
    (p : PreItem0) (nv' : UInt32) (v : Nat) (hv : v < st.nextVid.toNat)
    (hle_nv : st.nextVid.toNat ≤ nv'.toNat) (hbd_nv : nv'.toNat + binderCount0 p.node < 2 ^ 32) :
    astUses0 (UInt32.ofNat v) p.venv nv' p.node =
      astUses0 (UInt32.ofNat v) p.venv st.nextVid p.node ∧
    spineUses0 (UInt32.ofNat v) p.venv nv' p.node =
      spineUses0 (UInt32.ofNat v) p.venv st.nextVid p.node := by
  have hlt32 : (UInt32.ofNat v).toNat < st.nextVid.toNat := by
    rw [u32_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt _))]; exact hv
  have hb_st : st.nextVid.toNat + binderCount0 p.node < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hle_nv _) hbd_nv
  exact ⟨astUses0_congr p.node (UInt32.ofNat v) nv' st.nextVid p.venv p.venv
      (Nat.lt_of_lt_of_le hlt32 hle_nv) hlt32 hbd_nv hb_st (agreeBelow0_refl _ _),
    spineUses0_congr p.node (UInt32.ofNat v) nv' st.nextVid p.venv p.venv
      (Nat.lt_of_lt_of_le hlt32 hle_nv) hlt32 hbd_nv hb_st (agreeBelow0_refl _ _)⟩

private theorem preRunAux0_no_esc_term {ctx : LegalCtx0} {N : Nat} {fuel nextSc : UInt32}
    {st : PreSt0} {cur : PreItem0} {rest : List PreItem0}
    (ih : ∀ M < N, ∀ (f ns : UInt32) (s : PreSt0) (w : List PreItem0),
      workNodeCount0 (w.map PreItem0.node) = M → M ≤ f.toNat → PreWorkInv0 ctx ns s w →
      PreNoEscPost0 f ns s w)
    (hinv : PreWorkInv0 ctx nextSc st (cur :: rest))
    (hle : N ≤ fuel.toNat) (hfne : fuel ≠ 0) (hN1 : (fuel - 1).toNat = fuel.toNat - 1)
    (hnp : PreNotePost6 cur st)
    (hcnt : workNodeCount0
      ((preStepPush0 cur (preNoteNode0 cur.scope cur.venv cur.node st) nextSc rest).work.map
        PreItem0.node) + 1 = N)
    (hrest_nodup : (rest.map PreItem0.scope).Nodup)
    (hrest_lt : ∀ p ∈ rest, p.scope.toNat < nextSc.toNat)
    (ht : isTerm0 cur.node = true) :
    PreNoEscPost0 fuel nextSc st (cur :: rest) := by
  let st1 := preNoteNode0 cur.scope cur.venv cur.node st
  let out := preStepPush0 cur st1 nextSc rest
  have ⟨hst1_nv, hst1_ds, hst1_usz, hst1_esz, hst1_eb, hst1_step⟩ := hnp
  have hout : out = PreOut0.mk st1 nextSc rest := by
    dsimp only [out, preStepPush0]; rw [ite_eq_left ht]
  have huses_b : ∀ v < st1.nextVid.toNat,
      st1.uses.getD v 0 + workArgCount0 (rest.map PreItem0.node) < 2 ^ 31 := fun v hv => by
    have hv' : v < st.nextVid.toNat := hst1_nv ▸ hv
    have hb := hinv.uses_bound v hv'; rw [List.map_cons] at hb; dsimp only [workArgCount0] at hb
    have h1 := Nat.add_le_add_right (preNotePost6_use_le hnp hv')
      (workArgCount0 (rest.map PreItem0.node))
    rw [Nat.add_assoc] at h1
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1
      (Nat.add_le_add_left (Nat.add_le_add_right (nodeArgsUses0_le_argCount0 _ _ _) _) _)) hb
  have hbc0 : binderCount0 cur.node = 0 := by
    cases hnd : cur.node <;> rw [hnd] at ht <;> first | rfl | exact absurd ht Bool.false_ne_true
  have hinv' : PreWorkInv0 ctx out.nextScope out.st out.work := by
    rw [hout]; dsimp only
    refine ⟨hst1_nv ▸ hst1_ds ▸ hinv.defScope_sz, hst1_nv ▸ hst1_usz, hst1_nv ▸ hst1_esz,
      fun v hv => hst1_ds ▸ hinv.defScope_lt v (hst1_nv ▸ hv),
      fun v hv => hst1_eb v (hst1_nv ▸ hv), hrest_nodup, hrest_lt,
      fun p hp => hst1_nv ▸ hinv.items_ok p (List.mem_cons_of_mem _ hp),
      (by rw [hst1_nv]; have hb := hinv.nextVid_bound; rw [List.map_cons] at hb
          dsimp only [workBinderCount0] at hb; rw [hbc0, Nat.zero_add] at hb; exact hb),
      ⟨sc_term_ub6 (by have hb := hinv.nextSc_bound.1; rw [List.map_cons, List.length_cons] at hb
                       exact hb) (nodeCount0_pos cur.node),
       Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (by have hb := hinv.nextSc_bound.2
                                                    rw [List.map_cons] at hb; exact hb)⟩,
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hinv.argCount_bound, huses_b⟩
  have hle' : workNodeCount0 (out.work.map PreItem0.node) ≤ (fuel - 1).toNat :=
    hN1 ▸ le_sub1_of_add1_le6 hcnt hle
  have ih_r := ih _ (lt_of_add1_eq6 hcnt) (fuel - 1) out.nextScope out.st out.work rfl hle' hinv'
  intro v hv hre p hp
  obtain ⟨hn_z, hrest_u⟩ := preRunAux0_no_esc_step_post (st1 := st1) (out := out)
    hfne rfl rfl hst1_step hinv' hle' ih_r
    (fun _ _ => by rw [hout, hst1_ds]) (by rw [hout, hst1_nv]; exact Nat.le_refl _)
    (fun _ _ h => by rw [hout]; exact h) v hv hre
  rcases List.mem_cons.mp hp with rfl | hp'
  · have hsp_eq : astUses0 (UInt32.ofNat v) p.venv st.nextVid p.node =
        nodeArgsUses0 (UInt32.ofNat v) p.venv p.node ∧
        spineUses0 (UInt32.ofNat v) p.venv st.nextVid p.node =
        nodeArgsUses0 (UInt32.ofNat v) p.venv p.node := by
      cases hnd : p.node <;> rw [hnd] at ht <;> first | exact ⟨rfl, rfl⟩ | cases ht
    split <;> rename_i hsc
    · rw [hsp_eq.1, hsp_eq.2]
    · rw [hsp_eq.1]; exact hn_z hsc
  · have hr := hrest_u p (by rw [hout]; exact hp')
    rw [hout, hst1_nv] at hr; exact hr

private theorem preRunAux0_no_esc_jnz {ctx : LegalCtx0} {N : Nat} {fuel nextSc : UInt32}
    {st : PreSt0} {cur : PreItem0} {rest : List PreItem0}
    {vT : List Ty0} {lT : List (List Ty0)} {c : Arg0} {t e : TFlat0}
    (ih : ∀ M < N, ∀ (f ns : UInt32) (s : PreSt0) (w : List PreItem0),
      workNodeCount0 (w.map PreItem0.node) = M → M ≤ f.toNat → PreWorkInv0 ctx ns s w →
      PreNoEscPost0 f ns s w)
    (hinv : PreWorkInv0 ctx nextSc st (cur :: rest))
    (hle : N ≤ fuel.toNat) (hfne : fuel ≠ 0) (hN1 : (fuel - 1).toNat = fuel.toNat - 1)
    (hvlen : cur.venv.length = vT.length)
    (hvlt : ∀ v ∈ cur.venv, v.toNat < st.nextVid.toNat)
    (hwf : WfNode0 ctx vT lT cur.node) (hfit : cur.node.sigLensFitU32 = true)
    (hnb : cur.node.noNegBool = true)
    (hnp : PreNotePost6 cur st)
    (hcnt : workNodeCount0
      ((preStepPush0 cur (preNoteNode0 cur.scope cur.venv cur.node st) nextSc rest).work.map
        PreItem0.node) + 1 = N)
    (hrest_nodup : (rest.map PreItem0.scope).Nodup)
    (hrest_lt : ∀ p ∈ rest, p.scope.toNat < nextSc.toNat)
    (hnd_eq : cur.node = .jnz c t e) :
    PreNoEscPost0 fuel nextSc st (cur :: rest) := by
  let st1 := preNoteNode0 cur.scope cur.venv cur.node st
  let out := preStepPush0 cur st1 nextSc rest
  have ⟨hst1_nv, hst1_ds, hst1_usz, hst1_esz, hst1_eb, hst1_step⟩ := hnp
  have hout : out = PreOut0.mk st1 (nextSc + 2)
      (PreItem0.mk e cur.venv (nextSc + 1) :: PreItem0.mk t cur.venv nextSc :: rest) := by
    dsimp only [out, preStepPush0]; rw [hnd_eq]; rfl
  have hsc_ub_big : nextSc.toNat + 4 < 2 ^ 31 :=
    sc_jnz_ub6 (by
      have hb := hinv.nextSc_bound.1; rw [List.map_cons, List.length_cons, hnd_eq] at hb
      exact hb) (nodeCount0_pos t) (nodeCount0_pos e) (workPreNodeCount0_ge_len rest)
  have hsc1 : (nextSc + 1).toNat = nextSc.toNat + 1 :=
    u32_add1_toNat (lt32_of_lt31_6 (add_lt_of_add_le_lt6 (by decide) hsc_ub_big))
  have hsc2 : (nextSc + 2).toNat = nextSc.toNat + 2 :=
    u32_add_ofNat_lt6 (m := 2) (lt32_of_lt31_6 (add_lt_of_add_le_lt6 (by decide) hsc_ub_big))
  rw [hnd_eq] at hwf hfit hnb
  cases hwf with | jnz _ hwft hwfe =>
  dsimp only [TFlat0.sigLensFitU32] at hfit; rw [Bool.and_eq_true] at hfit
  dsimp only [TFlat0.noNegBool] at hnb; rw [Bool.and_eq_true] at hnb
  have hnd_scopes : ([nextSc + 1, nextSc] ++ rest.map PreItem0.scope).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hrest_nodup⟩⟩
    · intro hm; rcases List.mem_cons.mp hm with h | h
      · have hn := congrArg UInt32.toNat h; rw [hsc1] at hn; exact Nat.succ_ne_self _ hn
      · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
        have hlt := hrest_lt p hp; rw [hpe, hsc1] at hlt; exact Nat.not_lt.mpr (Nat.le_succ _) hlt
    · intro hm; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      exact Nat.lt_irrefl _ (hpe ▸ hrest_lt p hp)
  have huses_b : ∀ v < st1.nextVid.toNat,
      st1.uses.getD v 0 +
        (argCount0 e + (argCount0 t + workArgCount0 (rest.map PreItem0.node))) < 2 ^ 31 := by
    intro v hv
    have hv' : v < st.nextVid.toNat := hst1_nv ▸ hv
    have hb := hinv.uses_bound v hv'; rw [List.map_cons, hnd_eq] at hb
    dsimp only [workArgCount0, argCount0] at hb
    have huse : st1.uses.getD v 0 ≤ st.uses.getD v 0 + argUses0 (UInt32.ofNat v) cur.venv c := by
      have h1 := preNotePost6_use_le hnp hv'; dsimp only [st1]; rw [hnd_eq] at h1 ⊢; exact h1
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right huse _)
      (ac_jnz_inv6 (argUses0_le_one6 (UInt32.ofNat v) cur.venv c) hb)
  have hinv' : PreWorkInv0 ctx out.nextScope out.st out.work := by
    rw [hout]; dsimp only
    refine ⟨hst1_nv ▸ hst1_ds ▸ hinv.defScope_sz, hst1_nv ▸ hst1_usz, hst1_nv ▸ hst1_esz,
      fun v hv => by rw [hst1_ds, hsc2]
                     exact Nat.lt_of_lt_of_le (hinv.defScope_lt v (hst1_nv ▸ hv))
                       (Nat.le_add_right _ _),
      fun v hv => hst1_eb v (hst1_nv ▸ hv),
      by simpa only [List.map_cons, List.cons_append, List.nil_append] using hnd_scopes,
      fun p hp => by
        rw [hsc2]; rcases List.mem_cons.mp hp with rfl | hp1
        · dsimp only; rw [hsc1]; exact Nat.lt_succ_self _
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
          · exact Nat.lt_of_lt_of_le (hrest_lt p hp2) (Nat.le_add_right _ _),
      fun p hp => by
        rw [hst1_nv]; rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨vT, lT, hvlen, hvlt, hwfe, hfit.2, hnb.2⟩
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · exact ⟨vT, lT, hvlen, hvlt, hwft, hfit.1, hnb.1⟩
          · exact hinv.items_ok p (List.mem_cons_of_mem _ hp2),
      (by
        rw [hst1_nv]; have hb := hinv.nextVid_bound; rw [List.map_cons, hnd_eq] at hb
        simp only [List.map_cons]; dsimp only [workBinderCount0, binderCount0] at hb ⊢
        rw [show binderCount0 e + (binderCount0 t + workBinderCount0 (rest.map PreItem0.node)) =
          binderCount0 t + binderCount0 e + workBinderCount0 (rest.map PreItem0.node) by ac_rfl]
        exact hb),
      ⟨(by
        rw [hsc2, List.map_cons, List.map_cons, List.length_cons, List.length_cons]
        have hb := hinv.nextSc_bound.1; rw [List.map_cons, List.length_cons, hnd_eq] at hb
        exact sc_jnz_inv6 hb),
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
  have hle' : workNodeCount0 (out.work.map PreItem0.node) ≤ (fuel - 1).toNat :=
    hN1 ▸ le_sub1_of_add1_le6 hcnt hle
  have ih_r := ih _ (lt_of_add1_eq6 hcnt) (fuel - 1) out.nextScope out.st out.work rfl hle' hinv'
  intro v hv hre p hp
  obtain ⟨hn_z, hrest_u⟩ := preRunAux0_no_esc_step_post (st1 := st1) (out := out)
    hfne rfl rfl hst1_step hinv' hle' ih_r
    (fun _ _ => by rw [hout, hst1_ds]) (by rw [hout, hst1_nv]; exact Nat.le_refl _)
    (fun _ _ h => by rw [hout]; exact h) v hv hre
  rcases List.mem_cons.mp hp with rfl | hp'
  · have hdl := hinv.defScope_lt v hv
    have ht_u := hrest_u ⟨t, p.venv, nextSc⟩
      (by rw [hout]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    have he_u := hrest_u ⟨e, p.venv, nextSc + 1⟩ (by rw [hout]; exact List.mem_cons_self)
    have hnt : (nextSc : UInt32).toNat ≠ st.defScope.getD v 0 := Nat.ne_of_gt hdl
    have hne : (nextSc + 1).toNat ≠ st.defScope.getD v 0 :=
      Nat.ne_of_gt (hsc1 ▸ Nat.lt_succ_of_lt hdl)
    dsimp only at ht_u he_u
    rw [ite_eq_right hnt, hout, hst1_nv] at ht_u
    rw [ite_eq_right hne, hout, hst1_nv] at he_u
    rw [hnd_eq]; dsimp only [astUses0, spineUses0, nodeArgsUses0]
    rw [ht_u, he_u, Nat.add_zero]
    split <;> rename_i hsc
    · exact rfl
    · have hnu := hn_z hsc; rw [hnd_eq] at hnu; exact hnu
  · have hr := hrest_u p (by rw [hout]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp'))
    rw [hout, hst1_nv] at hr; exact hr

private theorem preRunAux0_no_esc_group {ctx : LegalCtx0} {N : Nat} {fuel nextSc : UInt32}
    {st : PreSt0} {cur : PreItem0} {rest : List PreItem0}
    {vT : List Ty0} {lT : List (List Ty0)} {bodies : List (List Ty0 × TFlat0)} {k : TFlat0}
    (ih : ∀ M < N, ∀ (f ns : UInt32) (s : PreSt0) (w : List PreItem0),
      workNodeCount0 (w.map PreItem0.node) = M → M ≤ f.toNat → PreWorkInv0 ctx ns s w →
      PreNoEscPost0 f ns s w)
    (hinv : PreWorkInv0 ctx nextSc st (cur :: rest))
    (hle : N ≤ fuel.toNat) (hfne : fuel ≠ 0) (hN1 : (fuel - 1).toNat = fuel.toNat - 1)
    (hvlen : cur.venv.length = vT.length)
    (hvlt : ∀ v ∈ cur.venv, v.toNat < st.nextVid.toNat)
    (hwf : WfNode0 ctx vT lT cur.node) (hfit : cur.node.sigLensFitU32 = true)
    (hnb : cur.node.noNegBool = true)
    (hnp : PreNotePost6 cur st)
    (hcnt : workNodeCount0
      ((preStepPush0 cur (preNoteNode0 cur.scope cur.venv cur.node st) nextSc rest).work.map
        PreItem0.node) + 1 = N)
    (hrest_nodup : (rest.map PreItem0.scope).Nodup)
    (hrest_lt : ∀ p ∈ rest, p.scope.toNat < nextSc.toNat)
    (hnd_eq : cur.node = .group bodies k) :
    PreNoEscPost0 fuel nextSc st (cur :: rest) := by
  let st1 := preNoteNode0 cur.scope cur.venv cur.node st
  let out := preStepPush0 cur st1 nextSc rest
  rw [hnd_eq] at hwf hfit hnb
  obtain ⟨hwfk, hfitk, hnbk, hblocks⟩ := wfNode0_group_inv hwf hfit hnb
  have hfit_bs : blocksSigLensFitU32 bodies = true := by
    dsimp only [TFlat0.sigLensFitU32] at hfit; exact (Bool.and_eq_true _ _ |>.mp hfit).1
  have hst1_eq : st1 = st := by dsimp only [st1]; rw [hnd_eq]; rfl
  have hsc_bnd : nextSc.toNat + 2 * bodies.length + 2 < 2 ^ 31 :=
    sc_grp_ub6 (by
      have hb := hinv.nextSc_bound.1; rw [List.map_cons, List.length_cons, hnd_eq] at hb
      exact hb)
      (blocksNodeCount0_ge_len bodies) (nodeCount0_pos k) (workPreNodeCount0_ge_len rest)
  have hnv_b : st.nextVid.toNat + blocksParamLen0 bodies < 2 ^ 31 := by
    have hb := hinv.nextVid_bound; rw [List.map_cons, hnd_eq] at hb
    dsimp only [workBinderCount0, binderCount0] at hb
    exact add_lt_of_add_le_lt6 (Nat.le_trans (blocksParamLen0_le_binderCount0 bodies)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hb
  have hsc_bl32 : nextSc.toNat + bodies.length < 2 ^ 32 :=
    lt32_of_lt31_6 (Nat.lt_of_le_of_lt (Nat.le_trans
      (Nat.add_le_add_left (by rw [Nat.two_mul]; exact Nat.le_add_right _ _) _)
      (Nat.le_add_right _ 2)) hsc_bnd)
  have hpg := prePushGroup0_spec cur.venv bodies st nextSc [] hfit_bs
    (lt32_of_lt31_6 hnv_b) hsc_bl32 hinv.defScope_sz hinv.uses_sz hinv.escaped_sz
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
    rw [u32_add1_toNat (lt32_of_lt31_6 (hsc_res.symm ▸ Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add_left (by rw [Nat.two_mul]; exact Nat.le_add_right _ _) _)
        (Nat.le_succ 1)) hsc_bnd)), hsc_res]
  have hcnt_bs := preBlockItems0_counts cur.venv st.nextVid nextSc bodies
  have hbi := preBlockItems0_ok (lT' := legalAddSigs0 bodies lT)
    (nv := st.nextVid) (sc := nextSc) (maxVid := res.st.nextVid.toNat) hvlen hvlt
    (hpg.2.2.1 ▸ Nat.le_refl _) (hpg.2.2.1 ▸ lt32_of_lt31_6 hnv_b) hsc_bl32 hblocks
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
    · intro s hs1 s' hs2 he; subst he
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
    dsimp only [workArgCount0]; rw [workArgCount0_append, hcnt_bs.2.2.2]
    by_cases hv0 : v < st.nextVid.toNat
    · rw [ite_eq_left hv0]
      have hb := hinv.uses_bound v hv0; rw [List.map_cons, hnd_eq] at hb
      dsimp only [workArgCount0, argCount0] at hb
      rw [show argCount0 k + (blocksArgCount0 bodies + workArgCount0 (rest.map PreItem0.node)) =
        blocksArgCount0 bodies + argCount0 k + workArgCount0 (rest.map PreItem0.node) by ac_rfl]
      exact hb
    · rw [ite_eq_right hv0, Nat.zero_add]
      have hb := hinv.argCount_bound; rw [List.map_cons, hnd_eq] at hb
      dsimp only [workArgCount0, argCount0] at hb
      rw [← Nat.add_assoc, Nat.add_comm (argCount0 k)]; exact hb
  have hinv' : PreWorkInv0 ctx out.nextScope out.st out.work := by
    rw [hout]; dsimp only
    refine ⟨hpg.2.2.2.1, hpg.2.2.2.2.1, hpg.2.2.2.2.2.1,
      fun v hv => by
        rw [hsc_out]; by_cases hv0 : v < st.nextVid.toNat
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
        rw [hsc_out]; rcases List.mem_cons.mp hp with rfl | hp1
        · dsimp only; rw [hsc_res]; exact Nat.lt_succ_self _
        · rcases List.mem_append.mp hp1 with hp2 | hp3
          · exact Nat.lt_succ_of_lt (hbi.1 p hp2).1
          · exact Nat.lt_of_lt_of_le (hrest_lt p hp3)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)),
      fun p hp => by
        rw [hpg.2.2.1]; rcases List.mem_cons.mp hp with rfl | hp1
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
        rw [workBinderCount0_append]; have hb := hinv.nextVid_bound
        rw [List.map_cons, hnd_eq] at hb; exact bc_grp_inv6 hcnt_bs.2.2.1 hb),
      ⟨(by
        rw [hsc_out, List.map_cons, List.map_append, List.length_cons, List.length_append,
          hcnt_bs.1]
        dsimp only [workNodeCount0]; rw [workNodeCount0_append, hcnt_bs.2.1]
        have hb := hinv.nextSc_bound.1; rw [List.map_cons, List.length_cons, hnd_eq] at hb
        exact sc_grp_inv6 hb),
       (by
        rw [List.map_cons, List.map_append]; dsimp only [workNodeCount0]
        rw [workNodeCount0_append, hcnt_bs.2.1]; have hb := hinv.nextSc_bound.2
        rw [List.map_cons, hnd_eq] at hb; dsimp only [workNodeCount0, nodeCount0] at hb
        have hle1 : nodeCount0 k +
            (blocksNodeCount0 bodies + workNodeCount0 (rest.map PreItem0.node)) ≤
            1 + blocksNodeCount0 bodies + nodeCount0 k +
              workNodeCount0 (rest.map PreItem0.node) := by
          rw [← Nat.add_assoc, Nat.add_comm (nodeCount0 k), Nat.add_assoc 1]
          exact Nat.add_le_add_right (Nat.le_add_left _ 1) _
        exact Nat.lt_of_le_of_lt hle1 hb)⟩,
      (by
        rw [List.map_cons, List.map_append]; dsimp only [workArgCount0]
        rw [workArgCount0_append, hcnt_bs.2.2.2]; have hb := hinv.argCount_bound
        rw [List.map_cons, hnd_eq] at hb; dsimp only [workArgCount0, argCount0] at hb
        rw [← Nat.add_assoc, Nat.add_comm (argCount0 k)]; exact hb),
      (by rw [List.map_cons]; exact huses_b)⟩
  have hle' : workNodeCount0 (out.work.map PreItem0.node) ≤ (fuel - 1).toNat :=
    hN1 ▸ le_sub1_of_add1_le6 hcnt hle
  have ih_r := ih _ (lt_of_add1_eq6 hcnt) (fuel - 1) out.nextScope out.st out.work rfl hle' hinv'
  intro v hv hre p hp
  obtain ⟨_, hrest_u⟩ := preRunAux0_no_esc_step_post (st1 := st1) (out := out)
    hfne rfl rfl hnp.2.2.2.2.2 hinv' hle' ih_r
    (fun w hw => by rw [hout]; exact hpg.2.2.2.2.2.2.1 w hw)
    (by rw [hout]; dsimp only; rw [hpg.2.2.1]; exact Nat.le_add_right _ _)
    (fun w hw h => by
      rw [hout]; dsimp only; rw [hpg.2.2.2.2.2.2.2.2.2 w, ite_eq_left hw]; exact hst1_eq ▸ h)
    v hv hre
  have hlt32 : (UInt32.ofNat v).toNat < st.nextVid.toNat := by
    rw [u32_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt _))]; exact hv
  have hnv_out_tot : out.st.nextVid.toNat = st.nextVid.toNat + blocksParamLen0 bodies := by
    rw [hout]; exact hpg.2.2.1
  have hb_all := hinv.nextVid_bound
  rw [List.map_cons, hnd_eq] at hb_all; dsimp only [workBinderCount0, binderCount0] at hb_all
  have hpl := blocksParamLen0_le_binderCount0 bodies
  rcases List.mem_cons.mp hp with rfl | hp'
  · have hdl := hinv.defScope_lt v hv
    have hk_u := hrest_u ⟨k, p.venv, res.nextScope⟩ (by rw [hout]; exact List.mem_cons_self)
    have hnk : res.nextScope.toNat ≠ st.defScope.getD v 0 :=
      Nat.ne_of_gt (hsc_res.symm ▸ Nat.lt_of_lt_of_le hdl (Nat.le_add_right _ _))
    dsimp only at hk_u; rw [ite_eq_right hnk] at hk_u
    have hck : astUses0 (UInt32.ofNat v) p.venv st.nextVid k = 0 := by
      have hb_ko : out.st.nextVid.toNat + binderCount0 k < 2 ^ 32 := by
        rw [hnv_out_tot]
        exact lt32_of_lt31_6 (Nat.lt_of_le_of_lt
          (Nat.add_le_add_right (Nat.add_le_add_left hpl _) _)
          ((Nat.add_assoc _ _ _).symm ▸ add_lt_of_add_add_lt6 hb_all))
      have hb_k : st.nextVid.toNat + binderCount0 k < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right (hnv_out_tot ▸ Nat.le_add_right _ _) _) hb_ko
      rw [← astUses0_congr k (UInt32.ofNat v) out.st.nextVid st.nextVid p.venv p.venv
        (hnv_out_tot ▸ Nat.lt_of_lt_of_le hlt32 (Nat.le_add_right _ _)) hlt32 hb_ko hb_k
        (agreeBelow0_refl _ _)]
      exact hk_u
    have hbs_z : blocksAstUses0 (UInt32.ofNat v) p.venv st.nextVid bodies = 0 := by
      have hbd_bs : out.st.nextVid.toNat + blocksBinderCount0 bodies < 2 ^ 32 := by
        rw [hnv_out_tot]
        exact lt32_of_add_le_add_lt31_6 hpl
          (add_lt_of_add_add_lt6 (add_lt_of_add_add_lt6 hb_all))
      refine blocksAstUses0_eq_zero (maxVid_u := out.st.nextVid) bodies st.nextVid nextSc
        hlt32 (hnv_out_tot ▸ Nat.le_refl _) hbd_bs hsc_bl32 fun q hq => ?_
      have hqu := hrest_u q (by rw [hout]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hq))
      have hqne : q.scope.toNat ≠ st.defScope.getD v 0 :=
        Nat.ne_of_gt (Nat.lt_of_lt_of_le hdl (hbi.2.1 q hq))
      rw [ite_eq_right hqne] at hqu; exact hqu
    rw [hnd_eq]; dsimp only [astUses0, spineUses0, nodeArgsUses0]
    rw [hbs_z, hck, Nat.zero_add]; split <;> exact rfl
  · have hr := hrest_u p (by rw [hout]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hp'))
    have hbc_p := binderCount0_le_work_of_mem hp'
    have hcn := preRunAux0_no_esc_congr_nv p out.st.nextVid v hv
      (hnv_out_tot ▸ Nat.le_add_right _ _)
      (by rw [hnv_out_tot]; rw [← Nat.add_assoc] at hb_all
          exact lt32_of_lt31_6 (Nat.lt_of_le_of_lt
            (Nat.add_le_add (Nat.add_le_add_left (Nat.le_trans hpl (Nat.le_add_right _ _)) _) hbc_p)
            hb_all))
    split at hr <;> rename_i hsc
    · rw [ite_eq_left hsc]; exact hcn.1.symm.trans (hr.trans hcn.2)
    · rw [ite_eq_right hsc]; exact hcn.1.symm.trans hr

private theorem preRunAux0_no_esc_lin {ctx : LegalCtx0} {N : Nat} {fuel nextSc : UInt32}
    {st : PreSt0} {cur : PreItem0} {rest : List PreItem0}
    {vT : List Ty0} {lT : List (List Ty0)}
    (ih : ∀ M < N, ∀ (f ns : UInt32) (s : PreSt0) (w : List PreItem0),
      workNodeCount0 (w.map PreItem0.node) = M → M ≤ f.toNat → PreWorkInv0 ctx ns s w →
      PreNoEscPost0 f ns s w)
    (hinv : PreWorkInv0 ctx nextSc st (cur :: rest))
    (hle : N ≤ fuel.toNat) (hfne : fuel ≠ 0) (hN1 : (fuel - 1).toNat = fuel.toNat - 1)
    (hvlen : cur.venv.length = vT.length)
    (hvlt : ∀ v ∈ cur.venv, v.toNat < st.nextVid.toNat)
    (hwf : WfNode0 ctx vT lT cur.node) (hfit : cur.node.sigLensFitU32 = true)
    (hnb : cur.node.noNegBool = true)
    (hnp : PreNotePost6 cur st)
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
    PreNoEscPost0 fuel nextSc st (cur :: rest) := by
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
    exact lt32_of_lt31_6 (add_lt_of_add_le_lt6 (Nat.le_trans (hbc_l ▸ Nat.le_add_left _ _)
      (Nat.le_add_right _ _)) hb)
  have hbind := preBindLoop0_spec (linCnt0 cur.node).toNat (linCnt0 cur.node) cur.scope
    cur.venv st1 rfl hnv_b (hst1_nv ▸ hst1_ds ▸ hinv.defScope_sz)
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
      rw [u32_add_ofNat_lt6 (Nat.lt_trans hltj hnv_b)]; exact hltj
  have huses_b : ∀ v <
      (preBindLoop0 (linCnt0 cur.node) cur.scope cur.venv st1).2.nextVid.toNat,
      (preBindLoop0 (linCnt0 cur.node) cur.scope cur.venv st1).2.uses.getD v 0 +
        (argCount0 (linK0 cur.node) + workArgCount0 (rest.map PreItem0.node)) < 2 ^ 31 := by
    intro v hv; rw [hbind.2.2.2.2.2.2.1 v, hst1_nv]
    by_cases hv0 : v < st.nextVid.toNat
    · rw [ite_eq_left hv0]
      have hb := hinv.uses_bound v hv0; rw [List.map_cons] at hb; dsimp only [workArgCount0] at hb
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (preNotePost6_use_le hnp hv0) _)
        (ac_lin_inv6 (nodeArgsUses0_add_linK0_le (UInt32.ofNat v) cur.venv hlin hnj hng) hb)
    · rw [ite_eq_right hv0, Nat.zero_add]
      have hb := hinv.argCount_bound; rw [List.map_cons] at hb; dsimp only [workArgCount0] at hb
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hac_l _) hb
  have hinv' : PreWorkInv0 ctx out.nextScope out.st out.work := by
    rw [hout]
    refine ⟨hbind.2.2.1.trans hbind.2.1.symm, hbind.2.2.2.1.trans hbind.2.1.symm,
      hbind.2.2.2.2.1.trans hbind.2.1.symm,
      fun v hv => by
        rw [hbind.2.1] at hv; rw [hbind.2.2.2.2.2.1 v]; split
        · rename_i hv0; rw [hst1_ds]; exact hinv.defScope_lt v (hst1_nv ▸ hv0)
        · exact hsc_cur_lt,
      fun v hv => by
        rw [hbind.2.1] at hv; rw [hbind.2.2.2.2.2.2.2 v]; split
        · rename_i hv0; exact hst1_eb v (hst1_nv ▸ hv0)
        · exact Or.inl rfl,
      by simpa only [List.map_cons] using hnd_sc,
      fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp1; exact hsc_cur_lt; exact hrest_lt p hp1,
      fun p hp => by
        rw [hbind.2.1]; rcases List.mem_cons.mp hp with rfl | hp1
        · rw [hbind.1]
          exact ⟨legalNextVenv0 cur.node vT, lT,
            (pushFreshVids0_length _ _ _).trans (hvlen ▸ hvlen_l.symm), hvlt_l,
            hwfl, hfitl, hnbl⟩
        · obtain ⟨vT', lT', hvl', hvlt', hwf', hfit', hnb'⟩ :=
            hinv.items_ok p (List.mem_cons_of_mem _ hp1)
          exact ⟨vT', lT', hvl',
            fun v hm => hst1_nv.symm ▸ Nat.lt_of_lt_of_le (hvlt' v hm) (Nat.le_add_right _ _),
            hwf', hfit', hnb'⟩,
      (by rw [hbind.2.1, hst1_nv]; have hb := hinv.nextVid_bound
          rw [List.map_cons] at hb ⊢; dsimp only [workBinderCount0] at hb ⊢
          exact bc_lin_inv6 hbc_l hb),
      ⟨(by have hb := hinv.nextSc_bound.1; rw [List.map_cons, List.length_cons] at hb ⊢
           dsimp only [workNodeCount0] at hb ⊢
           exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 2
             (Nat.add_le_add_right (hnc_l ▸ Nat.le_add_right _ 1) _)) _) hb),
       (by have hb := hinv.nextSc_bound.2; rw [List.map_cons] at hb ⊢
           dsimp only [workNodeCount0] at hb ⊢
           exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (hnc_l ▸ Nat.le_add_right _ 1) _) hb)⟩,
      (by have hb := hinv.argCount_bound; rw [List.map_cons] at hb ⊢
          dsimp only [workArgCount0] at hb ⊢
          exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hac_l _) hb),
      by rw [List.map_cons]; dsimp only [workArgCount0]; exact huses_b⟩
  have hle' : workNodeCount0 (out.work.map PreItem0.node) ≤ (fuel - 1).toNat :=
    hN1 ▸ le_sub1_of_add1_le6 hcnt hle
  have ih_r := ih _ (lt_of_add1_eq6 hcnt) (fuel - 1) out.nextScope out.st out.work rfl hle' hinv'
  intro v hv hre p hp
  obtain ⟨hn_z, hrest_u⟩ := preRunAux0_no_esc_step_post (st1 := st1) (out := out)
    hfne rfl rfl hst1_step hinv' hle' ih_r
    (fun v hv => by rw [hout, hbind.2.2.2.2.2.1 v, ite_eq_left (hst1_nv.symm ▸ hv), hst1_ds])
    (by rw [hout, hbind.2.1, hst1_nv]; exact Nat.le_add_right _ _)
    (fun v hv h => by rw [hout, hbind.2.2.2.2.2.2.2 v, ite_eq_left (hst1_nv.symm ▸ hv)]; exact h)
    v hv hre
  have hnv_eq : out.st.nextVid = st.nextVid + UInt32.ofNat (linCnt0 cur.node).toNat := by
    rw [hout]
    exact u32_eq_add_of_toNat (by rw [hbind.2.1, hst1_nv]) (hst1_nv ▸ hnv_b)
  rcases List.mem_cons.mp hp with rfl | hp'
  · have hk_u := hrest_u ⟨linK0 p.node,
        (preBindLoop0 (linCnt0 p.node) p.scope p.venv st1).1, p.scope⟩
        (by rw [hout]; exact List.mem_cons_self)
    have hnv_k : (preBindLoop0 (linCnt0 p.node) p.scope p.venv st1).2.nextVid =
        st.nextVid + UInt32.ofNat (linCnt0 p.node).toNat := by simpa only [hout] using hnv_eq
    rw [hout] at hk_u; dsimp only at hk_u; rw [hbind.1, hst1_nv, hnv_k] at hk_u
    rw [astUses0_lin (UInt32.ofNat v) p.venv st.nextVid hlin hnj hng hfit,
      spineUses0_lin (UInt32.ofNat v) p.venv st.nextVid hlin hnj hng hfit]
    split at hk_u <;> rename_i hsc
    · rw [ite_eq_left hsc, hk_u]
    · rw [ite_eq_right hsc, hn_z hsc, hk_u, Nat.add_zero]
  · have hr := hrest_u p (by rw [hout]; exact List.mem_cons_of_mem _ hp')
    have hbc_p := binderCount0_le_work_of_mem hp'
    have hcn := preRunAux0_no_esc_congr_nv p out.st.nextVid v hv
      (by rw [hout, hbind.2.1, hst1_nv]; exact Nat.le_add_right _ _)
      (by rw [hout, hbind.2.1, hst1_nv]
          have hb := hinv.nextVid_bound; rw [List.map_cons] at hb
          dsimp only [workBinderCount0] at hb
          exact lt32_of_lt31_6 (Nat.lt_of_le_of_lt (Nat.add_le_add
            (Nat.add_le_add_left (hbc_l ▸ Nat.le_add_left _ _) _) hbc_p)
            (Nat.add_assoc _ _ _ ▸ hb)))
    split at hr <;> rename_i hsc
    · rw [ite_eq_left hsc]; exact hcn.1.symm.trans (hr.trans hcn.2)
    · rw [ite_eq_right hsc]; exact hcn.1.symm.trans hr

theorem preRunAux0_no_esc_uses (ctx : LegalCtx0) :
    ∀ (N : Nat) (fuel nextSc : UInt32) (st : PreSt0) (work : List PreItem0),
      workNodeCount0 (work.map PreItem0.node) = N →
      N ≤ fuel.toNat →
      PreWorkInv0 ctx nextSc st work →
      let r := preRunAux0 fuel nextSc st work
      ∀ v < st.nextVid.toNat, r.2.escaped.getD v 0 = 0 →
        ∀ p ∈ work,
          if p.scope.toNat = st.defScope.getD v 0 then
            astUses0 (UInt32.ofNat v) p.venv st.nextVid p.node =
              spineUses0 (UInt32.ofNat v) p.venv st.nextVid p.node
          else
            astUses0 (UInt32.ofNat v) p.venv st.nextVid p.node = 0 := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro fuel nextSc st work hN hle hinv
    dsimp only
    cases work with
    | nil => intro _ _ _ _ hp; cases hp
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
        exact lt32_of_lt31_6 (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ _) _) hb)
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
        exact preRunAux0_no_esc_term ih hinv hle hfne hN1 hst1 hcnt hnd_sc.2 hrest_lt
          (by rw [hnd_eq]; rfl)
      | jnz c t e =>
        exact preRunAux0_no_esc_jnz ih hinv hle hfne hN1 hvlen hvlt hwf hfit hnb hst1 hcnt
          hnd_sc.2 hrest_lt hnd_eq
      | group bodies k =>
        exact preRunAux0_no_esc_group ih hinv hle hfne hN1 hvlen hvlt hwf hfit hnb hst1 hcnt
          hnd_sc.2 hrest_lt hnd_eq
      | let1 op args k | let2Umulw64 a b k | load t addr k | store t val addr k
      | call fnSym as bs args k =>
        exact preRunAux0_no_esc_lin ih hinv hle hfne hN1 hvlen hvlt hwf hfit hnb hst1 hcnt
          hrest_scopes hnd_sc.2 hrest_lt hsc_cur_lt (by rw [hnd_eq]; rfl)
          (fun _ _ _ h => by rw [hnd_eq] at h; cases h)
          (fun _ _ h => by rw [hnd_eq] at h; cases h)

/-! ## 2. Slot Pool, Release, & Binding Specs -/

/-- Well-formedness of `(free, nxt)` slot pool relative to bound `maxBd`. -/
@[expose] def SlotPoolInv0 (free : List UInt32) (nxt maxSl : UInt32) (maxBd : Nat) : Prop :=
  free.Nodup ∧ (∀ s ∈ free, s.toNat < nxt.toNat) ∧
  nxt.toNat ≤ maxSl.toNat ∧ maxSl.toNat ≤ maxBd ∧ maxBd < 2 ^ 31

private theorem allocSlot0_spec (free : List UInt32) (nxt maxSl : UInt32) (maxBd : Nat)
    (hinv : SlotPoolInv0 free nxt maxSl maxBd) (hlt : nxt.toNat + 1 ≤ maxBd) :
    let sp := allocSlot0 free nxt maxSl
    SlotPoolInv0 sp.free sp.nxt sp.maxSlots maxBd ∧
    sp.slot.toNat < sp.nxt.toNat ∧
    nxt.toNat ≤ sp.nxt.toNat ∧ sp.nxt.toNat ≤ nxt.toNat + 1 ∧
    (sp.slot ∈ free ∨ sp.slot = nxt) ∧
    (∀ x, x ∈ sp.free ↔ x ∈ free ∧ x ≠ sp.slot) := by
  cases free with
  | nil =>
    dsimp only [allocSlot0]
    obtain ⟨_, _, h1, h2, hmax_bd⟩ := hinv
    have hadd1 : (nxt + 1).toNat = nxt.toNat + 1 :=
      u32_add1_toNat (lt32_of_lt31_6 (Nat.lt_of_le_of_lt hlt hmax_bd))
    refine ⟨⟨List.nodup_nil, (fun _ hm => nomatch hm), ?_, ?_, hmax_bd⟩,
      hadd1.symm ▸ Nat.lt_succ_self _, hadd1.symm ▸ Nat.le_succ _,
      hadd1.symm ▸ Nat.le_refl _, Or.inr rfl,
      fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h.1)⟩⟩
    · rw [u32Max0_toNat, hadd1]; exact Nat.le_max_right _ _
    · rw [u32Max0_toNat, hadd1]; exact Nat.max_le.mpr ⟨h2, hlt⟩
  | cons s rest =>
    dsimp only [allocSlot0]
    obtain ⟨hnd0, hflt0, h1, h2, hmax_bd⟩ := hinv
    obtain ⟨hnin, hnd⟩ := List.nodup_cons.mp hnd0
    have hs_lt : s.toNat < nxt.toNat := hflt0 s List.mem_cons_self
    have hs1_le : s.toNat + 1 ≤ maxBd := Nat.le_trans hs_lt (Nat.le_trans h1 h2)
    have hadd1 : (s + 1).toNat = s.toNat + 1 :=
      u32_add1_toNat (lt32_of_lt31_6 (Nat.lt_of_le_of_lt hs1_le hmax_bd))
    refine ⟨⟨hnd, fun x hx => hflt0 x (List.mem_cons_of_mem _ hx), ?_, ?_, hmax_bd⟩,
      hs_lt, Nat.le_refl _, Nat.le_add_right _ _, Or.inl List.mem_cons_self, fun x => ?_⟩
    · rw [u32Max0_toNat]; exact Nat.le_trans h1 (Nat.le_max_left _ _)
    · rw [u32Max0_toNat, hadd1]; exact Nat.max_le.mpr ⟨h2, hs1_le⟩
    · exact ⟨fun hx => ⟨List.mem_cons_of_mem _ hx, fun h => hnin (h ▸ hx)⟩,
        fun ⟨hx, hne⟩ => (List.mem_cons.mp hx).elim (fun h => absurd h hne) id⟩

private theorem argUses0_var_self6 (venv : List UInt32) (idx : UInt32) :
    argUses0 (UInt32.ofNat (listGetU32 venv idx).toNat) venv (.var idx) = 1 := by
  dsimp only [argUses0]; rw [UInt32.ofNat_toNat]; exact ite_eq_left rfl

private theorem argsUses0_var_pos6 {venv : List UInt32} {args : List Arg0} {idx : UInt32}
    (hm : Arg0.var idx ∈ args) :
    0 < argsUses0 (UInt32.ofNat (listGetU32 venv idx).toNat) venv args := by
  induction args with
  | nil => cases hm
  | cons a rest ih =>
    dsimp only [argsUses0]
    rcases List.mem_cons.mp hm with rfl | hrest
    · rw [argUses0_var_self6]; exact Nat.add_pos_left Nat.one_pos _
    · exact Nat.add_pos_right _ (ih hrest)

theorem releaseArg0_spec (esc vslot : Array Nat) (venv : List UInt32) (res : RelRes0)
    (a : Arg0) (nextVid : Nat) (nxt : UInt32) (hnv32 : nextVid ≤ 2 ^ 32)
    (D : Nat → Prop) (hsz : res.remUses.size = nextVid)
    (hvlt : ∀ v ∈ venv, v.toNat < nextVid)
    (ha : ∀ idx, a = .var idx → idx.toNat < venv.length)
    (hD : ∀ idx, a = .var idx →
      esc.getD (listGetU32 venv idx).toNat 0 = 0 → D (listGetU32 venv idx).toNat)
    (hesc : ∀ v < nextVid, esc.getD v 0 = 0 ∨ esc.getD v 0 = 1)
    (hrem_bd : ∀ v < nextVid, res.remUses.getD v 0 < 2 ^ 31)
    (hrem_ge : ∀ v < nextVid, esc.getD v 0 = 0 →
      argUses0 (UInt32.ofNat v) venv a ≤ res.remUses.getD v 0)
    (hvsl_ok : ∀ v < nextVid, D v → esc.getD v 0 = 0 → 0 < res.remUses.getD v 0 →
      (arrGetU0 vslot (UInt32.ofNat v)).toNat < nxt.toNat ∧
      arrGetU0 vslot (UInt32.ofNat v) ∉ res.free ∧
      ∀ w < nextVid, w ≠ v → D w → esc.getD w 0 = 0 → 0 < res.remUses.getD w 0 →
        arrGetU0 vslot (UInt32.ofNat w) ≠ arrGetU0 vslot (UInt32.ofNat v))
    (hfree_nd : res.free.Nodup) (hfree_lt : ∀ s ∈ res.free, s.toNat < nxt.toNat) :
    let res' := releaseArg0 esc vslot venv res a
    res'.remUses.size = nextVid ∧
    res'.free.Nodup ∧ (∀ s ∈ res'.free, s.toNat < nxt.toNat) ∧
    (∀ v < nextVid, res'.remUses.getD v 0 =
      if esc.getD v 0 = 0 then res.remUses.getD v 0 - argUses0 (UInt32.ofNat v) venv a
      else res.remUses.getD v 0) ∧
    (∀ s, s ∈ res'.free ↔ s ∈ res.free ∨
      ∃ v < nextVid, D v ∧ esc.getD v 0 = 0 ∧ 0 < res.remUses.getD v 0 ∧
        res'.remUses.getD v 0 = 0 ∧ s = arrGetU0 vslot (UInt32.ofNat v)) ∧
    (∀ v < nextVid, D v → esc.getD v 0 = 0 → 0 < res'.remUses.getD v 0 →
      (arrGetU0 vslot (UInt32.ofNat v)).toNat < nxt.toNat ∧
      arrGetU0 vslot (UInt32.ofNat v) ∉ res'.free ∧
      ∀ w < nextVid, w ≠ v → D w → esc.getD w 0 = 0 → 0 < res'.remUses.getD w 0 →
        arrGetU0 vslot (UInt32.ofNat w) ≠ arrGetU0 vslot (UInt32.ofNat v)) := by
  cases a with
  | immBool _ | immBits _ _ =>
    refine ⟨hsz, hfree_nd, hfree_lt, fun v _ => by
        dsimp only [releaseArg0, argUses0]; split; exact (Nat.sub_zero _).symm; rfl,
      fun s => ⟨Or.inl, fun h => h.elim id fun ⟨_, _, _, _, h1, h2, _⟩ =>
        absurd h2 (Nat.ne_of_gt h1)⟩,
      fun v hv hDv he hr => hvsl_ok v hv hDv he hr⟩
  | var idx =>
    dsimp only [releaseArg0]
    let vid := listGetU32 venv idx
    have hvid_def : listGetU32 venv idx = vid := rfl
    have hidx : idx.toNat < venv.length := ha idx rfl
    have hvid_mem : vid ∈ venv := by
      rw [← hvid_def, listGetU32_eq_listGetD]; exact listGetD_mem hidx
    have hvid_lt : vid.toNat < nextVid := hvlt vid hvid_mem
    have hvid_eq32 : vid = UInt32.ofNat vid.toNat := UInt32.ofNat_toNat.symm
    have hesc_lt : esc.getD vid.toNat 0 < 2 ^ 32 := lt32_of_bit6 (hesc vid.toNat hvid_lt)
    have hesc_v := arrGetU0_of_lt esc vid hesc_lt
    by_cases hz : arrGetU0 esc (listGetU32 venv idx) = 0
    · have hesc0 : esc.getD vid.toNat 0 = 0 := by rw [← hesc_v, ← hvid_def, hz]; rfl
      have hD_vid : D vid.toNat := hD idx rfl (hvid_def ▸ hesc0)
      have hge1 : 1 ≤ res.remUses.getD vid.toNat 0 := by
        have hg := hrem_ge vid.toNat hvid_lt hesc0
        rwa [argUses0_var_self6] at hg
      have hrem_v := arrGetU0_of_lt res.remUses vid (lt32_of_lt31_6 (hrem_bd vid.toNat hvid_lt))
      have hv_ok := hvsl_ok vid.toNat hvid_lt hD_vid hesc0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hge1)
      have harg_eq : ∀ v < nextVid, argUses0 (UInt32.ofNat v) venv (.var idx) =
          if v = vid.toNat then 1 else 0 := fun v hv => by
        dsimp only [argUses0]
        by_cases hvv : v = vid.toNat
        · subst hvv; rw [ite_eq_left (hvid_def.trans hvid_eq32), ite_eq_left rfl]
        · have hne : vid ≠ UInt32.ofNat v := fun h => hvv (by
            have h1 := congrArg UInt32.toNat h
            rw [u32_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hv hnv32)] at h1
            exact h1.symm)
          rw [ite_eq_right (hvid_def.symm ▸ hne), ite_eq_right hvv]
      rw [ite_eq_left hz]
      by_cases hle1 : arrGetU0 res.remUses (listGetU32 venv idx) ≤ 1
      · have hle1' : (arrGetU0 res.remUses vid).toNat ≤ 1 := by
          simpa only [UInt32.toNat_one, ← hvid_def] using UInt32.le_iff_toNat_le.mp hle1
        have hrem1 : res.remUses.getD vid.toNat 0 = 1 :=
          Nat.le_antisymm (hrem_v ▸ hle1') hge1
        rw [ite_eq_left (decide_eq_true hle1)]
        have hrem_spec : ∀ v < nextVid,
            (arrSetU0 res.remUses (listGetU32 venv idx) 0).getD v 0 =
            if esc.getD v 0 = 0 then
              res.remUses.getD v 0 - argUses0 (UInt32.ofNat v) venv (.var idx)
            else res.remUses.getD v 0 := fun v hv => by
          rw [arrSetU0_getD res.remUses (listGetU32 venv idx) 0 (hsz ▸ hvid_lt) v, harg_eq v hv]
          split <;> rename_i hvv
          · rw [hvid_def] at hvv; subst hvv; rw [ite_eq_left hesc0, hrem1]; rfl
          · split <;> simp only [Nat.sub_zero]
        refine ⟨by rw [arrSetU0_size, hsz],
          List.nodup_cons.mpr ⟨by rw [hvid_def, hvid_eq32]; exact hv_ok.2.1, hfree_nd⟩,
          fun s hs => (List.mem_cons.mp hs).elim
            (fun he => he ▸ (hvid_def ▸ hvid_eq32 ▸ hv_ok.1)) (hfree_lt s),
          hrem_spec, fun s => ?_, fun v hv hDv he hr => ?_⟩
        · rw [List.mem_cons]; constructor
          · rintro (rfl | hm)
            · right; exact ⟨vid.toNat, hvid_lt, hD_vid, hesc0, hrem1.symm ▸ Nat.zero_lt_one,
                by rw [hrem_spec vid.toNat hvid_lt, harg_eq vid.toNat hvid_lt, ite_eq_left hesc0,
                  ite_eq_left rfl, hrem1], by rw [hvid_def, UInt32.ofNat_toNat]⟩
            · exact Or.inl hm
          · rintro (hm | ⟨v, hv, _, hev, hposv, hzv, rfl⟩)
            · exact Or.inr hm
            · left; rw [hrem_spec v hv, ite_eq_left hev, harg_eq v hv] at hzv
              by_cases hvv : v = vid.toNat
              · subst hvv; rw [hvid_def, UInt32.ofNat_toNat]
              · rw [ite_eq_right hvv, Nat.sub_zero] at hzv; exact absurd hzv (Nat.ne_of_gt hposv)
        · rw [hrem_spec v hv, ite_eq_left he] at hr
          have hne_v : v ≠ vid.toNat := by
            rintro rfl; rw [harg_eq vid.toNat hvid_lt, ite_eq_left rfl, hrem1] at hr; cases hr
          have hpos_v : 0 < res.remUses.getD v 0 := Nat.lt_of_lt_of_le hr (Nat.sub_le _ _)
          have hok_v := hvsl_ok v hv hDv he hpos_v
          refine ⟨hok_v.1, fun hm => ?_, fun w hw hnw hDw hew hrw => ?_⟩
          · rcases List.mem_cons.mp hm with heq | hm'
            · rw [hvid_def, hvid_eq32] at heq; exact hv_ok.2.2 v hv hne_v hDv he hpos_v heq
            · exact hok_v.2.1 hm'
          · rw [hrem_spec w hw, ite_eq_left hew] at hrw
            exact hok_v.2.2 w hw hnw hDw hew (Nat.lt_of_lt_of_le hrw (Nat.sub_le _ _))
      · have hgt1 : 1 < res.remUses.getD vid.toNat 0 := Nat.lt_of_not_le fun h =>
          hle1 (UInt32.le_iff_toNat_le.mpr (by rw [UInt32.toNat_one, hvid_def, hrem_v]; exact h))
        have hsub : (arrGetU0 res.remUses (listGetU32 venv idx) - 1).toNat =
            res.remUses.getD vid.toNat 0 - 1 := by
          rw [hvid_def, u32_sub1_toNat (hrem_v.symm ▸ Nat.lt_trans Nat.zero_lt_one hgt1), hrem_v]
        rw [ite_eq_right (Bool.eq_false_iff.mp (decide_eq_false hle1))]
        have hrem_spec : ∀ v < nextVid,
            (arrSetU0 res.remUses (listGetU32 venv idx)
              (arrGetU0 res.remUses (listGetU32 venv idx) - 1)).getD v 0 =
            if esc.getD v 0 = 0 then
              res.remUses.getD v 0 - argUses0 (UInt32.ofNat v) venv (.var idx)
            else res.remUses.getD v 0 := fun v hv => by
          rw [arrSetU0_getD res.remUses (listGetU32 venv idx) _ (hsz ▸ hvid_lt) v, harg_eq v hv]
          split <;> rename_i hvv
          · rw [hvid_def] at hvv; subst hvv; rw [ite_eq_left hesc0, hsub]
          · split <;> simp only [Nat.sub_zero]
        refine ⟨by rw [arrSetU0_size, hsz], hfree_nd, hfree_lt, hrem_spec, fun s => ?_,
          fun v hv hDv he hr => ?_⟩
        · exact ⟨Or.inl, fun h => h.elim id fun ⟨v, hv, _, hev, hposv, hzv, _⟩ => by
            rw [hrem_spec v hv, ite_eq_left hev, harg_eq v hv] at hzv
            split at hzv <;> rename_i hvv
            · subst hvv; exact absurd hzv (Nat.ne_of_gt (Nat.sub_pos_of_lt hgt1))
            · rw [Nat.sub_zero] at hzv; exact absurd hzv (Nat.ne_of_gt hposv)⟩
        · rw [hrem_spec v hv, ite_eq_left he] at hr
          have hok_v := hvsl_ok v hv hDv he (Nat.lt_of_lt_of_le hr (Nat.sub_le _ _))
          refine ⟨hok_v.1, hok_v.2.1, fun w hw hnw hDw hew hrw => ?_⟩
          rw [hrem_spec w hw, ite_eq_left hew] at hrw
          exact hok_v.2.2 w hw hnw hDw hew (Nat.lt_of_lt_of_le hrw (Nat.sub_le _ _))
    · have hesc1 : esc.getD vid.toNat 0 = 1 :=
        (hesc vid.toNat hvid_lt).elim
          (fun h0 => absurd (u32_ext_toNat (by rw [hvid_def, hesc_v, h0]; rfl)) hz) id
      have harg_zero : ∀ v < nextVid, esc.getD v 0 = 0 →
          argUses0 (UInt32.ofNat v) venv (.var idx) = 0 := fun v hv he => by
        have hne : vid ≠ UInt32.ofNat v := fun h => by
          have hv_eq : vid.toNat = v := by
            have h1 := congrArg UInt32.toNat h
            rw [u32_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hv hnv32)] at h1; exact h1
          rw [hv_eq, he] at hesc1; cases hesc1
        dsimp only [argUses0]; exact ite_eq_right (hvid_def.symm ▸ hne)
      rw [ite_eq_right hz]
      refine ⟨hsz, hfree_nd, hfree_lt, fun v hv => by
        split <;> rename_i he
        · rw [harg_zero v hv he, Nat.sub_zero]
        · rfl,
        fun s => ⟨Or.inl, fun h => h.elim id fun ⟨_, _, _, _, h1, h2, _⟩ =>
          absurd h2 (Nat.ne_of_gt h1)⟩,
        fun v hv hDv he hr => hvsl_ok v hv hDv he hr⟩

private theorem releaseArgs0_spec (esc vslot : Array Nat) (venv : List UInt32) :
    ∀ (args : List Arg0) (res : RelRes0) (nextVid : Nat) (nxt : UInt32) (D : Nat → Prop),
      nextVid ≤ 2 ^ 32 →
      res.remUses.size = nextVid →
      (∀ v ∈ venv, v.toNat < nextVid) →
      (∀ a ∈ args, ∀ idx, a = .var idx → idx.toNat < venv.length) →
      (∀ a ∈ args, ∀ idx, a = .var idx →
        esc.getD (listGetU32 venv idx).toNat 0 = 0 → D (listGetU32 venv idx).toNat) →
      (∀ v < nextVid, esc.getD v 0 = 0 ∨ esc.getD v 0 = 1) →
      (∀ v < nextVid, res.remUses.getD v 0 < 2 ^ 31) →
      (∀ v < nextVid, esc.getD v 0 = 0 →
        argsUses0 (UInt32.ofNat v) venv args ≤ res.remUses.getD v 0) →
      (∀ v < nextVid, D v → esc.getD v 0 = 0 → 0 < res.remUses.getD v 0 →
        (arrGetU0 vslot (UInt32.ofNat v)).toNat < nxt.toNat ∧
        arrGetU0 vslot (UInt32.ofNat v) ∉ res.free ∧
        ∀ w < nextVid, w ≠ v → D w → esc.getD w 0 = 0 → 0 < res.remUses.getD w 0 →
          arrGetU0 vslot (UInt32.ofNat w) ≠ arrGetU0 vslot (UInt32.ofNat v)) →
      res.free.Nodup → (∀ s ∈ res.free, s.toNat < nxt.toNat) →
      let res' := releaseArgs0 esc vslot venv res args
      res'.remUses.size = nextVid ∧
      res'.free.Nodup ∧ (∀ s ∈ res'.free, s.toNat < nxt.toNat) ∧
      (∀ v < nextVid, res'.remUses.getD v 0 =
        if esc.getD v 0 = 0 then res.remUses.getD v 0 - argsUses0 (UInt32.ofNat v) venv args
        else res.remUses.getD v 0) ∧
      (∀ s, s ∈ res'.free ↔ s ∈ res.free ∨
        ∃ v < nextVid, D v ∧ esc.getD v 0 = 0 ∧ 0 < res.remUses.getD v 0 ∧
          res'.remUses.getD v 0 = 0 ∧ s = arrGetU0 vslot (UInt32.ofNat v)) ∧
      (∀ v < nextVid, D v → esc.getD v 0 = 0 → 0 < res'.remUses.getD v 0 →
        (arrGetU0 vslot (UInt32.ofNat v)).toNat < nxt.toNat ∧
        arrGetU0 vslot (UInt32.ofNat v) ∉ res'.free ∧
        ∀ w < nextVid, w ≠ v → D w → esc.getD w 0 = 0 → 0 < res'.remUses.getD w 0 →
          arrGetU0 vslot (UInt32.ofNat w) ≠ arrGetU0 vslot (UInt32.ofNat v))
  | [], res, _, _, _, _, hsz, _, _, _, _, _, _, hvok, hnd, hflt =>
    ⟨hsz, hnd, hflt, fun v _ => by
        dsimp only [releaseArgs0, argsUses0]; split; exact (Nat.sub_zero _).symm; rfl,
      fun s => ⟨Or.inl, fun h => h.elim id fun ⟨_, _, _, _, h1, h2, _⟩ =>
        absurd h2 (Nat.ne_of_gt h1)⟩, hvok⟩
  | a :: rest, res, nextVid, nxt, D, hnv32, hsz, hvlt, ha, hD, hesc, hbd, hge, hvok,
      hnd, hflt => by
    dsimp only [releaseArgs0]
    have h1 := releaseArg0_spec esc vslot venv res a nextVid nxt hnv32 D hsz hvlt
      (ha a List.mem_cons_self) (hD a List.mem_cons_self) hesc hbd
      (fun v hv he => Nat.le_trans (Nat.le_add_right _ _) (hge v hv he)) hvok hnd hflt
    dsimp only at h1
    let r1 := releaseArg0 esc vslot venv res a
    have hbd1 : ∀ v < nextVid, r1.remUses.getD v 0 < 2 ^ 31 := fun v hv => by
      have hs := h1.2.2.2.1 v hv; split at hs
      · rw [hs]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hbd v hv)
      · rw [hs]; exact hbd v hv
    have hge1 : ∀ v < nextVid, esc.getD v 0 = 0 →
        argsUses0 (UInt32.ofNat v) venv rest ≤ r1.remUses.getD v 0 := fun v hv he => by
      have hs := h1.2.2.2.1 v hv; rw [ite_eq_left he] at hs; rw [hs]
      exact Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hge v hv he)
    have h2 := releaseArgs0_spec esc vslot venv rest r1 nextVid nxt D hnv32 h1.1 hvlt
      (fun b hb => ha b (List.mem_cons_of_mem _ hb))
      (fun b hb => hD b (List.mem_cons_of_mem _ hb))
      hesc hbd1 hge1 h1.2.2.2.2.2 h1.2.1 h1.2.2.1
    dsimp only at h2
    refine ⟨h2.1, h2.2.1, h2.2.2.1, fun v hv => ?_, fun s => ?_, h2.2.2.2.2.2⟩
    · rw [h2.2.2.2.1 v hv, h1.2.2.2.1 v hv]; dsimp only [argsUses0]; split; rw [Nat.sub_sub]; rfl
    · rw [h2.2.2.2.2.1 s, h1.2.2.2.2.1 s]
      constructor
      · rintro ((hs | ⟨v, hv, hDv, he, hpos, hzr, rfl⟩) | ⟨v, hv, hDv, he, hpos, hzf, rfl⟩)
        · exact Or.inl hs
        · exact Or.inr ⟨v, hv, hDv, he, hpos,
            by rw [h2.2.2.2.1 v hv, ite_eq_left he, hzr, Nat.zero_sub], rfl⟩
        · have hr1 := h1.2.2.2.1 v hv; rw [ite_eq_left he] at hr1; rw [hr1] at hpos
          exact Or.inr ⟨v, hv, hDv, he, Nat.lt_of_lt_of_le hpos (Nat.sub_le _ _), hzf, rfl⟩
      · rintro (hs | ⟨v, hv, hDv, he, hpos, hzf, rfl⟩)
        · exact Or.inl (Or.inl hs)
        · by_cases hzr : r1.remUses.getD v 0 = 0
          · exact Or.inl (Or.inr ⟨v, hv, hDv, he, hpos, hzr, rfl⟩)
          · exact Or.inr ⟨v, hv, hDv, he, Nat.pos_of_ne_zero hzr, hzf, rfl⟩

theorem relNodeArgs0_spec (esc vslot : Array Nat) (venv : List UInt32) (node : TFlat0)
    (res : RelRes0) (nextVid : Nat) (nxt : UInt32) (hnv32 : nextVid ≤ 2 ^ 32)
    (D : Nat → Prop)
    (hlin : isTerm0 node = false) (hnj : ∀ c t e, node ≠ .jnz c t e)
    (hng : ∀ bs k, node ≠ .group bs k)
    (hsz : res.remUses.size = nextVid)
    (hvlt : ∀ v ∈ venv, v.toNat < nextVid) (hargs : nodeArgsInVenv0 venv.length node)
    (hD : ∀ v < nextVid, esc.getD v 0 = 0 →
      0 < nodeArgsUses0 (UInt32.ofNat v) venv node → D v)
    (hesc : ∀ v < nextVid, esc.getD v 0 = 0 ∨ esc.getD v 0 = 1)
    (hbd : ∀ v < nextVid, res.remUses.getD v 0 < 2 ^ 31)
    (hge : ∀ v < nextVid, esc.getD v 0 = 0 →
      nodeArgsUses0 (UInt32.ofNat v) venv node ≤ res.remUses.getD v 0)
    (hvok : ∀ v < nextVid, D v → esc.getD v 0 = 0 → 0 < res.remUses.getD v 0 →
      (arrGetU0 vslot (UInt32.ofNat v)).toNat < nxt.toNat ∧
      arrGetU0 vslot (UInt32.ofNat v) ∉ res.free ∧
      ∀ w < nextVid, w ≠ v → D w → esc.getD w 0 = 0 → 0 < res.remUses.getD w 0 →
        arrGetU0 vslot (UInt32.ofNat w) ≠ arrGetU0 vslot (UInt32.ofNat v))
    (hnd : res.free.Nodup) (hflt : ∀ s ∈ res.free, s.toNat < nxt.toNat) :
    let res' := relNodeArgs0 esc vslot venv node res
    res'.remUses.size = nextVid ∧
    res'.free.Nodup ∧ (∀ s ∈ res'.free, s.toNat < nxt.toNat) ∧
    (∀ v < nextVid, res'.remUses.getD v 0 =
      if esc.getD v 0 = 0 then res.remUses.getD v 0 - nodeArgsUses0 (UInt32.ofNat v) venv node
      else res.remUses.getD v 0) ∧
    (∀ s, s ∈ res'.free ↔ s ∈ res.free ∨
      ∃ v < nextVid, D v ∧ esc.getD v 0 = 0 ∧ 0 < res.remUses.getD v 0 ∧
        res'.remUses.getD v 0 = 0 ∧ s = arrGetU0 vslot (UInt32.ofNat v)) ∧
    (∀ v < nextVid, D v → esc.getD v 0 = 0 → 0 < res'.remUses.getD v 0 →
      (arrGetU0 vslot (UInt32.ofNat v)).toNat < nxt.toNat ∧
      arrGetU0 vslot (UInt32.ofNat v) ∉ res'.free ∧
      ∀ w < nextVid, w ≠ v → D w → esc.getD w 0 = 0 → 0 < res'.remUses.getD w 0 →
        arrGetU0 vslot (UInt32.ofNat w) ≠ arrGetU0 vslot (UInt32.ofNat v)) := by
  have hvid_lt_of_idx : ∀ {idx : UInt32}, idx.toNat < venv.length →
      (listGetU32 venv idx).toNat < nextVid := fun {idx} hi =>
    hvlt _ (by rw [listGetU32_eq_listGetD]; exact listGetD_mem hi)
  have twoArgs : ∀ (a b : Arg0),
      (∀ idx, a = .var idx → idx.toNat < venv.length) →
      (∀ idx, b = .var idx → idx.toNat < venv.length) →
      (∀ idx, a = .var idx →
        esc.getD (listGetU32 venv idx).toNat 0 = 0 → D (listGetU32 venv idx).toNat) →
      (∀ idx, b = .var idx →
        esc.getD (listGetU32 venv idx).toNat 0 = 0 → D (listGetU32 venv idx).toNat) →
      (∀ v < nextVid, esc.getD v 0 = 0 →
        argUses0 (UInt32.ofNat v) venv a + argUses0 (UInt32.ofNat v) venv b ≤
          res.remUses.getD v 0) →
      let res' := releaseArg0 esc vslot venv (releaseArg0 esc vslot venv res a) b
      res'.remUses.size = nextVid ∧
      res'.free.Nodup ∧ (∀ s ∈ res'.free, s.toNat < nxt.toNat) ∧
      (∀ v < nextVid, res'.remUses.getD v 0 =
        if esc.getD v 0 = 0 then
          res.remUses.getD v 0 -
            (argUses0 (UInt32.ofNat v) venv a + argUses0 (UInt32.ofNat v) venv b)
        else res.remUses.getD v 0) ∧
      (∀ s, s ∈ res'.free ↔ s ∈ res.free ∨
        ∃ v < nextVid, D v ∧ esc.getD v 0 = 0 ∧ 0 < res.remUses.getD v 0 ∧
          res'.remUses.getD v 0 = 0 ∧ s = arrGetU0 vslot (UInt32.ofNat v)) ∧
      (∀ v < nextVid, D v → esc.getD v 0 = 0 → 0 < res'.remUses.getD v 0 →
        (arrGetU0 vslot (UInt32.ofNat v)).toNat < nxt.toNat ∧
        arrGetU0 vslot (UInt32.ofNat v) ∉ res'.free ∧
        ∀ w < nextVid, w ≠ v → D w → esc.getD w 0 = 0 → 0 < res'.remUses.getD w 0 →
          arrGetU0 vslot (UInt32.ofNat w) ≠ arrGetU0 vslot (UInt32.ofNat v)) := by
    intro a b ha hb hDa hDb hge2
    have h := releaseArgs0_spec esc vslot venv [a, b] res nextVid nxt D hnv32 hsz hvlt
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx1
                      · exact ha
                      · simp only [List.mem_singleton] at hx1; subst hx1; exact hb)
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx1
                      · exact hDa
                      · simp only [List.mem_singleton] at hx1; subst hx1; exact hDb)
      hesc hbd (fun v hv he => by dsimp only [argsUses0]; rw [Nat.add_zero]; exact hge2 v hv he)
      hvok hnd hflt
    dsimp only [releaseArgs0, argsUses0] at h
    simpa only [Nat.add_zero] using h
  cases node with
  | let1 op args k | call _ _ _ args k =>
    refine releaseArgs0_spec esc vslot venv args res nextVid nxt D hnv32 hsz hvlt
      hargs ?_ hesc hbd hge hvok hnd hflt
    intro a ha idx heq hesc0; subst heq
    exact hD _ (hvid_lt_of_idx (hargs _ ha _ rfl)) hesc0 (argsUses0_var_pos6 ha)
  | let2Umulw64 a b k | store _ a b k =>
    refine twoArgs a b hargs.1 hargs.2 ?_ ?_ hge
    · intro idx heq hesc0; subst heq
      refine hD _ (hvid_lt_of_idx (hargs.1 idx rfl)) hesc0 ?_
      dsimp only [nodeArgsUses0]; rw [argUses0_var_self6]; exact Nat.add_pos_left Nat.one_pos _
    · intro idx heq hesc0; subst heq
      refine hD _ (hvid_lt_of_idx (hargs.2 idx rfl)) hesc0 ?_
      dsimp only [nodeArgsUses0]; rw [argUses0_var_self6]; exact Nat.add_pos_right _ Nat.one_pos
  | load t addr k =>
    refine releaseArg0_spec esc vslot venv res addr nextVid nxt hnv32 D hsz hvlt hargs ?_
      hesc hbd hge hvok hnd hflt
    intro idx heq hesc0; subst heq
    refine hD _ (hvid_lt_of_idx (hargs idx rfl)) hesc0 ?_
    dsimp only [nodeArgsUses0]; rw [argUses0_var_self6]; exact Nat.one_pos
  | jnz _ _ _ => exact absurd rfl (hnj _ _ _)
  | group _ _ => exact absurd rfl (hng _ _)
  | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _ | hlt => cases hlin

private theorem arrPush_pres_lt6 (vslot : Array Nat) (x : Nat) (nv : UInt32)
    (hvsz : vslot.size = nv.toNat) {v : Nat} (hv : v < nv.toNat) :
    arrGetU0 (vslot.push x) (UInt32.ofNat v) = arrGetU0 vslot (UInt32.ofNat v) := by
  have hv_eq : (UInt32.ofNat v).toNat = v := by
    rw [u32_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hv (UInt32.toNat_lt nv))]
  dsimp only [arrGetU0]; rw [arrPush_getD, hvsz, hv_eq, ite_eq_left hv]

private theorem bindOneSlot0_spec (esc : Array Nat) (reg : Reg64) (st : RegaSt0)
    (free : List UInt32) (nxt : UInt32) (maxBd : Nat)
    (hvsz : st.vslot.size = st.nextVid.toNat) (hnv_lt : st.nextVid.toNat + 1 < 2 ^ 32)
    (hpool : SlotPoolInv0 free nxt st.maxSlots maxBd) (hnxt_lt : nxt.toNat + 1 ≤ maxBd)
    (hesc_lt : esc.getD st.nextVid.toNat 0 < 2 ^ 32)
    (hrem_lt : st.remUses.getD st.nextVid.toNat 0 < 2 ^ 32) :
    let bo := bindOneSlot0 esc reg st free nxt
    bo.vid = st.nextVid ∧
    bo.st.nextVid.toNat = st.nextVid.toNat + 1 ∧
    bo.st.vslot.size = st.nextVid.toNat + 1 ∧
    bo.st.remUses = st.remUses ∧
    SlotPoolInv0 bo.free bo.nxt bo.st.maxSlots maxBd ∧
    nxt.toNat ≤ bo.nxt.toNat ∧ bo.nxt.toNat ≤ nxt.toNat + 1 ∧
    (0 < st.remUses.getD st.nextVid.toNat 0 ∨ 0 < esc.getD st.nextVid.toNat 0 →
      (arrGetU0 bo.st.vslot st.nextVid).toNat < bo.nxt.toNat ∧
      arrGetU0 bo.st.vslot st.nextVid ∉ bo.free ∧
      (arrGetU0 bo.st.vslot st.nextVid ∈ free ∨ arrGetU0 bo.st.vslot st.nextVid = nxt)) ∧
    (∀ x, x ∈ bo.free → x ∈ free) ∧
    (∀ v < st.nextVid.toNat, arrGetU0 bo.st.vslot (UInt32.ofNat v) =
      arrGetU0 st.vslot (UInt32.ofNat v)) := by
  have hnv1 : (st.nextVid + 1).toNat = st.nextVid.toNat + 1 := u32_add1_toNat hnv_lt
  have hrem_u := arrGetU0_of_lt st.remUses st.nextVid hrem_lt
  have hesc_u := arrGetU0_of_lt esc st.nextVid hesc_lt
  have hneed_iff : ((decide (0 < arrGetU0 st.remUses st.nextVid) ||
      decide (0 < arrGetU0 esc st.nextVid)) = true) ↔
      (0 < st.remUses.getD st.nextVid.toNat 0 ∨ 0 < esc.getD st.nextVid.toNat 0) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, UInt32.toNat_zero,
      hrem_u, hesc_u]
  dsimp only [bindOneSlot0]
  by_cases hn : (decide (0 < arrGetU0 st.remUses st.nextVid) ||
      decide (0 < arrGetU0 esc st.nextVid)) = true
  · rw [ite_eq_left hn]
    have hsp := allocSlot0_spec free nxt st.maxSlots maxBd hpool hnxt_lt
    dsimp only at hsp
    let sp := allocSlot0 free nxt st.maxSlots
    have hslot_eq : arrGetU0 (st.vslot.push sp.slot.toNat) st.nextVid = sp.slot := by
      apply u32_ext_toNat; dsimp only [arrGetU0]
      rw [u32_toNat_ofNat, arrPush_getD, hvsz, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl,
        Nat.mod_eq_of_lt (UInt32.toNat_lt sp.slot)]
    refine ⟨rfl, hnv1, by rw [Array.size_push, hvsz], rfl, hsp.1, hsp.2.2.1, hsp.2.2.2.1,
      fun _ => by rw [hslot_eq]; exact ⟨hsp.2.1, fun hm => ((hsp.2.2.2.2.2 sp.slot).mp hm).2 rfl,
        hsp.2.2.2.2.1⟩,
      fun x hx => ((hsp.2.2.2.2.2 x).mp hx).1,
      fun v hv => arrPush_pres_lt6 st.vslot _ st.nextVid hvsz hv⟩
  · have hneed : ¬ (0 < st.remUses.getD st.nextVid.toNat 0 ∨ 0 < esc.getD st.nextVid.toNat 0) :=
      fun h => hn (hneed_iff.mpr h)
    rw [ite_eq_right hn]
    refine ⟨rfl, hnv1, by rw [Array.size_push, hvsz], rfl, hpool, Nat.le_refl _,
      Nat.le_add_right _ _, fun h => absurd h hneed, fun _ hx => hx,
      fun v hv => arrPush_pres_lt6 st.vslot _ st.nextVid hvsz hv⟩

private theorem bindRetsN0_zero6 (esc : Array Nat) (idx : UInt32) (bl : BindListOut0) :
    bindRetsN0 esc 0 idx bl = bl := by
  rw [bindRetsN0.eq_def]; simp

private theorem bindRetsN0_succ6 (esc : Array Nat) {rem idx : UInt32} (hr : rem ≠ 0)
    (bl : BindListOut0) :
    bindRetsN0 esc rem idx bl =
      let bo := bindOneSlot0 esc (abiRegAt0 true idx) bl.st bl.free bl.nxt
      bindRetsN0 esc (rem - 1) (idx + 1) ⟨bo.vid :: bl.venv, bo.st, bo.free, bo.nxt⟩ := by
  have h := bindRetsN0.eq_def esc rem idx bl; simp only [hr, ↓reduceDIte] at h; exact h

theorem bindRetsN0_spec (esc : Array Nat) :
    ∀ (m : Nat) (rem idx : UInt32) (bl : BindListOut0) (maxBd : Nat),
      rem.toNat = m → bl.st.vslot.size = bl.st.nextVid.toNat →
      bl.st.nextVid.toNat + m < 2 ^ 31 →
      SlotPoolInv0 bl.free bl.nxt bl.st.maxSlots maxBd →
      bl.nxt.toNat + m ≤ maxBd →
      (∀ k < m, esc.getD (bl.st.nextVid.toNat + k) 0 < 2 ^ 32 ∧
        bl.st.remUses.getD (bl.st.nextVid.toNat + k) 0 < 2 ^ 32) →
      let bl' := bindRetsN0 esc rem idx bl
      bl'.venv = pushFreshVids0 m bl.st.nextVid bl.venv ∧
      bl'.st.nextVid.toNat = bl.st.nextVid.toNat + m ∧
      bl'.st.vslot.size = bl.st.nextVid.toNat + m ∧
      bl'.st.remUses = bl.st.remUses ∧
      SlotPoolInv0 bl'.free bl'.nxt bl'.st.maxSlots maxBd ∧
      bl.nxt.toNat ≤ bl'.nxt.toNat ∧ bl'.nxt.toNat ≤ bl.nxt.toNat + m ∧
      (∀ x, x ∈ bl'.free → x ∈ bl.free) ∧
      (∀ v < bl.st.nextVid.toNat, arrGetU0 bl'.st.vslot (UInt32.ofNat v) =
        arrGetU0 bl.st.vslot (UInt32.ofNat v)) ∧
      (∀ k < m,
        (0 < bl.st.remUses.getD (bl.st.nextVid.toNat + k) 0 ∨
          0 < esc.getD (bl.st.nextVid.toNat + k) 0) →
        (arrGetU0 bl'.st.vslot (UInt32.ofNat (bl.st.nextVid.toNat + k))).toNat < bl'.nxt.toNat ∧
        arrGetU0 bl'.st.vslot (UInt32.ofNat (bl.st.nextVid.toNat + k)) ∉ bl'.free ∧
        (arrGetU0 bl'.st.vslot (UInt32.ofNat (bl.st.nextVid.toNat + k)) ∈ bl.free ∨
          bl.nxt.toNat ≤ (arrGetU0 bl'.st.vslot (UInt32.ofNat (bl.st.nextVid.toNat + k))).toNat) ∧
        ∀ j < k,
          (0 < bl.st.remUses.getD (bl.st.nextVid.toNat + j) 0 ∨
            0 < esc.getD (bl.st.nextVid.toNat + j) 0) →
          arrGetU0 bl'.st.vslot (UInt32.ofNat (bl.st.nextVid.toNat + j)) ≠
            arrGetU0 bl'.st.vslot (UInt32.ofNat (bl.st.nextVid.toNat + k))) := by
  intro m
  induction m with
  | zero =>
    intro rem idx bl maxBd hrem hvsz hnv hpool hnxt hlt
    have hr0 : rem = 0 := u32_ext_toNat hrem
    subst hr0; dsimp only; rw [bindRetsN0_zero6]
    exact ⟨rfl, rfl, hvsz, rfl, hpool, Nat.le_refl _, Nat.le_refl _, fun _ h => h,
      fun _ _ => rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro rem idx bl maxBd hrem hvsz hnv hpool hnxt hlt
    have hne : rem ≠ 0 := fun h => by subst h; cases hrem
    have hsub : (rem - 1).toNat = m := u32_sub1_succ6 hrem
    dsimp only; rw [bindRetsN0_succ6 esc hne]; dsimp only
    let bo := bindOneSlot0 esc (abiRegAt0 true idx) bl.st bl.free bl.nxt
    have hnv_1lt : bl.st.nextVid.toNat + 1 < 2 ^ 32 :=
      lt32_of_lt31_6 (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_left 1 m) _) hnv)
    have h1 := bindOneSlot0_spec esc (abiRegAt0 true idx) bl.st bl.free bl.nxt maxBd hvsz
      hnv_1lt hpool (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 m) _) hnxt)
      (hlt 0 (Nat.zero_lt_succ m)).1 (hlt 0 (Nat.zero_lt_succ m)).2
    dsimp only at h1
    obtain ⟨h1_vid, h1_nv, h1_vsz, h1_rem, h1_pool, h1_nlo, h1_nhi, h1_sl, h1_fr, h1_pres⟩ := h1
    let bl1 : BindListOut0 := ⟨bo.vid :: bl.venv, bo.st, bo.free, bo.nxt⟩
    have h2 := ih (rem - 1) (idx + 1) bl1 maxBd hsub
      (by dsimp only [bl1, bo]; rw [h1_nv, h1_vsz])
      (by dsimp only [bl1, bo]; rw [h1_nv, ← add_succ_comm6]; exact hnv) h1_pool
      (Nat.le_trans (Nat.add_le_add_right h1_nhi m) (add_le_of_add_succ_le6 hnxt))
      (fun k hk => by
        dsimp only [bl1, bo]; rw [h1_nv, h1_rem, Nat.add_assoc, Nat.add_comm 1 k]
        exact hlt (k + 1) (Nat.succ_lt_succ hk))
    dsimp only [bl1, bo] at h2
    obtain ⟨h2_venv, h2_nv, h2_vsz, h2_rem, h2_pool, h2_nlo, h2_nhi, h2_fr, h2_pres, h2_sl⟩ := h2
    have hbo_nv : bo.st.nextVid = bl.st.nextVid + 1 :=
      u32_eq_add_of_toNat (by dsimp only [bo]; exact h1_nv) hnv_1lt
    have hvenv_eq : pushFreshVids0 m bo.st.nextVid (bo.vid :: bl.venv) =
        pushFreshVids0 (m + 1) bl.st.nextVid bl.venv := by
      dsimp only [bo] at hbo_nv ⊢; rw [h1_vid, hbo_nv]; dsimp only [pushFreshVids0]
    dsimp only [bo] at hvenv_eq
    refine ⟨by rw [h2_venv, ← hvenv_eq], by rw [h2_nv, h1_nv, ← add_succ_comm6],
      by rw [h2_vsz, h1_nv, ← add_succ_comm6], h2_rem.trans h1_rem,
      h2_pool, Nat.le_trans h1_nlo h2_nlo,
      Nat.le_trans h2_nhi (add_succ_comm6 _ _ ▸ Nat.add_le_add_right h1_nhi m),
      fun x hx => h1_fr x (h2_fr x hx),
      fun v hv => (h2_pres v (h1_nv.symm ▸ Nat.lt_succ_of_lt hv)).trans (h1_pres v hv),
      fun k hk hneed => ?_⟩
    cases k with
    | zero =>
      simp only [Nat.add_zero, UInt32.ofNat_toNat] at hneed ⊢
      have h0 := h1_sl hneed
      have hpres := h2_pres bl.st.nextVid.toNat (h1_nv.symm ▸ Nat.lt_succ_self _)
      simp only [UInt32.ofNat_toNat] at hpres
      rw [hpres]
      refine ⟨Nat.lt_of_lt_of_le h0.1 h2_nlo, fun hm => h0.2.1 (h2_fr _ hm),
        h0.2.2.imp id (fun heq => by rw [heq]; exact Nat.le_refl _),
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k' =>
      have hk2 := h2_sl k' (Nat.lt_of_succ_lt_succ hk)
        (by rw [h1_nv, h1_rem, Nat.add_assoc, Nat.add_comm 1 k']; exact hneed)
      rw [h1_nv, Nat.add_assoc, Nat.add_comm 1 k'] at hk2
      refine ⟨hk2.1, hk2.2.1,
        hk2.2.2.1.imp (h1_fr _) (Nat.le_trans h1_nlo), fun j hj hneed_j => ?_⟩
      cases j with
      | zero =>
        simp only [Nat.add_zero, UInt32.ofNat_toNat] at hneed_j ⊢
        have h0 := h1_sl hneed_j
        have hpres := h2_pres bl.st.nextVid.toNat (h1_nv.symm ▸ Nat.lt_succ_self _)
        simp only [UInt32.ofNat_toNat] at hpres; rw [hpres]
        intro hcol
        rcases h0.2.2 with hm0 | heq0 <;> rcases hk2.2.2.1 with hmk | hgek
        · exact h0.2.1 (hcol ▸ hmk)
        · exact Nat.not_lt.mpr (Nat.le_trans h1_nlo (hcol ▸ hgek)) (hpool.2.1 _ hm0)
        · exact Nat.lt_irrefl _ (hpool.2.1 _ (h1_fr _
            (Eq.subst (motive := (· ∈ _)) (hcol.symm.trans heq0) hmk)))
        · exact Nat.not_lt.mpr (hcol ▸ hgek) (heq0 ▸ h0.1)
      | succ j' =>
        have hj2 := hk2.2.2.2 j' (Nat.lt_of_succ_lt_succ hj)
          (by rw [h1_rem, Nat.add_assoc, Nat.add_comm 1 j']; exact hneed_j)
        rwa [Nat.add_assoc, Nat.add_comm 1 j'] at hj2

private theorem bindOneBlockSlot0_spec (st : RegaSt0) (free : List UInt32) (nxt : UInt32)
    (maxBd : Nat) (hvsz : st.vslot.size = st.nextVid.toNat) (hnv_lt : st.nextVid.toNat + 1 < 2 ^ 32)
    (hpool : SlotPoolInv0 free nxt st.maxSlots maxBd) (hnxt_lt : nxt.toNat + 1 ≤ maxBd) :
    let bo := bindOneBlockSlot0 st free nxt
    bo.vid = st.nextVid ∧ bo.st.nextVid.toNat = st.nextVid.toNat + 1 ∧
    bo.st.vslot.size = st.nextVid.toNat + 1 ∧ bo.st.remUses = st.remUses ∧
    bo.st.revDirs = st.revDirs ∧
    SlotPoolInv0 bo.free bo.nxt bo.st.maxSlots maxBd ∧
    nxt.toNat ≤ bo.nxt.toNat ∧ bo.nxt.toNat ≤ nxt.toNat + 1 ∧
    (arrGetU0 bo.st.vslot st.nextVid).toNat < bo.nxt.toNat ∧
    arrGetU0 bo.st.vslot st.nextVid ∉ bo.free ∧
    (arrGetU0 bo.st.vslot st.nextVid ∈ free ∨ arrGetU0 bo.st.vslot st.nextVid = nxt) ∧
    (∀ x, x ∈ bo.free → x ∈ free) ∧
    (∀ v < st.nextVid.toNat, arrGetU0 bo.st.vslot (UInt32.ofNat v) =
      arrGetU0 st.vslot (UInt32.ofNat v)) := by
  have hnv1 : (st.nextVid + 1).toNat = st.nextVid.toNat + 1 := u32_add1_toNat hnv_lt
  dsimp only [bindOneBlockSlot0]
  have hsp := allocSlot0_spec free nxt st.maxSlots maxBd hpool hnxt_lt
  dsimp only at hsp
  let sp := allocSlot0 free nxt st.maxSlots
  have hslot_eq : arrGetU0 (st.vslot.push sp.slot.toNat) st.nextVid = sp.slot := by
    apply u32_ext_toNat; dsimp only [arrGetU0]
    rw [u32_toNat_ofNat, arrPush_getD, hvsz, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl,
      Nat.mod_eq_of_lt (UInt32.toNat_lt sp.slot)]
  refine ⟨rfl, hnv1, by rw [Array.size_push, hvsz], rfl, rfl,
    hsp.1, hsp.2.2.1, hsp.2.2.2.1, by rw [hslot_eq]; exact hsp.2.1,
    by rw [hslot_eq]; exact fun hm => ((hsp.2.2.2.2.2 sp.slot).mp hm).2 rfl,
    by rw [hslot_eq]; exact hsp.2.2.2.2.1, fun x hx => ((hsp.2.2.2.2.2 x).mp hx).1,
    fun v hv => arrPush_pres_lt6 st.vslot _ st.nextVid hvsz hv⟩

theorem pushFreshVids0_succ_head (m : Nat) (nv : UInt32) (venv : List UInt32) :
    pushFreshVids0 (m + 1) nv venv = (nv + UInt32.ofNat m) :: pushFreshVids0 m nv venv := by
  induction m generalizing nv venv with
  | zero => dsimp only [pushFreshVids0]; rw [u32_add_zero]
  | succ m' ih =>
    change pushFreshVids0 (m' + 1) (nv + 1) (nv :: venv) =
      (nv + UInt32.ofNat (m' + 1)) :: pushFreshVids0 (m' + 1) nv venv
    rw [ih (nv + 1) (nv :: venv)]
    congr 1; apply u32_ext_toNat
    rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_one,
      u32_toNat_ofNat, u32_toNat_ofNat,
      Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_mod_mod, Nat.add_assoc, Nat.add_comm 1 m']

private theorem slotsOfVids0_zero6 (venv : List UInt32) (vslot : Array Nat) (acc : List UInt32) :
    slotsOfVids0 0 venv vslot acc = acc := by
  rw [slotsOfVids0.eq_def]; simp

private theorem slotsOfVids0_succ6 {n : UInt32} (hn : n ≠ 0) (vid : UInt32) (rest : List UInt32)
    (vslot : Array Nat) (acc : List UInt32) :
    slotsOfVids0 n (vid :: rest) vslot acc =
      slotsOfVids0 (n - 1) rest vslot (arrGetU0 vslot vid :: acc) := by
  have h := slotsOfVids0.eq_def n (vid :: rest) vslot acc
  simp only [hn, ↓reduceDIte] at h; exact h

theorem slotsOfVids0_pushFreshVids0 :
    ∀ (m : Nat) (n nv : UInt32) (venv : List UInt32) (vslot : Array Nat) (acc : List UInt32),
      n.toNat = m → nv.toNat + m < 2 ^ 32 →
      slotsOfVids0 n (pushFreshVids0 m nv venv) vslot acc =
        (List.range m).map (fun k => arrGetU0 vslot (nv + UInt32.ofNat k)) ++ acc
  | 0, n, nv, venv, vslot, acc, hn, _ => by
    have hn0 : n = 0 := u32_ext_toNat hn; subst hn0; simp [slotsOfVids0_zero6]
  | m + 1, n, nv, venv, vslot, acc, hn, hlt => by
    have hne : n ≠ 0 := fun h => by subst h; cases hn
    rw [pushFreshVids0_succ_head, slotsOfVids0_succ6 hne]
    rw [slotsOfVids0_pushFreshVids0 m (n - 1) nv venv vslot _ (u32_sub1_succ6 hn)
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_succ m) _) hlt)]
    rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append]

theorem bindBlockParams0_spec :
    ∀ (pts : List Ty0) (venv : List UInt32) (st : RegaSt0) (free : List UInt32) (nxt : UInt32)
      (maxBd : Nat),
      st.vslot.size = st.nextVid.toNat → st.nextVid.toNat + pts.length < 2 ^ 31 →
      SlotPoolInv0 free nxt st.maxSlots maxBd → nxt.toNat + pts.length ≤ maxBd →
      let bb := bindBlockParams0 pts venv st free nxt
      bb.venv = pushFreshVids0 pts.length st.nextVid venv ∧
      bb.st.nextVid.toNat = st.nextVid.toNat + pts.length ∧
      bb.st.vslot.size = st.nextVid.toNat + pts.length ∧
      bb.st.remUses = st.remUses ∧ bb.st.revDirs = st.revDirs ∧
      SlotPoolInv0 bb.free bb.nxt bb.st.maxSlots maxBd ∧
      nxt.toNat ≤ bb.nxt.toNat ∧ bb.nxt.toNat ≤ nxt.toNat + pts.length ∧
      (∀ x, x ∈ bb.free → x ∈ free) ∧
      (∀ v < st.nextVid.toNat, arrGetU0 bb.st.vslot (UInt32.ofNat v) =
        arrGetU0 st.vslot (UInt32.ofNat v)) ∧
      (∀ k < pts.length,
        (arrGetU0 bb.st.vslot (st.nextVid + UInt32.ofNat k)).toNat < bb.nxt.toNat ∧
        arrGetU0 bb.st.vslot (st.nextVid + UInt32.ofNat k) ∉ bb.free ∧
        (arrGetU0 bb.st.vslot (st.nextVid + UInt32.ofNat k) ∈ free ∨
          nxt.toNat ≤ (arrGetU0 bb.st.vslot (st.nextVid + UInt32.ofNat k)).toNat) ∧
        ∀ j < k, arrGetU0 bb.st.vslot (st.nextVid + UInt32.ofNat j) ≠
          arrGetU0 bb.st.vslot (st.nextVid + UInt32.ofNat k))
  | [], venv, st, free, nxt, _, hvsz, _, hpool, _ =>
    ⟨rfl, rfl, hvsz, rfl, rfl, hpool, Nat.le_refl _, Nat.le_refl _, fun _ h => h,
      fun _ _ => rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | _ :: rest, venv, st, free, nxt, maxBd, hvsz, hnv, hpool, hnxt => by
    simp only [List.length_cons] at hnv hnxt ⊢
    dsimp only [bindBlockParams0]
    let bo := bindOneBlockSlot0 st free nxt
    have hnv_1lt : st.nextVid.toNat + 1 < 2 ^ 32 :=
      lt32_of_lt31_6 (Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.le_add_left 1 rest.length) _) hnv)
    have h1 := bindOneBlockSlot0_spec st free nxt maxBd hvsz hnv_1lt hpool
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 rest.length) _) hnxt)
    dsimp only at h1
    obtain ⟨h1_vid, h1_nv, h1_vsz, h1_rem, h1_rev, h1_pool, h1_nlo, h1_nhi,
      h1_slt, h1_snf, h1_sorg, h1_fr, h1_pres⟩ := h1
    have h2 := bindBlockParams0_spec rest (bo.vid :: venv) bo.st bo.free bo.nxt maxBd
      (by dsimp only [bo]; rw [h1_nv, h1_vsz])
      (by dsimp only [bo]; rw [h1_nv, ← add_succ_comm6]; exact hnv) h1_pool
      (Nat.le_trans (Nat.add_le_add_right h1_nhi rest.length) (add_le_of_add_succ_le6 hnxt))
    dsimp only [bo] at h2
    obtain ⟨h2_venv, h2_nv, h2_vsz, h2_rem, h2_rev, h2_pool, h2_nlo, h2_nhi,
      h2_fr, h2_pres, h2_sl⟩ := h2
    have hnv1 : (bindOneBlockSlot0 st free nxt).st.nextVid = st.nextVid + 1 :=
      u32_eq_add_of_toNat h1_nv hnv_1lt
    have hvenv_eq : pushFreshVids0 rest.length (bindOneBlockSlot0 st free nxt).st.nextVid
        ((bindOneBlockSlot0 st free nxt).vid :: venv) =
        pushFreshVids0 (rest.length + 1) st.nextVid venv := by
      rw [h1_vid, hnv1]; dsimp only [pushFreshVids0]
    refine ⟨by rw [h2_venv, ← hvenv_eq], by rw [h2_nv, h1_nv, ← add_succ_comm6],
      by rw [h2_vsz, h1_nv, ← add_succ_comm6], h2_rem.trans h1_rem, h2_rev.trans h1_rev,
      h2_pool, Nat.le_trans h1_nlo h2_nlo,
      Nat.le_trans h2_nhi (add_succ_comm6 _ _ ▸ Nat.add_le_add_right h1_nhi rest.length),
      fun x hx => h1_fr x (h2_fr x hx),
      fun v hv => (h2_pres v (h1_nv.symm ▸ Nat.lt_succ_of_lt hv)).trans (h1_pres v hv),
      fun k hk => ?_⟩
    cases k with
    | zero =>
      rw [u32_add_zero]
      have hpres := h2_pres st.nextVid.toNat (h1_nv.symm ▸ Nat.lt_succ_self _)
      simp only [UInt32.ofNat_toNat] at hpres; rw [hpres]
      refine ⟨Nat.lt_of_lt_of_le h1_slt h2_nlo, fun hm => h1_snf (h2_fr _ hm),
        h1_sorg.imp id (fun heq => by rw [heq]; exact Nat.le_refl _),
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k' =>
      have hk2 := h2_sl k' (Nat.lt_of_succ_lt_succ hk)
      rw [hnv1, u32_add_assoc_one6 hnv (Nat.lt_of_succ_lt_succ hk)] at hk2
      refine ⟨hk2.1, hk2.2.1, hk2.2.2.1.imp (h1_fr _) (Nat.le_trans h1_nlo), fun j hj => ?_⟩
      cases j with
      | zero =>
        rw [u32_add_zero]
        have hpres := h2_pres st.nextVid.toNat (h1_nv.symm ▸ Nat.lt_succ_self _)
        simp only [UInt32.ofNat_toNat] at hpres; rw [hpres]
        intro hcol
        rcases h1_sorg with hm0 | heq0 <;> rcases hk2.2.2.1 with hmk | hgek
        · exact h1_snf (hcol ▸ hmk)
        · exact Nat.not_lt.mpr (Nat.le_trans h1_nlo (hcol ▸ hgek)) (hpool.2.1 _ hm0)
        · exact Nat.lt_irrefl _ (hpool.2.1 _ (h1_fr _
            (Eq.subst (motive := (· ∈ _)) (hcol.symm.trans heq0) hmk)))
        · exact Nat.not_lt.mpr (hcol ▸ hgek) (heq0 ▸ h1_slt)
      | succ j' =>
        have hj2 := hk2.2.2.2 j' (Nat.lt_of_succ_lt_succ hj)
        rwa [u32_add_assoc_one6 hnv (Nat.lt_trans (Nat.lt_of_succ_lt_succ hj)
          (Nat.lt_of_succ_lt_succ hk))] at hj2

theorem bindBlockParams0_spec_clean :
    ∀ (pts : List Ty0) (venv : List UInt32) (st : RegaSt0) (free : List UInt32) (nxt : UInt32)
      (maxBd : Nat),
      st.vslot.size = st.nextVid.toNat → st.nextVid.toNat + pts.length < 2 ^ 31 →
      SlotPoolInv0 free nxt st.maxSlots maxBd → nxt.toNat + pts.length ≤ maxBd →
      let bb := bindBlockParams0 pts venv st free nxt
      bb.venv = pushFreshVids0 pts.length st.nextVid venv ∧
      bb.st.nextVid.toNat = st.nextVid.toNat + pts.length ∧
      bb.st.vslot.size = st.nextVid.toNat + pts.length ∧
      bb.st.remUses = st.remUses ∧ bb.st.revDirs = st.revDirs ∧
      SlotPoolInv0 bb.free bb.nxt bb.st.maxSlots maxBd ∧
      nxt.toNat ≤ bb.nxt.toNat ∧ bb.nxt.toNat ≤ nxt.toNat + pts.length ∧
      (∀ x, x ∈ bb.free → x ∈ free) ∧
      (∀ v < st.nextVid.toNat, arrGetU0 bb.st.vslot (UInt32.ofNat v) =
        arrGetU0 st.vslot (UInt32.ofNat v)) ∧
      (∀ k < pts.length,
        (arrGetU0 bb.st.vslot (st.nextVid + UInt32.ofNat k)).toNat < bb.nxt.toNat ∧
        arrGetU0 bb.st.vslot (st.nextVid + UInt32.ofNat k) ∉ bb.free ∧
        (arrGetU0 bb.st.vslot (st.nextVid + UInt32.ofNat k) ∈ free ∨
          nxt.toNat ≤ (arrGetU0 bb.st.vslot (st.nextVid + UInt32.ofNat k)).toNat) ∧
        ∀ j < k, arrGetU0 bb.st.vslot (st.nextVid + UInt32.ofNat j) ≠
          arrGetU0 bb.st.vslot (st.nextVid + UInt32.ofNat k)) :=
  fun pts venv st free nxt maxBd hv hnv hp hnx =>
    bindBlockParams0_spec pts venv st free nxt maxBd hv hnv hp hnx

theorem bindEntryArgs0_spec :
    ∀ (ts : List Ty0) (i : UInt32) (venv : List UInt32) (st : RegaSt0) (maxBd : Nat),
      st.vslot.size = st.nextVid.toNat → st.nextVid = i →
      i.toNat + ts.length ≤ maxBd → maxBd < 2 ^ 31 →
      st.maxSlots.toNat = i.toNat →
      let bl := bindEntryArgs0 ts i venv st
      bl.venv = pushFreshVids0 ts.length st.nextVid venv ∧
      bl.free = [] ∧
      bl.nxt.toNat = i.toNat + ts.length ∧
      bl.st.nextVid.toNat = i.toNat + ts.length ∧
      bl.st.vslot.size = i.toNat + ts.length ∧
      bl.st.remUses = st.remUses ∧
      SlotPoolInv0 bl.free bl.nxt bl.st.maxSlots maxBd ∧
      (∀ v < i.toNat, arrGetU0 bl.st.vslot (UInt32.ofNat v) =
        arrGetU0 st.vslot (UInt32.ofNat v)) ∧
      (∀ k < ts.length,
        arrGetU0 bl.st.vslot (UInt32.ofNat (i.toNat + k)) = UInt32.ofNat (i.toNat + k)) := by
  intro ts
  induction ts with
  | nil =>
    intro i venv st maxBd hvsz hnv hbd hmax hms
    dsimp only [bindEntryArgs0, pushFreshVids0]; rw [List.length_nil, Nat.add_zero] at hbd ⊢
    refine ⟨rfl, rfl, rfl, by rw [hnv], by rw [hvsz, hnv], rfl,
      ⟨List.nodup_nil, (fun _ h => nomatch h), hms.symm ▸ Nat.le_refl _, hms.symm ▸ hbd, hmax⟩,
      fun _ _ => rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | cons t rest ih =>
    intro i venv st maxBd hvsz hnv hbd hmax hms
    simp only [List.length_cons] at hbd ⊢
    have hi1 : (i + 1).toNat = i.toNat + 1 :=
      u32_add1_toNat (lt32_of_lt31_6 (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 rest.length) _) hbd) hmax))
    let st1 := bindOneEntryArg0 i t st
    have hms1 : st1.maxSlots.toNat = (i + 1).toNat := by
      dsimp only [st1, bindOneEntryArg0]; rw [u32Max0_toNat, hi1, hms]
      exact Nat.max_eq_right (Nat.le_succ _)
    have hih := ih (i + 1) (st.nextVid :: venv) st1 maxBd
      (by dsimp only [st1, bindOneEntryArg0]; rw [Array.size_push, hvsz, hnv, hi1])
      (by dsimp only [st1, bindOneEntryArg0]; rw [hnv])
      (by rw [hi1]; exact add_le_of_add_succ_le6 hbd) hmax hms1
    dsimp only [bindEntryArgs0, pushFreshVids0] at hih ⊢
    have heq_v : pushFreshVids0 rest.length st1.nextVid (st.nextVid :: venv) =
        pushFreshVids0 rest.length (st.nextVid + 1) (st.nextVid :: venv) := rfl
    refine ⟨hih.1.trans heq_v, hih.2.1, by rw [hih.2.2.1, hi1, ← add_succ_comm6],
      by rw [hih.2.2.2.1, hi1, ← add_succ_comm6], by rw [hih.2.2.2.2.1, hi1, ← add_succ_comm6],
      hih.2.2.2.2.2.1, hih.2.2.2.2.2.2.1, fun v hv => ?_, fun k hk => ?_⟩
    · rw [hih.2.2.2.2.2.2.2.1 v (hi1.symm ▸ Nat.lt_succ_of_lt hv)]
      exact arrPush_pres_lt6 st.vslot _ i (hnv ▸ hvsz) hv
    · cases k with
      | zero =>
        simp only [Nat.add_zero]
        rw [hih.2.2.2.2.2.2.2.1 i.toNat (hi1.symm ▸ Nat.lt_succ_self _)]
        dsimp only [st1, bindOneEntryArg0, arrGetU0]
        rw [arrPush_getD, hvsz, hnv, u32_toNat_ofNat, Nat.mod_eq_of_lt (UInt32.toNat_lt i),
          ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
      | succ k' =>
        have hk2 := hih.2.2.2.2.2.2.2.2 k' (Nat.lt_of_succ_lt_succ hk)
        rwa [hi1, Nat.add_assoc, Nat.add_comm 1 k'] at hk2

private theorem allocSlot0_maxSlots_le (free : List UInt32) (nxt maxSl : UInt32) :
    maxSl.toNat ≤ (allocSlot0 free nxt maxSl).maxSlots.toNat := by
  cases free <;> dsimp only [allocSlot0] <;> rw [u32Max0_toNat] <;> exact Nat.le_max_left _ _

private theorem bindOneSlot0_maxSlots_le (esc : Array Nat) (reg : Reg64) (st : RegaSt0)
    (free : List UInt32) (nxt : UInt32) :
    st.maxSlots.toNat ≤ (bindOneSlot0 esc reg st free nxt).st.maxSlots.toNat := by
  dsimp only [bindOneSlot0]; split
  · exact allocSlot0_maxSlots_le free nxt st.maxSlots
  · exact Nat.le_refl _

theorem bindRetsN0_maxSlots_le (esc : Array Nat) :
    ∀ (m : Nat) (rem idx : UInt32) (bl : BindListOut0),
      rem.toNat = m → bl.st.maxSlots.toNat ≤ (bindRetsN0 esc rem idx bl).st.maxSlots.toNat
  | 0, rem, idx, bl, hrem => by
    have hr0 : rem = 0 := u32_ext_toNat hrem
    subst hr0; rw [bindRetsN0_zero6]; exact Nat.le_refl _
  | m + 1, rem, idx, bl, hrem => by
    have hne : rem ≠ 0 := fun h => by subst h; cases hrem
    let bo := bindOneSlot0 esc (abiRegAt0 true idx) bl.st bl.free bl.nxt
    rw [bindRetsN0_succ6 esc hne]
    exact Nat.le_trans (bindOneSlot0_maxSlots_le esc (abiRegAt0 true idx) bl.st bl.free bl.nxt)
      (bindRetsN0_maxSlots_le esc m (rem - 1) (idx + 1)
        ⟨bo.vid :: bl.venv, bo.st, bo.free, bo.nxt⟩ (u32_sub1_succ6 hrem))

private theorem bindOneBlockSlot0_maxSlots_le (st : RegaSt0) (free : List UInt32)
    (nxt : UInt32) :
    st.maxSlots.toNat ≤ (bindOneBlockSlot0 st free nxt).st.maxSlots.toNat :=
  allocSlot0_maxSlots_le free nxt st.maxSlots

theorem bindBlockParams0_maxSlots_le :
    ∀ (pts : List Ty0) (venv : List UInt32) (st : RegaSt0) (free : List UInt32) (nxt : UInt32),
      st.maxSlots.toNat ≤ (bindBlockParams0 pts venv st free nxt).st.maxSlots.toNat
  | [], _, st, _, _ => Nat.le_refl _
  | _ :: rest, venv, st, free, nxt => by
    dsimp only [bindBlockParams0]
    let bo := bindOneBlockSlot0 st free nxt
    exact Nat.le_trans (bindOneBlockSlot0_maxSlots_le st free nxt)
      (bindBlockParams0_maxSlots_le rest (bo.vid :: venv) bo.st bo.free bo.nxt)

end LeanQbe.T.Bootstrap0
