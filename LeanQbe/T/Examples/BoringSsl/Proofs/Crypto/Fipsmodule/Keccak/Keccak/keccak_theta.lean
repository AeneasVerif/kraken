/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional & DOIT CT (`ObsSem.ct`) Proofs for `keccak_theta`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open scoped LeanQbe.T.FC

private theorem wpRoInd_let_1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {t : Ty} {ts : List Ty} {op : Op Val (t :: ts)} {k : Tup Val (t :: ts) → Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (h : op.wp (fun vs => wpRoInd ro Γ Ψ Q X (k vs) m)) :
    wpRoInd ro Γ Ψ Q X (.let_ op k) m := h

private theorem wpRoInd_load_1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {t : Ty} {a : Arg Val i64} {v : Val t} {k : Val t → Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (hld : loadVal (roLoadMem ro.mem m) t a.val = some v)
    (hk : wpRoInd ro Γ Ψ Q X (k v) m) :
    wpRoInd ro Γ Ψ Q X (.load t a k) m := ⟨v, hld, hk⟩

private theorem wpRoInd_store_1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {t : Ty} {v : Arg Val t} {a : Arg Val i64} {k : Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (hst : storeOk m t a.val) (hk : wpRoInd ro Γ Ψ Q X k (storeMem m t a.val v.val)) :
    wpRoInd ro Γ Ψ Q X (.store v a k) m := ⟨hst, hk⟩

private theorem wpRoInd_jnz_1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {c : Arg Val Ty.bool} {t e : Expr Val Cont rs} {Q : Post rs} {X : XPost} {m : Mem 64}
    (ht : c.val = true → wpRoInd ro Γ Ψ Q X t m)
    (hf : c.val = false → wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X (.jnz c t e) m := ⟨ht, hf⟩

private theorem wpGenRo_ct_let_1 {ro : RoState} {Γ : WpEnvG LeakTrace}
    {Ψ : CodeSpecEnvG LeakTrace} {rs : List Ty} {t : Ty} {ts : List Ty} {op : Op Val (t :: ts)}
    {k : Tup Val (t :: ts) → Expr Val (ContG LeakTrace) rs}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (h : op.wp (fun vs => OpCode.isDoitSafe op.code = true ∧
      wpGenRo ro ObsSem.ct Γ Ψ Q X (k vs) m tr)) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.let_ op k) m tr := h

private theorem wpGenRo_ct_load_1 {ro : RoState} {Γ : WpEnvG LeakTrace}
    {Ψ : CodeSpecEnvG LeakTrace} {rs : List Ty} {t : Ty} {a : Arg Val i64} {v : Val t}
    {k : Val t → Expr Val (ContG LeakTrace) rs} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace}
    (hld : loadVal (roLoadMem ro.mem m) t a.val = some v)
    (hk : wpGenRo ro ObsSem.ct Γ Ψ Q X (k v) m (tr ++ [.load t a.val])) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.load t a k) m tr := ⟨v, hld, hk⟩

private theorem wpGenRo_ct_store_1 {ro : RoState} {Γ : WpEnvG LeakTrace}
    {Ψ : CodeSpecEnvG LeakTrace} {rs : List Ty} {t : Ty} {v : Arg Val t} {a : Arg Val i64}
    {k : Expr Val (ContG LeakTrace) rs} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace}
    (hst : storeOk m t a.val)
    (hk : wpGenRo ro ObsSem.ct Γ Ψ Q X k (storeMem m t a.val v.val) (tr ++ [.store t a.val])) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.store v a k) m tr := ⟨hst, hk⟩

private theorem wpGenRo_ct_jnz_1 {ro : RoState} {Γ : WpEnvG LeakTrace}
    {Ψ : CodeSpecEnvG LeakTrace} {rs : List Ty} {c : Arg Val Ty.bool}
    {t e : Expr Val (ContG LeakTrace) rs} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace}
    (ht : c.val = true → wpGenRo ro ObsSem.ct Γ Ψ Q X t m (tr ++ [.branch c.val]))
    (hf : c.val = false → wpGenRo ro ObsSem.ct Γ Ψ Q X e m (tr ++ [.branch c.val])) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.jnz c t e) m tr := ⟨ht, hf⟩

private theorem wpGenRo_ct_call_1 {ro : RoState} {Γ : WpEnvG LeakTrace}
    {Ψ : CodeSpecEnvG LeakTrace} {as bs rs : List Ty} {hint : InlineHint} {f : Sym}
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val (ContG LeakTrace) rs}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (hc : Γ.call f as bs (vals args) m (tr ++ [.call f])
      (fun r m' tr' => wpGenRo ro ObsSem.ct Γ Ψ Q X (k r) m' tr') X) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.call f (hint := hint) args k) m tr :=
  ⟨_, _, hc, fun _ _ _ hr => hr, fun _ _ _ _ _ hx => hx⟩

private theorem wpGenRo_ct_loop_inv {ro : RoState} {Γ : WpEnvG LeakTrace}
    {Ψ : CodeSpecEnvG LeakTrace} {ts rs : List Ty}
    {b : Tup (ContG LeakTrace) [ts] → Tup Val ts → Expr Val (ContG LeakTrace) rs}
    {entry : Tup (ContG LeakTrace) [ts] → Expr Val (ContG LeakTrace) rs}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (Inv : Tup Val ts → Mem 64 → LeakTrace → Prop)
    (meas : Tup Val ts → Mem 64 → LeakTrace → Nat)
    (hEntry : ∀ J : ContG LeakTrace ts,
      (∀ xs m' tr', Inv xs m' tr' → J xs m' tr') →
        wpGenRo ro ObsSem.ct Γ Ψ Q X (entry (J, ())) m tr)
    (hStep : ∀ (J : ContG LeakTrace ts) xs m' tr', Inv xs m' tr' →
      (∀ xs' m'' tr'', meas xs' m'' tr'' < meas xs m' tr' → Inv xs' m'' tr'' → J xs' m'' tr'') →
      wpGenRo ro ObsSem.ct Γ Ψ Q X (b (J, ()) xs) m' tr') :
    wpGenRo ro ObsSem.ct Γ Ψ Q X
      (.group (sig := [ts]) (fun Js => .cons (b Js) .nil) entry) m tr := by
  intro ⟨J, ⟨⟩⟩ hc
  have hInv : ∀ n xs m' tr', meas xs m' tr' = n → Inv xs m' tr' → J xs m' tr' := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro xs m' tr' hmeas hi
      exact hc.1 xs m' tr' (hStep J xs m' tr' hi (fun xs' m'' tr'' hlt hi' =>
        ih _ (by omega) xs' m'' tr'' rfl hi'))
  exact hEntry J (fun xs m' tr' hi => hInv _ xs m' tr' rfl hi)

private theorem bv64_row_off (y j : Nat) (hy : y < 5) (hj : j < 5) :
    (BitVec.ofNat 64 y * (5 : BitVec 64) + BitVec.ofNat 64 j) * (8 : BitVec 64) =
      BitVec.ofNat 64 (8 * (5 * y + j)) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (by omega : y < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : y * 5 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : y * 5 + j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (y * 5 + j) * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * (5 * y + j) < 2 ^ 64)]
  omega

private theorem row_off0 (y : BitVec 64) (hy : y.toNat < 5) :
    (y * (5 : BitVec 64)) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * (5 * y.toNat)) := by
  have h := bv64_row_off y.toNat 0 hy (by decide); simpa [BitVec.ofNat_toNat] using h

private theorem row_off1 (y : BitVec 64) (hy : y.toNat < 5) :
    (y * (5 : BitVec 64) + (1 : BitVec 64)) * (8 : BitVec 64) =
      BitVec.ofNat 64 (8 * (5 * y.toNat + 1)) := by
  have h := bv64_row_off y.toNat 1 hy (by decide); rw [BitVec.ofNat_toNat] at h; exact h

private theorem row_off2 (y : BitVec 64) (hy : y.toNat < 5) :
    (y * (5 : BitVec 64) + (2 : BitVec 64)) * (8 : BitVec 64) =
      BitVec.ofNat 64 (8 * (5 * y.toNat + 2)) := by
  have h := bv64_row_off y.toNat 2 hy (by decide); rw [BitVec.ofNat_toNat] at h; exact h

private theorem row_off3 (y : BitVec 64) (hy : y.toNat < 5) :
    (y * (5 : BitVec 64) + (3 : BitVec 64)) * (8 : BitVec 64) =
      BitVec.ofNat 64 (8 * (5 * y.toNat + 3)) := by
  have h := bv64_row_off y.toNat 3 hy (by decide); rw [BitVec.ofNat_toNat] at h; exact h

private theorem row_off4 (y : BitVec 64) (hy : y.toNat < 5) :
    (y * (5 : BitVec 64) + (4 : BitVec 64)) * (8 : BitVec 64) =
      BitVec.ofNat 64 (8 * (5 * y.toNat + 4)) := by
  have h := bv64_row_off y.toNat 4 hy (by decide); rw [BitVec.ofNat_toNat] at h; exact h

private def thetaApplyRows (st : List (BitVec 64)) (d0 d1 d2 d3 d4 : BitVec 64)
    (rows : Nat) : List (BitVec 64) :=
  (List.range 25).map fun idx =>
    if idx < 5 * rows then
      let dx := match idx % 5 with
        | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | _ => d4
      st.getD idx 0#64 ^^^ dx
    else st.getD idx 0#64

private theorem thetaApplyRows_zero (st : List (BitVec 64)) (d0 d1 d2 d3 d4 : BitVec 64)
    (hl : st.length = 25) : thetaApplyRows st d0 d1 d2 d3 d4 0 = st := by
  unfold thetaApplyRows
  apply List.ext_getElem
  · simp [hl]
  · intro i _ h2
    simp only [List.getElem_map, List.getElem_range, Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem thetaApplyRows_len (st : List (BitVec 64)) (d0 d1 d2 d3 d4 : BitVec 64) (y : Nat) :
    (thetaApplyRows st d0 d1 d2 d3 d4 y).length = 25 := by simp [thetaApplyRows]

private theorem thetaApplyRows_step (st : List (BitVec 64)) (d0 d1 d2 d3 d4 : BitVec 64)
    (y : Nat) (hy : y < 5) :
    let cur := thetaApplyRows st d0 d1 d2 d3 d4 y
    let r := 5 * y
    let s1 := cur.set r (cur.getD r 0#64 ^^^ d0)
    let s2 := s1.set (r + 1) (s1.getD (r + 1) 0#64 ^^^ d1)
    let s3 := s2.set (r + 2) (s2.getD (r + 2) 0#64 ^^^ d2)
    let s4 := s3.set (r + 3) (s3.getD (r + 3) 0#64 ^^^ d3)
    s4.set (r + 4) (s4.getD (r + 4) 0#64 ^^^ d4) =
      thetaApplyRows st d0 d1 d2 d3 d4 (y + 1) := by
  dsimp only
  apply List.ext_getElem
  · simp [thetaApplyRows]
  · intro i h1 _
    have hi : i < 25 := by simp [thetaApplyRows] at h1; exact h1
    have hcur_get : ∀ j < 5, (thetaApplyRows st d0 d1 d2 d3 d4 y).getD (5 * y + j) 0#64 =
        st.getD (5 * y + j) 0#64 := fun j hj => by
      simp only [thetaApplyRows, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : 5 * y + j < 25), Option.map_some, Option.getD_some,
        show ¬ (5 * y + j < 5 * y) by omega, ↓reduceIte]
    have hcur0 : (thetaApplyRows st d0 d1 d2 d3 d4 y).getD (5 * y) 0#64 = st.getD (5 * y) 0#64 := by
      simpa using hcur_get 0 (by decide)
    have hset_ne : ∀ (l : List (BitVec 64)) (a b : Nat) (v : BitVec 64), a ≠ b →
        (l.set a v).getD b 0#64 = l.getD b 0#64 := fun l a b v hne => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
    simp only [hset_ne _ (5 * y + 3) (5 * y + 4) _ (by omega),
      hset_ne _ (5 * y + 2) (5 * y + 4) _ (by omega),
      hset_ne _ (5 * y + 1) (5 * y + 4) _ (by omega),
      hset_ne _ (5 * y) (5 * y + 4) _ (by omega),
      hset_ne _ (5 * y + 2) (5 * y + 3) _ (by omega),
      hset_ne _ (5 * y + 1) (5 * y + 3) _ (by omega),
      hset_ne _ (5 * y) (5 * y + 3) _ (by omega),
      hset_ne _ (5 * y + 1) (5 * y + 2) _ (by omega),
      hset_ne _ (5 * y) (5 * y + 2) _ (by omega),
      hset_ne _ (5 * y) (5 * y + 1) _ (by omega),
      hcur0, hcur_get 1 (by decide), hcur_get 2 (by decide),
      hcur_get 3 (by decide), hcur_get 4 (by decide)]
    simp only [thetaApplyRows, List.getElem_map, List.getElem_range]
    by_cases h4 : i = 5 * y + 4
    · subst h4; rw [List.getElem_set_self]
      have hm : (5 * y + 4) % 5 = 4 := by omega
      simp [hm, show 5 * y + 4 < 5 * (y + 1) by omega]
    · rw [List.getElem_set_ne (Ne.symm h4)]
      by_cases h3 : i = 5 * y + 3
      · subst h3; rw [List.getElem_set_self]
        have hm : (5 * y + 3) % 5 = 3 := by omega
        simp [hm, show 5 * y + 3 < 5 * (y + 1) by omega]
      · rw [List.getElem_set_ne (Ne.symm h3)]
        by_cases h2 : i = 5 * y + 2
        · subst h2; rw [List.getElem_set_self]
          have hm : (5 * y + 2) % 5 = 2 := by omega
          simp [hm, show 5 * y + 2 < 5 * (y + 1) by omega]
        · rw [List.getElem_set_ne (Ne.symm h2)]
          by_cases h1' : i = 5 * y + 1
          · subst h1'; rw [List.getElem_set_self]
            have hm : (5 * y + 1) % 5 = 1 := by omega
            simp [hm, show 5 * y + 1 < 5 * (y + 1) by omega]
          · rw [List.getElem_set_ne (Ne.symm h1')]
            by_cases h0 : i = 5 * y
            · subst h0; rw [List.getElem_set_self]
              have hm : (5 * y) % 5 = 0 := by omega
              simp [hm, show 5 * y < 5 * (y + 1) by omega]
            · rw [List.getElem_set_ne (Ne.symm h0)]
              simp only [List.getElem_map, List.getElem_range]
              by_cases hlt : i < 5 * y
              · simp [hlt, show i < 5 * (y + 1) by omega]
              · simp [hlt, show ¬ (i < 5 * (y + 1)) by omega]

private theorem thetaApplyRows_five_eq_keccakTheta (st : List (BitVec 64)) (hl : st.length = 25) :
    let col : Nat → BitVec 64 := fun x =>
      st.getD x 0#64 ^^^ st.getD (x + 5) 0#64 ^^^ st.getD (x + 10) 0#64 ^^^
        st.getD (x + 15) 0#64 ^^^ st.getD (x + 20) 0#64
    let d0 := col 4 ^^^ (rotl64 (UInt64.ofBitVec (col 1)) 1).toBitVec
    let d1 := col 0 ^^^ (rotl64 (UInt64.ofBitVec (col 2)) 1).toBitVec
    let d2 := col 1 ^^^ (rotl64 (UInt64.ofBitVec (col 3)) 1).toBitVec
    let d3 := col 2 ^^^ (rotl64 (UInt64.ofBitVec (col 4)) 1).toBitVec
    let d4 := col 3 ^^^ (rotl64 (UInt64.ofBitVec (col 0)) 1).toBitVec
    thetaApplyRows st d0 d1 d2 d3 d4 5 = u64ToBv64List (keccakTheta (bv64ToU64List st)) := by
  dsimp only
  unfold thetaApplyRows u64ToBv64List keccakTheta bv64ToU64List
  rw [List.map_map]
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, Function.comp,
      show i < 5 * 5 by omega, ↓reduceIte]
    have hg : ∀ k < 25, (st.map UInt64.ofBitVec).getD k 0 = UInt64.ofBitVec (st.getD k 0#64) :=
      fun k hk => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : k < st.length)]; rfl
    have hlane : ∀ x y, x < 5 → y < 5 →
        laneAt (st.map UInt64.ofBitVec) x y = UInt64.ofBitVec (st.getD (5 * y + x) 0#64) :=
      fun x y hx hy => by
        unfold laneAt; rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, hg _ (by omega)]
    have hcol : ∀ x < 5,
        (laneAt (st.map UInt64.ofBitVec) x 0 ^^^ laneAt (st.map UInt64.ofBitVec) x 1 ^^^
          laneAt (st.map UInt64.ofBitVec) x 2 ^^^ laneAt (st.map UInt64.ofBitVec) x 3 ^^^
          laneAt (st.map UInt64.ofBitVec) x 4) =
          UInt64.ofBitVec (st.getD x 0#64 ^^^ st.getD (x + 5) 0#64 ^^^ st.getD (x + 10) 0#64 ^^^
            st.getD (x + 15) 0#64 ^^^ st.getD (x + 20) 0#64) := fun x hx => by
      rw [hlane x 0 hx (by decide), hlane x 1 hx (by decide), hlane x 2 hx (by decide),
          hlane x 3 hx (by decide), hlane x 4 hx (by decide)]
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_comm (5 * _) x]
      apply UInt64.eq_of_toBitVec_eq; simp [UInt64.toBitVec_xor]
    rw [hg i h1, UInt64.toBitVec_xor, UInt64.toBitVec_xor]
    congr 1
    have hm : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
    rcases hm with h | h | h | h | h
    · simp only [h, show (0 + 4) % 5 = 4 from rfl, show (0 + 1) % 5 = 1 from rfl,
        hcol 4 (by decide), hcol 1 (by decide)]
    · simp only [h, show (1 + 4) % 5 = 0 from rfl, show (1 + 1) % 5 = 2 from rfl,
        hcol 0 (by decide), hcol 2 (by decide)]
    · simp only [h, show (2 + 4) % 5 = 1 from rfl, show (2 + 1) % 5 = 3 from rfl,
        hcol 1 (by decide), hcol 3 (by decide)]
    · simp only [h, show (3 + 4) % 5 = 2 from rfl, show (3 + 1) % 5 = 4 from rfl,
        hcol 2 (by decide), hcol 4 (by decide)]
    · simp only [h, show (4 + 4) % 5 = 3 from rfl, show (4 + 1) % 5 = 0 from rfl,
        hcol 3 (by decide), hcol 0 (by decide)]

/-- WP soundness proof for `keccak_theta` against `keccakThetaSpec`. -/
public theorem keccak_theta_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCol : Γ.Has "keccak_col_xor" keccakColXorSpec)
    (hRotl : Γ.Has "keccak_rotl64" keccakRotl64Spec) :
    ∀ xs m Q X, keccakThetaSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ keccak_theta_body xs m Q X := by
  rintro ⟨stPtr, ⟨⟩⟩ m Q X ⟨st, R, hstL, hd0, hm0, hQ⟩
  unfold Func.wpRoInd keccak_theta_body
  dsimp only
  refine wpRoInd_call_m hCol ⟨st, R, hstL, by decide, hm0, ?_⟩
  refine wpRoInd_call_m hCol ⟨st, R, hstL, by decide, hm0, ?_⟩
  refine wpRoInd_call_m hCol ⟨st, R, hstL, by decide, hm0, ?_⟩
  refine wpRoInd_call_m hCol ⟨st, R, hstL, by decide, hm0, ?_⟩
  refine wpRoInd_call_m hCol ⟨st, R, hstL, by decide, hm0, ?_⟩
  repeat (first
    | (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64])
    | refine wpRoInd_call_m hRotl ⟨by decide, by decide, ?_⟩)
  simp only [show (0 : BitVec 64).toNat = 0 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
    show (2 : BitVec 64).toNat = 2 from rfl, show (3 : BitVec 64).toNat = 3 from rfl,
    show (4 : BitVec 64).toNat = 4 from rfl, show (1 : BitVec 32).toNat = 1 from rfl]
  generalize hd0Def : st.getD 4 0#64 ^^^ st.getD (4 + 5) 0#64 ^^^ st.getD (4 + 10) 0#64 ^^^
    st.getD (4 + 15) 0#64 ^^^ st.getD (4 + 20) 0#64 ^^^
    (rotl64 (UInt64.ofBitVec (st.getD 1 0#64 ^^^ st.getD (1 + 5) 0#64 ^^^ st.getD (1 + 10) 0#64 ^^^
      st.getD (1 + 15) 0#64 ^^^ st.getD (1 + 20) 0#64)) 1).toBitVec = d0
  generalize hd1Def : st.getD 0 0#64 ^^^ st.getD (0 + 5) 0#64 ^^^ st.getD (0 + 10) 0#64 ^^^
    st.getD (0 + 15) 0#64 ^^^ st.getD (0 + 20) 0#64 ^^^
    (rotl64 (UInt64.ofBitVec (st.getD 2 0#64 ^^^ st.getD (2 + 5) 0#64 ^^^ st.getD (2 + 10) 0#64 ^^^
      st.getD (2 + 15) 0#64 ^^^ st.getD (2 + 20) 0#64)) 1).toBitVec = d1
  generalize hd2Def : st.getD 1 0#64 ^^^ st.getD (1 + 5) 0#64 ^^^ st.getD (1 + 10) 0#64 ^^^
    st.getD (1 + 15) 0#64 ^^^ st.getD (1 + 20) 0#64 ^^^
    (rotl64 (UInt64.ofBitVec (st.getD 3 0#64 ^^^ st.getD (3 + 5) 0#64 ^^^ st.getD (3 + 10) 0#64 ^^^
      st.getD (3 + 15) 0#64 ^^^ st.getD (3 + 20) 0#64)) 1).toBitVec = d2
  generalize hd3Def : st.getD 2 0#64 ^^^ st.getD (2 + 5) 0#64 ^^^ st.getD (2 + 10) 0#64 ^^^
    st.getD (2 + 15) 0#64 ^^^ st.getD (2 + 20) 0#64 ^^^
    (rotl64 (UInt64.ofBitVec (st.getD 4 0#64 ^^^ st.getD (4 + 5) 0#64 ^^^ st.getD (4 + 10) 0#64 ^^^
      st.getD (4 + 15) 0#64 ^^^ st.getD (4 + 20) 0#64)) 1).toBitVec = d3
  generalize hd4Def : st.getD 3 0#64 ^^^ st.getD (3 + 5) 0#64 ^^^ st.getD (3 + 10) 0#64 ^^^
    st.getD (3 + 15) 0#64 ^^^ st.getD (3 + 20) 0#64 ^^^
    (rotl64 (UInt64.ofBitVec (st.getD 0 0#64 ^^^ st.getD (0 + 5) 0#64 ^^^ st.getD (0 + 10) 0#64 ^^^
      st.getD (0 + 15) 0#64 ^^^ st.getD (0 + 20) 0#64)) 1).toBitVec = d4
  let InvT : Tup Val [i64] → Mem 64 → Prop := fun (y, ()) mt =>
    y.toNat ≤ 5 ∧ (array64 stPtr (thetaApplyRows st d0 d1 d2 d3 d4 y.toNat) ⋆ R) mt ∧
    mt.inter ro.mem = ∅
  refine wpRoInd_loop_inv InvT (fun (y, ()) _ => 5 - y.toNat) (fun J hJ => ?_)
    (fun J (y, ()) mt hIT ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#64, ()) m ⟨Nat.zero_le _, by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, thetaApplyRows_zero st _ _ _ _ _ hstL]
      exact hm0, hd0⟩
  · rcases hIT with ⟨hyle, hmt, hdt⟩
    dsimp only [Blocks.get]
    refine wpRoInd_let_1 ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
    by_cases hylt : y < 5#64
    · obtain ⟨hyLt, hy1Eq, hy1Le, hdecY⟩ := bv_step_lt hylt
      have hyLt5 : y.toNat < 5 := hyLt
      have hcy : BitVec.ult y (5 : BitVec 64) = true := by simp [BitVec.ult, hyLt5]
      refine wpRoInd_jnz_1 (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcy] at hf; cases hf)
      have ho0 := row_off0 y hyLt5; have ho1 := row_off1 y hyLt5; have ho2 := row_off2 y hyLt5
      have ho3 := row_off3 y hyLt5; have ho4 := row_off4 y hyLt5
      let cur := thetaApplyRows st d0 d1 d2 d3 d4 y.toNat
      have hcurL : cur.length = 25 := thetaApplyRows_len st d0 d1 d2 d3 d4 y.toNat
      let r := 5 * y.toNat
      have hld0 := load_array64_at ro r (by rw [hcurL]; omega) hmt
      obtain ⟨hs0, hm1⟩ := store_array64_at r (cur[r]'(by rw [hcurL]; omega) ^^^ d0)
        (by rw [hcurL]; omega) hmt
      let s1 := cur.set r (cur[r]'(by rw [hcurL]; omega) ^^^ d0)
      have hs1L : s1.length = 25 := by simp [s1, hcurL]
      have hld1 := load_array64_at ro (r + 1) (by rw [hs1L]; omega) hm1
      obtain ⟨hs1, hm2⟩ := store_array64_at (r + 1) (s1[r + 1]'(by rw [hs1L]; omega) ^^^ d1)
        (by rw [hs1L]; omega) hm1
      let s2 := s1.set (r + 1) (s1[r + 1]'(by rw [hs1L]; omega) ^^^ d1)
      have hs2L : s2.length = 25 := by simp [s2, hs1L]
      have hld2 := load_array64_at ro (r + 2) (by rw [hs2L]; omega) hm2
      obtain ⟨hs2, hm3⟩ := store_array64_at (r + 2) (s2[r + 2]'(by rw [hs2L]; omega) ^^^ d2)
        (by rw [hs2L]; omega) hm2
      let s3 := s2.set (r + 2) (s2[r + 2]'(by rw [hs2L]; omega) ^^^ d2)
      have hs3L : s3.length = 25 := by simp [s3, hs2L]
      have hld3 := load_array64_at ro (r + 3) (by rw [hs3L]; omega) hm3
      obtain ⟨hs3, hm4⟩ := store_array64_at (r + 3) (s3[r + 3]'(by rw [hs3L]; omega) ^^^ d3)
        (by rw [hs3L]; omega) hm3
      let s4 := s3.set (r + 3) (s3[r + 3]'(by rw [hs3L]; omega) ^^^ d3)
      have hs4L : s4.length = 25 := by simp [s4, hs3L]
      have hld4 := load_array64_at ro (r + 4) (by rw [hs4L]; omega) hm4
      obtain ⟨hs4, hm5⟩ := store_array64_at (r + 4) (s4[r + 4]'(by rw [hs4L]; omega) ^^^ d4)
        (by rw [hs4L]; omega) hm4
      repeat (first
        | (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64])
        | refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [ho0]; exact hld0) ?_
        | (refine wpRoInd_store_1 (by dsimp only [Arg.val]; rw [ho0]; exact hs0) ?_;
            dsimp only [Arg.val]; rw [ho0])
        | refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [ho1]; exact hld1) ?_
        | (refine wpRoInd_store_1 (by dsimp only [Arg.val]; rw [ho1]; exact hs1) ?_;
            dsimp only [Arg.val]; rw [ho1])
        | refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [ho2]; exact hld2) ?_
        | (refine wpRoInd_store_1 (by dsimp only [Arg.val]; rw [ho2]; exact hs2) ?_;
            dsimp only [Arg.val]; rw [ho2])
        | refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [ho3]; exact hld3) ?_
        | (refine wpRoInd_store_1 (by dsimp only [Arg.val]; rw [ho3]; exact hs3) ?_;
            dsimp only [Arg.val]; rw [ho3])
        | refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [ho4]; exact hld4) ?_
        | (refine wpRoInd_store_1 (by dsimp only [Arg.val]; rw [ho4]; exact hs4) ?_;
            dsimp only [Arg.val]; rw [ho4]))
      dsimp only [wpRoInd, vals, Arg.val]
      have hy1_eq : y + BitVec.signExtend 64 (1 : BitVec 32) = y + 1#64 := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      rw [hy1_eq]
      have hgd : ∀ (l : List (BitVec 64)) (k : Nat) (hk : k < l.length),
          l[k] = l.getD k 0#64 := fun l k hk => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
      have hfin_st : s4.set (r + 4) (s4[r + 4]'(by rw [hs4L]; omega) ^^^ d4) =
          thetaApplyRows st d0 d1 d2 d3 d4 (y.toNat + 1) := by
        rw [hgd s4 (r + 4) (by rw [hs4L]; omega)]
        have h4 : s4 = s3.set (r + 3) (s3.getD (r + 3) 0#64 ^^^ d3) := by
          dsimp only [s4]; rw [hgd s3 (r + 3) (by rw [hs3L]; omega)]
        have h3 : s3 = s2.set (r + 2) (s2.getD (r + 2) 0#64 ^^^ d2) := by
          dsimp only [s3]; rw [hgd s2 (r + 2) (by rw [hs2L]; omega)]
        have h2 : s2 = s1.set (r + 1) (s1.getD (r + 1) 0#64 ^^^ d1) := by
          dsimp only [s2]; rw [hgd s1 (r + 1) (by rw [hs1L]; omega)]
        have h1 : s1 = cur.set r (cur.getD r 0#64 ^^^ d0) := by
          dsimp only [s1]; rw [hgd cur r (by rw [hcurL]; omega)]
        rw [h4, h3, h2, h1]; exact thetaApplyRows_step st d0 d1 d2 d3 d4 y.toNat hyLt5
      rw [hfin_st] at hm5
      exact ih (y + 1#64, ()) _ hdecY ⟨hy1Le, by rw [hy1Eq]; exact hm5,
        storeMem_inter_eq_empty_of_disjoint
          (storeMem_inter_eq_empty_of_disjoint (storeMem_inter_eq_empty_of_disjoint
            (storeMem_inter_eq_empty_of_disjoint (storeMem_inter_eq_empty_of_disjoint hdt hs0)
              hs1) hs2) hs3) hs4⟩
    · have hyEq : y.toNat = 5 := bv_eq_of_le_not_lt hyle hylt
      have hcy : BitVec.ult y (5 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine wpRoInd_jnz_1 (fun ht => by dsimp only [Arg.val] at ht; rw [hcy] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd]
      have hth : thetaApplyRows st d0 d1 d2 d3 d4 5 =
          u64ToBv64List (keccakTheta (bv64ToU64List st)) := by
        rw [← hd0Def, ← hd1Def, ← hd2Def, ← hd3Def, ← hd4Def]
        exact thetaApplyRows_five_eq_keccakTheta st hstL
      rw [hyEq, hth] at hmt
      exact hQ mt hmt hdt

/-- Public-only leakage trace for `keccak_theta(state)`. -/
public def keccakThetaLeak (stPtr : BitVec 64) : LeakTrace :=
  List.replicate 5 (.call "keccak_col_xor") ++
  List.replicate 5 (.call "keccak_rotl64") ++
  (List.range 5).flatMap (fun y =>
    [.branch true] ++
    (List.range 5).flatMap (fun j =>
      [.load i64 (stPtr + BitVec.ofNat 64 (8 * (5 * y + j))),
       .store i64 (stPtr + BitVec.ofNat 64 (8 * (5 * y + j)))])) ++
  [.branch false]

/-- `keccak_theta` is DOIT constant-time (`Func.IsCTRo` over `ObsSem.ct`). -/
public theorem keccak_theta_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace)
    (hColCt : ∀ (stPtr x : BitVec 64) (m : Mem 64) (tr : LeakTrace)
      (Q : PostG LeakTrace [i64]) (X : XPostG LeakTrace),
      x.toNat < 5 → (∃ st R, st.length = 25 ∧ (array64 stPtr st ⋆ R) m) →
      (∀ res, Q (res, ()) m tr) →
      Γ.call "keccak_col_xor" [i64, i64] [i64] (stPtr, x, ()) m tr Q X)
    (hRotlCt : ∀ (x : BitVec 64) (r : BitVec 32) (m : Mem 64) (tr : LeakTrace)
      (Q : PostG LeakTrace [i64]) (X : XPostG LeakTrace),
      1 ≤ r.toNat → r.toNat < 64 →
      (∀ res, Q (res, ()) m tr) →
      Γ.call "keccak_rotl64" [i64, i32] [i64] (x, r, ()) m tr Q X) :
    Func.IsCTRo ro Γ Ψ keccak_theta_body
      (Pub := BitVec 64) (Sec := List (BitVec 64) × Mem 64)
      (fun pub _ => (pub, ()))
      (fun _ sec => sec.2)
      (fun pub sec =>
        sec.1.length = 25 ∧ sec.2.inter ro.mem = ∅ ∧ ∃ R, (array64 pub sec.1 ⋆ R) sec.2)
      (fun pub => keccakThetaLeak pub) := by
  intro stPtr ⟨st0, m0⟩ tr₀ ⟨hst0L, hd0, ⟨R, hm0⟩⟩
  unfold Func.wpGenRo keccak_theta_body
  dsimp only
  refine wpGenRo_ct_call_1 (hColCt _ _ _ _ _ _ (by decide) ⟨st0, R, hst0L, hm0⟩ fun c0 => ?_)
  refine wpGenRo_ct_call_1 (hColCt _ _ _ _ _ _ (by decide) ⟨st0, R, hst0L, hm0⟩ fun c1 => ?_)
  refine wpGenRo_ct_call_1 (hColCt _ _ _ _ _ _ (by decide) ⟨st0, R, hst0L, hm0⟩ fun c2 => ?_)
  refine wpGenRo_ct_call_1 (hColCt _ _ _ _ _ _ (by decide) ⟨st0, R, hst0L, hm0⟩ fun c3 => ?_)
  refine wpGenRo_ct_call_1 (hColCt _ _ _ _ _ _ (by decide) ⟨st0, R, hst0L, hm0⟩ fun c4 => ?_)
  refine wpGenRo_ct_call_1 (hRotlCt _ _ _ _ _ _ (by decide) (by decide) fun r0 => ?_)
  refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
  refine ⟨by decide, wpGenRo_ct_call_1 (hRotlCt _ _ _ _ _ _ (by decide) (by decide) fun r1 => ?_)⟩
  refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
  refine ⟨by decide, wpGenRo_ct_call_1 (hRotlCt _ _ _ _ _ _ (by decide) (by decide) fun r2 => ?_)⟩
  refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
  refine ⟨by decide, wpGenRo_ct_call_1 (hRotlCt _ _ _ _ _ _ (by decide) (by decide) fun r3 => ?_)⟩
  refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
  refine ⟨by decide, wpGenRo_ct_call_1 (hRotlCt _ _ _ _ _ _ (by decide) (by decide) fun r4 => ?_)⟩
  refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
  refine ⟨by decide, ?_⟩
  let d0 := c4 ^^^ r0; let d1 := c0 ^^^ r1; let d2 := c1 ^^^ r2
  let d3 := c2 ^^^ r3; let d4 := c3 ^^^ r4
  let trPrefix :=
    tr₀ ++ List.replicate 5 (.call "keccak_col_xor") ++ List.replicate 5 (.call "keccak_rotl64")
  let rowEv : Nat → LeakTrace := fun y =>
    [.branch true] ++
    (List.range 5).flatMap (fun j =>
      [.load i64 (stPtr + BitVec.ofNat 64 (8 * (5 * y + j))),
       .store i64 (stPtr + BitVec.ofNat 64 (8 * (5 * y + j)))])
  let InvT : Tup Val [i64] → Mem 64 → LeakTrace → Prop := fun (y, ()) mt trT =>
    y.toNat ≤ 5 ∧ mt.inter ro.mem = ∅ ∧
    (∃ s : List (BitVec 64), s.length = 25 ∧ (array64 stPtr s ⋆ R) mt) ∧
    trT = trPrefix ++ (List.range y.toNat).flatMap rowEv
  refine wpGenRo_ct_loop_inv InvT (fun (y, ()) _ _ => 5 - y.toNat) (fun J hJ => ?_)
    (fun J (y, ()) mt trT hIT ihY => ?_)
  · dsimp only [wpGenRo, vals, Arg.val]
    refine hJ (0#64, ()) m0 _ ⟨Nat.zero_le _, hd0, ⟨st0, hst0L, hm0⟩, ?_⟩
    simp [trPrefix, List.append_assoc]
  · rcases hIT with ⟨hyle, hdt, ⟨s, hsL, hmt⟩, rfl⟩
    dsimp only [Blocks.get]
    refine wpGenRo_ct_let_1 ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
    refine ⟨by decide, wpGenRo_ct_jnz_1 (fun hylt => ?_) (fun hyge => ?_)⟩
    · have hyLt5 : y.toNat < 5 := bv_ult_true_lt hylt
      have ho0 := row_off0 y hyLt5; have ho1 := row_off1 y hyLt5; have ho2 := row_off2 y hyLt5
      have ho3 := row_off3 y hyLt5; have ho4 := row_off4 y hyLt5
      let r := 5 * y.toNat
      have hld0 := load_array64_at ro r (by rw [hsL]; omega) hmt
      obtain ⟨hs0, hm1⟩ := store_array64_at r (s[r]'(by rw [hsL]; omega) ^^^ d0)
        (by rw [hsL]; omega) hmt
      let s1 := s.set r (s[r]'(by rw [hsL]; omega) ^^^ d0)
      have hs1L : s1.length = 25 := by simp [s1, hsL]
      have hld1 := load_array64_at ro (r + 1) (by rw [hs1L]; omega) hm1
      obtain ⟨hs1, hm2⟩ := store_array64_at (r + 1) (s1[r + 1]'(by rw [hs1L]; omega) ^^^ d1)
        (by rw [hs1L]; omega) hm1
      let s2 := s1.set (r + 1) (s1[r + 1]'(by rw [hs1L]; omega) ^^^ d1)
      have hs2L : s2.length = 25 := by simp [s2, hs1L]
      have hld2 := load_array64_at ro (r + 2) (by rw [hs2L]; omega) hm2
      obtain ⟨hs2, hm3⟩ := store_array64_at (r + 2) (s2[r + 2]'(by rw [hs2L]; omega) ^^^ d2)
        (by rw [hs2L]; omega) hm2
      let s3 := s2.set (r + 2) (s2[r + 2]'(by rw [hs2L]; omega) ^^^ d2)
      have hs3L : s3.length = 25 := by simp [s3, hs2L]
      have hld3 := load_array64_at ro (r + 3) (by rw [hs3L]; omega) hm3
      obtain ⟨hs3, hm4⟩ := store_array64_at (r + 3) (s3[r + 3]'(by rw [hs3L]; omega) ^^^ d3)
        (by rw [hs3L]; omega) hm3
      let s4 := s3.set (r + 3) (s3[r + 3]'(by rw [hs3L]; omega) ^^^ d3)
      have hs4L : s4.length = 25 := by simp [s4, hs3L]
      have hld4 := load_array64_at ro (r + 4) (by rw [hs4L]; omega) hm4
      obtain ⟨hs4, hm5⟩ := store_array64_at (r + 4) (s4[r + 4]'(by rw [hs4L]; omega) ^^^ d4)
        (by rw [hs4L]; omega) hm4
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_load_1 (by dsimp only [Arg.val]; rw [ho0]; exact hld0) ?_
      dsimp only [Arg.val]; rw [ho0]
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_store_1 (by (try dsimp only [Arg.val]); (try rw [ho0]); exact hs0) ?_
      (try dsimp only [Arg.val]); (try rw [ho0])
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_load_1 (by dsimp only [Arg.val]; rw [ho1]; exact hld1) ?_
      dsimp only [Arg.val]; rw [ho1]
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_store_1 (by (try dsimp only [Arg.val]); (try rw [ho1]); exact hs1) ?_
      (try dsimp only [Arg.val]); (try rw [ho1])
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_load_1 (by dsimp only [Arg.val]; rw [ho2]; exact hld2) ?_
      dsimp only [Arg.val]; rw [ho2]
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_store_1 (by (try dsimp only [Arg.val]); (try rw [ho2]); exact hs2) ?_
      (try dsimp only [Arg.val]); (try rw [ho2])
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_load_1 (by dsimp only [Arg.val]; rw [ho3]; exact hld3) ?_
      dsimp only [Arg.val]; rw [ho3]
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_store_1 (by (try dsimp only [Arg.val]); (try rw [ho3]); exact hs3) ?_
      (try dsimp only [Arg.val]); (try rw [ho3])
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_load_1 (by dsimp only [Arg.val]; rw [ho4]; exact hld4) ?_
      dsimp only [Arg.val]; rw [ho4]
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_store_1 (by (try dsimp only [Arg.val]); (try rw [ho4]); exact hs4) ?_
      (try dsimp only [Arg.val]); (try rw [ho4])
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      dsimp only [wpGenRo, vals, Arg.val]
      have hy1 := bv64_add_sext1_toNat (bv_ult_true_lt hylt)
      refine ihY (y + BitVec.signExtend 64 (1 : BitVec 32), ()) _ _
        (by dsimp only; rw [hy1]; omega)
        ⟨by omega,
          storeMem_inter_eq_empty_of_disjoint
            (storeMem_inter_eq_empty_of_disjoint (storeMem_inter_eq_empty_of_disjoint
              (storeMem_inter_eq_empty_of_disjoint
                (storeMem_inter_eq_empty_of_disjoint hdt hs0) hs1) hs2) hs3) hs4,
          ⟨_, by simp [hsL], hm5⟩, ?_⟩
      dsimp only [Arg.val] at hylt
      rw [hy1, List.range_succ, List.flatMap_append, List.flatMap_singleton, hylt]
      simp only [rowEv, show List.range 5 = [0, 1, 2, 3, 4] by decide,
        List.flatMap_cons, List.flatMap_nil, Nat.add_zero, List.append_assoc,
        List.cons_append, List.nil_append]
    · have hyEq : y.toNat = 5 := by have h := bv_ult_false_le hyge; simp at h; omega
      dsimp only [wpGenRo]
      dsimp only [Arg.val] at hyge
      rw [hyEq, hyge]
      simp [keccakThetaLeak, trPrefix, rowEv, List.append_assoc]

#assert_std3 keccak_theta_wp
#assert_std3 keccak_theta_ct

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
