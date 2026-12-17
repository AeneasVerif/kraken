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
# FrameCalc V2.9 Functional & DOIT CT (`ObsSem.ct`) Proofs for `keccak_chi`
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

private theorem wpRoInd_let_1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {op : Op Val ts} {k : Tup Val ts → Expr Val Cont rs} {res : Tup Val ts}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (hop : ∀ (P : Tup Val ts → Prop), P res → op.wp P)
    (hk : wpRoInd ro Γ Ψ Q X (k res) m) :
    wpRoInd ro Γ Ψ Q X (.let_ op k) m :=
  hop (fun r => wpRoInd ro Γ Ψ Q X (k r) m) hk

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

private def chiApplyRows (st : List (BitVec 64)) (rows : Nat) : List (BitVec 64) :=
  (List.range 25).map fun idx =>
    if idx < 5 * rows then
      let x := idx % 5
      let y := idx / 5
      let a0 := st.getD (5 * y + x) 0#64
      let a1 := st.getD (5 * y + (x + 1) % 5) 0#64
      let a2 := st.getD (5 * y + (x + 2) % 5) 0#64
      a0 ^^^ ((~~~a1) &&& a2)
    else st.getD idx 0#64

private theorem chiApplyRows_zero (st : List (BitVec 64)) (hl : st.length = 25) :
    chiApplyRows st 0 = st := by
  unfold chiApplyRows
  apply List.ext_getElem
  · simp [hl]
  · intro i _ h2
    simp only [List.getElem_map, List.getElem_range, Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem chiApplyRows_len (st : List (BitVec 64)) (y : Nat) :
    (chiApplyRows st y).length = 25 := by simp [chiApplyRows]

private theorem chiApplyRows_step (st : List (BitVec 64)) (y : Nat) (hy : y < 5) :
    let cur := chiApplyRows st y
    let r := 5 * y
    let x0 := cur.getD r 0#64
    let x1 := cur.getD (r + 1) 0#64
    let x2 := cur.getD (r + 2) 0#64
    let x3 := cur.getD (r + 3) 0#64
    let x4 := cur.getD (r + 4) 0#64
    ((((cur.set r (x0 ^^^ ((~~~x1) &&& x2))).set (r + 1) (x1 ^^^ ((~~~x2) &&& x3))).set
      (r + 2) (x2 ^^^ ((~~~x3) &&& x4))).set (r + 3) (x3 ^^^ ((~~~x4) &&& x0))).set
      (r + 4) (x4 ^^^ ((~~~x0) &&& x1)) = chiApplyRows st (y + 1) := by
  dsimp only
  have hcur_get : ∀ j < 5, (chiApplyRows st y).getD (5 * y + j) 0#64 = st.getD (5 * y + j) 0#64 :=
    fun j hj => by
      simp only [chiApplyRows, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : 5 * y + j < 25), Option.map_some, Option.getD_some,
        show ¬ (5 * y + j < 5 * y) by omega, ↓reduceIte]
  have hcur0 : (chiApplyRows st y).getD (5 * y) 0#64 = st.getD (5 * y) 0#64 := by
    simpa using hcur_get 0 (by decide)
  simp only [hcur0, hcur_get 1 (by decide), hcur_get 2 (by decide),
    hcur_get 3 (by decide), hcur_get 4 (by decide)]
  apply List.ext_getElem
  · simp [chiApplyRows]
  · intro i h1 _
    have hi : i < 25 := by simp [chiApplyRows] at h1; exact h1
    simp only [chiApplyRows, List.getElem_map, List.getElem_range]
    by_cases h4 : i = 5 * y + 4
    · subst h4; rw [List.getElem_set_self]
      have hd : (5 * y + 4) / 5 = y := by omega
      have hm : (5 * y + 4) % 5 = 4 := by omega
      simp [hd, hm, show 5 * y + 4 < 5 * (y + 1) by omega]
    · rw [List.getElem_set_ne (Ne.symm h4)]
      by_cases h3 : i = 5 * y + 3
      · subst h3; rw [List.getElem_set_self]
        have hd : (5 * y + 3) / 5 = y := by omega
        have hm : (5 * y + 3) % 5 = 3 := by omega
        simp [hd, hm, show 5 * y + 3 < 5 * (y + 1) by omega]
      · rw [List.getElem_set_ne (Ne.symm h3)]
        by_cases h2 : i = 5 * y + 2
        · subst h2; rw [List.getElem_set_self]
          have hd : (5 * y + 2) / 5 = y := by omega
          have hm : (5 * y + 2) % 5 = 2 := by omega
          simp [hd, hm, show 5 * y + 2 < 5 * (y + 1) by omega]
        · rw [List.getElem_set_ne (Ne.symm h2)]
          by_cases h1' : i = 5 * y + 1
          · subst h1'; rw [List.getElem_set_self]
            have hd : (5 * y + 1) / 5 = y := by omega
            have hm : (5 * y + 1) % 5 = 1 := by omega
            simp [hd, hm, show 5 * y + 1 < 5 * (y + 1) by omega]
          · rw [List.getElem_set_ne (Ne.symm h1')]
            by_cases h0 : i = 5 * y
            · subst h0; rw [List.getElem_set_self]
              have hd : (5 * y) / 5 = y := by omega
              have hm : (5 * y) % 5 = 0 := by omega
              simp [hd, hm, show 5 * y < 5 * (y + 1) by omega]
            · rw [List.getElem_set_ne (Ne.symm h0)]
              simp only [List.getElem_map, List.getElem_range]
              by_cases hlt : i < 5 * y
              · simp [hlt, show i < 5 * (y + 1) by omega]
              · simp [hlt, show ¬ (i < 5 * (y + 1)) by omega]

private theorem chiApplyRows_five_eq_keccakChi (st : List (BitVec 64)) (hl : st.length = 25) :
    chiApplyRows st 5 = u64ToBv64List (keccakChi (bv64ToU64List st)) := by
  unfold chiApplyRows u64ToBv64List keccakChi bv64ToU64List
  rw [List.map_map]
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, Function.comp,
      show i < 5 * 5 by omega, ↓reduceIte]
    have hlane : ∀ x y, x < 5 → y < 5 →
        laneAt (st.map UInt64.ofBitVec) x y = UInt64.ofBitVec (st.getD (5 * y + x) 0#64) :=
      fun x y hx hy => by
        unfold laneAt; rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : 5 * y + x < st.length)]; rfl
    rw [hlane (i % 5) (i / 5) (Nat.mod_lt _ (by decide)) (by omega),
        hlane ((i % 5 + 1) % 5) (i / 5) (Nat.mod_lt _ (by decide)) (by omega),
        hlane ((i % 5 + 2) % 5) (i / 5) (Nat.mod_lt _ (by decide)) (by omega)]
    have hcmp : ∀ x : BitVec 64, (~~~UInt64.ofBitVec x).toBitVec = ~~~x := fun _ => rfl
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, hcmp]

/-- WP soundness proof for `keccak_chi` against `keccakChiSpec`. -/
public theorem keccak_chi_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, keccakChiSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ keccak_chi_body xs m Q X := by
  rintro ⟨stPtr, ⟨⟩⟩ m Q X ⟨st, R, hstL, hd0, hm0, hQ⟩
  unfold Func.wpRoInd keccak_chi_body
  dsimp only
  let InvC : Tup Val [i64] → Mem 64 → Prop := fun (y, ()) mc =>
    y.toNat ≤ 5 ∧ (array64 stPtr (chiApplyRows st y.toNat) ⋆ R) mc ∧ mc.inter ro.mem = ∅
  refine wpRoInd_loop_inv InvC (fun (y, ()) _ => 5 - y.toNat) (fun J hJ => ?_)
    (fun J (y, ()) mc hIC ihC => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#64, ()) m ⟨Nat.zero_le _, by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, chiApplyRows_zero st hstL]; exact hm0, hd0⟩
  · rcases hIC with ⟨hyle, hmc, hdc⟩
    dsimp only [Blocks.get]
    refine wpRoInd_let_1 (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases hylt : y < 5#64
    · obtain ⟨hyLt, hy1Eq, hy1Le, hdecY⟩ := bv_step_lt hylt
      have hyLt5 : y.toNat < 5 := hyLt
      have hcy : BitVec.ult y (5 : BitVec 64) = true := by simp [BitVec.ult, hyLt5]
      refine wpRoInd_jnz_1 (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcy] at hf; cases hf)
      have ho0 := row_off0 y hyLt5; have ho1 := row_off1 y hyLt5; have ho2 := row_off2 y hyLt5
      have ho3 := row_off3 y hyLt5; have ho4 := row_off4 y hyLt5
      generalize hcurDef : chiApplyRows st y.toNat = cur at hmc
      have hcurL : cur.length = 25 := by rw [← hcurDef]; exact chiApplyRows_len st y.toNat
      let r := 5 * y.toNat
      have hld0 := load_array64_at ro r (by rw [hcurL]; omega) hmc
      have hld1 := load_array64_at ro (r + 1) (by rw [hcurL]; omega) hmc
      have hld2 := load_array64_at ro (r + 2) (by rw [hcurL]; omega) hmc
      have hld3 := load_array64_at ro (r + 3) (by rw [hcurL]; omega) hmc
      have hld4 := load_array64_at ro (r + 4) (by rw [hcurL]; omega) hmc
      repeat (refine wpRoInd_let_1 (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [ho0]; exact hld0) ?_
      repeat (refine wpRoInd_let_1 (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [ho1]; exact hld1) ?_
      repeat (refine wpRoInd_let_1 (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [ho2]; exact hld2) ?_
      repeat (refine wpRoInd_let_1 (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [ho3]; exact hld3) ?_
      repeat (refine wpRoInd_let_1 (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [ho4]; exact hld4) ?_
      repeat (refine wpRoInd_let_1 (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      generalize hx0Def : cur[r]'(by rw [hcurL]; omega) = x0
      generalize hx1Def : cur[r + 1]'(by rw [hcurL]; omega) = x1
      generalize hx2Def : cur[r + 2]'(by rw [hcurL]; omega) = x2
      generalize hx3Def : cur[r + 3]'(by rw [hcurL]; omega) = x3
      generalize hx4Def : cur[r + 4]'(by rw [hcurL]; omega) = x4
      obtain ⟨hs0, hm1⟩ := store_array64_at r (x0 ^^^ ((~~~x1) &&& x2)) (by rw [hcurL]; omega) hmc
      obtain ⟨hs1, hm2⟩ := store_array64_at (r + 1) (x1 ^^^ ((~~~x2) &&& x3))
        (by rw [List.length_set, hcurL]; omega) hm1
      obtain ⟨hs2, hm3⟩ := store_array64_at (r + 2) (x2 ^^^ ((~~~x3) &&& x4))
        (by rw [List.length_set, List.length_set, hcurL]; omega) hm2
      obtain ⟨hs3, hm4⟩ := store_array64_at (r + 3) (x3 ^^^ ((~~~x4) &&& x0))
        (by rw [List.length_set, List.length_set, List.length_set, hcurL]; omega) hm3
      obtain ⟨hs4, hm5⟩ := store_array64_at (r + 4) (x4 ^^^ ((~~~x0) &&& x1))
        (by rw [List.length_set, List.length_set, List.length_set, List.length_set, hcurL]; omega)
        hm4
      refine wpRoInd_store_1 (by dsimp only [Arg.val]; rw [ho0]; exact hs0) ?_
      dsimp only [Arg.val]; rw [ho0]
      repeat (refine wpRoInd_let_1 (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine wpRoInd_store_1 (by dsimp only [Arg.val]; rw [ho1]; exact hs1) ?_
      dsimp only [Arg.val]; rw [ho1]
      repeat (refine wpRoInd_let_1 (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine wpRoInd_store_1 (by dsimp only [Arg.val]; rw [ho2]; exact hs2) ?_
      dsimp only [Arg.val]; rw [ho2]
      repeat (refine wpRoInd_let_1 (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine wpRoInd_store_1 (by dsimp only [Arg.val]; rw [ho3]; exact hs3) ?_
      dsimp only [Arg.val]; rw [ho3]
      repeat (refine wpRoInd_let_1 (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine wpRoInd_store_1 (by dsimp only [Arg.val]; rw [ho4]; exact hs4) ?_
      dsimp only [Arg.val]; rw [ho4]
      repeat (refine wpRoInd_let_1 (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      have hy1_eq : y + BitVec.signExtend 64 (1 : BitVec 32) = y + 1#64 := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      rw [hy1_eq]
      have hgd : ∀ k (hk : k < 25), cur[k]'(by rw [hcurL]; exact hk) = cur.getD k 0#64 :=
        fun k hk => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hcurL]; exact hk)]; rfl
      have hfin : (((((cur.set r (x0 ^^^ ((~~~x1) &&& x2))).set (r + 1)
          (x1 ^^^ ((~~~x2) &&& x3))).set (r + 2) (x2 ^^^ ((~~~x3) &&& x4))).set (r + 3)
          (x3 ^^^ ((~~~x4) &&& x0))).set (r + 4) (x4 ^^^ ((~~~x0) &&& x1))) =
          chiApplyRows st (y.toNat + 1) := by
        rw [← hx0Def, ← hx1Def, ← hx2Def, ← hx3Def, ← hx4Def,
            hgd r (by omega), hgd (r + 1) (by omega), hgd (r + 2) (by omega),
            hgd (r + 3) (by omega), hgd (r + 4) (by omega), ← hcurDef]
        exact chiApplyRows_step st y.toNat hyLt5
      rw [hfin] at hm5
      exact ihC (y + 1#64, ()) _ hdecY ⟨hy1Le, by rw [hy1Eq]; exact hm5,
        storeMem_inter_eq_empty_of_disjoint
          (storeMem_inter_eq_empty_of_disjoint (storeMem_inter_eq_empty_of_disjoint
            (storeMem_inter_eq_empty_of_disjoint (storeMem_inter_eq_empty_of_disjoint hdc hs0)
              hs1) hs2) hs3) hs4⟩
    · have hyEq : y.toNat = 5 := bv_eq_of_le_not_lt hyle hylt
      have hcy : BitVec.ult y (5 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine wpRoInd_jnz_1 (fun ht => by dsimp only [Arg.val] at ht; rw [hcy] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd]
      rw [hyEq, chiApplyRows_five_eq_keccakChi st hstL] at hmc
      exact hQ mc hmc hdc

/-- Public-only leakage trace for `keccak_chi(state)`. -/
public def keccakChiLeak (stPtr : BitVec 64) : LeakTrace :=
  (List.range 5).flatMap (fun y =>
    [.branch true] ++
    (List.range 5).map (fun j => .load i64 (stPtr + BitVec.ofNat 64 (8 * (5 * y + j)))) ++
    (List.range 5).map (fun j => .store i64 (stPtr + BitVec.ofNat 64 (8 * (5 * y + j))))) ++
  [.branch false]

/-- `keccak_chi` is DOIT constant-time (`Func.IsCTRo` over `ObsSem.ct`). -/
public theorem keccak_chi_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ keccak_chi_body
      (Pub := BitVec 64) (Sec := List (BitVec 64) × Mem 64)
      (fun pub _ => (pub, ()))
      (fun _ sec => sec.2)
      (fun pub sec =>
        sec.1.length = 25 ∧ sec.2.inter ro.mem = ∅ ∧ ∃ R, (array64 pub sec.1 ⋆ R) sec.2)
      (fun pub => keccakChiLeak pub) := by
  intro stPtr ⟨st0, m0⟩ tr₀ ⟨hst0L, hd0, ⟨R, hm0⟩⟩
  unfold Func.wpGenRo keccak_chi_body
  dsimp only
  let chiRowEv : Nat → LeakTrace := fun y =>
    [.branch true] ++
    (List.range 5).map (fun j => .load i64 (stPtr + BitVec.ofNat 64 (8 * (5 * y + j)))) ++
    (List.range 5).map (fun j => .store i64 (stPtr + BitVec.ofNat 64 (8 * (5 * y + j))))
  let InvC : Tup Val [i64] → Mem 64 → LeakTrace → Prop := fun (y, ()) mc trC =>
    y.toNat ≤ 5 ∧ mc.inter ro.mem = ∅ ∧
    (∃ s : List (BitVec 64), s.length = 25 ∧ (array64 stPtr s ⋆ R) mc) ∧
    trC = tr₀ ++ (List.range y.toNat).flatMap chiRowEv
  refine wpGenRo_ct_loop_inv InvC (fun (y, ()) _ _ => 5 - y.toNat) (fun J hJ => ?_)
    (fun J (y, ()) mc trC hIC ihC => ?_)
  · dsimp only [wpGenRo, vals, Arg.val]
    exact hJ (0#64, ()) m0 tr₀ ⟨Nat.zero_le _, hd0, ⟨st0, hst0L, hm0⟩, by simp⟩
  · rcases hIC with ⟨hyle, hdc, ⟨s, hsL, hmc⟩, rfl⟩
    dsimp only [Blocks.get]
    refine wpGenRo_ct_let_1 ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
    refine ⟨by decide, wpGenRo_ct_jnz_1 (fun hylt => ?_) (fun hyge => ?_)⟩
    · have hyLt5 : y.toNat < 5 := bv_ult_true_lt hylt
      have ho0 := row_off0 y hyLt5; have ho1 := row_off1 y hyLt5; have ho2 := row_off2 y hyLt5
      have ho3 := row_off3 y hyLt5; have ho4 := row_off4 y hyLt5
      let r := 5 * y.toNat
      have hld0 := load_array64_at ro r (by rw [hsL]; omega) hmc
      have hld1 := load_array64_at ro (r + 1) (by rw [hsL]; omega) hmc
      have hld2 := load_array64_at ro (r + 2) (by rw [hsL]; omega) hmc
      have hld3 := load_array64_at ro (r + 3) (by rw [hsL]; omega) hmc
      have hld4 := load_array64_at ro (r + 4) (by rw [hsL]; omega) hmc
      let x0 := s[r]'(by rw [hsL]; omega); let x1 := s[r + 1]'(by rw [hsL]; omega)
      let x2 := s[r + 2]'(by rw [hsL]; omega); let x3 := s[r + 3]'(by rw [hsL]; omega)
      let x4 := s[r + 4]'(by rw [hsL]; omega)
      obtain ⟨hs0, hm1⟩ := store_array64_at r (x0 ^^^ ((~~~x1) &&& x2)) (by rw [hsL]; omega) hmc
      obtain ⟨hs1, hm2⟩ := store_array64_at (r + 1) (x1 ^^^ ((~~~x2) &&& x3))
        (by rw [List.length_set, hsL]; omega) hm1
      obtain ⟨hs2, hm3⟩ := store_array64_at (r + 2) (x2 ^^^ ((~~~x3) &&& x4))
        (by rw [List.length_set, List.length_set, hsL]; omega) hm2
      obtain ⟨hs3, hm4⟩ := store_array64_at (r + 3) (x3 ^^^ ((~~~x4) &&& x0))
        (by rw [List.length_set, List.length_set, List.length_set, hsL]; omega) hm3
      obtain ⟨hs4, hm5⟩ := store_array64_at (r + 4) (x4 ^^^ ((~~~x0) &&& x1))
        (by rw [List.length_set, List.length_set, List.length_set, List.length_set, hsL]; omega)
        hm4
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_load_1 (by dsimp only [Arg.val]; rw [ho0]; exact hld0) ?_
      dsimp only [Arg.val]; rw [ho0]
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_load_1 (by dsimp only [Arg.val]; rw [ho1]; exact hld1) ?_
      dsimp only [Arg.val]; rw [ho1]
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_load_1 (by dsimp only [Arg.val]; rw [ho2]; exact hld2) ?_
      dsimp only [Arg.val]; rw [ho2]
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_load_1 (by dsimp only [Arg.val]; rw [ho3]; exact hld3) ?_
      dsimp only [Arg.val]; rw [ho3]
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_load_1 (by dsimp only [Arg.val]; rw [ho4]; exact hld4) ?_
      dsimp only [Arg.val]; rw [ho4]
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_store_1 (by (try dsimp only [Arg.val]); (try rw [ho0]); exact hs0) ?_
      (try dsimp only [Arg.val]); (try rw [ho0])
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_store_1 (by (try dsimp only [Arg.val]); (try rw [ho1]); exact hs1) ?_
      (try dsimp only [Arg.val]); (try rw [ho1])
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_store_1 (by (try dsimp only [Arg.val]); (try rw [ho2]); exact hs2) ?_
      (try dsimp only [Arg.val]); (try rw [ho2])
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_store_1 (by (try dsimp only [Arg.val]); (try rw [ho3]); exact hs3) ?_
      (try dsimp only [Arg.val]); (try rw [ho3])
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_store_1 (by (try dsimp only [Arg.val]); (try rw [ho4]); exact hs4) ?_
      (try dsimp only [Arg.val]); (try rw [ho4])
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      dsimp only [wpGenRo, vals, Arg.val]
      have hy1 := bv64_add_sext1_toNat (bv_ult_true_lt hylt)
      refine ihC (y + BitVec.signExtend 64 (1 : BitVec 32), ()) _ _
        (by dsimp only; rw [hy1]; omega)
        ⟨by omega,
          storeMem_inter_eq_empty_of_disjoint
            (storeMem_inter_eq_empty_of_disjoint (storeMem_inter_eq_empty_of_disjoint
              (storeMem_inter_eq_empty_of_disjoint
                (storeMem_inter_eq_empty_of_disjoint hdc hs0) hs1) hs2) hs3) hs4,
          ⟨_, by simp [hsL], hm5⟩, ?_⟩
      dsimp only [Arg.val] at hylt
      rw [hy1, List.range_succ, List.flatMap_append, List.flatMap_singleton, hylt]
      simp only [chiRowEv, show List.range 5 = [0, 1, 2, 3, 4] by decide,
        List.map_cons, List.map_nil, Nat.add_zero, List.append_assoc,
        List.cons_append, List.nil_append]
    · have hyEq : y.toNat = 5 := by have h := bv_ult_false_le hyge; simp at h; omega
      dsimp only [wpGenRo]
      dsimp only [Arg.val] at hyge
      rw [hyEq, hyge]
      simp [keccakChiLeak, chiRowEv, List.append_assoc]

#assert_std3 keccak_chi_wp
#assert_std3 keccak_chi_ct

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
