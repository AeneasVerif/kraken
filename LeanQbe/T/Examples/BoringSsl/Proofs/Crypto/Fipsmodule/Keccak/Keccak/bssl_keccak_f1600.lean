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
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional & DOIT CT (`ObsSem.ct`) Proofs for `bssl_keccak_f1600`

1. `bssl_keccak_f1600_wp`: proves exact 24-round `Keccak-f[1600]` equivalence against
   `bsslKeccakF1600Spec` (`Ref.MlKem768.keccakF1600` via `keccakF1600_eq_inPlace`).
2. `bssl_keccak_f1600_ct`: proves zero-alloc `ObsSem.ct` constant-time security (`Func.IsCTRo`)
   showing the leakage trace depends ONLY on public `(stPtr, rcPtr, piPtr, rhoPtr)` and is 100%
   independent of all 25 secret state lanes.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768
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

private theorem wpRoInd_roAddr_1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {sym : Sym} {p : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (ha : ro.addr sym = some p) (hk : wpRoInd ro Γ Ψ Q X (k p) m) :
    wpRoInd ro Γ Ψ Q X (.roAddr sym k) m := ⟨p, ha, hk⟩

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

private theorem wpGenRo_ct_roAddr_1 {ro : RoState} {Γ : WpEnvG LeakTrace}
    {Ψ : CodeSpecEnvG LeakTrace} {rs : List Ty} {sym : Sym} {p : BitVec 64}
    {k : Val i64 → Expr Val (ContG LeakTrace) rs} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace}
    (ha : ro.addr sym = some p) (hk : wpGenRo ro ObsSem.ct Γ Ψ Q X (k p) m tr) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.roAddr sym k) m tr := ⟨p, ha, hk⟩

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

private theorem bv64_sext_mul8_0 :
    BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = BitVec.ofNat 64 0 := by decide

private theorem bv64_sext_mul8_1 :
    BitVec.signExtend 64 (1 : BitVec 32) * (8 : BitVec 64) = BitVec.ofNat 64 8 := by decide

private theorem bv64_shl3_eq_mul8 (r : Nat) (hr : r < 24) :
    BitVec.ofNat 64 r <<< ((3 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (8 * r) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (by omega : r < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * r < 2 ^ 64)]

private theorem keccakPiIdx_bounds : ∀ s : Fin 24, keccakPiIdx.getD s.val 0 < 25 := by decide
private theorem keccakRhoRot_bounds :
    ∀ s : Fin 24, 1 ≤ keccakRhoRot.getD s.val 0 ∧ keccakRhoRot.getD s.val 0 < 64 := by decide

private def rhoPiPrefix (st : List (BitVec 64)) (steps : Nat) : List (BitVec 64) × BitVec 64 :=
  (List.range steps).foldl (fun (acc : List (BitVec 64) × BitVec 64) s =>
    let idx := keccakPiIdx.getD s 0
    let rot := keccakRhoRot.getD s 0
    let cur := acc.1.getD idx 0#64
    (acc.1.set idx (rotl64 (UInt64.ofBitVec acc.2) rot).toBitVec, cur)) (st, st.getD 1 0#64)

private theorem rhoPiPrefix_len (st : List (BitVec 64)) (hl : st.length = 25) :
    ∀ steps, (rhoPiPrefix st steps).1.length = 25
  | 0 => hl
  | s + 1 => by
    unfold rhoPiPrefix
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [List.length_set]; exact rhoPiPrefix_len st hl s

private theorem rhoPiPrefix_succ (st : List (BitVec 64)) (s : Nat) :
    rhoPiPrefix st (s + 1) =
      ((rhoPiPrefix st s).1.set (keccakPiIdx.getD s 0)
        (rotl64 (UInt64.ofBitVec (rhoPiPrefix st s).2) (keccakRhoRot.getD s 0)).toBitVec,
       (rhoPiPrefix st s).1.getD (keccakPiIdx.getD s 0) 0#64) := by
  unfold rhoPiPrefix
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rhoPiPrefix_24_eq (st : List (BitVec 64)) (hl : st.length = 25) :
    (rhoPiPrefix st 24).1 = u64ToBv64List (keccakRhoPi (bv64ToU64List st)) := by
  rw [keccakRhoPi_eq_inPlace _ (by simp [bv64ToU64List, hl])]
  unfold rhoPiPrefix u64ToBv64List keccakRhoPiInPlace bv64ToU64List
  have hgo : ∀ (ks : List Nat) (a : List (BitVec 64)) (p : BitVec 64), a.length = 25 →
      let r1 := ks.foldl (fun (acc : List (BitVec 64) × BitVec 64) s =>
        let idx := keccakPiIdx.getD s 0
        let rot := keccakRhoRot.getD s 0
        let cur := acc.1.getD idx 0#64
        (acc.1.set idx (rotl64 (UInt64.ofBitVec acc.2) rot).toBitVec, cur)) (a, p)
      let r2 := ks.foldl (fun (acc : KeccakState × UInt64) s =>
        let idx := keccakPiIdx.getD s 0
        let rot := keccakRhoRot.getD s 0
        let cur := acc.1.getD idx 0
        (acc.1.set idx (rotl64 acc.2 rot), cur)) (a.map UInt64.ofBitVec, UInt64.ofBitVec p)
      r1.1 = r2.1.map UInt64.toBitVec ∧ r1.2 = r2.2.toBitVec := by
    intro ks; induction ks with
    | nil =>
      intro a p _; simp only [List.foldl_nil, List.map_map]
      have hid : (UInt64.toBitVec ∘ UInt64.ofBitVec) = id := funext fun _ => rfl
      exact ⟨by rw [hid, List.map_id], trivial⟩
    | cons s rest ih =>
      intro a p hal; simp only [List.foldl_cons]
      have hset : (a.set (keccakPiIdx.getD s 0)
          (rotl64 (UInt64.ofBitVec p) (keccakRhoRot.getD s 0)).toBitVec).map UInt64.ofBitVec =
          (a.map UInt64.ofBitVec).set (keccakPiIdx.getD s 0)
            (rotl64 (UInt64.ofBitVec p) (keccakRhoRot.getD s 0)) := by rw [List.map_set]
      have hget : UInt64.ofBitVec (a.getD (keccakPiIdx.getD s 0) 0#64) =
          (a.map UInt64.ofBitVec).getD (keccakPiIdx.getD s 0) 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases a[keccakPiIdx[s]?.getD 0]? <;> simp
      rw [← hset, ← hget]; exact ih _ _ (by simp [hal])
  have h1 : UInt64.ofBitVec (st.getD 1 0#64) = (st.map UInt64.ofBitVec).getD 1 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases st[1]? <;> simp
  rw [← h1]; exact (hgo (List.range 24) st (st.getD 1 0#64) hl).1

private theorem iota_set0_eq (st : List (BitVec 64)) (r : Nat) (hl : st.length = 25) :
    st.set 0 (st.getD 0 0#64 ^^^ (keccakRC.getD r 0).toBitVec) =
      u64ToBv64List (keccakIota r (bv64ToU64List st)) := by
  cases st with
  | nil => cases hl
  | cons s0 rest =>
    simp only [List.set_cons_zero, List.getD_cons_zero, bv64ToU64List, List.map_cons,
      keccakIota, u64ToBv64List, UInt64.toBitVec_xor]
    congr 1; rw [List.map_map]
    have h : (UInt64.toBitVec ∘ UInt64.ofBitVec) = id := funext fun _ => rfl
    rw [h, List.map_id]

private theorem keccakRoundBv_step (st : List (BitVec 64)) (r : Nat) :
    let stT := u64ToBv64List (keccakTheta (bv64ToU64List st))
    let stR := u64ToBv64List (keccakRhoPi (bv64ToU64List stT))
    let stC := u64ToBv64List (keccakChi (bv64ToU64List stR))
    u64ToBv64List (keccakIota r (bv64ToU64List stC)) =
      u64ToBv64List (keccakRound r (bv64ToU64List st)) := by
  dsimp only [keccakRound]
  have hid : ∀ l : List UInt64, bv64ToU64List (u64ToBv64List l) = l := fun l => by
    unfold bv64ToU64List u64ToBv64List; rw [List.map_map]
    have h : (UInt64.ofBitVec ∘ UInt64.toBitVec) = id := funext fun _ => rfl
    rw [h, List.map_id]
  rw [hid, hid, hid]

/-- WP soundness proof for `bssl_keccak_f1600` against `bsslKeccakF1600Spec`. -/
public theorem bssl_keccak_f1600_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRotl : Γ.Has "keccak_rotl64" keccakRotl64Spec)
    (hTheta : Γ.Has "keccak_theta" (keccakThetaSpec ro))
    (hChi : Γ.Has "keccak_chi" (keccakChiSpec ro)) :
    ∀ xs m Q X, bsslKeccakF1600Spec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_keccak_f1600_body xs m Q X := by
  rintro ⟨stPtr, ⟨⟩⟩ m Q X ⟨st0, R, hst0L, hro, hdisj0, hm0, hQ⟩
  unfold Func.wpRoInd bssl_keccak_f1600_body
  dsimp only
  let roundState : Nat → List (BitVec 64) := fun k =>
    u64ToBv64List ((List.range k).foldl (fun acc r => keccakRound r acc) (bv64ToU64List st0))
  have hroundLen : ∀ k, (roundState k).length = 25 := by
    intro k
    have hgo : ∀ (rs : List Nat) (s : KeccakState), s.length = 25 →
        (rs.foldl (fun acc r => keccakRound r acc) s).length = 25 := by
      intro rs; induction rs with
      | nil => intro s hs; exact hs
      | cons r rest ih => intro s _; exact ih _ (keccakRound_length r s)
    simp only [roundState, u64ToBv64List, List.length_map]
    exact hgo (List.range k) (bv64ToU64List st0) (by simp [bv64ToU64List, hst0L])
  let InvR : Tup Val [i64] → Mem 64 → Prop := fun (rd, ()) ml =>
    rd.toNat ≤ 24 ∧ (array64 stPtr (roundState rd.toNat) ⋆ R) ml ∧ ml.inter ro.mem = ∅
  refine wpRoInd_loop_inv InvR (fun (rd, ()) _ => 24 - rd.toNat) (fun J hJ => ?_)
    (fun J (rd, ()) ml hInv ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    have hr0 : roundState 0 = st0 := by
      simp only [roundState, List.range_zero, List.foldl_nil, u64ToBv64List, bv64ToU64List,
        List.map_map]
      have h : (UInt64.toBitVec ∘ UInt64.ofBitVec) = id := funext fun _ => rfl
      rw [h, List.map_id]
    exact hJ (0#64, ()) m ⟨Nat.zero_le _, by simpa [hr0] using hm0, hdisj0⟩
  · rcases hInv with ⟨hrle, hml, hdisj⟩
    dsimp only [Blocks.get]
    refine wpRoInd_let_1 ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
    by_cases hlt : rd < 24#64
    · obtain ⟨hrLt, hr1Eq, hr1Le, hdec⟩ := bv_step_lt hlt
      have hrLt24 : rd.toNat < 24 := hrLt
      have hcmp : BitVec.ult rd (24 : BitVec 64) = true := by simp [BitVec.ult, hrLt24]
      refine wpRoInd_jnz_1 (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
      generalize hstDef : roundState rd.toNat = st at hml
      have hstL : st.length = 25 := by rw [← hstDef]; exact hroundLen rd.toNat
      -- Step 1: Call keccak_theta(state)
      refine wpRoInd_call_m hTheta ⟨st, R, hstL, hdisj, hml, fun mt hmt hdt => ?_⟩
      generalize hstTDef : u64ToBv64List (keccakTheta (bv64ToU64List st)) = stT at hmt
      have hstTL : stT.length = 25 := by
        rw [← hstTDef]; simp [u64ToBv64List, keccakTheta_length]
      -- Step 2: Load prev = state[1] and run 24-step rho/pi loop
      repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64])
      refine wpRoInd_load_1 (by
        dsimp only [Arg.val]; rw [bv64_sext_mul8_1]
        exact load_array64_at ro 1 (by rw [hstTL]; decide) hmt) ?_
      let InvP : Tup Val [i64, i64] → Mem 64 → Prop := fun (prev, step, ()) mp =>
        step.toNat ≤ 24 ∧ prev = (rhoPiPrefix stT step.toNat).2 ∧
        (array64 stPtr (rhoPiPrefix stT step.toNat).1 ⋆ R) mp ∧ mp.inter ro.mem = ∅
      refine wpRoInd_loop_inv InvP (fun (_, step, ()) _ => 24 - step.toNat) (fun J2 hJ2 => ?_)
        (fun J2 (prev, step, ()) mp hIP ihP => ?_)
      · dsimp only [wpRoInd, vals, Arg.val]
        have hp0 : (rhoPiPrefix stT 0).2 = stT[1]'(by rw [hstTL]; decide) := by
          simp only [rhoPiPrefix, List.range_zero, List.foldl_nil, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hstTL]; decide : 1 < stT.length), Option.getD_some]
        exact hJ2 (stT[1]'(by rw [hstTL]; decide), 0#64, ()) mt
          ⟨Nat.zero_le _, hp0.symm, by simpa [rhoPiPrefix] using hmt, hdt⟩
      · rcases hIP with ⟨hsle, rfl, hmp, hdp⟩
        dsimp only [Blocks.get]
        refine wpRoInd_let_1 ?_
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        by_cases hslt : step < 24#64
        · obtain ⟨hsLt, hs1Eq, hs1Le, hdecS⟩ := bv_step_lt hslt
          have hsLt24 : step.toNat < 24 := hsLt
          have hcs : BitVec.ult step (24 : BitVec 64) = true := by simp [BitVec.ult, hsLt24]
          refine wpRoInd_jnz_1 (fun _ => ?_)
            (fun hf => by dsimp only [Arg.val] at hf; rw [hcs] at hf; cases hf)
          obtain ⟨pPi, hPiAddr, hPiLd⟩ := keccak_ro_load_pi_idx ro hro hdp step.toNat hsLt24
          obtain ⟨pRho, hRhoAddr, hRhoLd⟩ := keccak_ro_load_rho_rot ro hro hdp step.toNat hsLt24
          have hsEq : BitVec.ofNat 64 step.toNat = step := by simp
          rw [hsEq] at hPiLd hRhoLd
          let idxNat := keccakPiIdx.getD step.toNat 0
          let rotNat := keccakRhoRot.getD step.toNat 0
          have hidxLt : idxNat < 25 := keccakPiIdx_bounds ⟨step.toNat, hsLt24⟩
          have hrotB : 1 ≤ rotNat ∧ rotNat < 64 := keccakRhoRot_bounds ⟨step.toNat, hsLt24⟩
          have hcurL : (rhoPiPrefix stT step.toNat).1.length = 25 :=
            rhoPiPrefix_len stT hstTL step.toNat
          have hldCur := load_array64_at ro idxNat (by rw [hcurL]; exact hidxLt) hmp
          have hidx_mul8 : BitVec.setWidth 64 (BitVec.ofNat 8 idxNat) * (8 : BitVec 64) =
              BitVec.ofNat 64 (8 * idxNat) := by
            apply BitVec.eq_of_toNat_eq
            simp [Nat.mod_eq_of_lt (by omega : idxNat < 256),
              Nat.mod_eq_of_lt (by omega : idxNat < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 8 * idxNat < 2 ^ 64), Nat.mul_comm]
          have hrot32 : (BitVec.setWidth 32 (BitVec.ofNat 8 rotNat)).toNat = rotNat := by
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : rotNat < 256),
              Nat.mod_eq_of_lt (by omega : rotNat < 2 ^ 32)]
          refine wpRoInd_roAddr_1 hPiAddr ?_
          refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
          refine wpRoInd_load_1 hPiLd ?_
          refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i8, i64]
          refine wpRoInd_roAddr_1 hRhoAddr ?_
          refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
          refine wpRoInd_load_1 hRhoLd ?_
          repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i8, i32, i64])
          refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [hidx_mul8]; exact hldCur) ?_
          repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64])
          refine wpRoInd_call_m hRotl ⟨by dsimp only [Arg.val]; rw [hrot32]; exact hrotB.1,
            by dsimp only [Arg.val]; rw [hrot32]; exact hrotB.2, ?_⟩
          dsimp only [Arg.val]; rw [hrot32]
          let rotVal := (rotl64 (UInt64.ofBitVec (rhoPiPrefix stT step.toNat).2) rotNat).toBitVec
          obtain ⟨hstP, hmp'⟩ := store_array64_at idxNat rotVal (by rw [hcurL]; exact hidxLt) hmp
          refine wpRoInd_store_1 (by dsimp only [Arg.val]; rw [hidx_mul8]; exact hstP) ?_
          dsimp only [Arg.val]; rw [hidx_mul8]
          repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64])
          dsimp only [wpRoInd, vals, Arg.val]
          have hs1_eq : step + BitVec.signExtend 64 (1 : BitVec 32) = step + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hs1_eq]
          have hnext : rhoPiPrefix stT (step.toNat + 1) =
              ((rhoPiPrefix stT step.toNat).1.set idxNat rotVal,
                (rhoPiPrefix stT step.toNat).1[idxNat]'(by rw [hcurL]; exact hidxLt)) := by
            rw [rhoPiPrefix_succ]; refine Prod.ext rfl ?_; dsimp only
            have hltIdx : idxNat < (rhoPiPrefix stT step.toNat).1.length := by
              rw [hcurL]; exact hidxLt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltIdx]; rfl
          refine ihP (_, step + 1#64, ()) _ hdecS
            ⟨hs1Le, by rw [hs1Eq, hnext], by rw [hs1Eq, hnext]; exact hmp',
              storeMem_inter_eq_empty_of_disjoint hdp hstP⟩
        · have hsEq : step.toNat = 24 := bv_eq_of_le_not_lt hsle hslt
          have hcs : BitVec.ult step (24 : BitVec 64) = false := by simp [BitVec.ult]; omega
          refine wpRoInd_jnz_1 (fun ht => by dsimp only [Arg.val] at ht; rw [hcs] at ht; cases ht)
            (fun _ => ?_)
          rw [hsEq, rhoPiPrefix_24_eq stT hstTL] at hmp
          generalize hstRDef : u64ToBv64List (keccakRhoPi (bv64ToU64List stT)) = stR at hmp
          have hstRL : stR.length = 25 := by
            rw [← hstRDef]; simp [u64ToBv64List, keccakRhoPi_length]
          -- Step 3: Call keccak_chi(state)
          refine wpRoInd_call_m hChi ⟨stR, R, hstRL, hdp, hmp, fun mc hmc hdc => ?_⟩
          generalize hstCDef : u64ToBv64List (keccakChi (bv64ToU64List stR)) = stC at hmc
          have hstCL : stC.length = 25 := by
            rw [← hstCDef]; simp [u64ToBv64List, keccakChi_length]
          -- Step 4: Iota step + jump to round + 1
          have hld0 := load_array64_at ro 0 (by rw [hstCL]; decide) hmc
          obtain ⟨pRc, hRcAddr, hRcLd⟩ := keccak_ro_load_rc ro hro hdc rd.toNat hrLt24
          obtain ⟨hstI, hmI⟩ := store_array64_at 0
            (stC[0]'(by rw [hstCL]; decide) ^^^ (keccakRC.getD rd.toNat 0).toBitVec)
            (by rw [hstCL]; decide) hmc
          have hz0 := bv64_sext_mul8_0
          have hsh3 : rd <<< ((3 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (8 * rd.toNat) := by
            have h := bv64_shl3_eq_mul8 rd.toNat hrLt24
            have heq : BitVec.ofNat 64 rd.toNat = rd := by simp
            rw [heq] at h; exact h
          repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64])
          refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [hz0]; exact hld0) ?_
          refine wpRoInd_roAddr_1 hRcAddr ?_
          repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64])
          refine wpRoInd_load_1 (by dsimp only [Arg.val]; rw [hsh3]; exact hRcLd) ?_
          repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64])
          refine wpRoInd_store_1 (by dsimp only [Arg.val]; rw [hz0]; exact hstI) ?_
          dsimp only [Arg.val]; rw [hz0]
          repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64])
          dsimp only [wpRoInd, vals, Arg.val]
          have hr1_eq : rd + BitVec.signExtend 64 (1 : BitVec 32) = rd + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hr1_eq]
          have hgd0 : stC[0]'(by rw [hstCL]; decide) = stC.getD 0 0#64 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hstCL]; decide)]; rfl
          have hnext : stC.set 0 (stC[0]'(by rw [hstCL]; decide) ^^^
              (keccakRC.getD rd.toNat 0).toBitVec) = roundState (rd.toNat + 1) := by
            rw [hgd0, iota_set0_eq stC rd.toNat hstCL, ← hstCDef, ← hstRDef, ← hstTDef,
              keccakRoundBv_step st rd.toNat, ← hstDef]
            dsimp only [roundState]
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hid : bv64ToU64List (u64ToBv64List
                ((List.range rd.toNat).foldl (fun acc r => keccakRound r acc)
                  (bv64ToU64List st0))) =
                (List.range rd.toNat).foldl (fun acc r => keccakRound r acc)
                  (bv64ToU64List st0) := by
              unfold bv64ToU64List u64ToBv64List; rw [List.map_map]
              have h : (UInt64.ofBitVec ∘ UInt64.toBitVec) = id := funext fun _ => rfl
              rw [h, List.map_id]
            rw [hid]
          rw [hnext] at hmI
          exact ih (rd + 1#64, ()) _ hdec
            ⟨hr1Le, by rw [hr1Eq]; exact hmI, storeMem_inter_eq_empty_of_disjoint hdc hstI⟩
    · have hrEq : rd.toNat = 24 := bv_eq_of_le_not_lt hrle hlt
      have hcmp : BitVec.ult rd (24 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine wpRoInd_jnz_1 (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd]; rw [hrEq] at hml; exact hQ ml hml hdisj

/-- Public-only leakage trace for one `Keccak-f[1600]` round at index `r < 24`. -/
public def keccakF1600RoundLeak (stPtr rcPtr piPtr rhoPtr : BitVec 64) (r : Nat) : LeakTrace :=
  let rhoPiSteps : LeakTrace :=
    [.load i64 (stPtr + BitVec.ofNat 64 8)] ++
    (List.range 24).flatMap (fun s =>
      [.branch true,
       .load i8 (piPtr + BitVec.ofNat 64 s),
       .load i8 (rhoPtr + BitVec.ofNat 64 s),
       .load i64 (stPtr + BitVec.ofNat 64 (8 * keccakPiIdx.getD s 0)),
       .call "keccak_rotl64",
       .store i64 (stPtr + BitVec.ofNat 64 (8 * keccakPiIdx.getD s 0))]) ++
    [.branch false]
  let iotaEv : LeakTrace :=
    [.load i64 stPtr, .load i64 (rcPtr + BitVec.ofNat 64 (8 * r)), .store i64 stPtr]
  [.branch true, .call "keccak_theta"] ++ rhoPiSteps ++ [.call "keccak_chi"] ++ iotaEv

/-- Full public-only leakage trace for 24-round `bssl_keccak_f1600`: depends ONLY on
`(stPtr, rcPtr, piPtr, rhoPtr)` and is completely independent of all 25 secret lanes! -/
public def keccakF1600Leak (stPtr rcPtr piPtr rhoPtr : BitVec 64) : LeakTrace :=
  (List.range 24).flatMap (keccakF1600RoundLeak stPtr rcPtr piPtr rhoPtr) ++ [.branch false]

/-- `bssl_keccak_f1600` is DOIT constant-time (`Func.IsCTRo` over `ObsSem.ct`): trace is exact
`keccakF1600Leak stPtr rcPtr piPtr rhoPtr`, 100% independent of all 25 secret state lanes. -/
public theorem bssl_keccak_f1600_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace)
    (hRotlCt : ∀ (x : BitVec 64) (r : BitVec 32) (m : Mem 64) (tr : LeakTrace)
      (Q : PostG LeakTrace [i64]) (X : XPostG LeakTrace),
      1 ≤ r.toNat → r.toNat < 64 →
      Q ((rotl64 (UInt64.ofBitVec x) r.toNat).toBitVec, ()) m tr →
      Γ.call "keccak_rotl64" [i64, i32] [i64] (x, r, ()) m tr Q X)
    (hThetaCt : ∀ (stPtr : BitVec 64) (st : List (BitVec 64)) (R : Mem 64 → Prop)
      (m : Mem 64) (tr : LeakTrace) (Q : PostG LeakTrace []) (X : XPostG LeakTrace),
      st.length = 25 → m.inter ro.mem = ∅ → (array64 stPtr st ⋆ R) m →
      (∀ m' st', st'.length = 25 → (array64 stPtr st' ⋆ R) m' → m'.inter ro.mem = ∅ →
        Q () m' tr) →
      Γ.call "keccak_theta" [i64] [] (stPtr, ()) m tr Q X)
    (hChiCt : ∀ (stPtr : BitVec 64) (st : List (BitVec 64)) (R : Mem 64 → Prop)
      (m : Mem 64) (tr : LeakTrace) (Q : PostG LeakTrace []) (X : XPostG LeakTrace),
      st.length = 25 → m.inter ro.mem = ∅ → (array64 stPtr st ⋆ R) m →
      (∀ m' st', st'.length = 25 → (array64 stPtr st' ⋆ R) m' → m'.inter ro.mem = ∅ →
        Q () m' tr) →
      Γ.call "keccak_chi" [i64] [] (stPtr, ()) m tr Q X) :
    Func.IsCTRo ro Γ Ψ bssl_keccak_f1600_body
      (Pub := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
      (Sec := List (BitVec 64) × Mem 64)
      (fun pub _ => (pub.1, ()))
      (fun _ sec => sec.2)
      (fun pub sec =>
        sec.1.length = 25 ∧ sec.2.inter ro.mem = ∅ ∧
        (∃ R, (array64 pub.1 sec.1 ⋆ R) sec.2) ∧
        (∃ R1, ro.addr "k_keccak_rc" = some pub.2.1 ∧ (Eq (keccakRcBytes.At pub.2.1) ⋆ R1) ro.mem) ∧
        (∃ R2, ro.addr "k_keccak_pi_idx" = some pub.2.2.1 ∧
          (Eq (keccakPiIdxBytes.At pub.2.2.1) ⋆ R2) ro.mem) ∧
        (∃ R3, ro.addr "k_keccak_rho_rot" = some pub.2.2.2 ∧
          (Eq (keccakRhoRotBytes.At pub.2.2.2) ⋆ R3) ro.mem))
      (fun pub => keccakF1600Leak pub.1 pub.2.1 pub.2.2.1 pub.2.2.2) := by
  intro ⟨stPtr, rcPtr, piPtr, rhoPtr⟩ ⟨st0, m0⟩ tr₀
    ⟨hst0L, hd0, ⟨R, hm0⟩, ⟨R1, hRcA, hRcM⟩, ⟨R2, hPiA, hPiM⟩, ⟨R3, hRhoA, hRhoM⟩⟩
  have hro : KeccakRoMem ro :=
    ⟨⟨rcPtr, R1, hRcA, hRcM⟩, ⟨piPtr, R2, hPiA, hPiM⟩, ⟨rhoPtr, R3, hRhoA, hRhoM⟩⟩
  unfold Func.wpGenRo bssl_keccak_f1600_body
  dsimp only
  let InvR : Tup Val [i64] → Mem 64 → LeakTrace → Prop := fun (rd, ()) ml tr =>
    rd.toNat ≤ 24 ∧ ml.inter ro.mem = ∅ ∧
    (∃ st : List (BitVec 64), st.length = 25 ∧ (array64 stPtr st ⋆ R) ml) ∧
    tr = tr₀ ++ (List.range rd.toNat).flatMap (keccakF1600RoundLeak stPtr rcPtr piPtr rhoPtr)
  refine wpGenRo_ct_loop_inv InvR (fun (rd, ()) _ _ => 24 - rd.toNat) (fun J hJ => ?_)
    (fun J (rd, ()) ml tr hInv ih => ?_)
  · dsimp only [wpGenRo, vals, Arg.val]
    exact hJ (0#64, ()) m0 tr₀ ⟨Nat.zero_le _, hd0, ⟨st0, hst0L, hm0⟩, by simp⟩
  · rcases hInv with ⟨hrle, hdisj, ⟨st, hstL, hml⟩, rfl⟩
    dsimp only [Blocks.get]
    refine wpGenRo_ct_let_1 ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
    refine ⟨by decide, wpGenRo_ct_jnz_1 (fun hlt => ?_) (fun hge => ?_)⟩
    · have hrLt24 : rd.toNat < 24 := bv_ult_true_lt hlt
      dsimp only [Arg.val] at hlt
      rw [hlt]
      refine wpGenRo_ct_call_1 (hThetaCt stPtr st R ml _ _ _ hstL hdisj hml fun mt s hsL hmt hdt =>
        ?_)
      repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
      refine wpGenRo_ct_load_1 (by
        dsimp only [Arg.val]; rw [bv64_sext_mul8_1]
        exact load_array64_at ro 1 (by rw [hsL]; decide) hmt) ?_
      dsimp only [Arg.val]; rw [bv64_sext_mul8_1]
      let trAfterTheta :=
        tr₀ ++ (List.range rd.toNat).flatMap (keccakF1600RoundLeak stPtr rcPtr piPtr rhoPtr) ++
        [.branch true, .call "keccak_theta", .load i64 (stPtr + BitVec.ofNat 64 8)]
      let rhoPiEv : Nat → LeakTrace := fun k =>
        [.branch true,
         .load i8 (piPtr + BitVec.ofNat 64 k),
         .load i8 (rhoPtr + BitVec.ofNat 64 k),
         .load i64 (stPtr + BitVec.ofNat 64 (8 * keccakPiIdx.getD k 0)),
         .call "keccak_rotl64",
         .store i64 (stPtr + BitVec.ofNat 64 (8 * keccakPiIdx.getD k 0))]
      let InvP : Tup Val [i64, i64] → Mem 64 → LeakTrace → Prop :=
        fun (_, step, ()) mp trP =>
          step.toNat ≤ 24 ∧ mp.inter ro.mem = ∅ ∧
          (∃ s' : List (BitVec 64), s'.length = 25 ∧ (array64 stPtr s' ⋆ R) mp) ∧
          trP = trAfterTheta ++ (List.range step.toNat).flatMap rhoPiEv
      refine wpGenRo_ct_loop_inv InvP (fun (_, step, ()) _ _ => 24 - step.toNat) (fun J2 hJ2 => ?_)
        (fun J2 (prev, step, ()) mp trP hIP ihS => ?_)
      · dsimp only [wpGenRo, vals, Arg.val]
        refine hJ2 (_, 0#64, ()) mt _ ⟨Nat.zero_le _, hdt, ⟨s, hsL, hmt⟩, ?_⟩
        simp [trAfterTheta, List.append_assoc]
      · rcases hIP with ⟨hsle, hdp, ⟨s', hs'L, hmp⟩, rfl⟩
        dsimp only [Blocks.get]
        refine wpGenRo_ct_let_1 ?_
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        refine ⟨by decide, wpGenRo_ct_jnz_1 (fun hslt => ?_) (fun hsge => ?_)⟩
        · have hsLt24 : step.toNat < 24 := bv_ult_true_lt hslt
          obtain ⟨pPi, hPiA', hPiLd⟩ := keccak_ro_load_pi_idx ro hro hdp step.toNat hsLt24
          obtain ⟨pRho, hRhoA', hRhoLd⟩ := keccak_ro_load_rho_rot ro hro hdp step.toNat hsLt24
          have hpPiEq : pPi = piPtr := Option.some.inj (hPiA'.symm.trans hPiA)
          have hpRhoEq : pRho = rhoPtr := Option.some.inj (hRhoA'.symm.trans hRhoA)
          subst hpPiEq hpRhoEq
          have hsOf : BitVec.ofNat 64 step.toNat = step := by simp
          rw [hsOf] at hPiLd hRhoLd
          let idxNat := keccakPiIdx.getD step.toNat 0
          let rotNat := keccakRhoRot.getD step.toNat 0
          have hidxLt : idxNat < 25 := keccakPiIdx_bounds ⟨step.toNat, hsLt24⟩
          have hrotB : 1 ≤ rotNat ∧ rotNat < 64 := keccakRhoRot_bounds ⟨step.toNat, hsLt24⟩
          have hidx_mul8 : BitVec.setWidth 64 (BitVec.ofNat 8 idxNat) * (8 : BitVec 64) =
              BitVec.ofNat 64 (8 * idxNat) := by
            apply BitVec.eq_of_toNat_eq
            simp [Nat.mod_eq_of_lt (by omega : idxNat < 256),
              Nat.mod_eq_of_lt (by omega : idxNat < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 8 * idxNat < 2 ^ 64), Nat.mul_comm]
          have hrot32 : (BitVec.setWidth 32 (BitVec.ofNat 8 rotNat)).toNat = rotNat := by
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : rotNat < 256),
              Nat.mod_eq_of_lt (by omega : rotNat < 2 ^ 32)]
          refine wpGenRo_ct_roAddr_1 hPiA ?_
          refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
          refine ⟨by decide, wpGenRo_ct_load_1 hPiLd ?_⟩
          refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i8,
            i64]; refine ⟨by decide, wpGenRo_ct_roAddr_1 hRhoA ?_⟩
          refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
          refine ⟨by decide, wpGenRo_ct_load_1 hRhoLd ?_⟩
          repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i8, i32, i64]; refine ⟨by decide, ?_⟩)
          refine wpGenRo_ct_load_1 (by
            dsimp only [Arg.val]; rw [hidx_mul8]
            exact load_array64_at ro idxNat (by rw [hs'L]; exact hidxLt) hmp) ?_
          dsimp only [Arg.val]; rw [hidx_mul8]
          repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
          refine wpGenRo_ct_call_1 (hRotlCt _ _ _ _ _ _
            (by dsimp only [Arg.val]; rw [hrot32]; exact hrotB.1)
            (by dsimp only [Arg.val]; rw [hrot32]; exact hrotB.2) ?_)
          obtain ⟨hstP, hmp'⟩ := store_array64_at idxNat _ (by rw [hs'L]; exact hidxLt) hmp
          refine wpGenRo_ct_store_1 (by dsimp only [Arg.val]; rw [hidx_mul8]; exact hstP) ?_
          dsimp only [Arg.val]; rw [hidx_mul8]
          repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
          dsimp only [wpGenRo, vals, Arg.val]
          have hs1 := bv64_add_sext1_toNat (bv_ult_true_lt hslt)
          refine ihS (_, step + BitVec.signExtend 64 (1 : BitVec 32), ()) _ _
            (by dsimp only; rw [hs1]; omega)
            ⟨by omega, storeMem_inter_eq_empty_of_disjoint hdp hstP,
              ⟨_, by simp [hs'L], hmp'⟩, ?_⟩
          dsimp only [Arg.val] at hslt
          rw [hs1, List.range_succ, List.flatMap_append, List.flatMap_singleton, hslt]
          simp only [rhoPiEv, idxNat, hsOf, List.append_assoc, List.cons_append, List.nil_append]
        · have hsEq : step.toNat = 24 := by have h := bv_ult_false_le hsge; simp at h; omega
          dsimp only [Arg.val] at hsge
          rw [hsEq, hsge]
          refine wpGenRo_ct_call_1 (hChiCt stPtr s' R mp _ _ _ hs'L hdp hmp
            fun mc s'' hs''L hmc hdc => ?_)
          obtain ⟨pRc, hRcA', hRcLd⟩ := keccak_ro_load_rc ro hro hdc rd.toNat hrLt24
          have hpRcEq : pRc = rcPtr := Option.some.inj (hRcA'.symm.trans hRcA)
          subst hpRcEq
          have hz0 := bv64_sext_mul8_0
          have hsh3 : rd <<< ((3 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (8 * rd.toNat) := by
            have h := bv64_shl3_eq_mul8 rd.toNat hrLt24
            have heq : BitVec.ofNat 64 rd.toNat = rd := by simp
            rw [heq] at h; exact h
          have hld0 := load_array64_at ro 0 (by rw [hs''L]; decide) hmc
          obtain ⟨hsI, hmI⟩ := store_array64_at 0
            (s''[0]'(by rw [hs''L]; decide) ^^^ (keccakRC.getD rd.toNat 0).toBitVec)
            (by rw [hs''L]; decide) hmc
          repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
          refine wpGenRo_ct_load_1 (by dsimp only [Arg.val]; rw [hz0]; exact hld0) ?_
          dsimp only [Arg.val]; rw [hz0]
          refine wpGenRo_ct_roAddr_1 hRcA ?_
          repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
          refine wpGenRo_ct_load_1 (by dsimp only [Arg.val]; rw [hsh3]; exact hRcLd) ?_
          dsimp only [Arg.val]; rw [hsh3]
          repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
          refine wpGenRo_ct_store_1 (by dsimp only [Arg.val]; exact hsI) ?_
          dsimp only [Arg.val]
          repeat (refine wpGenRo_ct_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64]; refine ⟨by decide, ?_⟩)
          dsimp only [wpGenRo, vals, Arg.val]
          have hr1 := bv64_add_sext1_toNat (bv_ult_true_lt hlt)
          refine ih (rd + BitVec.signExtend 64 (1 : BitVec 32), ()) _ _
            (by dsimp only; rw [hr1]; omega)
            ⟨by omega, storeMem_inter_eq_empty_of_disjoint hdc hsI,
              ⟨_, by simp [hs''L], hmI⟩, ?_⟩
          rw [hr1, List.range_succ (n := rd.toNat), List.flatMap_append, List.flatMap_singleton]
          simp only [trAfterTheta, keccakF1600RoundLeak, rhoPiEv, BitVec.add_zero,
            List.append_assoc, List.cons_append, List.nil_append]
    · have hrEq : rd.toNat = 24 := by have h := bv_ult_false_le hge; simp at h; omega
      dsimp only [wpGenRo]; dsimp only [Arg.val] at hge; rw [hrEq, hge]
      simp [keccakF1600Leak, List.append_assoc]

#assert_std3 bssl_keccak_f1600_wp
#assert_std3 bssl_keccak_f1600_ct

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
