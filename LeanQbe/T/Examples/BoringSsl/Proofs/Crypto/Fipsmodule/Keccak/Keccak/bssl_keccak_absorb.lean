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
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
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
# FrameCalc V2.9 Functional Proof for `bssl_keccak_absorb`

Proves exact equivalence of streaming absorption `bssl_keccak_absorb` (partial-block completion,
full-rate loop, and trailing partial XOR) against `bsslKeccakAbsorbSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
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
    {t : Ty} {a : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (hld : loadVal (roLoadMem ro.mem m) t a = some v)
    (hk : wpRoInd ro Γ Ψ Q X (k v) m) :
    wpRoInd ro Γ Ψ Q X (.load t (.var a) k) m := ⟨v, hld, hk⟩

private theorem wpRoInd_store_1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {t : Ty} {v : Arg Val t} {a : BitVec 64} {k : Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (hst : storeOk m t a) (hk : wpRoInd ro Γ Ψ Q X k (storeMem m t a v.val)) :
    wpRoInd ro Γ Ψ Q X (.store v (.var a) k) m := ⟨hst, hk⟩

private theorem wpRoInd_jnz_1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {c : Arg Val Ty.bool} {t e : Expr Val Cont rs} {Q : Post rs} {X : XPost} {m : Mem 64}
    (ht : c.val = true → wpRoInd ro Γ Ψ Q X t m)
    (hf : c.val = false → wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X (.jnz c t e) m := ⟨ht, hf⟩

private theorem ctx_state0_ptr (p : BitVec 64) :
    p + BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = p := by
  have h : BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = 0#64 := by decide
  rw [h, BitVec.add_zero]

private theorem xor_readable_in_ctx (ro : RoState) {inPtr : BitVec 64} {inBs : List UInt8}
    {Meta R : Mem 64 → Prop} {ml : Mem 64} (hd : ml.inter ro.mem = ∅)
    (off n : Nat) (hfit : off + n ≤ inBs.length) (hmax : inBs.length < 2 ^ 64)
    (hread : inBs.length = 0 ∨
      (∀ mr, R mr → ∃ R', (Eq (inBs.At inPtr) ⋆ R') mr) ∨
      (∃ R_ro, (Eq (inBs.At inPtr) ⋆ R_ro) ro.mem)) :
    (∀ mr, (Meta ⋆ R) mr →
      ∃ R', (Eq (((inBs.drop off).take n).At (inPtr + BitVec.ofNat 64 off)) ⋆ R') mr) ∨
    (ml.inter ro.mem = ∅ ∧
      ∃ R_ro, (Eq (((inBs.drop off).take n).At (inPtr + BitVec.ofNat 64 off)) ⋆ R_ro) ro.mem) := by
  rcases hread with h0 | hsrc
  · left; intro mr _
    have hnil : (inBs.drop off).take n = [] := by
      have : inBs = [] := List.eq_nil_of_length_eq_zero h0
      subst this; simp
    rw [hnil, list_At_nil_eq_empty]
    have hemp : Eq (∅ : Mem 64) = emp := funext fun _ => propext (by simp [emp_iff])
    exact ⟨Eq mr, by rw [hemp, emp_sep]⟩
  · rcases keccak_readable_slice ro hfit hmax hsrc with hram | ⟨R_ro, hro⟩
    · left; intro mr hmr
      rw [sep_iff] at hmr
      obtain ⟨m1, m2, rfl, hdj, _, hR⟩ := hmr
      obtain ⟨R', h'⟩ := hram m2 hR
      rw [sep_iff] at h'
      obtain ⟨ms, mr', rfl, hdj2, hms, hR'⟩ := h'
      have hsub : (Eq m1 ⋆ (Eq (((inBs.drop off).take n).At (inPtr + BitVec.ofNat 64 off)) ⋆ R'))
          (m1.union (ms.union mr')) :=
        sep_iff.mpr ⟨m1, ms.union mr', rfl, hdj, rfl,
          sep_iff.mpr ⟨ms, mr', rfl, hdj2, hms, hR'⟩⟩
      exact ⟨R' ⋆ Eq m1, by fperm hsub⟩
    · right; exact ⟨hd, R_ro, hro⟩

private theorem take_append_drop_take {α : Type} (xs : List α) (off n : Nat) :
    xs.take off ++ (xs.drop off).take n = xs.take (off + n) := by
  induction xs generalizing off with
  | nil => simp
  | cons x xs ih =>
    cases off with
    | zero => simp
    | succ k => simp [Nat.succ_add, ih]

private theorem keccakStreamAbsorbState_len (rate : Nat) (acc : List UInt8) :
    (keccakStreamAbsorbState rate acc).length = 25 := by
  unfold keccakStreamAbsorbState
  rw [keccakXorBytes_length]
  have hgo : ∀ (k : Nat) (st : List (BitVec 64)) (bs : List UInt8), st.length = 25 →
      (keccakAbsorbBlocksAux rate k st bs).length = 25 := by
    intro k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro st bs h
      dsimp only [keccakAbsorbBlocksAux]
      split
      · exact h
      · exact ih _ _ (by
          simp only [keccakF1600Bv, u64ToBv64List, List.length_map]
          exact keccakF1600_length _ (by simp [bv64ToU64List, keccakXorBytes_length, h]))
  exact hgo _ _ _ (by simp)

/-- WP soundness proof for `bssl_keccak_absorb` against `bsslKeccakAbsorbSpec`. -/
public theorem bssl_keccak_absorb_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hXor : Γ.Has "keccak_xor_bytes" (keccakXorBytesSpec ro))
    (hF1600 : Γ.Has "bssl_keccak_f1600" (bsslKeccakF1600Spec ro)) :
    ∀ xs m Q X, bsslKeccakAbsorbSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_keccak_absorb_body xs m Q X := by
  rintro ⟨ctxPtr, inPtr, inLen, ⟨⟩⟩ m Q X
    ⟨cfg, acc, inBs, R, hcfg, hro, hd0, hinBsL, hm0, hread0, hQ⟩
  have hprops := keccakConfigValid_props hcfg
  let rate := keccakRateBytes cfg
  have hrPos : 0 < rate := hprops.2.1
  have hrLe : rate ≤ 168 := hprops.2.2.1
  have hinLenLt : inBs.length < 2 ^ 64 := by rw [hinBsL]; exact inLen.isLt
  have hread : inBs.length = 0 ∨
      (∀ mr, R mr → ∃ R', (Eq (inBs.At inPtr) ⋆ R') mr) ∨
      (∃ R_ro, (Eq (inBs.At inPtr) ⋆ R_ro) ro.mem) := by
    rcases hread0 with h0 | h | h
    · left; rw [hinBsL, h0]; rfl
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  let cCfg := BitVec.ofNat 32 cfg
  let cReq := BitVec.ofNat 64 (keccakReqOutLen cfg)
  let cRate := BitVec.ofNat 64 rate
  have hrateToNat : cRate.toNat = rate := by
    simp [cRate, Nat.mod_eq_of_lt (by omega : rate < 2 ^ 64)]
  unfold Func.wpRoInd bssl_keccak_absorb_body
  dsimp only
  dsimp only [BsslKeccakAbsorbCtxMem, BsslKeccakCtxRawMem] at hm0
  -- Check ctx->phase != 0 (false since phase = 0#32)
  refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
  refine wpRoInd_load_1 (load_cell_ro ro (t := i32) (by decide) (by fperm hm0)) ?_
  refine wpRoInd_let_1 ?_
  dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i32]
  refine wpRoInd_jnz_1 (fun ht => by dsimp only [Arg.val] at ht; cases ht) (fun _ => ?_)
  -- Load rate = ctx->rate_bytes
  refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
  refine wpRoInd_load_1 (load_cell64_ro ro (by fperm hm0)) ?_
  -- Outer join group J_main (inP, remLen) entering the full-rate while loop
  let InvMain : Tup Val [i64, i64] → Mem 64 → Prop := fun (inP, remLen, ()) ml =>
    ∃ off : Nat, off ≤ inBs.length ∧ remLen.toNat = inBs.length - off ∧
      inP = inPtr + BitVec.ofNat 64 off ∧ (acc.length + off) % rate = 0 ∧
      (BsslKeccakCtxRawMem ctxPtr (keccakStreamAbsorbState rate (acc ++ inBs.take off))
        cCfg 0#32 cReq cRate 0#64 0#64 ⋆ R) ml ∧ ml.inter ro.mem = ∅
  refine wpRoInd_group1 (ts := [i64, i64]) InvMain (fun Jm hJm => ?_)
    (fun _ xs ml hIm => ?_)
  · -- Entry: branch on ctx->absorb_offset != 0
    refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
    refine wpRoInd_load_1 (load_cell64_ro ro (by fperm hm0)) ?_
    refine wpRoInd_let_1 ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
    let absOff := acc.length % rate
    have habsLt : absOff < rate := Nat.mod_lt _ hrPos
    have habsToNat : (BitVec.ofNat 64 absOff).toNat = absOff := by
      simp [Nat.mod_eq_of_lt (by omega : absOff < 2 ^ 64)]
    by_cases habs0 : absOff = 0
    · have hne : decide (BitVec.ofNat 64 absOff ≠ (0 : BitVec 64)) = false := by simp [habs0]
      refine wpRoInd_jnz_1 (fun ht => by dsimp only [Arg.val] at ht; rw [hne] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      refine hJm (inPtr, inLen, ()) m ⟨0, Nat.zero_le _, by omega, by simp, by omega, ?_, hd0⟩
      dsimp only [BsslKeccakCtxRawMem, cCfg, cReq, cRate]
      have h0 : acc.length % rate = 0 := habs0
      rw [List.take_zero, List.append_nil]
      dsimp only [rate] at h0 ⊢
      rw [h0] at hm0; exact hm0
    · have hne : decide (BitVec.ofNat 64 absOff ≠ (0 : BitVec 64)) = true := by
        rw [decide_eq_true_eq]
        intro heq
        have := congrArg BitVec.toNat heq
        rw [habsToNat] at this; exact habs0 this
      refine wpRoInd_jnz_1 (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hne] at hf; cases hf)
      -- Load absOff again, compute rem = rate - absOff
      refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
      refine wpRoInd_load_1 (load_cell64_ro ro (by fperm hm0)) ?_
      refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
      let rem := rate - absOff
      have hremEq : cRate - BitVec.ofNat 64 absOff = BitVec.ofNat 64 rem := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, hrateToNat, habsToNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
        omega
      have hremToNat : (cRate - BitVec.ofNat 64 absOff).toNat = rem := by
        rw [hremEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
      -- Join group J_take (take)
      let InvTake : Tup Val [i64] → Mem 64 → Prop := fun (take, ()) mt =>
        mt = m ∧ take.toNat = min inBs.length rem
      refine wpRoInd_group1 (ts := [i64]) InvTake (fun Jt hJt => ?_)
        (fun _ xs mt hIt => ?_)
      · refine wpRoInd_let_1 ?_
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        refine wpRoInd_jnz_1 (fun hlt => ?_) (fun hge => ?_)
        · dsimp only [wpRoInd, vals, Arg.val]
          have hlt' : inLen.toNat < rem := by
            dsimp only [Arg.val] at hlt
            have := bv_ult_true_lt hlt; rwa [hremToNat] at this
          exact hJt (inLen, ()) m ⟨rfl, by rw [Nat.min_eq_left
            (by omega : inBs.length ≤ rem)]; omega⟩
        · dsimp only [wpRoInd, vals, Arg.val]
          have hge' : rem ≤ inLen.toNat := by
            dsimp only [Arg.val] at hge
            have := bv_ult_false_le hge; rwa [hremToNat] at this
          exact hJt (cRate - BitVec.ofNat 64 absOff, ()) m
            ⟨rfl, by rw [hremToNat, Nat.min_eq_right (by omega : rem ≤ inBs.length)]⟩
      · rcases xs with ⟨take, ⟨⟩⟩
        rcases hIt with ⟨rfl, htakeEq⟩
        -- Inside J_take: call keccak_xor_bytes(&ctx->state[0], absOff, inPtr, take)
        repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
          lift1, lift2, i32, i64])
        refine wpRoInd_load_1 (load_cell64_ro ro (by fperm hm0)) ?_
        let slice := inBs.take (min inBs.length rem)
        have hsliceL : slice.length = take.toNat := by simp [slice, htakeEq]
        let Meta := cell (t := i32) (ctxPtr + 200#64) cCfg ⋆
          cell (t := i32) (ctxPtr + 204#64) 0#32 ⋆ cell64 (ctxPtr + 208#64) cReq ⋆
          cell64 (ctxPtr + 216#64) cRate ⋆ cell64 (ctxPtr + 224#64) (BitVec.ofNat 64 absOff) ⋆
          cell64 (ctxPtr + 232#64) 0#64
        have hreadS := xor_readable_in_ctx ro (Meta := Meta) (R := R) hd0 0
          (min inBs.length rem) (by have := Nat.min_le_left inBs.length rem; omega) hinLenLt hread
        simp only [List.drop_zero, BitVec.add_zero] at hreadS
        refine wpRoInd_call_m hXor ⟨keccakStreamAbsorbState rate acc, slice, Meta ⋆ R,
          keccakStreamAbsorbState_len rate acc, hsliceL,
          by dsimp only [Arg.val]; rw [habsToNat, htakeEq]; have := Nat.min_le_right inBs.length rem
             dsimp only [rem] at this; omega,
          by dsimp only [Arg.val, Meta]; rw [ctx_state0_ptr]; fperm hm0,
          by dsimp only [Arg.val]; exact hreadS, fun m1 hm1 hd1' => ?_⟩
        have hd1 : m1.inter ro.mem = ∅ := hd1' hd0
        dsimp only [Arg.val, Meta] at hm1
        rw [ctx_state0_ptr] at hm1
        refine wpRoInd_let_1 ?_
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        refine wpRoInd_jnz_1 (fun hlt => ?_) (fun hge => ?_)
        · -- Case inLen < rem: update absorb_offset and return 1
          have hlt' : inBs.length < rem := by
            dsimp only [Arg.val] at hlt
            have := bv_ult_true_lt hlt; rw [hremToNat] at this; omega
          have hsliceEq : slice = inBs := by
            simp [slice, Nat.min_eq_left (by omega : inBs.length ≤ rem)]
          have hstEq : keccakXorBytes (keccakStreamAbsorbState rate acc) absOff slice =
              keccakStreamAbsorbState rate (acc ++ inBs) := by
            rw [hsliceEq]
            exact keccakStreamAbsorbState_append_lt hrPos acc inBs
              (by dsimp only [rem] at hlt'; omega)
          have hstEq' : keccakXorBytes (keccakStreamAbsorbState rate acc)
              (BitVec.ofNat 64 absOff).toNat slice = keccakStreamAbsorbState rate (acc ++ inBs) :=
                by
            rwa [habsToNat]
          rw [hstEq'] at hm1
          refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
          refine wpRoInd_load_1 (load_cell64_ro ro (by fperm hm1)) ?_
          repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val,
            lift2, i64])
          obtain ⟨hstA, hm2, hd2⟩ := store_cell64_inter (a := ctxPtr + 224#64) hd1
            (v := BitVec.ofNat 64 absOff + inLen) (by fperm hm1)
          refine wpRoInd_store_1 hstA ?_
          dsimp only [wpRoInd, vals, Arg.val]
          have hnewOff : BitVec.ofNat 64 absOff + inLen =
              BitVec.ofNat 64 ((acc ++ inBs).length % rate) := by
            have hmod : (acc.length + inBs.length) % rate = absOff + inBs.length := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by dsimp only [rem] at hlt'; omega :
                inBs.length < rate), Nat.mod_eq_of_lt (by dsimp only [rem] at hlt'; omega :
                absOff + inBs.length < rate)]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, habsToNat, BitVec.toNat_ofNat, List.length_append, hmod,
              Nat.mod_eq_of_lt (by omega : absOff + inLen.toNat < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : absOff + inBs.length < 2 ^ 64)]
            omega
          refine hQ _ ?_ hd2
          dsimp only [BsslKeccakAbsorbCtxMem, BsslKeccakCtxRawMem]
          rw [← hnewOff]; fperm hm2
        · -- Case inLen ≥ rem: permute, store absorb_offset = 0, jump to J_main
          have hge' : rem ≤ inBs.length := by
            dsimp only [Arg.val] at hge
            have := bv_ult_false_le hge; rw [hremToNat] at this; omega
          have hsliceEq : slice = inBs.take rem := by
            simp [slice, Nat.min_eq_right hge']
          have hstEq : keccakF1600Bv (keccakXorBytes (keccakStreamAbsorbState rate acc)
              (BitVec.ofNat 64 absOff).toNat slice) =
              keccakStreamAbsorbState rate (acc ++ inBs.take rem) := by
            rw [habsToNat, hsliceEq]
            exact keccakStreamAbsorbState_append_complete hrPos acc (inBs.take rem)
              (by rw [List.length_take, Nat.min_eq_left hge']; dsimp only [rem, absOff]; omega)
          repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64])
          refine wpRoInd_call_m hF1600 ⟨keccakXorBytes (keccakStreamAbsorbState rate acc)
              (BitVec.ofNat 64 absOff).toNat slice, Meta ⋆ R,
            (by rw [keccakXorBytes_length]; exact keccakStreamAbsorbState_len rate acc), hro, hd1,
            (by dsimp only [Arg.val]; rw [ctx_state0_ptr]; exact hm1), fun m2 hm2 hd2 => ?_⟩
          dsimp only [Arg.val, Meta] at hm2; rw [ctx_state0_ptr, hstEq] at hm2
          repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val,
            lift2, i64])
          obtain ⟨hst0, hm3, hd3⟩ := store_cell64_inter (a := ctxPtr + 224#64) hd2
            (v := (0 : BitVec 64)) (by fperm hm2)
          refine wpRoInd_store_1 hst0 ?_
          dsimp only [wpRoInd, vals, Arg.val]
          have hremSub : (inLen - (cRate - BitVec.ofNat 64 absOff)).toNat = inBs.length - rem := by
            rw [BitVec.toNat_sub, hremToNat]
            have h1 : 2 ^ 64 - rem + inLen.toNat = 2 ^ 64 + (inBs.length - rem) := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          refine hJm _ _ ⟨rem, hge', hremSub, by rw [hremEq], by
            have : acc.length + rem = (acc.length / rate + 1) * rate := by
              have hd := Nat.div_add_mod acc.length rate
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (acc.length / rate) rate]
              dsimp only [rem, absOff]; omega
            rw [this, Nat.mul_mod_left], ?_, hd3⟩
          dsimp only [BsslKeccakCtxRawMem]; fperm hm3
  · -- Body of J_main: while (remLen >= rate) loop
    refine wpRoInd_loop_inv InvMain (fun (_, remLen, ()) _ => remLen.toNat) (fun Jw hJw => ?_)
      (fun Jw (inP, remLen, ()) ml hIw ihW => ?_)
    · dsimp only [wpRoInd, vals, Arg.val]
      exact hJw xs ml hIm
    · rcases hIw with ⟨off, hoffLe, hremEq, rfl, hmod0, hml, hdl⟩
      dsimp only [Blocks.get, BsslKeccakCtxRawMem] at hml ⊢
      refine wpRoInd_let_1 ?_
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
      refine wpRoInd_jnz_1 (fun hge => ?_) (fun hlt => ?_)
      · -- Full rate block: xor_bytes + f1600 + advance by rate
        have hge' : rate ≤ remLen.toNat := by
          dsimp only [Arg.val] at hge
          simp only [BitVec.ule, decide_eq_true_eq] at hge; rwa [hrateToNat] at hge
        let blk := (inBs.drop off).take rate
        have hblkL : blk.length = cRate.toNat := by
          simp [blk, hrateToNat, List.length_drop]; omega
        let Meta := cell (t := i32) (ctxPtr + 200#64) cCfg ⋆
          cell (t := i32) (ctxPtr + 204#64) 0#32 ⋆ cell64 (ctxPtr + 208#64) cReq ⋆
          cell64 (ctxPtr + 216#64) cRate ⋆ cell64 (ctxPtr + 224#64) 0#64 ⋆
          cell64 (ctxPtr + 232#64) 0#64
        have hreadB := xor_readable_in_ctx ro (Meta := Meta) (R := R) hdl off rate
          (by omega) hinLenLt hread
        repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
          lift1, lift2, i32, i64])
        refine wpRoInd_call_m hXor ⟨keccakStreamAbsorbState rate (acc ++ inBs.take off), blk,
          Meta ⋆ R, keccakStreamAbsorbState_len rate _, hblkL,
          by dsimp only [Arg.val]; rw [show (0 : BitVec 64).toNat = 0 from rfl, hrateToNat]; omega,
          by dsimp only [Arg.val, Meta]; rw [ctx_state0_ptr]; fperm hml,
          by dsimp only [Arg.val]; exact hreadB, fun m1 hm1 hd1' => ?_⟩
        have hd1 : m1.inter ro.mem = ∅ := hd1' hdl
        dsimp only [Arg.val] at hm1; rw [ctx_state0_ptr] at hm1
        repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
          lift1, lift2, i32, i64])
        refine wpRoInd_call_m hF1600 ⟨keccakXorBytes (keccakStreamAbsorbState rate
            (acc ++ inBs.take off)) (0 : BitVec 64).toNat blk, Meta ⋆ R,
          (by rw [keccakXorBytes_length]; exact keccakStreamAbsorbState_len rate _), hro, hd1,
          (by dsimp only [Arg.val]; rw [ctx_state0_ptr]; exact hm1), fun m2 hm2 hd2 => ?_⟩
        dsimp only [Arg.val, Meta] at hm2; rw [ctx_state0_ptr] at hm2
        repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val,
          lift2, i64])
        dsimp only [wpRoInd, vals, Arg.val]
        have hsub : (remLen - cRate).toNat = inBs.length - (off + rate) := by
          rw [BitVec.toNat_sub, hrateToNat]
          have h1 : 2 ^ 64 - rate + remLen.toNat = 2 ^ 64 + (inBs.length - (off + rate)) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hstEq : keccakF1600Bv (keccakXorBytes (keccakStreamAbsorbState rate
            (acc ++ inBs.take off)) (0 : BitVec 64).toNat blk) =
            keccakStreamAbsorbState rate (acc ++ inBs.take (off + rate)) := by
          rw [show (0 : BitVec 64).toNat = 0 from rfl]
          have h := keccakStreamAbsorbState_append_full hrPos (acc ++ inBs.take off) blk
            (by rw [List.length_append, List.length_take, Nat.min_eq_left hoffLe]; exact hmod0)
            (by rw [hblkL, hrateToNat])
          rw [List.append_assoc, take_append_drop_take] at h
          exact h
        rw [hstEq] at hm2
        refine ihW (inPtr + BitVec.ofNat 64 off + cRate, remLen - cRate, ()) _
          (by dsimp only; rw [hsub]; omega) ⟨off + rate, by omega, hsub, ?_, by
          rw [← Nat.add_assoc, Nat.add_mod_right]; exact hmod0, ?_, hd2⟩
        · rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, hrateToNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : off + rate < 2 ^ 64)]
        · dsimp only [BsslKeccakCtxRawMem]; fperm hm2
      · -- Remainder remLen < rate: optional tail XOR, store absorb_offset, return 1
        have hlt' : remLen.toNat < rate := by
          dsimp only [Arg.val] at hlt
          simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] at hlt
          rwa [hrateToNat] at hlt
        let InvTail : Tup Val [] → Mem 64 → Prop := fun () mt =>
          (BsslKeccakCtxRawMem ctxPtr (keccakStreamAbsorbState rate (acc ++ inBs))
            cCfg 0#32 cReq cRate 0#64 0#64 ⋆ R) mt ∧ mt.inter ro.mem = ∅
        refine wpRoInd_group1 (ts := []) InvTail (fun Jt hJt => ?_)
          (fun _ xs mt hIt => ?_)
        · refine wpRoInd_let_1 ?_
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          refine wpRoInd_jnz_1 (fun hgt => ?_) (fun hzero => ?_)
          · -- remLen > 0: XOR tail bytes
            have hpos : 0 < remLen.toNat := by
              dsimp only [Arg.val] at hgt
              exact bv_ult_true_lt hgt
            let tail := inBs.drop off
            have htailL : tail.length = remLen.toNat := by simp [tail]; omega
            let Meta := cell (t := i32) (ctxPtr + 200#64) cCfg ⋆
              cell (t := i32) (ctxPtr + 204#64) 0#32 ⋆ cell64 (ctxPtr + 208#64) cReq ⋆
              cell64 (ctxPtr + 216#64) cRate ⋆ cell64 (ctxPtr + 224#64) 0#64 ⋆
              cell64 (ctxPtr + 232#64) 0#64
            have hreadT := xor_readable_in_ctx ro (Meta := Meta) (R := R) hdl off remLen.toNat
              (by omega) hinLenLt hread
            have htkEq : (inBs.drop off).take remLen.toNat = tail :=
              List.take_of_length_le (by simp [List.length_drop]; omega)
            rw [htkEq] at hreadT
            repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
              lift1, lift2, i32, i64])
            refine wpRoInd_call_m hXor ⟨keccakStreamAbsorbState rate (acc ++ inBs.take off), tail,
              Meta ⋆ R, keccakStreamAbsorbState_len rate _, htailL,
              by dsimp only [Arg.val]; rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega,
              by dsimp only [Arg.val, Meta]; rw [ctx_state0_ptr]; fperm hml,
              by dsimp only [Arg.val]; exact hreadT, fun m1 hm1 hd1' => ?_⟩
            have hd1 : m1.inter ro.mem = ∅ := hd1' hdl
            dsimp only [Arg.val, Meta] at hm1; rw [ctx_state0_ptr] at hm1
            have hstEq : keccakXorBytes (keccakStreamAbsorbState rate (acc ++ inBs.take off))
                (0 : BitVec 64).toNat tail = keccakStreamAbsorbState rate (acc ++ inBs) := by
              rw [show (0 : BitVec 64).toNat = 0 from rfl]
              have hmod' : (acc ++ inBs.take off).length % rate = 0 := by
                rw [List.length_append, List.length_take, Nat.min_eq_left hoffLe]; exact hmod0
              have h := keccakStreamAbsorbState_append_lt hrPos (acc ++ inBs.take off) tail
                (by rw [hmod', htailL]; omega)
              rw [hmod', List.append_assoc, List.take_append_drop] at h
              exact h
            rw [hstEq] at hm1
            dsimp only [wpRoInd, vals, Arg.val]
            exact hJt () m1 ⟨by dsimp only [BsslKeccakCtxRawMem]; fperm hm1, hd1⟩
          · -- remLen = 0: off = inBs.length
            have h0 : remLen.toNat = 0 := by
              dsimp only [Arg.val] at hzero
              have h := bv_ult_false_le hzero; simp at h; omega
            have hoffEq : off = inBs.length := by omega
            have htakeAll : inBs.take off = inBs := by rw [hoffEq, List.take_length]
            rw [htakeAll] at hml
            dsimp only [wpRoInd, vals, Arg.val]
            exact hJt () ml ⟨by dsimp only [BsslKeccakCtxRawMem]; fperm hml, hdl⟩
        · -- Join J_tail: store ctx->absorb_offset = remLen and return 1
          rcases xs with ⟨⟩; rcases hIt with ⟨hmt, hdt⟩
          dsimp only [BsslKeccakCtxRawMem] at hmt
          refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
          obtain ⟨hstA, hm2, hd2⟩ := store_cell64_inter (a := ctxPtr + 224#64) hdt (v := remLen)
            (by fperm hmt)
          refine wpRoInd_store_1 hstA ?_
          dsimp only [wpRoInd, vals, Arg.val]
          have hremMod : remLen = BitVec.ofNat 64 ((acc ++ inBs).length % rate) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, List.length_append,
              show acc.length + inBs.length = (acc.length + off) + remLen.toNat by omega,
              Nat.add_mod, hmod0, Nat.zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt hlt', Nat.mod_eq_of_lt (by omega : remLen.toNat < 2 ^ 64)]
          refine hQ _ ?_ hd2
          dsimp only [BsslKeccakAbsorbCtxMem, BsslKeccakCtxRawMem]
          rw [← hremMod]; fperm hm2

#assert_std3 bssl_keccak_absorb_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
