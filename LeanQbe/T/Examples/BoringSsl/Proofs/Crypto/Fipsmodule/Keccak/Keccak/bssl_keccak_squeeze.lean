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
# FrameCalc V2.9 Functional Proof for `bssl_keccak_squeeze`

Proves exact equivalence of `bssl_keccak_squeeze` (finalization from absorb phase + multi-block
XOF/SHA-3 streaming squeeze) against `bsslKeccakSqueezeSpec`.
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
    p + BitVec.signExtend 64 0#32 * 8#64 = p := by
  have h : BitVec.signExtend 64 0#32 * 8#64 = 0#64 := by decide
  rw [h, BitVec.add_zero]

private theorem keccakIterF1600_len (k : Nat) (st : List (BitVec 64)) (hl : st.length = 25) :
    (keccakIterF1600 k st).length = 25 := by
  induction k generalizing st with
  | zero => exact hl
  | succ k ih =>
    refine ih _ ?_
    simp only [keccakF1600Bv, u64ToBv64List, List.length_map]
    exact keccakF1600_length _ (by simp [bv64ToU64List, hl])

private theorem keccakFinalizeState_len (cfg : Nat) (acc : List UInt8) :
    (keccakFinalizeState cfg acc).length = 25 := by
  simp only [keccakFinalizeState, keccakF1600Bv, u64ToBv64List, List.length_map]
  refine keccakF1600_length _ ?_
  simp only [bv64ToU64List, List.length_map]
  have hxor1 : ∀ (s : List (BitVec 64)) (p : Nat) (b : UInt8),
      (keccakXorByteAt s p b).length = s.length := fun s p b => by
    unfold keccakXorByteAt; simp
  rw [hxor1, hxor1]
  unfold keccakStreamAbsorbState
  rw [keccakXorBytes_length]
  have hgo : ∀ (k : Nat) (st : List (BitVec 64)) (bs : List UInt8), st.length = 25 →
      (keccakAbsorbBlocksAux (keccakRateBytes cfg) k st bs).length = 25 := by
    intro k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro st bs h; dsimp only [keccakAbsorbBlocksAux]; split
      · exact h
      · refine ih _ _ ?_
        simp only [keccakF1600Bv, u64ToBv64List, List.length_map]
        exact keccakF1600_length _ (by simp [bv64ToU64List, keccakXorBytes_length, h])
  exact hgo _ _ _ (by simp)

private theorem keccakSqueezeOff_le (rate s : Nat) (hr : 0 < rate) :
    keccakSqueezeOff rate s ≤ rate := by
  unfold keccakSqueezeOff; split
  · omega
  · have := Nat.mod_lt (s - 1) hr; omega

private theorem keccakSqueeze_advance (rate s todo : Nat) (hr : 0 < rate) (htPos : 0 < todo)
    (hfit : (if keccakSqueezeOff rate s == rate then 0 else keccakSqueezeOff rate s) + todo ≤
      rate) :
    keccakSqueezeOff rate (s + todo) =
      (if keccakSqueezeOff rate s == rate then 0 else keccakSqueezeOff rate s) + todo ∧
    keccakSqueezePerms rate (s + todo) =
      (if keccakSqueezeOff rate s == rate then keccakSqueezePerms rate s + 1
       else keccakSqueezePerms rate s) := by
  unfold keccakSqueezeOff keccakSqueezePerms at *
  by_cases hs0 : s = 0
  · subst hs0
    have hne : (todo == 0) = false := by simp; omega
    have h0ne : ((0 : Nat) == rate) = false := by simp; omega
    simp only [beq_self_eq_true, ↓reduceIte, h0ne, Nat.zero_add, hne, Bool.false_eq_true] at hfit ⊢
    exact ⟨by rw [Nat.mod_eq_of_lt (by omega : todo - 1 < rate)]; omega,
      Nat.div_eq_of_lt (by omega : todo - 1 < rate)⟩
  · have hsNe : (s == 0) = false := by simp [hs0]
    have hstNe : (s + todo == 0) = false := by simp; omega
    simp only [hsNe, hstNe, Bool.false_eq_true, ↓reduceIte] at hfit ⊢
    have hdiv := Nat.div_add_mod (s - 1) rate
    have hmodLt := Nat.mod_lt (s - 1) hr
    by_cases hfull : (s - 1) % rate + 1 = rate
    · simp only [hfull, beq_self_eq_true, ↓reduceIte, Nat.zero_add] at hfit ⊢
      have hdecomp : s + todo - 1 = ((s - 1) / rate + 1) * rate + (todo - 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((s - 1) / rate) rate]; omega
      rw [hdecomp, Nat.mul_comm ((s - 1) / rate + 1) rate, Nat.mul_add_mod, Nat.mul_add_div hr,
        Nat.mod_eq_of_lt (by omega : todo - 1 < rate),
        Nat.div_eq_of_lt (by omega : todo - 1 < rate)]
      exact ⟨by omega, by omega⟩
    · have hneB : ((s - 1) % rate + 1 == rate) = false := by simp [hfull]
      simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hfit ⊢
      have hdecomp : s + todo - 1 = rate * ((s - 1) / rate) + ((s - 1) % rate + todo) := by omega
      rw [hdecomp, Nat.mul_add_mod, Nat.mul_add_div hr,
        Nat.mod_eq_of_lt (by omega : (s - 1) % rate + todo < rate),
        Nat.div_eq_of_lt (by omega : (s - 1) % rate + todo < rate)]
      exact ⟨by omega, by omega⟩

private theorem keccakSqueezeStream_len (cfg : Nat) (acc : List UInt8) (n : Nat)
    (hcfg : keccakConfigValid cfg = true) :
    (keccakSqueezeStream cfg acc n).length = n := by
  have hrPos : 0 < keccakRateBytes cfg := (keccakConfigValid_props hcfg).2.1
  unfold keccakSqueezeStream
  rw [List.length_take, Nat.min_eq_left]
  have hgo : ∀ (k : Nat) (st : List (BitVec 64)),
      (keccakSqueezeBlocksBv (keccakRateBytes cfg) k st).length = k * keccakRateBytes cfg := by
    intro k; induction k with
    | zero => intro _; simp [keccakSqueezeBlocksBv]
    | succ k ih =>
      intro st
      simp only [keccakSqueezeBlocksBv, List.length_append, keccakReadBytes_length, ih]
      rw [Nat.add_mul, Nat.one_mul]; omega
  rw [hgo]
  have hdiv := Nat.div_add_mod (n + keccakRateBytes cfg - 1) (keccakRateBytes cfg)
  have hmod : (n + keccakRateBytes cfg - 1) % keccakRateBytes cfg < keccakRateBytes cfg :=
    Nat.mod_lt _ hrPos
  have hmul : (n + keccakRateBytes cfg - 1) / keccakRateBytes cfg * keccakRateBytes cfg =
      keccakRateBytes cfg * ((n + keccakRateBytes cfg - 1) / keccakRateBytes cfg) :=
    Nat.mul_comm _ _
  omega

private theorem keccak_squeeze_loop_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hF1600 : Γ.Has "bssl_keccak_f1600" (bsslKeccakF1600Spec ro))
    (hRead : Γ.Has "keccak_read_bytes" keccakReadBytesSpec)
    {ctxPtr outPtr outLen : BitVec 64} {Q : Post [i32]} {X : XPost}
    (cfg : Nat) (acc : List UInt8) (squeezed : Nat) (R : Mem 64 → Prop)
    (hcfg : keccakConfigValid cfg = true) (hro : KeccakRoMem ro)
    (hQ0 : ∀ m', (Eq (((keccakSqueezeStream cfg acc (squeezed + outLen.toNat)).drop squeezed).At
        outPtr) ⋆ BsslKeccakSqueezeCtxMem cfg acc (squeezed + outLen.toNat) ctxPtr ⋆ R) m' →
      m'.inter ro.mem = ∅ → Q (1#32, ()) m')
    {m0 : Mem 64}
    (hm0 : (region outPtr outLen.toNat ⋆ BsslKeccakSqueezeCtxMem cfg acc squeezed ctxPtr ⋆ R) m0)
    (hd0 : m0.inter ro.mem = ∅) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := .add i64, args := (.var ctxPtr, .imm 216#64, ()) }
        fun p5 => .load i64 (.var p5.1) fun rateV =>
        .group (sig := [[i64, i64]]) (fun Js => .cons (fun p6 =>
          .let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool rfl,
                  args := (.var p6.2.1, .imm 0#64, ()) } fun p7 =>
          .jnz (.var p7.1)
            (.group (sig := [[]]) (fun _ => .cons (fun _ =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var ctxPtr, .imm 232#64, ()) } fun p9 =>
              .load i64 (.var p9.1) fun sq1 =>
              .let_ { sig := [i64, i64], code := .sub i64,
                      args := (.var rateV, .var sq1, ()) } fun remV =>
              .group (sig := [[i64]]) (fun _ => .cons (fun todoP =>
                .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z0 =>
                .let_ { sig := [i64, i64], code := .mul i64,
                        args := (.var z0.1, .imm 8#64, ()) } fun z1 =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var ctxPtr, .var z1.1, ()) } fun stP =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var ctxPtr, .imm 232#64, ()) } fun sqP =>
                .load i64 (.var sqP.1) fun sq2 =>
                .call "keccak_read_bytes" (as := [i64, i64, i64, i64]) (bs := [])
                  (.var stP.1, .var sq2, .var p6.1, .var todoP.1, ()) fun _ =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var p6.1, .var todoP.1, ()) } fun out1 =>
                .let_ { sig := [i64, i64], code := .sub i64,
                        args := (.var p6.2.1, .var todoP.1, ()) } fun len1 =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var ctxPtr, .imm 232#64, ()) } fun sqP2 =>
                .load i64 (.var sqP2.1) fun sq3 =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var sq3, .var todoP.1, ()) } fun sqNew =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var ctxPtr, .imm 232#64, ()) } fun sqP3 =>
                .store (t := i64) (.var sqNew.1) (.var sqP3.1)
                  (.jump Js.1 (.var out1.1, .var len1.1, ()))) .nil)
              (fun Js2 =>
                .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool rfl,
                        args := (.var p6.2.1, .var remV.1, ()) } fun cmpT =>
                .jnz (.var cmpT.1)
                  (.jump Js2.1 (.var p6.2.1, ()))
                  (.jump Js2.1 (.var remV.1, ())))) .nil)
            (fun Js1 =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var ctxPtr, .imm 232#64, ()) } fun sqP0 =>
              .load i64 (.var sqP0.1) fun sq0 =>
              .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool rfl,
                      args := (.var sq0, .var rateV, ()) } fun cmpR =>
              .jnz (.var cmpR.1)
                (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z0 =>
                 .let_ { sig := [i64, i64], code := .mul i64,
                         args := (.var z0.1, .imm 8#64, ()) } fun z1 =>
                 .let_ { sig := [i64, i64], code := .add i64,
                         args := (.var ctxPtr, .var z1.1, ()) } fun stP =>
                 .call "bssl_keccak_f1600" (as := [i64]) (bs := []) (.var stP.1, ()) fun _ =>
                 .let_ { sig := [i64, i64], code := .add i64,
                         args := (.var ctxPtr, .imm 232#64, ()) } fun sqP1 =>
                 .store (t := i64) (.imm 0#64) (.var sqP1.1) (.jump Js1.1 ()))
                (.jump Js1.1 ())))
            (.ret (.imm 1#32, ()))) .nil)
        (fun Js => .jump Js.1 (.var outPtr, .var outLen, ()))) m0 := by
  have hprops := keccakConfigValid_props hcfg
  let rate := keccakRateBytes cfg
  have hrPos : 0 < rate := hprops.2.1
  have hrLe : rate ≤ 168 := hprops.2.2.1
  let cCfg := BitVec.ofNat 32 cfg
  let cReq := BitVec.ofNat 64 (keccakReqOutLen cfg)
  let cRate := BitVec.ofNat 64 rate
  let cAbs := BitVec.ofNat 64 (acc.length % rate)
  have hrateToNat : cRate.toNat = rate := by
    simp [cRate, Nat.mod_eq_of_lt (by omega : rate < 2 ^ 64)]
  dsimp only [BsslKeccakSqueezeCtxMem, BsslKeccakCtxRawMem] at hm0
  refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
  refine wpRoInd_load_1 (load_cell64_ro ro (by fperm hm0)) ?_
  let InvW : Tup Val [i64, i64] → Mem 64 → Prop := fun (outP, remLen, ()) ml =>
    ∃ done : Nat, done ≤ outLen.toNat ∧ remLen.toNat = outLen.toNat - done ∧
      outP = outPtr + BitVec.ofNat 64 done ∧
      (Eq (((keccakSqueezeStream cfg acc (squeezed + done)).drop squeezed).At outPtr) ⋆
        region outP remLen.toNat ⋆
        BsslKeccakSqueezeCtxMem cfg acc (squeezed + done) ctxPtr ⋆ R) ml ∧
      ml.inter ro.mem = ∅
  refine wpRoInd_loop_inv InvW (fun (_, remLen, ()) _ => remLen.toNat) (fun Jw hJw => ?_)
    (fun Jw (outP, remLen, ()) ml hIw ihW => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    refine hJw (outPtr, outLen, ()) m0 ⟨0, Nat.zero_le _, by omega, by simp, ?_, hd0⟩
    have hdrop0 : (keccakSqueezeStream cfg acc (squeezed + 0)).drop squeezed = [] := by
      rw [Nat.add_zero]
      exact List.drop_eq_nil_of_le
        (by rw [keccakSqueezeStream_len cfg acc squeezed hcfg]; exact Nat.le_refl _)
    rw [hdrop0, list_At_nil_eq_empty, Nat.add_zero]
    have hemp : Eq (∅ : Mem 64) = emp := funext fun _ => propext (by simp [emp_iff])
    rw [hemp, emp_sep]; dsimp only [BsslKeccakSqueezeCtxMem, BsslKeccakCtxRawMem]; fperm hm0
  · rcases hIw with ⟨done, hdoneLe, hremEq, rfl, hml, hdl⟩
    dsimp only [Blocks.get]
    refine wpRoInd_let_1 ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
    refine wpRoInd_jnz_1 (fun hgt => ?_) (fun hzero => ?_)
    · have hpos : 0 < remLen.toNat := by dsimp only [Arg.val] at hgt; exact bv_ult_true_lt hgt
      let curSq := squeezed + done
      let sqOff0 := keccakSqueezeOff rate curSq
      have hsqLe : sqOff0 ≤ rate := keccakSqueezeOff_le rate curSq hrPos
      have hsqToNat : (BitVec.ofNat 64 sqOff0).toNat = sqOff0 := by
        simp [Nat.mod_eq_of_lt (by omega : sqOff0 < 2 ^ 64)]
      let off1 := if sqOff0 == rate then 0 else sqOff0
      let st1 := if sqOff0 == rate then
          keccakF1600Bv (keccakIterF1600 (keccakSqueezePerms rate curSq)
            (keccakFinalizeState cfg acc))
        else keccakIterF1600 (keccakSqueezePerms rate curSq) (keccakFinalizeState cfg acc)
      have hst1L : st1.length = 25 := by
        dsimp only [st1]; split
        · simp only [keccakF1600Bv, u64ToBv64List, List.length_map]
          exact keccakF1600_length _ (by simp [bv64ToU64List,
            keccakIterF1600_len _ _ (keccakFinalizeState_len cfg acc)])
        · exact keccakIterF1600_len _ _ (keccakFinalizeState_len cfg acc)
      have hoff1Lt : off1 < rate := by
        dsimp only [off1]; split
        · exact hrPos
        · rename_i hne; simp only [beq_iff_eq] at hne; omega
      have hoff1ToNat : (BitVec.ofNat 64 off1).toNat = off1 := by
        simp [Nat.mod_eq_of_lt (by omega : off1 < 2 ^ 64)]
      let InvPerm : Tup Val [] → Mem 64 → Prop := fun () mp =>
        (Eq (((keccakSqueezeStream cfg acc curSq).drop squeezed).At outPtr) ⋆
          region (outPtr + BitVec.ofNat 64 done) remLen.toNat ⋆
          BsslKeccakCtxRawMem ctxPtr st1 cCfg 1#32 cReq cRate cAbs (BitVec.ofNat 64 off1) ⋆ R) mp ∧
        mp.inter ro.mem = ∅
      refine wpRoInd_group1 (ts := []) InvPerm (fun Jp hJp => ?_)
        (fun _ xs mp hIp => ?_)
      · dsimp only [BsslKeccakSqueezeCtxMem, BsslKeccakCtxRawMem] at hml
        refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
        refine wpRoInd_load_1 (load_cell64_ro ro (by fperm hml)) ?_
        refine wpRoInd_let_1 ?_
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        refine wpRoInd_jnz_1 (fun heq => ?_) (fun hne => ?_)
        · have heqNat : sqOff0 = rate := by
            dsimp only [Arg.val] at heq
            have := congrArg BitVec.toNat (of_decide_eq_true heq)
            rwa [hsqToNat, hrateToNat] at this
          repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64])
          refine wpRoInd_call_m hF1600 ⟨_, _, keccakIterF1600_len _ _
            (keccakFinalizeState_len cfg acc), hro, hdl,
            by dsimp only [Arg.val]; rw [ctx_state0_ptr]; fperm hml, fun m1 hm1 hd1 => ?_⟩
          dsimp only [Arg.val] at hm1; rw [ctx_state0_ptr] at hm1
          refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
          obtain ⟨hs0, hm2, hd2⟩ := store_cell64_inter (a := ctxPtr + 232#64) hd1
            (v := (0 : BitVec 64)) (by fperm hm1)
          refine wpRoInd_store_1 hs0 ?_
          dsimp only [wpRoInd, vals, Arg.val]
          refine hJp () _ ⟨?_, hd2⟩
          dsimp only [st1, off1, BsslKeccakCtxRawMem]
          simp only [heqNat, beq_self_eq_true, ↓reduceIte]
          fperm hm2
        · have hneNat : sqOff0 ≠ rate := by
            dsimp only [Arg.val] at hne
            intro h; apply of_decide_eq_false hne
            exact congrArg (BitVec.ofNat 64) h
          dsimp only [wpRoInd, vals, Arg.val]
          refine hJp () ml ⟨?_, hdl⟩
          dsimp only [st1, off1, BsslKeccakCtxRawMem]
          simp only [beq_iff_eq, hneNat, ↓reduceIte]
          fperm hml
      · rcases xs with ⟨⟩; rcases hIp with ⟨hmp, hdp⟩
        dsimp only [BsslKeccakCtxRawMem] at hmp
        refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
        refine wpRoInd_load_1 (load_cell64_ro ro (by fperm hmp)) ?_
        refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
        let rem := rate - off1
        have hremBvToNat : (cRate - BitVec.ofNat 64 off1).toNat = rem := by
          rw [BitVec.toNat_sub, hrateToNat, hoff1ToNat]
          have h1 : 2 ^ 64 - off1 + rate = 2 ^ 64 + rem := by dsimp only [rem]; omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by dsimp only [rem]; omega)]
        let InvTodo : Tup Val [i64] → Mem 64 → Prop := fun (todo, ()) mt =>
          mt = mp ∧ todo.toNat = min remLen.toNat rem
        refine wpRoInd_group1 (ts := [i64]) InvTodo (fun Jt hJt => ?_)
          (fun _ xs mt hIt => ?_)
        · refine wpRoInd_let_1 ?_
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          refine wpRoInd_jnz_1 (fun hlt => ?_) (fun hge => ?_)
          · dsimp only [wpRoInd, vals, Arg.val]
            have hlt' : remLen.toNat < rem := by
              dsimp only [Arg.val] at hlt
              have := bv_ult_true_lt hlt; rwa [hremBvToNat] at this
            exact hJt (remLen, ()) mp ⟨rfl, by rw [Nat.min_eq_left (by omega)]⟩
          · dsimp only [wpRoInd, vals, Arg.val]
            have hge' : rem ≤ remLen.toNat := by
              dsimp only [Arg.val] at hge
              have := bv_ult_false_le hge; rwa [hremBvToNat] at this
            exact hJt (cRate - BitVec.ofNat 64 off1, ()) mp
              ⟨rfl, by rw [hremBvToNat, Nat.min_eq_right hge']⟩
        · rcases xs with ⟨todo, ⟨⟩⟩; rcases hIt with ⟨rfl, htodoEq⟩
          have htodoPos : 0 < todo.toNat := by
            rw [htodoEq]; exact Nat.lt_min.mpr ⟨hpos, by dsimp only [rem]; omega⟩
          have htodoLeRem : todo.toNat ≤ rem := by rw [htodoEq]; exact Nat.min_le_right _ _
          have htodoLeLen : todo.toNat ≤ remLen.toNat := by rw [htodoEq]; exact Nat.min_le_left _ _
          repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64])
          refine wpRoInd_load_1 (load_cell64_ro ro (by fperm hmp)) ?_
          have hregSp : region (outPtr + BitVec.ofNat 64 done) remLen.toNat =
              (region (outPtr + BitVec.ofNat 64 done) todo.toNat ⋆
                region (outPtr + BitVec.ofNat 64 done + todo) (remLen.toNat - todo.toNat)) := by
            have hsp := region_split (a := outPtr + BitVec.ofNat 64 done) (n1 := todo.toNat)
              (n2 := remLen.toNat - todo.toNat) (by omega)
            rw [Nat.add_sub_cancel' htodoLeLen] at hsp
            have htodoBv : BitVec.ofNat 64 todo.toNat = todo := by simp
            rwa [htodoBv] at hsp
          rw [hregSp] at hmp
          let FrameRd : Mem 64 → Prop :=
            Eq (((keccakSqueezeStream cfg acc curSq).drop squeezed).At outPtr) ⋆
            region (outPtr + BitVec.ofNat 64 done + todo) (remLen.toNat - todo.toNat) ⋆
            cell (t := i32) (ctxPtr + 200#64) cCfg ⋆ cell (t := i32) (ctxPtr + 204#64) 1#32 ⋆
            cell64 (ctxPtr + 208#64) cReq ⋆ cell64 (ctxPtr + 216#64) cRate ⋆
            cell64 (ctxPtr + 224#64) cAbs ⋆ cell64 (ctxPtr + 232#64) (BitVec.ofNat 64 off1) ⋆ R
          have hspDisj := sep_inter_empty_split
            (P := region (outPtr + BitVec.ofNat 64 done) todo.toNat)
            (Q := array64 ctxPtr st1 ⋆ FrameRd) (by dsimp only [FrameRd]; fperm hmp) hdp
          have hmpRd : (region (outPtr + BitVec.ofNat 64 done) todo.toNat ⋆ array64 ctxPtr st1 ⋆
              (fun mr => FrameRd mr ∧ mr.inter ro.mem = ∅)) mt := by
            rw [sep_iff] at hspDisj
            obtain ⟨m1, m2, rfl, hdj, ⟨hr1, _⟩, ⟨hm2, hd2⟩⟩ := hspDisj
            have hm2' := sep_inter_empty_split hm2 hd2
            rw [sep_iff] at hm2'
            obtain ⟨ma, mf, rfl, hdj2, ⟨ha, _⟩, hf⟩ := hm2'
            have hfin : (region (outPtr + BitVec.ofNat 64 done) todo.toNat ⋆
                (array64 ctxPtr st1 ⋆ (fun mr => FrameRd mr ∧ mr.inter ro.mem = ∅)))
                (m1.union (ma.union mf)) :=
              sep_iff.mpr ⟨m1, ma.union mf, rfl, hdj, hr1,
                sep_iff.mpr ⟨ma, mf, rfl, hdj2, ha, hf⟩⟩
            fperm hfin
          refine wpRoInd_call_m hRead ⟨st1, fun mr => FrameRd mr ∧ mr.inter ro.mem = ∅,
            hst1L, by dsimp only [Arg.val]; rw [hoff1ToNat]; omega,
            by dsimp only [Arg.val]; rw [ctx_state0_ptr]; exact hmpRd, fun m1 hm1 => ?_⟩
          dsimp only [Arg.val] at hm1; rw [ctx_state0_ptr, hoff1ToNat] at hm1
          have hd1 : m1.inter ro.mem = ∅ := by
            have hbase := sep_inter_empty_split
              (P := region (outPtr + BitVec.ofNat 64 done) todo.toNat)
              (Q := array64 ctxPtr st1 ⋆ FrameRd) (by dsimp only [FrameRd]; fperm hmp) hdp
            rw [sep_iff] at hbase
            obtain ⟨_, _, _, _, ⟨⟨bs0, hbs0L, rfl⟩, hd_reg⟩, ⟨hrest, hd_rest⟩⟩ := hbase
            have hd_st : ∀ ms, array64 ctxPtr st1 ms → ms.inter ro.mem = ∅ := by
              intro ms hms
              have hrest' := sep_inter_empty_split hrest hd_rest
              rw [sep_iff] at hrest'
              obtain ⟨ms0, _, _, _, ⟨hms0, hd0'⟩, _⟩ := hrest'
              obtain ⟨bs1, hbs1L, rfl⟩ := array64_to_region (by rw [hst1L]; decide) hms
              obtain ⟨bs2, hbs2L, rfl⟩ := array64_to_region (by rw [hst1L]; decide) hms0
              exact At_inter_empty_of_len hd0' (by omega)
            have hd_new := At_inter_empty_of_len hd_reg
              (by rw [keccakReadBytes_length st1 off1 todo.toNat, hbs0L])
            have ha' : ((fun ms => array64 ctxPtr st1 ms ∧ ms.inter ro.mem = ∅) ⋆
                (Eq ((keccakReadBytes st1 off1 todo.toNat).At (outPtr + BitVec.ofNat 64 done)) ⋆
                  (fun mf => FrameRd mf ∧ mf.inter ro.mem = ∅))) m1 :=
              sep_mono (fun ms hms => ⟨hms, hd_st ms hms⟩) (by fperm hm1)
            have h2' : (Eq ((keccakReadBytes st1 off1 todo.toNat).At
                (outPtr + BitVec.ofNat 64 done)) ⋆
              ((fun ms => array64 ctxPtr st1 ms ∧ ms.inter ro.mem = ∅) ⋆
                (fun mf => FrameRd mf ∧ mf.inter ro.mem = ∅))) m1 := by fperm ha'
            have hb' : (Eq ((keccakReadBytes st1 off1 todo.toNat).At
                (outPtr + BitVec.ofNat 64 done)) ⋆
              (fun mb => (array64 ctxPtr st1 ⋆ FrameRd) mb ∧ mb.inter ro.mem = ∅)) m1 := by
              rw [sep_iff] at h2' ⊢
              obtain ⟨mA, mB, rfl, hdj, hA, hB⟩ := h2'
              exact ⟨mA, mB, rfl, hdj, hA, sep_inter_empty_join hB⟩
            exact (sep_inter_empty_join (sep_mono (fun _ h => ⟨h, h ▸ hd_new⟩) hb')).2
          have hm1' : (Eq ((keccakReadBytes st1 off1 todo.toNat).At
              (outPtr + BitVec.ofNat 64 done)) ⋆ array64 ctxPtr st1 ⋆ FrameRd) m1 := by
            have h2 := sep_mono (fun _ (h : FrameRd _ ∧ _) => h.1) (by fperm hm1)
            fperm h2
          dsimp only [FrameRd] at hm1'
          repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val,
            lift2, i64])
          refine wpRoInd_load_1 (load_cell64_ro ro (by fperm hm1')) ?_
          repeat (refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val,
            lift2, i64])
          obtain ⟨hsSq, hm2, hd2⟩ := store_cell64_inter (a := ctxPtr + 232#64) hd1
            (v := BitVec.ofNat 64 off1 + todo) (by fperm hm1')
          refine wpRoInd_store_1 hsSq ?_
          dsimp only [wpRoInd, vals, Arg.val]
          have hchunk := keccakSqueeze_chunk hcfg acc curSq todo.toNat htodoPos
            (by
              have hle : off1 + todo.toNat ≤ rate := by dsimp only [rem] at htodoLeRem; omega
              simpa only [off1, sqOff0, rate] using hle)
          have hprevLen : ((keccakSqueezeStream cfg acc curSq).drop squeezed).length = done := by
            rw [List.length_drop, keccakSqueezeStream_len cfg acc curSq hcfg]; omega
          have hmerge : (Eq (((keccakSqueezeStream cfg acc (curSq + todo.toNat)).drop squeezed).At
              outPtr) ⋆
              region (outPtr + BitVec.ofNat 64 done + todo) (remLen.toNat - todo.toNat) ⋆
              array64 ctxPtr st1 ⋆ cell (t := i32) (ctxPtr + 200#64) cCfg ⋆
              cell (t := i32) (ctxPtr + 204#64) 1#32 ⋆ cell64 (ctxPtr + 208#64) cReq ⋆
              cell64 (ctxPtr + 216#64) cRate ⋆ cell64 (ctxPtr + 224#64) cAbs ⋆
              cell64 (ctxPtr + 232#64) (BitVec.ofNat 64 off1 + todo) ⋆ R)
              (storeMem m1 i64 (ctxPtr + 232#64) (BitVec.ofNat 64 off1 + todo)) := by
            have hcat : ((keccakSqueezeStream cfg acc (curSq + todo.toNat)).drop squeezed) =
                ((keccakSqueezeStream cfg acc curSq).drop squeezed) ++
                  keccakReadBytes st1 off1 todo.toNat := by
              have h1 : (keccakSqueezeStream cfg acc (curSq + todo.toNat)).drop squeezed =
                  ((keccakSqueezeStream cfg acc curSq) ++
                    keccakReadBytes st1 off1 todo.toNat).drop squeezed := by
                rw [← hchunk]
              rw [h1, List.drop_append_of_le_length
                (by rw [keccakSqueezeStream_len cfg acc curSq hcfg]; omega)]
            rw [hcat]
            have hat := Mem.At_append_sep
              ((keccakSqueezeStream cfg acc curSq).drop squeezed)
              (keccakReadBytes st1 off1 todo.toNat) outPtr
              (by rw [hprevLen, keccakReadBytes_length]; omega)
            rw [hprevLen] at hat
            have hm2p : ((Eq (((keccakSqueezeStream cfg acc curSq).drop squeezed).At outPtr) ⋆
                Eq ((keccakReadBytes st1 off1 todo.toNat).At (outPtr + BitVec.ofNat 64 done))) ⋆
                (region (outPtr + BitVec.ofNat 64 done + todo) (remLen.toNat - todo.toNat) ⋆
                array64 ctxPtr st1 ⋆ cell (t := i32) (ctxPtr + 200#64) cCfg ⋆
                cell (t := i32) (ctxPtr + 204#64) 1#32 ⋆ cell64 (ctxPtr + 208#64) cReq ⋆
                cell64 (ctxPtr + 216#64) cRate ⋆ cell64 (ctxPtr + 224#64) cAbs ⋆
                cell64 (ctxPtr + 232#64) (BitVec.ofNat 64 off1 + todo) ⋆ R))
                (storeMem m1 i64 (ctxPtr + 232#64) (BitVec.ofNat 64 off1 + todo)) := by fperm hm2
            rw [← hat] at hm2p; fperm hm2p
          have hadv := keccakSqueeze_advance rate curSq todo.toNat hrPos htodoPos
            (by
              have hle : off1 + todo.toNat ≤ rate := by dsimp only [rem] at htodoLeRem; omega
              simpa only [off1, sqOff0] using hle)
          have hnewSqOff : BitVec.ofNat 64 off1 + todo =
              BitVec.ofNat 64 (keccakSqueezeOff rate (squeezed + (done + todo.toNat))) := by
            rw [← Nat.add_assoc, hadv.1]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, hoff1ToNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : off1 + todo.toNat < 2 ^ 64)]
          have hnewSt : st1 = keccakIterF1600
              (keccakSqueezePerms rate (squeezed + (done + todo.toNat)))
              (keccakFinalizeState cfg acc) := by
            rw [← Nat.add_assoc, hadv.2]
            dsimp only [st1, sqOff0]; split
            · rw [keccakIterF1600_succ_right]
            · rfl
          have hout1 : outPtr + BitVec.ofNat 64 done + todo =
              outPtr + BitVec.ofNat 64 (done + todo.toNat) := by
            rw [BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : done < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : done + todo.toNat < 2 ^ 64)]
          have hsub : (remLen - todo).toNat = outLen.toNat - (done + todo.toNat) := by
            rw [BitVec.toNat_sub]
            have h1 : 2 ^ 64 - todo.toNat + remLen.toNat =
                2 ^ 64 + (outLen.toNat - (done + todo.toNat)) := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          refine ihW (outPtr + BitVec.ofNat 64 done + todo, remLen - todo, ()) _
            (by dsimp only; rw [hsub]; omega) ⟨done + todo.toNat, by omega, hsub, hout1, ?_, hd2⟩
          have hsub2 : (remLen - todo).toNat = remLen.toNat - todo.toNat := by omega
          rw [hsub2]
          dsimp only [BsslKeccakSqueezeCtxMem, BsslKeccakCtxRawMem]
          rw [← hnewSt, ← hnewSqOff, show squeezed + (done + todo.toNat) = curSq + todo.toNat
            by omega]
          dsimp only [cCfg, cReq, cRate, cAbs] at hmerge
          fperm hmerge
    · have h0 : remLen.toNat = 0 := by
        dsimp only [Arg.val] at hzero
        have h := bv_ult_false_le hzero; simp at h; omega
      have hdoneEq : done = outLen.toNat := by omega
      rw [h0, region_zero, hdoneEq] at hml
      dsimp only [wpRoInd, vals, Arg.val]
      exact hQ0 ml (by fperm hml) hdl

/-- WP soundness proof for `bssl_keccak_squeeze` against `bsslKeccakSqueezeSpec`. -/
public theorem bssl_keccak_squeeze_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFin : Γ.Has "keccak_finalize" (keccakFinalizeSpec ro))
    (hF1600 : Γ.Has "bssl_keccak_f1600" (bsslKeccakF1600Spec ro))
    (hRead : Γ.Has "keccak_read_bytes" keccakReadBytesSpec) :
    ∀ xs m Q X, bsslKeccakSqueezeSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_keccak_squeeze_body xs m Q X := by
  rintro ⟨ctxPtr, outPtr, outLen, ⟨⟩⟩ m Q X hpre
  unfold Func.wpRoInd bssl_keccak_squeeze_body
  dsimp only
  rcases hpre with
    ⟨cfg, acc, R, hcfg, hro, hd0, hreqOk, hm0, hQ0⟩ |
    ⟨cfg, acc, squeezed, R, hcfg, hreq0, hro, hd0, hm0, hQ0⟩
  · let InvReq : Tup Val [] → Mem 64 → Prop := fun () mr => mr = m
    refine wpRoInd_group1 (ts := []) InvReq (fun Jr hJr => ?_) (fun _ xs mr hIr => ?_)
    · dsimp only [BsslKeccakAbsorbCtxMem, BsslKeccakCtxRawMem] at hm0
      refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
      refine wpRoInd_load_1 (load_cell64_ro ro (by fperm hm0)) ?_
      refine wpRoInd_let_1 ?_
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
      refine wpRoInd_jnz_1 (fun hne0 => ?_) (fun _ => by
        dsimp only [wpRoInd, vals, Arg.val]; exact hJr () m rfl)
      have hreqNe : keccakReqOutLen cfg ≠ 0 := by
        dsimp only [Arg.val] at hne0
        intro h0; exact of_decide_eq_true hne0 (by simp [h0])
      have houtEq : outLen.toNat = keccakReqOutLen cfg :=
        hreqOk.resolve_left hreqNe
      refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
      refine wpRoInd_load_1 (load_cell_ro ro (t := i32) (by decide) (by fperm hm0)) ?_
      refine wpRoInd_let_1 ?_
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i32]
      refine wpRoInd_jnz_1 (fun ht => by dsimp only [Arg.val] at ht; cases ht) (fun _ => ?_)
      refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
      refine wpRoInd_load_1 (load_cell64_ro ro (by fperm hm0)) ?_
      refine wpRoInd_let_1 ?_
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
      have houtBv : outLen = BitVec.ofNat 64 (keccakReqOutLen cfg) := by
        apply BitVec.eq_of_toNat_eq
        rw [houtEq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by
            have := (keccakConfigValid_props hcfg).2.2.2; omega : keccakReqOutLen cfg < 2 ^ 64)]
      refine wpRoInd_jnz_1 (fun ht => by
        dsimp only [Arg.val] at ht; rw [houtBv] at ht; simp at ht) (fun _ => by
        dsimp only [wpRoInd, vals, Arg.val]; exact hJr () m rfl)
    · rcases xs with ⟨⟩; dsimp only [InvReq] at hIr; subst hIr
      let InvFin : Tup Val [] → Mem 64 → Prop := fun () mf =>
        (region outPtr outLen.toNat ⋆ BsslKeccakSqueezeCtxMem cfg acc 0 ctxPtr ⋆ R) mf ∧
        mf.inter ro.mem = ∅
      refine wpRoInd_group1 (ts := []) InvFin (fun Jf hJf => ?_)
        (fun _ xs mf hIf => by
          rcases xs with ⟨⟩; rcases hIf with ⟨hmf, hdf⟩
          exact keccak_squeeze_loop_wp ro Γ Ψ hF1600 hRead cfg acc 0 R hcfg hro (by
            intro m' hm' hd'; simp only [Nat.zero_add, List.drop_zero] at hm'
            exact hQ0 m' hm' hd') hmf hdf)
      dsimp only [BsslKeccakAbsorbCtxMem, BsslKeccakCtxRawMem] at hm0
      refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
      refine wpRoInd_load_1 (load_cell_ro ro (t := i32) (by decide) (by fperm hm0)) ?_
      refine wpRoInd_let_1 ?_
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i32]
      refine wpRoInd_jnz_1 (fun _ => ?_) (fun hf => by dsimp only [Arg.val] at hf; cases hf)
      refine wpRoInd_call_m hFin ⟨cfg, acc, region outPtr outLen.toNat ⋆ R, hcfg, hro, hd0,
        by dsimp only [BsslKeccakAbsorbCtxMem, BsslKeccakCtxRawMem];
           fperm hm0, fun m1 hm1 hd1 => ?_⟩
      dsimp only [Arg.val, BsslKeccakCtxRawMem] at hm1
      refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
      obtain ⟨hsP, hm2, hd2⟩ := store_cell32_inter (a := ctxPtr + 204#64) hd1
        (v := (1 : BitVec 32)) (by fperm hm1)
      refine wpRoInd_store_1 hsP ?_
      dsimp only [wpRoInd, vals, Arg.val]
      refine hJf () _ ⟨?_, hd2⟩
      dsimp only [BsslKeccakSqueezeCtxMem, BsslKeccakCtxRawMem, keccakSqueezePerms,
        keccakSqueezeOff, keccakIterF1600]
      simp only [beq_self_eq_true, ↓reduceIte, keccakIterF1600]
      fperm hm2
  · let InvReq : Tup Val [] → Mem 64 → Prop := fun () mr => mr = m
    refine wpRoInd_group1 (ts := []) InvReq (fun Jr hJr => ?_) (fun _ xs mr hIr => ?_)
    · dsimp only [BsslKeccakSqueezeCtxMem, BsslKeccakCtxRawMem] at hm0
      refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
      refine wpRoInd_load_1 (load_cell64_ro ro (by fperm hm0)) ?_
      refine wpRoInd_let_1 ?_
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
      refine wpRoInd_jnz_1 (fun ht => by
        dsimp only [Arg.val] at ht; rw [hreq0] at ht; simp at ht) (fun _ => by
        dsimp only [wpRoInd, vals, Arg.val]; exact hJr () m rfl)
    · rcases xs with ⟨⟩; dsimp only [InvReq] at hIr; subst hIr
      let InvFin : Tup Val [] → Mem 64 → Prop := fun () mf =>
        (region outPtr outLen.toNat ⋆ BsslKeccakSqueezeCtxMem cfg acc squeezed ctxPtr ⋆ R) mf ∧
        mf.inter ro.mem = ∅
      refine wpRoInd_group1 (ts := []) InvFin (fun Jf hJf => ?_)
        (fun _ xs mf hIf => by
          rcases xs with ⟨⟩; rcases hIf with ⟨hmf, hdf⟩
          exact keccak_squeeze_loop_wp ro Γ Ψ hF1600 hRead cfg acc squeezed R hcfg hro hQ0
            hmf hdf)
      dsimp only [BsslKeccakSqueezeCtxMem, BsslKeccakCtxRawMem] at hm0
      refine wpRoInd_let_1 ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
      refine wpRoInd_load_1 (load_cell_ro ro (t := i32) (by decide) (by fperm hm0)) ?_
      refine wpRoInd_let_1 ?_
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i32]
      refine wpRoInd_jnz_1 (fun ht => by dsimp only [Arg.val] at ht; cases ht) (fun _ => by
        dsimp only [wpRoInd, vals, Arg.val]; exact hJf () mr ⟨hm0, hd0⟩)

#assert_std3 bssl_keccak_squeeze_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
