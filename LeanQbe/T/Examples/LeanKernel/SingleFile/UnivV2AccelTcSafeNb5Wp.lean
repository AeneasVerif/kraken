/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 NativeBin 4-Arg & 5-Arg Helper WPs (`SingleFile/UnivV2AccelTcSafeNb5Wp`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) FrameCalc `Func.wpRoInd` proofs for
the first `6` of the `10` V2 NativeBin callback & 5-arg helper functions in `lkSfV2NbCbSrc_fns`
(`lk_sf_v2_nb_verify_exp_ty`, `lk_sf_v2_nb_check_proof`, `lk_sf_v2_nb_cb_gates`,
`lk_sf_v2_native_bin_cb`, `lk_sf_v2_is_ba_mk_name`, `lk_sf_v2_nb5_table_find`; remaining `4` in
`UnivV2AccelTcSafeNb5Wp2.lean`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeNb5Wp

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.Spec Env.AddDeclProofs
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Kernel KernelV2 Wp2 NativeBinCb NativeBinWpCore NativeBinWp
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcSafeNb5Wp leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem nb5wp_callInd_exec {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {f : Arg Val i64} {as bs : List Ty} {xs : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {P : Post bs}
    (h : Ψ f.val as bs (vals xs) m P (fun _ _ _ _ => False))
    (hk : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (Expr.callInd f xs k) m :=
  ⟨P, fun _ _ _ _ => False, h, hk, fun _ _ _ _ hf => False.elim hf⟩

private theorem nb5wp_bv64_mul_eq (i : BitVec 64) (c : Nat) (hc : c < 2 ^ 64)
    (hfit : i.toNat * c < 2 ^ 64) :
    i * BitVec.ofNat 64 c = BitVec.ofNat 64 (i.toNat * c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hfit]

private theorem nb5wp_roLoad_cell64 {roMem m : Mem 64} {p v : BitVec 64} {R : Mem 64 → Prop}
    (h : (cell64 p v ⋆ R) (roLoadMem roMem m)) :
    loadVal (roLoadMem roMem m) i64 p = some v :=
  loadVal_cell64 h

private theorem nb5wp_bv_toInt_take {w : Nat} (v : BitVec w) :
    v.toInt.take w = (v.toNat : Int) := by
  dsimp only [Int.take]
  have hlt : (v.toNat : Int) < (2 : Int) ^ w := by exact_mod_cast v.isLt
  have hnn : (0 : Int) ≤ (v.toNat : Int) := Int.natCast_nonneg _
  rw [BitVec.toInt]
  split
  · exact Int.emod_eq_of_lt hnn hlt
  · have h2 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
    rw [h2, Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
    exact Int.emod_eq_of_lt hnn hlt

private theorem nb5wp_eq_singleton_at_eq_cell8 (p : BitVec 64) (b : UInt8) :
    Eq ([b].At p) = cell (t := i8) p b.toBitVec := by
  have hb : Int.toBytes 1 b.toBitVec.toInt = [b] := by
    rw [← Int.toBytes_emod 1 b.toBitVec.toInt, show 8 * 1 = 8 from rfl,
      nb5wp_bv_toInt_take b.toBitVec]
    simp only [Int.toBytes, Int.take]
    have hmod : (b.toBitVec.toNat : Int) % (2 : Int) ^ 8 = (b.toBitVec.toNat : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast b.toBitVec.isLt)
    rw [hmod]
    change [UInt8.ofNat b.toNat] = [b]
    rw [UInt8.ofNat_toNat]
  funext m0; apply propext
  change (([b].At p) = m0) ↔
    (((Int.toBytes (i8.bytes) ((toBits i8 b.toBitVec).setWidth (8 * i8.bytes)).toInt).At p) = m0)
  have hb' :
      Int.toBytes (i8.bytes) ((toBits i8 b.toBitVec).setWidth (8 * i8.bytes)).toInt = [b] := hb
  rw [hb']

private theorem nb5wp_roLoad_bytes_at {roMem m : Mem 64} {p : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {i : Nat} (hi : i < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (h : (bytes p bs ⋆ R) (roLoadMem roMem m)) :
    loadVal (roLoadMem roMem m) i8 (p + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec := by
  have h1 : (bytes p bs ⋆ R) (roLoadMem roMem m) := h
  dsimp only [bytes] at h1
  have hsp : Eq (bs.At p) =
      (Eq ((bs.take i).At p) ⋆ Eq ((bs.drop i).At (p + BitVec.ofNat 64 i))) := by
    have h0 := eq_append_At p (bs.take i) (bs.drop i) (by simp; omega)
    rw [List.take_append_drop, List.length_take_of_le (by omega)] at h0
    exact h0
  have hdrop : bs.drop i = (bs[i]'hi) :: bs.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hsp2 : Eq ((bs.drop i).At (p + BitVec.ofNat 64 i)) =
      (cell (t := i8) (p + BitVec.ofNat 64 i) (bs[i]'hi).toBitVec ⋆
       Eq ((bs.drop (i + 1)).At (p + BitVec.ofNat 64 i + 1#64))) := by
    rw [hdrop]
    have h0 := eq_append_At (p + BitVec.ofNat 64 i) [bs[i]'hi] (bs.drop (i + 1)) (by simp; omega)
    simp only [List.singleton_append, List.length_singleton] at h0
    rw [h0, nb5wp_eq_singleton_at_eq_cell8]
  rw [hsp, hsp2] at h1
  have hcell : (cell (t := i8) (p + BitVec.ofNat 64 i) (bs[i]'hi).toBitVec ⋆
      (Eq ((bs.take i).At p) ⋆ Eq ((bs.drop (i + 1)).At (p + BitVec.ofNat 64 i + 1#64)) ⋆ R))
        (roLoadMem roMem m) := by
    generalize roLoadMem roMem m = mm at h1 ⊢; framecalc using h1
  exact loadVal_cell (by decide) hcell

private theorem nb5wp_roLoad_byte {roMem m : Mem 64} {p : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {i : Nat} {b : UInt8} (hi : i < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hb : bs[i]'hi = b) (h : (bytes p bs ⋆ R) (roLoadMem roMem m)) :
    loadVal (roLoadMem roMem m) i8 (p + BitVec.ofNat 64 i) = some b.toBitVec := by
  rw [← hb]; exact nb5wp_roLoad_bytes_at hi hfit h

private theorem nb5wp_u8_zext32_ne {b c : UInt8} (h : b ≠ c) :
    b.toBitVec.setWidth 32 ≠ c.toBitVec.setWidth 32 := by
  intro heq; apply h; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat heq
  have hb : b.toBitVec.toNat < 2 ^ 32 := Nat.lt_trans b.toBitVec.isLt (by decide)
  have hc : c.toBitVec.toNat < 2 ^ 32 := Nat.lt_trans c.toBitVec.isLt (by decide)
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] at h1
  exact h1

private theorem nb5wp_step_byte_load {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {m : Mem 64} {base : BitVec 64} {idx : Nat}
    {bs : List UInt8} {R : Mem 64 → Prop} {b expected : UInt8}
    {k : Expr Val Cont [i32]}
    (hi : idx < bs.length) (hfit : bs.length ≤ 2 ^ 64) (hb : bs[idx]'hi = b)
    (hmem : (bytes base bs ⋆ R) (roLoadMem ro.mem m))
    (hNe : b ≠ expected → Q (0#32, ()) m)
    (hEq : b = expected → wpRoInd ro Γ Ψ Q X k m) :
    wpRoInd ro Γ Ψ Q X
      (Expr.load i8 (Arg.var (base + BitVec.ofNat 64 idx)) fun ld =>
        Expr.let_ (Op.mk (OpCode.zext 8 32) (Arg.var ld, ())) fun p1 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 .bool rfl)
              (Arg.var p1.fst, Arg.imm (expected.toBitVec.setWidth 32), ())) fun p2 =>
            Expr.jnz (Arg.var p2.fst) (Expr.ret (Arg.imm 0#32, ())) k) m := by
  refine FC.Head.head_wpRoInd_load rfl (nb5wp_roLoad_byte hi hfit hb hmem) ?_
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits]
  by_cases hbe : b = expected
  · subst hbe
    have hff : decide (b.toBitVec.setWidth 32 ≠ b.toBitVec.setWidth 32) = false :=
      decide_eq_false (fun h => h rfl)
    exact FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := false) hff
      (fun h => nomatch h) (fun _ => hEq rfl)
  · have htt : decide (b.toBitVec.setWidth 32 ≠ expected.toBitVec.setWidth 32) = true :=
      decide_eq_true (nb5wp_u8_zext32_ne hbe)
    exact FC.Head.head_wpRoInd_jnz (c := Arg.var _) (vc := true) htt
      (fun _ => hNe hbe) (fun h => nomatch h)

private theorem nb5wp_step_byte_add {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {m : Mem 64} {base : BitVec 64} {idx : Nat}
    {bs : List UInt8} {R : Mem 64 → Prop} {b expected : UInt8}
    {k : Expr Val Cont [i32]}
    (hi : idx < bs.length) (hfit : bs.length ≤ 2 ^ 64) (hb : bs[idx]'hi = b)
    (hmem : (bytes base bs ⋆ R) (roLoadMem ro.mem m))
    (hNe : b ≠ expected → Q (0#32, ()) m)
    (hEq : b = expected → wpRoInd ro Γ Ψ Q X k m) :
    wpRoInd ro Γ Ψ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var base, Arg.imm (BitVec.ofNat 64 idx), ()))
        fun p =>
        Expr.load i8 (Arg.var p.fst) fun ld =>
          Expr.let_ (Op.mk (OpCode.zext 8 32) (Arg.var ld, ())) fun p1 =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 .bool rfl)
                (Arg.var p1.fst, Arg.imm (expected.toBitVec.setWidth 32), ())) fun p2 =>
              Expr.jnz (Arg.var p2.fst) (Expr.ret (Arg.imm 0#32, ())) k) m := by
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
  exact nb5wp_step_byte_load hi hfit hb hmem hNe hEq

private theorem nb5wp_sfPropOom_mono {wctx : BitVec 64} {err : BitVec 32} {m : Mem 64}
    {K1 K2 : Mem 64 → Prop} (h : sfPropOomToWctx wctx err m K1)
    (hi : ∀ m', K1 m' → K2 m') : sfPropOomToWctx wctx err m K2 := by
  dsimp only [sfPropOomToWctx] at h ⊢
  by_cases ho : err = 15#32
  · rw [ite_eq_left ho] at h ⊢; rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => hi m' (hk m' hm')⟩
  · rw [ite_eq_right ho] at h ⊢; exact hi m h

private theorem nb5wp_isScalar_mono : SpecMono lkIsScalarSpec :=
  fun _ _ _ _ _ _ h himp => himp _ _ h

private theorem nb5wp_listNil_mono : SpecMono lkSfListNilSpec :=
  fun _ _ _ _ _ _ h himp => himp _ _ h

private theorem nb5wp_add_1_toNat {i lim : BitVec 64} (hlt : i.toNat < lim.toNat) :
    (i + 1#64).toNat = i.toNat + 1 := by
  have hlt64 : i.toNat + 1 < 2 ^ 64 := by have := lim.isLt; omega
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt64]

/-! ## 1. `lk_sf_v2_nb_verify_exp_ty` (Shared `(64, 128)` Pass-1 Plain Proof Verifier) -/

public section

/-- Complete all-branch CPS contract for `lk_sf_v2_nb_verify_exp_ty(rt, wctx, nctx, exp_ty)` with
explicit `(64, 128)` Pass-1 Plain TC budgets and RAII zero-leak `lk_dec(rt, exp_ty)` on every
exit path. -/
@[expose] def lkSfV2NbVerifyExpTySpec
    (S_fp : Spec [i64, i64, i64, i64, i64] [i32]) (S_sync : Spec [i64, i64] [])
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []) (S_tcDest : Spec [i64] [])
    (S_chk : Spec [i64, i64, i64] [i64]) (S_deq : Spec [i64, i64, i64] [i32])
    (S_dec : Spec [i64, i64] [i32]) : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, wctx, nctx, expTy, ()) m Q _ =>
    ∃ (env tcSt trBuf proofE : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 wctx env ⋆ cell64 nctx tcSt ⋆ cell64 (nctx + 40#64) trBuf ⋆
       cell64 (trBuf + 48#64) proofE ⋆ R0) m ∧
      lkCps S_fp (rt, 0#64, env, proofE, expTy, ()) (fun (fp, ()) m1 =>
        if fp ≠ 0#32 then
          lkCps S_dec (rt, expTy, ()) (fun _ m2 => Q (1#32, ()) m2) m1
        else lkCps S_sync (tcSt, env, ()) (fun () m2 =>
          lkCps S_mal (rt, 120#64, ()) (fun (tcRaw, ()) m3 =>
            if tcRaw = 0#64 then
              sfPropOomToWctx wctx 15#32 m3 fun m4 =>
                lkCps S_dec (rt, expTy, ()) (fun _ m5 => Q (0#32, ()) m5) m4
            else lkCps S_tcInit (tcRaw, tcSt, 1#32, 64#64, 128#64, 0#64, ()) (fun () m4 =>
              ∃ (proofE4 : BitVec 64) (Rp4 : Mem 64 → Prop),
                (cell64 (trBuf + 48#64) proofE4 ⋆ Rp4) m4 ∧
              lkCps S_chk (tcRaw, proofE4, 1#64, ()) (fun (infTy, ()) m5 =>
                ∃ (chkErr : BitVec 32) (Rc5 : Mem 64 → Prop),
                  (cell (t := i32) (tcRaw + 72#64) chkErr ⋆ Rc5) m5 ∧
                  if infTy = 0#64 ∨ chkErr ≠ 0#32 then
                    let kFail (m5b : Mem 64) : Prop :=
                      lkCps S_tcDest (tcRaw, ()) (fun () m6 =>
                      lkCps S_free (rt, tcRaw, ()) (fun () m7 =>
                        sfPropOomToWctx wctx chkErr m7 fun m8 =>
                          lkCps S_dec (rt, expTy, ()) (fun _ m9 => Q (0#32, ()) m9) m8) m6) m5b
                    if infTy ≠ 0#64 then
                      lkCps S_dec (rt, infTy, ()) (fun _ m5b => kFail m5b) m5
                    else kFail m5
                  else lkCps S_deq (tcRaw, infTy, expTy, ()) (fun (deq, ()) m6 =>
                    ∃ (deqErr : BitVec 32) (Rd6 : Mem 64 → Prop),
                      (cell (t := i32) (tcRaw + 72#64) deqErr ⋆ Rd6) m6 ∧
                    lkCps S_dec (rt, infTy, ()) (fun _ m7 =>
                    lkCps S_tcDest (tcRaw, ()) (fun () m8 =>
                    lkCps S_free (rt, tcRaw, ()) (fun () m9 =>
                      if deq ≠ 1#32 ∨ deqErr ≠ 0#32 then
                        sfPropOomToWctx wctx deqErr m9 fun m10 =>
                          lkCps S_dec (rt, expTy, ()) (fun _ m11 => Q (0#32, ()) m11) m10
                      else lkCps S_dec (rt, expTy, ()) (fun _ m10 => Q (1#32, ()) m10) m9)
                      m8) m7) m6) m5) m4) m3) m2) m1) m

theorem lkSfV2NbVerifyExpTySpec_mono
    {S_fp : Spec [i64, i64, i64, i64, i64] [i32]} {S_sync : Spec [i64, i64] []}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []} {S_tcDest : Spec [i64] []}
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    {S_dec : Spec [i64, i64] [i32]}
    (hFpM : SpecMono S_fp) (hSyM : SpecMono S_sync) (hMaM : SpecMono S_mal)
    (hFrM : SpecMono S_free) (hTiM : SpecMono S_tcInit) (hTdM : SpecMono S_tcDest)
    (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq) (hDeM : SpecMono S_dec) :
    SpecMono (lkSfV2NbVerifyExpTySpec S_fp S_sync S_mal S_free S_tcInit S_tcDest
      S_chk S_deq S_dec) := by
  rintro ⟨rt, wctx, nctx, expTy, ⟨⟩⟩ m Q1 Q2 _ _ ⟨env, tcSt, trBuf, proofE, R0, hm0, hFp⟩ hi
  refine ⟨env, tcSt, trBuf, proofE, R0, hm0, lkCps_mono hFpM hFp fun ⟨fp, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢
  by_cases hfp : fp ≠ 0#32
  · rw [ite_eq_left hfp] at h1 ⊢; exact lkCps_mono hDeM h1 fun _ _ hq => hi _ _ hq
  · rw [ite_eq_right hfp] at h1 ⊢
    refine lkCps_mono hSyM h1 fun () m2 h2 => lkCps_mono hMaM h2 fun ⟨tcRaw, ⟨⟩⟩ m3 h3 => ?_
    dsimp only at h3 ⊢
    by_cases htc : tcRaw = 0#64
    · rw [ite_eq_left htc] at h3 ⊢
      exact nb5wp_sfPropOom_mono h3 fun _ h4 => lkCps_mono hDeM h4 fun _ _ hq => hi _ _ hq
    · rw [ite_eq_right htc] at h3 ⊢
      refine lkCps_mono hTiM h3 fun () m4 ⟨p4, Rp4, hmp4, hchk⟩ =>
        ⟨p4, Rp4, hmp4, lkCps_mono hCkM hchk fun ⟨infTy, ⟨⟩⟩ m5 ⟨ce, Rc5, hmc5, h5⟩ =>
          ⟨ce, Rc5, hmc5, ?_⟩⟩
      dsimp only at h5 ⊢
      by_cases hf : infTy = 0#64 ∨ ce ≠ 0#32
      · rw [ite_eq_left hf] at h5 ⊢
        have hkF : ∀ m5b,
            lkCps S_tcDest (tcRaw, ()) (fun () m6 =>
              lkCps S_free (rt, tcRaw, ()) (fun () m7 =>
                sfPropOomToWctx wctx ce m7 fun m8 =>
                  lkCps S_dec (rt, expTy, ()) (fun _ m9 => Q1 (0#32, ()) m9) m8) m6) m5b →
            lkCps S_tcDest (tcRaw, ()) (fun () m6 =>
              lkCps S_free (rt, tcRaw, ()) (fun () m7 =>
                sfPropOomToWctx wctx ce m7 fun m8 =>
                  lkCps S_dec (rt, expTy, ()) (fun _ m9 => Q2 (0#32, ()) m9) m8) m6) m5b :=
          fun _ h => lkCps_mono hTdM h fun () _ h6 => lkCps_mono hFrM h6 fun () _ h7 =>
            nb5wp_sfPropOom_mono h7 fun _ h8 => lkCps_mono hDeM h8 fun _ _ hq => hi _ _ hq
        by_cases hi0 : infTy ≠ 0#64
        · rw [ite_eq_left hi0] at h5 ⊢; exact lkCps_mono hDeM h5 fun _ _ hb => hkF _ hb
        · rw [ite_eq_right hi0] at h5 ⊢; exact hkF _ h5
      · rw [ite_eq_right hf] at h5 ⊢
        refine lkCps_mono hDqM h5 fun ⟨deq, ⟨⟩⟩ m6 ⟨de, Rd6, hmd6, h6⟩ =>
          ⟨de, Rd6, hmd6, lkCps_mono hDeM h6 fun _ m7 h7 =>
            lkCps_mono hTdM h7 fun () m8 h8 => lkCps_mono hFrM h8 fun () m9 h9 => ?_⟩
        by_cases hd : deq ≠ 1#32 ∨ de ≠ 0#32
        · rw [ite_eq_left hd] at h9 ⊢
          exact nb5wp_sfPropOom_mono h9 fun _ h10 => lkCps_mono hDeM h10 fun _ _ hq => hi _ _ hq
        · rw [ite_eq_right hd] at h9 ⊢
          exact lkCps_mono hDeM h9 fun _ _ hq => hi _ _ hq

theorem lk_sf_v2_nb_verify_exp_ty_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_fp : Spec [i64, i64, i64, i64, i64] [i32]} {S_sync : Spec [i64, i64] []}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []} {S_tcDest : Spec [i64] []}
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    {S_dec : Spec [i64, i64] [i32]}
    (hFpM : SpecMono S_fp) (hSyM : SpecMono S_sync) (hMaM : SpecMono S_mal)
    (hFrM : SpecMono S_free) (hTiM : SpecMono S_tcInit) (hTdM : SpecMono S_tcDest)
    (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq) (hDeM : SpecMono S_dec)
    (hFp : Γ.Has "lk_env_const_proof_fastpath" S_fp)
    (hSync : Γ.Has "lk_sf_v2_sync_ctx_env" S_sync)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hTcInit : Γ.Has "lk_tc_init" S_tcInit) (hTcDest : Γ.Has "lk_tc_destroy" S_tcDest)
    (hNil : Γ.Has "lk_list_nil" lkSfListNilSpec)
    (hChk : Γ.Has "lk_tc_check" S_chk) (hDeq : Γ.Has "lk_tc_is_def_eq" S_deq)
    (hDec : Γ.Has "lk_dec" S_dec) :
    ∀ xs m Q X, lkSfV2NbVerifyExpTySpec S_fp S_sync S_mal S_free S_tcInit S_tcDest
        S_chk S_deq S_dec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_nb_verify_exp_ty.body xs m Q X := by
  dsimp [lk_sf_v2_nb_verify_exp_ty]
  rintro ⟨rt, wctx, nctx, expTy, ⟨⟩⟩ m Q X ⟨env, tcSt, trBuf, proofE, R0, hm0, hFpCall⟩
  unfold Func.wpRoInd lk_sf_v2_nb_verify_exp_ty_body
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hFp hFpM hFpCall fun ⟨fp, ⟨⟩⟩ m1 h1 => ?_
  clear hm0 hFpCall; dsimp only at h1 ⊢
  by_cases hfp : fp ≠ 0#32
  · rw [ite_eq_left hfp] at h1; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM h1 fun _ _ hq => by sym => fsteps
  rw [ite_eq_right hfp] at h1
  have hfp0 : fp = 0#32 := Classical.not_not.mp hfp; subst hfp0
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hSync hSyM h1 fun () m2 h2 => ?_
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hMal hMaM h2 fun ⟨tcRaw, ⟨⟩⟩ m3 h3 => ?_
  dsimp only at h3 ⊢
  by_cases htc : tcRaw = 0#64
  · rw [ite_eq_left htc] at h3; subst htc
    dsimp only [sfPropOomToWctx] at h3; simp only [↓reduceIte] at h3
    rcases h3 with ⟨_, _, _, hdec⟩; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM (hdec _ (by framecalc)) fun _ _ hq => by sym => fsteps
  rw [ite_eq_right htc] at h3; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hTcInit hTiM h3 fun () m4 ⟨p4, Rp4, hmp4, hchk⟩ => ?_
  sym => fsteps; ftactic =>
  refine ⟨fun r m4' => r = (1#64, ()) ∧ m4' = m4, fun _ _ _ _ => False,
    hNil _ _ _ _ ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => False.elim h⟩
  rintro ⟨ln, ⟨⟩⟩ m4b ⟨hln, rfl⟩; injection hln with hln; subst hln
  refine wpRoInd_call_m hChk hCkM hchk fun ⟨infTy, ⟨⟩⟩ m5 ⟨ce, Rc5, hmc5, h5⟩ => ?_
  clear hmp4 hchk; dsimp only at h5 ⊢
  by_cases hf : infTy = 0#64 ∨ ce ≠ 0#32
  · rw [ite_eq_left hf] at h5
    by_cases hi0 : infTy = 0#64
    · subst hi0; rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)] at h5
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hTcDest hTdM h5 fun () m6 h6 => ?_
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hFree hFrM h6 fun () m7 h7 => ?_
      dsimp only [sfPropOomToWctx] at h7
      by_cases ho : ce = 15#32
      · rw [ite_eq_left ho] at h7; subst ho; rcases h7 with ⟨_, _, _, hk⟩
        sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec hDeM (hk _ (by framecalc)) fun _ _ hq => by sym => fsteps
      · rw [ite_eq_right ho] at h7; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec hDeM h7 fun _ _ hq => by sym => fsteps
    · have hce : ce ≠ 0#32 := hf.resolve_left hi0
      rw [ite_eq_left hi0] at h5; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM h5 fun _ m5b h5b => ?_
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hTcDest hTdM h5b fun () m6 h6 => ?_
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hFree hFrM h6 fun () m7 h7 => ?_
      dsimp only [sfPropOomToWctx] at h7
      by_cases ho : ce = 15#32
      · rw [ite_eq_left ho] at h7; subst ho; rcases h7 with ⟨_, _, _, hk⟩
        sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec hDeM (hk _ (by framecalc)) fun _ _ hq => by sym => fsteps
      · rw [ite_eq_right ho] at h7; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec hDeM h7 fun _ _ hq => by sym => fsteps
  rw [ite_eq_right hf] at h5
  have hi0 : infTy ≠ 0#64 := fun h => hf (Or.inl h)
  have hce0 : ce = 0#32 := Classical.not_not.mp (fun h => hf (Or.inr h)); subst hce0
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDeq hDqM h5 fun ⟨deq, ⟨⟩⟩ m6 ⟨de, Rd6, hmd6, h6⟩ => ?_
  clear hmc5 h5; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDec hDeM h6 fun _ m7 h7 => ?_
  clear hmd6 h6; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hTcDest hTdM h7 fun () m8 h8 => ?_
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hFree hFrM h8 fun () m9 h9 => ?_
  dsimp only at h9 ⊢
  by_cases hd : deq ≠ 1#32 ∨ de ≠ 0#32
  · rw [ite_eq_left hd] at h9; dsimp only [sfPropOomToWctx] at h9
    by_cases hd1 : deq ≠ 1#32
    · by_cases ho : de = 15#32
      · rw [ite_eq_left ho] at h9; subst ho; rcases h9 with ⟨_, _, _, hk⟩
        sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec hDeM (hk _ (by framecalc)) fun _ _ hq => by sym => fsteps
      · rw [ite_eq_right ho] at h9; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec hDeM h9 fun _ _ hq => by sym => fsteps
    · have hdeq1 : deq = 1#32 := Classical.not_not.mp hd1; subst hdeq1
      have hde : de ≠ 0#32 := hd.resolve_left (by decide)
      by_cases ho : de = 15#32
      · rw [ite_eq_left ho] at h9; subst ho; rcases h9 with ⟨_, _, _, hk⟩
        sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec hDeM (hk _ (by framecalc)) fun _ _ hq => by sym => fsteps
      · rw [ite_eq_right ho] at h9; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hDec hDeM h9 fun _ _ hq => by sym => fsteps
  · rw [ite_eq_right hd] at h9
    have hdeq1 : deq = 1#32 := Classical.not_not.mp (fun h => hd (Or.inl h)); subst hdeq1
    have hde0 : de = 0#32 := Classical.not_not.mp (fun h => hd (Or.inr h)); subst hde0
    sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM h9 fun _ _ hq => by sym => fsteps

/-! ## 2. `lk_sf_v2_nb_check_proof`, `lk_sf_v2_nb_cb_gates`, & `lk_sf_v2_native_bin_cb` -/

/-- Complete all-branch CPS contract for `lk_sf_v2_nb_check_proof(rt, wctx, nctx)`. -/
@[expose] def lkSfV2NbCheckProofSpec
    (S_mkExp : Spec [i64, i64, i64] [i64]) (S_ver : Spec [i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64] [i32] :=
  fun (rt, wctx, nctx, ()) m Q _ =>
    if rt = 0#64 ∨ wctx = 0#64 ∨ nctx = 0#64 then Q (0#32, ()) m
    else ∃ (env tcSt trBuf singH nEnt : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 wctx env ⋆ cell64 nctx tcSt ⋆ cell64 (nctx + 40#64) trBuf ⋆
       cell64 (nctx + 48#64) singH ⋆ cell64 (nctx + 32#64) nEnt ⋆ R0) m ∧
      if env = 0#64 ∨ tcSt = 0#64 ∨ trBuf = 0#64 ∨ singH = 0#64 ∨ nEnt = 0#64 ∨
          (1024#64 : BitVec 64).ult nEnt = true then Q (0#32, ()) m
      else ∃ (idx proofE : BitVec 64) (Rt : Mem 64 → Prop),
        (cell64 trBuf idx ⋆ cell64 (trBuf + 48#64) proofE ⋆ Rt) m ∧
        if idx.ult nEnt = false ∨ proofE = 0#64 ∨ isTaggedScalar proofE = true then Q (0#32, ()) m
        else lkCps S_mkExp (rt, nctx, trBuf, ()) (fun (expTy, ()) m1 =>
          if expTy = 0#64 then sfPropOomToWctx wctx 15#32 m1 fun m2 => Q (0#32, ()) m2
          else lkCps S_ver (rt, wctx, nctx, expTy, ()) Q m1) m

theorem lkSfV2NbCheckProofSpec_mono
    {S_mkExp : Spec [i64, i64, i64] [i64]} {S_ver : Spec [i64, i64, i64, i64] [i32]}
    (hMeM : SpecMono S_mkExp) (hVeM : SpecMono S_ver) :
    SpecMono (lkSfV2NbCheckProofSpec S_mkExp S_ver) := by
  rintro ⟨rt, wctx, nctx, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkSfV2NbCheckProofSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ nctx = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨env, tcSt, trBuf, singH, nEnt, R0, hm0, h1⟩
  refine ⟨env, tcSt, trBuf, singH, nEnt, R0, hm0, ?_⟩
  by_cases hb : env = 0#64 ∨ tcSt = 0#64 ∨ trBuf = 0#64 ∨ singH = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true
  · rw [ite_eq_left hb] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hb] at h1 ⊢; rcases h1 with ⟨idx, proofE, Rt, hmt, h2⟩
  refine ⟨idx, proofE, Rt, hmt, ?_⟩
  by_cases hp : idx.ult nEnt = false ∨ proofE = 0#64 ∨ isTaggedScalar proofE = true
  · rw [ite_eq_left hp] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right hp] at h2 ⊢
  refine lkCps_mono hMeM h2 fun ⟨expTy, ⟨⟩⟩ m1 h3 => ?_
  by_cases hex : expTy = 0#64
  · rw [ite_eq_left hex] at h3 ⊢; exact nb5wp_sfPropOom_mono h3 fun _ hq => hi _ _ hq
  · rw [ite_eq_right hex] at h3 ⊢; exact lkCps_mono hVeM h3 hi

theorem lk_sf_v2_nb_check_proof_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mkExp : Spec [i64, i64, i64] [i64]} {S_ver : Spec [i64, i64, i64, i64] [i32]}
    (hMeM : SpecMono S_mkExp) (hVeM : SpecMono S_ver)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hMkExp : Γ.Has "lk_sf_nb_mk_expected_type" S_mkExp)
    (hVer : Γ.Has "lk_sf_v2_nb_verify_exp_ty" S_ver) :
    ∀ xs m Q X, lkSfV2NbCheckProofSpec S_mkExp S_ver xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_nb_check_proof.body xs m Q X := by
  dsimp [lk_sf_v2_nb_check_proof]; rintro ⟨rt, wctx, nctx, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_nb_check_proof_body; dsimp only [lkSfV2NbCheckProofSpec] at h
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ nctx = 0#64
  · rw [ite_eq_left h0] at h
    by_cases hrt : rt = 0#64; · subst hrt; sym => fsteps
    by_cases hw : wctx = 0#64; · subst hw; sym => fsteps
    have hn : nctx = 0#64 := (h0.resolve_left hrt).resolve_left hw; subst hn; sym => fsteps
  rw [ite_eq_right h0] at h; rcases h with ⟨env, tcSt, trBuf, singH, nEnt, R0, hm0, h1⟩
  have hrt : rt ≠ 0#64 := fun h => h0 (Or.inl h)
  have hw : wctx ≠ 0#64 := fun h => h0 (Or.inr (Or.inl h))
  have hn : nctx ≠ 0#64 := fun h => h0 (Or.inr (Or.inr h))
  by_cases hb : env = 0#64 ∨ tcSt = 0#64 ∨ trBuf = 0#64 ∨ singH = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true
  · rw [ite_eq_left hb] at h1
    by_cases h1e : env = 0#64; · subst h1e; sym => fsteps
    by_cases h2e : tcSt = 0#64; · subst h2e; sym => fsteps
    by_cases h3e : trBuf = 0#64; · subst h3e; sym => fsteps
    by_cases h4e : singH = 0#64; · subst h4e; sym => fsteps
    by_cases h5e : nEnt = 0#64; · subst h5e; sym => fsteps
    have h6e : (1024#64 : BitVec 64).ult nEnt = true :=
      ((((hb.resolve_left h1e).resolve_left h2e).resolve_left h3e).resolve_left h4e).resolve_left
        h5e
    sym => fsteps
  rw [ite_eq_right hb] at h1; rcases h1 with ⟨idx, proofE, Rt, hmt, h2⟩
  have h1e : env ≠ 0#64 := fun h => hb (Or.inl h)
  have h2e : tcSt ≠ 0#64 := fun h => hb (Or.inr (Or.inl h))
  have h3e : trBuf ≠ 0#64 := fun h => hb (Or.inr (Or.inr (Or.inl h)))
  have h4e : singH ≠ 0#64 := fun h => hb (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have h5e : nEnt ≠ 0#64 := fun h => hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have h6e : (1024#64 : BitVec 64).ult nEnt = false :=
    Bool.eq_false_iff.mpr (fun h => hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  by_cases hidx : idx.ult nEnt = false
  · rw [ite_eq_left (Or.inl hidx)] at h2; sym => fsteps
  have hidxT : idx.ult nEnt = true := by cases h : idx.ult nEnt; exact absurd h hidx; rfl
  by_cases hp0 : proofE = 0#64
  · subst hp0; rw [ite_eq_left (Or.inr (Or.inl rfl))] at h2; sym => fsteps
  by_cases hsc : isTaggedScalar proofE = true
  · rw [ite_eq_left (Or.inr (Or.inr hsc))] at h2; sym => fsteps; ftactic =>
      refine ⟨fun r m' => r = (1#32, ()) ∧ m' = m, fun _ _ _ _ => False,
        hSc _ _ _ _ (by dsimp only [lkIsScalarSpec, vals, Arg.val]; rw [ite_eq_left hsc]
                        exact ⟨rfl, rfl⟩),
        ?_, fun _ _ _ _ h => False.elim h⟩
      rintro ⟨sv, ⟨⟩⟩ m' ⟨hsv, rfl⟩; injection hsv with hsv; subst hsv; sym => fsteps
  have hscF : isTaggedScalar proofE = false := Bool.eq_false_iff.mpr hsc
  rw [ite_eq_right (by rintro (h | h | h); exact hidx h; exact hp0 h; exact hsc h)] at h2
  sym => fsteps; ftactic =>
  refine ⟨fun r m' => r = (0#32, ()) ∧ m' = m, fun _ _ _ _ => False,
    hSc _ _ _ _ (by dsimp only [lkIsScalarSpec, vals, Arg.val]; rw [ite_eq_right hsc]
                    exact ⟨rfl, rfl⟩),
    ?_, fun _ _ _ _ h => False.elim h⟩
  rintro ⟨sv, ⟨⟩⟩ m' ⟨hsv, rfl⟩; injection hsv with hsv; subst hsv; clear hm0 hmt
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hMkExp hMeM h2 fun ⟨expTy, ⟨⟩⟩ m1 h3 => ?_
  dsimp only at h3 ⊢
  by_cases hex : expTy = 0#64
  · rw [ite_eq_left hex] at h3; subst hex
    dsimp only [sfPropOomToWctx] at h3; simp only [↓reduceIte] at h3
    rcases h3 with ⟨_, _, _, hk⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right hex] at h3; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hVer hVeM h3 fun _ _ hq => hq

theorem lk_sf_v2_nb_cb_gates_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_std3 : Spec [i64, i64, i64] [i32]} {S_pin : Spec [i64, i64, i64, i64] [i32]}
    {S_chkPrf : Spec [i64, i64, i64] [i32]} {S_runBin : Spec [i64, i64, i64] [i64]}
    (hStM : SpecMono S_std3) (hPnM : SpecMono S_pin)
    (hCpM : SpecMono S_chkPrf) (hRbM : SpecMono S_runBin)
    (hStd3 : Γ.Has "lk_sf_check_expr_std3" S_std3)
    (hPin : Γ.Has "lk_sf_verify_env_pinned" S_pin)
    (hChk : Γ.Has "lk_sf_v2_nb_check_proof" S_chkPrf)
    (hRun : Γ.Has "lk_sf_nb_run_bin" S_runBin) :
    ∀ xs m Q X, lkSfNbCbGatesSpec S_std3 S_pin S_chkPrf S_runBin xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_nb_cb_gates.body xs m Q X := by
  dsimp [lk_sf_v2_nb_cb_gates]
  rintro ⟨rt, wctx, nctx, ⟨⟩⟩ m Q X ⟨env, trBuf, proofE, R0, hm0, hStd⟩
  unfold Func.wpRoInd lk_sf_v2_nb_cb_gates_body
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hStd3 hStM hStd fun ⟨stdOk, ⟨⟩⟩ m1 h1 => ?_
  clear hm0; dsimp only at h1 ⊢
  by_cases hso : stdOk = 0#32; · rw [ite_eq_left hso] at h1; subst hso; sym => fsteps
  rw [ite_eq_right hso] at h1; rcases h1 with ⟨pins, numPins, R1, hm1, hPn⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hPin hPnM hPn fun ⟨pinOk, ⟨⟩⟩ m2 h2 => ?_
  clear hm1; dsimp only at h2 ⊢
  by_cases hpo : pinOk = 0#32; · rw [ite_eq_left hpo] at h2; subst hpo; sym => fsteps
  rw [ite_eq_right hpo] at h2; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hChk hCpM h2 fun ⟨prfOk, ⟨⟩⟩ m3 h3 => ?_
  dsimp only at h3 ⊢
  by_cases hco : prfOk = 0#32; · rw [ite_eq_left hco] at h3; subst hco; sym => fsteps
  rw [ite_eq_right hco] at h3; sym => fsteps; ftactic =>
  exact wpRoInd_call_m hRun hRbM h3 fun _ _ hq => hq

/-- Complete all-branch CPS contract for `lk_sf_v2_native_bin_cb(rt, wctx, e, cb_ctx)`. -/
@[expose] def lkSfV2NativeBinCbSpec
    (S_recog : Spec [i64, i64, i64, i64] [i32])
    (S_gates : Spec [i64, i64, i64] [i64]) : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, wctx, e, cbCtx, ()) m Q _ =>
    if rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64 then Q (0#64, ()) m
    else ∃ (env upEnv : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 wctx env ⋆ (if env = 0#64 then emp else cell64 (env + 48#64) upEnv) ⋆ R0) m ∧
      if env = 0#64 ∨ upEnv ≠ 0#64 then Q (0#64, ()) m
      else ∃ (tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv : BitVec 64)
          (Rm : Mem 64 → Prop),
        (lkSfNativeBinCtxMem cbCtx tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H
          mrd fl rsv ⋆ Rm) m ∧
        if tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
            (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64 ∨
            sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64 then
          Q (0#64, ()) m
        else lkCps S_recog (e, tbl, nEnt, trBuf, ()) (fun (ok, ()) m1 =>
          if ok = 0#32 then Q (0#64, ()) m1
          else ∃ (nEnt1 singH1 idx shVal : BitVec 64) (Rs1 : Mem 64 → Prop),
            (cell64 (cbCtx + 32#64) nEnt1 ⋆ cell64 (cbCtx + 48#64) singH1 ⋆ cell64 trBuf idx ⋆
             (if idx.ult nEnt1 = true then cell64 (singH1 + idx * 8#64) shVal else emp) ⋆
             Rs1) m1 ∧
            if idx.ult nEnt1 = false ∨ shVal = 0#64 then Q (0#64, ()) m1
            else lkCps S_gates (rt, wctx, cbCtx, ()) Q m1) m

theorem lkSfV2NativeBinCbSpec_mono
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_gates : Spec [i64, i64, i64] [i64]}
    (hReM : SpecMono S_recog) (hGaM : SpecMono S_gates) :
    SpecMono (lkSfV2NativeBinCbSpec S_recog S_gates) := by
  rintro ⟨rt, wctx, e, cbCtx, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkSfV2NativeBinCbSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨env, upEnv, R0, hm0, h1⟩
  refine ⟨env, upEnv, R0, hm0, ?_⟩
  by_cases he : env = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left he] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right he] at h1 ⊢
  rcases h1 with ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H, mrd, fl, rsv, Rm,
    hmM, h2⟩
  refine ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H, mrd, fl, rsv, Rm, hmM, ?_⟩
  by_cases hb : tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true ∨ trBuf = 0#64 ∨ singH = 0#64 ∨
      sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64
  · rw [ite_eq_left hb] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right hb] at h2 ⊢
  refine lkCps_mono hReM h2 fun ⟨ok, ⟨⟩⟩ m1 h3 => ?_
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right hok] at h3 ⊢; rcases h3 with ⟨nEnt1, singH1, idx, shVal, Rs1, hms, h4⟩
  refine ⟨nEnt1, singH1, idx, shVal, Rs1, hms, ?_⟩
  by_cases hs : idx.ult nEnt1 = false ∨ shVal = 0#64
  · rw [ite_eq_left hs] at h4 ⊢; exact hi _ _ h4
  rw [ite_eq_right hs] at h4 ⊢; exact lkCps_mono hGaM h4 hi

private theorem v2nb_cb_null_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx e cbCtx : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64) (hq : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin_cb.body (rt, wctx, e, cbCtx, ()) m Q X := by
  dsimp [lk_sf_v2_native_bin_cb]; unfold Func.wpRoInd lk_sf_v2_native_bin_cb_body
  by_cases h1 : rt = 0#64; · subst h1; sym => fsteps
  by_cases h2 : wctx = 0#64; · subst h2; sym => fsteps
  by_cases h3 : cbCtx = 0#64; · subst h3; sym => fsteps
  have h4 : e = 0#64 := ((h0.resolve_left h1).resolve_left h2).resolve_left h3; subst h4
  sym => fsteps

private theorem v2nb_cb_bad1_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx e cbCtx env tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv : BitVec 64}
    {R0 Rm : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrt : rt ≠ 0#64) (hw : wctx ≠ 0#64) (hc : cbCtx ≠ 0#64) (he0 : e ≠ 0#64) (henv : env ≠ 0#64)
    (hm0 : (cell64 wctx env ⋆ cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (hmM : (lkSfNativeBinCtxMem cbCtx tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H
      mrd fl rsv ⋆ Rm) m)
    (hbad : tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true) (hq : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin_cb.body (rt, wctx, e, cbCtx, ()) m Q X := by
  dsimp [lk_sf_v2_native_bin_cb]; unfold Func.wpRoInd lk_sf_v2_native_bin_cb_body
  unfold lkSfNativeBinCtxMem at hmM
  by_cases g1 : tcSt = 0#64; · subst g1; clear hbad; sym => fsteps
  by_cases g2 : pins = 0#64; · subst g2; clear hbad; sym => fsteps
  by_cases g3 : nPins = 0#64; · subst g3; clear hbad; sym => fsteps
  by_cases g4 : tbl = 0#64; · subst g4; clear hbad; sym => fsteps
  by_cases g5 : nEnt = 0#64; · subst g5; clear hbad; sym => fsteps
  have g6 : (1024#64 : BitVec 64).ult nEnt = true :=
    ((((hbad.resolve_left g1).resolve_left g2).resolve_left g3).resolve_left g4).resolve_left g5
  clear hbad; sym => fsteps

private theorem v2nb_cb_bad2_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {rt wctx e cbCtx env tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H mrd fl rsv : BitVec 64}
    {R0 Rm : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrt : rt ≠ 0#64) (hw : wctx ≠ 0#64) (hc : cbCtx ≠ 0#64) (he0 : e ≠ 0#64) (henv : env ≠ 0#64)
    (g1 : tcSt ≠ 0#64) (g2 : pins ≠ 0#64) (g3 : nPins ≠ 0#64) (g4 : tbl ≠ 0#64) (g5 : nEnt ≠ 0#64)
    (g6 : (1024#64 : BitVec 64).ult nEnt = false)
    (hm0 : (cell64 wctx env ⋆ cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (hmM : (lkSfNativeBinCtxMem cbCtx tcSt pins nPins tbl nEnt trBuf singH sbaH zbaH u64H
      mrd fl rsv ⋆ Rm) m)
    (hbad : trBuf = 0#64 ∨ singH = 0#64 ∨ sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64)
    (hq : Q (0#64, ()) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin_cb.body (rt, wctx, e, cbCtx, ()) m Q X := by
  dsimp [lk_sf_v2_native_bin_cb]; unfold Func.wpRoInd lk_sf_v2_native_bin_cb_body
  unfold lkSfNativeBinCtxMem at hmM
  by_cases g7 : trBuf = 0#64; · subst g7; clear hbad; sym => fsteps
  by_cases g8 : singH = 0#64; · subst g8; clear hbad; sym => fsteps
  by_cases g9 : sbaH = 0#64; · subst g9; clear hbad; sym => fsteps
  by_cases g10 : zbaH = 0#64; · subst g10; clear hbad; sym => fsteps
  have g11 : u64H = 0#64 :=
    (((hbad.resolve_left g7).resolve_left g8).resolve_left g9).resolve_left g10
  subst g11; clear hbad; sym => fsteps

theorem lk_sf_v2_native_bin_cb_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_gates : Spec [i64, i64, i64] [i64]}
    (hReM : SpecMono S_recog) (hGaM : SpecMono S_gates)
    (hRecog : Γ.Has "lk_sf_nb_recognize_trigger" S_recog)
    (hGates : Γ.Has "lk_sf_v2_nb_cb_gates" S_gates) :
    ∀ xs m Q X, lkSfV2NativeBinCbSpec S_recog S_gates xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_native_bin_cb.body xs m Q X := by
  rintro ⟨rt, wctx, e, cbCtx, ⟨⟩⟩ m Q X h
  dsimp only [lkSfV2NativeBinCbSpec] at h
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0] at h; exact v2nb_cb_null_wp ro Γ Ψ h0 h
  rw [ite_eq_right h0] at h; rcases h with ⟨env, upEnv, R0, hm0, h1⟩
  have hrt : rt ≠ 0#64 := fun h => h0 (Or.inl h)
  have hw : wctx ≠ 0#64 := fun h => h0 (Or.inr (Or.inl h))
  have hc : cbCtx ≠ 0#64 := fun h => h0 (Or.inr (Or.inr (Or.inl h)))
  have he0 : e ≠ 0#64 := fun h => h0 (Or.inr (Or.inr (Or.inr h)))
  by_cases henv : env = 0#64
  · subst henv; rw [ite_eq_left rfl] at hm0; rw [ite_eq_left (Or.inl rfl)] at h1
    dsimp [lk_sf_v2_native_bin_cb]; unfold Func.wpRoInd lk_sf_v2_native_bin_cb_body; sym => fsteps
  rw [ite_eq_right henv] at hm0
  by_cases hup : upEnv ≠ 0#64
  · rw [ite_eq_left (Or.inr hup)] at h1
    dsimp [lk_sf_v2_native_bin_cb]; unfold Func.wpRoInd lk_sf_v2_native_bin_cb_body; sym => fsteps
  rw [ite_eq_right (by rintro (h | h); exact henv h; exact hup h)] at h1
  have hup0 : upEnv = 0#64 := Classical.not_not.mp hup; subst hup0
  rcases h1 with ⟨tcSt, pins, nPins, tbl, nEnt, trBuf, singH, sbaH, zbaH, u64H, mrd, fl, rsv, Rm,
    hmM, h2⟩
  by_cases hb1 : tcSt = 0#64 ∨ pins = 0#64 ∨ nPins = 0#64 ∨ tbl = 0#64 ∨ nEnt = 0#64 ∨
      (1024#64 : BitVec 64).ult nEnt = true
  · rw [ite_eq_left (by rcases hb1 with h | h | h | h | h | h <;> simp [h])] at h2
    exact v2nb_cb_bad1_wp ro Γ Ψ hrt hw hc he0 henv hm0 hmM hb1 h2
  have g1 : tcSt ≠ 0#64 := fun h => hb1 (Or.inl h)
  have g2 : pins ≠ 0#64 := fun h => hb1 (Or.inr (Or.inl h))
  have g3 : nPins ≠ 0#64 := fun h => hb1 (Or.inr (Or.inr (Or.inl h)))
  have g4 : tbl ≠ 0#64 := fun h => hb1 (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have g5 : nEnt ≠ 0#64 := fun h => hb1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have g6 : (1024#64 : BitVec 64).ult nEnt = false :=
    Bool.eq_false_iff.mpr (fun h => hb1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  by_cases hb2 : trBuf = 0#64 ∨ singH = 0#64 ∨ sbaH = 0#64 ∨ zbaH = 0#64 ∨ u64H = 0#64
  · rw [ite_eq_left (by rcases hb2 with h | h | h | h | h <;> simp [h])] at h2
    exact v2nb_cb_bad2_wp ro Γ Ψ hrt hw hc he0 henv g1 g2 g3 g4 g5 g6 hm0 hmM hb2 h2
  have g7 : trBuf ≠ 0#64 := fun h => hb2 (Or.inl h)
  have g8 : singH ≠ 0#64 := fun h => hb2 (Or.inr (Or.inl h))
  have g9 : sbaH ≠ 0#64 := fun h => hb2 (Or.inr (Or.inr (Or.inl h)))
  have g10 : zbaH ≠ 0#64 := fun h => hb2 (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have g11 : u64H ≠ 0#64 := fun h => hb2 (Or.inr (Or.inr (Or.inr (Or.inr h))))
  rw [ite_eq_right (by
    rintro (h | h | h | h | h | h | h | h | h | h | h)
    · exact g1 h
    · exact g2 h
    · exact g3 h
    · exact g4 h
    · exact g5 h
    · rw [g6] at h; cases h
    · exact g7 h
    · exact g8 h
    · exact g9 h
    · exact g10 h
    · exact g11 h)] at h2
  dsimp [lk_sf_v2_native_bin_cb]; unfold Func.wpRoInd lk_sf_v2_native_bin_cb_body
  unfold lkSfNativeBinCtxMem at hmM; clear h0 hb1 hb2
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hRecog hReM h2 fun ⟨ok, ⟨⟩⟩ m1 h3 => ?_
  clear hm0 hmM h2; dsimp only at h3 ⊢
  by_cases hok : ok = 0#32; · rw [ite_eq_left hok] at h3; subst hok; sym => fsteps
  rw [ite_eq_right hok] at h3; rcases h3 with ⟨nEnt1, singH1, idx, shVal, Rs1, hms, h4⟩
  by_cases hidx : idx.ult nEnt1 = false
  · rw [ite_eq_left (Or.inl hidx)] at h4; sym => fsteps
  have hidxT : idx.ult nEnt1 = true := by cases h : idx.ult nEnt1; exact absurd h hidx; rfl
  rw [ite_eq_left hidxT] at hms
  by_cases hsh : shVal = 0#64
  · subst hsh; rw [ite_eq_left (Or.inr rfl)] at h4; sym => fsteps
  rw [ite_eq_right (by rintro (h | h); exact hidx h; exact hsh h)] at h4
  sym => fsteps; ftactic =>
  exact wpRoInd_call_m hGates hGaM h4 fun _ _ hq => hq

/-! ## 3. `lk_sf_v2_is_ba_mk_name` & `lk_sf_v2_nb5_table_find` -/

/-- Exact read-only CPS contract for `lk_sf_v2_is_ba_mk_name(nm)` checking `ByteArray.mk`. -/
@[expose] def lkSfV2IsBaMkNameSpec (ro : RoState)
    (S_isPtr : Spec [i64] [i32]) (S_tag : Spec [i64] [i32])
    (S_get : Spec [i64, i32] [i64]) : Spec [i64] [i32] :=
  fun (nm, ()) m Q _ =>
    lkCps S_isPtr (nm, ()) (fun (ip0, ()) m1 =>
      if ip0 = 0#32 then Q (0#32, ()) m1
      else lkCps S_tag (nm, ()) (fun (tg0, ()) m2 =>
        if tg0 ≠ 1#32 then Q (0#32, ()) m2
        else lkCps S_get (nm, 0#32, ()) (fun (pre, ()) m3 =>
          lkCps S_get (nm, 1#32, ()) (fun (s1, ()) m4 =>
            lkCps S_isPtr (pre, ()) (fun (ipP, ()) m5 =>
              if ipP = 0#32 then Q (0#32, ()) m5
              else lkCps S_tag (pre, ()) (fun (tgP, ()) m6 =>
                if tgP ≠ 1#32 then Q (0#32, ()) m6
                else lkCps S_get (pre, 0#32, ()) (fun (pre0, ()) m7 =>
                  if pre0 ≠ 1#64 then Q (0#32, ()) m7
                  else lkCps S_get (pre, 1#32, ()) (fun (s0, ()) m8 =>
                    lkCps S_isPtr (s1, ()) (fun (ip1, ()) m9 =>
                      if ip1 = 0#32 then Q (0#32, ()) m9
                      else lkCps S_tag (s1, ()) (fun (tg1, ()) m10 =>
                        if tg1 ≠ 249#32 then Q (0#32, ()) m10
                        else ∃ (sz1 : BitVec 64) (R1 : Mem 64 → Prop),
                          (cell64 (s1 + 8#64) sz1 ⋆ R1) (roLoadMem ro.mem m10) ∧
                          if sz1 ≠ 3#64 then Q (0#32, ()) m10
                          else ∃ (b10 b11 b12 : UInt8) (Rb1 : Mem 64 → Prop),
                            (bytes (s1 + 32#64) [b10, b11, b12] ⋆ Rb1) (roLoadMem ro.mem m10) ∧
                            if b10 ≠ 109 ∨ b11 ≠ 107 ∨ b12 ≠ 0 then Q (0#32, ()) m10
                            else lkCps S_isPtr (s0, ()) (fun (ipS0, ()) m11 =>
                              if ipS0 = 0#32 then Q (0#32, ()) m11
                              else lkCps S_tag (s0, ()) (fun (tgS0, ()) m12 =>
                                if tgS0 ≠ 249#32 then Q (0#32, ()) m12
                                else ∃ (sz0 : BitVec 64) (R0 : Mem 64 → Prop),
                                  (cell64 (s0 + 8#64) sz0 ⋆ R0) (roLoadMem ro.mem m12) ∧
                                  if sz0 ≠ 10#64 then Q (0#32, ()) m12
                                  else ∃ (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : UInt8)
                                      (Rb0 : Mem 64 → Prop),
                                    (bytes (s0 + 32#64) [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] ⋆
                                      Rb0) (roLoadMem ro.mem m12) ∧
                                    if c0 ≠ 66 ∨ c1 ≠ 121 ∨ c2 ≠ 116 ∨ c3 ≠ 101 ∨
                                       c4 ≠ 65 ∨ c5 ≠ 114 ∨ c6 ≠ 114 ∨ c7 ≠ 97 ∨
                                       c8 ≠ 121 ∨ c9 ≠ 0 then Q (0#32, ()) m12
                                    else Q (1#32, ()) m12) m11) m10) m9) m8) m7) m6) m5) m4)
          m3) m2) m1) m

theorem lkSfV2IsBaMkNameSpec_mono (ro : RoState)
    {S_isPtr : Spec [i64] [i32]} {S_tag : Spec [i64] [i32]} {S_get : Spec [i64, i32] [i64]}
    (hIpM : SpecMono S_isPtr) (hTgM : SpecMono S_tag) (hGtM : SpecMono S_get) :
    SpecMono (lkSfV2IsBaMkNameSpec ro S_isPtr S_tag S_get) := by
  rintro ⟨nm, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine lkCps_mono hIpM h fun ⟨ip0, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases g0 : ip0 = 0#32; · rw [ite_eq_left g0] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right g0] at h1 ⊢
  refine lkCps_mono hTgM h1 fun ⟨tg0, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢
  by_cases g1 : tg0 ≠ 1#32; · rw [ite_eq_left g1] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right g1] at h2 ⊢
  refine lkCps_mono hGtM h2 fun ⟨pre, ⟨⟩⟩ m3 h3 => lkCps_mono hGtM h3 fun ⟨s1, ⟨⟩⟩ m4 h4 =>
    lkCps_mono hIpM h4 fun ⟨ipP, ⟨⟩⟩ m5 h5 => ?_
  dsimp only at h5 ⊢
  by_cases g2 : ipP = 0#32; · rw [ite_eq_left g2] at h5 ⊢; exact hi _ _ h5
  rw [ite_eq_right g2] at h5 ⊢
  refine lkCps_mono hTgM h5 fun ⟨tgP, ⟨⟩⟩ m6 h6 => ?_
  dsimp only at h6 ⊢
  by_cases g3 : tgP ≠ 1#32; · rw [ite_eq_left g3] at h6 ⊢; exact hi _ _ h6
  rw [ite_eq_right g3] at h6 ⊢
  refine lkCps_mono hGtM h6 fun ⟨pre0, ⟨⟩⟩ m7 h7 => ?_
  dsimp only at h7 ⊢
  by_cases g4 : pre0 ≠ 1#64; · rw [ite_eq_left g4] at h7 ⊢; exact hi _ _ h7
  rw [ite_eq_right g4] at h7 ⊢
  refine lkCps_mono hGtM h7 fun ⟨s0, ⟨⟩⟩ m8 h8 => lkCps_mono hIpM h8 fun ⟨ip1, ⟨⟩⟩ m9 h9 => ?_
  dsimp only at h9 ⊢
  by_cases g5 : ip1 = 0#32; · rw [ite_eq_left g5] at h9 ⊢; exact hi _ _ h9
  rw [ite_eq_right g5] at h9 ⊢
  refine lkCps_mono hTgM h9 fun ⟨tg1, ⟨⟩⟩ m10 h10 => ?_
  dsimp only at h10 ⊢
  by_cases g6 : tg1 ≠ 249#32; · rw [ite_eq_left g6] at h10 ⊢; exact hi _ _ h10
  rw [ite_eq_right g6] at h10 ⊢; rcases h10 with ⟨sz1, R1, hm1, h10⟩
  refine ⟨sz1, R1, hm1, ?_⟩
  by_cases g7 : sz1 ≠ 3#64; · rw [ite_eq_left g7] at h10 ⊢; exact hi _ _ h10
  rw [ite_eq_right g7] at h10 ⊢; rcases h10 with ⟨b10, b11, b12, Rb1, hmb1, h10⟩
  refine ⟨b10, b11, b12, Rb1, hmb1, ?_⟩
  by_cases g8 : b10 ≠ 109 ∨ b11 ≠ 107 ∨ b12 ≠ 0
  · rw [ite_eq_left g8] at h10 ⊢; exact hi _ _ h10
  rw [ite_eq_right g8] at h10 ⊢
  refine lkCps_mono hIpM h10 fun ⟨ipS0, ⟨⟩⟩ m11 h11 => ?_
  dsimp only at h11 ⊢
  by_cases g9 : ipS0 = 0#32; · rw [ite_eq_left g9] at h11 ⊢; exact hi _ _ h11
  rw [ite_eq_right g9] at h11 ⊢
  refine lkCps_mono hTgM h11 fun ⟨tgS0, ⟨⟩⟩ m12 h12 => ?_
  dsimp only at h12 ⊢
  by_cases g10 : tgS0 ≠ 249#32; · rw [ite_eq_left g10] at h12 ⊢; exact hi _ _ h12
  rw [ite_eq_right g10] at h12 ⊢; rcases h12 with ⟨sz0, R0, hm0, h12⟩
  refine ⟨sz0, R0, hm0, ?_⟩
  by_cases g11 : sz0 ≠ 10#64; · rw [ite_eq_left g11] at h12 ⊢; exact hi _ _ h12
  rw [ite_eq_right g11] at h12 ⊢
  rcases h12 with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, Rb0, hmb0, h12⟩
  refine ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, Rb0, hmb0, ?_⟩
  by_cases g12 : c0 ≠ 66 ∨ c1 ≠ 121 ∨ c2 ≠ 116 ∨ c3 ≠ 101 ∨
      c4 ≠ 65 ∨ c5 ≠ 114 ∨ c6 ≠ 114 ∨ c7 ≠ 97 ∨ c8 ≠ 121 ∨ c9 ≠ 0
  · rw [ite_eq_left g12] at h12 ⊢; exact hi _ _ h12
  rw [ite_eq_right g12] at h12 ⊢; exact hi _ _ h12

theorem lk_sf_v2_is_ba_mk_name_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_isPtr : Spec [i64] [i32]} {S_tag : Spec [i64] [i32]} {S_get : Spec [i64, i32] [i64]}
    (hIpM : SpecMono S_isPtr) (hTgM : SpecMono S_tag) (hGtM : SpecMono S_get)
    (hIp : Γ.Has "lk_ro_is_ptr" S_isPtr) (hTg : Γ.Has "lk_ro_obj_tag" S_tag)
    (hGt : Γ.Has "lk_ro_ctor_get" S_get) :
    ∀ xs m Q X, lkSfV2IsBaMkNameSpec ro S_isPtr S_tag S_get xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_is_ba_mk_name.body xs m Q X := by
  dsimp [lk_sf_v2_is_ba_mk_name]; rintro ⟨nm, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_is_ba_mk_name_body
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hIp hIpM h fun ⟨ip0, ⟨⟩⟩ m1 h1 => ?_
  clear h; dsimp only at h1 ⊢
  by_cases g0 : ip0 = 0#32; · rw [ite_eq_left g0] at h1; subst g0; sym => fsteps
  rw [ite_eq_right g0] at h1; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hTg hTgM h1 fun ⟨tg0, ⟨⟩⟩ m2 h2 => ?_
  clear h1; dsimp only at h2 ⊢
  by_cases g1 : tg0 ≠ 1#32; · rw [ite_eq_left g1] at h2; sym => fsteps
  rw [ite_eq_right g1] at h2; have htg0 : tg0 = 1#32 := Classical.not_not.mp g1; subst htg0
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hGt hGtM h2 fun ⟨pre, ⟨⟩⟩ m3 h3 => ?_
  clear h2; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hGt hGtM h3 fun ⟨s1, ⟨⟩⟩ m4 h4 => ?_
  clear h3; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hIp hIpM h4 fun ⟨ipP, ⟨⟩⟩ m5 h5 => ?_
  clear h4; dsimp only at h5 ⊢
  by_cases g2 : ipP = 0#32; · rw [ite_eq_left g2] at h5; subst g2; sym => fsteps
  rw [ite_eq_right g2] at h5; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hTg hTgM h5 fun ⟨tgP, ⟨⟩⟩ m6 h6 => ?_
  clear h5; dsimp only at h6 ⊢
  by_cases g3 : tgP ≠ 1#32; · rw [ite_eq_left g3] at h6; sym => fsteps
  rw [ite_eq_right g3] at h6; have htgP : tgP = 1#32 := Classical.not_not.mp g3; subst htgP
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hGt hGtM h6 fun ⟨pre0, ⟨⟩⟩ m7 h7 => ?_
  clear h6; dsimp only at h7 ⊢
  by_cases g4 : pre0 ≠ 1#64; · rw [ite_eq_left g4] at h7; sym => fsteps
  rw [ite_eq_right g4] at h7; have hpre0 : pre0 = 1#64 := Classical.not_not.mp g4; subst hpre0
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hGt hGtM h7 fun ⟨s0, ⟨⟩⟩ m8 h8 => ?_
  clear h7; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hIp hIpM h8 fun ⟨ip1, ⟨⟩⟩ m9 h9 => ?_
  clear h8; dsimp only at h9 ⊢
  by_cases g5 : ip1 = 0#32; · rw [ite_eq_left g5] at h9; subst g5; sym => fsteps
  rw [ite_eq_right g5] at h9; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hTg hTgM h9 fun ⟨tg1, ⟨⟩⟩ m10 h10 => ?_
  clear h9 g0 g1 g2 g3 g4 g5; dsimp only at h10 ⊢
  by_cases g6 : tg1 ≠ 249#32; · rw [ite_eq_left g6] at h10; sym => fsteps
  rw [ite_eq_right g6] at h10; have htg1 : tg1 = 249#32 := Classical.not_not.mp g6; subst htg1
  rcases h10 with ⟨sz1, R1, hm1, h10⟩
  have hSz1L := nb5wp_roLoad_cell64 hm1; clear hm1
  sym => fsteps; ftactic =>
  refine FC.Head.head_wpRoInd_load rfl hSz1L ?_
  by_cases g7 : sz1 ≠ 3#64; · rw [ite_eq_left g7] at h10; sym => fsteps
  rw [ite_eq_right g7] at h10; have hsz1 : sz1 = 3#64 := Classical.not_not.mp g7; subst hsz1
  rcases h10 with ⟨b10, b11, b12, Rb1, hmb1, h10⟩
  clear hSz1L
  sym => fsteps; ftactic =>
  refine nb5wp_step_byte_load (idx := 0) (b := b10) (expected := 109) (by simp) (by simp) rfl hmb1
    (fun h => by rw [ite_eq_left (Or.inl h)] at h10; exact h10) fun hb10E => ?_
  subst hb10E
  refine nb5wp_step_byte_add (idx := 1) (b := b11) (expected := 107) (by simp) (by simp) rfl hmb1
    (fun h => by rw [ite_eq_left (Or.inr (Or.inl h))] at h10; exact h10) fun hb11E => ?_
  subst hb11E
  refine nb5wp_step_byte_add (idx := 2) (b := b12) (expected := 0) (by simp) (by simp) rfl hmb1
    (fun h => by rw [ite_eq_left (Or.inr (Or.inr h))] at h10; exact h10) fun hb12E => ?_
  subst hb12E
  rw [ite_eq_right (by decide)] at h10
  clear hmb1 g6 g7
  refine wpRoInd_call_m hIp hIpM h10 fun ⟨ipS0, ⟨⟩⟩ m11 h11 => ?_
  clear h10; dsimp only at h11 ⊢
  by_cases g9 : ipS0 = 0#32; · rw [ite_eq_left g9] at h11; subst g9; sym => fsteps
  rw [ite_eq_right g9] at h11; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hTg hTgM h11 fun ⟨tgS0, ⟨⟩⟩ m12 h12 => ?_
  clear h11 g9; dsimp only at h12 ⊢
  by_cases g10 : tgS0 ≠ 249#32; · rw [ite_eq_left g10] at h12; sym => fsteps
  rw [ite_eq_right g10] at h12; have htgS0 : tgS0 = 249#32 := Classical.not_not.mp g10; subst htgS0
  rcases h12 with ⟨sz0, R0, hm0, h12⟩
  have hSz0L := nb5wp_roLoad_cell64 hm0; clear hm0
  sym => fsteps; ftactic =>
  refine FC.Head.head_wpRoInd_load rfl hSz0L ?_
  by_cases g11 : sz0 ≠ 10#64; · rw [ite_eq_left g11] at h12; sym => fsteps
  rw [ite_eq_right g11] at h12; have hsz0 : sz0 = 10#64 := Classical.not_not.mp g11; subst hsz0
  rcases h12 with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, Rb0, hmb0, h12⟩
  clear hSz0L g10 g11
  sym => fsteps; ftactic =>
  refine nb5wp_step_byte_load (idx := 0) (b := c0) (expected := 66) (by simp) (by simp) rfl hmb0
    (fun h => by rw [ite_eq_left (Or.inl h)] at h12; exact h12) fun e0 => ?_
  subst e0
  refine nb5wp_step_byte_add (idx := 1) (b := c1) (expected := 121) (by simp) (by simp) rfl hmb0
    (fun h => by rw [ite_eq_left (Or.inr (Or.inl h))] at h12; exact h12) fun e1 => ?_
  subst e1
  refine nb5wp_step_byte_add (idx := 2) (b := c2) (expected := 116) (by simp) (by simp) rfl hmb0
    (fun h => by rw [ite_eq_left (Or.inr (Or.inr (Or.inl h)))] at h12; exact h12) fun e2 => ?_
  subst e2
  refine nb5wp_step_byte_add (idx := 3) (b := c3) (expected := 101) (by simp) (by simp) rfl hmb0
    (fun h => by rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl h))))] at h12; exact h12)
    fun e3 => ?_
  subst e3
  refine nb5wp_step_byte_add (idx := 4) (b := c4) (expected := 65) (by simp) (by simp) rfl hmb0
    (fun h => by rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))] at h12; exact h12)
    fun e4 => ?_
  subst e4
  refine nb5wp_step_byte_add (idx := 5) (b := c5) (expected := 114) (by simp) (by simp) rfl hmb0
    (fun h => by
      rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))] at h12; exact h12)
    fun e5 => ?_
  subst e5
  refine nb5wp_step_byte_add (idx := 6) (b := c6) (expected := 114) (by simp) (by simp) rfl hmb0
    (fun h => by
      rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))] at h12
      exact h12)
    fun e6 => ?_
  subst e6
  refine nb5wp_step_byte_add (idx := 7) (b := c7) (expected := 97) (by simp) (by simp) rfl hmb0
    (fun h => by
      rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))]
        at h12
      exact h12)
    fun e7 => ?_
  subst e7
  refine nb5wp_step_byte_add (idx := 8) (b := c8) (expected := 121) (by simp) (by simp) rfl hmb0
    (fun h => by
      rw [ite_eq_left
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))] at h12
      exact h12)
    fun e8 => ?_
  subst e8
  refine nb5wp_step_byte_add (idx := 9) (b := c9) (expected := 0) (by simp) (by simp) rfl hmb0
    (fun h => by
      rw [ite_eq_left
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))] at h12
      exact h12)
    fun e9 => ?_
  subst e9
  clear hmb0
  rw [ite_eq_right (by decide)] at h12
  exact h12

/-- Loop CPS spec for `lk_sf_v2_nb5_table_find(tbl, num_entries, sym_str_o)`. -/
@[expose] def lkSfV2Nb5TableFindLoopSpec (ro : RoState)
    (S_fs : Spec [i64, i64] [i64]) (S_se : Spec [i64, i64, i64] [i32])
    (tbl numEntries symStr : BitVec 64) :
    Nat → List NativeBinEntryVal → Mem 64 → Post [i64] → Prop
  | _, [], m, Q => Q (numEntries, ()) m
  | i, ent :: rest, m, Q =>
    (∃ R, (lkSfNativeBinEntryMem (tbl + BitVec.ofNat 64 (i * 40)) ent ⋆ R) (roLoadMem ro.mem m)) ∧
    if ent.fnPtr ≠ 0#64 ∧ ent.outLen = 0#64 ∧ ent.trigPtr ≠ 0#64 ∧ ent.trigLen ≠ 0#64 then
      lkCps S_fs (ent.trigPtr, ent.trigLen, ()) (fun (segStart, ()) m1 =>
        (∃ R1, (cell64 (tbl + BitVec.ofNat 64 (i * 40)) ent.trigPtr ⋆
                cell64 (tbl + BitVec.ofNat 64 (i * 40) + 8#64) ent.trigLen ⋆ R1)
                  (roLoadMem ro.mem m1)) ∧
        let segLen := ent.trigLen - segStart
        let kFull (m2 : Mem 64) : Prop :=
          (∃ R2, (cell64 (tbl + BitVec.ofNat 64 (i * 40)) ent.trigPtr ⋆
                  cell64 (tbl + BitVec.ofNat 64 (i * 40) + 8#64) ent.trigLen ⋆ R2)
                    (roLoadMem ro.mem m2)) ∧
          lkCps S_se (symStr, ent.trigPtr, ent.trigLen, ()) (fun (eqF, ()) m3 =>
            if eqF ≠ 0#32 then Q (BitVec.ofNat 64 i, ()) m3
            else lkSfV2Nb5TableFindLoopSpec ro S_fs S_se tbl numEntries symStr (i + 1) rest m3 Q) m2
        if segLen ≠ 0#64 then
          lkCps S_se (symStr, ent.trigPtr + segStart, segLen, ()) (fun (eqS, ()) m2 =>
            if eqS ≠ 0#32 then Q (BitVec.ofNat 64 i, ()) m2 else kFull m2) m1
        else kFull m1) m
    else lkSfV2Nb5TableFindLoopSpec ro S_fs S_se tbl numEntries symStr (i + 1) rest m Q

/-- Complete CPS contract for `lk_sf_v2_nb5_table_find(tbl, num_entries, sym_str_o)`. -/
@[expose] def lkSfV2Nb5TableFindSpec (ro : RoState)
    (S_fs : Spec [i64, i64] [i64]) (S_se : Spec [i64, i64, i64] [i32]) :
    Spec [i64, i64, i64] [i64] :=
  fun (tbl, numEntries, symStr, ()) m Q _ =>
    ∃ (es : List NativeBinEntryVal),
      es.length = numEntries.toNat ∧ numEntries.toNat * 40 < 2 ^ 64 ∧
      lkSfV2Nb5TableFindLoopSpec ro S_fs S_se tbl numEntries symStr 0 es m Q

theorem lkSfV2Nb5TableFindLoopSpec_mono (ro : RoState)
    {S_fs : Spec [i64, i64] [i64]} {S_se : Spec [i64, i64, i64] [i32]}
    (hFsM : SpecMono S_fs) (hSeM : SpecMono S_se)
    {tbl numEntries symStr : BitVec 64} :
    ∀ (i : Nat) (es : List NativeBinEntryVal) (m : Mem 64) (Q1 Q2 : Post [i64]),
      lkSfV2Nb5TableFindLoopSpec ro S_fs S_se tbl numEntries symStr i es m Q1 →
      (∀ r m', Q1 r m' → Q2 r m') →
      lkSfV2Nb5TableFindLoopSpec ro S_fs S_se tbl numEntries symStr i es m Q2
  | _, [], _, _, _, h, hi => hi _ _ h
  | i, ent :: rest, m, Q1, Q2, ⟨hEnt, hStep⟩, hi => by
    refine ⟨hEnt, ?_⟩
    by_cases hc : ent.fnPtr ≠ 0#64 ∧ ent.outLen = 0#64 ∧ ent.trigPtr ≠ 0#64 ∧ ent.trigLen ≠ 0#64
    · rw [ite_eq_left hc] at hStep ⊢
      refine lkCps_mono hFsM hStep fun ⟨segStart, ⟨⟩⟩ m1 ⟨hR1, h1⟩ => ⟨hR1, ?_⟩
      have hkFull : ∀ m2,
          ((∃ R2, (cell64 (tbl + BitVec.ofNat 64 (i * 40)) ent.trigPtr ⋆
                   cell64 (tbl + BitVec.ofNat 64 (i * 40) + 8#64) ent.trigLen ⋆ R2)
                     (roLoadMem ro.mem m2)) ∧
            lkCps S_se (symStr, ent.trigPtr, ent.trigLen, ()) (fun (eqF, ()) m3 =>
              if eqF ≠ 0#32 then Q1 (BitVec.ofNat 64 i, ()) m3
              else lkSfV2Nb5TableFindLoopSpec ro S_fs S_se tbl numEntries symStr (i + 1) rest m3 Q1)
              m2) →
          ((∃ R2, (cell64 (tbl + BitVec.ofNat 64 (i * 40)) ent.trigPtr ⋆
                   cell64 (tbl + BitVec.ofNat 64 (i * 40) + 8#64) ent.trigLen ⋆ R2)
                     (roLoadMem ro.mem m2)) ∧
            lkCps S_se (symStr, ent.trigPtr, ent.trigLen, ()) (fun (eqF, ()) m3 =>
              if eqF ≠ 0#32 then Q2 (BitVec.ofNat 64 i, ()) m3
              else lkSfV2Nb5TableFindLoopSpec ro S_fs S_se tbl numEntries symStr (i + 1) rest m3 Q2)
              m2) := fun m2 ⟨hR2, hm2⟩ =>
        ⟨hR2, lkCps_mono hSeM hm2 fun ⟨eqF, ⟨⟩⟩ m3 h3 => by
          dsimp only at h3 ⊢
          by_cases hf : eqF ≠ 0#32
          · rw [ite_eq_left hf] at h3 ⊢; exact hi _ _ h3
          · rw [ite_eq_right hf] at h3 ⊢
            exact lkSfV2Nb5TableFindLoopSpec_mono ro hFsM hSeM (i + 1) rest m3 Q1 Q2 h3 hi⟩
      dsimp only at h1 ⊢
      by_cases hsl : ent.trigLen - segStart ≠ 0#64
      · rw [ite_eq_left hsl] at h1 ⊢
        refine lkCps_mono hSeM h1 fun ⟨eqS, ⟨⟩⟩ m2 h2 => ?_
        dsimp only at h2 ⊢
        by_cases hs : eqS ≠ 0#32
        · rw [ite_eq_left hs] at h2 ⊢; exact hi _ _ h2
        · rw [ite_eq_right hs] at h2 ⊢; exact hkFull m2 h2
      · rw [ite_eq_right hsl] at h1 ⊢; exact hkFull m1 h1
    · rw [ite_eq_right hc] at hStep ⊢
      exact lkSfV2Nb5TableFindLoopSpec_mono ro hFsM hSeM (i + 1) rest m Q1 Q2 hStep hi

theorem lkSfV2Nb5TableFindSpec_mono (ro : RoState)
    {S_fs : Spec [i64, i64] [i64]} {S_se : Spec [i64, i64, i64] [i32]}
    (hFsM : SpecMono S_fs) (hSeM : SpecMono S_se) :
    SpecMono (lkSfV2Nb5TableFindSpec ro S_fs S_se) :=
  fun ⟨_, _, _, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, h1, h2, hlp⟩ hi =>
    ⟨es, h1, h2, lkSfV2Nb5TableFindLoopSpec_mono ro hFsM hSeM 0 es m Q1 Q2 hlp hi⟩

theorem lk_sf_v2_nb5_table_find_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_fs : Spec [i64, i64] [i64]} {S_se : Spec [i64, i64, i64] [i32]}
    (hFsM : SpecMono S_fs) (hSeM : SpecMono S_se)
    (hFs : Γ.Has "lk_sf_nb_find_seg_start" S_fs)
    (hSe : Γ.Has "lk_sf_nb_ro_str_eq_slice" S_se) :
    ∀ xs m Q X, lkSfV2Nb5TableFindSpec ro S_fs S_se xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_nb5_table_find.body xs m Q X := by
  dsimp [lk_sf_v2_nb5_table_find]; rintro ⟨tbl, numEntries, symStr, ⟨⟩⟩ m Q X ⟨es, hlen, hfit, hlp⟩
  unfold Func.wpRoInd lk_sf_v2_nb5_table_find_body
  refine wpRoInd_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => numEntries.toNat - i.toNat)
    (fun i ml => i.toNat ≤ numEntries.toNat ∧
      lkSfV2Nb5TableFindLoopSpec ro S_fs S_se tbl numEntries symStr i.toNat (es.drop i.toNat) ml Q)
    (fun _L hL => by
      dsimp only [wpRoInd, vals, Arg.val]
      exact hL 0#64 m ⟨Nat.zero_le _, by simpa using hlp⟩)
    fun _L i ml ⟨hile, hcur⟩ ih => ?_
  dsimp only [Blocks.get] at hile hcur ⊢
  by_cases hilt : i.toNat < numEntries.toNat
  · have hult : i.ult numEntries = true := by simp [BitVec.ult, hilt]
    have hdrop : es.drop i.toNat = (es[i.toNat]'(by omega)) :: es.drop (i.toNat + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hdrop] at hcur; rcases hcur with ⟨⟨R, hent⟩, hstep⟩
    let ent := es[i.toNat]'(by omega)
    have hm40 : i * 40#64 = BitVec.ofNat 64 (i.toNat * 40) :=
      nb5wp_bv64_mul_eq i 40 (by decide) (by omega)
    have hent' : (lkSfNativeBinEntryMem (tbl + i * 40#64) ent ⋆ R) (roLoadMem ro.mem ml) := by
      rw [hm40]; exact hent
    have hfnL : loadVal (roLoadMem ro.mem ml) i64 (tbl + i * 40#64 + 16#64) = some ent.fnPtr := by
      unfold lkSfNativeBinEntryMem at hent'
      have h1 : (cell64 (tbl + i * 40#64 + 16#64) ent.fnPtr ⋆
          (cell64 (tbl + i * 40#64) ent.trigPtr ⋆ cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆
           cell64 (tbl + i * 40#64 + 24#64) ent.maxWork ⋆
           cell64 (tbl + i * 40#64 + 32#64) ent.outLen ⋆ R)) (roLoadMem ro.mem ml) := by
        generalize roLoadMem ro.mem ml = m0 at hent' ⊢; framecalc using hent'
      exact nb5wp_roLoad_cell64 h1
    have holL : loadVal (roLoadMem ro.mem ml) i64 (tbl + i * 40#64 + 32#64) = some ent.outLen := by
      unfold lkSfNativeBinEntryMem at hent'
      have h1 : (cell64 (tbl + i * 40#64 + 32#64) ent.outLen ⋆
          (cell64 (tbl + i * 40#64) ent.trigPtr ⋆ cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆
           cell64 (tbl + i * 40#64 + 16#64) ent.fnPtr ⋆
           cell64 (tbl + i * 40#64 + 24#64) ent.maxWork ⋆ R)) (roLoadMem ro.mem ml) := by
        generalize roLoadMem ro.mem ml = m0 at hent' ⊢; framecalc using hent'
      exact nb5wp_roLoad_cell64 h1
    have htpL : loadVal (roLoadMem ro.mem ml) i64 (tbl + i * 40#64) = some ent.trigPtr := by
      unfold lkSfNativeBinEntryMem at hent'
      have h1 : (cell64 (tbl + i * 40#64) ent.trigPtr ⋆
          (cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆
           cell64 (tbl + i * 40#64 + 16#64) ent.fnPtr ⋆
           cell64 (tbl + i * 40#64 + 24#64) ent.maxWork ⋆
           cell64 (tbl + i * 40#64 + 32#64) ent.outLen ⋆ R)) (roLoadMem ro.mem ml) := by
        generalize roLoadMem ro.mem ml = m0 at hent' ⊢; framecalc using hent'
      exact nb5wp_roLoad_cell64 h1
    have htlL : loadVal (roLoadMem ro.mem ml) i64 (tbl + i * 40#64 + 8#64) = some ent.trigLen := by
      unfold lkSfNativeBinEntryMem at hent'
      have h1 : (cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆
          (cell64 (tbl + i * 40#64) ent.trigPtr ⋆
           cell64 (tbl + i * 40#64 + 16#64) ent.fnPtr ⋆
           cell64 (tbl + i * 40#64 + 24#64) ent.maxWork ⋆
           cell64 (tbl + i * 40#64 + 32#64) ent.outLen ⋆ R)) (roLoadMem ro.mem ml) := by
        generalize roLoadMem ro.mem ml = m0 at hent' ⊢; framecalc using hent'
      exact nb5wp_roLoad_cell64 h1
    have hiNext : (i + 1#64).toNat = i.toNat + 1 := nb5wp_add_1_toNat hilt
    have hBack : ∀ mN,
        lkSfV2Nb5TableFindLoopSpec ro S_fs S_se tbl numEntries symStr (i.toNat + 1)
          (es.drop (i.toNat + 1)) mN Q →
        _L (i + 1#64, ()) mN := fun mN hN =>
      ih (i + 1#64) mN (by omega) ⟨by omega, by rw [hiNext]; exact hN⟩
    have hiEq : BitVec.ofNat 64 i.toNat = i := BitVec.eq_of_toNat_eq (by simp)
    sym => fsteps; ftactic =>
    refine FC.Head.head_wpRoInd_load rfl hfnL ?_
    by_cases hfn : ent.fnPtr = 0#64
    · rw [ite_eq_right (by rintro ⟨h, _⟩; exact h hfn)] at hstep
      sym => fsteps; ftactic => exact hBack ml hstep
    sym => fsteps; ftactic =>
    refine FC.Head.head_wpRoInd_load rfl holL ?_
    by_cases hol : ent.outLen ≠ 0#64
    · rw [ite_eq_right (by rintro ⟨_, h, _⟩; exact hol h)] at hstep
      sym => fsteps; ftactic => exact hBack ml hstep
    have hol0 : ent.outLen = 0#64 := Classical.not_not.mp hol
    sym => fsteps; ftactic =>
    refine FC.Head.head_wpRoInd_load rfl htpL ?_
    by_cases htp : ent.trigPtr = 0#64
    · rw [ite_eq_right (by rintro ⟨_, _, h, _⟩; exact h htp)] at hstep
      sym => fsteps; ftactic => exact hBack ml hstep
    sym => fsteps; ftactic =>
    refine FC.Head.head_wpRoInd_load rfl htlL ?_
    by_cases htl : ent.trigLen = 0#64
    · rw [ite_eq_right (by rintro ⟨_, _, _, h⟩; exact h htl)] at hstep
      sym => fsteps; ftactic => exact hBack ml hstep
    rw [ite_eq_left ⟨hfn, hol0, htp, htl⟩] at hstep
    sym => fsteps; ftactic =>
    refine FC.Head.head_wpRoInd_load rfl htpL ?_
    sym => fsteps; ftactic =>
    refine FC.Head.head_wpRoInd_load rfl htlL ?_
    sym => fsteps; ftactic =>
    refine wpRoInd_call_m hFs hFsM hstep fun ⟨segStart, ⟨⟩⟩ m1 ⟨⟨R1, hR1⟩, h1⟩ => ?_
    dsimp only at h1 ⊢
    have hR1' : (cell64 (tbl + i * 40#64) ent.trigPtr ⋆
        cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆ R1) (roLoadMem ro.mem m1) := by
      rw [hm40]; exact hR1
    have htp1 : loadVal (roLoadMem ro.mem m1) i64 (tbl + i * 40#64) = some ent.trigPtr := by
      have h : (cell64 (tbl + i * 40#64) ent.trigPtr ⋆
          (cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆ R1)) (roLoadMem ro.mem m1) := by
        generalize roLoadMem ro.mem m1 = m0 at hR1' ⊢; framecalc using hR1'
      exact nb5wp_roLoad_cell64 h
    have htl1 : loadVal (roLoadMem ro.mem m1) i64 (tbl + i * 40#64 + 8#64) = some ent.trigLen := by
      have h : (cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆
          (cell64 (tbl + i * 40#64) ent.trigPtr ⋆ R1)) (roLoadMem ro.mem m1) := by
        generalize roLoadMem ro.mem m1 = m0 at hR1' ⊢; framecalc using hR1'
      exact nb5wp_roLoad_cell64 h
    sym => fsteps; ftactic =>
    refine FC.Head.head_wpRoInd_load rfl htl1 ?_
    by_cases hsl : ent.trigLen - segStart ≠ 0#64
    · rw [ite_eq_left hsl] at h1; sym => fsteps; ftactic =>
      refine FC.Head.head_wpRoInd_load rfl htp1 ?_
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hSe hSeM h1 fun ⟨eqS, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢
      by_cases hs : eqS ≠ 0#32
      · rw [ite_eq_left hs, hiEq] at h2; sym => fsteps
      rw [ite_eq_right hs] at h2; have hs0 : eqS = 0#32 := Classical.not_not.mp hs; subst hs0
      rcases h2 with ⟨⟨R2, hR2⟩, h2⟩
      have hR2' : (cell64 (tbl + i * 40#64) ent.trigPtr ⋆
          cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆ R2) (roLoadMem ro.mem m2) := by
        rw [hm40]; exact hR2
      have htp2 : loadVal (roLoadMem ro.mem m2) i64 (tbl + i * 40#64) = some ent.trigPtr := by
        have h : (cell64 (tbl + i * 40#64) ent.trigPtr ⋆
            (cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆ R2)) (roLoadMem ro.mem m2) := by
          generalize roLoadMem ro.mem m2 = m0 at hR2' ⊢; framecalc using hR2'
        exact nb5wp_roLoad_cell64 h
      have htl2 :
          loadVal (roLoadMem ro.mem m2) i64 (tbl + i * 40#64 + 8#64) = some ent.trigLen := by
        have h : (cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆
            (cell64 (tbl + i * 40#64) ent.trigPtr ⋆ R2)) (roLoadMem ro.mem m2) := by
          generalize roLoadMem ro.mem m2 = m0 at hR2' ⊢; framecalc using hR2'
        exact nb5wp_roLoad_cell64 h
      sym => fsteps; ftactic =>
      refine FC.Head.head_wpRoInd_load rfl htp2 ?_
      sym => fsteps; ftactic =>
      refine FC.Head.head_wpRoInd_load rfl htl2 ?_
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hSe hSeM h2 fun ⟨eqF, ⟨⟩⟩ m3 h3 => ?_
      dsimp only at h3 ⊢
      by_cases hf : eqF ≠ 0#32
      · rw [ite_eq_left hf, hiEq] at h3; sym => fsteps
      rw [ite_eq_right hf] at h3; have hf0 : eqF = 0#32 := Classical.not_not.mp hf; subst hf0
      sym => fsteps; ftactic => exact hBack m3 h3
    · rw [ite_eq_right hsl] at h1
      have hsl0 : ent.trigLen - segStart = 0#64 := Classical.not_not.mp hsl
      rcases h1 with ⟨⟨R2, hR2⟩, h1⟩
      have hR2' : (cell64 (tbl + i * 40#64) ent.trigPtr ⋆
          cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆ R2) (roLoadMem ro.mem m1) := by
        rw [hm40]; exact hR2
      have htp2 : loadVal (roLoadMem ro.mem m1) i64 (tbl + i * 40#64) = some ent.trigPtr := by
        have h : (cell64 (tbl + i * 40#64) ent.trigPtr ⋆
            (cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆ R2)) (roLoadMem ro.mem m1) := by
          generalize roLoadMem ro.mem m1 = m0 at hR2' ⊢; framecalc using hR2'
        exact nb5wp_roLoad_cell64 h
      have htl2 :
          loadVal (roLoadMem ro.mem m1) i64 (tbl + i * 40#64 + 8#64) = some ent.trigLen := by
        have h : (cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆
            (cell64 (tbl + i * 40#64) ent.trigPtr ⋆ R2)) (roLoadMem ro.mem m1) := by
          generalize roLoadMem ro.mem m1 = m0 at hR2' ⊢; framecalc using hR2'
        exact nb5wp_roLoad_cell64 h
      sym => fsteps; ftactic =>
      refine FC.Head.head_wpRoInd_load rfl htp2 ?_
      sym => fsteps; ftactic =>
      refine FC.Head.head_wpRoInd_load rfl htl2 ?_
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hSe hSeM h1 fun ⟨eqF, ⟨⟩⟩ m3 h3 => ?_
      dsimp only at h3 ⊢
      by_cases hf : eqF ≠ 0#32
      · rw [ite_eq_left hf, hiEq] at h3; sym => fsteps
      rw [ite_eq_right hf] at h3; have hf0 : eqF = 0#32 := Classical.not_not.mp hf; subst hf0
      sym => fsteps; ftactic => exact hBack m3 h3
  · have hultF : i.ult numEntries = false := by simp [BitVec.ult, hilt]
    have hdrop : es.drop i.toNat = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hdrop] at hcur; dsimp only [lkSfV2Nb5TableFindLoopSpec] at hcur
    sym => fsteps

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkSfV2NbVerifyExpTySpec
#assert_std3 lkSfV2NbVerifyExpTySpec_mono
#assert_std3 lk_sf_v2_nb_verify_exp_ty_wp
#assert_std3 lkSfV2NbCheckProofSpec
#assert_std3 lkSfV2NbCheckProofSpec_mono
#assert_std3 lk_sf_v2_nb_check_proof_wp
#assert_std3 lk_sf_v2_nb_cb_gates_wp
#assert_std3 lkSfV2NativeBinCbSpec
#assert_std3 lkSfV2NativeBinCbSpec_mono
#assert_std3 lk_sf_v2_native_bin_cb_wp
#assert_std3 lkSfV2IsBaMkNameSpec
#assert_std3 lkSfV2IsBaMkNameSpec_mono
#assert_std3 lk_sf_v2_is_ba_mk_name_wp
#assert_std3 lkSfV2Nb5TableFindLoopSpec
#assert_std3 lkSfV2Nb5TableFindSpec
#assert_std3 lkSfV2Nb5TableFindLoopSpec_mono
#assert_std3 lkSfV2Nb5TableFindSpec_mono
#assert_std3 lk_sf_v2_nb5_table_find_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeNb5Wp
