/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.WPGen
public import LeanQbe.T.Rodata
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.CT.SmoothCTAlloc
public import LeanQbe.T.Examples.Crypto.Tls13.Spec
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord.bssl_tls_open_record
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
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
# Reverse-Unpadding Constant-Time Proofs & Concrete AES-128-GCM Witnesses for `bssl_tls_open_record`
(`Proofs.Ssl.TlsRecord.bssl_tls_open_record_ct`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
open scoped LeanQbe.T.FC

/-! ## 1. Reverse-Unpadding Constant-Time Security (`ObsSem.ct` & `IsSmoothCTAlloc`) -/

private theorem load_byte_off_mem (p : BitVec 64) (bs : List UInt8) (len off : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = len) (hfit : off < len)
    (hmax : len < 2 ^ 64) (hm : (Eq (bs.At p) ⋆ R) m) :
    loadVal m i8 (p + BitVec.ofNat 64 off) = some (bs[off]'(by omega)).toBitVec := by
  have hf := sep_slice_focus p bs len off 1 R m hlen (by omega) hmax hm
  have hbyte : (bs.drop off).take 1 = Int.toBytes 1 (bs[off]'(by omega)).toBitVec.toInt := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero, toBytes_1_bv8]
    simp
  rw [hbyte] at hf
  simpa [BitVec.ofInt_toInt] using loadVal_toBytes_bits (by decide : (Ty.bits 8).bytes ≤ 2 ^ 64) hf

/-- `bssl_tls_open_record` lowers exclusively to hardware DOIT / `FEAT_DIT`-safe instructions. -/
public theorem bssl_tls_open_record_doit :
    tflatIsDoitSafe (reifyFunc bssl_tls_open_record_body) = true := by t_kernel_rfl

/-- Deterministic `SemExt.LeakTrace` of the reverse-unpadding scan in `bssl_tls_open_record`. -/
@[expose] public def bsslUnpadRevLoopLeak (innerBuf : BitVec 64) (innerLen : Nat) :
    SemExt.LeakTrace :=
  (List.range innerLen).flatMap (fun rev =>
    [.branch true, .load i8 (innerBuf + BitVec.ofNat 64 (innerLen - 1 - rev))]) ++ [.branch false]

/-- Deterministic `CT.LeakTrace` of `bsslUnpadRevScanFunc` for `Func.IsSmoothCTAlloc`. -/
@[expose] public def bsslUnpadRevLoopLeakAlloc (innerBuf : BitVec 64) (innerLen : Nat) :
    CT.LeakTrace :=
  (List.range innerLen).flatMap (fun rev =>
    [.branch true, .load i8 (innerBuf + BitVec.ofNat 64 (innerLen - 1 - rev))]) ++
  [.branch false, .retFn]

/-- Closed `Func` packaging the exact reverse-unpadding scan AST in `bssl_tls_open_record_body`. -/
@[expose] public def bsslUnpadRevScanFunc : Func [i64, i64] [i64, i64, i8] :=
  fun _ _ (innerBuf, innerLen, ()) =>
    bsslUnpadRevLoopExpr innerBuf innerLen fun f fi ft => .ret (.var f, .var fi, .var ft, ())

public theorem wpGenRo_ct_bssl_unpad_rev_loop {ro : RoState} {Γ : WpEnvG SemExt.LeakTrace}
    {Ψ : CodeSpecEnvG SemExt.LeakTrace} {rs : List Ty} {Q : PostG SemExt.LeakTrace rs}
    {X : XPostG SemExt.LeakTrace} {innerBuf innerLen : BitVec 64} {inner : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : SemExt.LeakTrace}
    {k : Val i64 → Val i64 → Val i8 → Expr Val (ContG SemExt.LeakTrace) rs}
    (hlen : inner.length = innerLen.toNat) (hm : (bytes innerBuf inner ⋆ R) m)
    (hk :
      let (f, fi, ft) := encodeUnpadState (Tls13.tls13UnpadRevLoop inner inner.length (false, 0, 0))
      ((f = 0#64 ∧ Spec.tls13UnpadScanBssl inner = none) ∨
       (f = 1#64 ∧ fi.toNat < inner.length ∧
        Spec.tls13UnpadScanBssl inner = some (inner.take fi.toNat, UInt8.ofBitVec ft))) →
      wpGenRo ro ObsSem.ct Γ Ψ Q X (k f fi ft) m
        (tr₀ ++ bsslUnpadRevLoopLeak innerBuf innerLen.toNat)) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (bsslUnpadRevLoopExpr innerBuf innerLen k) m tr₀ := by
  have hinLt : inner.length < 2 ^ 64 := hlen ▸ innerLen.isLt
  dsimp only [bsslUnpadRevLoopExpr]; refine ⟨rfl, rfl, ?_⟩
  let stepEv : Nat → SemExt.LeakTrace := fun r =>
    [.branch true, .load i8 (innerBuf + BitVec.ofNat 64 (inner.length - 1 - r))]
  refine Proofs.Lib.Base.wpGenRo_loop1 (S := ObsSem.ct) (ts := [i64, i64, i8, i64])
    (bsslUnpadRevLoopBody innerBuf innerLen k)
    (fun J => .jump J (.imm 0, .imm 0, .var (BitVec.setWidth 8 0#32),
      .var (BitVec.signExtend 64 0#32), ())) (fun ml tr => m = ml ∧ tr₀ = tr)
    (fun n xs ml tr => m = ml ∧ xs.2.2.2.1.toNat ≤ inner.length ∧
      n = inner.length - xs.2.2.2.1.toNat ∧
      (xs.1, xs.2.1, xs.2.2.1) = encodeUnpadState (unpadStAt inner xs.2.2.2.1.toNat) ∧
      tr = tr₀ ++ (List.range xs.2.2.2.1.toNat).flatMap stepEv) ?_ ?_ ⟨rfl, rfl⟩
  · rintro J n ⟨f, fi, ft, rev, ⟨⟩⟩ ml tr ih ⟨rfl, hrevLe, hn, hstEq, rfl⟩
    dsimp only at hrevLe hn hstEq
    dsimp only [bsslUnpadRevLoopBody, wpGenRo, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
      liftCmp, CmpOp.evalBits, i8, i32, i64, ObsSem.ct]
    refine ⟨rfl, fun hltB => ?_, fun hgeB => ?_⟩
    · have hrevLt : rev.toNat < innerLen.toNat := by simpa [BitVec.ult] using hltB
      obtain ⟨hidx, hrev1, hstep⟩ := unpad_rev_step hlen hrevLt hstEq
      have hidxLt : inner.length - 1 - rev.toNat < inner.length := by omega
      have hld : loadVal (roLoadMem ro.mem m) i8 (innerBuf + (innerLen - 1#64 - rev)) =
          some (inner.getD (inner.length - 1 - rev.toNat) 0).toBitVec := by
        rw [show innerLen - 1#64 - rev = BitVec.ofNat 64 (inner.length - 1 - rev.toNat) from hidx]
        have h := load_byte_off_ro ro innerBuf inner inner.length (inner.length - 1 - rev.toNat)
          R m rfl hidxLt hinLt hm
        rwa [list_getD_eq_getElem inner _ 0 hidxLt]
      refine ⟨rfl, rfl, rfl, (inner.getD (inner.length - 1 - rev.toNat) 0).toBitVec, hld,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, ?_⟩
      rw [sext64_63_mod64]
      refine ih (inner.length - (rev.toNat + 1)) _ m _ (by omega)
        ⟨rfl, by dsimp only; rw [hrev1]; omega, by dsimp only; rw [hrev1], hstep, ?_⟩
      dsimp only; rw [hrev1, List.range_succ, List.flatMap_append, List.flatMap_singleton, hidx,
        show BitVec.ult rev innerLen = true from hltB]
      simp only [stepEv, i8, List.append_assoc, List.cons_append, List.nil_append]
    · have hge : innerLen.toNat ≤ rev.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not] at hgeB; omega
      have hrevEq : rev.toNat = inner.length := by omega
      have hfin : unpadStAt inner inner.length =
          Tls13.tls13UnpadRevLoop inner inner.length (false, 0, 0) := by
        simpa [Nat.sub_self, Tls13.tls13UnpadRevLoop] using
          unpadStAt_shift inner inner.length (Nat.le_refl _)
      rw [hrevEq, hfin] at hstEq
      rcases Prod.mk.inj hstEq with ⟨rfl, hrest⟩; rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
      rw [show BitVec.ult rev innerLen = false from hgeB, hrevEq,
        show tr₀ ++ (List.range inner.length).flatMap stepEv ++ [.branch false] =
          tr₀ ++ bsslUnpadRevLoopLeak innerBuf innerLen.toNat by
            rw [← hlen]; simp only [bsslUnpadRevLoopLeak, stepEv, List.append_assoc]]
      exact hk (unpad_final_disj inner hinLt)
  · rintro J hJ _ _ ⟨rfl, rfl⟩
    refine hJ inner.length (0#64, 0#64, BitVec.setWidth 8 0#32, BitVec.signExtend 64 0#32, ()) m tr₀
      ⟨rfl, by rw [bv64_signExtend_zero]; exact Nat.zero_le _, by rw [bv64_signExtend_zero]; simp,
       by rw [bv64_signExtend_zero]; rfl, by rw [bv64_signExtend_zero]; simp⟩

public theorem bssl_unpad_rev_scan_is_ct (Γ : WpEnvG SemExt.LeakTrace) :
    Func.IsCT Γ bsslUnpadRevScanFunc
      (fun (pub : BitVec 64 × BitVec 64) (_ : List UInt8 × Mem 64) => (pub.1, pub.2, ()))
      (fun _ sec => sec.2)
      (fun pub sec => sec.1.length = pub.2.toNat ∧ (bytes pub.1 sec.1 ⋆ fun _ => True) sec.2)
      (fun pub => bsslUnpadRevLoopLeak pub.1 pub.2.toNat) := by
  rintro ⟨innerBuf, innerLen⟩ ⟨inner, m⟩ tr₀ ⟨hlen, hm⟩; dsimp only at hlen hm
  have hinLt : inner.length < 2 ^ 64 := hlen ▸ innerLen.isLt
  dsimp only [Func.wpGen, bsslUnpadRevScanFunc, bsslUnpadRevLoopExpr]; refine ⟨rfl, rfl, ?_⟩
  let stepEv : Nat → SemExt.LeakTrace := fun r =>
    [.branch true, .load i8 (innerBuf + BitVec.ofNat 64 (inner.length - 1 - r))]
  intro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  have hrec : ∀ n xs ml tr,
      (m = ml ∧ xs.2.2.2.1.toNat ≤ inner.length ∧ n = inner.length - xs.2.2.2.1.toNat ∧
        (xs.1, xs.2.1, xs.2.2.1) = encodeUnpadState (unpadStAt inner xs.2.2.2.1.toNat) ∧
        tr = tr₀ ++ (List.range xs.2.2.2.1.toNat).flatMap stepEv) → J xs ml tr := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro ⟨f, fi, ft, rev, ⟨⟩⟩ ml tr ⟨rfl, hrevLe, hn, hstEq, rfl⟩
      dsimp only at hrevLe hn hstEq; apply hJ
      dsimp only [bsslUnpadRevLoopBody, wpGen, Op.wp, OpCode.wp, vals, Arg.val, lift1,
        lift2, liftCmp, CmpOp.evalBits, i8, i32, i64, ObsSem.ct]
      refine ⟨rfl, fun hltB => ?_, fun hgeB => ?_⟩
      · have hrevLt : rev.toNat < innerLen.toNat := by simpa [BitVec.ult] using hltB
        obtain ⟨hidx, hrev1, hstep⟩ := unpad_rev_step hlen hrevLt hstEq
        have hidxLt : inner.length - 1 - rev.toNat < inner.length := by omega
        have hld : loadVal m i8 (innerBuf + (innerLen - 1#64 - rev)) =
            some (inner.getD (inner.length - 1 - rev.toNat) 0).toBitVec := by
          rw [show innerLen - 1#64 - rev = BitVec.ofNat 64 (inner.length - 1 - rev.toNat) from hidx]
          have h := load_byte_off_mem innerBuf inner inner.length (inner.length - 1 - rev.toNat)
            (fun _ => True) m rfl hidxLt hinLt hm
          rwa [list_getD_eq_getElem inner _ 0 hidxLt]
        refine ⟨rfl, rfl, rfl, (inner.getD (inner.length - 1 - rev.toNat) 0).toBitVec, hld,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, ?_⟩
        rw [sext64_63_mod64]
        refine ih (inner.length - (rev.toNat + 1)) (by omega) _ m _
          ⟨rfl, by dsimp only; rw [hrev1]; omega, by dsimp only; rw [hrev1], hstep, ?_⟩
        dsimp only; rw [hrev1, List.range_succ, List.flatMap_append, List.flatMap_singleton, hidx,
          show BitVec.ult rev innerLen = true from hltB]
        simp only [stepEv, i8, List.append_assoc, List.cons_append, List.nil_append]
      · have hge : innerLen.toNat ≤ rev.toNat := by
          simp only [BitVec.ult, decide_eq_false_iff_not] at hgeB; omega
        rw [show BitVec.ult rev innerLen = false from hgeB, show rev.toNat = inner.length by omega,
          ← hlen]; simp only [bsslUnpadRevLoopLeak, stepEv, List.append_assoc]
  exact hrec inner.length (0#64, 0#64, BitVec.setWidth 8 0#32, BitVec.signExtend 64 0#32, ()) m tr₀
    ⟨rfl, by rw [bv64_signExtend_zero]; exact Nat.zero_le _, by rw [bv64_signExtend_zero]; simp,
     by rw [bv64_signExtend_zero]; rfl, by rw [bv64_signExtend_zero]; simp⟩

public theorem bssl_unpad_rev_scan_smooth_ct (Γ : WpEnvG CT.AllocWorld) :
    Func.IsSmoothCTAlloc .portable Γ bsslUnpadRevScanFunc
      (fun (pub : BitVec 64 × BitVec 64) (_ : List UInt8 × Mem 64) => (pub.1, pub.2, ()))
      (fun _ sec => sec.2)
      (fun pub sec => sec.1.length = pub.2.toNat ∧ (bytes pub.1 sec.1 ⋆ fun _ => True) sec.2)
      (fun _ sec rets m' =>
        m' = sec.2 ∧
        let (f, fi, ft) :=
          encodeUnpadState (Tls13.tls13UnpadRevLoop sec.1 sec.1.length (false, 0, 0))
        rets = (f, fi, ft, ()))
      (fun _ => 0)
      (fun pub _ => bsslUnpadRevLoopLeakAlloc pub.1 pub.2.toNat) := by
  rintro ⟨innerBuf, innerLen⟩ ⟨inner, m⟩ tr₀ bs₀ ⟨hlen, hm⟩; dsimp only at hlen hm
  have hinLt : inner.length < 2 ^ 64 := hlen ▸ innerLen.isLt
  dsimp only [Func.wpCtAlloc, Func.wpGen, bsslUnpadRevScanFunc, bsslUnpadRevLoopExpr]
  change wpGen (ObsSem.ctAlloc .portable) Γ _ _
    (loop1 (bsslUnpadRevLoopBody innerBuf innerLen fun f fi ft =>
      .ret (rs := [i64, i64, i8]) (Arg.var f, Arg.var fi, Arg.var ft, ()))
      (fun J => .jump J (.imm 0, .imm 0, .var (BitVec.setWidth 8 0#32),
        .var (BitVec.signExtend 64 0#32), ()))) m (((tr₀ ++ []) ++ []), bs₀)
  rw [List.append_nil, List.append_nil]
  let stepEv : Nat → CT.LeakTrace := fun r =>
    [.branch true, .load i8 (innerBuf + BitVec.ofNat 64 (inner.length - 1 - r))]
  intro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  have hrec : ∀ n xs ml w,
      (m = ml ∧ xs.2.2.2.1.toNat ≤ inner.length ∧ n = inner.length - xs.2.2.2.1.toNat ∧
        (xs.1, xs.2.1, xs.2.2.1) = encodeUnpadState (unpadStAt inner xs.2.2.2.1.toNat) ∧
        w = (tr₀ ++ (List.range xs.2.2.2.1.toNat).flatMap stepEv, bs₀)) → J xs ml w := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro ⟨f, fi, ft, rev, ⟨⟩⟩ ml _ ⟨rfl, hrevLe, hn, hstEq, rfl⟩
      dsimp only at hrevLe hn hstEq; apply hJ
      dsimp only [bsslUnpadRevLoopBody, wpGen, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2,
        liftCmp, CmpOp.evalBits, i8, i32, i64, ObsSem.ctAlloc, ObsSem.prod,
        ObsSem.ctDefault, ObsSem.stackAllocBases, OpCode.leakEvents]
      refine ⟨fun hltB => ?_, fun hgeB => ?_⟩
      · have hrevLt : rev.toNat < innerLen.toNat := by simpa [BitVec.ult] using hltB
        obtain ⟨hidx, hrev1, hstep⟩ := unpad_rev_step hlen hrevLt hstEq
        have hidxLt : inner.length - 1 - rev.toNat < inner.length := by omega
        have hld : loadVal m i8 (innerBuf + (innerLen - 1#64 - rev)) =
            some (inner.getD (inner.length - 1 - rev.toNat) 0).toBitVec := by
          rw [show innerLen - 1#64 - rev = BitVec.ofNat 64 (inner.length - 1 - rev.toNat) from hidx]
          have h := load_byte_off_mem innerBuf inner inner.length (inner.length - 1 - rev.toNat)
            (fun _ => True) m rfl hidxLt hinLt hm
          rwa [list_getD_eq_getElem inner _ 0 hidxLt]
        refine ⟨(inner.getD (inner.length - 1 - rev.toNat) 0).toBitVec, hld, ?_⟩
        rw [sext64_63_mod64]
        refine ih (inner.length - (rev.toNat + 1)) (by omega) _ m _
          ⟨rfl, by dsimp only; rw [hrev1]; omega, by dsimp only; rw [hrev1], hstep, ?_⟩
        dsimp only; rw [hrev1, List.range_succ, List.flatMap_append, List.flatMap_singleton, hidx,
          show BitVec.ult rev innerLen = true from hltB]
        simp only [stepEv, i8, List.append_assoc, List.append_nil, List.cons_append,
          List.nil_append]
      · have hge : innerLen.toNat ≤ rev.toNat := by
          simp only [BitVec.ult, decide_eq_false_iff_not] at hgeB; omega
        have hrevEq : rev.toNat = inner.length := by omega
        have hfin : unpadStAt inner inner.length =
            Tls13.tls13UnpadRevLoop inner inner.length (false, 0, 0) := by
          simpa [Nat.sub_self, Tls13.tls13UnpadRevLoop] using
            unpadStAt_shift inner inner.length (Nat.le_refl _)
        rw [hrevEq, hfin] at hstEq
        rcases Prod.mk.inj hstEq with ⟨rfl, hrest⟩; rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
        refine ⟨⟨rfl, rfl⟩, [], by simp, rfl, ?_⟩
        rw [show BitVec.ult rev innerLen = false from hgeB, hrevEq, ← hlen]
        simp only [bsslUnpadRevLoopLeakAlloc, stepEv, List.append_assoc, List.append_nil,
          List.cons_append, List.nil_append]
  exact hrec inner.length (0#64, 0#64, BitVec.setWidth 8 0#32, BitVec.signExtend 64 0#32, ()) m _
    ⟨rfl, by rw [bv64_signExtend_zero]; exact Nat.zero_le _, by rw [bv64_signExtend_zero]; simp,
     by rw [bv64_signExtend_zero]; rfl, by rw [bv64_signExtend_zero]; simp⟩

public theorem bssl_unpad_rev_scan_noninterference (Γ_ct : WpEnvG SemExt.LeakTrace)
    (Γ_alloc : WpEnvG CT.AllocWorld) (innerBuf innerLen : BitVec 64)
    (inner₁ inner₂ : List UInt8) (m₁ m₂ : Mem 64)
    (hl₁ : inner₁.length = innerLen.toNat) (hl₂ : inner₂.length = innerLen.toNat)
    (hm₁ : (bytes innerBuf inner₁ ⋆ fun _ => True) m₁)
    (hm₂ : (bytes innerBuf inner₂ ⋆ fun _ => True) m₂) :
    (∃ L : SemExt.LeakTrace,
      bsslUnpadRevScanFunc.wpGen ObsSem.ct Γ_ct (innerBuf, innerLen, ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      bsslUnpadRevScanFunc.wpGen ObsSem.ct Γ_ct (innerBuf, innerLen, ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False)) ∧
    (∃ (k : Nat) (L : List (BitVec 64) → CT.LeakTrace), k = 0 ∧
      bsslUnpadRevScanFunc.wpCtAlloc .portable Γ_alloc (innerBuf, innerLen, ()) m₁ ([], [])
        (fun rets m' w' =>
          (m' = m₁ ∧ rets = (let (f, fi, ft) :=
              encodeUnpadState (Tls13.tls13UnpadRevLoop inner₁ inner₁.length (false, 0, 0))
            (f, fi, ft, ()))) ∧
          ∃ Δbs, w'.2 = [] ++ Δbs ∧ Δbs.length = k ∧ w'.1 = [] ++ L Δbs)
        (fun _ _ _ _ _ => False) ∧
      bsslUnpadRevScanFunc.wpCtAlloc .portable Γ_alloc (innerBuf, innerLen, ()) m₂ ([], [])
        (fun rets m' w' =>
          (m' = m₂ ∧ rets = (let (f, fi, ft) :=
              encodeUnpadState (Tls13.tls13UnpadRevLoop inner₂ inner₂.length (false, 0, 0))
            (f, fi, ft, ()))) ∧
          ∃ Δbs, w'.2 = [] ++ Δbs ∧ Δbs.length = k ∧ w'.1 = [] ++ L Δbs)
        (fun _ _ _ _ _ => False)) :=
  ⟨Func.ct_noninterference (bssl_unpad_rev_scan_is_ct Γ_ct)
     (pub := (innerBuf, innerLen)) (sec₁ := (inner₁, m₁)) (sec₂ := (inner₂, m₂))
     ⟨hl₁, hm₁⟩ ⟨hl₂, hm₂⟩,
   ⟨0, fun _ => bsslUnpadRevLoopLeakAlloc innerBuf innerLen.toNat, rfl,
    bssl_unpad_rev_scan_smooth_ct Γ_alloc (innerBuf, innerLen) (inner₁, m₁) [] [] ⟨hl₁, hm₁⟩,
    bssl_unpad_rev_scan_smooth_ct Γ_alloc (innerBuf, innerLen) (inner₂, m₂) [] [] ⟨hl₂, hm₂⟩⟩⟩

/-! ## 2. Concrete Non-Vacuous AES-128-GCM & CT Witnesses -/

@[expose] public def openWitnessAead (id : Nat) : EVP_AEAD :=
  { key_len := if id = 0 then 16#8 else 32#8
    nonce_len := 12#8, overhead := 16#8, max_tag_len := 16#8
    init := BitVec.ofNat 64 (0x80000 + id * 0x100)
    init_with_direction := 0#64
    cleanup := 0x80500#64
    openv := BitVec.ofNat 64 (0x90000 + id * 0x100)
    sealv := BitVec.ofNat 64 (0x91000 + id * 0x100)
    openv_detached := 0#64, get_iv := 0#64, tag_len := 0#64 }

@[expose] public noncomputable def openWitnessRo : RoState :=
  { addr := fun sym =>
      if sym = evpAeadSym .aes128GcmSha256 then some 0x10000#64
      else if sym = evpAeadSym .aes256GcmSha384 then some 0x10100#64
      else if sym = evpAeadSym .chacha20Poly1305Sha256 then some 0x10200#64
      else none
    codeAddr := fun _ => none
    mem := ((openWitnessAead 0).At 0x10000#64).union
      (((openWitnessAead 1).At 0x10100#64).union ((openWitnessAead 2).At 0x10200#64)) }

@[expose] public noncomputable def openWitnessEnv : Env := fun f as bs =>
  if h1 : f = "bssl_memzero_u8" ∧ as = [i64, i64] ∧ bs = [] then
    h1.2.1 ▸ h1.2.2 ▸ bsslMemzeroU8Spec
  else if h2 : f = "bssl_memcpy_u8" ∧ as = [i64, i64, i64] ∧ bs = [] then
    h2.2.1 ▸ h2.2.2 ▸ bsslMemcpyU8Spec openWitnessRo
  else if h3 : f = "rec_build_nonce" ∧ as = [i64, i64, i64] ∧ bs = [] then
    h3.2.1 ▸ h3.2.2 ▸ recBuildNonceSpec openWitnessRo
  else fun _ _ _ _ => False

@[expose] public noncomputable def openWitnessPsi : CodeSpecEnv :=
  fun fp as bs xs m Q X =>
    if h1 : fp = 0x80000#64 ∧ as = [i64, i64, i64, i64] ∧ bs = [i32] then
      bsslAeadAes128InitSpec openWitnessRo (h1.2.1 ▸ xs) m (fun r m' => Q (h1.2.2 ▸ r) m') X
    else if h2 : fp = 0x80100#64 ∧ as = [i64, i64, i64, i64] ∧ bs = [i32] then
      bsslAeadAes256InitSpec openWitnessRo (h2.2.1 ▸ xs) m (fun r m' => Q (h2.2.2 ▸ r) m') X
    else if h3 : fp = 0x80200#64 ∧ as = [i64, i64, i64, i64] ∧ bs = [i32] then
      bsslAeadChachaInitSpec openWitnessRo (h3.2.1 ▸ xs) m (fun r m' => Q (h3.2.2 ▸ r) m') X
    else if h4 : fp = 0x90000#64 ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
      bsslAeadAes128OpenvSpec openWitnessRo (h4.2.1 ▸ xs) m (fun r m' => Q (h4.2.2 ▸ r) m') X
    else if h5 : fp = 0x90100#64 ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
      bsslAeadAes256OpenvSpec openWitnessRo (h5.2.1 ▸ xs) m (fun r m' => Q (h5.2.2 ▸ r) m') X
    else if h6 : fp = 0x90200#64 ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
      bsslAeadChachaOpenvSpec openWitnessRo (h6.2.1 ▸ xs) m (fun r m' => Q (h6.2.2 ▸ r) m') X
    else if h7 : fp = 0x91000#64 ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
      bsslAeadAes128SealvSpec openWitnessRo (h7.2.1 ▸ xs) m (fun r m' => Q (h7.2.2 ▸ r) m') X
    else if h8 : fp = 0x91100#64 ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
      bsslAeadAes256SealvSpec openWitnessRo (h8.2.1 ▸ xs) m (fun r m' => Q (h8.2.2 ▸ r) m') X
    else if h9 : fp = 0x91200#64 ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
      bsslAeadChachaSealvSpec openWitnessRo (h9.2.1 ▸ xs) m (fun r m' => Q (h9.2.2 ▸ r) m') X
    else False

@[expose] public def openWitnessActx (key iv12 : List UInt8) (hiv : iv12.length = 12) :
    SSL_AEAD_CTX :=
  { cipher_id := 0x1301#16, version := 0x0304#16, secret_len := 16#8,
    fixed_nonce_len := 12#8, variable_nonce_len := 8#8, xor_fixed_nonce := 1#8, seq := 0#64,
    ctx := { aead := 0x10000#64, state := aeadStateWords key, tag_len := 16#8, _pad0 := 0#56 },
    fixed_nonce := bytesToC0Arr 12 iv12 hiv, _pad0 := 0#32 }

private theorem mem_At_disjoint_of_lt {a b : BitVec 64} {xs ys : List UInt8}
    (hab : a.toNat + xs.length ≤ b.toNat) (hb : b.toNat + ys.length < 2 ^ 64) :
    (xs.At a).inter (ys.At b) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro k hk
  rw [inter_eq, mem_inter_iff, mem_At_iff, mem_At_iff] at hk
  rcases hk with ⟨⟨i, hi, rfl⟩, ⟨j, hj, hEq⟩⟩
  have hNat := congrArg BitVec.toNat hEq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a.toNat + i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b.toNat + j < 2 ^ 64)] at hNat
  omega

private theorem mem_inter_union_l {a b c : Mem 64}
    (hac : a.inter c = ∅) (hbc : b.inter c = ∅) : (a.union b).inter c = ∅ := by
  rw [eq_empty_iff_forall_not_mem] at hac hbc ⊢; intro k hk
  rw [inter_eq, mem_inter_iff, union_eq, mem_union_iff] at hk
  rcases hk.1 with ha | hb
  · exact hac k (by rw [inter_eq, mem_inter_iff]; exact ⟨ha, hk.2⟩)
  · exact hbc k (by rw [inter_eq, mem_inter_iff]; exact ⟨hb, hk.2⟩)

private theorem open_witness_dispatch : EvpAeadDispatch openWitnessRo openWitnessPsi := by
  have hE0 := EVP_AEAD.toBytes_length (openWitnessAead 0)
  have hE1 := EVP_AEAD.toBytes_length (openWitnessAead 1)
  have hE2 := EVP_AEAD.toBytes_length (openWitnessAead 2)
  have hd01 : ((openWitnessAead 0).At 0x10000#64).inter ((openWitnessAead 1).At 0x10100#64) = ∅ :=
    mem_At_disjoint_of_lt (by rw [hE0]; decide) (by rw [hE1]; decide)
  have hd02 : ((openWitnessAead 0).At 0x10000#64).inter ((openWitnessAead 2).At 0x10200#64) = ∅ :=
    mem_At_disjoint_of_lt (by rw [hE0]; decide) (by rw [hE2]; decide)
  have hd12 : ((openWitnessAead 1).At 0x10100#64).inter ((openWitnessAead 2).At 0x10200#64) = ∅ :=
    mem_At_disjoint_of_lt (by rw [hE1]; decide) (by rw [hE2]; decide)
  have hroAll : (Eq ((openWitnessAead 0).At 0x10000#64) ⋆
      Eq ((openWitnessAead 1).At 0x10100#64) ⋆
      Eq ((openWitnessAead 2).At 0x10200#64)) openWitnessRo.mem := by
    have h12 : (Eq ((openWitnessAead 1).At 0x10100#64) ⋆ Eq ((openWitnessAead 2).At 0x10200#64))
        (((openWitnessAead 1).At 0x10100#64).union ((openWitnessAead 2).At 0x10200#64)) :=
      sep_iff.mpr ⟨_, _, rfl, hd12, rfl, rfl⟩
    have h012 : (Eq ((openWitnessAead 0).At 0x10000#64) ⋆
        (Eq ((openWitnessAead 1).At 0x10100#64) ⋆ Eq ((openWitnessAead 2).At 0x10200#64)))
        openWitnessRo.mem :=
      sep_iff.mpr ⟨_, _, rfl, disjoint_symm (mem_inter_union_l (disjoint_symm hd01)
        (disjoint_symm hd02)), rfl, h12⟩
    fperm h012
  refine ⟨⟨0x10000#64, openWitnessAead 0, _, by simp [openWitnessRo, evpAeadSym], by decide,
      by fperm hroAll,
      fun _ _ _ _ h => by simp [openWitnessPsi, openWitnessAead]; exact h,
      fun _ _ _ _ h => by simp [openWitnessPsi, openWitnessAead]; exact h,
      fun _ _ _ _ h => by simp [openWitnessPsi, openWitnessAead]; exact h⟩,
    ⟨0x10100#64, openWitnessAead 1, _, by simp [openWitnessRo, evpAeadSym], by decide,
      by fperm hroAll,
      fun _ _ _ _ h => by simp [openWitnessPsi, openWitnessAead]; exact h,
      fun _ _ _ _ h => by simp [openWitnessPsi, openWitnessAead]; exact h,
      fun _ _ _ _ h => by simp [openWitnessPsi, openWitnessAead]; exact h⟩,
    ⟨0x10200#64, openWitnessAead 2, _, by simp [openWitnessRo, evpAeadSym], by decide,
      by fperm hroAll,
      fun _ _ _ _ h => by simp [openWitnessPsi, openWitnessAead]; exact h,
      fun _ _ _ _ h => by simp [openWitnessPsi, openWitnessAead]; exact h,
      fun _ _ _ _ h => by simp [openWitnessPsi, openWitnessAead]; exact h⟩⟩

private theorem open_witness_env_ok :
    openWitnessEnv.Has "bssl_memzero_u8" bsslMemzeroU8Spec ∧
    openWitnessEnv.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec openWitnessRo) ∧
    openWitnessEnv.Has "rec_build_nonce" (recBuildNonceSpec openWitnessRo) :=
  ⟨fun _ _ _ _ h => by simp [openWitnessEnv]; exact h,
   fun _ _ _ _ h => by simp [openWitnessEnv]; exact h,
   fun _ _ _ _ h => by simp [openWitnessEnv]; exact h⟩

private theorem open_witness_mem_exists (actx : SSL_AEAD_CTX) (recBs outPtOld : List UInt8)
    (hrec : recBs.length ≤ 4096) (hout : outPtOld.length ≤ 4096) :
    ∃ m0 : Mem 64,
      (Eq (actx.At 0x20000#64) ⋆ Eq (recBs.At 0x30000#64) ⋆ Eq (outPtOld.At 0x40000#64) ⋆
        cell64 0x50000#64 0#64 ⋆ cell (t := i8) 0x60000#64 0#8 ⋆ emp) m0 ∧
      m0.inter openWitnessRo.mem = ∅ := by
  have hA := SSL_AEAD_CTX.toBytes_length actx
  have hE0 := EVP_AEAD.toBytes_length (openWitnessAead 0)
  have hE1 := EVP_AEAD.toBytes_length (openWitnessAead 1)
  have hE2 := EVP_AEAD.toBytes_length (openWitnessAead 2)
  let mA := actx.toBytes.At 0x20000#64; let mR := recBs.At 0x30000#64
  let mO := outPtOld.At 0x40000#64
  let mL := (Int.toBytes 8 (0#64 : BitVec 64).toInt).At 0x50000#64
  let mT := (Int.toBytes 1 (0#8 : BitVec 8).toInt).At 0x60000#64
  have hLlen : (Int.toBytes 8 (0#64 : BitVec 64).toInt).length = 8 := Int.toBytes_length _ _
  have hTlen : (Int.toBytes 1 (0#8 : BitVec 8).toInt).length = 1 := Int.toBytes_length _ _
  have hd_LT : mL.inter mT = ∅ :=
    mem_At_disjoint_of_lt (by rw [hLlen]; decide) (by rw [hTlen]; decide)
  have hd_OL : mO.inter mL = ∅ := mem_At_disjoint_of_lt (by simp; omega) (by rw [hLlen]; decide)
  have hd_OT : mO.inter mT = ∅ := mem_At_disjoint_of_lt (by simp; omega) (by rw [hTlen]; decide)
  have hd_RO : mR.inter mO = ∅ := mem_At_disjoint_of_lt (by simp; omega) (by simp; omega)
  have hd_RL : mR.inter mL = ∅ := mem_At_disjoint_of_lt (by simp; omega) (by rw [hLlen]; decide)
  have hd_RT : mR.inter mT = ∅ := mem_At_disjoint_of_lt (by simp; omega) (by rw [hTlen]; decide)
  have hd_AR : mA.inter mR = ∅ := mem_At_disjoint_of_lt (by rw [hA]; decide) (by simp; omega)
  have hd_AO : mA.inter mO = ∅ := mem_At_disjoint_of_lt (by rw [hA]; decide) (by simp; omega)
  have hd_AL : mA.inter mL = ∅ := mem_At_disjoint_of_lt (by rw [hA]; decide) (by rw [hLlen]; decide)
  have hd_AT : mA.inter mT = ∅ := mem_At_disjoint_of_lt (by rw [hA]; decide) (by rw [hTlen]; decide)
  have hdRoOf : ∀ {p : BitVec 64} {xs : List UInt8},
      0x20000 ≤ p.toNat → p.toNat + xs.length < 2 ^ 64 → (xs.At p).inter openWitnessRo.mem = ∅ :=
    fun {p xs} hp hlt => by
      dsimp only [openWitnessRo]
      exact disjoint_symm (mem_inter_union_l
        (mem_At_disjoint_of_lt (by rw [hE0]; simp; omega) hlt)
        (mem_inter_union_l
          (mem_At_disjoint_of_lt (by rw [hE1]; simp; omega) hlt)
          (mem_At_disjoint_of_lt (by rw [hE2]; simp; omega) hlt)))
  have hAR : (Eq (actx.At 0x20000#64) ⋆ Eq (recBs.At 0x30000#64)) (mA.union mR) :=
    sep_iff.mpr ⟨mA, mR, rfl, hd_AR, rfl, rfl⟩
  have hARO : (Eq (actx.At 0x20000#64) ⋆ Eq (recBs.At 0x30000#64) ⋆ Eq (outPtOld.At 0x40000#64))
      ((mA.union mR).union mO) :=
    sep_iff.mpr ⟨mA.union mR, mO, rfl, mem_inter_union_l hd_AO hd_RO, hAR, rfl⟩
  have hAROL : (Eq (actx.At 0x20000#64) ⋆ Eq (recBs.At 0x30000#64) ⋆ Eq (outPtOld.At 0x40000#64) ⋆
      cell64 0x50000#64 0#64) (((mA.union mR).union mO).union mL) :=
    sep_iff.mpr ⟨(mA.union mR).union mO, mL, rfl,
      mem_inter_union_l (mem_inter_union_l hd_AL hd_RL) hd_OL, hARO, by rw [cell64_eq_bytes]; rfl⟩
  have hAROLT : (Eq (actx.At 0x20000#64) ⋆ Eq (recBs.At 0x30000#64) ⋆ Eq (outPtOld.At 0x40000#64) ⋆
      cell64 0x50000#64 0#64 ⋆ cell (t := i8) 0x60000#64 0#8 ⋆ emp)
      ((((mA.union mR).union mO).union mL).union mT) := by
    rw [sep_emp]
    exact sep_iff.mpr ⟨((mA.union mR).union mO).union mL, mT, rfl,
      mem_inter_union_l (mem_inter_union_l (mem_inter_union_l hd_AT hd_RT) hd_OT) hd_LT,
      hAROL, by rw [cell_i8_eq_bytes]; rfl⟩
  exact ⟨((((mA.union mR).union mO).union mL).union mT), hAROLT,
    mem_inter_union_l (mem_inter_union_l (mem_inter_union_l (mem_inter_union_l
      (hdRoOf (by decide) (by rw [hA]; decide))
      (hdRoOf (by decide) (by simp; omega)))
      (hdRoOf (by decide) (by simp; omega)))
      (hdRoOf (by decide) (by rw [hLlen]; decide)))
      (hdRoOf (by decide) (by rw [hTlen]; decide))⟩

private theorem open_witness_inv (key iv : List UInt8)
    (hk : key.length = 16) (hiv : iv.length = 12) :
    SslAeadCtxInv openWitnessRo (openWitnessActx key iv hiv) .aes128GcmSha256 ⟨key, iv⟩ 0 := by
  dsimp only [SslAeadCtxInv, openWitnessActx, openWitnessRo, evpAeadSym]
  exact ⟨hk, hiv, by simp, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    c0ArrToBytes_aeadStateWords (by omega), c0ArrToBytes_bytesToC0Arr 12 iv hiv⟩

/-- Concrete non-vacuous witness #1: valid padded AES-128-GCM TLS 1.3 record (`[0x41, 0x42]`,
`ctype = 0x17`, `3` trailing zero padding bytes) opens via `Func.wpRoInd`, returning `1`. -/
public theorem bssl_tls_open_record_valid_padded_nonvacuous :
    let key := List.replicate 16 (0x11 : UInt8)
    let iv := List.replicate 12 (0x22 : UInt8)
    let keys : Tls13TrafficKeys := ⟨key, iv⟩
    let recBs := Tls13.tls13RecordSeal .aes128GcmSha256 keys 0 [0x41, 0x42] 0x17 3
    let actx := openWitnessActx key iv List.length_replicate
    Spec.tlsRecordOpenBssl .aes128GcmSha256 keys 0 recBs = .ok [0x41, 0x42] 0x17 ∧
    Spec.tlsRecordOpenBsslWire .aes128GcmSha256 keys 0 recBs = .ok [0x41, 0x42] 0x17 ∧
    ∃ m0 : Mem 64,
      Func.wpRoInd openWitnessRo openWitnessEnv openWitnessPsi bssl_tls_open_record_body
        (0x20000#64, 0x30000#64, 27#64, 0x40000#64, 0x50000#64, 0x60000#64, ()) m0
        (fun r m' => r = (1#64, ()) ∧
          (Eq ((actx.set_seq 1#64).At 0x20000#64) ⋆ Eq ([0x41, 0x42].At 0x40000#64) ⋆
            cell64 0x50000#64 2#64 ⋆ cell (t := i8) 0x60000#64 0x17#8 ⋆
            Eq (recBs.At 0x30000#64) ⋆ emp) m')
        (fun _ _ _ _ => False) := by
  intro key iv keys recBs actx
  have hspec : Spec.tlsRecordOpenBssl .aes128GcmSha256 keys 0 recBs = .ok [0x41, 0x42] 0x17 :=
    Spec.tlsRecordOpenBssl_seal_roundtrip .aes128GcmSha256 keys 0 (by decide) [0x41, 0x42] 0x17 3
      (by decide) (by decide) (fun h => by rcases h with h | h <;> cases h)
      (by simp [tls13MaxInnerPlainLen]) recBs rfl
  let ctTag := Tls13.tls13AeadSeal .aes128GcmSha256 key (Tls13.tls13RecordNonce iv 0)
    (Tls13.tls13RecordAad 22) (Tls13.tls13PackInnerPlaintext [0x41, 0x42] 0x17 3)
  have hctL : ctTag.length = 22 := by
    dsimp only [ctTag]; rw [Tls13.tls13AeadSeal_length, Tls13.tls13PackInnerPlaintext_length]; rfl
  have hrecEq : recBs = 0x17 :: 0x03 :: 0x03 :: 0x00 :: 0x16 :: ctTag := rfl
  have hwire : Spec.tlsRecordOpenBsslWire .aes128GcmSha256 keys 0 recBs =
      .ok [0x41, 0x42] 0x17 := by
    rw [hrecEq, ← bsslOpenOutcome_eq_tlsRecordOpenBsslWire .aes128GcmSha256 keys 0 0x00 0x16 ctTag
      (by simpa using hctL) (by decide) (by decide),
      bsslOpenOutcome_eq_tlsRecordOpenBssl .aes128GcmSha256 keys 0 0x00 0x16 ctTag
        (by simpa using hctL) (by decide) (by decide)]
    exact hspec
  obtain ⟨m0, hm0, hdisj⟩ := open_witness_mem_exists actx recBs [0, 0]
    (by rw [hrecEq]; simp [hctL]) (by decide)
  refine ⟨hspec, hwire, m0, ?_⟩
  refine bssl_tls_open_record_refines_spec openWitnessRo openWitnessEnv openWitnessPsi
    open_witness_env_ok.1 open_witness_env_ok.2.1 open_witness_env_ok.2.2 open_witness_dispatch
    (b3 := 0x00) (b4 := 0x16) (rest := ctTag)
    (by dsimp only [actx, openWitnessActx]; decide)
    (open_witness_inv key iv List.length_replicate List.length_replicate)
    (by simpa using hctL) (by decide) (by decide)
    (by rw [← hrecEq]; fperm hm0) hdisj ?_
  rw [show UInt64.ofBitVec actx.seq = 0 from rfl, ← hrecEq, hspec]
  refine ⟨Eq (recBs.At 0x30000#64) ⋆ emp, ?_, fun m' hm' => ⟨rfl, by
    rw [show (openWitnessActx key iv List.length_replicate).seq + 1#64 = 1#64 from rfl] at hm'
    fperm hm'⟩⟩
  have h1 : (region 0x40000#64 2 ⋆ region 0x50000#64 8 ⋆ region 0x60000#64 1 ⋆
      Eq (actx.At 0x20000#64) ⋆ Eq (recBs.At 0x30000#64) ⋆ emp) m0 := by framecalc using hm0
  fperm h1

/-- Concrete non-vacuous witness #2: authenticated AES-128-GCM all-zero inner plaintext returns
`DECRYPT_ERROR = -51` via `Func.wpRoInd` with caller memory untouched. -/
public theorem bssl_tls_open_record_all_zero_decrypt_error_nonvacuous :
    let key := List.replicate 16 (0x11 : UInt8)
    let iv := List.replicate 12 (0x22 : UInt8)
    let keys : Tls13TrafficKeys := ⟨key, iv⟩
    let recBs := Tls13.tls13RecordSeal .aes128GcmSha256 keys 0 [] 0x00 3
    Spec.tlsRecordOpenBssl .aes128GcmSha256 keys 0 recBs = .err sslAdDecryptError ∧
    ∃ m0 : Mem 64,
      Func.wpRoInd openWitnessRo openWitnessEnv openWitnessPsi bssl_tls_open_record_body
        (0x20000#64, 0x30000#64, 25#64, 0x40000#64, 0x50000#64, 0x60000#64, ()) m0
        (fun r m' => r = (-51#64, ()) ∧ m' = m0) (fun _ _ _ _ => False) := by
  intro key iv keys recBs
  let actx := openWitnessActx key iv List.length_replicate
  have hspec : Spec.tlsRecordOpenBssl .aes128GcmSha256 keys 0 recBs = .err sslAdDecryptError :=
    Spec.tlsRecordOpenBssl_all_zero_decrypt_error .aes128GcmSha256 keys 0 (by decide) 3
      (by simp [tls13MaxInnerPlainLen])
  let ctTag := Tls13.tls13AeadSeal .aes128GcmSha256 key (Tls13.tls13RecordNonce iv 0)
    (Tls13.tls13RecordAad 20) (Tls13.tls13PackInnerPlaintext [] 0x00 3)
  have hctL : ctTag.length = 20 := by
    dsimp only [ctTag]; rw [Tls13.tls13AeadSeal_length, Tls13.tls13PackInnerPlaintext_length]; rfl
  have hrecEq : recBs = 0x17 :: 0x03 :: 0x03 :: 0x00 :: 0x14 :: ctTag := rfl
  obtain ⟨m0, hm0, hdisj⟩ := open_witness_mem_exists actx recBs [0, 0]
    (by rw [hrecEq]; simp [hctL]) (by decide)
  refine ⟨hspec, m0, ?_⟩
  refine bssl_tls_open_record_refines_spec openWitnessRo openWitnessEnv openWitnessPsi
    open_witness_env_ok.1 open_witness_env_ok.2.1 open_witness_env_ok.2.2 open_witness_dispatch
    (b3 := 0x00) (b4 := 0x14) (rest := ctTag)
    (by dsimp only [actx, openWitnessActx]; decide)
    (open_witness_inv key iv List.length_replicate List.length_replicate)
    (by simpa using hctL) (by decide) (by decide)
    (by rw [← hrecEq]; fperm hm0) hdisj ?_
  rw [show UInt64.ofBitVec actx.seq = 0 from rfl, ← hrecEq, hspec]; exact ⟨by decide, rfl⟩

/-- Concrete non-vacuous witness #3: forged AES-128-GCM tag returns `BAD_RECORD_MAC = -20` via
`Func.wpRoInd` with caller memory untouched. -/
public theorem bssl_tls_open_record_bad_mac_nonvacuous :
    let key := List.replicate 16 (0x11 : UInt8)
    let iv := List.replicate 12 (0x22 : UInt8)
    let keys : Tls13TrafficKeys := ⟨key, iv⟩
    let aad : List UInt8 := [0x17, 0x03, 0x03, 0x00, 0x11]
    let nonce := Tls13.tls13RecordNonce iv 0
    let ct := (AesGcm.aes128GcmSeal key nonce aad [0x41]).1
    let expTag := (AesGcm.aes128GcmSeal key nonce aad [0x41]).2
    let badTag := (expTag.getD 0 0 ^^^ 1) :: expTag.drop 1
    let recBs := aad ++ (ct ++ badTag)
    Spec.tlsRecordOpenBssl .aes128GcmSha256 keys 0 recBs = .err sslAdBadRecordMac ∧
    ∃ m0 : Mem 64,
      Func.wpRoInd openWitnessRo openWitnessEnv openWitnessPsi bssl_tls_open_record_body
        (0x20000#64, 0x30000#64, 22#64, 0x40000#64, 0x50000#64, 0x60000#64, ()) m0
        (fun r m' => r = (-20#64, ()) ∧ m' = m0) (fun _ _ _ _ => False) := by
  intro key iv keys aad nonce ct expTag badTag recBs
  let actx := openWitnessActx key iv List.length_replicate
  have hCtL : ct.length = 1 := (AesGcm.aes128GcmSeal_lengths key nonce aad [0x41]).1
  have hExpL : expTag.length = 16 := (AesGcm.aes128GcmSeal_lengths key nonce aad [0x41]).2
  have hRestL : (ct ++ badTag).length = 17 := by simp [badTag, hCtL, hExpL]
  have hNeTag : (badTag == expTag) = false := by
    apply beq_false_of_ne; intro hEq
    cases hE : expTag with
    | nil => simp [hE] at hExpL
    | cons t0 tl =>
      have hhd : t0 ^^^ 1 = t0 := by
        have h1 : badTag.head? = expTag.head? := congrArg List.head? hEq
        simp only [badTag, hE, List.getD, List.getElem?_cons_zero, Option.getD_some,
          List.head?_cons, Option.some.injEq] at h1; exact h1
      have hneq : ∀ b : BitVec 8, b ^^^ 1#8 ≠ b := by decide
      exact hneq t0.toBitVec (congrArg UInt8.toBitVec hhd)
  have hAeadNone : Tls13.tls13AeadOpen .aes128GcmSha256 key nonce aad (ct ++ badTag) = none := by
    dsimp only [Tls13.tls13AeadOpen]
    rw [hRestL, ite_eq_right (by decide : ¬ (17 < 16)), show 17 - 16 = 1 from rfl,
      show (ct ++ badTag).take 1 = ct by rw [← hCtL, List.take_left],
      show (ct ++ badTag).drop 1 = badTag by rw [← hCtL, List.drop_left]]
    dsimp only [AesGcm.aes128GcmOpen]; dsimp only [expTag, ct, AesGcm.aes128GcmSeal] at hNeTag ⊢
    exact ite_eq_right (by rw [hNeTag]; decide)
  have hspec : Spec.tlsRecordOpenBssl .aes128GcmSha256 keys 0 recBs = .err sslAdBadRecordMac := by
    dsimp only [Spec.tlsRecordOpenBssl, recBs, aad, List.cons_append, List.nil_append]
    rw [show (0 : UInt8).toNat * 256 + (17 : UInt8).toNat = 17 from rfl, hRestL]
    simp only [ssl3RtApplicationData, tls13MaxWireCipherLen, bne_self_eq_false,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      show ¬ (17 > 16640) by decide, show ¬ (17 < 17) by decide,
      show ((0 : UInt64) == UInt64.ofNat (2 ^ 64 - 1)) = false by decide]
    dsimp only [keys]; dsimp only [nonce, aad] at hAeadNone; rw [hAeadNone]
  have hrecEq : recBs = 0x17 :: 0x03 :: 0x03 :: 0x00 :: 0x11 :: (ct ++ badTag) := rfl
  obtain ⟨m0, hm0, hdisj⟩ := open_witness_mem_exists actx recBs [0, 0]
    (by rw [hrecEq]; simp [hRestL]) (by decide)
  refine ⟨hspec, m0, ?_⟩
  refine bssl_tls_open_record_refines_spec openWitnessRo openWitnessEnv openWitnessPsi
    open_witness_env_ok.1 open_witness_env_ok.2.1 open_witness_env_ok.2.2 open_witness_dispatch
    (b3 := 0x00) (b4 := 0x11) (rest := ct ++ badTag)
    (by dsimp only [actx, openWitnessActx]; decide)
    (open_witness_inv key iv List.length_replicate List.length_replicate)
    (by simpa using hRestL) (by decide) (by decide)
    (by rw [← hrecEq]; fperm hm0) hdisj ?_
  rw [show UInt64.ofBitVec actx.seq = 0 from rfl, ← hrecEq, hspec]; exact ⟨by decide, rfl⟩

/-- Concrete non-vacuous witness #4: post-AEAD outer record type `0x16 ≠ 0x17` returns
`DECODE_ERROR = -50` via `Func.wpRoInd` with caller memory untouched. -/
public theorem bssl_tls_open_record_outer_type_decode_error_nonvacuous :
    let key := List.replicate 16 (0x11 : UInt8)
    let iv := List.replicate 12 (0x22 : UInt8)
    let keys : Tls13TrafficKeys := ⟨key, iv⟩
    let aad : List UInt8 := [0x16, 0x03, 0x03, 0x00, 0x12]
    let ctTag := Tls13.tls13AeadSeal .aes128GcmSha256 key (Tls13.tls13RecordNonce iv 0)
      aad [0x41, 0x17]
    let recBs := aad ++ ctTag
    bsslOpenOutcome .aes128GcmSha256 keys 0 recBs = .err sslAdDecodeError ∧
    ∃ m0 : Mem 64,
      Func.wpRoInd openWitnessRo openWitnessEnv openWitnessPsi bssl_tls_open_record_body
        (0x20000#64, 0x30000#64, 23#64, 0x40000#64, 0x50000#64, 0x60000#64, ()) m0
        (fun r m' => r = (-50#64, ()) ∧ m' = m0) (fun _ _ _ _ => False) := by
  intro key iv keys aad ctTag recBs
  let actx := openWitnessActx key iv List.length_replicate
  have hctL : ctTag.length = 18 := by dsimp only [ctTag]; rw [Tls13.tls13AeadSeal_length]; rfl
  have hopen : Tls13.tls13AeadOpen .aes128GcmSha256 key (Tls13.tls13RecordNonce iv 0) aad ctTag =
      some [0x41, 0x17] :=
    Tls13.tls13AeadOpen_seal_roundtrip .aes128GcmSha256 key _ aad [0x41, 0x17]
      (by simp [ChaChaPoly.aeadMaxPtLen])
  have houtErr : bsslOpenOutcome .aes128GcmSha256 keys 0 recBs = .err sslAdDecodeError := by
    dsimp only [bsslOpenOutcome, recBs, aad, List.cons_append, List.nil_append]
    rw [show (0 : UInt8).toNat * 256 + (18 : UInt8).toNat = 18 from rfl, hctL]
    simp only [bsslMaxEncryptedLen, tls13MaxInnerPlainLen, ssl3RtApplicationData,
      bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      show ¬ (18 > 16704) by decide, show ¬ (18 < 16) by decide,
      show ((0 : UInt64) == UInt64.ofNat (2 ^ 64 - 1)) = false by decide]
    dsimp only [keys]; dsimp only [aad] at hopen; rw [hopen]; rfl
  obtain ⟨m0, hm0, hdisj⟩ := open_witness_mem_exists actx recBs [0, 0]
    (by simp [recBs, aad, hctL]) (by decide)
  refine ⟨houtErr, m0, ?_⟩
  apply bssl_tls_open_record_wp openWitnessRo openWitnessEnv openWitnessPsi
    open_witness_env_ok.1 open_witness_env_ok.2.1 open_witness_env_ok.2.2 open_witness_dispatch
  dsimp only [bsslTlsOpenRecordSpec]; rw [ite_eq_right (by decide)]
  have hrecEq : recBs = 0x16 :: 0x03 :: 0x03 :: 0x00 :: 0x12 :: ctTag := rfl
  refine ⟨recBs, by rw [hrecEq]; simp [hctL], Or.inl ⟨_, by fperm hm0⟩, ?_⟩
  rw [hrecEq]; dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by simp [bsslMaxEncryptedLen]), ite_eq_right (by decide)]
  refine ⟨actx, _, by fperm hm0, ?_⟩
  rw [ite_eq_right (by dsimp only [actx, openWitnessActx]; decide), ite_eq_right (by decide)]
  obtain ⟨p, v, R_ro, hpAddr, _, hroV, _⟩ :=
    evpAeadDispatch_lookup open_witness_dispatch .aes128GcmSha256
  have hInv := open_witness_inv key iv List.length_replicate List.length_replicate
  have hpEq : actx.ctx.aead = p := Option.some.inj (hInv.2.2.1.symm.trans hpAddr)
  refine ⟨.aes128GcmSha256, keys, _, hInv, hdisj, ⟨v, R_ro, hpEq ▸ hroV⟩,
    by rw [← hrecEq]; fperm hm0, ?_⟩
  rw [show UInt64.ofBitVec actx.seq = 0 from rfl, ← hrecEq, houtErr]; exact ⟨by decide, rfl⟩

/-- Concrete non-vacuous CT witness #5: 6-byte inner plaintexts with distinct padding zero counts
(`4` zeros vs `1` zero vs `6` zeros) produce identical `SemExt.LeakTrace` and `CT.LeakTrace`. -/
public theorem bssl_unpad_rev_scan_ct_nonvacuous :
    let Γ_ct : WpEnvG SemExt.LeakTrace := ⟨fun _ _ _ _ _ _ _ _ => False⟩
    let Γ_al : WpEnvG CT.AllocWorld := ⟨fun _ _ _ _ _ _ _ _ => False⟩
    let p4 : List UInt8 := [0x41, 0x17, 0, 0, 0, 0]
    let p1 : List UInt8 := [0xde, 0xad, 0xbe, 0xef, 0x17, 0]
    let pz : List UInt8 := [0, 0, 0, 0, 0, 0]
    (∃ L : SemExt.LeakTrace,
      bsslUnpadRevScanFunc.wpGen ObsSem.ct Γ_ct (0x40000#64, 6#64, ()) (p4.At 0x40000#64) []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      bsslUnpadRevScanFunc.wpGen ObsSem.ct Γ_ct (0x40000#64, 6#64, ()) (p1.At 0x40000#64) []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      bsslUnpadRevScanFunc.wpGen ObsSem.ct Γ_ct (0x40000#64, 6#64, ()) (pz.At 0x40000#64) []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False)) ∧
    (∃ L : CT.LeakTrace,
      bsslUnpadRevScanFunc.wpCtAlloc .portable Γ_al (0x40000#64, 6#64, ()) (p4.At 0x40000#64)
        ([], []) (fun r m' w => (m' = p4.At 0x40000#64 ∧ r = (1#64, 1#64, 0x17#8, ())) ∧
          ∃ Δ, w.2 = [] ++ Δ ∧ Δ.length = 0 ∧ w.1 = [] ++ L) (fun _ _ _ _ _ => False) ∧
      bsslUnpadRevScanFunc.wpCtAlloc .portable Γ_al (0x40000#64, 6#64, ()) (p1.At 0x40000#64)
        ([], []) (fun r m' w => (m' = p1.At 0x40000#64 ∧ r = (1#64, 4#64, 0x17#8, ())) ∧
          ∃ Δ, w.2 = [] ++ Δ ∧ Δ.length = 0 ∧ w.1 = [] ++ L) (fun _ _ _ _ _ => False) ∧
      bsslUnpadRevScanFunc.wpCtAlloc .portable Γ_al (0x40000#64, 6#64, ()) (pz.At 0x40000#64)
        ([], []) (fun r m' w => (m' = pz.At 0x40000#64 ∧ r = (0#64, 0#64, 0#8, ())) ∧
          ∃ Δ, w.2 = [] ++ Δ ∧ Δ.length = 0 ∧ w.1 = [] ++ L) (fun _ _ _ _ _ => False)) := by
  intro Γ_ct Γ_al p4 p1 pz
  have mkM : ∀ bs : List UInt8, (bytes 0x40000#64 bs ⋆ fun _ => True) (bs.At 0x40000#64) :=
    fun bs => sep_mono_r (fun _ _ => trivial) (by rw [sep_emp]; rfl)
  have hct_4 := bssl_unpad_rev_scan_is_ct Γ_ct (0x40000#64, 6#64) (p4, p4.At 0x40000#64) []
    ⟨rfl, mkM p4⟩
  have hct_1 := bssl_unpad_rev_scan_is_ct Γ_ct (0x40000#64, 6#64) (p1, p1.At 0x40000#64) []
    ⟨rfl, mkM p1⟩
  have hct_z := bssl_unpad_rev_scan_is_ct Γ_ct (0x40000#64, 6#64) (pz, pz.At 0x40000#64) []
    ⟨rfl, mkM pz⟩
  exact ⟨⟨bsslUnpadRevLoopLeak 0x40000#64 6,
      by simpa using hct_4, by simpa using hct_1, by simpa using hct_z⟩,
    ⟨bsslUnpadRevLoopLeakAlloc 0x40000#64 6,
      bssl_unpad_rev_scan_smooth_ct Γ_al (0x40000#64, 6#64) (p4, p4.At 0x40000#64) [] []
        ⟨rfl, mkM p4⟩,
      bssl_unpad_rev_scan_smooth_ct Γ_al (0x40000#64, 6#64) (p1, p1.At 0x40000#64) [] []
        ⟨rfl, mkM p1⟩,
      bssl_unpad_rev_scan_smooth_ct Γ_al (0x40000#64, 6#64) (pz, pz.At 0x40000#64) [] []
        ⟨rfl, mkM pz⟩⟩⟩

#assert_std3 bssl_tls_open_record_doit
#assert_std3 wpGenRo_ct_bssl_unpad_rev_loop
#assert_std3 bssl_unpad_rev_scan_is_ct
#assert_std3 bssl_unpad_rev_scan_smooth_ct
#assert_std3 bssl_unpad_rev_scan_noninterference
#assert_std3 bssl_tls_open_record_valid_padded_nonvacuous
#assert_std3 bssl_tls_open_record_all_zero_decrypt_error_nonvacuous
#assert_std3 bssl_tls_open_record_bad_mac_nonvacuous
#assert_std3 bssl_tls_open_record_outer_type_decode_error_nonvacuous
#assert_std3 bssl_unpad_rev_scan_ct_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord
