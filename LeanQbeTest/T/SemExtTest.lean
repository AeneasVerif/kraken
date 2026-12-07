module

import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.PassCfgLemmas
import LeanQbe.T.SemExt.Mmio
import LeanQbe.T.SemExt.CT
import LeanQbe.T.FlatLemmas
import LeanQbe.T.IfOpt
import LeanQbe.T.Native.Std3Guard
meta import Kraken.Mem
meta import LeanQbe.T.CopyWiden

/-!
# Core Unit & Soundness Tests for `sem-ext` (`WPGen`, `PassCfg`, S1 `MmioLib`, & S2 DOIT `CT`)

Verifies:
1. `WPGen`, `Func.wp_iff_wpGen`, and `Func.wpGen_conj_prod` (`Func.wp_and_ct_conj`) with `0` new
   `Expr`/`TFlat` constructors.
2. `PassCfg` (`full`, `ctSafe`, `legalOnly`, `zeroPass`) non-collision with `Fn.midWith` and
   branchless `.select` conversion under `PassCfg.ctSafe`.
3. `LegalBase.emitCountMod` DOIT safety (`emitCountMod_isDoitSafe`, `0` `.urem` across power-of-2,
   non-power-of-2 narrow `w = 16, n = 6`, and non-power-of-2 wide `w = 64, n = 24`).
4. S1 `MmioLib` (`mmio_read32` → pure `ctMuxXor` → `mmio_write32` temporal `TraceSuccessively`
   protocol + DMA `mGive`/`mRecv` separation-logic buffer round-trip).
5. S2 DOIT Constant-Time (`Func.IsCT`, 2-run `Func.ct_noninterference`, and negative rejection of
   variable-latency `.udiv0`).
6. Axiom audit (`<= std3`: `[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.SemExtTest

open LeanQbe.T LeanQbe.T.SemExt

/-! ## 1. Branchless CT Mux + XOR Kernel (`WP.wp`, `ObsSem.ct`, & `wpGen_conj_prod`) -/

/-- Branchless constant-time mux + key mask: `(if c then a else b) ^^^ k`. -/
def ctMuxXor : Func [.bool, i64, i64, i64] [i64] :=
  fun _ _ (c, a, b, k, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var a) (.var b)) fun (sel, ()) =>
    .let_ (op2 (.xor i64) (.var sel) (.var k)) fun (out, ()) =>
    .ret (.var out, ())

theorem ctMuxXor_wf : ctMuxXor.Wf := by t_wf_reify

theorem ctMuxXor_wp (Γ : Env) (c : Bool) (a b k : BitVec 64) (m : Mem 64) :
    ctMuxXor.wp Γ (c, a, b, k, ()) m
      (fun (r, ()) m' => r = (if c then a else b) ^^^ k ∧ m' = m)
      (fun _ _ _ _ => False) :=
  ⟨rfl, rfl⟩

/-- `ctMuxXor` satisfies the SmoothCT unary constant-time contract with empty leakage trace `[]`
regardless of secret `(c, a, b, k)`. -/
theorem ctMuxXor_isCT (Γ : WpEnvG LeakTrace) (m₀ : Mem 64) :
    Func.IsCT (Pub := Unit) (Sec := Bool × BitVec 64 × BitVec 64 × BitVec 64)
      Γ ctMuxXor
      (fun _ (c, a, b, k) => (c, a, b, k, ()))
      (fun _ _ => m₀)
      (fun _ _ => True)
      (fun _ => []) := by
  rintro _ ⟨c, a, b, k⟩ tr₀ _
  dsimp only [Func.wpGen, ctMuxXor, wpGen, op2, op3, Op.wp, OpCode.wp, vals, Arg.val, ObsSem.ct,
    OpCode.isDoitSafe, Ty.hasFloat]
  simp

/-- Two-run secret-input noninterference derived from `ctMuxXor_isCT`. -/
theorem ctMuxXor_noninterference (Γ : WpEnvG LeakTrace) (m₀ : Mem 64)
    (s₁ s₂ : Bool × BitVec 64 × BitVec 64 × BitVec 64) :
    ∃ L : LeakTrace,
      ctMuxXor.wpGen ObsSem.ct Γ (s₁.1, s₁.2.1, s₁.2.2.1, s₁.2.2.2, ()) m₀ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      ctMuxXor.wpGen ObsSem.ct Γ (s₂.1, s₂.2.1, s₂.2.2.1, s₂.2.2.2, ()) m₀ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := ()) (ctMuxXor_isCT Γ m₀) trivial trivial

/-- Conjoined functional correctness + DOIT constant-time contract via `Func.wp_and_ct_conj`
(`Func.wpGen_conj_prod`). -/
theorem ctMuxXor_functional_and_ct (Γ : Env) (Γ_ct : WpEnvG LeakTrace)
    (c : Bool) (a b k : BitVec 64) (m : Mem 64) :
    ctMuxXor.wpGen (ObsSem.plain.prod ObsSem.ct) ((WpEnvG.ofEnv Γ).Prod Γ_ct)
      (c, a, b, k, ()) m ((), [])
      (fun (r, ()) m' w => (r = (if c then a else b) ^^^ k ∧ m' = m) ∧ w.2 = [])
      (fun _ _ _ _ _ => False) := by
  have hcomb := Func.wp_and_ct_conj ctMuxXor_wf (ctMuxXor_wp Γ c a b k m)
    (by simpa using ctMuxXor_isCT Γ_ct m () (c, a, b, k) [] trivial)
  exact Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) ctMuxXor_wf
    (fun (r, ()) m' w h => h)
    (fun _ _ _ _ _ ⟨hf, _⟩ => False.elim hf)
    hcomb

/-- Negative S2 test: any function executing `.udiv0` fails both static `funcIsDoitSafe` and
dynamic `ObsSem.ct` verification (`False`). -/
def badSecretDiv : Func [i64, i64] [i64] :=
  fun _ _ (a, b, ()) =>
    .let_ (op2 (.udiv0 64) (.var a) (.var b)) fun (q, ()) => .ret (.var q, ())

theorem badSecretDiv_not_doitSafe : funcIsDoitSafe badSecretDiv = false := rfl

theorem badSecretDiv_ct_false (Γ : WpEnvG LeakTrace) (a b : BitVec 64) (m : Mem 64)
    (tr : LeakTrace) (Q : PostG LeakTrace [i64]) (X : XPostG LeakTrace) :
    ¬ badSecretDiv.wpGen ObsSem.ct Γ (a, b, ()) m tr Q X := by
  intro h
  dsimp only [Func.wpGen, badSecretDiv, wpGen, op2, Op.wp, OpCode.wp, ObsSem.ct,
    OpCode.isDoitSafe] at h
  exact Bool.false_ne_true h.1

/-! ## 2. `PassCfg.ctSafe` Select Conversion & `emitCountMod` Kernel-Checked DOIT Tests -/

/-- Branching diamond that `PassCfg.ctSafe` (`Func.earlyCtSafe true`) converts to `.select`. -/
def ctMuxDiamond : Func [.bool, i64, i64] [i64] :=
  fun _ _ (c, a, b, ()) =>
    .group (sig := [[i64]])
      (fun _ => .cons (fun (r, ()) => .ret (.var r, ())) .nil)
      (fun (J, ()) =>
        .jnz (.var c) (.jump J (.var a, ())) (.jump J (.var b, ())))

theorem ctMuxDiamond_earlyCtSafe_doit :
    funcIsDoitSafe (Func.earlyCtSafe true ctMuxDiamond) = true := by t_kernel_rfl

theorem emitCountMod_8_64_doit :
    tflatIsDoitSafe (toTFlat (emitCountMod 8 64 (.var 0)
      fun r => Expr.ret (rs := [i64]) (r, ())) 1 0) = true := rfl

theorem emitCountMod_6_16_doit :
    tflatIsDoitSafe (toTFlat (emitCountMod 6 16 (.var 0)
      fun r => Expr.ret (rs := [.bits 16]) (r, ())) 1 0) = true := rfl

theorem emitCountMod_24_64_doit :
    tflatIsDoitSafe (toTFlat (emitCountMod 24 64 (.var 0)
      fun r => Expr.ret (rs := [i64]) (r, ())) 1 0) = true := rfl

theorem emitCountMod_1_64_doit :
    tflatIsDoitSafe (toTFlat (emitCountMod 1 64 (.var 0)
      fun r => Expr.ret (rs := [i64]) (r, ())) 1 0) = true := rfl

/-! ## 3. S1 `MmioLib` Read-Mix-Write Protocol & DMA Ownership Transfer -/

/-- Read 32-bit sensor at `srcAddr`, XOR with `mask`, and write to actuator at `dstAddr`. -/
def mmioPumpStep : Func [i64, i64, i64] [i64] :=
  fun _ _ (srcAddr, dstAddr, mask, ()) =>
    .call symMmioRead32 (as := [i64]) (bs := [i64]) (.var srcAddr, ()) fun (raw, ()) =>
    .let_ (op2 (.xor i64) (.var raw) (.var mask)) fun (mixed, ()) =>
    .call symMmioWrite32 (as := [i64, i64]) (bs := []) (.var dstAddr, .var mixed, ()) fun () =>
    .ret (.var mixed, ())

def pumpDev (srcAddr dstAddr : BitVec 64) : IoDeviceSpec where
  validRead _ a w := a = srcAddr ∧ w = .w32
  readValOk _ _ _ _ := True
  readValOk_nonempty _ _ w _ := ⟨0#64, Nat.two_pow_pos w.bits, trivial⟩
  validWrite _ a w _ := a = dstAddr ∧ w = .w32
  validDmaGive _ _ _ := False
  validDmaRecv _ _ _ := False
  dmaRecvRel _ _ _ _ := False
  dmaRecvRel_nonempty _ _ _ h := False.elim h

def emptyIoEnv : WpEnvG IoTrace where
  call _ _ _ _ _ _ _ _ := False

/-- Verified S1 protocol invariant: `mmioPumpStep` preserves RAM `m₀` and emits an adjacent
`(mmioRead srcAddr .w32 v, mmioWrite dstAddr .w32 (IoWidth.w32.maskVal (v ^^^ mask)))` pair
satisfying `TraceSuccessively`. -/
theorem mmioPumpStep_protocol (srcAddr dstAddr mask : BitVec 64) (m₀ : Mem 64) :
    mmioPumpStep.wpGen ObsSem.io (WpEnvG.withMmio (pumpDev srcAddr dstAddr) emptyIoEnv)
      (srcAddr, dstAddr, mask, ()) m₀ []
      (fun (res, ()) m' tr =>
        m' = m₀ ∧
        ∃ v : BitVec 64, v.toNat < 2 ^ 32 ∧ res = v ^^^ mask ∧
          tr = [.mmioRead srcAddr .w32 v,
                .mmioWrite dstAddr .w32 (IoWidth.w32.maskVal (v ^^^ mask))] ∧
          TraceSuccessively
            (fun e₁ e₂ => ∃ v, e₁ = .mmioRead srcAddr .w32 v ∧
              e₂ = .mmioWrite dstAddr .w32 (IoWidth.w32.maskVal (v ^^^ mask))) tr)
      (fun _ _ _ _ _ => False) := by
  dsimp only [Func.wpGen, mmioPumpStep, wpGen, ObsSem.io]
  refine ⟨fun (v, ()) m₁ tr₁ => m₁ = m₀ ∧ v.toNat < 2 ^ 32 ∧ tr₁ = [.mmioRead srcAddr .w32 v],
    fun _ _ _ _ _ => False, ?_, ?_, fun _ _ _ _ _ hf => hf⟩
  · dsimp only [WpEnvG.withMmio, symMmioRead8, symMmioRead16, symMmioRead32, mmioReadSpec, pumpDev,
      IoWidth.bits, IoWidth.bytes]
    exact ⟨⟨rfl, rfl⟩, fun v hlt _ => ⟨rfl, hlt, rfl⟩⟩
  · rintro ⟨v, ⟨⟩⟩ m₁ tr₁ ⟨rfl, hlt, rfl⟩
    dsimp only [wpGen, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, ObsSem.io]
    refine ⟨fun () m₂ tr₂ =>
        m₂ = m₁ ∧
          tr₂ = [.mmioRead srcAddr .w32 v,
                 .mmioWrite dstAddr .w32 (IoWidth.w32.maskVal (v ^^^ mask))],
      fun _ _ _ _ _ => False, ?_, ?_, fun _ _ _ _ _ hf => hf⟩
    · dsimp only [WpEnvG.withMmio, symMmioRead8, symMmioRead16, symMmioRead32, symMmioRead64,
        symMmioWrite8, symMmioWrite16, symMmioWrite32, mmioWriteSpec, pumpDev]
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨⟩ m₂ tr₂ ⟨rfl, rfl⟩
      exact ⟨rfl, v, hlt, rfl, rfl, ⟨⟨v, rfl, rfl⟩, trivial⟩⟩

/-- Separation-logic DMA handoff (`dma_submit` / `mGive` → `dma_complete` / `mRecv`):
relinquishes `bytes base txBuf` from CPU RAM `m₀` during device flight and reclaims
`bytes base rxBuf ⋆ Eq m_rem` on completion. -/
def dmaRoundTrip : Func [i64, i64] [] :=
  fun _ _ (base, len, ()) =>
    .call symDmaSubmit (as := [i64, i64]) (bs := []) (.var base, .var len, ()) fun () =>
    .call symDmaComplete (as := [i64, i64]) (bs := []) (.var base, .var len, ()) fun () =>
    .ret ()

def echoDmaDev (base : BitVec 64) : IoDeviceSpec where
  validRead _ _ _ := False
  readValOk _ _ _ _ := False
  readValOk_nonempty _ _ _ h := False.elim h
  validWrite _ _ _ _ := False
  validDmaGive _ b _ := b = base
  validDmaRecv tr b n := b = base ∧ ∃ tx, tx.length = n ∧ tr = [.dmaGive base tx]
  dmaRecvRel tr b n rx := b = base ∧ rx.length = n ∧ ∃ tx, tr = [.dmaGive base tx]
  dmaRecvRel_nonempty _ _ n := fun ⟨hb, tx, _, htr⟩ =>
    ⟨List.replicate n 0, List.length_replicate, hb, List.length_replicate, tx, htr⟩

theorem dmaRoundTrip_spec (base len : BitVec 64) (txBuf : List UInt8) (m₀ m_rem : Mem 64)
    (hfit : base.toNat + len.toNat ≤ 2 ^ 64)
    (hlen : txBuf.length = len.toNat)
    (hmem : (m₀ =⋆ bytes base txBuf ⋆ Eq m_rem)) :
    dmaRoundTrip.wpGen ObsSem.io (WpEnvG.withMmio (echoDmaDev base) emptyIoEnv)
      (base, len, ()) m₀ []
      (fun () m' tr =>
        ∃ rxBuf : List UInt8, rxBuf.length = len.toNat ∧
          (m' =⋆ bytes base rxBuf ⋆ Eq m_rem) ∧
          tr = [.dmaGive base txBuf, .dmaRecv base rxBuf])
      (fun _ _ _ _ _ => False) := by
  dsimp only [Func.wpGen, dmaRoundTrip, wpGen, ObsSem.io]
  refine ⟨fun () m₁ tr₁ => m₁ = m_rem ∧ tr₁ = [.dmaGive base txBuf],
    fun _ _ _ _ _ => False, ?_, ?_, fun _ _ _ _ _ hf => hf⟩
  · dsimp only [WpEnvG.withMmio, symMmioRead8, symMmioRead16, symMmioRead32, symMmioRead64,
      symMmioWrite8, symMmioWrite16, symMmioWrite32, symMmioWrite64, symDmaSubmit,
      dmaSubmitSpec, echoDmaDev]
    exact ⟨hfit, txBuf, m_rem, hlen, hmem, rfl, rfl, rfl⟩
  · rintro ⟨⟩ m₁ tr₁ ⟨rfl, rfl⟩
    refine ⟨fun () m₂ tr₂ =>
        ∃ rxBuf : List UInt8, rxBuf.length = len.toNat ∧
          (m₂ =⋆ bytes base rxBuf ⋆ Eq m₁) ∧
          tr₂ = [.dmaGive base txBuf, .dmaRecv base rxBuf],
      fun _ _ _ _ _ => False, ?_, ?_, fun _ _ _ _ _ hf => hf⟩
    · dsimp only [WpEnvG.withMmio, symMmioRead8, symMmioRead16, symMmioRead32, symMmioRead64,
        symMmioWrite8, symMmioWrite16, symMmioWrite32, symMmioWrite64, symDmaSubmit,
        symDmaComplete, dmaCompleteSpec, echoDmaDev]
      refine ⟨⟨rfl, txBuf, hlen, rfl⟩, hfit,
        fun i hi => unmapped_of_bytes_sep hmem i (hlen.symm ▸ hi), ?_⟩
      intro rxBuf hrx _ m' hm'
      exact ⟨rxBuf, hrx, hm', rfl⟩
    · rintro ⟨⟩ m₂ tr₂ h
      exact h

/-! ## 4. Axiom Audit (`<= std3`) -/

/--
info: 'LeanQbe.T.Func.wp_iff_wpGen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanQbe.T.Func.wp_iff_wpGen

/--
info: 'LeanQbe.T.Func.wpGen_conj_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanQbe.T.Func.wpGen_conj_prod

/--
info: 'LeanQbe.T.SemExt.emitCountMod_isDoitSafe' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms LeanQbe.T.SemExt.emitCountMod_isDoitSafe

#assert_std3 LeanQbeTest.T.SemExtTest.ctMuxXor_functional_and_ct
#assert_std3 LeanQbeTest.T.SemExtTest.mmioPumpStep_protocol
#assert_std3 LeanQbeTest.T.SemExtTest.dmaRoundTrip_spec

end LeanQbeTest.T.SemExtTest
end
