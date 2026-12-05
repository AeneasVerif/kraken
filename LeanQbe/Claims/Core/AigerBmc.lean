/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Seq.AigerBmc
public import LeanQbe.T.Examples.Cec.Bmc.Proofs.Full
public import LeanQbe.T.Examples.Cec.Bmc.Link
public import LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv

/-!
# Arch-Free AIGER 1.9 `k`-Step BMC Claims (`Claims.Core.AigerBmc`)

Self-contained audit entrypoint for LeanQBE's verified bounded model checker (`Cec.Bmc`):
`24`-fn `aigBmcModule` (sole extern `cec_check_bytes`) linked onto the closed `523`-fn
`cecPlanLinkedMod` (`547`-fn closed `aigBmcLinkedMod`, `0` externs, `0` exits) with zero new SAT
proofs (the unrolled `CEC2` miter is discharged by the existing verified `cec_check_bytes`):

* `section KeyDefinitions`: restates `bmcProb`, `Bmc.ok`, `Aiger19.SafeUpTo`,
  `Aiger19.BadReachableAt`, `Aiger19.monitor`, `zeroCirc`, `bmcDescMem`, `aigBmcModule`, and
  `aigBmcLinkedMod`.
* Pure unroller theorems: `bmcProb_equiv_iff` (`MiterEquiv ↔ SafeUpTo`), `bmcProb_nonequiv`,
  `parseCecProb_bmcEnc`, and the `k`-induction bridge `safeUpTo_iff_kIndBase`.
* Closed `ModuleOk`: `aigBmc_moduleOk`, `aigBmcLinked_moduleOk`, `aigBmcLinkedMod_fns_length`.
* End-to-end closed IR WP soundness `aig_bmc_linked_sound`: `20#64 ⇒ SafeUpTo prop k`,
  `10#64 ⇒ ∃ t ≤ k, BadReachableAt prop t`; corollary `aig_bmc_safe_kIndBase`.
* Kernel-reduced `NV-1` witnesses on a 2-bit counter (`bad = c0 ∧ c1`): `k = 2 ⇒ 20#64`,
  `k = 3 ⇒ 10#64`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.AigerBmc

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.KissatLink (cecPlanLinkedMod)
open LeanQbe.T.Examples.Cec.Bmc.Src.Bmc
open LeanQbe.T.Examples.Cec.Bmc.Src.Module
open LeanQbe.T.Examples.Cec.Bmc.Spec
open LeanQbe.T.Examples.Cec.Bmc.Proofs.Full
open LeanQbe.T.Examples.Cec.Bmc.Link
open LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv

public section

section KeyDefinitions

/-- Deterministic `k`-step BMC unrolling of property `i` as a `CEC2` miter. -/
theorem bmcProb_def (g : Aiger19) (i k : Nat) :
    bmcProb g i k =
      if Bmc.ok g i k then
        some { orig := { A := Bmc.nPi g k, nodes := (Bmc.gates g i k).toArray },
               outs := Bmc.outs g k }
      else none := rfl

/-- Index/size guard of the unrolling (mirrors the C0 `bmc_setup` checks). -/
theorem Bmc_ok_def (g : Aiger19) (i k : Nat) :
    Bmc.ok g i k =
      (decide (i < g.badLits.size) && decide (k + 1 ≤ cecMaxOut) &&
        decide (Bmc.nPi g k + 1 + (k + 1) * Bmc.blk g < cecMaxNodes)) := rfl

/-- Trusted AIGER 1.9 safety reachability (`c U (c ∧ b)` at cycle `k` on property `i`). -/
theorem Aiger19_BadReachableAt_def (g : Aiger19) (i k : Nat) :
    g.BadReachableAt i k =
      (∃ (h : i < g.badLits.size) (s0 : Bits g.base.L) (tr : Nat → Bits g.base.I),
        (g.base.toSeqCircuit).initOk s0 ∧
        (∀ t ≤ k, ∀ c ∈ g.cons.toList,
          g.base.evalLit (tr t) (stateAt g.base.toSeqCircuit s0 tr t) c = true) ∧
        g.base.evalLit (tr k) (stateAt g.base.toSeqCircuit s0 tr k) g.badLits[i] = true) :=
  rfl

/-- Bounded safety: property `i` does not fire within cycles `0 .. k`. -/
theorem Aiger19_SafeUpTo_def (g : Aiger19) (i k : Nat) :
    g.SafeUpTo i k = ∀ t ≤ k, ¬ g.BadReachableAt i t := rfl

/-- Safety monitor of property `i` (extra `ok` latch, reset `1`, `ok' = ok ∧ ⋀c`). -/
theorem Aiger19_monitor_def (g : Aiger19) (i : Nat) :
    g.monitor i =
      { nIn := g.base.I
        nOut := 1
        nReg := g.base.L + 1
        initOk := fun s =>
          g.base.toSeqCircuit.initOk (fun j => s (Fin.castSucc j)) ∧
            s (Fin.last g.base.L) = true
        nextState := fun inp s r =>
          if h : r.val < g.base.L then
            g.base.toSeqCircuit.nextState inp (fun j => s (Fin.castSucc j)) ⟨r.val, h⟩
          else
            s (Fin.last g.base.L) && g.consOk inp (fun j => s (Fin.castSucc j))
        outFn := fun inp s _ =>
          s (Fin.last g.base.L) && g.consOk inp (fun j => s (Fin.castSucc j)) &&
            g.base.evalLit inp (fun j => s (Fin.castSucc j)) (g.badLits.getD i 0) } := rfl

/-- Constant-`false` reference circuit. -/
theorem zeroCirc_def (n : Nat) :
    zeroCirc n = { nIn := n, nOut := 1, nReg := 0, nextState := fun _ s => s,
                   outFn := fun _ _ _ => false } := rfl

/-- `48`-byte `BmcDesc` descriptor footprint. -/
theorem bmcDescMem_def (descPtr : BitVec 64) (d : BmcDescState) :
    bmcDescMem descPtr d =
      (array64 descPtr d.u64s ⋆ array (t := i32) (descPtr + 32#64) [d.prop, d.k] ⋆
        array64 (descPtr + 40#64) [d.rsvd]) := rfl

/-- `24`-fn BMC module with sole extern `cec_check_bytes`. -/
theorem aigBmcModule_def :
    aigBmcModule = { fns := aigBmcFns, externs := aigBmcExterns, exits := [] } := rfl

/-- Closed linked module: `cecPlanLinkedMod.link aigBmcModule`. -/
theorem aigBmcLinkedMod_def : aigBmcLinkedMod = cecPlanLinkedMod.link aigBmcModule := rfl

end KeyDefinitions

/-- Unrolling soundness & completeness: `MiterEquiv ↔ SafeUpTo i k`. -/
theorem bmcProb_equiv_iff {g : Aiger19} {i k : Nat} {p : CecProb} (hwf : g.Wf)
    (hp : bmcProb g i k = some p) : MiterEquiv p.toMiter ↔ g.SafeUpTo i k :=
  LeanQbe.T.Examples.Cec.Seq.bmcProb_equiv_iff hwf hp

/-- A distinguishing input of the unrolled miter yields a reachable bad state within `k`. -/
theorem bmcProb_nonequiv {g : Aiger19} {i k : Nat} {p : CecProb} (hwf : g.Wf)
    (hp : bmcProb g i k = some p) (hne : MiterNonEquiv p.toMiter) :
    ∃ t ≤ k, g.BadReachableAt i t :=
  LeanQbe.T.Examples.Cec.Seq.bmcProb_nonequiv hwf hp hne

/-- `CEC2` round-trip of the canonical BMC encoding. -/
theorem parseCecProb_bmcEnc {g : Aiger19} {i k : Nat} {bs : List UInt8} (hwf : g.Wf)
    (h : bmcEnc g i k = some bs) : parseCecProb bs = bmcProb g i k :=
  LeanQbe.T.Examples.Cec.Seq.parseCecProb_bmcEnc hwf h

/-- Bounded safety is the `(k+1)`-step `k`-induction base condition of the monitor. -/
theorem safeUpTo_iff_kIndBase (g : Aiger19) (i k : Nat) :
    g.SafeUpTo i k ↔
      KIndBase (g.monitor i) (zeroCirc g.base.I) rfl rfl (fun _ _ => True) (k + 1) :=
  LeanQbe.T.Examples.Cec.Seq.safeUpTo_iff_kIndBase g i k

/-- `ModuleOk` for the `24`-fn `aigBmcModule` against its canonical spec table. -/
theorem aigBmc_moduleOk : ModuleOk aigBmcEnv aigBmcModule :=
  LeanQbe.T.Examples.Cec.Bmc.Proofs.Full.aigBmc_moduleOk

/-- Closed `ModuleOk` for the `547`-fn linked module (`0` externs, `0` exits). -/
theorem aigBmcLinked_moduleOk : ModuleOk aigBmcLinkedEnv aigBmcLinkedMod :=
  LeanQbe.T.Examples.Cec.Bmc.Link.aigBmcLinked_moduleOk

/-- Exact function count of the closed linked module (`523 + 24`). -/
theorem aigBmcLinkedMod_fns_length : aigBmcLinkedMod.fns.length = 547 :=
  LeanQbe.T.Examples.Cec.Bmc.Link.aigBmcLinkedMod_fns_length

/-- End-to-end closed IR WP soundness for `aig_bmc` under
`Env.ofModule aigBmcLinkedMod aigBmcLinkedEnv`: returns `20 | 10 | 0`, preserves
descriptor/AIGER/hints memory, `20#64 ⇒ SafeUpTo prop k`,
`10#64 ⇒ ∃ t ≤ k, BadReachableAt prop t`. -/
theorem aig_bmc_linked_sound
    (descPtr hintsPtr hintsLen : BitVec 64) (d : BmcDescState)
    (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64)
    (hA : aigBs.length = d.aig_len.toNat)
    (hH : hintsBs.length = hintsLen.toNat)
    (hC : workBs.length = d.work_cap.toNat)
    (hm : (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ R) m) :
    Func.wp (Env.ofModule aigBmcLinkedMod aigBmcLinkedEnv) aig_bmc_body
      (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = bmcAccept64 ∨ res = bmcSat64 ∨ res = bmcReject64) ∧
          (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ R) m' ∧
          (res = bmcAccept64 → ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            g.SafeUpTo d.prop.toNat d.k.toNat) ∧
          (res = bmcSat64 → ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
            ∃ t ≤ d.k.toNat, g.BadReachableAt d.prop.toNat t))
      (fun _ _ _ _ => False) :=
  LeanQbe.T.Examples.Cec.Bmc.Link.aig_bmc_linked_sound descPtr hintsPtr hintsLen d
    aigBs hintsBs workBs R m hDescNz hA hH hC hm

/-- `20#64` verdict as the `k`-induction base condition `KIndBase` of the safety monitor. -/
theorem aig_bmc_safe_kIndBase
    (descPtr hintsPtr hintsLen : BitVec 64) (d : BmcDescState)
    (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64)
    (hA : aigBs.length = d.aig_len.toNat)
    (hH : hintsBs.length = hintsLen.toNat)
    (hC : workBs.length = d.work_cap.toNat)
    (hm : (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ R) m) :
    Func.wp (Env.ofModule aigBmcLinkedMod aigBmcLinkedEnv) aig_bmc_body
      (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) _ =>
        res = bmcAccept64 → ∃ g : Aiger19, parseAiger19 aigBs = some g ∧
          KIndBase (g.monitor d.prop.toNat) (zeroCirc g.base.I) rfl rfl (fun _ _ => True)
            (d.k.toNat + 1))
      (fun _ _ _ _ => False) :=
  LeanQbe.T.Examples.Cec.Bmc.Link.aig_bmc_safe_kIndBase descPtr hintsPtr hintsLen d
    aigBs hintsBs workBs R m hDescNz hA hH hC hm

/-- Kernel-verified `NV-1` witness: 2-bit counter, `k = 2`, empty hints ⇒ `20#64`. -/
theorem aig_bmc_nv_safe :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule aigBmcLinkedMod aigBmcLinkedEnv) aig_bmc_body
        (bmcNvDescPtr, bmcNvSafeCase.hintsPtr, BitVec.ofNat 64 bmcNvSafeCase.hintsBs.length, ())
        bmcNvSafeCase.mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (20#64, ()) m' :=
  LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv.aig_bmc_nv_safe

/-- Kernel-verified `NV-1` witness: 2-bit counter, `k = 3`, one `CEX_PI` hint ⇒ `10#64`. -/
theorem aig_bmc_nv_cex :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule aigBmcLinkedMod aigBmcLinkedEnv) aig_bmc_body
        (bmcNvDescPtr, bmcNvCexCase.hintsPtr, BitVec.ofNat 64 bmcNvCexCase.hintsBs.length, ())
        bmcNvCexCase.mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (10#64, ()) m' :=
  LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv.aig_bmc_nv_cex

/-- End-to-end consequence of the `k = 2` run: the counter is safe for cycles `0 .. 2`. -/
theorem aig_bmc_nv_safe_spec : bmcNvG.SafeUpTo 0 2 :=
  LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv.aig_bmc_nv_safe_spec

/-- End-to-end consequence of the `k = 3` run: bad is reachable within `3` cycles. -/
theorem aig_bmc_nv_cex_spec : ∃ t ≤ 3, bmcNvG.BadReachableAt 0 t :=
  LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv.aig_bmc_nv_cex_spec

end

/-! ## Axiom Checks (`<= std3`) -/

/-- info: 'LeanQbe.Claims.Core.AigerBmc.bmcProb_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerBmc.bmcProb_def
/-- info: 'LeanQbe.Claims.Core.AigerBmc.bmcProb_equiv_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerBmc.bmcProb_equiv_iff
/-- info: 'LeanQbe.Claims.Core.AigerBmc.safeUpTo_iff_kIndBase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerBmc.safeUpTo_iff_kIndBase
/-- info: 'LeanQbe.Claims.Core.AigerBmc.aigBmcLinked_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerBmc.aigBmcLinked_moduleOk
/-- info: 'LeanQbe.Claims.Core.AigerBmc.aig_bmc_linked_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerBmc.aig_bmc_linked_sound
/-- info: 'LeanQbe.Claims.Core.AigerBmc.aig_bmc_safe_kIndBase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerBmc.aig_bmc_safe_kIndBase
/-- info: 'LeanQbe.Claims.Core.AigerBmc.aig_bmc_nv_safe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerBmc.aig_bmc_nv_safe
/-- info: 'LeanQbe.Claims.Core.AigerBmc.aig_bmc_nv_cex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.AigerBmc.aig_bmc_nv_cex

end LeanQbe.Claims.Core.AigerBmc
