/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Proofs.Full
public import LeanQbe.T.Examples.Cec.KissatLink
public import LeanQbe.T.Examples.Cec.Proofs.FullNv
public import LeanQbe.T.Examples.Cec.Proofs.FullNvKitten
public import LeanQbe.T.Examples.Cec.NvTier2.FullNvTier2

/-!
# CEC v2 Kitten+Kissat Combinational Equivalence Checker (`LeanQbe/Claims/Core/Cec.lean`)

**Assurance Level:** **QBE** (arch-free C0 typed-IR `ModuleOk` and `Func.wp` soundness).

## Plain-English Claim
1. `cec_moduleOk` & `cecCoreModule_wf`: The `39`-function CEC v2 C0 core module (`cecCoreModule`,
   `12` typed externs into Bitblast Core + Kissat/Kitten, `0` LRAT externs, `0` exits) satisfies
   `ModuleOk cecEnv cecCoreModule` and structural `Fn.Wf` for every function (`0` waivers).
2. `cec_linked_moduleOk` & `cec_planLinked_moduleOk`: Composing Kissat (`454` fns, un-inlined or
   `inlinePlan fullPlan`), Bitblast Core (`63` fns, with exact `bv_hash_pair` discharge), and CEC
   Core (`39` fns) produces a closed `556`-function, `0`-extern, `0`-exit module satisfying
   `ModuleOk cecLinkedEnv cecLinkedMod` and `ModuleOk cecPlanLinkedEnv cecPlanLinkedMod`.
3. `cec_check_bytes_linked_sound`: Executing `cec_check_bytes` in the closed `556`-function module
   (`Env.ofModule cecLinkedMod cecLinkedEnv`, `XPost := False`) on any disjoint three-buffer layout
   `(probBs, hintsBs, workBs)` returns `res ∈ {0#64, 10#64, 20#64}`, witnesses
   `∃ p, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter` whenever `res = 20#64`, witnesses
   `∃ p, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter` whenever `res = 10#64` (for
   arbitrary untrusted `hintsBs`), never calls `exit`, and preserves the disjoint memory frame.
4. Non-vacuity (`NV-0` + kernel-verified `NV-1`):
   - `cec_nv_parse_equiv` / `cec_nv_parse_nonequiv`: concrete `CEC2` inputs `nvProbBs`
     (`MiterEquiv`) and `nvBadProbBs` (`MiterNonEquiv`).
   - `cec_check_bytes_accept_nv` / `cec_check_bytes_cex_nv`: kernel-reduced closed-module
     execution on concrete `668 B` `nvMem` and `692 B` `nvCexMem` forces any valid `Func.wp`
     postcondition `Q` to hold at `20#64` (accept) and `10#64` (counterexample), respectively.
   - `cec_check_bytes_kitten_nv`: kernel-reduced closed-module execution on concrete `532,524 B`
     `nvKMem` (`2`-PI / `2`-gate equivalent miter, `520 KiB` workspace, zero Kissat calls)
     forces any valid `Func.wp` postcondition `Q` to hold at `20#64` with `nvKittenEvidence m'`.
   - `cec_check_bytes_tier2_kissat_nv` & `cec_tier2_without_kissat_fails`: sharded kernel-checked
     closed-module execution on concrete `560,160 B` `cecTier2Mem` (`xor6` `2`-PI / `6`-gate
     miter, `560,000 B` workspace, `tick_lim = 1` forcing Kitten timeout → `cec_cone_refute_kissat`
     → `kissat_solve_bytes`) forces `Q` to hold at `20#64` with `cecTier2Evidence m'` (`kOk = 1`,
     `outOk = 1`, `subst[8] = 11`, and intact `159`-byte 20-clause Tseitin DIMACS tail).

## Trusted Definitions (TCB)
* `Aig`, `Aig.Wf`, `Aig.evalNode`, `Aig.evalLit` (`Bitblast.Ref.Aig`).
* `CecMiter`, `MiterEquiv`, `MiterCounterexample`, `MiterNonEquiv`, `CecProb`, `CecProb.toMiter`,
  `parseCecProb`, `parseGates`, `parseOutPairs`, `rd32List`, `rd32LE` (`Cec.Ref.{Miter,Wire}`).
* `bytesMem`, `cecCheckBytesSpec`, `ModuleOk`, `Env.ofModule`, `cecCoreModule`, `cecLinkedMod`,
  `cecPlanLinkedMod` (restated inline below).

## Explicit Non-Claims / Known Gaps
* **Core IR scope only (no Kraken assembly / machine-byte proof here)**: This file establishes
  arch-free C0 typed-IR `ModuleOk` and `Func.wp` soundness; dual-arch x86-64 / AArch64 `LinkedCert`
  Kraken assembly-level claims belong in `LeanQbe/Claims/{X64,Arm64}/Cec.lean`.
* **ARiSCA cut-cone & SAT completeness**: `NV-1` covers Tier-0 accept (`20#64`), `CEX_PI`
  (`10#64`), Tier-1 Kitten (`cec_check_bytes_kitten_nv`), and Tier-2 Kissat fallback
  (`cec_check_bytes_tier2_kissat_nv` on `xor6` after Kitten timeout). ARiSCA cut-cone verification
  lives in `Claims/Core/CecHybrid.lean`, and Kitten/Kissat SAT-solver completeness is not claimed.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.Cec

open Kraken
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Cec.Proofs.FullNvKitten
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Cec.NvTier2

public section

section KeyDefinitions

/-- Combinational equivalence of a dual-output AIG miter: under every primary-input assignment `ρ`,
every output pair `(lhs, rhs)` in `m.outs` evaluates identically in `m.orig`. -/
theorem MiterEquiv_def (m : CecMiter) :
    MiterEquiv m ↔
      ∀ ρ : Nat → Bool, ∀ p ∈ m.outs, m.orig.evalLit ρ p.1 = m.orig.evalLit ρ p.2 :=
  Iff.rfl

/-- Witness predicate that primary-input assignment `ρ` distinguishes at least one output pair. -/
theorem MiterCounterexample_def (m : CecMiter) (ρ : Nat → Bool) :
    MiterCounterexample m ρ ↔
      ∃ p ∈ m.outs, m.orig.evalLit ρ p.1 ≠ m.orig.evalLit ρ p.2 :=
  Iff.rfl

/-- Combinational non-equivalence: existence of a distinguishing primary-input assignment `ρ`. -/
theorem MiterNonEquiv_def (m : CecMiter) :
    MiterNonEquiv m ↔ ∃ ρ : Nat → Bool, MiterCounterexample m ρ :=
  Iff.rfl

/-- Projection of a parsed `CEC2` problem `CecProb` to its `CecMiter` target. -/
theorem CecProb.toMiter_def (p : CecProb) :
    p.toMiter = ⟨p.orig, p.outs⟩ :=
  rfl

/-- AIG literal evaluation: node value at `l >>> 1` XOR polarity bit `(l &&& 1) != 0`. -/
theorem Aig.evalLit_def (g : Aig) (ρ : Nat → Bool) (l : UInt32) :
    g.evalLit ρ l = (g.evalNode ρ (l >>> 1).toNat ^^ ((l &&& 1) != 0)) :=
  rfl

/-- Topological AIG well-formedness: every AND gate refers strictly to earlier nodes `< A+1+i`. -/
theorem Aig.Wf_def (g : Aig) :
    g.Wf ↔
      ∀ i (_h : i < g.nodes.size),
        (g.nodes[i].1 >>> 1).toNat < g.A + 1 + i ∧
        (g.nodes[i].2 >>> 1).toNat < g.A + 1 + i :=
  Iff.rfl

/-- Separation-logic byte-slice predicate `bytesMem ptr bs` (`array (t := i8)`). -/
theorem bytesMem_def (ptr : BitVec 64) (bs : List UInt8) :
    bytesMem ptr bs = array (t := i8) ptr (bs.map UInt8.toBitVec) :=
  rfl

/-- `CEC2` binary problem parser (`[magic=0x32434543, ver=2, n_pi, n_gates, n_out]`, topological
gates, bounded output pairs, exact trailing byte-length check). -/
theorem parseCecProb_header_def (bs : List UInt8) :
    parseCecProb bs =
      match rd32List bs 5 0 #[] with
      | none => none
      | some (hdr, pos0) =>
        let magic := hdr.getD 0 0
        let ver := hdr.getD 1 0
        let nPi := (hdr.getD 2 0).toNat
        let nGates := (hdr.getD 3 0).toNat
        let nOut := (hdr.getD 4 0).toNat
        let origLen := nPi + 1 + nGates
        if magic == cec2Magic && ver == cec2Version &&
            origLen < cecMaxNodes && 1 ≤ nOut && nOut ≤ cecMaxOut then
          match parseGates bs nPi nGates pos0 0 #[] with
          | none => none
          | some (gates, pos1) =>
            match parseOutPairs bs origLen nOut pos1 [] with
            | none => none
            | some (outs, pos2) =>
              if pos2 == bs.length then
                some { orig := { A := nPi, nodes := gates }, outs := outs }
              else none
        else none :=
  rfl

/-- Top-level two-buffer `cec_check_bytes` contract (`cecCheckBytesSpec`): disjoint immutable
`CEC2` problem buffer, untrusted `CEH2` hints buffer, caller workspace, and arbitrary frame `R`;
return code in `{20, 10, 0}`, `20 → MiterEquiv`, `10 → MiterNonEquiv`, and restored frame. -/
theorem cecCheckBytesSpec_def
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    cecCheckBytesSpec (probPtr, probLen, hintsPtr, hintsLen, workPtr, workCap, ()) m Q X ↔
      ∃ (probBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop),
        probBs.length = probLen.toNat ∧
        hintsBs.length = hintsLen.toNat ∧
        workBs.length = workCap.toNat ∧
        (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ R) m ∧
        ∀ (res : BitVec 64) (workBs' : List UInt8) m',
          workBs'.length = workCap.toNat →
          (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
          (res = cecAccept64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) →
          (res = cecSat64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) →
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem workPtr workBs' ⋆ R) m' →
          Q (res, ()) m' :=
  Iff.rfl

/-- Acyclic module soundness `ModuleOk Γ M`: unique names, and every function is `Wf`, calls only
earlier functions or declared externs (`M.exits` for exits), and satisfies `Γ → Func.wp`. -/
theorem ModuleOk_def (Γ : Env) (M : Module) :
    ModuleOk Γ M ↔
      M.namesNodup ∧
      ∀ pre fn post, M.fns = pre ++ fn :: post →
        fn.Wf ∧ fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
          ∀ xs m Q X, Γ fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X :=
  ⟨fun h => ⟨h.nodup, h.fnsOk⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Module-restricted environment `Env.ofModule M Γ`: admits only signatures declared in `M.sigs`
with contracts from `Γ`. -/
theorem Env.ofModule_def (M : Module) (Γ : Env) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    Env.ofModule M Γ f as bs xs m Q X ↔
      ((f, as, bs) ∈ M.sigs ∧ Γ f as bs xs m Q X) :=
  Iff.rfl

/-- CEC v2 core module shape: `39` C0 functions (`cecCoreFns`), `12` typed externs
(`cecCoreExterns`), and empty exit list (`exits = []`). -/
theorem cecCoreModule_def :
    cecCoreModule = { fns := cecCoreFns, externs := cecCoreExterns, exits := [] } :=
  rfl

/-- Closed linked CEC v2 module shape: `454` Kissat + `63` Bitblast Core + `39` CEC Core
(`556` C0 functions total), `0` externs, `0` exits. -/
theorem cecLinkedMod_def :
    cecLinkedMod =
      { fns := (kissatModule.fns ++ bbCoreFns) ++ cecCoreFns
      , externs := []
      , exits := [] } :=
  rfl

end KeyDefinitions

/-- The `39`-function CEC v2 C0 core module satisfies `ModuleOk cecEnv cecCoreModule`
(see `ModuleOk_def` and `cecCoreModule_def` above). -/
theorem cec_moduleOk : ModuleOk cecEnv cecCoreModule :=
  LeanQbe.T.Examples.Cec.Proofs.Full.cec_moduleOk

/-- Structural `Fn.Wf` for every function in `cecCoreModule`. -/
theorem cecCoreModule_wf : ∀ f ∈ cecCoreModule.fns, f.Wf :=
  cecCoreFns_wf

/-- Closed `556`-function linked CEC v2 + Bitblast Core + Kissat module satisfies
`ModuleOk cecLinkedEnv cecLinkedMod` (`0` externs, `0` exits; see `cecLinkedMod_def`). -/
theorem cec_linked_moduleOk : ModuleOk cecLinkedEnv cecLinkedMod :=
  cecLinked_uninl_moduleOk

/-- Closed plan-inlined linked CEC v2 + Bitblast Core + `kissatModule.inlinePlan fullPlan` module
satisfies `ModuleOk cecPlanLinkedEnv cecPlanLinkedMod` (`0` externs, `0` exits). -/
theorem cec_planLinked_moduleOk : ModuleOk cecPlanLinkedEnv cecPlanLinkedMod :=
  LeanQbe.T.Examples.Cec.KissatLink.cecPlanLinked_moduleOk

/-- Closed `556`-function IR execution soundness and frame preservation for `cec_check_bytes`
under `Env.ofModule cecLinkedMod cecLinkedEnv` (`XPost := False`, `0` externs, `0` exits):
`ret = 20#64 → MiterEquiv`, `ret = 10#64 → MiterNonEquiv`, for arbitrary untrusted `hintsBs`. -/
theorem cec_check_bytes_linked_sound
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64])
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ R) m)
    (hQ : ∀ (res : BitVec 64) (workBs' : List UInt8) (m' : Mem 64),
      workBs'.length = workCap.toNat →
      (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
      (res = cecAccept64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) →
      (res = cecSat64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) →
      (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ R) m' →
      Q (res, ()) m') :
    Func.wp (Env.ofModule cecLinkedMod cecLinkedEnv)
      LeanQbe.T.Examples.Cec.Src.Driver.cec_check_bytes_body
      (probPtr, probLen, hintsPtr, hintsLen, workPtr, workCap, ()) m Q (fun _ _ _ _ => False) :=
  LeanQbe.T.Examples.Cec.KissatLink.cec_check_bytes_linked_sound
    probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs R m Q
    hplen hhlen hwlen hm hQ

/-- `NV-0` (equiv): concrete `28`-byte `CEC2` payload `nvProbBs` parses to a combinationally
equivalent miter (`MiterEquiv`). -/
theorem cec_nv_parse_equiv :
    ∃ p : CecProb, parseCecProb nvProbBs = some p ∧ MiterEquiv p.toMiter :=
  LeanQbe.T.Examples.Cec.Proofs.FullNv.cec_nv_parse_equiv

/-- `NV-0` (non-equiv): concrete `28`-byte `CEC2` payload `nvBadProbBs` parses to a combinationally
non-equivalent miter (`MiterNonEquiv`). -/
theorem cec_nv_parse_nonequiv :
    ∃ p : CecProb, parseCecProb nvBadProbBs = some p ∧ MiterNonEquiv p.toMiter :=
  LeanQbe.T.Examples.Cec.Proofs.FullNv.cec_nv_parse_nonequiv

/-- `NV-1` (accept, `ret = 20#64`): any postcondition `Q` valid for `cec_check_bytes` in the
closed `519`-function `cecLinkedMod` on the concrete `668`-byte `Mem 64` slab `nvMem` must hold
at `(20#64, m')` (rules out vacuous `0`/`10`/UB returns). -/
theorem cec_check_bytes_accept_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecLinkedMod cecLinkedEnv)
        LeanQbe.T.Examples.Cec.Src.Driver.cec_check_bytes_body
        (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ()) nvMem
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecAccept64, ()) m' :=
  LeanQbe.T.Examples.Cec.Proofs.FullNv.cec_check_bytes_accept_nv

/-- `NV-1` (counterexample, `ret = 10#64`): any postcondition `Q` valid for `cec_check_bytes` in
the closed `519`-function `cecLinkedMod` on the concrete `692`-byte `Mem 64` slab `nvCexMem`
(`nvBadProbBs` + `nvCexHintsBs`) must hold at `(10#64, m')`. -/
theorem cec_check_bytes_cex_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecLinkedMod cecLinkedEnv)
        LeanQbe.T.Examples.Cec.Src.Driver.cec_check_bytes_body
        (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ()) nvCexMem
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecSat64, ()) m' :=
  LeanQbe.T.Examples.Cec.Proofs.FullNv.cec_check_bytes_cex_nv

/-- `NV-1` (Tier-1 Kitten, `ret = 20#64`): any postcondition `Q` valid for `cec_check_bytes` in
the closed `cecLinkedMod` on the `532,524`-byte `Mem 64` slab `nvKMem` (`2`-PI / `2`-gate miter,
`520 KiB` workspace) must hold at `(20#64, m')` with `nvKittenEvidence m'` (no Kissat calls). -/
theorem cec_check_bytes_kitten_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecLinkedMod cecLinkedEnv)
        LeanQbe.T.Examples.Cec.Src.Driver.cec_check_bytes_body
        (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvKWorkPtr, nvKWorkCap, ()) nvKMem
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecAccept64, ()) m' ∧ nvKittenEvidence m' :=
  LeanQbe.T.Examples.Cec.Proofs.FullNvKitten.cec_check_bytes_kitten_nv

/-- `NV-1` (Tier-2 Kissat, `ret = 20#64`): any postcondition `Q` valid for `cec_check_bytes` in
the closed `cecLinkedMod` on the `560,160`-byte `Mem 64` slab `cecTier2Mem` (`xor6` `2`-PI /
`6`-gate miter, `560,000` B workspace, `tick_lim = 1` forcing Kitten timeout →
`cec_cone_refute_kissat` → `kissat_solve_bytes`) must hold at `(20#64, m')` with
`cecTier2Evidence m'`. -/
theorem cec_check_bytes_tier2_kissat_nv :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecLinkedMod cecLinkedEnv)
        LeanQbe.T.Examples.Cec.Src.Driver.cec_check_bytes_body
        cecTier2Args cecTier2Mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecAccept64, ()) m' ∧ cecTier2Evidence m' :=
  LeanQbe.T.Examples.Cec.NvTier2.cecTier2_check_bytes_nv cecLinked_uninl_moduleOk

/-- Negative fallback check: after Tier-1 Kitten times out on `xor6` at `tick_lim = 1`
(`shard1Memo`), removing `cec_cone_refute_kissat` (fn `535`) from `cecTier2UTbl` causes
`cec_cone_refute` to fail (`= none`). -/
theorem cec_tier2_without_kissat_fails :
    interpUMemo 4 (utblErase 4 cecTier2UTbl 535) [shard1Memo] 944 []
      (pushListRev shard29Args []) uf_536 shard29In = none :=
  LeanQbe.T.Examples.Cec.NvTier2.cecTier2_without_kissat_fails

end

/-- info: 'LeanQbe.Claims.Core.Cec.cec_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Cec.cec_moduleOk
/-- info: 'LeanQbe.Claims.Core.Cec.cecCoreModule_wf' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Cec.cecCoreModule_wf
/-- info: 'LeanQbe.Claims.Core.Cec.cec_linked_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Cec.cec_linked_moduleOk
/-- info: 'LeanQbe.Claims.Core.Cec.cec_planLinked_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Cec.cec_planLinked_moduleOk
/-- info: 'LeanQbe.Claims.Core.Cec.cec_check_bytes_linked_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Cec.cec_check_bytes_linked_sound
/-- info: 'LeanQbe.Claims.Core.Cec.cec_nv_parse_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Cec.cec_nv_parse_equiv
/-- info: 'LeanQbe.Claims.Core.Cec.cec_nv_parse_nonequiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Cec.cec_nv_parse_nonequiv
/-- info: 'LeanQbe.Claims.Core.Cec.cec_check_bytes_accept_nv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Cec.cec_check_bytes_accept_nv
/-- info: 'LeanQbe.Claims.Core.Cec.cec_check_bytes_cex_nv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Cec.cec_check_bytes_cex_nv
/-- info: 'LeanQbe.Claims.Core.Cec.cec_check_bytes_kitten_nv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Cec.cec_check_bytes_kitten_nv
/-- info: 'LeanQbe.Claims.Core.Cec.cec_check_bytes_tier2_kissat_nv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Cec.cec_check_bytes_tier2_kissat_nv
/-- info: 'LeanQbe.Claims.Core.Cec.cec_tier2_without_kissat_fails' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Cec.cec_tier2_without_kissat_fails

end LeanQbe.Claims.Core.Cec
