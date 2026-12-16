/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Qbe3Wp
public import LeanQbe.T.Native.ByteSemCommon
import LeanQbe.T.MainCertInlineProof
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free `evalQbe3Wp` ↔ `byteSem` Soundness & CIC Conservativity (`Qbe3WpByteSemCommon`)

Pure, ISA-independent (`0` `Amd64`/`Arm64`, `0` `@[extern]`/`unsafe`, `<= std3`) bridge proving
that whenever LeanQbe's verified compiler (`LinkedCert` / all-acyclic `LinkedCertScc`) and
verified assembler produce a loaded `CodeImage`, EVERY conforming host-free `byteSem` execution at
the canonical fixed virtual base address `qbe3BaseAddr = 0x1000000000` (`64 GiB`, matching Linux
`MAP_FIXED_NOREPLACE`) produces the exact 4-tuple
`(rc, b0', b1', b2') = evalQbe3Wp mod fn b0 b1 b2 hwp`:

1. `Qbe3ConformingCall`: machine-level SysV/AAPCS64 call precondition at `qbe3BaseAddr` with
   `qbe3Args b0 b1 b2` in the 6 ABI argument registers and `Eq (qbe3InitMem b0 b1 b2)` in memory.
2. `Qbe3BytePost` / `Qbe3StateMatchesOut`: exact 4-tuple return postcondition asserting `pc = ra`,
   `retGpr = out.1`, and `dmem.loadBytes` reading back ALL THREE buffers `(out.2.1, out.2.2.1,
   out.2.2.2)` at `(qbe3P0, qbe3P1 b0, qbe3P2 b0 b1)` while preserving callee-saved registers, SP,
   and caller frame `R`.
3. `qbe3_eventually_byteSem_of_linkedCert`, `qbe3_sound_byteSem_of_linkedCert`, and
   `qbe3_exists_byteSem_of_linkedCert` (plus `LinkedCertScc` sibling): exact 4-tuple operational
   soundness and totality under host-free `byteSem`.
4. `evalQbe3Wp_cic_conservative`: CIC logical conservativity — any 4-tuple returned by a conforming
   `byteSem` execution at `qbe3BaseAddr` is already provably equal to
   `evalQbe3Wp mod fn b0 b1 b2 hwp` in pure CIC (`<= std3`, zero custom axioms, zero
   `False`-equivalence hazard).
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.BenchmarkCertKit

/-! ## 1. Canonical Fixed-VA (`qbe3BaseAddr`) Conforming Call & 4-Tuple Return Postcondition -/

/-- Conforming 6-register native call at canonical fixed virtual address `qbe3BaseAddr` (`64 GiB`)
for buffers `(b0, b1, b2)`: passes `qbe3Args b0 b1 b2` in the 6 ABI argument registers, places
`qbe3InitMem b0 b1 b2` disjoint from stack frame `entryFrame` and caller heap `R`, and places the
return address `ra` strictly outside `[baseAddr, baseAddr + img.text.size]`. -/
public structure Qbe3ConformingCall (M : NativeMachine) (img : CodeImage) (baseAddr : Int64)
    (b0 b1 b2 : ByteArray) (s : M.abi.T.mach.MData) (ra : Int64) (bound : Nat)
    (R : Mem 64 → Prop) : Prop where
  ra_outside : RaOutsideImage baseAddr img.text.size ra
  args_in : M.abi.T.ArgsIn (as := qbe3Sig) (qbe3Args b0 b1 b2) s
  stack_pre : M.abi.stackPre s (M.toAddr ra)
  mem_sep : M.abi.T.mach.mem s =⋆ Eq (qbe3InitMem b0 b1 b2) ⋆
    M.abi.entryFrame s (M.toAddr ra) bound ⋆ R

/-- Exact 4-tuple return postcondition for a `Qbe3ConformingCall` returning `out : Qbe3Out`:
PC reaches `ra`, return register holds `out.1`, and `dmem` reads back all three buffers
`(out.2.1, out.2.2.1, out.2.2.2)` at `(qbe3P0, qbe3P1 b0, qbe3P2 b0 b1)`. -/
@[expose] public def Qbe3BytePost (M : NativeMachine) (b0 b1 b2 : ByteArray)
    (s : M.abi.T.mach.MData) (ra : Int64) (bound : Nat) (R : Mem 64 → Prop)
    (out : Qbe3Out) (st : M.abi.T.mach.State) : Prop :=
  M.abi.T.mach.pc st = M.toAddr ra ∧
  M.abi.calleeSavedOk s (M.abi.T.mach.data st) ∧
  M.abi.spRestored s (M.abi.T.mach.data st) ∧
  M.abi.retGpr (M.abi.T.mach.data st) = out.1.toBitVec ∧
  (M.abi.T.mach.mem (M.abi.T.mach.data st)).loadBytes qbe3P0 b0.size =
    some out.2.1.data.toList ∧
  (M.abi.T.mach.mem (M.abi.T.mach.data st)).loadBytes (qbe3P1 b0) b1.size =
    some out.2.2.1.data.toList ∧
  (M.abi.T.mach.mem (M.abi.T.mach.data st)).loadBytes (qbe3P2 b0 b1) b2.size =
    some out.2.2.2.data.toList ∧
  ∃ m' : Mem 64, (Eq m' ⋆ M.abi.exitFrame s bound ⋆ R) (M.abi.T.mach.mem (M.abi.T.mach.data st))

/-- Exact 4-tuple equality between a final machine state `st'` at `pc = ra` and `out : Qbe3Out`. -/
@[expose] public def Qbe3StateMatchesOut (M : NativeMachine) (b0 b1 b2 : ByteArray)
    (st' : M.abi.T.mach.State) (out : Qbe3Out) : Prop :=
  M.abi.retGpr (M.abi.T.mach.data st') = out.1.toBitVec ∧
  (M.abi.T.mach.mem (M.abi.T.mach.data st')).loadBytes qbe3P0 b0.size =
    some out.2.1.data.toList ∧
  (M.abi.T.mach.mem (M.abi.T.mach.data st')).loadBytes (qbe3P1 b0) b1.size =
    some out.2.2.1.data.toList ∧
  (M.abi.T.mach.mem (M.abi.T.mach.data st')).loadBytes (qbe3P2 b0 b1) b2.size =
    some out.2.2.2.data.toList

/-! ## 2. `LinkedCert` + `ByteSemBridge` Lifting for `evalQbe3Wp` -/

private theorem qbe3ReadOut_extract {b0 b1 b2 : ByteArray} {rets : Tup Val [i64]} {m' : Mem 64}
    {out : Qbe3Out} (h : qbe3ReadOut b0 b1 b2 rets m' = some out) :
    rets.1 = out.1.toBitVec ∧
    m'.loadBytes qbe3P0 b0.size = some out.2.1.data.toList ∧
    m'.loadBytes (qbe3P1 b0) b1.size = some out.2.2.1.data.toList ∧
    m'.loadBytes (qbe3P2 b0 b1) b2.size = some out.2.2.2.data.toList := by
  unfold qbe3ReadOut at h
  cases h0 : m'.loadBytes qbe3P0 b0.size <;>
    cases h1 : m'.loadBytes (qbe3P1 b0) b1.size <;>
    cases h2 : m'.loadBytes (qbe3P2 b0 b1) b2.size <;>
    simp only [h0, h1, h2] at h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Core omnisemantic lifting: any `Qbe3WpSingleton` + verified `LinkedCert` + loaded `CodeImage`
gives `Eventually (stepB img baseAddr) (Qbe3BytePost ... (evalQbe3Wp ...))` at `qbe3BaseAddr`! -/
public theorem qbe3_eventually_byteSem_of_linkedCert
    {Instr Const : Type} {Eff : Type _}
    {O : ByteSemOps Instr Const Eff} (B : ByteSemBridge O)
    [PostPairOk O.mach.abi.T]
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert O.mach.abi.T O.mach.abi.L O.mach.abi.lt O.mach.abi.hcl
      mod [] [] nX maxBound)
    {img : CodeImage} {baseAddr : Int64} {h : O.mach.abi.T.mach.Host}
    (hBase : O.BaseOk baseAddr)
    (hload : O.CodeLoaded img baseAddr h)
    (hinfix : cert.code.IsInfixAt (O.mach.abi.T.mach.prog h) 0)
    (hsz : img.text.size < 2 ^ 63)
    (hno : O.ProgClean (O.progOf h))
    {fn : Sym} {off : Nat} (hent : img.entry? fn = some off)
    {b0 b1 b2 : ByteArray} (hwp : Qbe3WpSingleton mod fn b0 b1 b2)
    {s : O.mach.abi.T.mach.MData} {ra : Int64} {R : Mem 64 → Prop}
    (hconf : Qbe3ConformingCall O.mach img baseAddr b0 b1 b2 s ra (cert.bound fn) R) :
    Eventually (fun st Q => O.effAll (O.stepBDone img baseAddr st) Q)
      (Qbe3BytePost O.mach b0 b1 b2 s ra (cert.bound fn) R (evalQbe3Wp mod fn b0 b1 b2 hwp))
      (O.mach.abi.T.mach.mkState s (O.mach.toAddr (baseAddr + Int64.ofNat off))) := by
  obtain ⟨out, hq⟩ := hwp
  have heval : evalQbe3Wp mod fn b0 b1 b2 ⟨out, hq⟩ = out := evalQbe3Wp_unique ⟨out, hq⟩ hq
  rw [heval]
  rcases hq with ⟨_, _, _, Γ, body, hM, hmem, hwp_body⟩
  let U : QbeUnit := ⟨mod, Γ, hM⟩
  have hfn_spec : O.mach.abi.T.FnSpec h fn (U.nativeSpec fn qbe3InAbi.args.toList)
      (cert.bound fn) nX :=
    fnSpec_native_of_linkedCert U cert (moduleOk_parts hM).1 O.mach.abi.legalSig_i64
      h hinfix (B.hLoaded.labels_unique hload) (l := qbe3InAbi.args.toList) hmem
  have hspec : U.nativeSpec fn qbe3InAbi.args.toList (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
      (fun rets m' => ∃ o : Qbe3Out, qbe3ReadOut b0 b1 b2 rets m' = some o ∧ o = out)
      (fun _ _ _ _ => False) :=
    ⟨body, hmem, hwp_body⟩
  obtain ⟨hlbl, _⟩ := B.hLoaded.entry_label_eq hload hent
  have hev_host := abi_of_returns O.mach.abi h hfn_spec hspec s (O.mach.toAddr ra) R
    hconf.args_in hconf.stack_pre hconf.mem_sep
  rw [hlbl] at hev_host
  have hev_post : Eventually (O.mach.abi.T.mach.step h)
      (Qbe3BytePost O.mach b0 b1 b2 s ra (cert.bound fn) R out)
      (O.mach.abi.T.mach.mkState s (O.mach.toAddr (baseAddr + Int64.ofNat off))) := by
    refine eventually_weaken _ _ _ _ ?_ hev_host
    rintro st ⟨hpc, hcal, hsp, rets, m', ⟨o, hread, rfl⟩, hrets, hmem'⟩
    obtain ⟨hrc_eq, hl0, hl1, hl2⟩ := qbe3ReadOut_extract hread
    have hrc : O.mach.abi.retGpr (O.mach.abi.T.mach.data st) = o.1.toBitVec :=
      (O.mach.abi.retGpr_eq_of_retsIn hrets).trans hrc_eq
    have hsep : (Eq m' ⋆ (O.mach.abi.exitFrame s (cert.bound fn) ⋆ R))
        (O.mach.abi.T.mach.mem (O.mach.abi.T.mach.data st)) :=
      sep_cast hmem' (sep_assoc (Eq m') (O.mach.abi.exitFrame s (cert.bound fn)) R)
    exact ⟨hpc, hcal, hsp, hrc,
      loadBytes_mono_sep hsep hl0,
      loadBytes_mono_sep hsep hl1,
      loadBytes_mono_sep hsep hl2,
      m', hmem'⟩
  exact B.eventually_byte_of_eventually_host hBase hload hsz hno hconf.ra_outside
    (fun _ hp => hp.1) hev_post

/-- **Exact 4-Tuple Operational Soundness (`qbe3_sound_byteSem_of_linkedCert`):**
EVERY terminating `ByteSteps` execution of a verified `LinkedCert` + assembled `CodeImage` at
`qbe3BaseAddr = 0x1000000000` returns the exact 4-tuple `(rc, b0', b1', b2') = evalQbe3Wp ...`! -/
public theorem qbe3_sound_byteSem_of_linkedCert
    {Instr Const : Type} {Eff : Type _}
    {O : ByteSemOps Instr Const Eff} (B : ByteSemBridge O)
    [PostPairOk O.mach.abi.T]
    (hstepSound : ∀ {img baseAddr s st' P},
      O.effAll (O.stepBDone img baseAddr s) P →
      O.effReach st' (O.stepBDone img baseAddr s) → P st')
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert O.mach.abi.T O.mach.abi.L O.mach.abi.lt O.mach.abi.hcl
      mod [] [] nX maxBound)
    {img : CodeImage} {baseAddr : Int64} {h : O.mach.abi.T.mach.Host}
    (hBase : O.BaseOk baseAddr)
    (hload : O.CodeLoaded img baseAddr h)
    (hinfix : cert.code.IsInfixAt (O.mach.abi.T.mach.prog h) 0)
    (hsz : img.text.size < 2 ^ 63)
    (hno : O.ProgClean (O.progOf h))
    {fn : Sym} {off : Nat} (hent : img.entry? fn = some off)
    {b0 b1 b2 : ByteArray} (hwp : Qbe3WpSingleton mod fn b0 b1 b2)
    {s : O.mach.abi.T.mach.MData} {ra : Int64} {R : Mem 64 → Prop}
    (hconf : Qbe3ConformingCall O.mach img baseAddr b0 b1 b2 s ra (cert.bound fn) R)
    {st' : O.mach.abi.T.mach.State}
    (hsteps : Steps (fun (_ : Unit) a b => O.effReach b (O.stepBDone img baseAddr a)) ()
      (O.mach.abi.T.mach.mkState s (O.mach.toAddr (baseAddr + Int64.ofNat off))) st')
    (hpc : O.mach.abi.T.mach.pc st' = O.mach.toAddr ra) :
    Qbe3StateMatchesOut O.mach b0 b1 b2 st' (evalQbe3Wp mod fn b0 b1 b2 hwp) := by
  have hev := qbe3_eventually_byteSem_of_linkedCert B cert hBase hload hinfix hsz hno
    hent hwp hconf
  have hpost := eventually_sound_at_ra (e := ())
    (step1 := fun _ st P => O.effAll (O.stepBDone img baseAddr st) P)
    (stepRel := fun _ a b => O.effReach b (O.stepBDone img baseAddr a))
    (pc := O.mach.abi.T.mach.pc)
    (fun hs hr => hstepSound hs hr)
    (B.hByteStepRelStutter hconf.ra_outside)
    (eventually_weaken _ _ _ _ (fun st hp => ⟨hp.1, hp⟩) hev)
    hsteps hpc
  exact ⟨hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2.1⟩

/-- **Exact 4-Tuple Operational Totality (`qbe3_exists_byteSem_of_linkedCert`):**
THERE EXISTS a terminating `ByteSteps` trace at `qbe3BaseAddr = 0x1000000000` producing the exact
4-tuple `(rc, b0', b1', b2') = evalQbe3Wp ...`! -/
public theorem qbe3_exists_byteSem_of_linkedCert
    {Instr Const : Type} {Eff : Type _}
    {O : ByteSemOps Instr Const Eff} (B : ByteSemBridge O)
    [PostPairOk O.mach.abi.T]
    (hstepExists : ∀ {img baseAddr s P},
      O.effAll (O.stepBDone img baseAddr s) P →
      ∃ st', O.effReach st' (O.stepBDone img baseAddr s) ∧ P st')
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert O.mach.abi.T O.mach.abi.L O.mach.abi.lt O.mach.abi.hcl
      mod [] [] nX maxBound)
    {img : CodeImage} {baseAddr : Int64} {h : O.mach.abi.T.mach.Host}
    (hBase : O.BaseOk baseAddr)
    (hload : O.CodeLoaded img baseAddr h)
    (hinfix : cert.code.IsInfixAt (O.mach.abi.T.mach.prog h) 0)
    (hsz : img.text.size < 2 ^ 63)
    (hno : O.ProgClean (O.progOf h))
    {fn : Sym} {off : Nat} (hent : img.entry? fn = some off)
    {b0 b1 b2 : ByteArray} (hwp : Qbe3WpSingleton mod fn b0 b1 b2)
    {s : O.mach.abi.T.mach.MData} {ra : Int64} {R : Mem 64 → Prop}
    (hconf : Qbe3ConformingCall O.mach img baseAddr b0 b1 b2 s ra (cert.bound fn) R) :
    ∃ st',
      Steps (fun (_ : Unit) a b => O.effReach b (O.stepBDone img baseAddr a)) ()
        (O.mach.abi.T.mach.mkState s (O.mach.toAddr (baseAddr + Int64.ofNat off))) st' ∧
      O.mach.abi.T.mach.pc st' = O.mach.toAddr ra ∧
      Qbe3StateMatchesOut O.mach b0 b1 b2 st' (evalQbe3Wp mod fn b0 b1 b2 hwp) := by
  have hev := qbe3_eventually_byteSem_of_linkedCert B cert hBase hload hinfix hsz hno
    hent hwp hconf
  obtain ⟨st', hsteps, hp⟩ := eventually_exists_steps (e := ())
    (step1 := fun _ st P => O.effAll (O.stepBDone img baseAddr st) P)
    (stepRel := fun _ a b => O.effReach b (O.stepBDone img baseAddr a))
    (fun {_ _ _} hs => hstepExists hs) hev
  exact ⟨st', hsteps, hp.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩

/-! ## 3. CIC Logical Conservativity & Zero-`False`-Equivalence Theorem (`<= std3`) -/

/-- **CIC Conservativity Bridge (`evalQbe3Wp_cic_conservative`):**
Whenever ANY conforming `byteSem` execution of a verified `LinkedCert` + `CodeImage` terminates at
`ra` with observed 4-tuple `obs : Qbe3Out`, the proposition `evalQbe3Wp mod fn b0 b1 b2 hwp = obs`
is **already a theorem of pure CIC (`<= std3`)**! Therefore accelerating `whnf(evalQbe3Wp ...)` to
`obs` via verified native execution is strictly logically conservative over `CIC + std3` (`0` new
provable theorems, `0` custom axioms, immune to `False`-equivalence). -/
public theorem evalQbe3Wp_cic_conservative
    {Instr Const : Type} {Eff : Type _}
    {O : ByteSemOps Instr Const Eff} (B : ByteSemBridge O)
    [PostPairOk O.mach.abi.T]
    (hstepSound : ∀ {img baseAddr s st' P},
      O.effAll (O.stepBDone img baseAddr s) P →
      O.effReach st' (O.stepBDone img baseAddr s) → P st')
    {mod : Module} {nX maxBound : Nat}
    (cert : LinkedCert O.mach.abi.T O.mach.abi.L O.mach.abi.lt O.mach.abi.hcl
      mod [] [] nX maxBound)
    {img : CodeImage} {baseAddr : Int64} {h : O.mach.abi.T.mach.Host}
    (hBase : O.BaseOk baseAddr)
    (hload : O.CodeLoaded img baseAddr h)
    (hinfix : cert.code.IsInfixAt (O.mach.abi.T.mach.prog h) 0)
    (hsz : img.text.size < 2 ^ 63)
    (hno : O.ProgClean (O.progOf h))
    {fn : Sym} {off : Nat} (hent : img.entry? fn = some off)
    {b0 b1 b2 : ByteArray} (hwp : Qbe3WpSingleton mod fn b0 b1 b2)
    {s : O.mach.abi.T.mach.MData} {ra : Int64} {R : Mem 64 → Prop}
    (hconf : Qbe3ConformingCall O.mach img baseAddr b0 b1 b2 s ra (cert.bound fn) R)
    {st' : O.mach.abi.T.mach.State}
    (hsteps : Steps (fun (_ : Unit) a b => O.effReach b (O.stepBDone img baseAddr a)) ()
      (O.mach.abi.T.mach.mkState s (O.mach.toAddr (baseAddr + Int64.ofNat off))) st')
    (hpc : O.mach.abi.T.mach.pc st' = O.mach.toAddr ra)
    {obs : Qbe3Out}
    (hobs : Qbe3StateMatchesOut O.mach b0 b1 b2 st' obs) :
    evalQbe3Wp mod fn b0 b1 b2 hwp = obs := by
  have hmatch := qbe3_sound_byteSem_of_linkedCert B hstepSound cert hBase hload hinfix
    hsz hno hent hwp hconf hsteps hpc
  have hrc : (evalQbe3Wp mod fn b0 b1 b2 hwp).1 = obs.1 := by
    apply UInt64.eq_of_toBitVec_eq
    exact hmatch.1.symm.trans hobs.1
  have hb0 : (evalQbe3Wp mod fn b0 b1 b2 hwp).2.1 = obs.2.1 :=
    ByteArray.ext (Array.ext' (Option.some.inj (hmatch.2.1.symm.trans hobs.2.1)))
  have hb1 : (evalQbe3Wp mod fn b0 b1 b2 hwp).2.2.1 = obs.2.2.1 :=
    ByteArray.ext (Array.ext' (Option.some.inj (hmatch.2.2.1.symm.trans hobs.2.2.1)))
  have hb2 : (evalQbe3Wp mod fn b0 b1 b2 hwp).2.2.2 = obs.2.2.2 :=
    ByteArray.ext (Array.ext' (Option.some.inj (hmatch.2.2.2.symm.trans hobs.2.2.2)))
  exact Prod.ext hrc (Prod.ext hb0 (Prod.ext hb1 hb2))

/-! ## 4. `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 Qbe3ConformingCall
#assert_std3 Qbe3BytePost
#assert_std3 Qbe3StateMatchesOut
#assert_std3 qbe3_eventually_byteSem_of_linkedCert
#assert_std3 qbe3_sound_byteSem_of_linkedCert
#assert_std3 qbe3_exists_byteSem_of_linkedCert
#assert_std3 evalQbe3Wp_cic_conservative

end LeanQbe.T.Native
