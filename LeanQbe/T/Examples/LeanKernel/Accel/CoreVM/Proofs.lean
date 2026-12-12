/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Program
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsDecode
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsStepCall
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsStep
public import LeanQbe.T.Examples.LeanKernel.Accel.Proofs
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# Fuel-Loop, Top-Level `lqb0_exec`, & Closed Module Soundness (`CoreVM.Proofs`)

Architecture-free (`0` ISA imports, `framecalc.check true`, `<= std3`):
1. Direct `wp` call wrappers for `lqb0_step`, `lqb0_validate_mod`, `lqb0_copy_bytes`,
   `lqb0_zero_bytes`, `lqb0_store_le`, and `lqb0_run`.
2. `lqb0_run_wp`: fuel-indexed loop refinement against `InterpSpec.runSteps`.
3. Workspace carving/re-gluing, `initState` / `VmStateOk` init, and `loadLE`/`storeLE` roundtrip
   lemmas.
4. `lqb0_exec_wp`: top-level refinement against `CoreVmExecRel` / `InterpSpec.runSafeLqb0`.
5. Closed `ModuleOk coreVmEnv coreVm_module` witness (`coreVmMod_ok`), guarded by `#assert_std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.CoreVM

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open scoped LeanQbe.T.FC

public section

/-! ## 1. Direct `wp` Call Helpers for `lqb0_run` & `lqb0_exec` -/

theorem wp_call_validate_mod {Γ : Env} (hVal : Γ.Has "lqb0_validate_mod" lqb0ValidateModSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (R : Mem 64 → Prop) (modPtr : BitVec 64)
    (hmod : a1.val = modPtr) (hlen : progBs.length = a2.val.toNat)
    (hm : (Eq (progBs.At modPtr) ⋆ R) m)
    (hkOk : ∀ m0, ValidModBytes progBs m0 → wp Γ Q X (k (1#64, ())) m)
    (hkBad : (∀ m0, ¬ ValidModBytes progBs m0) → wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (.call "lqb0_validate_mod" (as := [i64, i64]) (bs := [i64]) (a1, a2, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hVal (a1.val, a2.val, ()) m _ X ⟨progBs, R, hlen, ?_, hkOk, hkBad⟩
  change (Eq (progBs.At a1.val) ⋆ R) m; rw [hmod]; exact hm

theorem wp_call_copy_bytes {Γ : Env} (hCopy : Γ.Has "lqb0_copy_bytes" lqb0CopyBytesSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    (dstBs srcBs : List UInt8) (R : Mem 64 → Prop) (dstPtr srcPtr : BitVec 64)
    (hdst : a1.val = dstPtr) (hsrc : a2.val = srcPtr)
    (hdstL : dstBs.length = a3.val.toNat) (hsrcL : srcBs.length = a3.val.toNat)
    (hm : (Eq (dstBs.At dstPtr) ⋆ Eq (srcBs.At srcPtr) ⋆ R) m)
    (hk : ∀ m', (Eq (srcBs.At dstPtr) ⋆ Eq (srcBs.At srcPtr) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "lqb0_copy_bytes" (as := [i64, i64, i64]) (bs := []) (a1, a2, a3, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hCopy (a1.val, a2.val, a3.val, ()) m _ X ⟨dstBs, srcBs, R, hdstL, hsrcL, ?_, ?_⟩
  · change (Eq (dstBs.At a1.val) ⋆ Eq (srcBs.At a2.val) ⋆ R) m; rw [hdst, hsrc]; exact hm
  · intro m' hm'; change (Eq (srcBs.At a1.val) ⋆ Eq (srcBs.At a2.val) ⋆ R) m' at hm'
    rw [hdst, hsrc] at hm'; exact hk m' hm'

theorem wp_call_zero_bytes {Γ : Env} (hZero : Γ.Has "lqb0_zero_bytes" lqb0ZeroBytesSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    (dstBs : List UInt8) (R : Mem 64 → Prop) (dstPtr : BitVec 64) (len : Nat)
    (hdst : a1.val = dstPtr) (hlen : a2.val.toNat = len) (hdstL : dstBs.length = len)
    (hm : (Eq (dstBs.At dstPtr) ⋆ R) m)
    (hk : ∀ m', (Eq ((List.replicate len (0 : UInt8)).At dstPtr) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "lqb0_zero_bytes" (as := [i64, i64]) (bs := []) (a1, a2, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hZero (a1.val, a2.val, ()) m _ X ⟨dstBs, R, ?_, ?_, ?_⟩
  · change dstBs.length = a2.val.toNat; rw [hlen]; exact hdstL
  · change (Eq (dstBs.At a1.val) ⋆ R) m; rw [hdst]; exact hm
  · intro m' hm'; change (Eq ((List.replicate a2.val.toNat 0).At a1.val) ⋆ R) m' at hm'
    rw [hdst, hlen] at hm'; exact hk m' hm'

theorem wp_call_store_le8 {Γ : Env} (hStore : Γ.Has "lqb0_store_le" lqb0StoreLeSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    (bs : List UInt8) (R : Mem 64 → Prop) (bufPtr : BitVec 64) (addr val : Nat)
    (hbuf : a1.val = bufPtr) (haddr : a2.val.toNat = addr) (hval : a3.val.toNat = val)
    (hfit : bs.length ≤ 2 ^ 64) (hbd : addr + 8 ≤ bs.length)
    (hm : (Eq (bs.At bufPtr) ⋆ R) m)
    (hk : ∀ bs' m', bs'.length = bs.length →
      bytesToNats bs' = storeLE (bytesToNats bs) addr val 8 →
      (Eq (bs'.At bufPtr) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "lqb0_store_le" (as := [i64, i64, i64, i64]) (bs := [])
      (a1, a2, a3, Arg.imm 8, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hStore (a1.val, a2.val, a3.val, 8, ()) m _ X ⟨bs, R, hfit, by decide, ?_, ?_, ?_⟩
  · change a2.val.toNat + (8 : BitVec 64).toNat ≤ bs.length; rw [haddr]; exact hbd
  · change (Eq (bs.At a1.val) ⋆ R) m; rw [hbuf]; exact hm
  · intro bs' m' hlen hstEq hm'
    rw [haddr, hval] at hstEq
    change (Eq (bs'.At a1.val) ⋆ R) m' at hm'; rw [hbuf] at hm'
    exact hk bs' m' hlen hstEq hm'

theorem wp_call_run {Γ : Env} (hRun : Γ.Has "lqb0_run" lqb0RunSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 a6 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (m0 : FlatMod0) (vmWords : List (BitVec 64))
    (arenaBs : List UInt8) (st : ExecState) (R : Mem 64 → Prop)
    (modPtr arenaPtr vmPtr : BitVec 64)
    (ha1 : a1.val = modPtr) (ha2 : a2.val = BitVec.ofNat 64 m0.fns.length)
    (ha3 : a3.val = BitVec.ofNat 64 m0.maxDepth) (ha4 : a4.val = arenaPtr)
    (ha5 : arenaBs.length = a5.val.toNat) (ha6 : a6.val = vmPtr)
    (hv : ValidModBytes progBs m0) (harenaMax : arenaBs.length ≤ maxArenaLen)
    (hst : VmStateOk m0 vmWords arenaBs st)
    (hm : (Eq (progBs.At modPtr) ⋆ Eq (arenaBs.At arenaPtr) ⋆ array64 vmPtr vmWords ⋆ R) m)
    (hk : match runSteps m0 (vmWords[6]?.getD 0#64).toNat st with
      | .ok (rc, mem') =>
        ∀ arenaBs' vmWords' m',
          arenaBs'.length = arenaBs.length → bytesToNats arenaBs' = mem' →
          vmWords'.length = vmWords.length → vmWords'[5]?.getD 0#64 = BitVec.ofNat 64 rc →
          (Eq (progBs.At modPtr) ⋆ Eq (arenaBs'.At arenaPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m' →
          wp Γ Q X (k (lqb0StatusOk, ())) m'
      | .stuck =>
        ∀ (arenaBs' : List UInt8) (vmWords' : List (BitVec 64)) (m' : Mem 64),
          arenaBs'.length = arenaBs.length → vmWords'.length = vmWords.length →
          (Eq (progBs.At modPtr) ⋆ Eq (arenaBs'.At arenaPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m' →
          wp Γ Q X (k (lqb0StatusStuck, ())) m'
      | .outOfFuel =>
        ∀ (arenaBs' : List UInt8) (vmWords' : List (BitVec 64)) (m' : Mem 64),
          arenaBs'.length = arenaBs.length → vmWords'.length = vmWords.length →
          (Eq (progBs.At modPtr) ⋆ Eq (arenaBs'.At arenaPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m' →
          wp Γ Q X (k (lqb0StatusOutOfFuel, ())) m') :
    wp Γ Q X (.call "lqb0_run" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, a6, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hRun (a1.val, a2.val, a3.val, a4.val, a5.val, a6.val, ()) m _ X
    ⟨progBs, m0, vmWords, arenaBs, st, R, hv, ha2, ha3, ha5, harenaMax, hst, ?_, ?_⟩
  · change (Eq (progBs.At a1.val) ⋆ Eq (arenaBs.At a4.val) ⋆ array64 a6.val vmWords ⋆ R) m
    rw [ha1, ha4, ha6]; exact hm
  · revert hk; cases runSteps m0 (vmWords[6]?.getD 0#64).toNat st with
    | ok p =>
      intro hk a' v' m' h1 h2 h3 h4 hm'
      change (Eq (progBs.At a1.val) ⋆ Eq (a'.At a4.val) ⋆ array64 a6.val v' ⋆ R) m' at hm'
      rw [ha1, ha4, ha6] at hm'; exact hk a' v' m' h1 h2 h3 h4 hm'
    | stuck =>
      intro hk a' v' m' h1 h2 hm'
      change (Eq (progBs.At a1.val) ⋆ Eq (a'.At a4.val) ⋆ array64 a6.val v' ⋆ R) m' at hm'
      rw [ha1, ha4, ha6] at hm'; exact hk a' v' m' h1 h2 hm'
    | outOfFuel =>
      intro hk a' v' m' h1 h2 hm'
      change (Eq (progBs.At a1.val) ⋆ Eq (a'.At a4.val) ⋆ array64 a6.val v' ⋆ R) m' at hm'
      rw [ha1, ha4, ha6] at hm'; exact hk a' v' m' h1 h2 hm'

private theorem wp_store_vm_c0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base ptr : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {aVal : Arg Val i64} {k : Expr Val Cont rs}
    (i : Nat)
    (hsext : BitVec.signExtend 64 (BitVec.ofNat 32 i) * 8#64 = BitVec.ofNat 64 (8 * i))
    (hptr : ptr = base) (hi : i < xs.length)
    (hm : (array64 base xs ⋆ R) m)
    (hk : ∀ m', (array64 base (xs.set i aVal.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (.let_ { sig := [i32], code := .sext 32 64, args := (Arg.imm (BitVec.ofNat 32 i), ()) }
        fun p1 =>
        .let_ { sig := [i64, i64], code := .mul i64, args := (Arg.var p1.1, Arg.imm 8, ()) }
          fun p2 =>
          .let_ { sig := [i64, i64], code := .add i64, args := (Arg.var ptr, Arg.var p2.1, ()) }
            fun p3 => .store aVal (Arg.var p3.1) k) m := by
  refine show wp Γ Q X (.store aVal
    (Arg.var (ptr + BitVec.signExtend 64 (BitVec.ofNat 32 i) * 8#64)) k) m from
    wp_store_vm i ?_ hi hm hk
  change ptr + BitVec.signExtend 64 (BitVec.ofNat 32 i) * 8#64 = base + BitVec.ofNat 64 (8 * i)
  rw [hptr, hsext]

/-! ## 2. Fuel-Loop WP Proof: `lqb0_run_wp` -/

theorem lqb0_run_wp (Γ : Env) (hStep : Γ.Has "lqb0_step" lqb0StepSpec) :
    ∀ xs m Q X, lqb0RunSpec xs m Q X → Func.wp Γ lqb0_run_body xs m Q X := by
  rintro ⟨modPtr, numFns, maxDepth, arenaPtr, arenaLen, vmPtr, ⟨⟩⟩ m Q X
    ⟨progBs, m0, vmWords, arenaBs, st, R, hv, hnfBv, hmdBv, harenaLen, harenaMax, hst, hm, hPost⟩
  unfold Func.wp lqb0_run_body
  have ⟨hvmGe8, _⟩ := vmStateOk_header_lt hst
  c0_hfast_nogrp_nobound
  refine wp_load_vm_sep3 6 rfl (by omega) hm fun rem0 hrem0 => ?_
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (rem, ()) m' =>
    ∃ arenaBs' vmWords' st',
      arenaBs'.length = arenaBs.length ∧
      vmWords'.length = vmWords.length ∧
      VmStateOk m0 vmWords' arenaBs' st' ∧
      runSteps m0 rem.toNat st' = runSteps m0 rem0.toNat st ∧
      (Eq (progBs.At modPtr) ⋆ Eq (arenaBs'.At arenaPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m'
  refine wp_loop_inv Inv (fun (rem, ()) _ => rem.toNat) (fun J hJ => ?_)
    (fun J (rem, ()) m' hInv ih => ?_)
  · c0_hfast_nogrp_nobound; apply hJ
    exact ⟨arenaBs, vmWords, st, rfl, rfl, hst, rfl, hm⟩
  · rcases hInv with ⟨arenaBs', vmWords', st', hAL, hVL, hst', hRunEq, hm'⟩
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    · -- `rem > 0`: step once and dispatch on `stepMod0 m0 st'`
      have hpos : 0 < rem.toNat := by
        have hc : (0 : BitVec 64).toNat < rem.toNat := ‹_›; exact hc
      have hsub1 : (rem - (1 : BitVec 64)).toNat = rem.toNat - 1 := by
        rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl]
        have := rem.isLt; omega
      have hrunUnfold : runSteps m0 rem.toNat st' =
          match stepMod0 m0 st' with
          | .cont st'' => runSteps m0 (rem - (1 : BitVec 64)).toNat st''
          | .halt rc mem' => .ok (rc, mem')
          | .stuck => .stuck := by
        rw [show rem.toNat = (rem.toNat - 1) + 1 by omega, ← hsub1]; rfl
      refine ⟨fun r m1 => wp Γ Q X (let res := r.1; _) m1, X, ?_,
        fun _ _ h => h, fun _ _ _ _ h => h⟩
      refine hStep (modPtr, numFns, maxDepth, arenaPtr, arenaLen, vmPtr, ()) m' _ X
        ⟨progBs, m0, vmWords', arenaBs', st', R, hv, hnfBv, hmdBv,
          hAL.trans harenaLen, hAL.symm ▸ harenaMax, hst', hm', ?_⟩
      cases hs : stepMod0 m0 st' with
      | cont st'' =>
        intro arenaBs'' vmWords'' m1 hAL2 hst'' hm1
        dsimp only [lqb0StepCont]
        c0_hfast_nogrp_nobound
        · exfalso; exact absurd (‹0#64 = 1#64›) (by decide)
        · exfalso; exact (‹¬ 0#64 = 0#64›) rfl
        · refine ih (rem - 1, ()) m1 (by dsimp only; rw [hsub1]; omega) ?_
          have hvmLen'' : vmWords''.length = vmWords.length := by
            rw [hst''.1, ← hst.1]
          have hrun'' : runSteps m0 (rem - (1 : BitVec 64)).toNat st'' =
              runSteps m0 rem0.toNat st := by
            rw [← hRunEq, hrunUnfold, hs]
          exact ⟨arenaBs'', vmWords'', st'', hAL2.trans hAL, hvmLen'', hst'', hrun'', hm1⟩
      | halt rc mem' =>
        intro arenaBs'' vmWords'' m1 hAL2 hmem' hVL2 hrc hm1
        dsimp only [lqb0StepHalt]
        c0_hfast_nogrp_nobound
        · have hrunOk : runSteps m0 (vmWords[6]?.getD 0#64).toNat st = .ok (rc, mem') := by
            rw [← hrem0, ← hRunEq, hrunUnfold, hs]
          rw [hrunOk] at hPost
          exact hPost arenaBs'' vmWords'' m1 (hAL2.trans hAL) hmem' (hVL2.trans hVL) hrc hm1
        · exfalso; exact (‹¬ 1#64 = 1#64›) rfl
        · exfalso; exact (‹¬ 1#64 = 1#64›) rfl
      | stuck =>
        intro arenaBs'' vmWords'' m1 hAL2 hVL2 hm1
        dsimp only [lqb0StepStuck]
        c0_hfast_nogrp_nobound
        · exfalso; exact absurd (‹2#64 = 1#64›) (by decide)
        · have hrunSt : runSteps m0 (vmWords[6]?.getD 0#64).toNat st = .stuck := by
            rw [← hrem0, ← hRunEq, hrunUnfold, hs]
          rw [hrunSt] at hPost
          exact hPost arenaBs'' vmWords'' m1 (hAL2.trans hAL) (hVL2.trans hVL) hm1
        · exfalso; exact absurd (‹2#64 = 0#64›) (by decide)
    · -- `rem == 0`: out of fuel
      have h0 : rem.toNat = 0 := by
        have hc : ¬ (0 : BitVec 64).toNat < rem.toNat := ‹_›
        rw [show (0 : BitVec 64).toNat = 0 from rfl] at hc; omega
      have hrunOof : runSteps m0 (vmWords[6]?.getD 0#64).toNat st = .outOfFuel := by
        rw [← hrem0, ← hRunEq, h0]; rfl
      rw [hrunOof] at hPost
      exact hPost arenaBs' vmWords' m' hAL hVL hm'

/-! ## 3. Pure Workspace, `initState`, `VmStateOk`, & `storeLE`/`loadLE` Lemmas -/

theorem stepInstr_halt_rc_lt {m0 : FlatMod0} {fn : FlatFn0} {st : ExecState} {ins : Instr0}
    {rc : Nat} {mem' : List Nat} (h : stepInstr m0 fn st ins = .halt rc mem') : rc < u64Mod := by
  unfold stepInstr at h; dsimp only at h
  cases hk : opKind ins.op <;> rw [hk] at h <;> dsimp only at h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h
    · cases hgf : getFn? m0.fns ins.imm <;> rw [hgf] at h
      · cases h
      · dsimp only at h; split at h
        · split at h <;> cases h
        · cases h
    · cases h
  · split at h
    · cases hfl : st.frames <;> rw [hfl] at h
      · dsimp only at h; cases h; exact Nat.mod_lt _ (by decide)
      · cases h
    · cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · cases h
  · cases h

theorem runSteps_ok_rc_lt {m0 : FlatMod0} {fuel : Nat} {st : ExecState} {rc : Nat}
    {mem' : List Nat} (h : runSteps m0 fuel st = .ok (rc, mem')) : rc < u64Mod := by
  induction fuel generalizing st with
  | zero => cases h
  | succ k ih =>
    unfold runSteps at h
    cases hs : stepMod0 m0 st with
    | cont st' => rw [hs] at h; exact ih h
    | stuck => rw [hs] at h; cases h
    | halt rc' m' =>
      rw [hs] at h; simp only [Res.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      unfold stepMod0 at hs
      cases hf : getFn? m0.fns st.fnIdx with
      | none => rw [hf] at hs; cases hs
      | some fn =>
        rw [hf] at hs; dsimp only at hs
        cases hi : getInstr? fn.code st.pc with
        | none => rw [hi] at hs; cases hs
        | some ins => rw [hi] at hs; exact stepInstr_halt_rc_lt hs

theorem nthNat_storeLE_lt {mem : List Nat} {addr val k i : Nat} (hi : i < addr) :
    nthNat (storeLE mem addr val k) i = nthNat mem i := by
  induction k generalizing mem addr val with
  | zero => rfl
  | succ k ih =>
    simp only [storeLE]
    rw [ih (by omega), nthNat_setNat_ne (by omega)]

theorem nthNat_storeLE_ge {mem : List Nat} {addr val k i : Nat} (hi : addr + k ≤ i) :
    nthNat (storeLE mem addr val k) i = nthNat mem i := by
  induction k generalizing mem addr val with
  | zero => rfl
  | succ k ih =>
    simp only [storeLE]
    rw [ih (by omega), nthNat_setNat_ne (by omega)]

theorem loadLE_storeLE_self (mem : List Nat) (addr val k : Nat) (hbd : addr + k ≤ mem.length) :
    loadLE (storeLE mem addr val k) addr k = val % 2 ^ (8 * k) := by
  induction k generalizing mem addr val with
  | zero => simp [loadLE, Nat.mod_one]
  | succ k ih =>
    simp only [storeLE, loadLE]
    rw [nthNat_storeLE_lt (by omega), nthNat_setNat_self (by omega), Nat.mod_mod,
      ih (setNat mem addr (val % 256)) (addr + 1) (val / 256) (by rw [setNat_length']; omega)]
    have hpow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    have hq := Nat.div_add_mod (val / 256) (2 ^ (8 * k))
    have hr := Nat.div_add_mod val 256
    have h1 : val % 256 < 256 := Nat.mod_lt val (by decide)
    have h2 : val / 256 % 2 ^ (8 * k) < 2 ^ (8 * k) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hlt : val % 256 + 256 * (val / 256 % 2 ^ (8 * k)) < 256 * 2 ^ (8 * k) := by
      have : 256 * (val / 256 % 2 ^ (8 * k)) + 256 ≤ 256 * 2 ^ (8 * k) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 256 (by omega)
      omega
    have hvalEq : val = 256 * 2 ^ (8 * k) * (val / 256 / 2 ^ (8 * k)) +
        (val % 256 + 256 * (val / 256 % 2 ^ (8 * k))) := by
      calc val = 256 * (val / 256) + val % 256 := hr.symm
        _ = 256 * (2 ^ (8 * k) * (val / 256 / 2 ^ (8 * k)) + val / 256 % 2 ^ (8 * k)) +
            val % 256 := by rw [hq]
        _ = 256 * 2 ^ (8 * k) * (val / 256 / 2 ^ (8 * k)) +
            (val % 256 + 256 * (val / 256 % 2 ^ (8 * k))) := by
          rw [Nat.mul_add, Nat.mul_assoc]; omega
    conv => rhs; rw [hvalEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem loadLE_storeLE_disj_left (mem : List Nat) (off1 k1 off2 val k2 : Nat)
    (hdisj : off1 + k1 ≤ off2) :
    loadLE (storeLE mem off2 val k2) off1 k1 = loadLE mem off1 k1 := by
  induction k1 generalizing off1 with
  | zero => rfl
  | succ k1 ih =>
    simp only [loadLE]
    rw [nthNat_storeLE_lt (by omega), ih (off1 + 1) (by omega)]

theorem loadLE_take_eq (mem : List Nat) (k n : Nat) (h : k ≤ n) :
    loadLE (mem.take n) 0 k = loadLE mem 0 k := by
  suffices ∀ off, off + k ≤ n → loadLE (mem.take n) off k = loadLE mem off k from
    this 0 (by omega)
  clear h
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro off hoff
    simp only [loadLE]
    have hnth : nthNat (mem.take n) off = nthNat mem off := by
      by_cases hlt : off < mem.length
      · rw [nthNat_eq_getElem (by simp; omega), nthNat_eq_getElem hlt, List.getElem_take]
      · have h1 : (mem.take n).length ≤ off := by simp; omega
        have h2 : mem.length ≤ off := by omega
        have hnone : ∀ (xs : List Nat) (i : Nat), xs.length ≤ i → nthNat xs i = 0 := by
          intro xs; induction xs with
          | nil => intro _ _; rfl
          | cons _ rest ihr =>
            intro i hi; cases i with
            | zero => simp at hi
            | succ j => exact ihr j (by simp at hi; omega)
        rw [hnone _ _ h1, hnone _ _ h2]
    rw [hnth, ih (off + 1) (by omega)]

theorem loadLE_drop_eq (mem : List Nat) (off k : Nat) :
    loadLE (mem.drop off) 0 k = loadLE mem off k := by
  suffices ∀ j, loadLE (mem.drop off) j k = loadLE mem (off + j) k by
    simpa using this 0
  intro j
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [loadLE]
    have hnth : nthNat (mem.drop off) j = nthNat mem (off + j) := by
      by_cases hlt : off + j < mem.length
      · rw [nthNat_eq_getElem (by simp; omega), nthNat_eq_getElem hlt, List.getElem_drop]
      · have hnone : ∀ (xs : List Nat) (i : Nat), xs.length ≤ i → nthNat xs i = 0 := by
          intro xs; induction xs with
          | nil => intro _ _; rfl
          | cons _ rest ihr =>
            intro i hi; cases i with
            | zero => simp at hi
            | succ m => exact ihr m (by simp at hi; omega)
        rw [hnone _ _ (by simp; omega), hnone _ _ (by omega)]
    rw [hnth, ih (j + 1), show off + (j + 1) = off + j + 1 by omega]

theorem decodeBytesNatAux_encodeBytesU8 {bs : List UInt8} (hlt : bs.length < 2 ^ 28) :
    decodeBytesNatAux (encodeBytesU8 bs) bs.length = bytesToNats bs := by
  have h1 := decodeBytesNat?_encodeBytesNat (bs := bytesToNats bs) (bytesToNats_lt256 bs)
    (by rw [bytesToNats_length]; exact hlt)
  unfold decodeBytesNat? at h1
  rw [sizedBytesLen?_encodeBytesNat (by rw [bytesToNats_length]; exact hlt)] at h1
  simp only [bytesToNats_length, Option.some.injEq] at h1
  exact h1

theorem initState_none_of_inLen_gt {m0 : FlatMod0} {inBs : List UInt8} {scrLen : Nat}
    (hgt : maxBufLen < inBs.length) : initState m0 (encodeBytesU8 inBs) scrLen = none := by
  unfold initState
  split
  · cases hfl : m0.fns with
    | nil => rfl
    | cons fn0 rest =>
      by_cases h28 : inBs.length < 2 ^ 28
      · have hs := sizedBytesLen?_encodeBytesNat (bs := bytesToNats inBs)
          (by rw [bytesToNats_length]; exact h28)
        rw [bytesToNats_length] at hs
        change (match fn0 :: rest, sizedBytesLen? (encodeBytesU8 inBs) with
          | _ :: _, some inLen => _ | _, _ => none) = none
        rw [show sizedBytesLen? (encodeBytesU8 inBs) = some inBs.length from hs]
        dsimp only
        have hb : Nat.ble inBs.length maxBufLen = false := by
          cases hc : Nat.ble inBs.length maxBufLen with
          | false => rfl | true => have := Nat.ble_eq.mp hc; omega
        rw [hb]; rfl
      · rw [sizedBytesLen?_encodeBytesU8_none (by dsimp only [maxArenaLen]; omega)]
  · rfl

theorem initState_none_of_arena_gt {m0 : FlatMod0} {inBs : List UInt8} {scrLen : Nat}
    (hin : inBs.length ≤ maxBufLen) (hgt : maxArenaLen < inBs.length + m0.outLen + scrLen) :
    initState m0 (encodeBytesU8 inBs) scrLen = none := by
  unfold initState
  split
  · cases hfl : m0.fns with
    | nil => rfl
    | cons fn0 rest =>
      have hs := sizedBytesLen?_encodeBytesNat (bs := bytesToNats inBs)
        (by rw [bytesToNats_length]; dsimp only [maxBufLen] at hin; omega)
      rw [bytesToNats_length] at hs
      change (match fn0 :: rest, sizedBytesLen? (encodeBytesU8 inBs) with
        | _ :: _, some inLen => _ | _, _ => none) = none
      rw [show sizedBytesLen? (encodeBytesU8 inBs) = some inBs.length from hs]
      dsimp only
      have hb : Nat.ble (inBs.length + m0.outLen + scrLen) maxArenaLen = false := by
        cases hc : Nat.ble (inBs.length + m0.outLen + scrLen) maxArenaLen with
        | false => rfl | true => have := Nat.ble_eq.mp hc; omega
      rw [hb, Bool.and_false]; rfl
  · rfl

theorem initState_some_of_valid {m0 : FlatMod0} {inBs : List UInt8} {scrLen : Nat}
    {fn0 : FlatFn0} {rest : List FlatFn0}
    (hhok : headerOk m0 = true) (hfl : m0.fns = fn0 :: rest)
    (hin : inBs.length ≤ maxBufLen) (harena : inBs.length + m0.outLen + scrLen ≤ maxArenaLen) :
    initState m0 (encodeBytesU8 inBs) scrLen =
      some ({ fnIdx := 0, pc := 0,
              regs := [0, inBs.length, inBs.length, m0.outLen, inBs.length + m0.outLen, scrLen] ++
                List.replicate (fn0.numRegs - abiNumArgs) 0,
              mem := bytesToNats (inBs ++ List.replicate (m0.outLen + scrLen) 0),
              frames := [], remDepth := m0.maxDepth }, inBs.length) := by
  unfold initState
  have h28 : inBs.length < 2 ^ 28 := by dsimp only [maxBufLen] at hin; omega
  have hs := sizedBytesLen?_encodeBytesNat (bs := bytesToNats inBs)
    (by rw [bytesToNats_length]; exact h28)
  rw [bytesToNats_length] at hs
  have hdec := decodeBytesNatAux_encodeBytesU8 h28
  have hcond : (Nat.ble inBs.length maxBufLen &&
      Nat.ble (inBs.length + m0.outLen + scrLen) maxArenaLen) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨hin, harena⟩
  have hmem : bytesToNats (inBs ++ List.replicate (m0.outLen + scrLen) 0) =
      bytesToNats inBs ++ List.replicate (m0.outLen + scrLen) 0 := by
    simp [bytesToNats, List.map_replicate]
  simp only [hhok, hfl, ↓reduceIte]
  rw [show sizedBytesLen? (encodeBytesU8 inBs) = some inBs.length from hs]
  simp only [hcond, ↓reduceIte, hdec, hmem]

/-- Pure `VmStateOk` witness for the initialized entry state of `lqb0_exec`. -/
theorem vmStateOk_init {m0 : FlatMod0} {fn0 : FlatFn0} {rest : List FlatFn0}
    {vmWords0 : List (BitVec 64)} {inBs : List UInt8} {scrLen fuel : Nat}
    (hfl : m0.fns = fn0 :: rest) (hnrGe : 6 ≤ fn0.numRegs) (hnrMax : fn0.numRegs ≤ maxRegs)
    (hvmLen : vmWords0.length = vmHeaderWords + (m0.maxDepth + 1) * vmFrameWords)
    (harena : inBs.length + m0.outLen + scrLen ≤ maxArenaLen) :
    let w0 := ((((((((((((((vmWords0.set 0 3).set 1 (BitVec.ofNat 64 fn0.code.length)).set
      2 (BitVec.ofNat 64 fn0.numRegs)).set 3 0).set 4 0).set 5 0).set
      6 (BitVec.ofNat 64 fuel)).set 7 0).set 8 0).set 9 (BitVec.ofNat 64 inBs.length)).set
      10 (BitVec.ofNat 64 inBs.length)).set 11 (BitVec.ofNat 64 m0.outLen)).set
      12 (BitVec.ofNat 64 (inBs.length + m0.outLen))).set 13 (BitVec.ofNat 64 scrLen))
    let wInit := w0.take 14 ++ List.replicate (fn0.numRegs - 6) 0#64 ++
      w0.drop (14 + (fn0.numRegs - 6))
    let arenaBs0 := inBs ++ List.replicate (m0.outLen + scrLen) 0
    let st0 : ExecState :=
      { fnIdx := 0, pc := 0,
        regs := [0, inBs.length, inBs.length, m0.outLen, inBs.length + m0.outLen, scrLen] ++
          List.replicate (fn0.numRegs - abiNumArgs) 0,
        mem := bytesToNats arenaBs0, frames := [], remDepth := m0.maxDepth }
    VmStateOk m0 wInit arenaBs0 st0 ∧ wInit[6]?.getD 0#64 = BitVec.ofNat 64 fuel := by
  intro w0 wInit arenaBs0 st0
  have hge268 : 268 ≤ vmWords0.length := by
    have h1 : 1 * vmFrameWords ≤ (m0.maxDepth + 1) * vmFrameWords :=
      Nat.mul_le_mul_right vmFrameWords (by omega)
    dsimp only [vmHeaderWords, vmFrameWords] at hvmLen h1; omega
  have hw0Len : w0.length = vmWords0.length := by simp [w0]
  have hwInitLen : wInit.length = vmWords0.length := by
    rw [slice_replace_length w0 _ 14 (fn0.numRegs - 6) List.length_replicate
      (by rw [hw0Len]; dsimp only [maxRegs] at hnrMax; omega), hw0Len]
  have hlt14 : ∀ idx, idx < 14 → wInit[idx]?.getD 0#64 = w0[idx]?.getD 0#64 := fun idx hi =>
    slice_replace_getElem?_lt (xs := w0) (repl := List.replicate (fn0.numRegs - 6) 0#64)
      (off := 14) (count := fn0.numRegs - 6) (idx := idx) List.length_replicate
      (by rw [hw0Len]; dsimp only [maxRegs] at hnrMax; omega) hi
  have hfn0 : getFn? m0.fns 0 = some fn0 := by simp [hfl, getFn?]
  have hoff0 : fnWordOff m0.fns 0 + 1 = 3 := by simp [hfl, fnWordOff, fnWordOffAux]
  have hw0_at : ∀ i (v : BitVec 64),
      (i = 0 ∧ v = 3) ∨ (i = 1 ∧ v = BitVec.ofNat 64 fn0.code.length) ∨
      (i = 2 ∧ v = BitVec.ofNat 64 fn0.numRegs) ∨ (i = 3 ∧ v = 0) ∨ (i = 4 ∧ v = 0) ∨
      (i = 6 ∧ v = BitVec.ofNat 64 fuel) ∨ (i = 8 ∧ v = 0) ∨
      (i = 9 ∧ v = BitVec.ofNat 64 inBs.length) ∨ (i = 10 ∧ v = BitVec.ofNat 64 inBs.length) ∨
      (i = 11 ∧ v = BitVec.ofNat 64 m0.outLen) ∨
      (i = 12 ∧ v = BitVec.ofNat 64 (inBs.length + m0.outLen)) ∨
      (i = 13 ∧ v = BitVec.ofNat 64 scrLen) → w0[i]?.getD 0#64 = v := by
    intro i v h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [w0]
      repeat rw [vm_set_getElem?_ne (by decide)]
      exact vm_set_getElem?_self (by (try simp only [List.length_set]); omega)
  refine ⟨⟨by rw [hwInitLen, hvmLen], by simp [st0], rfl, fn0, hfn0,
    by rw [hlt14 0 (by decide), hoff0]; exact hw0_at 0 3 (Or.inl ⟨rfl, rfl⟩),
    by rw [hlt14 1 (by decide)]; exact hw0_at 1 _ (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    by rw [hlt14 2 (by decide)]; exact hw0_at 2 _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    by rw [hlt14 3 (by decide)]; exact hw0_at 3 0 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
    by rw [hlt14 4 (by decide)]
       exact hw0_at 4 0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))),
    by dsimp only [st0, u64Mod]; omega, ?_, trivial⟩,
    by rw [hlt14 6 (by decide)]
       exact hw0_at 6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩
  refine ⟨by simp [st0, abiNumArgs]; omega, hnrMax, fun r hr => ?_⟩
  have hslot : vmHeaderWords + 0 * vmFrameWords + r = 8 + r := rfl
  dsimp only [st0, List.length_nil]; rw [hslot]
  have hu64 : ∀ n, n ≤ maxArenaLen → n < u64Mod := fun n hn => by
    dsimp only [maxArenaLen, u64Mod] at hn ⊢; omega
  match r with
  | 0 =>
    rw [hlt14 8 (by decide)]
    simp only [List.cons_append, List.nil_append, nthNat]
    exact ⟨by dsimp only [u64Mod]; omega, hw0_at 8 0 (by simp)⟩
  | 1 =>
    rw [hlt14 9 (by decide)]
    simp only [List.cons_append, List.nil_append, nthNat]
    exact ⟨hu64 _ (by omega), hw0_at 9 _ (by simp)⟩
  | 2 =>
    rw [hlt14 10 (by decide)]
    simp only [List.cons_append, List.nil_append, nthNat]
    exact ⟨hu64 _ (by omega), hw0_at 10 _ (by simp)⟩
  | 3 =>
    rw [hlt14 11 (by decide)]
    simp only [List.cons_append, List.nil_append, nthNat]
    exact ⟨hu64 _ (by omega), hw0_at 11 _ (by simp)⟩
  | 4 =>
    rw [hlt14 12 (by decide)]
    simp only [List.cons_append, List.nil_append, nthNat]
    exact ⟨hu64 _ (by omega), hw0_at 12 _ (by simp)⟩
  | 5 =>
    rw [hlt14 13 (by decide)]
    simp only [List.cons_append, List.nil_append, nthNat]
    exact ⟨hu64 _ (by omega), hw0_at 13 _ (by simp)⟩
  | k + 6 =>
    have h1 := slice_replace_getElem?_mid (xs := w0) (repl := List.replicate (fn0.numRegs - 6) 0#64)
      (off := 14) (count := fn0.numRegs - 6) (j := k) List.length_replicate
      (by rw [hw0Len]; dsimp only [maxRegs] at hnrMax; omega) (by omega)
    rw [show 8 + (k + 6) = 14 + k by omega, h1, List.getElem_replicate]
    have hnth : nthNat st0.regs (k + 6) = 0 := by
      simp only [st0]
      rw [nthNat_append_right (by simp) (by simp [abiNumArgs]; omega), nthNat_replicate_zero]
    rw [hnth]; exact ⟨by dsimp only [u64Mod]; omega, rfl⟩

/-- Carve `Eq (workBs.At workPtr)` into `(hdr16, arenaIn0, arenaRest0, arenaPad, vmWords0, slack)`,
placing `vmWords0` at 8-byte-aligned offset `16 + ((inLen + restLen + 7) / 8) * 8`. -/
theorem workBs_carve5 {workPtr : BitVec 64} {workBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (inLen restLen maxDepth : Nat)
    (hneed : requiredWorkLen (inLen + restLen) maxDepth ≤ workBs.length)
    (hfit : workBs.length ≤ 2 ^ 64)
    (hm : (Eq (workBs.At workPtr) ⋆ R) m) :
    ∃ (hdr16 arenaIn0 arenaRest0 arenaPad slack : List UInt8) (vmWords0 : List (BitVec 64)),
      hdr16.length = 16 ∧ arenaIn0.length = inLen ∧ arenaRest0.length = restLen ∧
      arenaPad.length = ((inLen + restLen + 7) / 8) * 8 - (inLen + restLen) ∧
      vmWords0.length = vmHeaderWords + (maxDepth + 1) * vmFrameWords ∧
      slack.length = workBs.length - requiredWorkLen (inLen + restLen) maxDepth ∧
      (Eq (hdr16.At workPtr) ⋆
        Eq (arenaIn0.At (workPtr + 16#64)) ⋆
        Eq (arenaRest0.At (workPtr + 16#64 + BitVec.ofNat 64 inLen)) ⋆
        Eq (arenaPad.At (workPtr + 16#64 + BitVec.ofNat 64 (inLen + restLen))) ⋆
        array64 (workPtr + 16#64 + BitVec.ofNat 64 (((inLen + restLen + 7) / 8) * 8)) vmWords0 ⋆
        Eq (slack.At (workPtr + BitVec.ofNat 64 (requiredWorkLen (inLen + restLen) maxDepth))) ⋆
        R) m := by
  let arenaLen := inLen + restLen
  let arenaAligned := ((arenaLen + 7) / 8) * 8
  let padLen := arenaAligned - arenaLen
  let vmWordsN := vmHeaderWords + (maxDepth + 1) * vmFrameWords
  let vmBytesN := 8 * vmWordsN
  have halignGe : arenaLen ≤ arenaAligned := by dsimp only [arenaAligned]; omega
  have hreq : requiredWorkLen arenaLen maxDepth = 16 + arenaAligned + vmBytesN := by
    dsimp only [requiredWorkLen, vmResultHdrBytes, vmFrameBytes, vmBytesN, vmWordsN,
      vmHeaderWords, vmFrameWords, arenaAligned]; omega
  have hneed' : 16 + inLen + restLen + padLen + vmBytesN ≤ workBs.length := by
    have : requiredWorkLen (inLen + restLen) maxDepth =
        16 + inLen + restLen + padLen + vmBytesN := by
      rw [show inLen + restLen = arenaLen from rfl, hreq]
      dsimp only [arenaLen, padLen]; omega
    omega
  have hmBA : (byteArr workPtr workBs ⋆ R) m := by rwa [byteArr_eq_At workPtr workBs hfit]
  rw [byteArr_split workPtr workBs (by omega : 16 ≤ workBs.length)] at hmBA
  let hdr16 := workBs.take 16
  let tail1 := workBs.drop 16
  have hlenH : hdr16.length = 16 := List.length_take_of_le (by omega)
  have hlenT1 : tail1.length = workBs.length - 16 := List.length_drop
  rw [byteArr_split (workPtr + 16#64) tail1 (by omega : inLen ≤ tail1.length)] at hmBA
  let arenaIn0 := tail1.take inLen
  let tail2 := tail1.drop inLen
  have hlenI : arenaIn0.length = inLen := List.length_take_of_le (by omega)
  have hlenT2 : tail2.length = workBs.length - 16 - inLen := by simp [tail2, hlenT1]
  rw [byteArr_split (workPtr + 16#64 + BitVec.ofNat 64 inLen) tail2
    (by omega : restLen ≤ tail2.length)] at hmBA
  let arenaRest0 := tail2.take restLen
  let tail3 := tail2.drop restLen
  have hlenR : arenaRest0.length = restLen := List.length_take_of_le (by omega)
  have hlenT3 : tail3.length = workBs.length - 16 - inLen - restLen := by simp [tail3, hlenT2]
  have hpPad : workPtr + 16#64 + BitVec.ofNat 64 inLen + BitVec.ofNat 64 restLen =
      workPtr + 16#64 + BitVec.ofNat 64 arenaLen := ptr_add_ofNat_assoc _ _ _
  rw [hpPad, byteArr_split (workPtr + 16#64 + BitVec.ofNat 64 arenaLen) tail3
    (by omega : padLen ≤ tail3.length)] at hmBA
  let arenaPad := tail3.take padLen
  let tail4 := tail3.drop padLen
  have hlenP : arenaPad.length = padLen := List.length_take_of_le (by omega)
  have hlenT4 : tail4.length = workBs.length - 16 - inLen - restLen - padLen := by
    simp [tail4, hlenT3]
  have hpVm : workPtr + 16#64 + BitVec.ofNat 64 arenaLen + BitVec.ofNat 64 padLen =
      workPtr + 16#64 + BitVec.ofNat 64 arenaAligned := by
    rw [ptr_add_ofNat_assoc, show arenaLen + padLen = arenaAligned by dsimp only [padLen]; omega]
  rw [hpVm, byteArr_split (workPtr + 16#64 + BitVec.ofNat 64 arenaAligned) tail4
    (by omega : vmBytesN ≤ tail4.length)] at hmBA
  let vmBs := tail4.take vmBytesN
  let slack := tail4.drop vmBytesN
  have hlenV : vmBs.length = vmBytesN := List.length_take_of_le (by omega)
  have hlenS : slack.length = workBs.length - requiredWorkLen arenaLen maxDepth := by
    simp [slack, hlenT4, hreq, padLen, arenaLen]; omega
  have hpSl : workPtr + 16#64 + BitVec.ofNat 64 arenaAligned + BitVec.ofNat 64 vmBytesN =
      workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLen maxDepth) := by
    rw [ptr_add_ofNat_assoc workPtr 16 arenaAligned, ptr_add_ofNat_assoc, ← hreq]
  rw [hpSl] at hmBA
  have hmVmFirst : (byteArr (workPtr + 16#64 + BitVec.ofNat 64 arenaAligned) vmBs ⋆
      (byteArr workPtr hdr16 ⋆ byteArr (workPtr + 16#64) arenaIn0 ⋆
        byteArr (workPtr + 16#64 + BitVec.ofNat 64 inLen) arenaRest0 ⋆
        byteArr (workPtr + 16#64 + BitVec.ofNat 64 arenaLen) arenaPad ⋆
        byteArr (workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLen maxDepth)) slack ⋆ R)) m := by
    framecalc using hmBA
  rcases sep_iff.mp hmVmFirst with ⟨ml, mr, hun, hdisj, hl, hr⟩
  obtain ⟨vmWords0, hvmLen0, hvmArr⟩ := byteArr_to_array64 vmWordsN hlenV (by omega) hl
  have hmArr : (array64 (workPtr + 16#64 + BitVec.ofNat 64 arenaAligned) vmWords0 ⋆
      (byteArr workPtr hdr16 ⋆ byteArr (workPtr + 16#64) arenaIn0 ⋆
        byteArr (workPtr + 16#64 + BitVec.ofNat 64 inLen) arenaRest0 ⋆
        byteArr (workPtr + 16#64 + BitVec.ofNat 64 arenaLen) arenaPad ⋆
        byteArr (workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLen maxDepth)) slack ⋆ R)) m :=
    sep_iff.mpr ⟨ml, mr, hun, hdisj, hvmArr, hr⟩
  rw [byteArr_eq_At workPtr hdr16 (by omega),
    byteArr_eq_At (workPtr + 16#64) arenaIn0 (by omega),
    byteArr_eq_At (workPtr + 16#64 + BitVec.ofNat 64 inLen) arenaRest0 (by omega),
    byteArr_eq_At (workPtr + 16#64 + BitVec.ofNat 64 arenaLen) arenaPad (by omega),
    byteArr_eq_At (workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLen maxDepth)) slack
      (by omega)] at hmArr
  exact ⟨hdr16, arenaIn0, arenaRest0, arenaPad, slack, vmWords0,
    hlenH, hlenI, hlenR, hlenP, hvmLen0, hlenS, by framecalc using hmArr⟩

/-- Re-glue `(hdr16, arenaBs', arenaPad, vmWords', slack)` back into a single
`Eq (workBs'.At workPtr)`. -/
theorem workBs_glue4 {workPtr : BitVec 64} {hdr16 arenaBs' arenaPad slack : List UInt8}
    {vmWords' : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {arenaLen maxDepth workLen : Nat}
    (hlenH : hdr16.length = 16) (hlenA : arenaBs'.length = arenaLen)
    (hlenP : arenaPad.length = ((arenaLen + 7) / 8) * 8 - arenaLen)
    (hlenV : vmWords'.length = vmHeaderWords + (maxDepth + 1) * vmFrameWords)
    (hlenS : slack.length = workLen - requiredWorkLen arenaLen maxDepth)
    (hneed : requiredWorkLen arenaLen maxDepth ≤ workLen) (hfit : workLen ≤ 2 ^ 64)
    (hm : (Eq (hdr16.At workPtr) ⋆ Eq (arenaBs'.At (workPtr + 16#64)) ⋆
      Eq (arenaPad.At (workPtr + 16#64 + BitVec.ofNat 64 arenaLen)) ⋆
      array64 (workPtr + 16#64 + BitVec.ofNat 64 (((arenaLen + 7) / 8) * 8)) vmWords' ⋆
      Eq (slack.At (workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLen maxDepth))) ⋆ R) m) :
    ∃ workBs' : List UInt8,
      workBs'.length = workLen ∧
      workBs'.take 16 = hdr16 ∧
      (workBs'.drop 16).take arenaLen = arenaBs' ∧
      (Eq (workBs'.At workPtr) ⋆ R) m := by
  let arenaAligned := ((arenaLen + 7) / 8) * 8
  have halignGe : arenaLen ≤ arenaAligned := by dsimp only [arenaAligned]; omega
  have hmV : (array64 (workPtr + 16#64 + BitVec.ofNat 64 arenaAligned) vmWords' ⋆
      (Eq (hdr16.At workPtr) ⋆ Eq (arenaBs'.At (workPtr + 16#64)) ⋆
        Eq (arenaPad.At (workPtr + 16#64 + BitVec.ofNat 64 arenaLen)) ⋆
        Eq (slack.At (workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLen maxDepth))) ⋆ R)) m := by
    framecalc using hm
  obtain ⟨vmBs', hvmBsL, hmBA⟩ := array64_to_byteArr_frame hmV
  have hreq : requiredWorkLen arenaLen maxDepth = 16 + arenaAligned + 8 * vmWords'.length := by
    rw [hlenV]; dsimp only [requiredWorkLen, vmResultHdrBytes, vmFrameBytes, vmHeaderWords,
      vmFrameWords, arenaAligned]; omega
  rw [← byteArr_eq_At workPtr hdr16 (by omega),
    ← byteArr_eq_At (workPtr + 16#64) arenaBs' (by omega),
    ← byteArr_eq_At (workPtr + 16#64 + BitVec.ofNat 64 arenaLen) arenaPad (by omega),
    ← byteArr_eq_At (workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLen maxDepth)) slack
      (by omega)] at hmBA
  have hmOrd : (((((byteArr workPtr hdr16 ⋆ byteArr (workPtr + 16#64) arenaBs') ⋆
      byteArr (workPtr + 16#64 + BitVec.ofNat 64 arenaLen) arenaPad) ⋆
      byteArr (workPtr + 16#64 + BitVec.ofNat 64 arenaAligned) vmBs') ⋆
      byteArr (workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLen maxDepth)) slack) ⋆ R) m := by
    framecalc using hmBA
  rw [byteArr_join (by rw [hlenH] : workPtr + 16#64 = workPtr + BitVec.ofNat 64 hdr16.length),
    byteArr_join (by rw [ptr_add_ofNat_assoc, List.length_append, hlenH, hlenA]),
    byteArr_join (by
      rw [ptr_add_ofNat_assoc, List.length_append, List.length_append, hlenH, hlenA, hlenP,
        show 16 + arenaLen + (((arenaLen + 7) / 8) * 8 - arenaLen) = 16 + arenaAligned by
          dsimp only [arenaAligned]; omega]),
    byteArr_join (by
      rw [List.length_append, List.length_append, List.length_append, hlenH, hlenA, hlenP,
        hvmBsL, show 16 + arenaLen + (((arenaLen + 7) / 8) * 8 - arenaLen) + 8 * vmWords'.length =
          requiredWorkLen arenaLen maxDepth by
        rw [hreq]; dsimp only [arenaAligned]; omega])] at hmOrd
  let workBs' := hdr16 ++ arenaBs' ++ arenaPad ++ vmBs' ++ slack
  have hlenW : workBs'.length = workLen := by
    simp only [workBs', List.length_append, hlenH, hlenA, hlenP, hvmBsL, hlenS]; omega
  rw [byteArr_eq_At workPtr workBs' (by omega)] at hmOrd
  refine ⟨workBs', hlenW, ?_, ?_, hmOrd⟩
  · simp [workBs', List.append_assoc, List.take_append_of_le_length (by omega : 16 ≤ hdr16.length),
      List.take_of_length_le (by omega : hdr16.length ≤ 16)]
  · have hdrop : workBs'.drop 16 = arenaBs' ++ arenaPad ++ vmBs' ++ slack := by
      have hcat : workBs' = hdr16 ++ (arenaBs' ++ arenaPad ++ vmBs' ++ slack) := by
        simp [workBs', List.append_assoc]
      rw [hcat, List.drop_append_of_le_length (by omega), ← hlenH, List.drop_length,
        List.nil_append]
    rw [hdrop, show arenaBs' ++ arenaPad ++ vmBs' ++ slack =
        arenaBs' ++ (arenaPad ++ vmBs' ++ slack) by simp [List.append_assoc],
      List.take_append_of_le_length (by omega), ← hlenA, List.take_length]

private theorem coreVmExecRel_of_ok {progBs inBs workBs' hdr16 hdr1 hdr2 arenaBs' : List UInt8}
    {m0 : FlatMod0} {st0 : ExecState}
    {scrLen fuel workLen rc : Nat} {mem' : List Nat}
    (hv : ValidModBytes progBs m0)
    (hworkGe : requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth ≤ workLen)
    (hst0Eq : initState m0 (encodeBytesU8 inBs) scrLen = some (st0, inBs.length))
    (hrunRes : runSteps m0 fuel st0 = .ok (rc, mem'))
    (hWL' : workBs'.length = workLen) (hTake16 : workBs'.take 16 = hdr2)
    (hDropA : (workBs'.drop 16).take (inBs.length + m0.outLen + scrLen) = arenaBs')
    (hH : hdr16.length = 16) (hH1 : hdr1.length = 16)
    (hst1 : bytesToNats hdr1 = storeLE (bytesToNats hdr16) 0 rc 8)
    (hst2 : bytesToNats hdr2 = storeLE (bytesToNats hdr1) 8 m0.outLen 8)
    (hmem' : bytesToNats arenaBs' = mem') :
    CoreVmExecRel progBs inBs scrLen fuel workLen lqb0StatusOk workBs' := by
  obtain ⟨hlenLt, _, _, _, _, _, _, _, _, houtLe, _⟩ := validModBytes_props hv
  have hrcLt : rc < u64Mod := runSteps_ok_rc_lt hrunRes
  have hnotLt : ¬ workLen < requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth := by
    omega
  refine ⟨hWL', ?_⟩
  unfold runSafeLqb0 runSafeMod0
  simp only [hv.2.1, hlenLt, ↓reduceIte, hst0Eq, hnotLt, hrunRes]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · have h8 : workBs'.take 8 = hdr2.take 8 := by
      rw [← hTake16, List.take_take, Nat.min_eq_left (by decide)]
    rw [h8]; dsimp only [decodeU64LE, bytesToNats]; rw [List.map_take]
    change loadLE ((bytesToNats hdr2).take 8) 0 8 = rc
    rw [loadLE_take_eq _ 8 8 (by decide), hst2,
      loadLE_storeLE_disj_left _ 0 8 8 m0.outLen 8 (by decide), hst1,
      loadLE_storeLE_self _ 0 rc 8 (by rw [bytesToNats_length]; omega), Nat.mod_eq_of_lt hrcLt]
  · have h8 : (workBs'.drop 8).take 8 = hdr2.drop 8 := by
      rw [← hTake16, List.drop_take]
    rw [h8]; dsimp only [decodeU64LE, bytesToNats]; rw [List.map_drop]
    change loadLE ((bytesToNats hdr2).drop 8) 0 8 = m0.outLen
    rw [loadLE_drop_eq, hst2,
      loadLE_storeLE_self _ 8 m0.outLen 8 (by rw [bytesToNats_length]; omega),
      Nat.mod_eq_of_lt (by dsimp only [maxBufLen] at houtLe; omega)]
  · have houtSlice : (workBs'.drop (vmResultHdrBytes + inBs.length)).take m0.outLen =
        (arenaBs'.drop inBs.length).take m0.outLen := by
      rw [← hDropA, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
    rw [houtSlice]; dsimp only [encodeBytesU8, bytesToNats]
    rw [List.map_take, List.map_drop, ← show bytesToNats arenaBs' = mem' from hmem']; rfl

private theorem coreVmExecRel_of_stuck {progBs inBs workBs' : List UInt8}
    {m0 : FlatMod0} {st0 : ExecState} {scrLen fuel workLen : Nat}
    (hv : ValidModBytes progBs m0)
    (hworkGe : requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth ≤ workLen)
    (hst0Eq : initState m0 (encodeBytesU8 inBs) scrLen = some (st0, inBs.length))
    (hrunRes : runSteps m0 fuel st0 = .stuck)
    (hWL' : workBs'.length = workLen) :
    CoreVmExecRel progBs inBs scrLen fuel workLen lqb0StatusStuck workBs' := by
  have hlenLt := (validModBytes_props hv).1
  have hnotLt : ¬ workLen < requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth := by
    omega
  refine ⟨hWL', ?_⟩
  unfold runSafeLqb0 runSafeMod0
  simp only [hv.2.1, hlenLt, ↓reduceIte, hst0Eq, hnotLt, hrunRes]

private theorem coreVmExecRel_of_outOfFuel {progBs inBs workBs' : List UInt8}
    {m0 : FlatMod0} {st0 : ExecState} {scrLen fuel workLen : Nat}
    (hv : ValidModBytes progBs m0)
    (hworkGe : requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth ≤ workLen)
    (hst0Eq : initState m0 (encodeBytesU8 inBs) scrLen = some (st0, inBs.length))
    (hrunRes : runSteps m0 fuel st0 = .outOfFuel)
    (hWL' : workBs'.length = workLen) :
    CoreVmExecRel progBs inBs scrLen fuel workLen lqb0StatusOutOfFuel workBs' := by
  have hlenLt := (validModBytes_props hv).1
  have hnotLt : ¬ workLen < requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth := by
    omega
  refine ⟨hWL', ?_⟩
  unfold runSafeLqb0 runSafeMod0
  simp only [hv.2.1, hlenLt, ↓reduceIte, hst0Eq, hnotLt, hrunRes]

private theorem bv64_arena_toNat {inLen outBv scrBv : BitVec 64} {inN outN scrN : Nat}
    (hin : inLen.toNat = inN) (hout : outBv.toNat = outN) (hscr : scrBv.toNat = scrN)
    (hinLe : inN ≤ maxBufLen) (houtLe : outN ≤ maxBufLen) (hscrLe : scrN ≤ maxArenaLen) :
    (inLen + outBv + scrBv).toNat = inN + outN + scrN := by
  rw [BitVec.toNat_add, BitVec.toNat_add, hin, hout, hscr]
  dsimp only [maxBufLen, maxArenaLen] at hinLe houtLe hscrLe
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv64_eq_ofNat_of_toNat {v : BitVec 64} {n : Nat} (hv : v.toNat = n) :
    v = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hv ▸ v.isLt)])

private theorem bv64_zeroCnt_eq {x : BitVec 64} {n : Nat}
    (hx : x = BitVec.ofNat 64 n) (hge : 6 ≤ n) (hle : n ≤ maxRegs) :
    (x - (6 : BitVec 64)).toNat = n - 6 := by
  dsimp only [maxRegs] at hle
  rw [hx, BitVec.toNat_sub, BitVec.toNat_ofNat, show (6 : BitVec 64).toNat = 6 from rfl]
  omega

private theorem bv64_align8_toNat {v : BitVec 64} {n : Nat}
    (hv : v.toNat = n) (hle : n ≤ maxArenaLen) :
    (((v + 7) >>> (3 : Nat)) <<< (3 : Nat)).toNat = ((n + 7) / 8) * 8 := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, hv]
  have h7 : (7 : BitVec 64).toNat = 7 := rfl
  rw [h7]
  dsimp only [maxArenaLen] at hle
  rw [Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem needWork_expr_eq {arenaN mdN : Nat}
    (harenaLe : arenaN ≤ maxArenaLen) (hmdLe : mdN ≤ maxAllowedDepth) :
    (BitVec.toNat (16 : BitVec 64) + ((arenaN + 7) / 8) * 8 + BitVec.toNat (64 : BitVec 64) +
      (mdN + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64 * BitVec.toNat (2080 : BitVec 64)) % 2 ^ 64 =
      requiredWorkLen arenaN mdN := by
  have h16 : BitVec.toNat (16 : BitVec 64) = 16 := rfl
  have h64 : BitVec.toNat (64 : BitVec 64) = 64 := rfl
  have h1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h2080 : BitVec.toNat (2080 : BitVec 64) = 2080 := rfl
  rw [h16, h64, h1, h2080]
  dsimp only [requiredWorkLen, vmResultHdrBytes, vmHeaderWords, vmFrameBytes,
    maxArenaLen, maxAllowedDepth] at harenaLe hmdLe ⊢
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-! ## 4. Top-Level Entry WP Proof: `lqb0_exec_wp` -/

theorem lqb0_exec_wp (Γ : Env)
    (hVal : Γ.Has "lqb0_validate_mod" lqb0ValidateModSpec)
    (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hStore : Γ.Has "lqb0_store_le" lqb0StoreLeSpec)
    (hCopyB : Γ.Has "lqb0_copy_bytes" lqb0CopyBytesSpec)
    (hZeroB : Γ.Has "lqb0_zero_bytes" lqb0ZeroBytesSpec)
    (hZeroU : Γ.Has "lqb0_zero_u64s" lqb0ZeroU64sSpec)
    (hRun : Γ.Has "lqb0_run" lqb0RunSpec) :
    ∀ xs m Q X, lqb0ExecSpec xs m Q X → Func.wp Γ lqb0_exec_body xs m Q X := by
  rintro ⟨modPtr, modLen, inPtr, inLen, workPtr, cfgPtr, ⟨⟩⟩ m Q X
    ⟨progBs, inBs, workBs, cfgBs, R, hmodL, hinL, hcfgL, hworkL, hworkLt64, hm, hPost⟩
  unfold Func.wp lqb0_exec_body
  let scrLen := decodeU64LE (cfgBs.take 8)
  let fuel := decodeU64LE ((cfgBs.drop 8).take 8)
  let workLen := decodeU64LE (cfgBs.drop 16)
  c0_hfast_nogrp_nobound
  refine wp_call_validate_mod hVal progBs
    (Eq (inBs.At inPtr) ⋆ Eq (workBs.At workPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R)
    modPtr rfl hmodL (by framecalc using hm) ?_ ?_
  · -- Valid module `m0`
    intro m0 hv
    obtain ⟨hlenLt, hmod8, hge2, hmag, hnf, hout, hmd, hnfPos, hnfLt, houtLe, hmdLe⟩ :=
      validModBytes_props hv
    have hfitProg : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
    have hfitCfg : cfgBs.length ≤ 2 ^ 64 := by omega
    have hscrEq : loadLE (bytesToNats cfgBs) 0 8 = scrLen := by
      dsimp only [scrLen, decodeU64LE, bytesToNats]; rw [List.map_take]
      exact (loadLE_take_eq (bytesToNats cfgBs) 8 8 (by decide)).symm
    have hfuelEq : loadLE (bytesToNats cfgBs) 8 8 = fuel := by
      dsimp only [fuel, decodeU64LE, bytesToNats]; rw [List.map_take, List.map_drop]
      rw [loadLE_take_eq _ 8 8 (by decide), loadLE_drop_eq]
    have hworkEq : loadLE (bytesToNats cfgBs) 16 8 = workLen := by
      dsimp only [workLen, decodeU64LE, bytesToNats]; rw [List.map_drop, loadLE_drop_eq]
    c0_hfast_nogrp_nobound
    · exfalso; exact absurd hc (by decide)
    clear hc
    refine wp_call_load_le8 hLoad progBs
      (Eq (inBs.At inPtr) ⋆ Eq (workBs.At workPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R)
      modPtr 0 rfl (by decide) hfitProg (by omega) (by framecalc using hm) fun w0 hw0 => ?_
    c0_hfast_nogrp_nobound
    refine wp_call_load_le8 hLoad progBs
      (Eq (inBs.At inPtr) ⋆ Eq (workBs.At workPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R)
      modPtr 8 rfl (by decide) hfitProg (by omega) (by framecalc using hm) fun w1 hw1 => ?_
    c0_hfast_nogrp_nobound
    refine wp_call_load_le8 hLoad cfgBs
      (Eq (progBs.At modPtr) ⋆ Eq (inBs.At inPtr) ⋆ Eq (workBs.At workPtr) ⋆ R)
      cfgPtr 0 rfl (by decide) hfitCfg (by omega) (by framecalc using hm) fun scrBv hscrBv => ?_
    c0_hfast_nogrp_nobound
    refine wp_call_load_le8 hLoad cfgBs
      (Eq (progBs.At modPtr) ⋆ Eq (inBs.At inPtr) ⋆ Eq (workBs.At workPtr) ⋆ R)
      cfgPtr 8 rfl (by decide) hfitCfg (by omega) (by framecalc using hm) fun fuelBv hfuelBv => ?_
    c0_hfast_nogrp_nobound
    refine wp_call_load_le8 hLoad cfgBs
      (Eq (progBs.At modPtr) ⋆ Eq (inBs.At inPtr) ⋆ Eq (workBs.At workPtr) ⋆ R)
      cfgPtr 16 rfl (by decide) hfitCfg (by omega) (by framecalc using hm) fun workBv hworkBv => ?_
    have hnfBv : w0 >>> 32 = BitVec.ofNat 64 m0.fns.length := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_shr32_u32_ofNat, hw0, hnf, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by dsimp only [u32Mod] at hnfLt; omega)]
    have houtBv : (w1 &&& 0xFFFFFFFF).toNat = m0.outLen := by
      rw [BitVec.toNat_and, hw1, show (0xFFFFFFFF : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; exact hout
    have hmdBv : w1 >>> 32 = BitVec.ofNat 64 m0.maxDepth := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_shr32_u32_ofNat, hw1, hmd, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by dsimp only [maxAllowedDepth] at hmdLe; omega)]
    have hmdNat : (w1 >>> 32).toNat = m0.maxDepth := by
      rw [hmdBv, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by dsimp only [maxAllowedDepth] at hmdLe; omega)]
    rw [hscrEq] at hscrBv; rw [hfuelEq] at hfuelBv; rw [hworkEq] at hworkBv
    c0_hfast_nogrp_nobound
    · -- `in_len > 134217728` -> stuck
      have hgt : maxBufLen < inBs.length := by rw [← hinL] at hc; exact hc
      refine hPost lqb0StatusStuck workBs m ?_ hm
      refine show CoreVmExecRel progBs inBs scrLen fuel workLen lqb0StatusStuck workBs from
        ⟨hworkL, by simp only [hv.2.1, hlenLt, ↓reduceIte, initState_none_of_inLen_gt hgt]⟩
    · -- `scr_len > 268435456` -> stuck
      rename_i hcIn
      have hinLe : inBs.length ≤ maxBufLen := Nat.le_of_not_lt (by rw [← hinL] at hcIn; exact hcIn)
      have hgt : maxArenaLen < scrLen := by rw [hscrBv] at hc; exact hc
      have hgtA : maxArenaLen < inBs.length + m0.outLen + scrLen := by
        dsimp only [maxArenaLen] at hgt ⊢; omega
      refine hPost lqb0StatusStuck workBs m ?_ hm
      refine show CoreVmExecRel progBs inBs scrLen fuel workLen lqb0StatusStuck workBs from
        ⟨hworkL, by simp only [hv.2.1, hlenLt, ↓reduceIte, initState_none_of_arena_gt hinLe hgtA]⟩
    · -- `arena_len > 268435456` -> stuck
      rename_i hcIn hcScr
      have hinLe : inBs.length ≤ maxBufLen := Nat.le_of_not_lt (by rw [← hinL] at hcIn; exact hcIn)
      have hscrLe : scrLen ≤ maxArenaLen := Nat.le_of_not_lt (by rw [hscrBv] at hcScr; exact hcScr)
      have hgt : maxArenaLen < inBs.length + m0.outLen + scrLen := by
        rw [← hinL, houtBv, hscrBv,
          Nat.mod_eq_of_lt (by dsimp only [maxBufLen, maxArenaLen] at hinLe houtLe hscrLe; omega)]
          at hc
        exact hc
      refine hPost lqb0StatusStuck workBs m ?_ hm
      refine show CoreVmExecRel progBs inBs scrLen fuel workLen lqb0StatusStuck workBs from
        ⟨hworkL, by simp only [hv.2.1, hlenLt, ↓reduceIte, initState_none_of_arena_gt hinLe hgt]⟩
    · -- `work_len < need_work` -> status 3 (`WORK_TOO_SMALL`)
      rename_i hcIn hcScr hcAr
      have hinLe : inBs.length ≤ maxBufLen := Nat.le_of_not_lt (by rw [← hinL] at hcIn; exact hcIn)
      have hscrLe : scrLen ≤ maxArenaLen := Nat.le_of_not_lt (by rw [hscrBv] at hcScr; exact hcScr)
      have harenaLe : inBs.length + m0.outLen + scrLen ≤ maxArenaLen := by
        rw [← hinL, houtBv, hscrBv,
          Nat.mod_eq_of_lt (by dsimp only [maxBufLen, maxArenaLen] at hinLe houtLe hscrLe; omega)]
          at hcAr
        exact Nat.le_of_not_lt hcAr
      have harenaToNat : (inLen + (w1 &&& 0xFFFFFFFF) + scrBv).toNat =
          inBs.length + m0.outLen + scrLen :=
        bv64_arena_toNat hinL.symm houtBv hscrBv hinLe houtLe hscrLe
      have halignToNat :
          ((((inLen + (w1 &&& 0xFFFFFFFF) + scrBv) + 7) >>> (3 : Nat)) <<<
            (3 : Nat)).toNat = ((inBs.length + m0.outLen + scrLen + 7) / 8) * 8 :=
        bv64_align8_toNat harenaToNat harenaLe
      have hltW : workLen < requiredWorkLen (inBs.length + m0.outLen + scrLen) m0.maxDepth := by
        rw [halignToNat, hmdNat, hworkBv, needWork_expr_eq harenaLe hmdLe] at hc
        exact hc
      cases hfl : m0.fns with
      | nil => simp [hfl] at hnfPos
      | cons fn0 rest =>
        refine hPost lqb0StatusWorkTooSmall workBs m ?_ hm
        change CoreVmExecRel progBs inBs scrLen fuel workLen lqb0StatusWorkTooSmall workBs
        refine ⟨hworkL, ?_⟩
        simp only [hv.2.1, hlenLt, ↓reduceIte,
          initState_some_of_valid hv.2.2 hfl hinLe harenaLe, hltW]
    · -- Valid bounds: carve workspace, init arena/VM state, run, write hdr, re-glue
      rename_i hcIn hcScr hcAr
      have hinLe : inBs.length ≤ maxBufLen := Nat.le_of_not_lt (by rw [← hinL] at hcIn; exact hcIn)
      have hscrLe : scrLen ≤ maxArenaLen := Nat.le_of_not_lt (by rw [hscrBv] at hcScr; exact hcScr)
      let arenaLenN := inBs.length + m0.outLen + scrLen
      have harenaToNat : (inLen + (w1 &&& 0xFFFFFFFF) + scrBv).toNat = arenaLenN :=
        bv64_arena_toNat hinL.symm houtBv hscrBv hinLe houtLe hscrLe
      have harenaLe : arenaLenN ≤ maxArenaLen := by
        rw [← hinL, houtBv, hscrBv,
          Nat.mod_eq_of_lt (by dsimp only [maxBufLen, maxArenaLen] at hinLe houtLe hscrLe; omega)]
          at hcAr
        exact Nat.le_of_not_lt hcAr
      have halignToNat :
          ((((inLen + (w1 &&& 0xFFFFFFFF) + scrBv) + 7) >>> (3 : Nat)) <<<
            (3 : Nat)).toNat = ((arenaLenN + 7) / 8) * 8 :=
        bv64_align8_toNat harenaToNat harenaLe
      have hworkGe : requiredWorkLen arenaLenN m0.maxDepth ≤ workLen := by
        rw [halignToNat, hmdNat, hworkBv, needWork_expr_eq harenaLe hmdLe] at hc
        exact Nat.le_of_not_lt hc
      cases hfl : m0.fns with
      | nil => simp [hfl] at hnfPos
      | cons fn0 rest =>
        have hfn0 : getFn? m0.fns 0 = some fn0 := by simp [hfl, getFn?]
        obtain ⟨_, hnrMax0, hfn0Off, _, hnr0Eq, hcl0Eq, _⟩ := validModBytes_fn_props hv hfn0
        obtain ⟨fn0', hfn0', _, hnrGe6⟩ := validModBytes_fn0_abi hv
        have : fn0' = fn0 := by rw [hfn0] at hfn0'; exact (Option.some.inj hfn0').symm
        subst fn0'
        have hfn0Word : fnWordOff m0.fns 0 = 2 := by simp [hfl, fnWordOff, fnWordOffAux]
        rw [hfn0Word] at hfn0Off hnr0Eq hcl0Eq
        have hinBv : inLen = BitVec.ofNat 64 inBs.length := bv64_eq_ofNat_of_toNat hinL.symm
        have houtBvEq : w1 &&& 0xFFFFFFFF = BitVec.ofNat 64 m0.outLen :=
          bv64_eq_ofNat_of_toNat houtBv
        have hscrBvEq : scrBv = BitVec.ofNat 64 scrLen := bv64_eq_ofNat_of_toNat hscrBv
        have hrestToNat : ((w1 &&& 0xFFFFFFFF) + scrBv).toNat = m0.outLen + scrLen := by
          rw [BitVec.toNat_add, houtBv, hscrBv]
          dsimp only [maxBufLen, maxArenaLen] at houtLe hscrLe; exact Nat.mod_eq_of_lt (by omega)
        have hioEq : inLen + (w1 &&& 0xFFFFFFFF) = BitVec.ofNat 64 (inBs.length + m0.outLen) :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, ← hinL, houtBv, BitVec.toNat_ofNat])
        have hfuelBvEq : fuelBv = BitVec.ofNat 64 fuel := bv64_eq_ofNat_of_toNat hfuelBv
        have halignBv :
            (((inLen + (w1 &&& 0xFFFFFFFF) + scrBv) + 7) >>> (3 : Nat)) <<<
              (3 : Nat) = BitVec.ofNat 64 (((arenaLenN + 7) / 8) * 8) :=
          bv64_eq_ofNat_of_toNat halignToNat
        obtain ⟨hdr16, arenaIn0, arenaRest0, arenaPad, slack, vmWords0,
            hH, hI, hR, hP, hVL, hS, hmCarve⟩ :=
          workBs_carve5 (m := m) (R := Eq (progBs.At modPtr) ⋆ Eq (inBs.At inPtr) ⋆
            Eq (cfgBs.At cfgPtr) ⋆ R) inBs.length (m0.outLen + scrLen) m0.maxDepth
            (by rw [hworkL, show inBs.length + (m0.outLen + scrLen) = arenaLenN by
                  dsimp only [arenaLenN]; omega]; exact hworkGe)
            (by omega) (by framecalc using hm)
        let vmPtr := workPtr + 16#64 + BitVec.ofNat 64 (((arenaLenN + 7) / 8) * 8)
        have hvmPtrEq :
            workPtr + 16#64 +
              ((((inLen + (w1 &&& 0xFFFFFFFF) + scrBv) + 7) >>> (3 : Nat)) <<<
                (3 : Nat)) = vmPtr := by
          rw [halignBv]
        have hP' : arenaPad.length = ((arenaLenN + 7) / 8) * 8 - arenaLenN := by
          simpa [arenaLenN, Nat.add_assoc] using hP
        have hmCarve' : (Eq (hdr16.At workPtr) ⋆ Eq (arenaIn0.At (workPtr + 16#64)) ⋆
            Eq (arenaRest0.At (workPtr + 16#64 + BitVec.ofNat 64 inBs.length)) ⋆
            Eq (arenaPad.At (workPtr + 16#64 + BitVec.ofNat 64 arenaLenN)) ⋆
            array64 vmPtr vmWords0 ⋆
            Eq (slack.At (workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLenN m0.maxDepth))) ⋆
            (Eq (progBs.At modPtr) ⋆ Eq (inBs.At inPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R)) m := by
          rw [show inBs.length + (m0.outLen + scrLen) = arenaLenN by
            dsimp only [arenaLenN]; omega] at hmCarve
          exact hmCarve
        refine wp_call_copy_bytes hCopyB arenaIn0 inBs
          (Eq (hdr16.At workPtr) ⋆
            Eq (arenaRest0.At (workPtr + 16#64 + BitVec.ofNat 64 inBs.length)) ⋆
            Eq (arenaPad.At (workPtr + 16#64 + BitVec.ofNat 64 arenaLenN)) ⋆
            array64 vmPtr vmWords0 ⋆
            Eq (slack.At (workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLenN m0.maxDepth))) ⋆
            Eq (progBs.At modPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R)
          (workPtr + 16#64) inPtr rfl rfl (hI.trans hinL) hinL
          (by framecalc using hmCarve') fun m1 hm1 => ?_
        c0_hfast_nogrp_nobound
        refine wp_call_zero_bytes hZeroB arenaRest0
          (Eq (hdr16.At workPtr) ⋆ Eq (inBs.At (workPtr + 16#64)) ⋆
            Eq (arenaPad.At (workPtr + 16#64 + BitVec.ofNat 64 arenaLenN)) ⋆
            array64 vmPtr vmWords0 ⋆
            Eq (slack.At (workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLenN m0.maxDepth))) ⋆
            Eq (progBs.At modPtr) ⋆ Eq (inBs.At inPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R)
          (workPtr + 16#64 + BitVec.ofNat 64 inBs.length) (m0.outLen + scrLen)
          (by change workPtr + 16#64 + inLen = _; rw [hinBv]) hrestToNat hR
          (by framecalc using hm1) fun m2 hm2 => ?_
        c0_hfast_nogrp_nobound
        let arenaBs0 := inBs ++ List.replicate (m0.outLen + scrLen) 0
        have harenaJoin : (Eq (inBs.At (workPtr + 16#64)) ⋆
            Eq ((List.replicate (m0.outLen + scrLen) 0).At
              (workPtr + 16#64 + BitVec.ofNat 64 inBs.length))) =
            Eq (arenaBs0.At (workPtr + 16#64)) := by
          rw [← byteArr_eq_At (workPtr + 16#64) inBs (by dsimp only [maxBufLen] at hinLe; omega),
            ← byteArr_eq_At (workPtr + 16#64 + BitVec.ofNat 64 inBs.length) _
              (by simp; dsimp only [maxArenaLen] at harenaLe; omega),
            byteArr_join rfl, byteArr_eq_At (workPtr + 16#64) arenaBs0
              (by simp [arenaBs0]; dsimp only [maxArenaLen] at harenaLe; omega)]
        have hm2' : (Eq (progBs.At modPtr) ⋆ Eq (arenaBs0.At (workPtr + 16#64)) ⋆
            array64 vmPtr vmWords0 ⋆ Eq (hdr16.At workPtr) ⋆
            Eq (arenaPad.At (workPtr + 16#64 + BitVec.ofNat 64 arenaLenN)) ⋆
            Eq (slack.At (workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLenN m0.maxDepth))) ⋆
            Eq (inBs.At inPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R) m2 := by
          have htmp : ((Eq (inBs.At (workPtr + 16#64)) ⋆
              Eq ((List.replicate (m0.outLen + scrLen) 0).At
                (workPtr + 16#64 + BitVec.ofNat 64 inBs.length))) ⋆
              (Eq (progBs.At modPtr) ⋆ array64 vmPtr vmWords0 ⋆ Eq (hdr16.At workPtr) ⋆
                Eq (arenaPad.At (workPtr + 16#64 + BitVec.ofNat 64 arenaLenN)) ⋆
                Eq (slack.At (workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLenN m0.maxDepth))) ⋆
                Eq (inBs.At inPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R)) m2 := by framecalc using hm2
          rw [harenaJoin] at htmp; framecalc using htmp
        refine wp_call_load_le8 hLoad progBs
          (Eq (arenaBs0.At (workPtr + 16#64)) ⋆ array64 vmPtr vmWords0 ⋆ Eq (hdr16.At workPtr) ⋆
            Eq (arenaPad.At (workPtr + 16#64 + BitVec.ofNat 64 arenaLenN)) ⋆
            Eq (slack.At (workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLenN m0.maxDepth))) ⋆
            Eq (inBs.At inPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R)
          modPtr 16 rfl (by decide) hfitProg (by omega) (by framecalc using hm2')
          fun hdr0 hhdr0 => ?_
        have hnr0Bv : (hdr0 >>> 8) &&& 0xFF = BitVec.ofNat 64 fn0.numRegs := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_shr8_u8_ofNat, hhdr0, hnr0Eq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by dsimp only [maxRegs] at hnrMax0; omega)]
        have hcl0Bv : hdr0 >>> 32 = BitVec.ofNat 64 fn0.code.length := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_shr32_u32_ofNat, hhdr0, hcl0Eq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega)]
        have hvmGe268 : 268 ≤ vmWords0.length := by
          rw [hVL]
          have h1 : 1 * vmFrameWords ≤ (m0.maxDepth + 1) * vmFrameWords :=
            Nat.mul_le_mul_right vmFrameWords (by omega)
          dsimp only [vmHeaderWords, vmFrameWords] at h1 ⊢; omega
        have hmVm0 : (array64 vmPtr vmWords0 ⋆
            (Eq (progBs.At modPtr) ⋆ Eq (arenaBs0.At (workPtr + 16#64)) ⋆ Eq (hdr16.At workPtr) ⋆
              Eq (arenaPad.At (workPtr + 16#64 + BitVec.ofNat 64 arenaLenN)) ⋆
              Eq (slack.At (workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLenN m0.maxDepth))) ⋆
              Eq (inBs.At inPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R)) m2 := by framecalc using hm2'
        have hvmSlot : ∀ i : Nat,
            workPtr + 16#64 +
              ((((inLen + (w1 &&& 0xFFFFFFFF) + scrBv) + 7) >>> (3 : Nat)) <<<
                (3 : Nat)) + BitVec.ofNat 64 i * 8 =
            vmPtr + BitVec.ofNat 64 (8 * i) := fun i => by
          rw [hvmPtrEq, vm_ptr_add_idx]
        c0_hfast_nogrp_nobound
        refine wp_store_vm 0 (hvmSlot 0) (by omega) hmVm0 fun _ h0 => ?_; clear hmVm0
        refine wp_store_vm_c0 1 (by decide) hvmPtrEq (by simp; omega) h0 fun _ h1 => ?_; clear h0
        refine wp_store_vm_c0 2 (by decide) hvmPtrEq (by simp; omega) h1 fun _ h2 => ?_; clear h1
        refine wp_store_vm_c0 3 (by decide) hvmPtrEq (by simp; omega) h2 fun _ h3 => ?_; clear h2
        refine wp_store_vm_c0 4 (by decide) hvmPtrEq (by simp; omega) h3 fun _ h4 => ?_; clear h3
        refine wp_store_vm_c0 5 (by decide) hvmPtrEq (by simp; omega) h4 fun _ h5 => ?_; clear h4
        refine wp_store_vm_c0 6 (by decide) hvmPtrEq (by simp; omega) h5 fun _ h6 => ?_; clear h5
        refine wp_store_vm_c0 7 (by decide) hvmPtrEq (by simp; omega) h6 fun _ h7 => ?_; clear h6
        refine wp_store_vm_c0 8 (by decide) hvmPtrEq (by simp; omega) h7 fun _ h8 => ?_; clear h7
        refine wp_store_vm_c0 9 (by decide) hvmPtrEq (by simp; omega) h8 fun _ h9 => ?_; clear h8
        refine wp_store_vm_c0 10 (by decide) hvmPtrEq (by simp; omega) h9 fun _ hA => ?_; clear h9
        refine wp_store_vm_c0 11 (by decide) hvmPtrEq (by simp; omega) hA fun _ hB => ?_; clear hA
        refine wp_store_vm_c0 12 (by decide) hvmPtrEq (by simp; omega) hB fun _ hC => ?_; clear hB
        refine wp_store_vm_c0 13 (by decide) hvmPtrEq (by simp; omega) hC fun ms13 hms13 => ?_
        clear hC; c0_hfast_nogrp_nobound
        let ws14 := ((((((((((((((vmWords0.set 0 3).set 1 (BitVec.ofNat 64 fn0.code.length)).set
          2 (BitVec.ofNat 64 fn0.numRegs)).set 3 0).set 4 0).set 5 0).set
          6 (BitVec.ofNat 64 fuel)).set 7 0).set 8 0).set 9 (BitVec.ofNat 64 inBs.length)).set
          10 (BitVec.ofNat 64 inBs.length)).set 11 (BitVec.ofNat 64 m0.outLen)).set
          12 (BitVec.ofNat 64 (inBs.length + m0.outLen))).set 13 (BitVec.ofNat 64 scrLen))
        have hms13' : (array64 vmPtr ws14 ⋆
            (Eq (progBs.At modPtr) ⋆ Eq (arenaBs0.At (workPtr + 16#64)) ⋆ Eq (hdr16.At workPtr) ⋆
              Eq (arenaPad.At (workPtr + 16#64 + BitVec.ofNat 64 arenaLenN)) ⋆
              Eq (slack.At (workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLenN m0.maxDepth))) ⋆
              Eq (inBs.At inPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R)) ms13 := by
          have hraw : (array64 vmPtr
            ((((((((((((((vmWords0.set 0 3).set 1 (hdr0 >>> 32)).set
              2 ((hdr0 >>> 8) &&& 0xFF)).set 3 0).set 4 0).set 5 0).set 6 fuelBv).set 7 0).set
              8 0).set 9 inLen).set 10 inLen).set 11 (w1 &&& 0xFFFFFFFF)).set
              12 (inLen + (w1 &&& 0xFFFFFFFF))).set 13 scrBv) ⋆ _) ms13 := hms13
          rwa [hioEq, hcl0Bv, hnr0Bv, hfuelBvEq, hinBv, houtBvEq, hscrBvEq] at hraw
        have hzeroCnt : (((hdr0 >>> 8) &&& 0xFF) - (6 : BitVec 64)).toNat = fn0.numRegs - 6 :=
          bv64_zeroCnt_eq hnr0Bv hnrGe6 hnrMax0
        refine wp_call_zero_u64s_slice hZeroU vmPtr ws14 _ 14 (fn0.numRegs - 6)
          (by change workPtr + 16#64 +
                ((((inLen + (w1 &&& 0xFFFFFFFF) + scrBv) + 7) >>> (3 : Nat)) <<<
                  (3 : Nat)) + 14 * 8 = _
              rw [hvmPtrEq]; rfl)
          hzeroCnt (by simp only [ws14, List.length_set]; dsimp only [maxRegs] at hnrMax0; omega)
          (by dsimp only [maxRegs] at hnrMax0; omega) hms13' fun m3 hm3 => ?_
        c0_hfast_nogrp_nobound
        let wsInit := ws14.take 14 ++ List.replicate (fn0.numRegs - 6) 0#64 ++
          ws14.drop (14 + (fn0.numRegs - 6))
        let st0 : ExecState :=
          { fnIdx := 0, pc := 0,
            regs := [0, inBs.length, inBs.length, m0.outLen, inBs.length + m0.outLen, scrLen] ++
              List.replicate (fn0.numRegs - abiNumArgs) 0,
            mem := bytesToNats arenaBs0, frames := [], remDepth := m0.maxDepth }
        obtain ⟨hstInit, hfuelSlot⟩ := vmStateOk_init hfl hnrGe6 hnrMax0 hVL harenaLe
        have hfuelSlotNat : (wsInit[6]?.getD 0#64).toNat = fuel := by
          rw [hfuelSlot, ← hfuelBvEq, hfuelBv]
        have harena0Len : arenaBs0.length = arenaLenN := by
          simp [arenaBs0, arenaLenN]; omega
        have hwsInitLen : wsInit.length = vmHeaderWords + (m0.maxDepth + 1) * vmFrameWords :=
          hstInit.1
        have hst0Init := initState_some_of_valid hv.2.2 hfl hinLe harenaLe
        clear hfuelSlot hms13 hms13' hzeroCnt hm2' hm2 hm1 hmCarve' hmCarve hm
        refine (fun (wsI : List (BitVec 64))
            (hstI : VmStateOk m0 wsI arenaBs0 st0)
            (hfuelI : (wsI[6]?.getD 0#64).toNat = fuel)
            (hwsLenI : wsI.length = vmHeaderWords + (m0.maxDepth + 1) * vmFrameWords)
            (hm3I : (array64 vmPtr wsI ⋆
              (Eq (progBs.At modPtr) ⋆ Eq (arenaBs0.At (workPtr + 16#64)) ⋆ Eq (hdr16.At workPtr) ⋆
                Eq (arenaPad.At (workPtr + 16#64 + BitVec.ofNat 64 arenaLenN)) ⋆
                Eq (slack.At (workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLenN m0.maxDepth))) ⋆
                Eq (inBs.At inPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R)) m3) => ?_)
          wsInit hstInit hfuelSlotNat hwsInitLen hm3
        clear hstInit hfuelSlotNat hwsInitLen hm3 wsInit ws14
        have hS' : slack.length = workLen - requiredWorkLen arenaLenN m0.maxDepth := by
          rw [hS, hworkL, show inBs.length + (m0.outLen + scrLen) = arenaLenN by
            dsimp only [arenaLenN]; omega]
        refine wp_call_run hRun progBs m0 wsI arenaBs0 st0
          (Eq (hdr16.At workPtr) ⋆
            Eq (arenaPad.At (workPtr + 16#64 + BitVec.ofNat 64 arenaLenN)) ⋆
            Eq (slack.At (workPtr + BitVec.ofNat 64 (requiredWorkLen arenaLenN m0.maxDepth))) ⋆
            Eq (inBs.At inPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R)
          modPtr (workPtr + 16#64) vmPtr rfl hnfBv hmdBv rfl
          (harena0Len.trans harenaToNat.symm) hvmPtrEq hv (harena0Len.symm ▸ harenaLe)
          hstI (by framecalc using hm3I) ?_
        rw [hfuelI]
        cases hrunRes : runSteps m0 fuel st0 with
        | ok p =>
          dsimp only
          rcases p with ⟨rc, mem'⟩
          intro arenaBs' vmWords' m4 hAL' hmem' hVL' hrcSlot hm4
          have hrcLt : rc < u64Mod := runSteps_ok_rc_lt hrunRes
          have hrcNat : (BitVec.ofNat 64 rc).toNat = rc := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrcLt]
          let PJoin : Tup Val [] → Mem 64 → Prop := fun () mFin =>
            ∃ workBs', CoreVmExecRel progBs inBs scrLen fuel workLen lqb0StatusOk workBs' ∧
              (Eq (progBs.At modPtr) ⋆ Eq (inBs.At inPtr) ⋆ Eq (workBs'.At workPtr) ⋆
                Eq (cfgBs.At cfgPtr) ⋆ R) mFin
          refine wp_join_group PJoin (fun _ () mFin hJ => ?_) (fun _ hJ => ?_)
          · rcases hJ with ⟨workBs', hRel, hmFin⟩
            rw [Blocks.get_here]; c0_hfast_nogrp_nobound
            exact hPost lqb0StatusOk workBs' mFin hRel hmFin
          · dsimp only [lqb0StatusOk]; c0_hfast_nogrp_nobound
            · refine wp_load_vm 5 (hvmSlot 5) (by
                  rw [hVL', hwsLenI]
                  have := Nat.mul_le_mul_right vmFrameWords (show 1 ≤ m0.maxDepth + 1 by omega)
                  dsimp only [vmHeaderWords, vmFrameWords] at this ⊢; omega)
                (by framecalc using hm4) fun rcV hrcV => ?_
              rw [hrcSlot] at hrcV; subst hrcV
              refine wp_call_store_le8 hStore hdr16 _ workPtr 0 rc rfl (by decide) hrcNat
                (by omega) (by omega) (by framecalc using hm4) fun hdr1 m5 hH1 hst1 hm5 => ?_
              c0_hfast_nogrp_nobound
              refine wp_call_store_le8 hStore hdr1 _ workPtr 8 m0.outLen rfl (by decide) houtBv
                (by omega) (by omega) hm5 fun hdr2 m6 hH2 hst2 hm6 => ?_
              c0_hfast_nogrp_nobound; apply hJ; dsimp only [PJoin]
              obtain ⟨workBs', hWL', hTake16, hDropA, hmFin⟩ :=
                workBs_glue4 (m := m6)
                  (R := Eq (progBs.At modPtr) ⋆ Eq (inBs.At inPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R)
                  (hH2.trans (hH1.trans hH)) (hAL'.trans harena0Len) hP'
                  (hVL'.trans hwsLenI) hS' hworkGe (by omega) (by framecalc using hm6)
              refine ⟨workBs',
                coreVmExecRel_of_ok hv hworkGe hst0Init hrunRes hWL' hTake16 hDropA
                  hH (hH1.trans hH) hst1 hst2 hmem',
                by framecalc using hmFin⟩
            · exact False.elim (hc rfl)
        | stuck =>
          dsimp only
          intro arenaBs' vmWords' m4 hAL' hVL' hm4
          let PJoin : Tup Val [] → Mem 64 → Prop := fun () mFin =>
            ∃ workBs', CoreVmExecRel progBs inBs scrLen fuel workLen lqb0StatusStuck workBs' ∧
              (Eq (progBs.At modPtr) ⋆ Eq (inBs.At inPtr) ⋆ Eq (workBs'.At workPtr) ⋆
                Eq (cfgBs.At cfgPtr) ⋆ R) mFin
          refine wp_join_group PJoin (fun _ () mFin hJ => ?_) (fun _ hJ => ?_)
          · rcases hJ with ⟨workBs', hRel, hmFin⟩
            rw [Blocks.get_here]; c0_hfast_nogrp_nobound
            exact hPost lqb0StatusStuck workBs' mFin hRel hmFin
          · dsimp only [lqb0StatusStuck]; c0_hfast_nogrp_nobound
            · exact False.elim (absurd hc (by decide))
            · apply hJ; dsimp only [PJoin]
              obtain ⟨workBs', hWL', _, _, hmFin⟩ :=
                workBs_glue4 (m := m4)
                  (R := Eq (progBs.At modPtr) ⋆ Eq (inBs.At inPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R)
                  hH (hAL'.trans harena0Len) hP' (hVL'.trans hwsLenI) hS'
                  hworkGe (by omega) (by framecalc using hm4)
              exact ⟨workBs', coreVmExecRel_of_stuck hv hworkGe hst0Init hrunRes hWL',
                by framecalc using hmFin⟩
        | outOfFuel =>
          dsimp only
          intro arenaBs' vmWords' m4 hAL' hVL' hm4
          let PJoin : Tup Val [] → Mem 64 → Prop := fun () mFin =>
            ∃ workBs', CoreVmExecRel progBs inBs scrLen fuel workLen lqb0StatusOutOfFuel workBs' ∧
              (Eq (progBs.At modPtr) ⋆ Eq (inBs.At inPtr) ⋆ Eq (workBs'.At workPtr) ⋆
                Eq (cfgBs.At cfgPtr) ⋆ R) mFin
          refine wp_join_group PJoin (fun _ () mFin hJ => ?_) (fun _ hJ => ?_)
          · rcases hJ with ⟨workBs', hRel, hmFin⟩
            rw [Blocks.get_here]; c0_hfast_nogrp_nobound
            exact hPost lqb0StatusOutOfFuel workBs' mFin hRel hmFin
          · dsimp only [lqb0StatusOutOfFuel]; c0_hfast_nogrp_nobound
            · exact False.elim (absurd hc (by decide))
            · apply hJ; dsimp only [PJoin]
              obtain ⟨workBs', hWL', _, _, hmFin⟩ :=
                workBs_glue4 (m := m4)
                  (R := Eq (progBs.At modPtr) ⋆ Eq (inBs.At inPtr) ⋆ Eq (cfgBs.At cfgPtr) ⋆ R)
                  hH (hAL'.trans harena0Len) hP' (hVL'.trans hwsLenI) hS'
                  hworkGe (by omega) (by framecalc using hm4)
              exact ⟨workBs', coreVmExecRel_of_outOfFuel hv hworkGe hst0Init hrunRes hWL',
                by framecalc using hmFin⟩
  · -- Invalid module -> status 1 (`STUCK`)
    intro hBad
    c0_hfast_nogrp_nobound
    · refine hPost lqb0StatusStuck workBs m ⟨hworkL, ?_⟩ hm
      cases hdec : decodeMod0 (encodeBytesU8 progBs) with
      | none => rfl
      | some m0 =>
        by_cases hlen : progBs.length < maxArenaLen
        · simp only [hlen, ↓reduceIte]
          have hhokF : headerOk m0 = false := by
            cases hc : headerOk m0 with
            | false => rfl
            | true => exact absurd ⟨hlen, hdec, hc⟩ (hBad m0)
          simp only [initState, hhokF, Bool.false_eq_true, ↓reduceIte]
        · simp only [hlen, ↓reduceIte]
    · exfalso; exact hc rfl

/-! ## 5. Closed Module Soundness (`coreVmMod_ok`) -/

theorem coreVmSpecs_nodup : (coreVmSpecs.map SpecEntry.name).Nodup := by decide

theorem coreVmEnv_has_load_le : coreVmEnv.Has "lqb0_load_le" lqb0LoadLeSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"lqb0_load_le", _, _, lqb0LoadLeSpec, true⟩)
    (by simp [coreVmSpecs]) coreVmSpecs_nodup h

theorem coreVmEnv_has_store_le : coreVmEnv.Has "lqb0_store_le" lqb0StoreLeSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"lqb0_store_le", _, _, lqb0StoreLeSpec, true⟩)
    (by simp [coreVmSpecs]) coreVmSpecs_nodup h

theorem coreVmEnv_has_copy_bytes : coreVmEnv.Has "lqb0_copy_bytes" lqb0CopyBytesSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"lqb0_copy_bytes", _, _, lqb0CopyBytesSpec, true⟩)
    (by simp [coreVmSpecs]) coreVmSpecs_nodup h

theorem coreVmEnv_has_zero_bytes : coreVmEnv.Has "lqb0_zero_bytes" lqb0ZeroBytesSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"lqb0_zero_bytes", _, _, lqb0ZeroBytesSpec, true⟩)
    (by simp [coreVmSpecs]) coreVmSpecs_nodup h

theorem coreVmEnv_has_copy_u64s : coreVmEnv.Has "lqb0_copy_u64s" lqb0CopyU64sSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"lqb0_copy_u64s", _, _, lqb0CopyU64sSpec, true⟩)
    (by simp [coreVmSpecs]) coreVmSpecs_nodup h

theorem coreVmEnv_has_zero_u64s : coreVmEnv.Has "lqb0_zero_u64s" lqb0ZeroU64sSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"lqb0_zero_u64s", _, _, lqb0ZeroU64sSpec, true⟩)
    (by simp [coreVmSpecs]) coreVmSpecs_nodup h

theorem coreVmEnv_has_eval_binop : coreVmEnv.Has "lqb0_eval_binop" lqb0EvalBinopSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"lqb0_eval_binop", _, _, lqb0EvalBinopSpec, true⟩)
    (by simp [coreVmSpecs]) coreVmSpecs_nodup h

theorem coreVmEnv_has_mem_width : coreVmEnv.Has "lqb0_mem_width" lqb0MemWidthSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"lqb0_mem_width", _, _, lqb0MemWidthSpec, true⟩)
    (by simp [coreVmSpecs]) coreVmSpecs_nodup h

theorem coreVmEnv_has_validate_mod : coreVmEnv.Has "lqb0_validate_mod" lqb0ValidateModSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"lqb0_validate_mod", _, _, lqb0ValidateModSpec, true⟩)
    (by simp [coreVmSpecs]) coreVmSpecs_nodup h

theorem coreVmEnv_has_find_fn : coreVmEnv.Has "lqb0_find_fn" lqb0FindFnSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"lqb0_find_fn", _, _, lqb0FindFnSpec, true⟩)
    (by simp [coreVmSpecs]) coreVmSpecs_nodup h

theorem coreVmEnv_has_step_call : coreVmEnv.Has "lqb0_step_call" lqb0StepCallSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"lqb0_step_call", _, _, lqb0StepCallSpec, true⟩)
    (by simp [coreVmSpecs]) coreVmSpecs_nodup h

theorem coreVmEnv_has_step_ret : coreVmEnv.Has "lqb0_step_ret" lqb0StepRetSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"lqb0_step_ret", _, _, lqb0StepRetSpec, true⟩)
    (by simp [coreVmSpecs]) coreVmSpecs_nodup h

theorem coreVmEnv_has_step : coreVmEnv.Has "lqb0_step" lqb0StepSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"lqb0_step", _, _, lqb0StepSpec, true⟩)
    (by simp [coreVmSpecs]) coreVmSpecs_nodup h

theorem coreVmEnv_has_run : coreVmEnv.Has "lqb0_run" lqb0RunSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"lqb0_run", _, _, lqb0RunSpec, true⟩)
    (by simp [coreVmSpecs]) coreVmSpecs_nodup h

theorem coreVmEnv_has_exec : coreVmEnv.Has "lqb0_exec" lqb0ExecSpec :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := ⟨"lqb0_exec", _, _, lqb0ExecSpec, true⟩)
    (by simp [coreVmSpecs]) coreVmSpecs_nodup h

theorem coreVmEnv_noExit :
    ∀ f as bs xs m Q X X',
      coreVmEnv f as bs xs m Q X → coreVmEnv f as bs xs m Q X' :=
  Env.ofTable_noExit (by simp [coreVmSpecs])

theorem coreVmMod_acyclic : coreVm_module.checkAcyclic = true := by t_kernel_rfl

theorem coreVmMod_ok : LeanQbe.T.ModuleOk coreVmEnv coreVm_module :=
  Env.ofTable_moduleOk coreVmMod_acyclic
    ⟨ lqb0_load_le_wf, lqb0_store_le_wf, lqb0_copy_bytes_wf, lqb0_zero_bytes_wf,
      lqb0_copy_u64s_wf, lqb0_zero_u64s_wf, lqb0_eval_binop_wf, lqb0_mem_width_wf,
      lqb0_validate_mod_wf, lqb0_find_fn_wf, lqb0_step_call_wf, lqb0_step_ret_wf,
      lqb0_step_wf, lqb0_run_wf, lqb0_exec_wf, trivial ⟩
    ⟨ .of (lqb0_load_le_wp _),
      .of (lqb0_store_le_wp _),
      .of (lqb0_copy_bytes_wp _),
      .of (lqb0_zero_bytes_wp _),
      .of (lqb0_copy_u64s_wp _),
      .of (lqb0_zero_u64s_wp _),
      .of (lqb0_eval_binop_wp _),
      .of (lqb0_mem_width_wp _),
      .of (lqb0_validate_mod_wp _ coreVmEnv_has_load_le),
      .of (lqb0_find_fn_wp _ coreVmEnv_has_load_le),
      .of (lqb0_step_call_wp _ coreVmEnv_has_find_fn coreVmEnv_has_load_le
        coreVmEnv_has_copy_u64s coreVmEnv_has_zero_u64s),
      .of (lqb0_step_ret_wp _),
      .of (lqb0_step_wp _ coreVmEnv_has_load_le coreVmEnv_has_store_le
        coreVmEnv_has_eval_binop coreVmEnv_has_mem_width
        coreVmEnv_has_step_call coreVmEnv_has_step_ret),
      .of (lqb0_run_wp _ coreVmEnv_has_step),
      .of (lqb0_exec_wp _ coreVmEnv_has_validate_mod coreVmEnv_has_load_le
        coreVmEnv_has_store_le coreVmEnv_has_copy_bytes coreVmEnv_has_zero_bytes
        coreVmEnv_has_zero_u64s coreVmEnv_has_run),
      trivial ⟩

#assert_std3 coreVmMod_ok

end

end LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
