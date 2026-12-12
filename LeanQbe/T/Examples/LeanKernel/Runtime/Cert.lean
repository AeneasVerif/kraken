/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
public import LeanQbe.T.Std.BigNum.LeanNat.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
public import LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
public import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Arena
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Std.BigNum.LeanNat.Proofs.Cert
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Std.Alloc.Growable.Src.Header
import LeanQbe.T.Std.BigNum.Spec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Std.Alloc.Growable.Src.Header
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
import Kraken.Separation

/-!
# Closed Whole-Module Certificate for `LK-2a` `LeanObj` Runtime & Containers (`Runtime/Cert.lean`)

Assembles the closed whole-module soundness certificate for `lkRuntimeCertMod` (`160` acyclic
C0/C++0 functions, `0` externs, `0` exits, `XPost := False`, `<= std3`, `0` ISA imports):
- `35` `C0MultiHeap` growable slab+buddy allocator functions (`c0MultiHeapCert`),
- `52` `LeanNat` arbitrary-precision natural arithmetic & limb-bridge functions (`leanNatSegCert`),
- `30` `LeanObj` core runtime functions: full 5-band sequential `lean.h` v4.37.0 RC semantics
  (persistent `0`, ST `[1, 2^31 - 1]` + freeze `LK_RC_STUCK_ST = 0x80010000u`, sticky-frozen
  `[2^31, LK_RC_STICKY]`, sticky-drop `(LK_RC_STICKY, LK_RC_STICKY_DROP]`, and active MT
  `[0xA0000001, 0xFFFFFFFF]`), two-zone `H_heap ∪ H_persist` iterative `del_stack` drop,
  composable `lk_rt_reserve_del_stack`, `lk_alloc_ctor`, `lk_ctor_set_tag`, and accessors,
- `9` `LkMpz` (`24B`, `m_tag = 250`) <-> `LeanNat` bridge functions (`LK_MAX_SMALL_NAT = 2^63 - 1`,
  allocation-free aliasing-safe `lk_nat_beq`/`lk_nat_ble`),
- `34` container & RAII functions: `6` `ObjectRef` (`object_ref` + `scoped_obj_ref`), `5` `LkU64Buf`
  (inline + heap spill/grow `lk_buf8_push`; C++0 templates `lean::buffer<T, N>` / `obj_buffer<N>`
  are execution-verified in `Lk2aLeanObjRuntimeTest`), `7` persistent `RbMap` (incl. `lk_rb_mk_node`
  with OOM cleanup), `7` `HashMap` (incl. `lk_hash_pair`, `lk_hmap_find` null-safety,
  `lk_hmap_get_or`, `lk_hmap_erase`), `4` `LkPtrPairSet` (incl. `lk_pset_clear`,
  `lk_pset_contains`),
  and `5` `LkReplaceCache16` (100%: `init`, `slot`, `lookup`, `insert`, `clear`).

Exports:
- `lkRuntimeCert : SegCert [] lkRuntimeCertMod.fns lkRuntimeCertSpecs`
- `lkRuntimeCertEnv`, `lkRuntimeCertEnv_sat`, `lkRuntimeCertMod_moduleOk`,
  `lkRuntimeCertMod_fn_sound`
- Closed `<fn>_sound` corollaries and concrete `Mem 64` non-vacuity witnesses
- Shared arch-free native `QbeUnit`s (`lk2aRcUnit`, `lk2aBridgeUnit`) derived directly from
  `lkRuntimeCertMod_moduleOk` for SysV x86-64 and AAPCS64 ARM64 `byteSem` realization
- `#assert_std3` axiom hygiene guards on every exported theorem.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.Runtime.Cert

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.Rep
open LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.LeanNat
open LeanQbe.T.Std.BigNum.LeanNat.Src
open LeanQbe.T.Std.BigNum.LeanNat.Proofs
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
open LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open scoped LeanQbe.T.FC

/-! ## 0. Additional Certified Container Mutators & Probers (`P1-10`) -/

private theorem lkTwoZone_update_ctor3_u64 {rt p a0 a1 a2 : BitVec 64} {hdr : LeanObjHdr}
    {cap : Nat} {sc : List UInt8} {H_heap : LkHeapMap} {H_persist : LkPersistMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hHp : H_heap p = some { hdr := hdr, cap := cap, pay := .ctor [a0, a1, a2] sc })
    (hsc : sc.length = 8)
    (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m) :
    ∃ (k0 : BitVec 64) (G : Mem 64 → Prop),
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆
       cell64 (p + 24#64) a2 ⋆ cell64 (p + 32#64) k0 ⋆ G) m ∧
      ∀ (b0 b1 b2 k1 : BitVec 64) (m' : Mem 64),
        (cell64 (p + 8#64) b0 ⋆ cell64 (p + 16#64) b1 ⋆
         cell64 (p + 24#64) b2 ⋆ cell64 (p + 32#64) k1 ⋆ G) m' →
        (LkTwoZoneInv rt
          (H_heap.insert p {
            hdr := hdr, cap := cap,
            pay := .ctor [b0, b1, b2] (scalarToBytes i64 k1) })
          H_persist ⋆ F) m' := by
  let eo : LkHeapObj := { hdr := hdr, cap := cap, pay := .ctor [a0, a1, a2] sc }
  rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
  rcases sep_iff.mp (sep_cast hm1 (by ac_rfl) :
    (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m) with
    ⟨mH, mR, hmEq, hdisjM, hHZ, hMR⟩
  rcases hHZ with ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hqnd, hdisjQ, hdomH, hdomQ,
    hdelLen, hdelLe, hliveObjs, hcap0, hcapPos, hobjWf, hliveDom, hmH⟩
  have hp_mem : p ∈ addrs := (hdomH p).mp ⟨eo, hHp⟩
  have hwf_p := hobjWf p eo (Or.inl hHp)
  have hsplit := lkHeapObjsMem_split_mem H_heap hnd hp_mem hHp
  let dsMem := if rm.delCap = 0 then emp
    else array64 rm.delStack ([] ++ dsRest) ⋆
      region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCapBytes - rm.delCap * 8)
  have hmFull : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ dsMem ⋆
      lkHeapObjsMem H_heap addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      (LkPersistMem H_persist ⋆ F)) m :=
    sep_cast (sep_iff.mpr ⟨mH, mR, hmEq, hdisjM, hmH, hMR⟩) (by dsimp only [dsMem])
  rw [hsplit] at hmFull
  unfold LkHeapObj.atPtr LkObjPayload.atPtr at hmFull
  dsimp only at hmFull
  rw [show [a0, a1, a2].length = 3 from rfl, array64_cons, array64_cons, array64_cons, array64_nil,
    hsc, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
    BitVec.add_assoc, show (16#64 : BitVec 64) + 8 = 24#64 by decide,
    show BitVec.ofNat 64 (8 + 3 * 8) = 32#64 by decide] at hmFull
  let tailReg := region (p + BitVec.ofNat 64 (8 + 3 * 8 + 8)) (cap - (8 + 3 * 8 + 8))
  let Frame := LeanObjHdr.bytesRep.atPtr p hdr ⋆ tailReg ⋆
    MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ dsMem ⋆
    lkHeapObjsMem H_heap (addrs.erase p) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem H_persist ⋆ F
  have hmSc : (region (p + 32#64) 8 ⋆
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆ cell64 (p + 24#64) a2 ⋆ Frame)) m :=
    sep_mono (P := bytes (p + 32#64) sc) (P' := region (p + 32#64) 8)
      (fun _ hx => ⟨sc, hsc, hx.symm⟩)
      (sep_cast hmFull (by dsimp only [Frame, tailReg]; simp only [sep_emp]; ac_rfl))
  obtain ⟨mSc, mRest, hmuS, hdS, hrS, hRestS⟩ := sep_iff.mp hmSc
  obtain ⟨k0, hk0⟩ := region_to_cell_bits (b := 8) hrS
  refine ⟨k0, Frame,
    sep_cast (sep_iff.mpr ⟨mSc, mRest, hmuS, hdS, hk0, hRestS⟩) (by ac_rfl),
    fun b0 b1 b2 k1 m' hm' => ?_⟩
  let eo' : LkHeapObj :=
    { hdr := hdr, cap := cap, pay := .ctor [b0, b1, b2] (scalarToBytes i64 k1) }
  let H' := H_heap.insert p eo'
  have hscLen' : (scalarToBytes i64 k1).length = 8 := by
    show (Int.toBytes 8 (BitVec.setWidth 64 k1).toInt).length = 8; exact Int.toBytes_length 8 _
  have heo'_wf : eo'.pay.Wf hdr cap := by
    have h0 := hwf_p.2.2.2.2.2.1; unfold LkObjPayload.Wf at h0 ⊢
    simpa [eo, eo', hsc, hscLen'] using h0
  have hcongr := lkHeapObjsMem_congr (addrs.erase p) fun q hq =>
    (lkHeapMap_insert_ne H_heap (ne_of_mem_erase_nodup hnd hq) eo').symm
  have hsplit' := lkHeapObjsMem_split_mem H' hnd hp_mem (lkHeapMap_insert_self _ _ _)
  have hmObj' : (eo'.atPtr p ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ dsMem ⋆
       lkHeapObjsMem H' (addrs.erase p) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem H_persist ⋆ F)) m' := by
    unfold LkHeapObj.atPtr LkObjPayload.atPtr eo'; dsimp only
    rw [show [b0, b1, b2].length = 3 from rfl, array64_cons, array64_cons, array64_cons,
      array64_nil, hscLen',
      BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
      BitVec.add_assoc, show (16#64 : BitVec 64) + 8 = 24#64 by decide,
      show BitVec.ofNat 64 (8 + 3 * 8) = 32#64 by decide, bytes_scalarToBytes_i64, ← hcongr]
    dsimp only [Frame, tailReg] at hm'; simp only [sep_emp]; framecalc using hm'
  have hm1' : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ dsMem ⋆
      lkHeapObjsMem H' addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆
      (LkPersistMem H_persist ⋆ F)) m' := by
    rw [hsplit']; exact sep_cast hmObj' (by ac_rfl)
  refine sep_pure_l.mpr ⟨fun q => ?_, ?_⟩
  · by_cases hqp : q = p
    · subst hqp; exact Or.inr ((hdisjHP q).resolve_left (by simp [hHp]))
    · rw [lkHeapMap_insert_ne _ hqp]; exact hdisjHP q
  · refine sep_cast
      (sep_mono (P' := LkHeapZoneInv rt H' [] LkHeapMap.empty) (fun m0 hm0 => ?_) hm1') (by ac_rfl)
    refine ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hqnd, fun _ => Or.inr rfl,
      fun q => ?_, hdomQ, hdelLen, hdelLe, hliveObjs, hcap0, hcapPos, fun q o hqo => ?_,
      fun q => ?_, hm0⟩
    · by_cases hqp : q = p
      · subst hqp; simp [H', lkHeapMap_insert_self, hp_mem]
      · simp [H', lkHeapMap_insert_ne _ hqp, hdomH q]
    · rcases hqo with h1 | h2
      · by_cases hqp : q = p
        · subst hqp; dsimp only [H'] at h1; rw [lkHeapMap_insert_self, Option.some.injEq] at h1
          subst h1
          exact ⟨hwf_p.1, hwf_p.2.1, hwf_p.2.2.1, hwf_p.2.2.2.1, hwf_p.2.2.2.2.1, heo'_wf,
            fun _ _ h => by simp [eo', LkObjPayload.mpzBuf?] at h⟩
        · dsimp only [H'] at h1; rw [lkHeapMap_insert_ne _ hqp] at h1; exact hobjWf q o (Or.inl h1)
      · exact hobjWf q o (Or.inr h2)
    · rw [hliveDom q]
      have hmpz : (∃ q0 o0 lc, (H_heap q0 = some o0 ∨ LkHeapMap.empty q0 = some o0) ∧
          o0.pay.mpzBuf? = some (q, lc)) ↔
          (∃ q0 o0 lc, (H' q0 = some o0 ∨ LkHeapMap.empty q0 = some o0) ∧
          o0.pay.mpzBuf? = some (q, lc)) := by
        constructor <;> rintro ⟨q0, o0, lc, h1 | h2, hmb⟩
        · by_cases hqp : q0 = p
          · subst hqp; rw [hHp, Option.some.injEq] at h1; subst h1
            simp [LkObjPayload.mpzBuf?] at hmb
          · exact ⟨q0, o0, lc,
              Or.inl (by dsimp only [H']; rw [lkHeapMap_insert_ne _ hqp]; exact h1),
              hmb⟩
        · exact ⟨q0, o0, lc, Or.inr h2, hmb⟩
        · by_cases hqp : q0 = p
          · subst hqp; dsimp only [H'] at h1; rw [lkHeapMap_insert_self, Option.some.injEq] at h1
            subst h1; simp [eo', LkObjPayload.mpzBuf?] at hmb
          · dsimp only [H'] at h1; rw [lkHeapMap_insert_ne _ hqp] at h1
            exact ⟨q0, o0, lc, Or.inl h1, hmb⟩
        · exact ⟨q0, o0, lc, Or.inr h2, hmb⟩
      simp only [hmpz]

public section

/-- `lk_rb_mk_node(rt, color, left, right, key, val)` specification over `LkTwoZoneInv`:
on OOM, drops `left`, `right`, and `val` in order via `lk_dec` with `0` leak; on success,
allocates a fresh `LkCtor(color, 3, 8)` initialized with `(left, right, val)` and `key`. -/
@[expose] def lkRbMkNodeSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (rt, color, left, right, key, val, ()) m Q _ =>
    ∃ (H_heap H1 H2 H_oom : LkHeapMap) (H_persist : LkPersistMap) (F : Mem 64 → Prop),
      color.toNat ≤ lkMaxCtorTag ∧
      LkDecReady rt H_persist H_heap left H1 m ∧
      (∀ m1, (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m1) →
        LkDecReady rt H_persist H1 right H2 m1) ∧
      (∀ m2, (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m2) →
        LkDecReady rt H_persist H2 val H_oom m2) ∧
      (LkTwoZoneInv rt H_heap H_persist ⋆ F) m ∧
      ∀ n m',
        ((n = 0#64 ∧ (LkTwoZoneInv rt H_oom H_persist ⋆ F) m') ∨
         (n ≠ 0#64 ∧ isTaggedScalar n = false ∧ H_heap n = none ∧ H_persist n = none ∧
          ∃ cap : Nat, lkCtorAlignedSize 3 8 ≤ cap ∧
            let eo : LkHeapObj :=
              { hdr := lkMkCtorHdr color.toNat 3 8, cap := cap,
                pay := .ctor [left, right, val] (scalarToBytes i64 key) }
            (LkTwoZoneInv rt (H_heap.insert n eo) H_persist ⋆ F) m')) →
        Q (n, ()) m'

theorem lk_rb_mk_node_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorSpec)
    (hDec : Γ.Has "lk_dec" lkDecSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkRbMkNodeSpec xs m Q X → Func.wp Γ lk_rb_mk_node.body xs m Q X := by
  rintro ⟨rt, color, left, right, key, val, ⟨⟩⟩ m Q X
    ⟨H_heap, H1, H2, H_oom, H_persist, F, hcol, hdL, hdR, hdV, hm, hQ⟩
  dsimp only [Func.wp, lk_rb_mk_node, lk_rb_mk_node_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; refine hAlloc _ _ _ _ ?_; dsimp only [vals, Arg.val]
      refine lkAllocCtorSpec_twoZone rt color 3#32 8#32 H_heap H_persist F m _ X
        hcol (by unfold lkMaxCtorNumObjs; decide) (by unfold lkMaxCtorScalarsSize; decide) hm
        fun n m1 hres => ?_
      rcases hres with ⟨rfl, hc1, hm1⟩ |
        ⟨hn0, hnsc, hHn, hPn, _, cap, sc, hscLen, hcapLe, hm1⟩
      · sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]
            refine lkDecSpec_of_ready (lkDecReady_mono hc1 hdL) hm1 fun _ m2 hc2 hm2 => ?_
            have hc12 : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m2 :=
              fun k hk => hc2 k (hc1 k hk)
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]
                refine lkDecSpec_of_ready (hdR m2 hc12) hm2 fun _ m3 hc3 hm3 => ?_
                have hc13 : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m3 :=
                  fun k hk => hc3 k (hc12 k hk)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]
                    refine lkDecSpec_of_ready (hdV m3 hc13) hm3 fun _ m4 _ hm4 => ?_
                    sym => fsteps; tactic => exact Or.inl ⟨rfl, hm4⟩
      · have hHins : (LkHeapMap.insert H_heap n {
            hdr := lkMkCtorHdr color.toNat 3 8, cap := cap,
            pay := .ctor [1#64, 1#64, 1#64] sc }) n =
            some {
              hdr := lkMkCtorHdr color.toNat 3 8, cap := cap,
              pay := .ctor [1#64, 1#64, 1#64] sc } := lkHeapMap_insert_self _ _ _
        obtain ⟨k0, G, hmG, hClose⟩ := lkTwoZone_update_ctor3_u64 hHins hscLen hm1
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; refine hSet _ _ _ _ ?_; dsimp only [lkCtorSetSpec, vals, Arg.val]
            refine ⟨1#64, cell64 (n + 16#64) 1#64 ⋆ cell64 (n + 24#64) 1#64 ⋆
              cell64 (n + 32#64) k0 ⋆ G,
              by rw [show ((0 : BitVec 32).setWidth 64 <<< 3) = 0#64 by decide, BitVec.add_zero]
                 framecalc using hmG, fun m2 hm2 => ?_⟩
            rw [show ((0 : BitVec 32).setWidth 64 <<< 3) = 0#64 by decide, BitVec.add_zero] at hm2
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; refine hSet _ _ _ _ ?_
                dsimp only [lkCtorSetSpec, vals, Arg.val]
                refine ⟨1#64, cell64 (n + 8#64) left ⋆ cell64 (n + 24#64) 1#64 ⋆
                  cell64 (n + 32#64) k0 ⋆ G,
                  by rw [BitVec.add_assoc,
                      show (8#64 : BitVec 64) + ((1 : BitVec 32).setWidth 64 <<< 3) =
                        16#64 by decide]
                     framecalc using hm2, fun m3 hm3 => ?_⟩
                rw [BitVec.add_assoc,
                  show (8#64 : BitVec 64) + ((1 : BitVec 32).setWidth 64 <<< 3) =
                    16#64 by decide] at hm3
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; refine hSet _ _ _ _ ?_
                    dsimp only [lkCtorSetSpec, vals, Arg.val]
                    refine ⟨1#64, cell64 (n + 8#64) left ⋆ cell64 (n + 16#64) right ⋆
                      cell64 (n + 32#64) k0 ⋆ G,
                      by rw [BitVec.add_assoc,
                          show (8#64 : BitVec 64) + ((2 : BitVec 32).setWidth 64 <<< 3) =
                            24#64 by decide]
                         framecalc using hm3, fun m4 hm4 => ?_⟩
                    rw [BitVec.add_assoc,
                      show (8#64 : BitVec 64) + ((2 : BitVec 32).setWidth 64 <<< 3) =
                        24#64 by decide] at hm4
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; refine hSetU64 _ _ _ _ ?_
                        dsimp only [lkCtorSetU64Spec, vals, Arg.val]
                        refine ⟨k0, cell64 (n + 8#64) left ⋆ cell64 (n + 16#64) right ⋆
                          cell64 (n + 24#64) val ⋆ G,
                          by rw [BitVec.add_assoc,
                              show (8#64 : BitVec 64) + (24 : BitVec 32).setWidth 64 =
                                32#64 by decide]
                             framecalc using hm4, fun m5 hm5 => ?_⟩
                        rw [BitVec.add_assoc,
                          show (8#64 : BitVec 64) + (24 : BitVec 32).setWidth 64 =
                            32#64 by decide] at hm5
                        have hm5' := hClose left right val key m5 (by framecalc using hm5)
                        have hEqH : LkHeapMap.insert (LkHeapMap.insert H_heap n {
                            hdr := lkMkCtorHdr color.toNat 3 8,
                            cap := cap, pay := .ctor [1#64, 1#64, 1#64] sc }) n {
                              hdr := lkMkCtorHdr color.toNat 3 8, cap := cap,
                              pay := .ctor [left, right, val] (scalarToBytes i64 key) } =
                            LkHeapMap.insert H_heap n {
                              hdr := lkMkCtorHdr color.toNat 3 8, cap := cap,
                              pay := .ctor [left, right, val] (scalarToBytes i64 key) } := by
                          funext q; by_cases hq : q = n <;> simp [LkHeapMap.insert, hq]
                        rw [hEqH] at hm5'
                        sym =>
                          fsteps
                          tactic => exact Or.inr ⟨hn0, hnsc, hHn, hPn, cap, hcapLe, hm5'⟩

@[expose] def lkPsetClearSpec : Spec [i64] [] :=
  fun (s, ()) m Q _ =>
    ∃ (entries cap len : BitVec 64)
      (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (R : Mem 64 → Prop),
      (entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59) ∧
      (lkPsetHdrMem s entries cap len ⋆
        (if entries = 0#64 then emp else lkSlot24Array entries es) ⋆ R) m ∧
      ∀ m', (lkPsetHdrMem s entries cap 0#64 ⋆
        (if entries = 0#64 then emp
         else lkSlot24Array entries (List.replicate cap.toNat (0#64, 0#64, 0#64))) ⋆ R) m' →
        Q () m'

theorem lk_pset_clear_wp (Γ : Env) :
    ∀ xs m Q X, lkPsetClearSpec xs m Q X → Func.wp Γ lk_pset_clear.body xs m Q X := by
  rintro ⟨s, ⟨⟩⟩ m Q X ⟨entries, cap, len, es, R, hlen, hm, hQ⟩
  dsimp only [Func.wp, lk_pset_clear, lk_pset_clear_body]
  unfold lkPsetHdrMem at hm
  by_cases he0 : entries = 0#64
  · subst he0; simp only [↓reduceIte, sep_emp] at hm hQ
    sym => fsteps; tactic => unfold lkPsetHdrMem; framecalc
  · simp only [he0, ↓reduceIte] at hm hQ
    have ⟨hesLen, hcapLt⟩ := hlen he0
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group
          (fun _ mJ => (cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
            lkSlot24Array entries (List.replicate cap.toNat (0#64, 0#64, 0#64)) ⋆ R) mJ)
          (fun _ _ mJ hmJ => ?_) (fun J hJ => ?_)
        · sym => fsteps; tactic => unfold lkPsetHdrMem; framecalc
        · sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_while_record (ts := [i64])
                (α := BitVec 64 × List (BitVec 64 × BitVec 64 × BitVec 64))
                (fun st => (st.1, ())) (fun st => cap.toNat - st.1.toNat)
                (fun st => st.1.toNat ≤ cap.toNat ∧ st.2.length = cap.toNat ∧
                  ∀ j, j < st.1.toNat → st.2[j]? = some (0#64, 0#64, 0#64))
                (fun st => lkSlot24Array entries st.2)
                (cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆ R)
                (fun _ hL => hL (0#64, es) m
                  ⟨Nat.zero_le _, hesLen, fun _ h => by simp at h⟩ (by framecalc using hm))
                fun _ ⟨i, es'⟩ m1 ⟨hile, helen, hall⟩ hm1 ih => ?_
              dsimp only [Blocks.get] at hile helen hall hm1 ⊢
              by_cases hilt : i.toNat < cap.toNat
              · have hult : i.ult cap = true := by simp [BitVec.ult, hilt]
                have hi1 := bv64_add1_toNat (a := i) (by omega)
                have hiB : i.toNat < es'.length := by omega
                obtain ⟨R', hslot, hClose⟩ := lkSlot24Array_focus_frame (m := m1) hiB
                  (F := cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆ R) hm1
                rw [bv64_mul24_eq i (by omega)] at hslot hClose; unfold lkSlot24Cell at hslot
                sym =>
                  fsteps
                  tactic =>
                    rename_i m2 hm2
                    have hm2' := hClose
                      (cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆ R)
                      (0#64, 0#64, 0#64) m2 (by unfold lkSlot24Cell; framecalc using hm2)
                    refine ih (i + 1#64, es'.set i.toNat (0#64, 0#64, 0#64)) m2
                      (by dsimp only; omega)
                      ⟨by dsimp only; omega, by simp [helen], fun j hj => by
                        dsimp only at hj ⊢; by_cases hji : j = i.toNat
                        · subst hji; simp [helen, hilt]
                        · rw [List.getElem?_set_ne (Ne.symm hji)]; exact hall j (by omega)⟩
                      hm2'
              · have hult : i.ult cap = false := by simp [BitVec.ult, hilt]
                have hesEq := list_eq_replicate_of_all helen (fun j hj => hall j (by omega))
                sym => fsteps; tactic => rw [← hesEq]; framecalc using hm1

@[expose] def lkPsetProbeAux (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (mask a b idx : BitVec 64) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    let e := es.getD idx.toNat (0#64, 0#64, 0#64)
    if e.2.2 = 0#64 then false
    else if e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b then true
    else lkPsetProbeAux es mask a b ((idx + 1#64) &&& mask) rem

@[expose] def lkPsetContainsSpec : Spec [i64, i64, i64] [i32] :=
  fun (s, a, b, ()) m Q _ =>
    ∃ (entries cap len : BitVec 64)
      (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (R : Mem 64 → Prop),
      let hit := if cap = 0#64 ∨ entries = 0#64 then false
        else lkPsetProbeAux es (cap - 1#64) a b (lkHashPair a b &&& (cap - 1#64)) cap.toNat
      (cap ≠ 0#64 → entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59) ∧
      (lkPsetHdrMem s entries cap len ⋆
        (if cap = 0#64 ∨ entries = 0#64 then emp else lkSlot24Array entries es) ⋆ R) m ∧
      Q (if hit then 1#32 else 0#32, ()) m

theorem lk_pset_contains_wp (Γ : Env) (hPair : Γ.Has "lk_hash_pair" lkHashPairSpec) :
    ∀ xs m Q X, lkPsetContainsSpec xs m Q X → Func.wp Γ lk_pset_contains.body xs m Q X := by
  rintro ⟨s, a, b, ⟨⟩⟩ m Q X ⟨entries, cap, len, es, R, hlen, hm, hQ⟩
  dsimp only [Func.wp, lk_pset_contains, lk_pset_contains_body]
  unfold lkPsetHdrMem at hm
  by_cases hc0 : cap = 0#64
  · subst hc0; simp only [true_or, ↓reduceIte, Bool.false_eq_true] at hQ; sym => fsteps
  · by_cases he0 : entries = 0#64
    · subst he0; simp only [or_true, ↓reduceIte, Bool.false_eq_true] at hQ; sym => fsteps
    · have hne : ¬ (cap = 0#64 ∨ entries = 0#64) := fun h => h.elim hc0 he0
      simp only [hne, ↓reduceIte] at hm hQ
      have ⟨hesLen, hcapLt⟩ := hlen hc0 he0
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; refine hPair _ _ _ _ ?_; dsimp only [lkHashPairSpec, vals, Arg.val]
          sym =>
            fsteps_nogrp
            ftactic =>
              let target := lkPsetProbeAux es (cap - 1#64) a b
                (lkHashPair a b &&& (cap - 1#64)) cap.toNat
              refine wp_while_record_pure (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
                (fun st => (st.1, st.2, ())) (fun st => cap.toNat - st.2.toNat)
                (fun st => st.2.toNat ≤ cap.toNat ∧ st.1.toNat < cap.toNat ∧
                  lkPsetProbeAux es (cap - 1#64) a b st.1 (cap.toNat - st.2.toNat) = target)
                (fun _ hL => hL (lkHashPair a b &&& (cap - 1#64), 0#64)
                  ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hc0, rfl⟩)
                fun _ ⟨idx, step⟩ ⟨hsle, hilt, hpr⟩ ih => ?_
              dsimp only [Blocks.get] at hsle hilt hpr ⊢
              by_cases hslt : step.toNat < cap.toNat
              · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
                have hidxB : idx.toNat < es.length := by omega
                obtain ⟨R', hslot, _⟩ := lkSlot24Array_focus_frame (m := m) hidxB
                  (F := cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆ R)
                  (by framecalc using hm)
                rw [bv64_mul24_eq idx (by omega)] at hslot; unfold lkSlot24Cell at hslot
                have hrem : cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 := by omega
                rw [hrem] at hpr; unfold lkPsetProbeAux at hpr; rw [getD_eq_getElem hidxB] at hpr
                by_cases hst0 : (es[idx.toNat]'hidxB).2.2 = 0#64
                · simp only [hst0, ↓reduceIte] at hpr
                  change Q (if target = true then 1#32 else 0#32, ()) m at hQ
                  rw [← hpr] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ; sym => fsteps
                · simp only [hst0, ↓reduceIte] at hpr
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group
                        (fun _ mJ => mJ = m ∧
                          lkPsetProbeAux es (cap - 1#64) a b ((idx + 1#64) &&& (cap - 1#64))
                            (cap.toNat - (step.toNat + 1)) = target)
                        (fun _ _ mJ ⟨hmJ, hpr'⟩ => ?_) (fun J hJ => ?_)
                      · subst hmJ
                        have hs1 := bv64_add1_toNat (a := step) (by omega)
                        sym =>
                          fsteps
                          tactic =>
                            exact ih ((idx + 1#64) &&& (cap - 1#64), step + 1#64)
                              (by dsimp only; omega)
                              ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hc0,
                                by simpa [hs1] using hpr'⟩
                      · by_cases hst1 : (es[idx.toNat]'hidxB).2.2 = 1#64
                        · by_cases ha : (es[idx.toNat]'hidxB).1 = a
                          · by_cases hb : (es[idx.toNat]'hidxB).2.1 = b
                            · simp only [hst1, ha, hb, and_self, ↓reduceIte] at hpr
                              change Q (if target = true then 1#32 else 0#32, ()) m at hQ
                              rw [← hpr] at hQ; simp only [↓reduceIte] at hQ; sym => fsteps
                            · simp only [hst1, ha, hb, and_false, ↓reduceIte] at hpr
                              sym => fsteps; tactic => exact ⟨rfl, hpr⟩
                          · simp only [hst1, ha, false_and, and_false, ↓reduceIte] at hpr
                            sym => fsteps; tactic => exact ⟨rfl, hpr⟩
                        · simp only [hst1, false_and, ↓reduceIte] at hpr
                          sym => fsteps; tactic => exact ⟨rfl, hpr⟩
              · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
                have hzero : cap.toNat - step.toNat = 0 := by omega
                rw [hzero] at hpr; unfold lkPsetProbeAux at hpr
                change Q (if target = true then 1#32 else 0#32, ()) m at hQ
                rw [← hpr] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ; sym => fsteps

@[expose] def lkRcache16InsertSpec : Spec [i64, i64, i64, i64] [] :=
  fun (rt, c, key, val, ()) m Q _ =>
    if key = 0#64 then Q () m
    else
      ∃ (H_heap H_heap' : LkHeapMap) (H_persist : LkPersistMap)
        (ks vs : List (BitVec 64)) (R : Mem 64 → Prop),
        let slot := (lkRcache16Slot key).toNat
        let H1 := lkTwoZoneShareStep H_heap val
        ks.length = 16 ∧ vs.length = 16 ∧
        LkTwoZoneWf H_persist H_heap val ∧
        (if ks.getD slot 0#64 = 0#64 then H_heap' = H1
         else LkDecReady rt H_persist H1 (vs.getD slot 0#64) H_heap' m) ∧
        (LkTwoZoneInv rt H_heap H_persist ⋆ array64 c ks ⋆ array64 (c + 128#64) vs ⋆ R) m ∧
        ∀ m', (LkTwoZoneInv rt H_heap' H_persist ⋆
          array64 c (ks.set slot key) ⋆ array64 (c + 128#64) (vs.set slot val) ⋆ R) m' →
          Q () m'

theorem lk_rcache16_insert_wp (Γ : Env)
    (hSlot : Γ.Has "lk_rcache16_slot" lkRcache16SlotSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecSpec) :
    ∀ xs m Q X, lkRcache16InsertSpec xs m Q X → Func.wp Γ lk_rcache16_insert.body xs m Q X := by
  rintro ⟨rt, c, key, val, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, lk_rcache16_insert, lk_rcache16_insert_body]
  unfold lkRcache16InsertSpec at hspec
  by_cases hk0 : key = 0#64
  · subst hk0; simp only [↓reduceIte] at hspec; sym => fsteps
  · simp only [hk0, ↓reduceIte] at hspec
    rcases hspec with ⟨H_heap, H_heap', H_persist, ks, vs, R, hks, hvs, hwf, hev, hm, hQ⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; refine hSlot _ _ _ _ ?_
        dsimp only [lkRcache16SlotSpec, vals, Arg.val]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; refine hInc _ _ _ _ ?_; dsimp only [vals, Arg.val]
            refine lkIncSpec_twoZone hwf
              (sep_cast hm (by ac_rfl) : (LkTwoZoneInv rt H_heap H_persist ⋆
                (array64 c ks ⋆ array64 (c + 128#64) vs ⋆ R)) m) fun m1 hc1 hm1 => ?_
            have hlt := lkRcache16Slot_lt key
            have hkB : (lkRcache16Slot key).toNat < ks.length := by omega
            have hvB : (lkRcache16Slot key).toNat < vs.length := by omega
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group
                  (fun _ mJ => (LkTwoZoneInv rt H_heap' H_persist ⋆
                    array64 c ks ⋆ array64 (c + 128#64) vs ⋆ R) mJ)
                  (fun _ _ mJ hmJ => ?_) (fun J hJ => ?_)
                · sym =>
                    fsteps_nogrp
                    tactic =>
                      rename_i m2 pk hpk_eq _ hm2
                      dsimp only [wp, vals, Arg.val]
                      have hst := store_array64 (a := c + 128#64) (xs := vs)
                        (i := (lkRcache16Slot key).toNat) (v := val) (m := m2) (hi := hvB)
                        (R := LkTwoZoneInv rt H_heap' H_persist ⋆ array64 c pk ⋆ R)
                        (by framecalc using hm2)
                      have haddr : c + 128#64 + BitVec.ofNat 64 (8 * (lkRcache16Slot key).toNat) =
                          c + 128#64 + lkRcache16Slot key * 8#64 := by
                        congr 1; apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                          Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
                      rw [haddr] at hst; refine ⟨hst.1, ?_⟩
                      have hst2 := hst.2
                      exact hQ _ (by subst hpk_eq; framecalc using hst2)
                · rw [getD_eq_getElem hkB, getD_eq_getElem hvB] at hev
                  by_cases hocc : ks[(lkRcache16Slot key).toNat]'hkB = 0#64
                  · simp only [hocc, ↓reduceIte] at hev; subst hev
                    sym => fsteps; tactic => framecalc using hm1
                  · simp only [hocc, ↓reduceIte] at hev
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        rw [wp]; dsimp only [vals, Arg.val]
                        have hld := loadVal_array64 (a := c + 128#64) (xs := vs)
                          (i := (lkRcache16Slot key).toNat) (m := m1) (hi := hvB)
                          (R := LkTwoZoneInv rt (lkTwoZoneShareStep H_heap val) H_persist ⋆
                            array64 c ks ⋆ R)
                          (by framecalc using hm1)
                        have haddr : c + 128#64 +
                            BitVec.ofNat 64 (8 * (lkRcache16Slot key).toNat) =
                            c + 128#64 + lkRcache16Slot key * 8#64 := by
                          congr 1; apply BitVec.eq_of_toNat_eq
                          rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                            Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
                        rw [haddr] at hld
                        refine ⟨vs[(lkRcache16Slot key).toNat]'hvB, hld, ?_⟩
                        apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]
                        refine lkDecSpec_of_ready (lkDecReady_mono hc1 hev) hm1 fun _ m2 _ hm2 => ?_
                        sym => fsteps; tactic => framecalc using hm2

@[expose] def LkRcacheClearRel (rt : BitVec 64) (H_persist : LkPersistMap)
    (ks vs : List (BitVec 64)) (m : Mem 64) : Nat → LkHeapMap → LkHeapMap → Prop
  | 0, H, H' => H' = H
  | n + 1, H, H' =>
    let idx := 16 - (n + 1)
    if ks.getD idx 0#64 = 0#64 then LkRcacheClearRel rt H_persist ks vs m n H H'
    else ∃ H1, LkDecReady rt H_persist H (vs.getD idx 0#64) H1 m ∧
      LkRcacheClearRel rt H_persist ks vs m n H1 H'

private theorem lkHasDelCap_of_eq_subheap {rt : BitVec 64} {H : LkHeapMap}
    {H_persist : LkPersistMap} {F1 F2 : Mem 64 → Prop} {mTZ m1 m2 : Mem 64}
    (hmTZ : LkTwoZoneInv rt H H_persist mTZ)
    (h1 : (Eq mTZ ⋆ F1) m1) (h2 : (Eq mTZ ⋆ F2) m2) :
    ∀ k, LkHasDelCap rt k m1 → LkHasDelCap rt k m2 := by
  unfold LkTwoZoneInv at hmTZ
  rcases hmTZ with ⟨_, hHZP⟩
  rcases sep_iff.mp hHZP with ⟨mH, mP, hmU, hdHP, hHZ, _⟩
  rcases hHZ with ⟨regs, live, rm, addrs, dsRest, dsCapBytes,
    _, _, _, _, _, _, _, _, _, _, _, _, hmH⟩
  have hFull1 : (lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs live ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ F1)) m1 := by
    have hTZ1 : ((lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs live ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
        lkHeapObjsMem LkHeapMap.empty [])) ⋆ Eq mP) mTZ :=
      sep_iff.mpr ⟨mH, mP, hmU, hdHP, sep_cast hmH (by ac_rfl), rfl⟩
    exact sep_cast (sep_mono (fun _ h => h ▸ hTZ1) h1) (by ac_rfl)
  have hFull2 : (lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs live ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ F2)) m2 := by
    have hTZ2 : ((lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs live ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
        lkHeapObjsMem LkHeapMap.empty [])) ⋆ Eq mP) mTZ :=
      sep_iff.mpr ⟨mH, mP, hmU, hdHP, sep_cast hmH (by ac_rfl), rfl⟩
    exact sep_cast (sep_mono (fun _ h => h ▸ hTZ2) h2) (by ac_rfl)
  have hld1 := lkRtMetaMem_load_delCap hFull1
  have hld2 := lkRtMetaMem_load_delCap hFull2
  intro k ⟨c, hl, hle⟩; rw [hld1] at hl; cases hl; exact ⟨_, hld2, hle⟩

@[expose] def lkRcache16ClearSpec : Spec [i64, i64] [] :=
  fun (rt, c, ()) m Q _ =>
    ∃ (H_heap H_heap' : LkHeapMap) (H_persist : LkPersistMap)
      (ks vs : List (BitVec 64)) (R : Mem 64 → Prop),
      ks.length = 16 ∧ vs.length = 16 ∧
      LkRcacheClearRel rt H_persist ks vs m 16 H_heap H_heap' ∧
      (LkTwoZoneInv rt H_heap H_persist ⋆ array64 c ks ⋆ array64 (c + 128#64) vs ⋆ R) m ∧
      ∀ m', (LkTwoZoneInv rt H_heap' H_persist ⋆
        array64 c (List.replicate 16 0#64) ⋆
        array64 (c + 128#64) (List.zipWith (fun k v => if k = 0#64 then v else 1#64) ks vs) ⋆
        R) m' → Q () m'

theorem lk_rcache16_clear_wp (Γ : Env) (hDec : Γ.Has "lk_dec" lkDecSpec) :
    ∀ xs m Q X, lkRcache16ClearSpec xs m Q X → Func.wp Γ lk_rcache16_clear.body xs m Q X := by
  rintro ⟨rt, c, ⟨⟩⟩ m Q X ⟨H_heap, H_heap', H_persist, ks, vs, R, hks, hvs, hrel, hm, hQ⟩
  dsimp only [Func.wp, lk_rcache16_clear, lk_rcache16_clear_body]
  refine wp_while_record_mem (ts := [i64])
    (α := BitVec 64 × List (BitVec 64) × List (BitVec 64) × LkHeapMap)
    (fun s => (s.1, ())) (fun s => 16 - s.1.toNat)
    (fun s ml => s.1.toNat ≤ 16 ∧ s.2.1.length = 16 ∧ s.2.2.1.length = 16 ∧
      (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k ml) ∧
      LkRcacheClearRel rt H_persist ks vs m (16 - s.1.toNat) s.2.2.2 H_heap' ∧
      (∀ j, j < s.1.toNat → s.2.1[j]? = some 0#64 ∧
        s.2.2.1[j]? = if ks.getD j 0#64 = 0#64 then vs[j]? else some 1#64) ∧
      (∀ j, s.1.toNat ≤ j → j < 16 → s.2.1[j]? = ks[j]? ∧ s.2.2.1[j]? = vs[j]?) ∧
      (LkTwoZoneInv rt s.2.2.2 H_persist ⋆ array64 c s.2.1 ⋆
        array64 (c + 128#64) s.2.2.1 ⋆ R) ml)
    (fun _ hL => hL (0#64, ks, vs, H_heap) m
      ⟨Nat.zero_le _, hks, hvs, fun _ h => h, hrel, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ _ => ⟨rfl, rfl⟩, hm⟩)
    fun _ ⟨i, ks', vs', Hcur⟩ m1 ⟨hile, hkl, hvl, hcap, hrc, hpre, hsuf, hm1⟩ ih => ?_
  dsimp only [Blocks.get] at hile hkl hvl hcap hrc hpre hsuf hm1 ⊢
  by_cases hilt : i.toNat < 16
  · have hult : i.ult 16#64 = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_of_lt16 i hilt
    have hrem : 16 - i.toNat = (16 - (i.toNat + 1)) + 1 := by omega
    rw [hrem] at hrc; unfold LkRcacheClearRel at hrc
    have hidxEq : 16 - (16 - (i.toNat + 1) + 1) = i.toNat := by omega
    rw [hidxEq] at hrc
    have hkB : i.toNat < ks.length := by omega
    have hvB : i.toNat < vs.length := by omega
    have hk'B : i.toNat < ks'.length := by omega
    have hv'B : i.toNat < vs'.length := by omega
    have ⟨hksEq, hvsEq⟩ := hsuf i.toNat (Nat.le_refl _) hilt
    have hki : ks'[i.toNat]'hk'B = ks[i.toNat]'hkB := by
      have := hksEq; rw [List.getElem?_eq_getElem hk'B, List.getElem?_eq_getElem hkB] at this
      exact Option.some.inj this
    have hvi : vs'[i.toNat]'hv'B = vs[i.toNat]'hvB := by
      have := hvsEq; rw [List.getElem?_eq_getElem hv'B, List.getElem?_eq_getElem hvB] at this
      exact Option.some.inj this
    dsimp only at hrc
    rw [getD_eq_getElem hkB, getD_eq_getElem hvB] at hrc
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group
          (fun _ mJ => ∃ ksN vsN HN, ksN.length = 16 ∧ vsN.length = 16 ∧
            (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k mJ) ∧
            LkRcacheClearRel rt H_persist ks vs m (16 - (i.toNat + 1)) HN H_heap' ∧
            (∀ j, j < i.toNat + 1 → ksN[j]? = some 0#64 ∧
              vsN[j]? = if ks.getD j 0#64 = 0#64 then vs[j]? else some 1#64) ∧
            (∀ j, i.toNat + 1 ≤ j → j < 16 → ksN[j]? = ks[j]? ∧ vsN[j]? = vs[j]?) ∧
            (LkTwoZoneInv rt HN H_persist ⋆ array64 c ksN ⋆ array64 (c + 128#64) vsN ⋆ R) mJ)
          (fun _ _ mJ ⟨ksN, vsN, HN, hklN, hvlN, hcN, hrN, hprN, hsfN, hmN⟩ => ?_)
          (fun J hJ => ?_)
        · sym =>
            fsteps
            tactic =>
              exact ih (i + 1#64, ksN, vsN, HN) mJ (by dsimp only; omega)
                ⟨by dsimp only; omega, hklN, hvlN, hcN, by simpa [hi1] using hrN,
                  by simpa [hi1] using hprN, by simpa [hi1] using hsfN, hmN⟩
        · by_cases hki0 : ks[i.toNat]'hkB = 0#64
          · simp only [hki0, ↓reduceIte] at hrc
            have hki0' : ks'[i.toNat]'hk'B = 0#64 := hki.trans hki0
            sym =>
              fsteps
              tactic =>
                refine ⟨ks', vs', Hcur, hkl, hvl, hcap, hrc, fun j hj => ?_,
                  fun j hj1 hj2 => hsuf j (by omega) hj2, hm1⟩
                by_cases hji : j = i.toNat
                · subst hji; rw [getD_eq_getElem hkB, hki0]; simp only [↓reduceIte]
                  exact ⟨by rw [List.getElem?_eq_getElem hk'B, hki0'], hvsEq⟩
                · exact hpre j (by omega)
          · simp only [hki0, ↓reduceIte] at hrc
            rcases hrc with ⟨H1, hready, hrc1⟩
            have hkiNe' : ks'[i.toNat]'hk'B ≠ 0#64 := fun h => hki0 (hki.symm.trans h)
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]
                rw [hvi]
                refine lkDecSpec_of_ready (lkDecReady_mono hcap hready)
                  (sep_cast hm1 (by ac_rfl) : (LkTwoZoneInv rt Hcur H_persist ⋆
                    (array64 c ks' ⋆ array64 (c + 128#64) vs' ⋆ R)) m1) fun _ m2 hc2 hm2 => ?_
                obtain ⟨mTZ, mRest, hmu2, hd2, hmTZ, hmRest⟩ := sep_iff.mp hm2
                have hm2eq : (Eq mTZ ⋆ array64 c ks' ⋆ array64 (c + 128#64) vs' ⋆ R) m2 :=
                  sep_cast (sep_iff.mpr ⟨mTZ, mRest, hmu2, hd2, rfl, hmRest⟩) (by ac_rfl)
                sym =>
                  fsteps_nogrp
                  tactic =>
                    rename_i pk1 hpk1 _ _ m4 _ _ _ _ pk2 hpk2 _ hm4eq
                    have hcap3 : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m4 := fun k hk =>
                      lkHasDelCap_of_eq_subheap hmTZ
                        (sep_cast hm2eq (by ac_rfl) : (Eq mTZ ⋆ (array64 c ks' ⋆
                          array64 (c + 128#64) vs' ⋆ R)) m2)
                        hm4eq k (hc2 k (hcap k hk))
                    have hm4' : (LkTwoZoneInv rt H1 H_persist ⋆
                        array64 c (ks'.set i.toNat 0#64) ⋆
                        array64 (c + 128#64) (vs'.set i.toNat 1#64) ⋆ R) m4 := by
                      subst hpk1 hpk2
                      exact sep_cast (sep_mono (fun _ h => h ▸ hmTZ) hm4eq) (by ac_rfl)
                    refine ⟨ks'.set i.toNat 0#64, vs'.set i.toNat 1#64, H1,
                      by simp [hkl], by simp [hvl], hcap3, hrc1, fun j hj => ?_,
                      fun j hj1 hj2 => ?_, hm4'⟩
                    · by_cases hji : j = i.toNat
                      · subst hji; rw [getD_eq_getElem hkB]; simp [hki0, hkl, hvl, hilt]
                      · have ⟨hkj, hvj⟩ := hpre j (by omega)
                        rw [List.getElem?_set_ne (Ne.symm hji), List.getElem?_set_ne (Ne.symm hji)]
                        exact ⟨hkj, hvj⟩
                    · have ⟨hkj, hvj⟩ := hsuf j (by omega) hj2
                      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                      exact ⟨hkj, hvj⟩
  · have hult : i.ult 16#64 = false := by simp [BitVec.ult, hilt]
    have hi16 : i.toNat = 16 := by omega
    have hzero : 16 - i.toNat = 0 := by omega
    rw [hzero] at hrc; unfold LkRcacheClearRel at hrc; subst hrc
    have hksEq := list_eq_replicate_of_all hkl (fun j hj => (hpre j (by omega)).1)
    have hvsEq : vs' = List.zipWith (fun k v => if k = 0#64 then v else 1#64) ks vs := by
      apply List.ext_getElem
      · rw [hvl, List.length_zipWith, hks, hvs]; simp
      · intro j hj1 hj2
        have h2 := (hpre j (by omega)).2
        rw [List.getElem?_eq_getElem hj1, getD_eq_getElem (by omega : j < ks.length),
          List.getElem?_eq_getElem (by omega : j < vs.length)] at h2
        rw [List.getElem_zipWith]
        by_cases hkj0 : ks[j]'(by omega) = 0#64
        · simp only [hkj0, ↓reduceIte] at h2 ⊢; exact Option.some.inj h2
        · simp only [hkj0, ↓reduceIte] at h2 ⊢; exact Option.some.inj h2
    sym => fsteps_nogrp; tactic => rw [← hksEq, ← hvsEq]; exact hm1

theorem lkRbMkNodeSpec_xfree : lkRbMkNodeSpec.XFree := by xfree
theorem lkPsetClearSpec_xfree : lkPsetClearSpec.XFree := by xfree
theorem lkPsetContainsSpec_xfree : lkPsetContainsSpec.XFree := by xfree
theorem lkRcache16InsertSpec_xfree : lkRcache16InsertSpec.XFree := by xfree
theorem lkRcache16ClearSpec_xfree : lkRcache16ClearSpec.XFree := by xfree

end

/-! ## 1. Certified Function Lists, Specification Tables, & Closed `ModuleOk` -/

public section

@[expose] def lkLeanObjCert_fns : List Fn :=
  [ lk_rt_init, lk_rt_add_region, lk_rt_reserve_del_stack, lk_rt_destroy
  , lk_box, lk_unbox, lk_is_scalar, lk_obj_tag
  , lk_is_persistent, lk_is_exclusive, lk_is_exclusive_obj
  , lk_is_shared, lk_is_mt_or_sticky, lk_set_non_heap_header
  , lk_inc_n, lk_inc, lk_dec_ref_inline
  , lk_del_push, lk_dec_child, lk_drop_children, lk_dec
  , lk_alloc_ctor, lk_ctor_set_tag, lk_ctor_get, lk_ctor_set
  , lk_ctor_get_uint64, lk_ctor_set_uint64
  , lk_sarray_elem_size, lk_string_size, lk_string_len ]

@[expose] def lkMpzCert_fns : List Fn :=
  [ lk_alloc_mpz_u64, lk_nat_from_u64, lk_nat_to_u64_sat
  , lk_nat_to_ln, lk_ln_to_nat
  , lk_nat_beq, lk_nat_ble, lk_nat_succ, lk_nat_add ]

@[expose] def lkContainersCert_fns : List Fn :=
  [ lean__borrow_ref_const, lean__take_ref_by_val, lean__make_shared_ref
  , lk_objref_copy_roundtrip, lk_objref_nrvo_make, lk_scoped_objref_outlive
  , lk_buf8_init, lk_buf8_push, lk_buf8_get, lk_buf8_pop, lk_buf8_destroy
  , lk_rb_empty, lk_rb_is_empty, lk_rb_is_red, lk_rb_mk_node
  , lk_rb_find_or, lk_rb_contains, lk_rb_find
  , lk_hash_u64, lk_hash_pair, lk_hmap_init, lk_hmap_destroy
  , lk_hmap_find, lk_hmap_get_or, lk_hmap_erase
  , lk_pset_init, lk_pset_destroy, lk_pset_clear, lk_pset_contains
  , lk_rcache16_init, lk_rcache16_slot, lk_rcache16_lookup
  , lk_rcache16_insert, lk_rcache16_clear ]

@[expose] def lkLeanObjCertSpecs : List SpecEntry :=
  [ ⟨"lk_rt_init", [i64], [], lkRtInitSpec, false⟩
  , ⟨"lk_rt_add_region", [i64, i64, i64], [i64], lkRtAddRegionSpec, false⟩
  , ⟨"lk_rt_reserve_del_stack", [i64, i64], [i64], lkRtReserveDelStackSpec, false⟩
  , ⟨"lk_rt_destroy", [i64], [], lkRtDestroySpec, false⟩
  , ⟨"lk_box", [i64], [i64], lkBoxSpec, false⟩
  , ⟨"lk_unbox", [i64], [i64], lkUnboxSpec, false⟩
  , ⟨"lk_is_scalar", [i64], [i32], lkIsScalarSpec, false⟩
  , ⟨"lk_obj_tag", [i64], [i32], lkObjTagSpec, false⟩
  , ⟨"lk_is_persistent", [i64], [i32], lkIsPersistentSpec, false⟩
  , ⟨"lk_is_exclusive", [i64], [i32], lkIsExclusiveSpec, false⟩
  , ⟨"lk_is_exclusive_obj", [i64], [i32], lkIsExclusiveObjSpec, false⟩
  , ⟨"lk_is_shared", [i64], [i32], lkIsSharedSpec, false⟩
  , ⟨"lk_is_mt_or_sticky", [i64], [i32], lkIsMtOrStickySpec, false⟩
  , ⟨"lk_set_non_heap_header", [i64, i32, i32, i32], [], lkSetNonHeapHeaderSpec, false⟩
  , ⟨"lk_inc_n", [i64, i64], [], lkIncNSpec, false⟩
  , ⟨"lk_inc", [i64], [], lkIncSpec, false⟩
  , ⟨"lk_dec_ref_inline", [i64], [], lkDecRefInlineSpec, false⟩
  , ⟨"lk_del_push", [i64, i64], [i64], lkDelPushSpec, false⟩
  , ⟨"lk_dec_child", [i64, i64], [i64], lkDecChildSpec, false⟩
  , ⟨"lk_drop_children", [i64, i64], [i64], lkDropChildrenSpec, false⟩
  , ⟨"lk_dec", [i64, i64], [i32], lkDecSpec, false⟩
  , ⟨"lk_alloc_ctor", [i64, i32, i32, i32], [i64], lkAllocCtorSpec, false⟩
  , ⟨"lk_ctor_set_tag", [i64, i32], [], lkCtorSetTagSpec, false⟩
  , ⟨"lk_ctor_get", [i64, i32], [i64], lkCtorGetSpec, false⟩
  , ⟨"lk_ctor_set", [i64, i32, i64], [], lkCtorSetSpec, false⟩
  , ⟨"lk_ctor_get_uint64", [i64, i32], [i64], lkCtorGetU64Spec, false⟩
  , ⟨"lk_ctor_set_uint64", [i64, i32, i64], [], lkCtorSetU64Spec, false⟩
  , ⟨"lk_sarray_elem_size", [i64], [i32], lkSArrayElemSizeSpec, false⟩
  , ⟨"lk_string_size", [i64], [i64], lkStringSizeSpec, false⟩
  , ⟨"lk_string_len", [i64], [i64], lkStringLenSpec, false⟩ ]

@[expose] def lkMpzCertSpecs : List SpecEntry :=
  [ ⟨"lk_alloc_mpz_u64", [i64, i64], [i64], lkAllocMpzU64Spec, false⟩
  , ⟨"lk_nat_from_u64", [i64, i64], [i64], lkNatFromU64Spec, false⟩
  , ⟨"lk_nat_to_u64_sat", [i64], [i64], lkNatToU64SatSpec, false⟩
  , ⟨"lk_nat_to_ln", [i64, i64], [i64], lkNatToLnSpec, false⟩
  , ⟨"lk_ln_to_nat", [i64, i64, i64], [i64], lkLnToNatSpec, false⟩
  , ⟨"lk_nat_beq", [i64, i64, i64], [i64], lkNatBeqSpec, false⟩
  , ⟨"lk_nat_ble", [i64, i64, i64], [i64], lkNatBleSpec, false⟩
  , ⟨"lk_nat_succ", [i64, i64, i64], [i64], lkNatSuccSpec, false⟩
  , ⟨"lk_nat_add", [i64, i64, i64, i64], [i64], lkNatAddSpec, false⟩ ]

@[expose] def lkContainersCertSpecs : List SpecEntry :=
  [ ⟨"lean__borrow_ref_const", [i64], [i64], lkBorrowRefConstSpec, false⟩
  , ⟨"lean__take_ref_by_val", [i64], [i64], lkTakeRefByValSpec, false⟩
  , ⟨"lean__make_shared_ref", [i64], [i64], lkMakeSharedRefSpec, false⟩
  , ⟨"lk_objref_copy_roundtrip", [i64], [i64], lkObjrefCopyRoundtripSpec, false⟩
  , ⟨"lk_objref_nrvo_make", [i64], [i64], lkObjrefNrvoMakeSpec, false⟩
  , ⟨"lk_scoped_objref_outlive", [i64, i64], [i64], lkScopedObjrefOutliveSpec, false⟩
  , ⟨"lk_buf8_init", [i64], [], lkBuf8InitSpec, false⟩
  , ⟨"lk_buf8_push", [i64, i64, i64], [i64], lkBuf8PushSpec, false⟩
  , ⟨"lk_buf8_get", [i64, i64], [i64], lkBuf8GetSpec, false⟩
  , ⟨"lk_buf8_pop", [i64], [i64], lkBuf8PopSpec, false⟩
  , ⟨"lk_buf8_destroy", [i64, i64], [], lkBuf8DestroySpec, false⟩
  , ⟨"lk_rb_empty", [], [i64], lkRbEmptySpec, false⟩
  , ⟨"lk_rb_is_empty", [i64], [i32], lkRbIsEmptySpec, false⟩
  , ⟨"lk_rb_is_red", [i64], [i32], lkRbIsRedSpec, false⟩
  , ⟨"lk_rb_mk_node", [i64, i32, i64, i64, i64, i64], [i64], lkRbMkNodeSpec, false⟩
  , ⟨"lk_rb_find_or", [i64, i64, i64], [i64], lkRbFindOrSpec, false⟩
  , ⟨"lk_rb_contains", [i64, i64], [i32], lkRbContainsSpec, false⟩
  , ⟨"lk_rb_find", [i64, i64, i64], [i32], lkRbFindSpec, false⟩
  , ⟨"lk_hash_u64", [i64], [i64], lkHashU64Spec, false⟩
  , ⟨"lk_hash_pair", [i64, i64], [i64], lkHashPairSpec, false⟩
  , ⟨"lk_hmap_init", [i64], [], lkHmapInitSpec, false⟩
  , ⟨"lk_hmap_destroy", [i64, i64], [], lkHmapDestroySpec, false⟩
  , ⟨"lk_hmap_find", [i64, i64, i64], [i32], lkHmapFindSpec, false⟩
  , ⟨"lk_hmap_get_or", [i64, i64, i64], [i64], lkHmapGetOrSpec, false⟩
  , ⟨"lk_hmap_erase", [i64, i64], [i32], lkHmapEraseSpec, false⟩
  , ⟨"lk_pset_init", [i64], [], lkPsetInitSpec, false⟩
  , ⟨"lk_pset_destroy", [i64, i64], [], lkPsetDestroySpec, false⟩
  , ⟨"lk_pset_clear", [i64], [], lkPsetClearSpec, false⟩
  , ⟨"lk_pset_contains", [i64, i64, i64], [i32], lkPsetContainsSpec, false⟩
  , ⟨"lk_rcache16_init", [i64], [], lkRcache16InitSpec, false⟩
  , ⟨"lk_rcache16_slot", [i64], [i64], lkRcache16SlotSpec, false⟩
  , ⟨"lk_rcache16_lookup", [i64, i64], [i64], lkRcache16LookupSpec, false⟩
  , ⟨"lk_rcache16_insert", [i64, i64, i64, i64], [], lkRcache16InsertSpec, false⟩
  , ⟨"lk_rcache16_clear", [i64, i64], [], lkRcache16ClearSpec, false⟩ ]

@[expose] def lkRuntimeCertSpecs : List SpecEntry :=
  multiHeapSpecs ++ leanNatSpecs ++ lkLeanObjCertSpecs ++ lkMpzCertSpecs ++ lkContainersCertSpecs

@[expose] def lkRuntimeCertMod : LeanQbe.T.Module :=
  { fns := c0MultiHeapMod.fns ++ leanNatMod.fns ++
      lkLeanObjCert_fns ++ lkMpzCert_fns ++ lkContainersCert_fns
    externs := []
    exits := [] }

abbrev lkRuntimeCertEnv : Env :=
  Env.ofTable lkRuntimeCertSpecs

end

private theorem tableImpl_append {Γ : Env} {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry}
    (hlen : fs1.length = ss1.length)
    (h1 : TableImpl Γ fs1 ss1) (h2 : TableImpl Γ fs2 ss2) :
    TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2) := by
  induction fs1 generalizing ss1 with
  | nil =>
    cases ss1 with
    | nil => exact h2
    | cons _ _ => simp at hlen
  | cons _ _ ih =>
    cases ss1 with
    | nil => simp at hlen
    | cons _ _ => exact ⟨h1.1, ih (by simpa using hlen) h1.2⟩

private theorem allFns_append {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h1 : AllFns P fs1) (h2 : AllFns P fs2) : AllFns P (fs1 ++ fs2) := by
  induction fs1 with
  | nil => exact h2
  | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩

private theorem sat_append_split {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he),
   fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

public section

theorem lkRuntimeCertMod_checkAcyclicTrie : lkRuntimeCertMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkRuntimeCertSpecs_sigs :
    lkRuntimeCertSpecs.map SpecEntry.sig = lkRuntimeCertMod.fns.map Fn.sig := by
  simp only [lkRuntimeCertSpecs, lkRuntimeCertMod, List.map_append]
  rw [multiHeapSpecs_sigs, leanNatSpecs_sigs]
  rfl

theorem lkRuntimeCertSpecs_nodup : (lkRuntimeCertSpecs.map SpecEntry.name).Nodup := by
  have hnames : lkRuntimeCertSpecs.map SpecEntry.name = lkRuntimeCertMod.fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) lkRuntimeCertSpecs_sigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  exact nodup_of_checkAcyclicTrie lkRuntimeCertMod_checkAcyclicTrie hnames

local macro "mem_spec" : tactic =>
  `(tactic| (dsimp only [lkLeanObjCertSpecs, lkMpzCertSpecs, lkContainersCertSpecs]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lkLeanObjSegCert : SegCert multiHeapSpecs lkLeanObjCert_fns lkLeanObjCertSpecs := by
  intro Γ hMh hOwn
  have hInit := has_c0_mheap_init hMh.right
  have hAdd := has_c0_mheap_add_region hMh.right
  have hMalloc := has_c0_mheap_malloc hMh.right
  have hFree := has_c0_mheap_free hMh.right
  have hRealloc := has_c0_mheap_realloc hMh.right
  have hIncN : Γ.Has "lk_inc_n" lkIncNSpec := has_of_sat_mem hOwn (by mem_spec)
  have hDelPush : Γ.Has "lk_del_push" lkDelPushSpec := has_of_sat_mem hOwn (by mem_spec)
  have hDecChild : Γ.Has "lk_dec_child" lkDecChildSpec := has_of_sat_mem hOwn (by mem_spec)
  have hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenSpec :=
    has_of_sat_mem hOwn (by mem_spec)
  simp only [TableImpl, lkLeanObjCert_fns, lkLeanObjCertSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_rt_init_wp Γ hInit⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rt_add_region_wp Γ hAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rt_reserve_del_stack_wp Γ hRealloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rt_destroy_wp Γ hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_box_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_unbox_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_scalar_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_obj_tag_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_persistent_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_is_exclusive_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_exclusive_obj_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_is_shared_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_mt_or_sticky_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_set_non_heap_header_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_inc_n_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_inc_wp Γ hIncN⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_dec_ref_inline_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_del_push_wp Γ hRealloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_dec_child_wp Γ hDelPush⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_drop_children_wp Γ hDecChild hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_dec_wp Γ hDropChildren hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_alloc_ctor_wp Γ hMalloc⟩, ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_tag_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_get_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_get_uint64_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_ctor_set_uint64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_sarray_elem_size_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_string_size_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_string_len_wp Γ⟩, trivial⟩

theorem lkMpzSegCert : SegCert (multiHeapSpecs ++ leanNatSpecs) lkMpzCert_fns lkMpzCertSpecs := by
  intro Γ hDeps hOwn
  obtain ⟨hMh, hLn⟩ := sat_append_split hDeps
  have hBi : Γ.Sat biSpecs := sat_biSpecs_of_leanNatSpecs hLn
  have hMalloc := has_c0_mheap_malloc hMh.right
  have hFree := has_c0_mheap_free hMh.right
  have hBiLen := has_bi_limb_len hBi
  have hFromU64 := has_ln_from_u64 hLn
  have hToU64 := has_ln_to_u64_sat hLn
  have hFromLimbs := has_ln_from_le_limbs hLn
  have hToLimbs := has_ln_to_le_limbs hLn
  have hLnAdd := has_ln_add hLn
  have hAllocU64 : Γ.Has "lk_alloc_mpz_u64" lkAllocMpzU64Spec := has_of_sat_mem hOwn (by mem_spec)
  have hToLn : Γ.Has "lk_nat_to_ln" lkNatToLnSpec := has_of_sat_mem hOwn (by mem_spec)
  have hLnToNat : Γ.Has "lk_ln_to_nat" lkLnToNatSpec := has_of_sat_mem hOwn (by mem_spec)
  simp only [TableImpl, lkMpzCert_fns, lkMpzCertSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_alloc_mpz_u64_wp Γ hMalloc hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_from_u64_wp Γ hAllocU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_to_u64_sat_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_to_ln_wp Γ hFromU64 hFromLimbs⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ln_to_nat_wp Γ hBiLen hToU64 hToLimbs hAllocU64 hMalloc hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_beq_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_nat_ble_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_succ_wp Γ hAllocU64 hToLn hLnAdd hLnToNat⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_add_wp Γ hToLn hLnAdd hLnToNat⟩, trivial⟩

theorem lkContainersSegCert :
    SegCert (multiHeapSpecs ++ lkLeanObjCertSpecs) lkContainersCert_fns lkContainersCertSpecs := by
  intro Γ hDeps hOwn
  obtain ⟨hMh, hObj⟩ := sat_append_split hDeps
  have hMalloc := has_c0_mheap_malloc hMh.right
  have hFree := has_c0_mheap_free hMh.right
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec := has_of_sat_mem hObj (by mem_spec)
  have hInc : Γ.Has "lk_inc" lkIncSpec := has_of_sat_mem hObj (by mem_spec)
  have hDecInl : Γ.Has "lk_dec_ref_inline" lkDecRefInlineSpec := has_of_sat_mem hObj (by mem_spec)
  have hDec : Γ.Has "lk_dec" lkDecSpec := has_of_sat_mem hObj (by mem_spec)
  have hAllocCtor : Γ.Has "lk_alloc_ctor" lkAllocCtorSpec := has_of_sat_mem hObj (by mem_spec)
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := has_of_sat_mem hObj (by mem_spec)
  have hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec := has_of_sat_mem hObj (by mem_spec)
  have hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec := has_of_sat_mem hObj (by mem_spec)
  have hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec := has_of_sat_mem hObj (by mem_spec)
  have hBorrow : Γ.Has "lean__borrow_ref_const" lkBorrowRefConstSpec :=
    has_of_sat_mem hOwn (by mem_spec)
  have hTake : Γ.Has "lean__take_ref_by_val" lkTakeRefByValSpec := has_of_sat_mem hOwn (by mem_spec)
  have hMake : Γ.Has "lean__make_shared_ref" lkMakeSharedRefSpec :=
    has_of_sat_mem hOwn (by mem_spec)
  have hHash : Γ.Has "lk_hash_u64" lkHashU64Spec := has_of_sat_mem hOwn (by mem_spec)
  have hPair : Γ.Has "lk_hash_pair" lkHashPairSpec := has_of_sat_mem hOwn (by mem_spec)
  have hSlot : Γ.Has "lk_rcache16_slot" lkRcache16SlotSpec := has_of_sat_mem hOwn (by mem_spec)
  simp only [TableImpl, lkContainersCert_fns, lkContainersCertSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lean__borrow_ref_const_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lean__take_ref_by_val_wp Γ hDecInl⟩,
    ⟨⟨rfl, rfl, rfl⟩, lean__make_shared_ref_wp Γ hInc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_objref_copy_roundtrip_wp Γ hInc hDecInl hBorrow hTake⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_objref_nrvo_make_wp Γ hDecInl hMake⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_scoped_objref_outlive_wp Γ hInc hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_buf8_init_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_buf8_push_wp Γ hMalloc hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_buf8_get_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_buf8_pop_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_buf8_destroy_wp Γ hFree⟩, ⟨⟨rfl, rfl, rfl⟩, lk_rb_empty_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_is_empty_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_rb_is_red_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_mk_node_wp Γ hAllocCtor hDec hSet hSetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_find_or_wp Γ hGet hGetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_contains_wp Γ hGet hGetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rb_find_wp Γ hGet hGetU64⟩, ⟨⟨rfl, rfl, rfl⟩, lk_hash_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hash_pair_wp Γ hHash⟩, ⟨⟨rfl, rfl, rfl⟩, lk_hmap_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hmap_destroy_wp Γ hFree⟩, ⟨⟨rfl, rfl, rfl⟩, lk_hmap_find_wp Γ hHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hmap_get_or_wp Γ hHash⟩, ⟨⟨rfl, rfl, rfl⟩, lk_hmap_erase_wp Γ hHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_pset_init_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_pset_destroy_wp Γ hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_pset_clear_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_pset_contains_wp Γ hPair⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rcache16_init_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, lk_rcache16_slot_wp Γ hHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rcache16_lookup_wp Γ hSlot⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rcache16_insert_wp Γ hSlot hInc hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rcache16_clear_wp Γ hDec⟩, trivial⟩

/-- Closed whole-module segment certificate for all `160` verified `LK-2a` runtime functions. -/
theorem lkRuntimeCert : SegCert [] lkRuntimeCertMod.fns lkRuntimeCertSpecs := by
  intro Γ _hDeps hOwn
  obtain ⟨hRest1, hCont⟩ := sat_append_split hOwn
  obtain ⟨hRest2, hMpz⟩ := sat_append_split hRest1
  obtain ⟨hMhLn, hObj⟩ := sat_append_split hRest2
  obtain ⟨hMh, hLn⟩ := sat_append_split hMhLn
  have hMhImpl := c0MultiHeapCert Γ (Env.Sat.nil Γ) hMh
  have hLnImpl := leanNatSegCert Γ (Env.Sat.nil Γ) hLn
  have hObjImpl := lkLeanObjSegCert Γ hMh hObj
  have hMpzImpl := lkMpzSegCert Γ hMhLn hMpz
  have hMhObj : Γ.Sat (multiHeapSpecs ++ lkLeanObjCertSpecs) :=
    Env.Sat.append hMh hObj
  have hContImpl := lkContainersSegCert Γ hMhObj hCont
  have hLenMh : c0MultiHeapMod.fns.length = multiHeapSpecs.length := by
    have h := congrArg List.length multiHeapSpecs_sigs
    simp only [List.length_map] at h; exact h.symm
  have hLenLn : leanNatMod.fns.length = leanNatSpecs.length := by
    have h := congrArg List.length leanNatSpecs_sigs
    simp only [List.length_map] at h; exact h.symm
  have h1 := tableImpl_append hLenMh hMhImpl hLnImpl
  have h2 := tableImpl_append (by simp only [List.length_append, hLenMh, hLenLn]) h1 hObjImpl
  have h3 := tableImpl_append (by simp only [List.length_append, hLenMh, hLenLn]; rfl) h2 hMpzImpl
  exact tableImpl_append (by simp only [List.length_append, hLenMh, hLenLn]; rfl) h3 hContImpl

theorem lkRuntimeCertEnv_sat : lkRuntimeCertEnv.Sat lkRuntimeCertSpecs :=
  Env.Sat.ofTable_self lkRuntimeCertSpecs_nodup

theorem lkRuntimeCertMod_allFns_wf : AllFns Fn.Wf lkRuntimeCertMod.fns := by
  have hObjWf : AllFns Fn.Wf lkLeanObjCert_fns := by
    simp only [AllFns, lkLeanObjCert_fns]
    exact ⟨lk_rt_init_wf, lk_rt_add_region_wf, lk_rt_reserve_del_stack_wf, lk_rt_destroy_wf,
      lk_box_wf, lk_unbox_wf, lk_is_scalar_wf, lk_obj_tag_wf,
      lk_is_persistent_wf, lk_is_exclusive_wf, lk_is_exclusive_obj_wf,
      lk_is_shared_wf, lk_is_mt_or_sticky_wf, lk_set_non_heap_header_wf,
      lk_inc_n_wf, lk_inc_wf, lk_dec_ref_inline_wf,
      lk_del_push_wf, lk_dec_child_wf, lk_drop_children_wf, lk_dec_wf,
      lk_alloc_ctor_wf, lk_ctor_set_tag_wf, lk_ctor_get_wf, lk_ctor_set_wf,
      lk_ctor_get_uint64_wf, lk_ctor_set_uint64_wf,
      lk_sarray_elem_size_wf, lk_string_size_wf, lk_string_len_wf, trivial⟩
  have hMpzWf : AllFns Fn.Wf lkMpzCert_fns := by
    simp only [AllFns, lkMpzCert_fns]
    exact ⟨lk_alloc_mpz_u64_wf, lk_nat_from_u64_wf, lk_nat_to_u64_sat_wf,
      lk_nat_to_ln_wf, lk_ln_to_nat_wf, lk_nat_beq_wf, lk_nat_ble_wf,
      lk_nat_succ_wf, lk_nat_add_wf, trivial⟩
  have hContWf : AllFns Fn.Wf lkContainersCert_fns := by
    simp only [AllFns, lkContainersCert_fns]
    exact ⟨lean__borrow_ref_const_wf, lean__take_ref_by_val_wf, lean__make_shared_ref_wf,
      lk_objref_copy_roundtrip_wf, lk_objref_nrvo_make_wf, lk_scoped_objref_outlive_wf,
      lk_buf8_init_wf, lk_buf8_push_wf, lk_buf8_get_wf, lk_buf8_pop_wf, lk_buf8_destroy_wf,
      lk_rb_empty_wf, lk_rb_is_empty_wf, lk_rb_is_red_wf, lk_rb_mk_node_wf,
      lk_rb_find_or_wf, lk_rb_contains_wf, lk_rb_find_wf,
      lk_hash_u64_wf, lk_hash_pair_wf, lk_hmap_init_wf, lk_hmap_destroy_wf,
      lk_hmap_find_wf, lk_hmap_get_or_wf, lk_hmap_erase_wf,
      lk_pset_init_wf, lk_pset_destroy_wf, lk_pset_clear_wf, lk_pset_contains_wf,
      lk_rcache16_init_wf, lk_rcache16_slot_wf, lk_rcache16_lookup_wf,
      lk_rcache16_insert_wf, lk_rcache16_clear_wf, trivial⟩
  exact allFns_append (allFns_append (allFns_append (allFns_append
    c0MultiHeapMod_allFns_wf leanNatMod_allFns_wf) hObjWf) hMpzWf) hContWf

theorem lkRuntimeCertMod_tableImpl :
    TableImpl lkRuntimeCertEnv lkRuntimeCertMod.fns lkRuntimeCertSpecs :=
  lkRuntimeCert lkRuntimeCertEnv (Env.Sat.nil lkRuntimeCertEnv) lkRuntimeCertEnv_sat

/-- Closed whole-module soundness proof for `lkRuntimeCertMod` (`160` acyclic fns). -/
theorem lkRuntimeCertMod_moduleOk : ModuleOk lkRuntimeCertEnv lkRuntimeCertMod :=
  ModuleOk.ofCanonicalTrie lkRuntimeCertMod_checkAcyclicTrie lkRuntimeCertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkRuntimeCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkRuntimeCert Γ (Env.Sat.nil Γ) hOwn)

theorem lkRuntimeCertMod_fn_sound {fn : Fn} (hfn : fn ∈ lkRuntimeCertMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lkRuntimeCertEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lkRuntimeCertEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclicTrie lkRuntimeCertMod_checkAcyclicTrie)
    lkRuntimeCertMod_tableImpl fn hfn xs m Q X hspec

end

/-! ## 2. Closed Public API Soundness Corollaries under `lkRuntimeCertEnv` -/

private theorem env_sat_all :
    lkRuntimeCertEnv.Sat multiHeapSpecs ∧
    lkRuntimeCertEnv.Sat leanNatSpecs ∧
    lkRuntimeCertEnv.Sat lkLeanObjCertSpecs ∧
    lkRuntimeCertEnv.Sat lkMpzCertSpecs ∧
    lkRuntimeCertEnv.Sat lkContainersCertSpecs := by
  obtain ⟨h1, hCont⟩ := sat_append_split lkRuntimeCertEnv_sat
  obtain ⟨h2, hMpz⟩ := sat_append_split h1
  obtain ⟨h3, hObj⟩ := sat_append_split h2
  obtain ⟨hMh, hLn⟩ := sat_append_split h3
  exact ⟨hMh, hLn, hObj, hMpz, hCont⟩

private theorem env_has_obj {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkLeanObjCertSpecs) : lkRuntimeCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.2.1 h

private theorem env_has_mpz {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkMpzCertSpecs) : lkRuntimeCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.2.2.1 h

private theorem env_has_cont {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkContainersCertSpecs) : lkRuntimeCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.2.2.2 h

local macro "mem_spec" : tactic =>
  `(tactic| (dsimp only [lkLeanObjCertSpecs, lkMpzCertSpecs, lkContainersCertSpecs]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

public section

theorem lk_rt_init_sound :
    ∀ xs m Q X, lkRtInitSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_rt_init.body xs m Q X :=
  lk_rt_init_wp lkRuntimeCertEnv (has_c0_mheap_init env_sat_all.1.right)
theorem lk_rt_reserve_del_stack_sound :
    ∀ xs m Q X, lkRtReserveDelStackSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_rt_reserve_del_stack.body xs m Q X :=
  lk_rt_reserve_del_stack_wp lkRuntimeCertEnv (has_c0_mheap_realloc env_sat_all.1.right)
theorem lk_ctor_set_tag_sound :
    ∀ xs m Q X, lkCtorSetTagSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_ctor_set_tag.body xs m Q X :=
  lk_ctor_set_tag_wp lkRuntimeCertEnv
theorem lk_set_non_heap_header_sound :
    ∀ xs m Q X, lkSetNonHeapHeaderSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_set_non_heap_header.body xs m Q X :=
  lk_set_non_heap_header_wp lkRuntimeCertEnv
theorem lk_is_persistent_sound :
    ∀ xs m Q X, lkIsPersistentSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_is_persistent.body xs m Q X :=
  lk_is_persistent_wp lkRuntimeCertEnv
theorem lk_is_exclusive_sound :
    ∀ xs m Q X, lkIsExclusiveSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_is_exclusive.body xs m Q X :=
  lk_is_exclusive_wp lkRuntimeCertEnv
theorem lk_is_exclusive_obj_sound :
    ∀ xs m Q X, lkIsExclusiveObjSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_is_exclusive_obj.body xs m Q X :=
  lk_is_exclusive_obj_wp lkRuntimeCertEnv
theorem lk_is_shared_sound :
    ∀ xs m Q X, lkIsSharedSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_is_shared.body xs m Q X :=
  lk_is_shared_wp lkRuntimeCertEnv
theorem lk_is_mt_or_sticky_sound :
    ∀ xs m Q X, lkIsMtOrStickySpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_is_mt_or_sticky.body xs m Q X :=
  lk_is_mt_or_sticky_wp lkRuntimeCertEnv
theorem lk_inc_n_sound :
    ∀ xs m Q X, lkIncNSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_inc_n.body xs m Q X :=
  lk_inc_n_wp lkRuntimeCertEnv
theorem lk_inc_sound :
    ∀ xs m Q X, lkIncSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_inc.body xs m Q X :=
  lk_inc_wp lkRuntimeCertEnv (env_has_obj (by mem_spec))
theorem lk_dec_ref_inline_sound :
    ∀ xs m Q X, lkDecRefInlineSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_dec_ref_inline.body xs m Q X :=
  lk_dec_ref_inline_wp lkRuntimeCertEnv
theorem lk_dec_sound :
    ∀ xs m Q X, lkDecSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_dec.body xs m Q X :=
  lk_dec_wp lkRuntimeCertEnv (env_has_obj (by mem_spec)) (has_c0_mheap_free env_sat_all.1.right)
theorem lk_inc_n_twoZone_sound (rt p n : BitVec 64)
    (H_heap : LkHeapMap) (H_persist : LkPersistMap) (F : Mem 64 → Prop)
    (m : Mem 64) (Q : Post []) (X : XPost)
    (hvalid : p = 0#64 ∨ isTaggedScalar p = true ∨ n = 0#64 ∨
      (∃ po, H_persist p = some po) ∨ (∃ eo, H_heap p = some eo))
    (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneInv rt (H_heap.incAtN p n.toNat) H_persist ⋆ F) m' → Q () m') :
    Func.wp lkRuntimeCertEnv lk_inc_n.body (p, n, ()) m Q X :=
  lk_inc_n_twoZone_wp lkRuntimeCertEnv rt p n H_heap H_persist F m Q X hvalid hm hQ
theorem lk_alloc_ctor_sound :
    ∀ xs m Q X, lkAllocCtorSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_alloc_ctor.body xs m Q X :=
  lk_alloc_ctor_wp lkRuntimeCertEnv (has_c0_mheap_malloc env_sat_all.1.right)

theorem lk_nat_from_u64_sound :
    ∀ xs m Q X, lkNatFromU64Spec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_nat_from_u64.body xs m Q X :=
  lk_nat_from_u64_wp lkRuntimeCertEnv (env_has_mpz (by mem_spec))
theorem lk_nat_to_u64_sat_sound :
    ∀ xs m Q X, lkNatToU64SatSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_nat_to_u64_sat.body xs m Q X :=
  lk_nat_to_u64_sat_wp lkRuntimeCertEnv
theorem lk_nat_to_ln_sound :
    ∀ xs m Q X, lkNatToLnSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_nat_to_ln.body xs m Q X :=
  lk_nat_to_ln_wp lkRuntimeCertEnv
    (has_ln_from_u64 env_sat_all.2.1) (has_ln_from_le_limbs env_sat_all.2.1)
theorem lk_ln_to_nat_sound :
    ∀ xs m Q X, lkLnToNatSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_ln_to_nat.body xs m Q X :=
  lk_ln_to_nat_wp lkRuntimeCertEnv
    (has_bi_limb_len (sat_biSpecs_of_leanNatSpecs env_sat_all.2.1))
    (has_ln_to_u64_sat env_sat_all.2.1) (has_ln_to_le_limbs env_sat_all.2.1)
    (env_has_mpz (by mem_spec)) (has_c0_mheap_malloc env_sat_all.1.right)
    (has_c0_mheap_free env_sat_all.1.right)
theorem lk_nat_beq_sound :
    ∀ xs m Q X, lkNatBeqSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_nat_beq.body xs m Q X :=
  lk_nat_beq_wp lkRuntimeCertEnv
theorem lk_nat_ble_sound :
    ∀ xs m Q X, lkNatBleSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_nat_ble.body xs m Q X :=
  lk_nat_ble_wp lkRuntimeCertEnv
theorem lk_nat_succ_sound :
    ∀ xs m Q X, lkNatSuccSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_nat_succ.body xs m Q X :=
  lk_nat_succ_wp lkRuntimeCertEnv (env_has_mpz (by mem_spec)) (env_has_mpz (by mem_spec))
    (has_ln_add env_sat_all.2.1) (env_has_mpz (by mem_spec))
theorem lk_nat_add_sound :
    ∀ xs m Q X, lkNatAddSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_nat_add.body xs m Q X :=
  lk_nat_add_wp lkRuntimeCertEnv (env_has_mpz (by mem_spec)) (has_ln_add env_sat_all.2.1)
    (env_has_mpz (by mem_spec))

theorem lk_objref_copy_roundtrip_sound :
    ∀ xs m Q X, lkObjrefCopyRoundtripSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_objref_copy_roundtrip.body xs m Q X :=
  lk_objref_copy_roundtrip_wp lkRuntimeCertEnv (env_has_obj (by mem_spec))
    (env_has_obj (by mem_spec)) (env_has_cont (by mem_spec)) (env_has_cont (by mem_spec))
theorem lk_objref_nrvo_make_sound :
    ∀ xs m Q X, lkObjrefNrvoMakeSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_objref_nrvo_make.body xs m Q X :=
  lk_objref_nrvo_make_wp lkRuntimeCertEnv (env_has_obj (by mem_spec)) (env_has_cont (by mem_spec))
theorem lk_scoped_objref_outlive_sound :
    ∀ xs m Q X, lkScopedObjrefOutliveSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_scoped_objref_outlive.body xs m Q X :=
  lk_scoped_objref_outlive_wp lkRuntimeCertEnv (env_has_obj (by mem_spec))
    (env_has_obj (by mem_spec))
theorem lk_buf8_init_sound :
    ∀ xs m Q X, lkBuf8InitSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_buf8_init.body xs m Q X :=
  lk_buf8_init_wp lkRuntimeCertEnv
theorem lk_buf8_push_sound :
    ∀ xs m Q X, lkBuf8PushSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_buf8_push.body xs m Q X :=
  lk_buf8_push_wp lkRuntimeCertEnv (has_c0_mheap_malloc env_sat_all.1.right)
    (has_c0_mheap_free env_sat_all.1.right)
theorem lk_buf8_destroy_sound :
    ∀ xs m Q X, lkBuf8DestroySpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_buf8_destroy.body xs m Q X :=
  lk_buf8_destroy_wp lkRuntimeCertEnv (has_c0_mheap_free env_sat_all.1.right)
theorem lk_rb_empty_sound :
    ∀ xs m Q X, lkRbEmptySpec xs m Q X → Func.wp lkRuntimeCertEnv lk_rb_empty.body xs m Q X :=
  lk_rb_empty_wp lkRuntimeCertEnv
theorem lk_rb_is_empty_sound :
    ∀ xs m Q X, lkRbIsEmptySpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_rb_is_empty.body xs m Q X :=
  lk_rb_is_empty_wp lkRuntimeCertEnv
theorem lk_rb_mk_node_sound :
    ∀ xs m Q X, lkRbMkNodeSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_rb_mk_node.body xs m Q X :=
  lk_rb_mk_node_wp lkRuntimeCertEnv (env_has_obj (by mem_spec)) (env_has_obj (by mem_spec))
    (env_has_obj (by mem_spec)) (env_has_obj (by mem_spec))
theorem lk_rb_find_or_sound :
    ∀ xs m Q X, lkRbFindOrSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_rb_find_or.body xs m Q X :=
  lk_rb_find_or_wp lkRuntimeCertEnv (env_has_obj (by mem_spec)) (env_has_obj (by mem_spec))
theorem lk_rb_contains_sound :
    ∀ xs m Q X, lkRbContainsSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_rb_contains.body xs m Q X :=
  lk_rb_contains_wp lkRuntimeCertEnv (env_has_obj (by mem_spec)) (env_has_obj (by mem_spec))
theorem lk_rb_find_sound :
    ∀ xs m Q X, lkRbFindSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_rb_find.body xs m Q X :=
  lk_rb_find_wp lkRuntimeCertEnv (env_has_obj (by mem_spec)) (env_has_obj (by mem_spec))
theorem lk_rcache16_init_sound :
    ∀ xs m Q X, lkRcache16InitSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_rcache16_init.body xs m Q X :=
  lk_rcache16_init_wp lkRuntimeCertEnv
theorem lk_rcache16_lookup_sound :
    ∀ xs m Q X, lkRcache16LookupSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_rcache16_lookup.body xs m Q X :=
  lk_rcache16_lookup_wp lkRuntimeCertEnv (env_has_cont (by mem_spec))
theorem lk_hash_pair_sound :
    ∀ xs m Q X, lkHashPairSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_hash_pair.body xs m Q X :=
  lk_hash_pair_wp lkRuntimeCertEnv (env_has_cont (by mem_spec))
theorem lk_hmap_find_sound :
    ∀ xs m Q X, lkHmapFindSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_hmap_find.body xs m Q X :=
  lk_hmap_find_wp lkRuntimeCertEnv (env_has_cont (by mem_spec))
theorem lk_hmap_get_or_sound :
    ∀ xs m Q X, lkHmapGetOrSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_hmap_get_or.body xs m Q X :=
  lk_hmap_get_or_wp lkRuntimeCertEnv (env_has_cont (by mem_spec))
theorem lk_hmap_erase_sound :
    ∀ xs m Q X, lkHmapEraseSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_hmap_erase.body xs m Q X :=
  lk_hmap_erase_wp lkRuntimeCertEnv (env_has_cont (by mem_spec))
theorem lk_pset_clear_sound :
    ∀ xs m Q X, lkPsetClearSpec xs m Q X → Func.wp lkRuntimeCertEnv lk_pset_clear.body xs m Q X :=
  lk_pset_clear_wp lkRuntimeCertEnv
theorem lk_pset_contains_sound :
    ∀ xs m Q X, lkPsetContainsSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_pset_contains.body xs m Q X :=
  lk_pset_contains_wp lkRuntimeCertEnv (env_has_cont (by mem_spec))
theorem lk_rcache16_insert_sound :
    ∀ xs m Q X, lkRcache16InsertSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_rcache16_insert.body xs m Q X :=
  lk_rcache16_insert_wp lkRuntimeCertEnv (env_has_cont (by mem_spec)) (env_has_obj (by mem_spec))
    (env_has_obj (by mem_spec))
theorem lk_rcache16_clear_sound :
    ∀ xs m Q X, lkRcache16ClearSpec xs m Q X →
      Func.wp lkRuntimeCertEnv lk_rcache16_clear.body xs m Q X :=
  lk_rcache16_clear_wp lkRuntimeCertEnv (env_has_obj (by mem_spec))

/-! ## 3. Concrete `Mem 64` Non-Vacuity Witnesses (`XPost := False`, `<= std3`) -/

/-- Non-vacuity witness (`XPost := False`, `<= std3`):
Starting from a concrete `16`-byte `Mem 64` slab holding a persistent object header (`0x1000#64`)
and an exclusive ST object header (`0x1008#64`):
1. `lk_set_non_heap_header(0x1000, 8, 7, 0)` writes `m_rc = 0` (`lk_is_persistent = 1`),
2. `lk_inc(0x1000)` is an exact no-op on persistent `m_rc = 0`,
3. `lk_inc_n(0x1008, 0x7FFFFFFF)` overflows ST `m_rc = 1` and freezes at `LK_RC_STUCK_ST =
   0x80010000u` (`lk_is_mt_or_sticky = 1`, `lk_is_persistent = 0`, never wrapping to `0`!),
4. `lk_objref_copy_roundtrip(0x1000)` restores the exact persistent header with `0` RC drift. -/
theorem nv_lk_rc_bands_and_persist_noop :
    let pPers : BitVec 64 := 0x1000#64
    let pSt : BitVec 64 := 0x1008#64
    let hSt0 : LeanObjHdr := { rc := 1#32, csSz := 16#16, other := 0#8, tag := 5#8 }
    let m0 : Mem 64 := (Int.toBytes 8 (0 : Int) ++ Int.toBytes 8 hSt0.toWord.toInt).At pPers
    Func.wp lkRuntimeCertEnv lk_set_non_heap_header.body (pPers, 8#32, 7#32, 0#32, ()) m0
      (fun () m1 =>
        Func.wp lkRuntimeCertEnv lk_inc.body (pPers, ()) m1
          (fun () m2 =>
            Func.wp lkRuntimeCertEnv lk_is_persistent.body (pPers, ()) m2
              (fun (ip, ()) m3 =>
                ip = 1#32 ∧
                Func.wp lkRuntimeCertEnv lk_inc_n.body (pSt, 0x7FFFFFFF#64, ()) m3
                  (fun () m4 =>
                    Func.wp lkRuntimeCertEnv lk_is_mt_or_sticky.body (pSt, ()) m4
                      (fun (st, ()) m5 =>
                        st = 1#32 ∧
                        Func.wp lkRuntimeCertEnv lk_is_persistent.body (pSt, ()) m5
                          (fun (stP, ()) m6 =>
                            stP = 0#32 ∧
                            Func.wp lkRuntimeCertEnv lk_objref_copy_roundtrip.body (pPers, ()) m6
                              (fun (ret, ()) m7 =>
                                ret = pPers ∧
                                (LeanObjHdr.bytesRep.atPtr pPers (lkMkPersistHdr 8 7 0) ⋆
                                 LeanObjHdr.bytesRep.atPtr pSt { hSt0 with rc := lkRcStuckSt }) m7)
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only
  let pPers : BitVec 64 := 0x1000#64
  let pSt : BitVec 64 := 0x1008#64
  let hSt0 : LeanObjHdr := { rc := 1#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  let hPers : LeanObjHdr := lkMkPersistHdr 8 7 0
  let hStuck : LeanObjHdr := { hSt0 with rc := lkRcStuckSt }
  let m0 : Mem 64 := (Int.toBytes 8 (0 : Int) ++ Int.toBytes 8 hSt0.toWord.toInt).At pPers
  have hm0 : (cell64 pPers 0#64 ⋆ LeanObjHdr.bytesRep.atPtr pSt hSt0) m0 := by
    have h1 : Eq ((Int.toBytes 8 (0 : Int) ++ Int.toBytes 8 hSt0.toWord.toInt).At pPers) m0 := rfl
    rw [eq_append_At pPers _ _ (by simp [Int.toBytes_length]), Int.toBytes_length] at h1
    exact h1
  have hPersN : ¬ (pPers = 0#64 ∨ isTaggedScalar pPers = true) := by decide
  have hStN : ¬ (pSt = 0#64 ∨ isTaggedScalar pSt = true ∨ (0x7FFFFFFF#64 : BitVec 64) = 0#64) := by
    decide
  have hStN2 : ¬ (pSt = 0#64 ∨ isTaggedScalar pSt = true) := by decide
  apply lk_set_non_heap_header_sound
  refine ⟨0#64, LeanObjHdr.bytesRep.atPtr pSt hSt0, hm0, fun m1 hm1 => ?_⟩
  apply lk_inc_sound; dsimp only [lkIncSpec]; rw [ite_eq_right hPersN]
  refine ⟨hPers, LeanObjHdr.bytesRep.atPtr pSt hSt0, hm1, fun m2 hm2 => ?_⟩
  rw [lkIncRcN_persistent_noop hPers 1 rfl] at hm2
  apply lk_is_persistent_sound; dsimp only [lkIsPersistentSpec]; rw [ite_eq_right hPersN]
  refine ⟨hPers, LeanObjHdr.bytesRep.atPtr pSt hSt0, hm2, ?_⟩
  rw [ite_eq_left (by decide : lkRcIsPersistent hPers.rc = true)]; refine ⟨rfl, ?_⟩
  apply lk_inc_n_sound; dsimp only [lkIncNSpec]; rw [ite_eq_right hStN]
  refine ⟨hSt0, LeanObjHdr.bytesRep.atPtr pPers hPers,
    sep_cast hm2 (by dsimp only [pPers, pSt]; ac_rfl), fun m4 hm4 => ?_⟩
  rw [show lkIncRcN hSt0 (0x7FFFFFFF#64 : BitVec 64).toNat = hStuck by decide] at hm4
  apply lk_is_mt_or_sticky_sound; dsimp only [lkIsMtOrStickySpec]; rw [ite_eq_right hStN2]
  refine ⟨hStuck, LeanObjHdr.bytesRep.atPtr pPers hPers, hm4, ?_⟩
  rw [ite_eq_left (by decide : lkRcIsMtOrSticky hStuck.rc = true)]; refine ⟨rfl, ?_⟩
  apply lk_is_persistent_sound; dsimp only [lkIsPersistentSpec]; rw [ite_eq_right hStN2]
  refine ⟨hStuck, LeanObjHdr.bytesRep.atPtr pPers hPers, hm4, ?_⟩
  rw [ite_eq_right (by decide : lkRcIsPersistent hStuck.rc ≠ true)]; refine ⟨rfl, ?_⟩
  apply lk_objref_copy_roundtrip_sound; dsimp only [lkObjrefCopyRoundtripSpec]
  rw [ite_eq_right hPersN]
  refine ⟨hPers, LeanObjHdr.bytesRep.atPtr pSt hStuck, Or.inl rfl,
    sep_cast hm4 (by dsimp only [pPers, pSt]; ac_rfl), fun m7 hm7 => ⟨rfl, hm7⟩⟩

/-- Non-vacuity witness (`XPost := False`, `<= std3`):
Verifies the exact upstream `LK_MAX_SMALL_NAT = 2^63 - 1` inline scalar threshold (`lk_nat_from_u64`
returns `lkBox 0x7FFFFFFFFFFFFFFF` without allocating, `lk_nat_to_u64_sat` recovers it verbatim)
and `lk_rb_empty` / `lk_rb_is_empty` on empty `Mem 64`. -/
theorem nv_lk_mpz_boundary_and_rb_empty :
    Func.wp lkRuntimeCertEnv lk_nat_from_u64.body (0x1000#64, lkMaxSmallNatBv, ()) ∅
      (fun (o, ()) m1 => o = lkBox lkMaxSmallNatBv ∧
        Func.wp lkRuntimeCertEnv lk_nat_to_u64_sat.body (o, ()) m1
          (fun (u, ()) m2 => u = lkMaxSmallNatBv ∧
            Func.wp lkRuntimeCertEnv lk_rb_empty.body () m2
              (fun (t, ()) m3 => t = 1#64 ∧
                Func.wp lkRuntimeCertEnv lk_rb_is_empty.body (t, ()) m3
                  (fun (e, ()) _ => e = 1#32) (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  apply lk_nat_from_u64_sound; dsimp only [lkNatFromU64Spec]
  rw [ite_eq_left (by decide : lkMaxSmallNatBv.toNat ≤ lkMaxSmallNat)]; refine ⟨rfl, ?_⟩
  apply lk_nat_to_u64_sat_sound; dsimp only [lkNatToU64SatSpec]
  rw [ite_eq_left (by decide : isTaggedScalar (lkBox lkMaxSmallNatBv) = true),
    show lkUnbox (lkBox lkMaxSmallNatBv) = lkMaxSmallNatBv by decide]; refine ⟨rfl, ?_⟩
  apply lk_rb_empty_sound; dsimp only [lkRbEmptySpec]; refine ⟨rfl, ?_⟩
  apply lk_rb_is_empty_sound; dsimp only [lkRbIsEmptySpec]; simp only [true_or, ↓reduceIte]

/-- Non-vacuity witness (`XPost := False`, `<= std3`, closes `P0-2`):
Starting from a concrete `8`-byte `Mem 64` holding an active MT object header (`m_rc = -1 =
0xFFFFFFFF` in `[0xA0000001, 0xFFFFFFFF]`):
1. `lk_inc(0x2000)` transitions `0xFFFFFFFF -> 0xFFFFFFFE` (`-2`, active MT increment),
2. `lk_is_mt_or_sticky` returns `1` while `lk_is_persistent` returns `0`,
3. `lk_dec_ref_inline(0x2000)` transitions `0xFFFFFFFE -> 0xFFFFFFFF` (`-1`, exact MT roundtrip). -/
theorem nv_lk_mt_active_rc_roundtrip :
    let pMt : BitVec 64 := 0x2000#64
    let hMt0 : LeanObjHdr := { rc := 0xFFFFFFFF#32, csSz := 16#16, other := 0#8, tag := 5#8 }
    let m0 : Mem 64 := (Int.toBytes 8 hMt0.toWord.toInt).At pMt
    Func.wp lkRuntimeCertEnv lk_inc.body (pMt, ()) m0
      (fun () m1 =>
        Func.wp lkRuntimeCertEnv lk_is_mt_or_sticky.body (pMt, ()) m1
          (fun (mt, ()) m2 =>
            mt = 1#32 ∧
            Func.wp lkRuntimeCertEnv lk_is_persistent.body (pMt, ()) m2
              (fun (ip, ()) m3 =>
                ip = 0#32 ∧
                Func.wp lkRuntimeCertEnv lk_dec_ref_inline.body (pMt, ()) m3
                  (fun () m4 => LeanObjHdr.bytesRep.atPtr pMt hMt0 m4)
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only
  let pMt : BitVec 64 := 0x2000#64
  let hMt0 : LeanObjHdr := { rc := 0xFFFFFFFF#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  let hMt1 : LeanObjHdr := { rc := 0xFFFFFFFE#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  let m0 : Mem 64 := (Int.toBytes 8 hMt0.toWord.toInt).At pMt
  have hm0 : (LeanObjHdr.bytesRep.atPtr pMt hMt0 ⋆ emp) m0 := by rw [sep_emp]; exact rfl
  have hNs : ¬ (pMt = 0#64 ∨ isTaggedScalar pMt = true) := by decide
  apply lk_inc_sound; dsimp only [lkIncSpec]; rw [ite_eq_right hNs]
  refine ⟨hMt0, emp, hm0, fun m1 hm1 => ?_⟩
  rw [show lkIncRcN hMt0 1 = hMt1 by decide] at hm1
  apply lk_is_mt_or_sticky_sound; dsimp only [lkIsMtOrStickySpec]; rw [ite_eq_right hNs]
  refine ⟨hMt1, emp, hm1, ?_⟩
  rw [ite_eq_left (by decide : lkRcIsMtOrSticky hMt1.rc = true)]; refine ⟨rfl, ?_⟩
  apply lk_is_persistent_sound; dsimp only [lkIsPersistentSpec]; rw [ite_eq_right hNs]
  refine ⟨hMt1, emp, hm1, ?_⟩
  rw [ite_eq_right (by decide : lkRcIsPersistent hMt1.rc ≠ true)]; refine ⟨rfl, ?_⟩
  apply lk_dec_ref_inline_sound; dsimp only [lkDecRefInlineSpec]; rw [ite_eq_right hNs]
  refine ⟨hMt1, emp, by decide, hm1, fun m4 hm4 => ?_⟩
  rw [show lkDecRc1 hMt1 = hMt0 by decide, sep_emp] at hm4; exact hm4

end

/-! ## 4. Shared Arch-Free Native `QbeUnit`s Derived From `lkRuntimeCertMod_moduleOk` (`P1-9`) -/

public section

/-- Environment extending `lkRuntimeCertEnv` with a single native entry driver `name`. -/
@[expose] def lkDriverEnv (name : Sym) (as rs : List Ty) (drvSpec : Spec as rs) : Env :=
  Env.override [name] (Env.ofTable [⟨name, as, rs, drvSpec, false⟩]) lkRuntimeCertEnv

lk_c0! lk2aNatDrv "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_hash_map.h\"

extern void lk_rt_init(LkRuntime *rt);
extern void lk_set_non_heap_header(u64 o, u32 sz, u32 tag, u32 other);
extern u32 lk_is_persistent(u64 o); extern u32 lk_is_exclusive(u64 o);
extern u32 lk_is_exclusive_obj(u64 o); extern u32 lk_is_shared(u64 o);
extern u32 lk_is_mt_or_sticky(u64 o); extern u32 lk_sarray_elem_size(u64 o);
extern void lk_inc_n(u64 o, u64 n); extern void lk_inc(u64 o);
extern void lk_dec_ref_inline(u64 o);
extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 ln_to_u64_sat(BiPool *pool, u64 a); extern u64 lk_box(u64 n);
extern u64 lk_nat_to_u64_sat(u64 o); extern u64 lk_nat_to_ln(BiPool *pool, u64 o);
extern u64 lk_nat_beq(BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_ble(BiPool *pool, u64 a, u64 b);
extern u64 lk_rb_empty(void); extern u32 lk_rb_is_empty(u64 t);
extern u64 lk_rcache16_slot(u64 key); extern void lk_rcache16_init(LkReplaceCache16 *c);
extern u64 lk_rcache16_lookup(LkReplaceCache16 *c, u64 key);

u64 lk2a_rc_bands_native(u64 arena) {
  LkRuntime *rt = (LkRuntime *)arena;
  u64 obj = arena + 1632ULL + (arena & 1ULL);
  u64 pers = arena + 1648ULL + (arena & 1ULL);
  u64 sa = arena + 1664ULL + (arena & 1ULL);
  u64 mt = arena + 1680ULL + (arena & 1ULL);
  lk_rt_init(rt);
  *(u64 *)obj = 1ULL | (16ULL << 32ULL) | (5ULL << 56ULL);
  lk_set_non_heap_header(pers, 8u, 7u, 0u);
  *(u64 *)sa = 1ULL | (24ULL << 32ULL) | (132ULL << 48ULL) | (248ULL << 56ULL);
  *(u64 *)mt = 0xFFFFFFFFULL | (16ULL << 32ULL) | (5ULL << 56ULL);
  u64 e0 = (u64)lk_is_exclusive(obj); lk_inc(obj);
  u64 sh1 = (u64)lk_is_shared(obj); u64 e1 = (u64)lk_is_exclusive(obj);
  lk_dec_ref_inline(obj); u64 e2 = (u64)lk_is_exclusive(obj);
  lk_inc_n(obj, 0x7FFFFFFFULL);
  u64 st1 = (u64)lk_is_mt_or_sticky(obj); u64 p1 = (u64)lk_is_persistent(obj);
  lk_inc(obj); lk_dec_ref_inline(obj); u64 st2 = (u64)lk_is_mt_or_sticky(obj);
  u64 p0 = (u64)lk_is_persistent(pers); lk_inc(pers); lk_dec_ref_inline(pers);
  u64 p2 = (u64)lk_is_persistent(pers);
  u64 sc = (42ULL << 1ULL) | 1ULL;
  u64 exSc = (u64)lk_is_exclusive(sc); u64 exObjSc = (u64)lk_is_exclusive_obj(sc);
  u64 esz = (u64)lk_sarray_elem_size(sa);
  lk_inc(mt); u64 mt1 = (u64)(((*(u64 *)mt) & 0xFFFFFFFFULL) == 0xFFFFFFFEULL);
  lk_dec_ref_inline(mt); u64 mt2 = (u64)(((*(u64 *)mt) & 0xFFFFFFFFULL) == 0xFFFFFFFFULL);
  return e0 | (sh1 << 1ULL) | (e1 << 2ULL) | (e2 << 3ULL) |
         (st1 << 4ULL) | (p1 << 5ULL) | (st2 << 6ULL) | (p0 << 7ULL) |
         (p2 << 8ULL) | (exSc << 9ULL) | (exObjSc << 10ULL) | (esz << 12ULL) |
         (mt1 << 16ULL) | (mt2 << 17ULL);
}

u64 lk2a_bridge_cont_native(u64 arena) {
  BiPool *pool = (BiPool *)arena;
  u64 *buf = (u64 *)(arena + 40ULL);
  if (bi_pool_init(pool, buf, 16ULL, 6ULL) != 1ULL) { return 0ULL; }
  u64 o = lk_box(0x7FFFFFFFFFFFFFFFULL);
  if (lk_nat_to_u64_sat(o) != 0x7FFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 h = lk_nat_to_ln(pool, o);
  if (ln_to_u64_sat(pool, h) != 0x7FFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 mp = arena + 176ULL + (arena & 1ULL);
  u64 *limbs = (u64 *)(arena + 208ULL);
  *(u64 *)mp = 1ULL | (24ULL << 32ULL) | (250ULL << 56ULL);
  ((LkMpz *)mp)->mp_alloc = 1;
  ((LkMpz *)mp)->mp_size = 1;
  ((LkMpz *)mp)->mp_d = limbs;
  limbs[0] = 0x8000000000000000ULL;
  if (lk_nat_beq(pool, mp, mp) != 1ULL) { return 0ULL; }
  if (lk_nat_ble(pool, o, mp) != 1ULL) { return 0ULL; }
  if (lk_nat_ble(pool, mp, o) != 0ULL) { return 0ULL; }
  if (lk_nat_to_u64_sat(mp) != 0x8000000000000000ULL) { return 0ULL; }
  u64 h2 = lk_nat_to_ln(pool, mp);
  if (ln_to_u64_sat(pool, h2) != 0x8000000000000000ULL) { return 0ULL; }
  u64 t = lk_rb_empty();
  u64 emp = (u64)lk_rb_is_empty(t);
  LkReplaceCache16 *rc = (LkReplaceCache16 *)(arena + 256ULL);
  lk_rcache16_init(rc);
  u64 miss = lk_rcache16_lookup(rc, 42ULL);
  u64 s = lk_rcache16_slot(42ULL);
  rc->keys[s] = 42ULL;
  rc->vals[s] = 99ULL;
  u64 hit = lk_rcache16_lookup(rc, 42ULL);
  if (miss != 0ULL) { return 0ULL; }
  return (emp << 8ULL) | hit;
}
"

/-- `12`-fn certified runtime subset for the native RC-bands driver. -/
@[expose] def lk2aRcSubFns : List Fn :=
  [ c0_mheap_init, lk_rt_init, lk_set_non_heap_header, lk_is_persistent, lk_is_exclusive
  , lk_is_exclusive_obj, lk_is_shared, lk_is_mt_or_sticky, lk_inc_n, lk_inc
  , lk_dec_ref_inline, lk_sarray_elem_size ]
/-- `13`-fn closed native module for all 5 RC bands (incl. active MT) & `LkSArray` mask. -/
@[expose] def lk2aRcNativeMod : LeanQbe.T.Module :=
  { fns := lk2aRcSubFns ++ [lk2a_rc_bands_native], externs := [], exits := [] }
/-- `19`-fn certified runtime subset for the native `LkMpz` bridge & containers driver. -/
@[expose] def lk2aBridgeSubFns : List Fn :=
  [ LeanQbe.T.LeanLCNF.bn_trim, LeanQbe.T.LeanLCNF.bn_copy, bi_pool_init, bi_from_mag1
  , bi_pack_limbs, ln_from_u64, ln_to_u64_sat, ln_from_le_limbs, lk_box, lk_nat_to_u64_sat
  , lk_nat_to_ln, lk_nat_beq, lk_nat_ble, lk_rb_empty, lk_rb_is_empty
  , lk_hash_u64, lk_rcache16_slot, lk_rcache16_init, lk_rcache16_lookup ]
/-- `20`-fn closed native module for `2^63-1`/`2^63` `LkMpz` bridge, aliasing `beq`/`ble`,
`RbMap`, & `LkReplaceCache16`. -/
@[expose] def lk2aBridgeNativeMod : LeanQbe.T.Module :=
  { fns := lk2aBridgeSubFns ++ [lk2a_bridge_cont_native], externs := [], exits := [] }
/-- Expected bitmask from `lk2a_rc_bands_native` (bits `0..15` = `0x45DB`, bits `16..17` = MT). -/
@[expose] def lk2aRcExpected : BitVec 64 := 0x345DB#64
/-- Expected bitmask from `lk2a_bridge_cont_native` (`(1 << 8) | 99 = 0x163`). -/
@[expose] def lk2aBridgeExpected : BitVec 64 := 0x163#64
@[expose] def rcDrvSpec : Spec [i64] [i64] := fun (arena, ()) m Q _ =>
  ∃ R : Mem 64 → Prop,
    arena.toNat + 2080 < 2 ^ 64 ∧ (region arena 2080 ⋆ R) m ∧ ∀ m', Q (lk2aRcExpected, ()) m'
@[expose] def bridgeDrvSpec : Spec [i64] [i64] := fun (arena, ()) m Q _ =>
  ∃ R : Mem 64 → Prop,
    arena.toNat + 512 < 2 ^ 64 ∧ (region arena 512 ⋆ R) m ∧ ∀ m', Q (lk2aBridgeExpected, ()) m'
abbrev lk2aRcNativeEnv : Env := lkDriverEnv "lk2a_rc_bands_native" [i64] [i64] rcDrvSpec
abbrev lk2aBridgeNativeEnv : Env := lkDriverEnv "lk2a_bridge_cont_native" [i64] [i64] bridgeDrvSpec

end

#guard lk2aRcNativeMod.fns.length == 13
#guard lk2aRcNativeMod.checkAcyclic == true
#guard lk2aBridgeNativeMod.fns.length == 20
#guard lk2aBridgeNativeMod.checkAcyclic == true

private theorem moduleOk_of_lkRuntimeCert_subset_drv {subFns : List Fn} {drv : Fn}
    {drvSpec : Spec drv.as drv.rs}
    (hcheck : ({ fns := subFns ++ [drv], externs := [], exits := [] } :
      LeanQbe.T.Module).checkAcyclic = true)
    (hsub : ∀ f ∈ subFns, f ∈ lkRuntimeCertMod.fns)
    (hdrvFresh : drv.name ∉ lkRuntimeCertMod.fns.map Fn.name)
    (hdrvWf : drv.Wf)
    (hdrvWp : ∀ xs m Q X, drvSpec xs m Q X →
      Func.wp (lkDriverEnv drv.name drv.as drv.rs drvSpec) drv.body xs m Q X) :
    ModuleOk (lkDriverEnv drv.name drv.as drv.rs drvSpec)
      { fns := subFns ++ [drv], externs := [], exits := [] } := by
  refine Module.moduleOk_of_checkAcyclic hcheck ?_ ?_
  · intro fn hfn
    rcases List.mem_append.mp hfn with hs | hd
    · obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (hsub fn hs)
      exact (lkRuntimeCertMod_moduleOk.fnsOk pre fn post hsplit).1
    · rw [List.mem_singleton.mp hd]; exact hdrvWf
  · intro fn hfn xs m Q X hspec
    rcases List.mem_append.mp hfn with hs | hd
    · have hmem := hsub fn hs
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
      have ⟨hwf, hcalls, hwp⟩ := lkRuntimeCertMod_moduleOk.fnsOk pre fn post hsplit
      have hne : fn.name ∉ [drv.name] := by
        intro h; exact hdrvFresh (List.mem_map.mpr ⟨fn, hmem, List.mem_singleton.mp h⟩)
      have hspec0 : lkRuntimeCertEnv fn.name fn.as fn.rs xs m Q X :=
        (Env.override_neg hne).mp hspec
      refine wp_env_agree_of_callsOk
        (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
        hcalls ?_ m (hwp xs m Q X hspec0)
      intro f as bs hsig xs' m' Q' X' hg
      have hf_mem : f ∈ lkRuntimeCertMod.fns.map Fn.name := by
        simp only [lkRuntimeCertMod, List.map_nil, List.append_nil] at hsig
        rw [hsplit, List.map_append]
        rcases List.mem_map.mp hsig with ⟨g, hgPre, hgeq⟩
        exact List.mem_append_left _ (List.mem_map.mpr ⟨g, hgPre, congrArg Prod.fst hgeq⟩)
      have hf_ne : f ∉ [drv.name] := by
        intro h; rw [List.mem_singleton.mp h] at hf_mem; exact hdrvFresh hf_mem
      exact (Env.override_neg hf_ne).mpr hg
    · have hfnEq := List.mem_singleton.mp hd; subst hfnEq
      have hspec' := (Env.override_pos List.mem_cons_self).mp hspec
      rcases hspec' with ⟨_, h1⟩ | ⟨hne, _⟩
      · exact hdrvWp xs m Q X h1
      · exact absurd ⟨rfl, rfl, rfl⟩ hne

private theorem lkDriverEnv_has_rt {dnm : Sym} {das drs : List Ty} {drvSpec : Spec das drs}
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hne : nm ≠ dnm) (hmem : ⟨nm, as, bs, S, false⟩ ∈ lkRuntimeCertSpecs) :
    (lkDriverEnv dnm das drs drvSpec).Has nm S :=
  fun xs m Q X h =>
    (Env.override_neg (by simp [hne])).mpr (has_of_sat_mem lkRuntimeCertEnv_sat hmem xs m Q X h)

private theorem region_split_at' {a : BitVec 64} {n1 n2 : Nat} (hfit : n1 + n2 ≤ 2 ^ 64) :
    region a (n1 + n2) = (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) :=
  (region_merge_eq rfl hfit).symm

private theorem region_to_mheapSlot (mh : BitVec 64) {m : Mem 64}
    (hm : region mh 1552 m) : mheapSlot mh m := by
  rw [show (1552 : Nat) = 8 + (8 + (512 + (512 + 512))) from rfl,
    region_split_at' (by decide), region_split_at' (by decide),
    region_split_at' (by decide), region_split_at' (by decide),
    show mh + 8#64 + 8#64 = mh + 16#64 by bv_omega,
    show mh + 16#64 + 512#64 = mh + 528#64 by bv_omega,
    show mh + 528#64 + 512#64 = mh + 1040#64 by bv_omega] at hm
  rcases sep_iff.mp hm with ⟨m1, m2345, hu1, hd1, hm1, hm2345⟩
  rcases sep_iff.mp hm2345 with ⟨m2, m345, hu2, hd2, hm2, hm345⟩
  rcases sep_iff.mp hm345 with ⟨m3, m45, hu3, hd3, hm3, hm45⟩
  rcases sep_iff.mp hm45 with ⟨m4, m5, hu4, hd4, hm4, hm5⟩
  obtain ⟨nr, hnr⟩ := region_to_cell_bits (b := 8) hm1
  obtain ⟨act, hact⟩ := region_to_cell_bits (b := 8) hm2
  obtain ⟨hs, hhs, hmh⟩ := region_to_array64 64 (by decide) hm3
  obtain ⟨bs, hbs, hmb⟩ := region_to_array64 64 (by decide) hm4
  obtain ⟨es, hes, hme⟩ := region_to_array64 64 (by decide) hm5
  exact ⟨nr, act, hs, bs, es, hhs, hbs, hes, sep_cast (sep_iff.mpr ⟨m1, m2345, hu1, hd1, hnr,
    sep_iff.mpr ⟨m2, m345, hu2, hd2, hact, sep_iff.mpr ⟨m3, m45, hu3, hd3, hmh,
      sep_iff.mpr ⟨m4, m5, hu4, hd4, hmb, hme⟩⟩⟩⟩) (by ac_rfl)⟩

private theorem region_to_lkRtSlot (rt : BitVec 64) {m : Mem 64}
    (hm : region rt 1600 m) : lkRtSlot rt m := by
  rw [show (1600 : Nat) = 1552 + 48 from rfl, region_split_at' (by decide)] at hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hm1, hm2⟩
  obtain ⟨xs, hlen, harr⟩ := region_to_array64 6 (by decide) hm2
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [array64, sep_emp] at harr
  rw [show rt + 1552#64 + (8 : BitVec 64) = rt + 1560#64 by bv_omega,
    show rt + 1560#64 + (8 : BitVec 64) = rt + 1568#64 by bv_omega,
    show rt + 1568#64 + (8 : BitVec 64) = rt + 1576#64 by bv_omega,
    show rt + 1576#64 + (8 : BitVec 64) = rt + 1584#64 by bv_omega,
    show rt + 1584#64 + (8 : BitVec 64) = rt + 1592#64 by bv_omega] at harr
  exact ⟨x0, x1, x2, x3, x4, x5,
    sep_cast (sep_iff.mpr ⟨m1, m2, hu, hd, region_to_mheapSlot rt hm1, harr⟩) (by ac_rfl)⟩

private theorem align_region_even (arena off : BitVec 64) (sz : Nat) (hsz : sz + 1 ≤ 2 ^ 64)
    {m : Mem 64} (h : region (arena + off) (sz + 1) m) :
    (region (arena + off + (arena &&& 1#64)) sz ⋆
     region (if (arena &&& 1#64) = 0#64
             then arena + off + BitVec.ofNat 64 sz else arena + off) 1) m := by
  have hlt : (arena &&& 1#64).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  rcases (by omega : (arena &&& 1#64).toNat = 0 ∨ (arena &&& 1#64).toNat = 1) with h0 | h1
  · have hb : (arena &&& 1#64) = 0#64 := BitVec.eq_of_toNat_eq h0
    rw [ite_eq_left hb, hb, BitVec.add_zero]
    rw [region_split_at' hsz] at h; exact h
  · have hb : (arena &&& 1#64) = 1#64 := BitVec.eq_of_toNat_eq h1
    rw [ite_eq_right (by rw [hb]; decide), hb]
    rw [show sz + 1 = 1 + sz from Nat.add_comm _ _, region_split_at' (by omega)] at h
    exact sep_cast h (by ac_rfl)

private theorem align_cell9 (arena off : BitVec 64) {m : Mem 64}
    (h9 : region (arena + off) 9 m) :
    ∃ w : BitVec 64,
      (cell64 (arena + off + (arena &&& 1#64)) w ⋆
       region (if (arena &&& 1#64) = 0#64 then arena + off + 8#64 else arena + off) 1) m :=
  sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (align_region_even arena off 8 (by decide) h9))

private theorem aligned_nskip (arena off : BitVec 64)
    (hoff_pos : 0 < off.toNat) (hoff_even : off.toNat % 2 = 0)
    (hfit : arena.toNat + off.toNat + 1 < 2 ^ 64) :
    let p := arena + off + (arena &&& 1#64)
    ¬(p = 0#64 ∨ isTaggedScalar p = true) := by
  dsimp only
  have hpar : arena.toNat % 2 = (arena &&& 1#64).toNat := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hp_toNat : (arena + off + (arena &&& 1#64)).toNat =
      arena.toNat + off.toNat + (arena &&& 1#64).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hp_even : ((arena + off + (arena &&& 1#64)) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hp_toNat, show (0#64 : BitVec 64).toNat = 0 from rfl]
    omega
  have hp_ne0 : arena + off + (arena &&& 1#64) ≠ 0#64 := by
    intro hz; have h1 := congrArg BitVec.toNat hz
    rw [hp_toNat, show (0#64 : BitVec 64).toNat = 0 from rfl] at h1; omega
  simp only [hp_ne0, false_or, isTaggedScalar, hp_even]; decide

private theorem align_cell9_step {arena off : BitVec 64} {A B : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (region (arena + off) 9 ⋆ B)) m) :
    ∃ (w : BitVec 64) (R1 : Mem 64 → Prop),
      ((A ⋆ cell64 (arena + off + (arena &&& 1#64)) w ⋆ R1) ⋆ B) m := by
  rcases sep_ex_l.mp (sep_mono (fun _ hx => align_cell9 arena off hx)
    (sep_cast hm (by ac_rfl) : (region (arena + off) 9 ⋆ (A ⋆ B)) m)) with ⟨w, h⟩
  exact ⟨w, region (if (arena &&& 1#64) = 0#64 then arena + off + 8#64 else arena + off) 1,
    sep_cast h (by ac_rfl)⟩

private theorem carve_cell_step (b : Nat) {p : BitVec 64} {A B : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (region p b ⋆ B)) m) :
    ∃ (w : BitVec (8 * b)), ((A ⋆ cell (t := .bits (8 * b)) p w) ⋆ B) m := by
  rcases sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := b) hx)
    (sep_cast hm (by ac_rfl) : (region p b ⋆ (A ⋆ B)) m)) with ⟨w, h⟩
  exact ⟨w, sep_cast h (by ac_rfl)⟩

private theorem carve_arr64_step (k : Nat) (hk : 8 * k ≤ 2 ^ 64) {p : BitVec 64}
    {A B : Mem 64 → Prop} {m : Mem 64} (hm : (A ⋆ (region p (8 * k) ⋆ B)) m) :
    ∃ (xs : List (BitVec 64)), xs.length = k ∧ ((A ⋆ array64 p xs) ⋆ B) m := by
  rcases sep_ex_l.mp (sep_mono (fun _ => region_to_array64 k hk)
    (sep_cast hm (by ac_rfl) : (region p (8 * k) ⋆ (A ⋆ B)) m)) with ⟨xs, h⟩
  rcases sep_pure_l.mp h with ⟨hl, h⟩
  exact ⟨xs, hl, sep_cast h (by ac_rfl)⟩

local macro "rc_qt" hcall:ident sp:ident p:ident ns:ident hdr:ident fr:ident hm:ident : tactic =>
  `(tactic| (apply wp_call_of_spec; apply $hcall; dsimp only [vals, Arg.val]; unfold $sp
             change if $p = 0#64 ∨ isTaggedScalar $p = true then _ else _; rw [ite_eq_right $ns]
             refine ⟨$hdr, $fr, $hm, ?_⟩; rw [ite_eq_left (by decide)]))

local macro "rc_qf" hcall:ident sp:ident p:ident ns:ident hdr:ident fr:ident hm:ident : tactic =>
  `(tactic| (apply wp_call_of_spec; apply $hcall; dsimp only [vals, Arg.val]; unfold $sp
             change if $p = 0#64 ∨ isTaggedScalar $p = true then _ else _; rw [ite_eq_right $ns]
             refine ⟨$hdr, $fr, $hm, ?_⟩; rw [ite_eq_right (by decide)]))

local macro "rc_inc" hcall:ident p:ident ns:ident hdr:ident fr:ident hm:ident
    m':ident hm':ident hdr':ident : tactic =>
  `(tactic| (apply wp_call_of_spec; apply $hcall; dsimp only [vals, Arg.val]; unfold lkIncSpec
             change if $p = 0#64 ∨ isTaggedScalar $p = true then _ else _; rw [ite_eq_right $ns]
             refine ⟨$hdr, $fr, $hm, fun $m' hTmp => ?_⟩
             have $hm' := (show lkIncRcN $hdr 1 = $hdr' by decide) ▸ hTmp))

local macro "rc_dec" hcall:ident p:ident ns:ident hdr:ident fr:ident hm:ident
    m':ident hm':ident hdr':ident : tactic =>
  `(tactic| (apply wp_call_of_spec; apply $hcall; dsimp only [vals, Arg.val]
             unfold lkDecRefInlineSpec
             change if $p = 0#64 ∨ isTaggedScalar $p = true then _ else _; rw [ite_eq_right $ns]
             refine ⟨$hdr, $fr, by decide, $hm, fun $m' hTmp => ?_⟩
             have $hm' := (show lkDecRc1 $hdr = $hdr' by decide) ▸ hTmp))

private theorem lk2a_rc_bands_native_wp (Γ : Env)
    (hRtInit : Γ.Has "lk_rt_init" lkRtInitSpec)
    (hSetPers : Γ.Has "lk_set_non_heap_header" lkSetNonHeapHeaderSpec)
    (hIsPers : Γ.Has "lk_is_persistent" lkIsPersistentSpec)
    (hIsExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec)
    (hIsExclObj : Γ.Has "lk_is_exclusive_obj" lkIsExclusiveObjSpec)
    (hIsShared : Γ.Has "lk_is_shared" lkIsSharedSpec)
    (hIsSticky : Γ.Has "lk_is_mt_or_sticky" lkIsMtOrStickySpec)
    (hIncN : Γ.Has "lk_inc_n" lkIncNSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDecInl : Γ.Has "lk_dec_ref_inline" lkDecRefInlineSpec)
    (hSaSz : Γ.Has "lk_sarray_elem_size" lkSArrayElemSizeSpec) :
    ∀ xs m Q X, rcDrvSpec xs m Q X → Func.wp Γ lk2a_rc_bands_native.body xs m Q X := by
  dsimp [lk2a_rc_bands_native]
  rintro ⟨arena, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  have hm0 : (region arena 2080 ⋆ R) m := hm
  rw [show (2080 : Nat) = 1600 + (32 + (9 + (7 + (9 + (7 + (9 + (7 + (9 + 391)))))))) from rfl,
    region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
    region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
    region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide)] at hm0
  rw [show arena + BitVec.ofNat 64 1600 + BitVec.ofNat 64 32 = arena + 1632#64 by bv_omega,
    show arena + 1632#64 + BitVec.ofNat 64 9 + BitVec.ofNat 64 7 = arena + 1648#64 by bv_omega,
    show arena + 1648#64 + BitVec.ofNat 64 9 + BitVec.ofNat 64 7 = arena + 1664#64 by bv_omega,
    show arena + 1664#64 + BitVec.ofNat 64 9 + BitVec.ofNat 64 7 = arena + 1680#64 by bv_omega]
    at hm0
  let obj := arena + 1632#64 + (arena &&& 1#64)
  let pers := arena + 1648#64 + (arena &&& 1#64)
  let sa := arena + 1664#64 + (arena &&& 1#64)
  let mt := arena + 1680#64 + (arena &&& 1#64)
  have hobj_ns : ¬(obj = 0#64 ∨ isTaggedScalar obj = true) :=
    aligned_nskip arena 1632#64 (by decide) (by decide)
      (by rw [show (1632#64 : BitVec 64).toNat = 1632 from rfl]; omega)
  have hobj_nsN : ¬(obj = 0#64 ∨ isTaggedScalar obj = true ∨ (0x7FFFFFFF#64 : BitVec 64) = 0#64) :=
    fun h => h.elim (fun h1 => hobj_ns (Or.inl h1))
      (fun h2 => h2.elim (fun h3 => hobj_ns (Or.inr h3)) (fun h4 => absurd h4 (by decide)))
  have hpers_ns : ¬(pers = 0#64 ∨ isTaggedScalar pers = true) :=
    aligned_nskip arena 1648#64 (by decide) (by decide)
      (by rw [show (1648#64 : BitVec 64).toNat = 1648 from rfl]; omega)
  have hmt_ns : ¬(mt = 0#64 ∨ isTaggedScalar mt = true) :=
    aligned_nskip arena 1680#64 (by decide) (by decide)
      (by rw [show (1680#64 : BitVec 64).toNat = 1680 from rfl]; omega)
  have hprep : ∃ (w0 w1 w2 w3 : BitVec 64) (Rrest : Mem 64 → Prop),
      (lkRtSlot arena ⋆ (cell64 obj w0 ⋆ cell64 pers w1 ⋆ cell64 sa w2 ⋆
        cell64 mt w3 ⋆ Rrest)) m := by
    have h1 : (emp ⋆ (region (arena + 1632#64) 9 ⋆ (region (arena + 1648#64) 9 ⋆
        (region (arena + 1664#64) 9 ⋆ (region (arena + 1680#64) 9 ⋆ (region arena 1600 ⋆
        (region (arena + BitVec.ofNat 64 1600) 32 ⋆
         region (arena + 1632#64 + BitVec.ofNat 64 9) 7 ⋆
         region (arena + 1648#64 + BitVec.ofNat 64 9) 7 ⋆
         region (arena + 1664#64 + BitVec.ofNat 64 9) 7 ⋆
         region (arena + 1680#64 + BitVec.ofNat 64 9) 391 ⋆ R))))))) m := by
      rw [emp_sep]; framecalc using hm0
    obtain ⟨w0, r0, h2⟩ := align_cell9_step h1
    obtain ⟨w1, r1, h3⟩ := align_cell9_step h2
    obtain ⟨w2, r2, h4⟩ := align_cell9_step h3
    obtain ⟨w3, r3, h5⟩ := align_cell9_step h4
    let Rrest : Mem 64 → Prop :=
      r0 ⋆ r1 ⋆ r2 ⋆ r3 ⋆ region (arena + BitVec.ofNat 64 1600) 32 ⋆
      region (arena + 1632#64 + BitVec.ofNat 64 9) 7 ⋆
      region (arena + 1648#64 + BitVec.ofNat 64 9) 7 ⋆
      region (arena + 1664#64 + BitVec.ofNat 64 9) 7 ⋆
      region (arena + 1680#64 + BitVec.ofNat 64 9) 391 ⋆ R
    have h5' : (region arena 1600 ⋆ (cell64 obj w0 ⋆ cell64 pers w1 ⋆ cell64 sa w2 ⋆
        cell64 mt w3 ⋆ Rrest)) m := by dsimp only [obj, pers, sa, mt, Rrest]; framecalc using h5
    exact ⟨w0, w1, w2, w3, Rrest,
      sep_mono (P' := lkRtSlot arena) (fun _ => region_to_lkRtSlot arena) h5'⟩
  obtain ⟨w0, w1, w2, w3, Rrest, hm_slot⟩ := hprep; clear hm0 hm
  let hObj1 : LeanObjHdr := { rc := 1#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  let hObj2 : LeanObjHdr := { rc := 2#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  let hStuck : LeanObjHdr := { rc := lkRcStuckSt, csSz := 16#16, other := 0#8, tag := 5#8 }
  let hPers : LeanObjHdr := lkMkPersistHdr 8 7 0
  let hSa : LeanObjHdr := { rc := 1#32, csSz := 24#16, other := 132#8, tag := 248#8 }
  let hMt0 : LeanObjHdr := { rc := 0xFFFFFFFF#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  let hMt1 : LeanObjHdr := { rc := 0xFFFFFFFE#32, csSz := 16#16, other := 0#8, tag := 5#8 }
  unfold Func.wp lk2a_rc_bands_native_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hRtInit; dsimp only [vals, Arg.val]
    refine ⟨cell64 obj w0 ⋆ cell64 pers w1 ⋆ cell64 sa w2 ⋆ cell64 mt w3 ⋆ Rrest,
      hm_slot, fun m1 hm1 => ?_⟩
    let Rrt : Mem 64 → Prop := MultiHeapInv arena [] AllocMap.empty ⋆
      lkRtMetaMem arena { delStack := 0#64, delLen := 0, delCap := 0,
                          liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 } ⋆ Rrest
    have hm1' : (cell64 obj w0 ⋆ cell64 pers w1 ⋆ cell64 sa w2 ⋆ cell64 mt w3 ⋆ Rrt) m1 := by
      dsimp only [Rrt]; framecalc using hm1
    clear hm1 hm_slot; dsimp only [obj, pers, sa, mt] at hm1'
    sym => fsteps_nogrp; ftactic =>
      rename_i m2 hm2
      apply wp_call_of_spec; apply hSetPers; dsimp only [vals, Arg.val, lkSetNonHeapHeaderSpec]
      refine ⟨w1, cell64 obj (1#64 ||| (16#64 <<< (32 : Nat)) ||| (5#64 <<< (56 : Nat))) ⋆
        cell64 sa w2 ⋆ cell64 mt w3 ⋆ Rrt,
        by dsimp only [obj, pers, sa, mt]; framecalc using hm2, fun m3 hm3 => ?_⟩
      have hm3' : (cell64 sa w2 ⋆ cell64 mt w3 ⋆ LeanObjHdr.bytesRep.atPtr obj hObj1 ⋆
          LeanObjHdr.bytesRep.atPtr pers hPers ⋆ Rrt) m3 := by
        change (cell64 sa w2 ⋆ cell64 mt w3 ⋆ cell64 obj hObj1.toWord ⋆
          LeanObjHdr.bytesRep.atPtr pers hPers ⋆ Rrt) m3
        dsimp only [obj, pers, sa, mt]
        rw [show hObj1.toWord = (1#64 ||| (16#64 <<< (32 : Nat)) ||| (5#64 <<< (56 : Nat))) by
          decide]; framecalc using hm3
      clear hm3 hm2; dsimp only [sa, mt] at hm3'
      sym => fsteps_nogrp; ftactic =>
        rename_i m4 hm4
        let Fp : Mem 64 → Prop := LeanObjHdr.bytesRep.atPtr pers hPers ⋆
          LeanObjHdr.bytesRep.atPtr sa hSa ⋆ LeanObjHdr.bytesRep.atPtr mt hMt0 ⋆ Rrt
        have hm4_all : (LeanObjHdr.bytesRep.atPtr obj hObj1 ⋆ Fp) m4 := by
          change (LeanObjHdr.bytesRep.atPtr obj hObj1 ⋆ (LeanObjHdr.bytesRep.atPtr pers hPers ⋆
            cell64 sa hSa.toWord ⋆ cell64 mt hMt0.toWord ⋆ Rrt)) m4
          dsimp only [sa, mt]
          rw [show hSa.toWord = (1#64 ||| (24#64 <<< (32 : Nat)) |||
                (132#64 <<< (48 : Nat)) ||| (248#64 <<< (56 : Nat))) by decide,
              show hMt0.toWord = (0xFFFFFFFF#64 ||| (16#64 <<< (32 : Nat)) |||
                (5#64 <<< (56 : Nat))) by decide]
          framecalc using hm4
        clear hm4 hm3'
        rc_qt hIsExcl lkIsExclusiveSpec obj hobj_ns hObj1 Fp hm4_all
        sym => fsteps_nogrp; ftactic =>
          rc_inc hInc obj hobj_ns hObj1 Fp hm4_all m5 hm5 hObj2
          sym => fsteps_nogrp; ftactic =>
            rc_qt hIsShared lkIsSharedSpec obj hobj_ns hObj2 Fp hm5
            sym => fsteps_nogrp; ftactic =>
              rc_qf hIsExcl lkIsExclusiveSpec obj hobj_ns hObj2 Fp hm5
              sym => fsteps_nogrp; ftactic =>
                rc_dec hDecInl obj hobj_ns hObj2 Fp hm5 m6 hm6 hObj1
                sym => fsteps_nogrp; ftactic =>
                  rc_qt hIsExcl lkIsExclusiveSpec obj hobj_ns hObj1 Fp hm6
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hIncN; dsimp only [vals, Arg.val, lkIncNSpec]
                    change if obj = 0#64 ∨ isTaggedScalar obj = true ∨
                        (0x7FFFFFFF#64 : BitVec 64) = 0#64 then _ else _
                    rw [ite_eq_right hobj_nsN]
                    refine ⟨hObj1, Fp, hm6, fun m7 hm7 => ?_⟩
                    rw [show lkIncRcN hObj1 (0x7FFFFFFF : BitVec 64).toNat = hStuck by decide]
                      at hm7
                    sym => fsteps_nogrp; ftactic =>
                      rc_qt hIsSticky lkIsMtOrStickySpec obj hobj_ns hStuck Fp hm7
                      sym => fsteps_nogrp; ftactic =>
                        rc_qf hIsPers lkIsPersistentSpec obj hobj_ns hStuck Fp hm7
                        sym => fsteps_nogrp; ftactic =>
                          rc_inc hInc obj hobj_ns hStuck Fp hm7 m8 hm8 hStuck
                          sym => fsteps_nogrp; ftactic =>
                            rc_dec hDecInl obj hobj_ns hStuck Fp hm8 m9 hm9 hStuck
                            sym => fsteps_nogrp; ftactic =>
                              rc_qt hIsSticky lkIsMtOrStickySpec obj hobj_ns hStuck Fp hm9
                              let Fo : Mem 64 → Prop := LeanObjHdr.bytesRep.atPtr obj hStuck ⋆
                                LeanObjHdr.bytesRep.atPtr sa hSa ⋆
                                LeanObjHdr.bytesRep.atPtr mt hMt0 ⋆ Rrt
                              have hm9_p : (LeanObjHdr.bytesRep.atPtr pers hPers ⋆ Fo) m9 := by
                                dsimp only [Fp, Fo] at hm9 ⊢; framecalc using hm9
                              sym => fsteps_nogrp; ftactic =>
                                rc_qt hIsPers lkIsPersistentSpec pers hpers_ns hPers Fo hm9_p
                                sym => fsteps_nogrp; ftactic =>
                                  rc_inc hInc pers hpers_ns hPers Fo hm9_p m10 hm10 hPers
                                  sym => fsteps_nogrp; ftactic =>
                                    rc_dec hDecInl pers hpers_ns hPers Fo hm10 m11 hm11 hPers
                                    sym => fsteps_nogrp; ftactic =>
                                      rc_qt hIsPers lkIsPersistentSpec pers hpers_ns hPers Fo hm11
                                      sym => fsteps_nogrp; ftactic =>
                                        apply wp_call_of_spec; apply hIsExcl
                                        dsimp only [vals, Arg.val, lkIsExclusiveSpec]
                                        rw [ite_eq_left (Or.inr (by decide))]
                                        sym => fsteps_nogrp; ftactic =>
                                          apply wp_call_of_spec; apply hIsExclObj
                                          dsimp only [vals, Arg.val, lkIsExclusiveObjSpec]
                                          rw [ite_eq_left (by decide)]
                                          sym => fsteps_nogrp; ftactic =>
                                            apply wp_call_of_spec; apply hSaSz
                                            dsimp only [vals, Arg.val, lkSArrayElemSizeSpec]
                                            let Fm : Mem 64 → Prop :=
                                              LeanObjHdr.bytesRep.atPtr pers hPers ⋆
                                              LeanObjHdr.bytesRep.atPtr obj hStuck ⋆
                                              LeanObjHdr.bytesRep.atPtr sa hSa ⋆ Rrt
                                            refine ⟨hSa, LeanObjHdr.bytesRep.atPtr pers hPers ⋆
                                              LeanObjHdr.bytesRep.atPtr obj hStuck ⋆
                                              LeanObjHdr.bytesRep.atPtr mt hMt0 ⋆ Rrt,
                                              by dsimp only [Fo] at hm11; framecalc using hm11, ?_⟩
                                            rw [show (hSa.other &&& 0x7F#8).setWidth 32 = 4#32 by
                                              decide]
                                            sym => fsteps_nogrp; ftactic =>
                                              have h11m : (LeanObjHdr.bytesRep.atPtr mt hMt0 ⋆
                                                  Fm) m11 := by
                                                dsimp only [Fo, Fm] at hm11 ⊢; framecalc using hm11
                                              rc_inc hInc mt hmt_ns hMt0 Fm h11m m12 hm12 hMt1
                                              have h12c : (cell64 mt 0x05000010FFFFFFFE#64 ⋆
                                                  Fm) m12 := by
                                                change (cell64 mt hMt1.toWord ⋆ Fm) m12 at hm12
                                                rw [show hMt1.toWord = 0x05000010FFFFFFFE#64 by
                                                  decide] at hm12; exact hm12
                                              dsimp only [mt] at h12c
                                              sym => fsteps_nogrp; ftactic =>
                                                rc_dec hDecInl mt hmt_ns hMt1 Fm hm12 m13 hm13 hMt0
                                                have h13c : (cell64 mt 0x05000010FFFFFFFF#64 ⋆
                                                    Fm) m13 := by
                                                  change (cell64 mt hMt0.toWord ⋆ Fm) m13 at hm13
                                                  rw [show hMt0.toWord = 0x05000010FFFFFFFF#64 by
                                                    decide] at hm13; exact hm13
                                                dsimp only [mt] at h13c; unfold lk2aRcExpected at hQ
                                                sym => fsteps

private theorem lk2a_bridge_cont_native_wp (Γ : Env)
    (hPoolInit : Γ.Has "bi_pool_init" biPoolInitSpec)
    (hLnToU64 : Γ.Has "ln_to_u64_sat" lnToU64SatSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec)
    (hNatToU64 : Γ.Has "lk_nat_to_u64_sat" lkNatToU64SatSpec)
    (hNatToLn : Γ.Has "lk_nat_to_ln" lkNatToLnSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec)
    (hNatBle : Γ.Has "lk_nat_ble" lkNatBleSpec)
    (hRbEmpty : Γ.Has "lk_rb_empty" lkRbEmptySpec)
    (hRbIsEmpty : Γ.Has "lk_rb_is_empty" lkRbIsEmptySpec)
    (hSlot : Γ.Has "lk_rcache16_slot" lkRcache16SlotSpec)
    (hRcInit : Γ.Has "lk_rcache16_init" lkRcache16InitSpec)
    (hRcLookup : Γ.Has "lk_rcache16_lookup" lkRcache16LookupSpec) :
    ∀ xs m Q X, bridgeDrvSpec xs m Q X → Func.wp Γ lk2a_bridge_cont_native.body xs m Q X := by
  dsimp [lk2a_bridge_cont_native]
  rintro ⟨arena, ⟨⟩⟩ m Q X ⟨R, hfit, hm, hQ⟩
  let mp := arena + 176#64 + (arena &&& 1#64)
  have hmp_ns : ¬(mp = 0#64 ∨ isTaggedScalar mp = true) :=
    aligned_nskip arena 176#64 (by decide) (by decide)
      (by rw [show (176#64 : BitVec 64).toNat = 176 from rfl]; omega)
  have hmp_sc : isTaggedScalar mp = false :=
    Bool.eq_false_iff.mpr fun h => hmp_ns (Or.inr h)
  have hlim_ne0 : arena + 208#64 ≠ 0#64 := by
    intro hz; have h1 := congrArg BitVec.toNat hz
    rw [BitVec.toNat_add, show (208#64 : BitVec 64).toNat = 208 from rfl,
      Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at h1; omega
  have hprep : ∃ (p0 p1 p2 p3 p4 : BitVec 64) (ws ks0 vs0 : List (BitVec 64))
      (mh0 md0 ml0 : BitVec 64) (ma0 ms0 : BitVec 32) (Rslack : Mem 64 → Prop),
      ws.length = 16 ∧ ks0.length = 16 ∧ vs0.length = 16 ∧
      (cell64 arena p0 ⋆ cell64 (arena + 8#64) p1 ⋆ cell64 (arena + 16#64) p2 ⋆
       cell64 (arena + 24#64) p3 ⋆ cell64 (arena + 32#64) p4 ⋆ array64 (arena + 40#64) ws ⋆
       cell64 mp mh0 ⋆ cell (t := i32) (mp + 8#64) ma0 ⋆ cell (t := i32) (mp + 12#64) ms0 ⋆
       cell64 (mp + 16#64) md0 ⋆ cell64 (arena + 208#64) ml0 ⋆
       array64 (arena + 256#64) ks0 ⋆ array64 (arena + 256#64 + 128#64) vs0 ⋆ Rslack) m := by
    have hm0 : (region arena 512 ⋆ R) m := hm
    rw [show (512 : Nat) = 168 + (8 + (25 + (7 + (8 + (40 + (128 + 128)))))) from rfl,
      region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide), region_split_at' (by decide), region_split_at' (by decide),
      region_split_at' (by decide)] at hm0
    have ha176 : arena + BitVec.ofNat 64 168 + BitVec.ofNat 64 8 = arena + 176#64 := by bv_omega
    have ha208 : arena + 176#64 + BitVec.ofNat 64 25 + BitVec.ofNat 64 7 = arena + 208#64 := by
      bv_omega
    have ha256 : arena + 208#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 40 = arena + 256#64 := by
      bv_omega
    rw [ha176, ha208, ha256] at hm0
    have h1 : (region (arena + 176#64) 25 ⋆ (region arena (8 * 21) ⋆
        (region (arena + 208#64) 8 ⋆ (region (arena + 256#64) (8 * 16) ⋆
        (region (arena + 256#64 + 128#64) (8 * 16) ⋆
        (region (arena + BitVec.ofNat 64 168) 8 ⋆
         region (arena + 176#64 + BitVec.ofNat 64 25) 7 ⋆
         region (arena + 208#64 + BitVec.ofNat 64 8) 40 ⋆ R)))))) m := by framecalc using hm0
    let rMpPad : Mem 64 → Prop :=
      region (if (arena &&& 1#64) = 0#64 then arena + 176#64 + BitVec.ofNat 64 24
              else arena + 176#64) 1
    have h2 : ((region mp 24 ⋆ rMpPad) ⋆ (region arena (8 * 21) ⋆ (region (arena + 208#64) 8 ⋆
        (region (arena + 256#64) (8 * 16) ⋆ (region (arena + 256#64 + 128#64) (8 * 16) ⋆
        (region (arena + BitVec.ofNat 64 168) 8 ⋆
         region (arena + 176#64 + BitVec.ofNat 64 25) 7 ⋆
         region (arena + 208#64 + BitVec.ofNat 64 8) 40 ⋆ R)))))) m :=
      sep_mono (P' := region mp 24 ⋆ rMpPad)
        (fun _ hx => align_region_even arena 176#64 24 (by decide) hx) h1
    have hmpSplit : region mp 24 = (region mp 8 ⋆ (region (mp + 8#64) 4 ⋆
        (region (mp + 12#64) 4 ⋆ region (mp + 16#64) 8))) := by
      rw [show (24 : Nat) = 8 + (4 + (4 + 8)) from rfl, region_split_at' (by decide),
        region_split_at' (by decide), region_split_at' (by decide),
        show mp + 8#64 + 4#64 = mp + 12#64 by bv_omega,
        show mp + 12#64 + 4#64 = mp + 16#64 by bv_omega]
    let Rpad : Mem 64 → Prop := rMpPad ⋆ region (arena + BitVec.ofNat 64 168) 8 ⋆
      region (arena + 176#64 + BitVec.ofNat 64 25) 7 ⋆
      region (arena + 208#64 + BitVec.ofNat 64 8) 40 ⋆ R
    rw [hmpSplit] at h2
    have h3 : (emp ⋆ (region arena (8 * 21) ⋆ (region mp 8 ⋆ (region (mp + 8#64) 4 ⋆
        (region (mp + 12#64) 4 ⋆ (region (mp + 16#64) 8 ⋆ (region (arena + 208#64) 8 ⋆
        (region (arena + 256#64) (8 * 16) ⋆ (region (arena + 256#64 + 128#64) (8 * 16) ⋆
        Rpad))))))))) m := by
      rw [emp_sep]; exact sep_cast h2 (by dsimp only [Rpad]; ac_rfl)
    obtain ⟨xs, hxsL, h4⟩ := carve_arr64_step 21 (by decide) h3
    obtain ⟨mh0, h5⟩ := carve_cell_step 8 h4
    obtain ⟨ma0, h6⟩ := carve_cell_step 4 h5
    obtain ⟨ms0, h7⟩ := carve_cell_step 4 h6
    obtain ⟨md0, h8⟩ := carve_cell_step 8 h7
    obtain ⟨ml0, h9⟩ := carve_cell_step 8 h8
    obtain ⟨ks0, hks0L, h10⟩ := carve_arr64_step 16 (by decide) h9
    obtain ⟨vs0, hvs0L, h11⟩ := carve_arr64_step 16 (by decide) h10
    have h5L : (xs.take 5).length = 5 := by simp [hxsL]
    have h16L : (xs.drop 5).length = 16 := by simp [hxsL]
    have h11' : (array64 arena xs ⋆ (cell64 mp mh0 ⋆ cell (t := i32) (mp + 8#64) ma0 ⋆
        cell (t := i32) (mp + 12#64) ms0 ⋆ cell64 (mp + 16#64) md0 ⋆
        cell64 (arena + 208#64) ml0 ⋆ array64 (arena + 256#64) ks0 ⋆
        array64 (arena + 256#64 + 128#64) vs0 ⋆ Rpad)) m := by framecalc using h11
    rw [← List.take_append_drop 5 xs, array64_append, h5L] at h11'
    rcases hhdr : xs.take 5 with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;>
      simp [hhdr] at h5L
    rw [hhdr] at h11'; simp only [array64, sep_emp] at h11'
    rw [show arena + (8 : BitVec 64) = arena + 8#64 from rfl,
      show arena + 8#64 + (8 : BitVec 64) = arena + 16#64 by bv_omega,
      show arena + 16#64 + (8 : BitVec 64) = arena + 24#64 by bv_omega,
      show arena + 24#64 + (8 : BitVec 64) = arena + 32#64 by bv_omega,
      show arena + BitVec.ofNat 64 (8 * 5) = arena + 40#64 by bv_omega] at h11'
    exact ⟨p0, p1, p2, p3, p4, xs.drop 5, ks0, vs0, mh0, md0, ml0, ma0, ms0, Rpad,
      h16L, hks0L, hvs0L, sep_cast h11' (by ac_rfl)⟩
  obtain ⟨p0, p1, p2, p3, p4, ws, ks0, vs0, mh0, md0, ml0, ma0, ms0, Rslack,
    hwsL, hks0L, hvs0L, hm1⟩ := hprep
  clear hm
  let Rmp0 : Mem 64 → Prop :=
    cell64 mp mh0 ⋆ cell (t := i32) (mp + 8#64) ma0 ⋆ cell (t := i32) (mp + 12#64) ms0 ⋆
    cell64 (mp + 16#64) md0 ⋆ cell64 (arena + 208#64) ml0
  let Rrc0 : Mem 64 → Prop :=
    array64 (arena + 256#64) ks0 ⋆ array64 (arena + 256#64 + 128#64) vs0 ⋆ Rslack
  unfold Func.wp lk2a_bridge_cont_native_body
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hPoolInit; dsimp only [vals, Arg.val]
    refine ⟨p0, p1, p2, p3, p4, ws, Rmp0 ⋆ Rrc0, by rw [hwsL]; rfl, by rw [hwsL]; decide,
      by dsimp only [Rmp0, Rrc0]; framecalc using hm1, fun hgt => absurd hgt (by decide),
      fun _ m2 hwf2 hm2 => ?_⟩
    let st2 : PoolState := PoolState.mk (arena + 40#64) 0 (ws.take 10)
      (arena + 40#64 + BitVec.ofNat 64 (8 * 10)) (ws.drop 10)
    have hfree2 : st2.freeLimbs = 10 := by
      dsimp only [st2]; unfold PoolState.freeLimbs; simp [hwsL]
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hBox; dsimp only [vals, Arg.val, lkBoxSpec]
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hNatToU64; dsimp only [vals, Arg.val, lkNatToU64SatSpec]
        have hsc_max : isTaggedScalar (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64)) = true := by decide
        rw [ite_eq_left hsc_max,
          show lkUnbox (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64)) =
            (0x7FFFFFFFFFFFFFFF : BitVec 64) by decide]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hNatToLn; dsimp only [vals, Arg.val, lkNatToLnSpec]
          rw [ite_eq_left hsc_max]
          refine ⟨st2, Rmp0 ⋆ Rrc0, hwf2, by rw [hfree2]; decide, hm2,
            fun h st3 m3 hwf3 hext3 hlen3 _ hden3 hm3 => ?_⟩
          have hfree3 : 2 ≤ st3.freeLimbs := by
            unfold PoolState.freeLimbs at hfree2 ⊢; have hcap3 := hext3.2.2.1; omega
          rw [show (lkUnbox (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64))).toNat =
              (0x7FFFFFFFFFFFFFFF : BitVec 64).toNat by decide] at hden3
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hLnToU64; dsimp only [vals, Arg.val]
            refine ⟨st3, (0x7FFFFFFFFFFFFFFF : BitVec 64).toNat, Rmp0 ⋆ Rrc0,
              hwf3, hden3, hm3, ?_⟩
            rw [show lnToU64Sat (0x7FFFFFFFFFFFFFFF : BitVec 64).toNat =
                (0x7FFFFFFFFFFFFFFF : BitVec 64) by
                unfold lnToU64Sat; rw [ite_eq_left (by decide)]; rfl]
            dsimp only [Rmp0, mp] at hm3
            sym => fsteps_nogrp; ftactic =>
              rename_i m4 hm4
              let eMp : LkHeapObj := {
                hdr := lkMkMpzHdr, cap := 24,
                pay := .mpz 1#32 1#32 (arena + 208#64) [0x8000000000000000#64] 8 }
              have heMp_wf : eMp.pay.Wf eMp.hdr eMp.cap := by
                dsimp only [eMp]
                exact ⟨rfl, by decide, by decide, fun h => absurd h hlim_ne0,
                  fun _ => ⟨rfl, by decide, by decide, by decide⟩⟩
              let Fmp : Mem 64 → Prop := BiPool.At arena st3 ⋆ Rrc0
              have heMp_at : (eMp.atPtr mp ⋆ Fmp) m4 := by
                unfold LkHeapObj.atPtr LkObjPayload.atPtr eMp; dsimp only
                rw [show [0x8000000000000000#64].length = 1 from rfl,
                  show (8 : Nat) - 1 * 8 = 0 from rfl, ite_eq_right hlim_ne0]
                simp only [array64_cons, array64_nil, region_zero, sep_emp]
                have hwd : LeanObjHdr.bytesRep.atPtr mp lkMkMpzHdr =
                    cell64 mp 0xFA00001800000001#64 := by
                  change cell64 mp lkMkMpzHdr.toWord = _; congr 1
                rw [hwd]; dsimp only [mp, Fmp]; framecalc using hm4
              have hMpMem : (LkNatMem mp (2 ^ 63) ⋆ Fmp) m4 := by
                refine sep_mono (P := eMp.atPtr mp) (P' := LkNatMem mp (2 ^ 63))
                  (fun _ hx => ?_) heMp_at
                unfold LkNatMem; rw [ite_eq_right (by unfold lkMaxSmallNat; omega)]
                exact ⟨eMp, 1#32, 1#32, arena + 208#64, [0x8000000000000000#64], 8, hmp_sc,
                  rfl, heMp_wf, hlim_ne0, by decide, by decide, by decide, by decide,
                  by simp [limbsVal], hx⟩
              have hScIff : ∀ m0, emp m0 →
                  LkNatMem (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64)) (2 ^ 63 - 1) m0 := by
                intro m0 hm0e; unfold LkNatMem; rw [ite_eq_left (by unfold lkMaxSmallNat; omega)]
                exact ⟨by decide, hm0e⟩
              have hPairSame : (LkNatPairMem mp mp (2 ^ 63) (2 ^ 63) ⋆ Fmp) m4 :=
                sep_mono (P := LkNatMem mp (2 ^ 63)) (P' := LkNatPairMem mp mp (2 ^ 63) (2 ^ 63))
                  (fun _ hx => Or.inl ⟨rfl, rfl, hx⟩) hMpMem
              have hPairOMp : (LkNatPairMem (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64)) mp
                  (2 ^ 63 - 1) (2 ^ 63) ⋆ Fmp) m4 :=
                sep_mono (P := LkNatMem mp (2 ^ 63))
                  (P' := LkNatPairMem (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64)) mp
                    (2 ^ 63 - 1) (2 ^ 63))
                  (fun m0 hx => Or.inr (sep_mono (P := emp) (Q := LkNatMem mp (2 ^ 63)) hScIff
                    (by rw [emp_sep]; exact hx : (emp ⋆ LkNatMem mp (2 ^ 63)) m0))) hMpMem
              have hPairMpO : (LkNatPairMem mp (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64))
                  (2 ^ 63) (2 ^ 63 - 1) ⋆ Fmp) m4 :=
                sep_mono (P := LkNatMem mp (2 ^ 63))
                  (P' := LkNatPairMem mp (lkBox (0x7FFFFFFFFFFFFFFF : BitVec 64))
                    (2 ^ 63) (2 ^ 63 - 1))
                  (fun m0 hx => Or.inr (sep_cast
                    (sep_mono (P := emp) (Q := LkNatMem mp (2 ^ 63)) hScIff
                      (by rw [emp_sep]; exact hx : (emp ⋆ LkNatMem mp (2 ^ 63)) m0)) (by ac_rfl)))
                  hMpMem
              apply wp_call_of_spec; apply hNatBeq; dsimp only [vals, Arg.val, lkNatBeqSpec]
              refine ⟨2 ^ 63, 2 ^ 63, Fmp, hPairSame, ?_⟩; simp only [↓reduceIte]
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hNatBle; dsimp only [vals, Arg.val, lkNatBleSpec]
                refine ⟨2 ^ 63 - 1, 2 ^ 63, Fmp, hPairOMp, ?_⟩; rw [ite_eq_left (by omega)]
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hNatBle; dsimp only [vals, Arg.val, lkNatBleSpec]
                  refine ⟨2 ^ 63, 2 ^ 63 - 1, Fmp, hPairMpO, ?_⟩; rw [ite_eq_right (by omega)]
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hNatToU64
                    dsimp only [vals, Arg.val, lkNatToU64SatSpec]
                    change if isTaggedScalar mp = true then _ else _
                    rw [ite_eq_right (by simp [hmp_sc])]
                    refine ⟨eMp, 1#32, 1#32, arena + 208#64, [0x8000000000000000#64], 8,
                      Fmp, rfl, heMp_wf, hlim_ne0, by decide, by decide, heMp_at, ?_⟩
                    rw [show lnToU64Sat (limbsVal [0x8000000000000000#64]) =
                        0x8000000000000000#64 by
                        unfold lnToU64Sat limbsVal; rw [ite_eq_left (by decide)]; decide]
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hNatToLn
                      dsimp only [vals, Arg.val, lkNatToLnSpec]
                      change if isTaggedScalar mp = true then _ else _
                      rw [ite_eq_right (by simp [hmp_sc])]
                      have hln1 : lnLimbs (limbsVal [0x8000000000000000#64]) = 1 := by
                        simp [limbsVal]; decide
                      refine ⟨st3, eMp, 1#32, 1#32, arena + 208#64, [0x8000000000000000#64], 8,
                        Rrc0, hwf3, rfl, heMp_wf, hlim_ne0, by decide, by rw [hln1]; decide,
                        by rw [hln1]; omega,
                        by dsimp only [Fmp] at heMp_at; framecalc using heMp_at,
                        fun h2 st4 m5 hwf4 _ _ _ hden4 hm5 => ?_⟩
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hLnToU64; dsimp only [vals, Arg.val]
                        refine ⟨st4, limbsVal [0x8000000000000000#64], eMp.atPtr mp ⋆ Rrc0,
                          hwf4, hden4, by dsimp only [mp]; framecalc using hm5, ?_⟩
                        rw [show lnToU64Sat (limbsVal [0x8000000000000000#64]) =
                            0x8000000000000000#64 by
                            unfold lnToU64Sat limbsVal; rw [ite_eq_left (by decide)]; decide]
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hRbEmpty
                          dsimp only [vals, Arg.val, lkRbEmptySpec]
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hRbIsEmpty
                            dsimp only [vals, Arg.val, lkRbIsEmptySpec]
                            simp only [true_or, ↓reduceIte]
                            sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hRcInit
                              dsimp only [vals, Arg.val, lkRcache16InitSpec]
                              refine ⟨ks0, vs0, BiPool.At arena st4 ⋆ eMp.atPtr mp ⋆ Rslack,
                                hks0L, hvs0L,
                                by dsimp only [Rrc0, mp] at hm5 ⊢; framecalc using hm5,
                                fun m6 hm6 => ?_⟩
                              sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; apply hRcLookup
                                dsimp only [vals, Arg.val, lkRcache16LookupSpec]
                                refine ⟨List.replicate 16 0#64, List.replicate 16 1#64,
                                  BiPool.At arena st4 ⋆ eMp.atPtr mp ⋆ Rslack,
                                  List.length_replicate, List.length_replicate, hm6, ?_⟩
                                rw [ite_eq_right (by decide :
                                  ¬((42 : BitVec 64) ≠ 0#64 ∧
                                    (List.replicate 16 0#64).getD
                                      (lkRcache16Slot (42 : BitVec 64)).toNat 0#64 =
                                      (42 : BitVec 64)))]
                                sym => fsteps_nogrp; ftactic =>
                                  apply wp_call_of_spec; apply hSlot
                                  dsimp only [vals, Arg.val, lkRcache16SlotSpec]
                                  have hksLt : (lkRcache16Slot (42 : BitVec 64)).toNat <
                                      (List.replicate 16 0#64).length := by decide
                                  have hvsLt : (lkRcache16Slot (42 : BitVec 64)).toNat <
                                      (List.replicate 16 1#64).length := by decide
                                  sym => fsteps_nogrp; ftactic =>
                                    rename_i pk1 hpk1 hlen1 _ _ pk2 hpk2 hlen2 hm7
                                    apply wp_call_of_spec; apply hRcLookup
                                    dsimp only [vals, Arg.val, lkRcache16LookupSpec]
                                    refine ⟨pk1, pk2, BiPool.At arena st4 ⋆ eMp.atPtr mp ⋆ Rslack,
                                      by rw [hlen1, List.length_replicate],
                                      by rw [hlen2, List.length_replicate],
                                      by framecalc using hm7, ?_⟩
                                    rw [hpk1, hpk2,
                                      ite_eq_left (by decide : (42 : BitVec 64) ≠ 0#64 ∧
                                        ((List.replicate 16 0#64).set
                                          (lkRcache16Slot 42#64).toNat 42#64).getD
                                            (lkRcache16Slot (42 : BitVec 64)).toNat 0#64 =
                                          (42 : BitVec 64)),
                                      show ((List.replicate 16 1#64).set
                                          (lkRcache16Slot 42#64).toNat 99#64).getD
                                            (lkRcache16Slot (42 : BitVec 64)).toNat 0#64 =
                                          99#64 by decide]
                                    unfold lk2aBridgeExpected at hQ
                                    sym => fsteps

private theorem scratch_one {n : Nat} {scrBufs : List (BitVec 64 × List UInt8)}
    (h : ArenaMatchesScratch scrBufs #[n]) : ∃ p, scrBufs = [(p, List.replicate n 0)] := by
  obtain ⟨hlen, hval⟩ := h
  rcases scrBufs with _ | ⟨⟨p, bs⟩, _ | ⟨_, _⟩⟩
  · simp at hlen
  · have h0 := hval 0 (by simp); simp only [List.getElem_cons_zero] at h0
    exact ⟨p, by rw [h0]; rfl⟩
  · simp at hlen

private theorem arena_region {n : Nat} {inBufs : List (BitVec 64 × List UInt8)} {p : BitVec 64}
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem [(p, List.replicate n (0 : UInt8))]) m) :
    (region p n ⋆ arenaMem inBufs) m := by
  have h1 : (arenaMem inBufs ⋆ Eq ((List.replicate n (0 : UInt8)).At p)) m := by
    simpa only [arenaMem, Std.ExtHashMap.sep_emp] using hm
  have h2 : (Eq ((List.replicate n (0 : UInt8)).At p) ⋆ arenaMem inBufs) m :=
    sep_cast h1 (by ac_rfl)
  exact sep_mono (P := Eq ((List.replicate n (0 : UInt8)).At p)) (P' := region p n)
    (fun _ hx => ⟨List.replicate n 0, List.length_replicate, hx.symm⟩) h2

private theorem scratch_callSpec {U : QbeUnit} {drv : Fn} {sz : Nat} {exp : BitVec 64}
    (hmem : drv ∈ U.mod.fns) (has : drv.as = [i64]) (hrs : drv.rs = [i64])
    (hspec : ∀ (p : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      p.toNat + sz < 2 ^ 64 → (region p sz ⋆ R) m → (∀ m', Q (exp, ()) m') →
      U.env drv.name [i64] [i64] (p, ()) m Q X) :
    QbeCallSpec U drv.name (.ofArgs #[.scratchPtr 0] #[sz])
      (nativeArenaDom (.ofArgs #[.scratchPtr 0] #[sz])) (fun _ obs => obs.rc = exp) := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  cases drv with
  | mk nm as rs body =>
    dsimp only at has hrs hmem hsplit hspec; subst has hrs
    refine ⟨body, hmem, rfl, fun _ h => h, fun ins _ inBufs scrBufs _ hscr _ hnw m hm => ?_⟩
    obtain ⟨p, rfl⟩ := scratch_one hscr
    have hp_fit : p.toNat + sz < 2 ^ 64 := by
      have h0 := hnw (p, List.replicate sz 0) List.mem_cons_self
      dsimp only at h0; rw [List.length_replicate] at h0; exact h0
    exact (U.modOk.fnsOk pre ⟨nm, [i64], [i64], body⟩ post hsplit).2.2 _ m _ _
      (hspec p (arenaMem inBufs) m _ _ hp_fit (arena_region hm)
        fun _ => ⟨#[], ArenaReadsOuts.empty, rfl⟩)

public section

theorem lk2aRcNativeMod_checkAcyclic : lk2aRcNativeMod.checkAcyclic = true := by t_kernel_rfl
theorem lk2aBridgeNativeMod_checkAcyclic : lk2aBridgeNativeMod.checkAcyclic = true := by
  t_kernel_rfl

/-- `ModuleOk` for `lk2aRcNativeMod` derived directly from `lkRuntimeCertMod_moduleOk` (`P1-9`). -/
theorem lk2aRcNativeMod_moduleOk : ModuleOk lk2aRcNativeEnv lk2aRcNativeMod := by
  refine moduleOk_of_lkRuntimeCert_subset_drv lk2aRcNativeMod_checkAcyclic
    (fun f hf => ?_) (by decide) lk2a_rc_bands_native_wf
    (lk2a_rc_bands_native_wp lk2aRcNativeEnv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [lk2aRcSubFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [lkRuntimeCertMod, c0MultiHeapMod, c0_mheap_fns, lkLeanObjCert_fns, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false, or_true, true_or]
  all_goals
    refine lkDriverEnv_has_rt (by decide) ?_
    simp only [lkRuntimeCertSpecs, lkLeanObjCertSpecs, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, or_true, true_or]

/-- `ModuleOk` for `lk2aBridgeNativeMod` derived directly from `lkRuntimeCertMod_moduleOk`. -/
theorem lk2aBridgeNativeMod_moduleOk : ModuleOk lk2aBridgeNativeEnv lk2aBridgeNativeMod := by
  refine moduleOk_of_lkRuntimeCert_subset_drv lk2aBridgeNativeMod_checkAcyclic
    (fun f hf => ?_) (by decide) lk2a_bridge_cont_native_wf
    (lk2a_bridge_cont_native_wp lk2aBridgeNativeEnv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [lk2aBridgeSubFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [lkRuntimeCertMod, leanNatMod, lnLimbPrims, biLimbPrims, biCore_fns, lnCore_fns,
        lkLeanObjCert_fns, lkMpzCert_fns, lkContainersCert_fns, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, or_true, true_or]
  all_goals
    refine lkDriverEnv_has_rt (by decide) ?_
    simp only [lkRuntimeCertSpecs, leanNatSpecs, lnLimbPrimSpecs, biCoreSpecs, lnCoreSpecs,
      lkLeanObjCertSpecs, lkMpzCertSpecs, lkContainersCertSpecs, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, or_true, true_or]

/-- Shared arch-free verified `QbeUnit` for `LK-2a` RC bands (incl. active MT). -/
@[expose] def lk2aRcUnit : QbeUnit := ⟨lk2aRcNativeMod, lk2aRcNativeEnv, lk2aRcNativeMod_moduleOk⟩
/-- Shared arch-free verified `QbeUnit` for `LK-2a` `LkMpz` bridge & containers. -/
@[expose] def lk2aBridgeUnit : QbeUnit :=
  ⟨lk2aBridgeNativeMod, lk2aBridgeNativeEnv, lk2aBridgeNativeMod_moduleOk⟩
@[expose] def rcAbi : NativeAbi := .ofArgs #[.scratchPtr 0] #[2080]
@[expose] def rcDom : NativeDom := nativeArenaDom rcAbi
@[expose] def rcPost : NativePost := fun _ obs => obs.rc = lk2aRcExpected
@[expose] def bridgeAbi : NativeAbi := .ofArgs #[.scratchPtr 0] #[512]
@[expose] def bridgeDom : NativeDom := nativeArenaDom bridgeAbi
@[expose] def bridgePost : NativePost := fun _ obs => obs.rc = lk2aBridgeExpected

theorem rc_callSpec : QbeCallSpec lk2aRcUnit "lk2a_rc_bands_native" rcAbi rcDom rcPost :=
  scratch_callSpec (U := lk2aRcUnit) (drv := lk2a_rc_bands_native) (sz := 2080)
    (exp := lk2aRcExpected) (by simp [lk2aRcUnit, lk2aRcNativeMod]) rfl rfl
    fun p R m Q X hfit hm hQ => by
      dsimp only [lk2aRcUnit, lk2aRcNativeEnv, lkDriverEnv, lk2a_rc_bands_native]
      exact (Env.override_pos List.mem_cons_self).mpr (Or.inl ⟨⟨rfl, rfl, rfl⟩, ⟨R, hfit, hm, hQ⟩⟩)

theorem bridge_callSpec :
    QbeCallSpec lk2aBridgeUnit "lk2a_bridge_cont_native" bridgeAbi bridgeDom bridgePost :=
  scratch_callSpec (U := lk2aBridgeUnit) (drv := lk2a_bridge_cont_native) (sz := 512)
    (exp := lk2aBridgeExpected) (by simp [lk2aBridgeUnit, lk2aBridgeNativeMod]) rfl rfl
    fun p R m Q X hfit hm hQ => by
      dsimp only [lk2aBridgeUnit, lk2aBridgeNativeEnv, lkDriverEnv, lk2a_bridge_cont_native]
      exact (Env.override_pos List.mem_cons_self).mpr (Or.inl ⟨⟨rfl, rfl, rfl⟩, ⟨R, hfit, hm, hQ⟩⟩)

@[expose] def rcProc : NativeProc :=
  { unit := lk2aRcUnit, fn := "lk2a_rc_bands_native", abi := rcAbi,
    dom := rcDom, post := rcPost, spec := rc_callSpec }
@[expose] def bridgeProc : NativeProc :=
  { unit := lk2aBridgeUnit, fn := "lk2a_bridge_cont_native", abi := bridgeAbi,
    dom := bridgeDom, post := bridgePost, spec := bridge_callSpec }
theorem rcDom_empty : rcDom #[] = true := rfl
theorem bridgeDom_empty : bridgeDom #[] = true := rfl

end

/-! ## 5. Complete `<= std3` Axiom Hygiene Guards (100% of Exported Theorems, `P2-7`) -/

#assert_std3 lkRuntimeCert
#assert_std3 lkRuntimeCertMod_moduleOk
#assert_std3 nv_lk_rc_bands_and_persist_noop
#assert_std3 nv_lk_mpz_boundary_and_rb_empty
#assert_std3 nv_lk_mt_active_rc_roundtrip
#assert_std3 lk2aRcNativeMod_moduleOk
#assert_std3 lk2aBridgeNativeMod_moduleOk
#assert_std3 rc_callSpec
#assert_std3 bridge_callSpec

-- Exhaustive `<= std3` check over EVERY public theorem exported by this module (`P2-7`).
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  for (nm, ci) in env.constants.map₂ do
    if let .thmInfo _ := ci then
      if !Lean.isPrivateName nm then
        LeanQbe.T.Native.Std3Guard.checkDeclStd3 nm
        checked := checked + 1
  if checked < 60 then
    throwError "expected >= 60 public Cert theorems checked for std3, got {checked}"

end LeanQbe.T.Examples.LeanKernel.Runtime.Cert
