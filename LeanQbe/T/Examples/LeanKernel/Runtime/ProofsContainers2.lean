/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Additional Container Mutator & Prober WP Proofs (`Runtime/ProofsContainers2.lean`)

Split out of `Runtime/Cert.lean` to keep `Cert.lean` compact and share helpers across
`ProofsLeanObj2`, `ProofsHashMap`, and `ProofsRbMap`:
- `lk_rb_mk_node_wp`, `lk_pset_clear_wp`, `lk_pset_contains_wp`,
  `lk_rcache16_insert_wp`, `lk_rcache16_clear_wp`.
- Reusable two-zone helpers `lkTwoZone_update_ctor3_u64` and `lkHasDelCap_of_eq_subheap`.
-/

set_option autoImplicit false
set_option Elab.async false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open scoped LeanQbe.T.FC

/-! ## 0. Additional Certified Container Mutators & Probers (`P1-10`) -/

public theorem lkTwoZone_update_ctor3_u64 {rt p a0 a1 a2 : BitVec 64} {hdr : LeanObjHdr}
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

theorem lkHasDelCap_of_eq_subheap {rt : BitVec 64} {H : LkHeapMap}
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

end LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
