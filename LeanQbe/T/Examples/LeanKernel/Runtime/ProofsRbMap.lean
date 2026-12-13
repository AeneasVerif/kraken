/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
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
# Persistent Red-Black Map Mutator & Invariant Proofs (`Runtime/ProofsRbMap.lean`)

`Γ`-parametric FrameCalc WP soundness certificates (`framecalc.check true`, `<= std3`) for
`Runtime/RbMap.lean`: `lk_rb_make_black` (FBIP root blackening), `lk_rb_balance` (4-case Okasaki
balance over `LkTwoZoneExtInv`), `lk_rb_check_inv` (iterative DFS invariant checker), and
`lk_rb_insert` (persistent path-copying Okasaki insertion realizing `rbInsertModel`).
-/

set_option autoImplicit false
set_option Elab.async false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.Runtime.ProofsRbMap

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanObj RbMap Spec ProofsLeanObj ProofsLeanObjDec ProofsContainers
open ProofsContainers2 ProofsTwoZoneExt
open scoped LeanQbe.T.FC

/-! ## 1. Pure Helpers, Two-Zone Focusing & `LkDecReady0` Bridges -/

private theorem rbNode_off0 : ((0 : BitVec 32).setWidth 64 <<< 3) = 0#64 := by decide
private theorem rbNode_off1 :
    (8#64 : BitVec 64) + ((1 : BitVec 32).setWidth 64 <<< 3) = 16#64 := by decide
private theorem rbNode_off2 :
    (8#64 : BitVec 64) + ((2 : BitVec 32).setWidth 64 <<< 3) = 24#64 := by decide
private theorem rbNode_offK : (8#64 : BitVec 64) + (24 : BitVec 32).setWidth 64 = 32#64 := by decide

private abbrev op2 {rs : List Ty} (c : OpCode [i64, i64] rs) (a b : Arg Val i64) : Op Val rs :=
  { sig := [i64, i64], code := c, args := (a, b, ()) }

private abbrev op32 {rs : List Ty} (c : OpCode [i32, i32] rs) (a b : Arg Val i32) : Op Val rs :=
  { sig := [i32, i32], code := c, args := (a, b, ()) }

private theorem bv8_setWidth32_eq_zero_iff (t : BitVec 8) :
    t.setWidth 32 = 0#32 ↔ t = 0#8 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have htn := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := t.isLt; omega)] at htn
    exact htn
  · rintro rfl; decide

private theorem lkTwoZone_focus_hdr_rw {rt p : BitVec 64} {eo : LkHeapObj} {hdr' : LeanObjHdr}
    {H_heap : LkHeapMap} {H_persist : LkPersistMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hHp : H_heap p = some eo) (hrc' : hdr'.rc ≠ 0#32) (hwf' : eo.pay.Wf hdr' eo.cap)
    (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m) :
    ∃ G : Mem 64 → Prop, p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      (LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ G) m ∧
      ∀ m', (LeanObjHdr.bytesRep.atPtr p hdr' ⋆ G) m' →
        (∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m') ∧
        (LkTwoZoneInv rt (H_heap.insert p { eo with hdr := hdr' }) H_persist ⋆ F) m' := by
  rcases sep_pure_l.mp (lkTwoZoneInv_to_extEmpty hm) with ⟨hdisjHP, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
    (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 AllocMap.empty 0 ⋆
      (LkPersistMem H_persist ⋆ F)) m)
  have hp_mem : p ∈ w.addrs := (w.domH p).mp ⟨eo, hHp⟩
  have hwf_p := w.objWf p eo (Or.inl hHp)
  dsimp only [LkZoneCoreData.mem] at hmW
  rw [lkHeapObjsMem_split_mem H_heap w.nd hp_mem hHp] at hmW; unfold LkHeapObj.atPtr at hmW
  let Frame := eo.pay.atPtr p eo.cap ⋆ MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
    lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H_heap (w.addrs.erase p) ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F
  refine ⟨Frame, hwf_p.1, hwf_p.2.1, sep_cast hmW (by dsimp only [Frame]; ac_rfl), fun m' hm' => ?_⟩
  have hcap_pres : ∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m' := by
    intro c ⟨cap, hld, hle⟩
    have hld1 := lkRtMetaMem_load_delCap (by framecalc using hmW :
      (lkRtMetaMem rt w.rm ⋆ _) m)
    have hld2 := lkRtMetaMem_load_delCap (by dsimp only [Frame] at hm'; framecalc using hm' :
      (lkRtMetaMem rt w.rm ⋆ _) m')
    rw [hld1] at hld; cases hld; exact ⟨_, hld2, hle⟩
  let eo' : LkHeapObj := { eo with hdr := hdr' }; let H' := H_heap.insert p eo'
  have hcongr := lkHeapObjsMem_congr (w.addrs.erase p) fun q hq =>
    (lkHeapMap_insert_ne H_heap (ne_of_mem_erase_nodup w.nd hq) eo').symm
  let w' : LkZoneCoreData rt H' [] LkHeapMap.empty 0 AllocMap.empty 0 :=
    { w with
      disjHQ := fun _ => Or.inr rfl,
      domH := fun q => by
        by_cases hqp : q = p
        · subst hqp; exact ⟨fun _ => hp_mem, fun _ => ⟨eo', lkHeapMap_insert_self _ _ _⟩⟩
        · dsimp only [H']; rw [lkHeapMap_insert_ne _ hqp]; exact w.domH q,
      objWf := fun q o hqo => by
        rcases hqo with h1 | h2
        · by_cases hqp : q = p
          · subst hqp; dsimp only [H'] at h1; rw [lkHeapMap_insert_self, Option.some.injEq] at h1
            subst h1
            exact ⟨hwf_p.1, hwf_p.2.1, hwf_p.2.2.1, hrc', hwf_p.2.2.2.2.1, hwf', hwf_p.2.2.2.2.2.2⟩
          · dsimp only [H'] at h1; rw [lkHeapMap_insert_ne _ hqp] at h1
            exact w.objWf q o (Or.inl h1)
        · exact w.objWf q o (Or.inr h2),
      liveDom := fun q => by
        rw [w.liveDom q]; refine or5_congr Iff.rfl Iff.rfl Iff.rfl Iff.rfl ⟨?_, ?_⟩ <;>
        rintro ⟨r, o, lc, h1 | h2, hmb⟩
        · by_cases hrp : r = p
          · subst hrp; rw [hHp, Option.some.injEq] at h1; subst h1
            exact ⟨r, eo', lc, Or.inl (lkHeapMap_insert_self _ _ _), hmb⟩
          · exact ⟨r, o, lc, Or.inl (by dsimp only [H']; rw [lkHeapMap_insert_ne _ hrp]; exact h1),
              hmb⟩
        · exact ⟨r, o, lc, Or.inr h2, hmb⟩
        · by_cases hrp : r = p
          · subst hrp; dsimp only [H'] at h1; rw [lkHeapMap_insert_self, Option.some.injEq] at h1
            subst h1; exact ⟨r, eo, lc, Or.inl hHp, hmb⟩
          · dsimp only [H'] at h1; rw [lkHeapMap_insert_ne _ hrp] at h1
            exact ⟨r, o, lc, Or.inl h1, hmb⟩
        · exact ⟨r, o, lc, Or.inr h2, hmb⟩ }
  refine ⟨hcap_pres, lkTwoZoneExt_empty_to_inv (sep_pure_l.mpr ⟨fun q => by
    by_cases hqp : q = p
    · subst hqp; exact Or.inr ((hdisjHP q).resolve_left (by simp [hHp]))
    · rw [lkHeapMap_insert_ne _ hqp]; exact hdisjHP q,
    sep_cast (lkZoneCore_pack w' (F := LkPersistMem H_persist ⋆ F) (by
      dsimp only [LkZoneCoreData.mem, w']
      rw [lkHeapObjsMem_split_mem H' w.nd hp_mem (lkHeapMap_insert_self _ _ _), ← hcongr]
      unfold LkHeapObj.atPtr; dsimp only [Frame] at hm'
      exact sep_cast hm' (by ac_rfl))) (by ac_rfl)⟩)⟩

private theorem lkTwoZoneExt_hasDelCap_zero {rt : BitVec 64} {H_heap : LkHeapMap}
    {H_persist : LkPersistMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m) : LkHasDelCap rt 0 m := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
    (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆ F)) m)
  exact ⟨BitVec.ofNat 64 w.rm.delCap, lkRtMetaMem_load_delCap
    (by dsimp only [LkZoneCoreData.mem] at hmW; framecalc using hmW :
      (lkRtMetaMem rt w.rm ⋆ _) m), Nat.zero_le _⟩

private theorem lkTwoZoneExt_focus_rbNode {rt p l r v k : BitVec 64} {eo : LkHeapObj}
    {H_heap : LkHeapMap} {H_persist : LkPersistMap} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} (hHp : H_heap p = some eo)
    (hpay : eo.pay = .ctor [l, r, v] (scalarToBytes i64 k))
    (hm : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ eo.hdr.rc ≠ 0#32 ∧ eo.pay.Wf eo.hdr eo.cap ∧
    ∃ G : Mem 64 → Prop, (LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ cell64 (p + 8#64) l ⋆
      cell64 (p + 16#64) r ⋆ cell64 (p + 24#64) v ⋆ cell64 (p + 32#64) k ⋆ G) m := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
    (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆ F)) m)
  have hp_mem : p ∈ w.addrs := (w.domH p).mp ⟨eo, hHp⟩
  have hwf_p := w.objWf p eo (Or.inl hHp); dsimp only [LkZoneCoreData.mem] at hmW
  rw [lkHeapObjsMem_split_mem H_heap w.nd hp_mem hHp] at hmW
  unfold LkHeapObj.atPtr at hmW; rw [hpay] at hmW
  dsimp only [LkObjPayload.atPtr, List.length_cons, List.length_nil] at hmW
  rw [array64_cons, array64_cons, array64_cons, array64_nil,
    BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
    BitVec.add_assoc, show (16#64 : BitVec 64) + 8 = 24#64 by decide,
    show BitVec.ofNat 64 (8 + 3 * 8) = 32#64 by decide, bytes_scalarToBytes_i64] at hmW
  refine ⟨hwf_p.1, hwf_p.2.1, hwf_p.2.2.2.1, hwf_p.2.2.2.2.2.1,
    region (p + BitVec.ofNat 64 (8 + 3 * 8 + (scalarToBytes i64 k).length))
      (eo.cap - (8 + 3 * 8 + (scalarToBytes i64 k).length)) ⋆ MultiHeapInv rt w.regs w.live ⋆
    lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H_heap (w.addrs.erase p) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem H_persist ⋆ F, by framecalc using hmW⟩

private theorem lkTwoZoneExt_focus_hdr_ro {rt p : BitVec 64} {eo : LkHeapObj}
    {H_heap : LkHeapMap} {H_persist : LkPersistMap} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} (hHp : H_heap p = some eo)
    (hm : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ G : Mem 64 → Prop, (LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ G) m := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (sep_cast hm1 (by ac_rfl) :
    (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem H_persist ⋆ F)) m)
  have hp_mem : p ∈ w.addrs := (w.domH p).mp ⟨eo, hHp⟩
  have hwf_p := w.objWf p eo (Or.inl hHp); dsimp only [LkZoneCoreData.mem] at hmW
  rw [lkHeapObjsMem_split_mem H_heap w.nd hp_mem hHp] at hmW; unfold LkHeapObj.atPtr at hmW
  exact ⟨hwf_p.1, hwf_p.2.1, _, by framecalc using hmW⟩

private theorem lkTwoZoneExt_focus_persist_hdr_ro {rt p : BitVec 64} {po : LkPersistObj}
    {H_heap : LkHeapMap} {H_persist : LkPersistMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hPp : H_persist p = some po) (hm : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ G : Mem 64 → Prop, (LeanObjHdr.bytesRep.atPtr p po.hdr ⋆ G) m := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨h1, h2, _, G, hmG, _⟩ := lkPersistMem_open hPp
    (sep_cast hm1 (by ac_rfl) : (LkPersistMem H_persist ⋆
      (LkZoneCoreInv rt H_heap [] LkHeapMap.empty 0 ext 0 ⋆ F)) m)
  exact ⟨h1, h2, G, hmG⟩

private theorem lkCtorGetSpec_of_rb0 {rt p l r v k : BitVec 64} {eo : LkHeapObj}
    {H : LkHeapMap} {P : LkPersistMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hHp : H p = some eo)
    (hpay : eo.pay = .ctor [l, r, v] (scalarToBytes i64 k))
    (hm : (LkTwoZoneExtInv rt H P ext ⋆ F) m) (hQ : Q (l, ()) m) :
    lkCtorGetSpec (p, (0 : BitVec 32), ()) m Q X :=
  let ⟨_, _, _, _, G, hmG⟩ := lkTwoZoneExt_focus_rbNode hHp hpay hm
  ⟨l, LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ cell64 (p + 16#64) r ⋆
    cell64 (p + 24#64) v ⋆ cell64 (p + 32#64) k ⋆ G,
    by rw [rbNode_off0, BitVec.add_zero]; framecalc using hmG, hQ⟩

private theorem lkCtorGetSpec_of_rb1 {rt p l r v k : BitVec 64} {eo : LkHeapObj}
    {H : LkHeapMap} {P : LkPersistMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hHp : H p = some eo)
    (hpay : eo.pay = .ctor [l, r, v] (scalarToBytes i64 k))
    (hm : (LkTwoZoneExtInv rt H P ext ⋆ F) m) (hQ : Q (r, ()) m) :
    lkCtorGetSpec (p, (1 : BitVec 32), ()) m Q X :=
  let ⟨_, _, _, _, G, hmG⟩ := lkTwoZoneExt_focus_rbNode hHp hpay hm
  ⟨r, LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ cell64 (p + 8#64) l ⋆
    cell64 (p + 24#64) v ⋆ cell64 (p + 32#64) k ⋆ G,
    by rw [BitVec.add_assoc, rbNode_off1]; framecalc using hmG, hQ⟩

private theorem lkCtorGetSpec_of_rb2 {rt p l r v k : BitVec 64} {eo : LkHeapObj}
    {H : LkHeapMap} {P : LkPersistMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hHp : H p = some eo)
    (hpay : eo.pay = .ctor [l, r, v] (scalarToBytes i64 k))
    (hm : (LkTwoZoneExtInv rt H P ext ⋆ F) m) (hQ : Q (v, ()) m) :
    lkCtorGetSpec (p, (2 : BitVec 32), ()) m Q X :=
  let ⟨_, _, _, _, G, hmG⟩ := lkTwoZoneExt_focus_rbNode hHp hpay hm
  ⟨v, LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ cell64 (p + 8#64) l ⋆
    cell64 (p + 16#64) r ⋆ cell64 (p + 32#64) k ⋆ G,
    by rw [BitVec.add_assoc, rbNode_off2]; framecalc using hmG, hQ⟩

private theorem lkCtorGetU64Spec_of_rb {rt p l r v k : BitVec 64} {eo : LkHeapObj}
    {H : LkHeapMap} {P : LkPersistMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hHp : H p = some eo)
    (hpay : eo.pay = .ctor [l, r, v] (scalarToBytes i64 k))
    (hm : (LkTwoZoneExtInv rt H P ext ⋆ F) m) (hQ : Q (k, ()) m) :
    lkCtorGetU64Spec (p, (24 : BitVec 32), ()) m Q X :=
  let ⟨_, _, _, _, G, hmG⟩ := lkTwoZoneExt_focus_rbNode hHp hpay hm
  ⟨k, LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ cell64 (p + 8#64) l ⋆
    cell64 (p + 16#64) r ⋆ cell64 (p + 24#64) v ⋆ G,
    by rw [BitVec.add_assoc, rbNode_offK]; framecalc using hmG, hQ⟩

public section

/-- Canonical RB-node `LkHeapObj` constructor (`LkCtor(col, 3, 8)`). -/
abbrev lkRbNodeObj (col cap : Nat) (l r v k : BitVec 64) : LkHeapObj :=
  { hdr := lkMkCtorHdr col 3 8, cap := cap, pay := .ctor [l, r, v] (scalarToBytes i64 k) }

/-- `lk_dec(rt, p)` readiness requiring only `LkHasDelCap rt 0` (always available under
`LkTwoZoneInv`), i.e., null/scalar/persistent, non-freeing shared/sticky, or depth-0 drop. -/
@[expose] def LkDecReady0 (H_persist : LkPersistMap)
    (H : LkHeapMap) (p : BitVec 64) (H' : LkHeapMap) : Prop :=
  if p = 0#64 ∨ isTaggedScalar p = true then H' = H
  else match H p with
  | none => H' = H ∧ ∃ po, H_persist p = some po
  | some eo =>
    if lkRcIsLastRef eo.hdr.rc = true then
      LkWorklistDrop H_persist p eo (H.erase p) [] LkHeapMap.empty 0 H'
    else H' = H.decSharedAt p

/-- Chained `LkDecReady0` across a list of pointers dropped left-to-right. -/
@[expose] def LkDecSeq0 (H_persist : LkPersistMap) :
    LkHeapMap → List (BitVec 64) → LkHeapMap → Prop
  | H, [], H' => H' = H
  | H, p :: ps, H' => ∃ H1, LkDecReady0 H_persist H p H1 ∧ LkDecSeq0 H_persist H1 ps H'

/-- Packaged 3-argument OOM readiness matching `lkRbMkNodeSpec`. -/
@[expose] def LkMkNodeReady (rt : BitVec 64) (H_persist : LkPersistMap)
    (H : LkHeapMap) (left right val : BitVec 64) (H_oom : LkHeapMap) (m : Mem 64) : Prop :=
  ∃ H1 H2,
    LkDecReady rt H_persist H left H1 m ∧
    (∀ m1, (∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m1) →
      LkDecReady rt H_persist H1 right H2 m1) ∧
    (∀ m2, (∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m2) →
      LkDecReady rt H_persist H2 val H_oom m2)

theorem lkDecReady_of_ready0 {rt p : BitVec 64} {H_persist : LkPersistMap}
    {H H' : LkHeapMap} {m : Mem 64} (h0 : LkDecReady0 H_persist H p H')
    (hcap0 : LkHasDelCap rt 0 m) : LkDecReady rt H_persist H p H' m := by
  unfold LkDecReady0 at h0; unfold LkDecReady
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · simp only [hskip, ↓reduceIte] at h0 ⊢; exact h0
  · simp only [hskip, ↓reduceIte] at h0 ⊢
    cases hHp : H p with
    | none => rw [hHp] at h0; exact h0
    | some eo =>
      rw [hHp] at h0
      by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
      · simp only [hlast, ↓reduceIte] at h0 ⊢; exact ⟨0, hcap0, h0⟩
      · simp only [hlast] at h0 ⊢; exact h0

theorem lkMkNodeReady_mono {rt l r v : BitVec 64} {H_persist : LkPersistMap}
    {H H_oom : LkHeapMap} {m m' : Mem 64}
    (hc : ∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m')
    (hr : LkMkNodeReady rt H_persist H l r v H_oom m) :
    LkMkNodeReady rt H_persist H l r v H_oom m' :=
  let ⟨H1, H2, hd1, hd2, hd3⟩ := hr
  ⟨H1, H2, lkDecReady_mono hc hd1, fun m1 h1 => hd2 m1 (fun c h => h1 c (hc c h)),
    fun m2 h2 => hd3 m2 (fun c h => h2 c (hc c h))⟩

theorem lkMkNodeReady_of_seq0 {rt l r v : BitVec 64} {H_persist : LkPersistMap}
    {H H_oom : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hseq : LkDecSeq0 H_persist H [l, r, v] H_oom)
    (hm : (LkTwoZoneExtInv rt H H_persist ext ⋆ F) m) :
    LkMkNodeReady rt H_persist H l r v H_oom m := by
  rcases hseq with ⟨H1, h1, H2, h2, H3, h3, rfl⟩
  have hcap0 := lkTwoZoneExt_hasDelCap_zero hm
  exact ⟨H1, H2, lkDecReady_of_ready0 h1 hcap0,
    fun _ hc1 => lkDecReady_of_ready0 h2 (hc1 0 hcap0),
    fun _ hc2 => lkDecReady_of_ready0 h3 (hc2 0 hcap0)⟩

/-! ## 2. `lk_rb_make_black` Specification & WP Proof -/

/-- Pure root blackening matching `lk_rb_make_black`. -/
@[expose] def RbTree.makeBlack : RbTree → RbTree
  | .empty => .empty
  | .node _ l k v r => .node false l k v r

/-- `lk_rb_make_black(rt, t)`: FBIP root blackening over `LkTwoZoneInv`.
- Null/scalar or already-black (`tag = 0`): returns `t` with memory untouched.
- Exclusive red node (`rc = 1`): mutates `tag := 0` in place and returns `t`.
- Shared/MT red node: increments `(l, r, v)`, allocates a fresh black `LkCtor(0, 3, 8)` via
  `lk_rb_mk_node`, and drops `t` via `lk_dec` (with zero-leak OOM rollback on `n = 0`). -/
@[expose] def lkRbMakeBlackSpec : Spec [i64, i64] [i64] :=
  fun (rt, t, ()) m Q _ =>
    if t = 0#64 ∨ isTaggedScalar t = true then Q (t, ()) m
    else
      ∃ (H_heap : LkHeapMap) (H_persist : LkPersistMap) (eo : LkHeapObj)
        (l r v k : BitVec 64) (F : Mem 64 → Prop),
        H_heap t = some eo ∧ eo.pay = .ctor [l, r, v] (scalarToBytes i64 k) ∧
        (LkTwoZoneInv rt H_heap H_persist ⋆ F) m ∧
        if eo.hdr.tag = 0#8 then Q (t, ()) m
        else if lkRcIsExcl eo.hdr.rc = true then
          ∀ m', (∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m') →
            (LkTwoZoneInv rt (H_heap.insert t { eo with hdr := { eo.hdr with tag := 0#8 } })
              H_persist ⋆ F) m' → Q (t, ()) m'
        else
          let H1 := lkTwoZoneShareStep H_heap l; let H2 := lkTwoZoneShareStep H1 r
          let H3 := lkTwoZoneShareStep H2 v
          ∃ (H_mkOom H_oom H_ok : LkHeapMap),
            LkTwoZoneWf H_persist H_heap l ∧ LkTwoZoneWf H_persist H1 r ∧
            LkTwoZoneWf H_persist H2 v ∧ LkMkNodeReady rt H_persist H3 l r v H_mkOom m ∧
            LkDecReady0 H_persist H_mkOom t H_oom ∧
            (∀ n cap, n ≠ 0#64 → isTaggedScalar n = false → H3 n = none → H_persist n = none →
              lkCtorAlignedSize 3 8 ≤ cap →
              let eoNew := lkRbNodeObj 0 cap l r v k
              LkDecReady0 H_persist (H3.insert n eoNew) t (H_ok.insert n eoNew)) ∧
            ∀ n m', ((n = 0#64 ∧ (LkTwoZoneInv rt H_oom H_persist ⋆ F) m') ∨
              (n ≠ 0#64 ∧ isTaggedScalar n = false ∧ H3 n = none ∧ H_persist n = none ∧
                ∃ cap, lkCtorAlignedSize 3 8 ≤ cap ∧
                  (LkTwoZoneInv rt (H_ok.insert n (lkRbNodeObj 0 cap l r v k)) H_persist ⋆ F) m')) →
              Q (n, ()) m'

theorem lk_rb_make_black_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec)
    (hSetTag : Γ.Has "lk_ctor_set_tag" lkCtorSetTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMkNode : Γ.Has "lk_rb_mk_node" lkRbMkNodeSpec) (hDec : Γ.Has "lk_dec" lkDecSpec) :
    ∀ xs m Q X, lkRbMakeBlackSpec xs m Q X → Func.wp Γ lk_rb_make_black.body xs m Q X := by
  rintro ⟨rt, t, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, lk_rb_make_black, lk_rb_make_black_body]; unfold lkRbMakeBlackSpec at hspec
  by_cases ht0 : t = 0#64
  · subst ht0; simp only [true_or, ↓reduceIte] at hspec; sym => fsteps
  by_cases hsc : isTaggedScalar t = true
  · have hand := (isTaggedScalar_iff_and1_ne t).mp hsc
    simp only [hsc, or_true, ↓reduceIte] at hspec; sym => fsteps
  have hsf := Bool.eq_false_iff.mpr hsc
  have hand := (isTaggedScalar_false_iff_and1_eq t).mp hsf
  have hnskip : ¬ (t = 0#64 ∨ isTaggedScalar t = true) := fun h => h.elim ht0 hsc
  simp only [hnskip, ↓reduceIte] at hspec
  rcases hspec with ⟨H_heap, H_persist, eo, l, r, v, k, F, hHt, hpay, hm, hbr⟩
  have hmExt := lkTwoZoneInv_to_extEmpty hm
  obtain ⟨_, _, hrc0, hwf0, G0, hmG0⟩ := lkTwoZoneExt_focus_rbNode hHt hpay hmExt
  refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp [ht0] at ht, fun _ =>
    FC.Head.head_wp_and rfl rfl (FC.Head.head_wp_cmp_ne rfl rfl
      ⟨fun ht => by simp [hand] at ht, fun _ => ?_⟩)⟩
  apply wp_call_of_spec; refine hTag _ _ _ _ ?_; dsimp only [lkObjTagSpec, vals, Arg.val]
  simp only [hsf, Bool.false_eq_true, ↓reduceIte]
  refine ⟨eo.hdr, cell64 (t + 8#64) l ⋆ cell64 (t + 16#64) r ⋆
    cell64 (t + 24#64) v ⋆ cell64 (t + 32#64) k ⋆ G0, by framecalc using hmG0, ?_⟩
  by_cases hblk : eo.hdr.tag = 0#8
  · have ht32 := (bv8_setWidth32_eq_zero_iff eo.hdr.tag).mpr hblk
    simp only [hblk, ↓reduceIte] at hbr
    exact FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ => hbr, fun hf => by simp [ht32] at hf⟩
  have ht32 : eo.hdr.tag.setWidth 32 ≠ 0#32 :=
    fun heq => hblk ((bv8_setWidth32_eq_zero_iff eo.hdr.tag).mp heq)
  simp only [hblk, ↓reduceIte] at hbr
  refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp [ht32] at ht, fun _ => ?_⟩
  apply wp_call_of_spec; refine hExcl _ _ _ _ ?_
  dsimp only [lkIsExclusiveSpec, vals, Arg.val]; simp only [hnskip, ↓reduceIte]
  refine ⟨eo.hdr, cell64 (t + 8#64) l ⋆ cell64 (t + 16#64) r ⋆
    cell64 (t + 24#64) v ⋆ cell64 (t + 32#64) k ⋆ G0, by framecalc using hmG0, ?_⟩
  by_cases hexcl : lkRcIsExcl eo.hdr.rc = true
  · simp only [hexcl, ↓reduceIte] at hbr ⊢
    have hwf_blk : eo.pay.Wf { eo.hdr with tag := 0#8 } eo.cap := by
      rw [hpay] at hwf0 ⊢; exact ⟨by unfold lkMaxCtorTag; dsimp only; decide, hwf0.2⟩
    obtain ⟨Gh, _, _, hmGh, hClose⟩ :=
      lkTwoZone_focus_hdr_rw (hdr' := { eo.hdr with tag := 0#8 }) hHt hrc0 hwf_blk hm
    refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
    apply wp_call_of_spec; refine hSetTag _ _ _ _ ?_; dsimp only [lkCtorSetTagSpec, vals, Arg.val]
    rw [ite_eq_right (by unfold lkMaxCtorTag; decide)]
    exact ⟨eo.hdr, Gh, hmGh, fun m1 hm1 => let ⟨hc1, hm1'⟩ := hClose m1 hm1; hbr m1 hc1 hm1'⟩
  simp only [Bool.eq_false_iff.mpr hexcl, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
  rcases hbr with ⟨H_mkOom, H_oom, H_ok, hwfL, hwfR, hwfV, hmkR, hdOom, hdOk, hQ⟩
  refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun ht => by simp at ht, fun _ => ?_⟩
  apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb0 hHt hpay hmExt ?_)
  apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb1 hHt hpay hmExt ?_)
  apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb2 hHt hpay hmExt ?_)
  apply wp_call_of_spec; refine hGetU64 _ _ _ _ (lkCtorGetU64Spec_of_rb hHt hpay hmExt ?_)
  apply wp_call_of_spec; refine hInc _ _ _ _ (lkIncSpec_twoZone hwfL hm fun m1 hc1 hm1 => ?_)
  apply wp_call_of_spec; refine hInc _ _ _ _ (lkIncSpec_twoZone hwfR hm1 fun m2 hc2 hm2 => ?_)
  apply wp_call_of_spec; refine hInc _ _ _ _ (lkIncSpec_twoZone hwfV hm2 fun m3 hc3 hm3 => ?_)
  have hc13 : ∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m3 := fun c h => hc3 c (hc2 c (hc1 c h))
  rcases lkMkNodeReady_mono hc13 hmkR with ⟨H1d, H2d, hdL, hdR, hdV⟩
  apply wp_call_of_spec; refine hMkNode _ _ _ _ ⟨_, H1d, H2d, H_mkOom, H_persist, F,
    by unfold lkMaxCtorTag; decide, hdL, hdR, hdV, hm3, fun n m4 hres => ?_⟩
  rcases hres with ⟨rfl, hm4⟩ | ⟨hn0, hnsc, hHn, hPn, cap, hcapLe, hm4⟩
  · apply wp_call_of_spec; refine hDec _ _ _ _ (lkDecSpec_of_ready (lkDecReady_of_ready0 hdOom
      (LkTwoZoneInv.hasDelCap_zero hm4)) hm4 fun _ m5 _ hm5 => hQ 0#64 m5 (Or.inl ⟨rfl, hm5⟩))
  · apply wp_call_of_spec; refine hDec _ _ _ _ (lkDecSpec_of_ready
      (lkDecReady_of_ready0 (hdOk n cap hn0 hnsc hHn hPn hcapLe) (LkTwoZoneInv.hasDelCap_zero hm4))
      hm4 fun _ m5 _ hm5 => hQ n m5 (Or.inr ⟨hn0, hnsc, hHn, hPn, cap, hcapLe, hm5⟩))

theorem lkRbMakeBlackSpec_xfree : lkRbMakeBlackSpec.XFree := by xfree

end

/-! ## 3. `lk_rb_balance` Specification & WP Proof -/

public section

/-- Pure functional 4-case Okasaki balance matching `lk_rb_balance`. -/
@[expose] def RbTree.balance (isRed : Bool) (l : RbTree) (k v : BitVec 64) (r : RbTree) :
    RbTree :=
  match isRed, l, r with
  | false, .node true (.node true a x xv b) y yv c, r =>
      .node true (.node false a x xv b) y yv (.node false c k v r)
  | false, .node true a x xv (.node true b y yv c), r =>
      .node true (.node false a x xv b) y yv (.node false c k v r)
  | false, l, .node true (.node true b y yv c) z zv d =>
      .node true (.node false l k v b) y yv (.node false c z zv d)
  | false, l, .node true b y yv (.node true c z zv d) =>
      .node true (.node false l k v b) y yv (.node false c z zv d)
  | isRed, l, r => .node isRed l k v r

/-- Pointer `p` is a valid RB handle that is NOT a red heap node (`lk_rb_is_red(p) == 0`). -/
@[expose] def LkRbNotRed (H : LkHeapMap) (P : LkPersistMap) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨
  (∃ eo, H p = some eo ∧ eo.hdr.tag ≠ 1#8) ∨
  (∃ po, P p = some po ∧ po.hdr.tag ≠ 1#8)

/-- Pointer `p` is a red RB `LkCtor(1, 3, 8)` node in `H` storing `(l, r, v, k)`. -/
@[expose] def LkRbRedNode (H : LkHeapMap) (p l r v k : BitVec 64) : Prop :=
  ∃ eo, H p = some eo ∧ eo.hdr.tag = 1#8 ∧ eo.pay = .ctor [l, r, v] (scalarToBytes i64 k)

/-- Subtree handle `p` has no red-red violation at its root (`lk_rb_is_red` check fails for `p` or
both children). -/
@[expose] def LkRbNoRedRed (H : LkHeapMap) (P : LkPersistMap) (p : BitVec 64) : Prop :=
  LkRbNotRed H P p ∨
  ∃ c0 c1 cv ck, LkRbRedNode H p c0 c1 cv ck ∧ LkRbNotRed H P c0 ∧ LkRbNotRed H P c1

/-- Unified 3-node Okasaki rotation plan shared across `LL`, `LR`, `RL`, and `RR`. -/
structure LkRbRotPlan where
  p1 : BitVec 64
  p2 : BitVec 64
  p3 : BitVec 64
  p4 : BitVec 64
  p5 : BitVec 64
  drop : BitVec 64
  la : BitVec 64
  lb : BitVec 64
  lx : BitVec 64
  lxv : BitVec 64
  d1 : BitVec 64
  d2 : BitVec 64
  d3 : BitVec 64
  d4 : BitVec 64
  ra : BitVec 64
  rb : BitVec 64
  rx : BitVec 64
  rxv : BitVec 64
  yk : BitVec 64
  yv : BitVec 64
  deriving DecidableEq, Repr

/-- Mutable heap after `5` sequential `lk_inc` steps. -/
@[expose] def lkInc5Heap (H : LkHeapMap) (p1 p2 p3 p4 p5 : BitVec 64) : LkHeapMap :=
  lkTwoZoneShareStep (lkTwoZoneShareStep (lkTwoZoneShareStep
    (lkTwoZoneShareStep (lkTwoZoneShareStep H p1) p2) p3) p4) p5

/-- Well-formedness of `5` sequential `lk_inc` targets over `(H, P)`. -/
@[expose] def LkTwoZoneWf5 (P : LkPersistMap) (H : LkHeapMap) (p1 p2 p3 p4 p5 : BitVec 64) : Prop :=
  let H1 := lkTwoZoneShareStep H p1; let H2 := lkTwoZoneShareStep H1 p2
  let H3 := lkTwoZoneShareStep H2 p3; let H4 := lkTwoZoneShareStep H3 p4
  LkTwoZoneWf P H p1 ∧ LkTwoZoneWf P H1 p2 ∧ LkTwoZoneWf P H2 p3 ∧
  LkTwoZoneWf P H3 p4 ∧ LkTwoZoneWf P H4 p5

/-- Readiness precondition for a 3-node Okasaki rotation plan `pl` with zero-leak OOM cleanup. -/
@[expose] def LkRbRotReady (rt : BitVec 64) (P : LkPersistMap) (H_heap H6 : LkHeapMap)
    (pl : LkRbRotPlan) (m : Mem 64) : Prop :=
  LkTwoZoneWf5 P H_heap pl.p1 pl.p2 pl.p3 pl.p4 pl.p5 ∧
  LkDecReady rt P (lkInc5Heap H_heap pl.p1 pl.p2 pl.p3 pl.p4 pl.p5) pl.drop H6 m ∧
  (∃ Ho Ho', LkMkNodeReady rt P H6 pl.la pl.lb pl.lxv Ho m ∧
    LkDecSeq0 P Ho [pl.d1, pl.d2, pl.d3, pl.d4] Ho') ∧
  (∀ lb capL, lb ≠ 0#64 → isTaggedScalar lb = false → H6 lb = none → P lb = none →
    lkCtorAlignedSize 3 8 ≤ capL →
    let H7 := H6.insert lb (lkRbNodeObj 0 capL pl.la pl.lb pl.lxv pl.lx)
    (∃ Ho Ho', LkDecSeq0 P H7 [pl.ra, pl.rb, pl.rxv] Ho ∧ LkDecSeq0 P Ho [lb, pl.yv] Ho') ∧
    ∀ rb capR, rb ≠ 0#64 → isTaggedScalar rb = false → H7 rb = none → P rb = none →
      lkCtorAlignedSize 3 8 ≤ capR →
      let H8 := H7.insert rb (lkRbNodeObj 0 capR pl.ra pl.rb pl.rxv pl.rx)
      ∃ Ho, LkDecSeq0 P H8 [lb, rb, pl.yv] Ho)

/-- Postcondition of executing a 3-node Okasaki rotation plan `pl` from post-drop heap `H6`. -/
@[expose] def LkRbRotPost (rt : BitVec 64) (P : LkPersistMap) (H6 : LkHeapMap) (ext : AllocMap)
    (pl : LkRbRotPlan) (F : Mem 64 → Prop) (m : Mem 64) (res : BitVec 64) (m' : Mem 64) : Prop :=
  (∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m') ∧
  ((res = 0#64 ∧ ∃ H_oom, (LkTwoZoneExtInv rt H_oom P ext ⋆ F) m') ∨
   (∃ lb capL rb capR capN,
     lb ≠ 0#64 ∧ isTaggedScalar lb = false ∧ H6 lb = none ∧ P lb = none ∧
     lkCtorAlignedSize 3 8 ≤ capL ∧
     let H7 := H6.insert lb (lkRbNodeObj 0 capL pl.la pl.lb pl.lxv pl.lx)
     rb ≠ 0#64 ∧ isTaggedScalar rb = false ∧ H7 rb = none ∧ P rb = none ∧
     lkCtorAlignedSize 3 8 ≤ capR ∧
     let H8 := H7.insert rb (lkRbNodeObj 0 capR pl.ra pl.rb pl.rxv pl.rx)
     res ≠ 0#64 ∧ isTaggedScalar res = false ∧ H8 res = none ∧ P res = none ∧
     lkCtorAlignedSize 3 8 ≤ capN ∧
     (LkTwoZoneExtInv rt (H8.insert res (lkRbNodeObj 1 capN lb rb pl.yv pl.yk)) P ext ⋆ F) m'))

/-- Exact 5-way Okasaki dispatch relation (`LL`, `LR`, `RL`, `RR`, or fallback `noRot`). -/
inductive LkRbBalCase (H : LkHeapMap) (P : LkPersistMap)
    (color : BitVec 32) (l r k v : BitVec 64) : Option LkRbRotPlan → Prop where
  | ll {ll a b xv x c yv y : BitVec 64} :
      color = 0#32 → LkRbRedNode H l ll c yv y → LkRbRedNode H ll a b xv x →
      LkRbBalCase H P color l r k v (some
        ⟨a, b, xv, c, yv, l, a, b, x, xv, c, yv, r, v, c, r, k, v, y, yv⟩)
  | lr {lr a xv x b c yv y : BitVec 64} :
      color = 0#32 → LkRbRedNode H l a lr xv x → LkRbNotRed H P a → LkRbRedNode H lr b c yv y →
      LkRbBalCase H P color l r k v (some
        ⟨a, xv, b, c, yv, l, a, b, x, xv, c, yv, r, v, c, r, k, v, y, yv⟩)
  | rl {rl b c yv y d zv z : BitVec 64} :
      color = 0#32 → LkRbNoRedRed H P l → LkRbRedNode H r rl d zv z → LkRbRedNode H rl b c yv y →
      LkRbBalCase H P color l r k v (some
        ⟨b, c, yv, d, zv, r, l, b, k, v, c, d, yv, zv, c, d, z, zv, y, yv⟩)
  | rr {rr b yv y c d zv z : BitVec 64} :
      color = 0#32 → LkRbNoRedRed H P l → LkRbRedNode H r b rr yv y → LkRbNotRed H P b →
      LkRbRedNode H rr c d zv z →
      LkRbBalCase H P color l r k v (some
        ⟨b, yv, c, d, zv, r, l, b, k, v, c, d, yv, zv, c, d, z, zv, y, yv⟩)
  | noRot :
      color.toNat ≤ lkMaxCtorTag → (color = 0#32 → LkRbNoRedRed H P l ∧ LkRbNoRedRed H P r) →
      LkRbBalCase H P color l r k v none

/-- `lk_rb_balance(rt, color, l, r, k, v)`: exact 4-case Okasaki functional balance (`LL`, `LR`,
`RL`, `RR`) + non-rotating fallback over `LkTwoZoneExtInv` (specializing to `LkTwoZoneInv` at
`ext = AllocMap.empty`) with full zero-leak OOM cleanup and `LkHasDelCap` preservation. -/
@[expose] def lkRbBalanceSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (rt, color, l, r, k, v, ()) m Q _ =>
    ∃ (H_heap : LkHeapMap) (H_persist : LkPersistMap) (ext : AllocMap) (F : Mem 64 → Prop)
      (plan? : Option LkRbRotPlan),
      LkExtFramed ext F ∧
      LkRbBalCase H_heap H_persist color l r k v plan? ∧
      (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ F) m ∧
      match plan? with
      | some pl =>
        ∃ H6, LkRbRotReady rt H_persist H_heap H6 pl m ∧
          ∀ res m', LkRbRotPost rt H_persist H6 ext pl F m res m' → Q (res, ()) m'
      | none =>
        ∃ H_oom, LkMkNodeReady rt H_persist H_heap l r v H_oom m ∧
          ∀ res m',
            (∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m') →
            ((res = 0#64 ∧ (LkTwoZoneExtInv rt H_oom H_persist ext ⋆ F) m') ∨
             (res ≠ 0#64 ∧ isTaggedScalar res = false ∧
              H_heap res = none ∧ H_persist res = none ∧
               ∃ cap : Nat, lkCtorAlignedSize 3 8 ≤ cap ∧
                 (LkTwoZoneExtInv rt (H_heap.insert res (lkRbNodeObj color.toNat cap l r v k))
                   H_persist ext ⋆ F) m')) →
            Q (res, ()) m'

end

private theorem lkRbIsRedSpec_of_notRed {rt p : BitVec 64} {H : LkHeapMap} {P : LkPersistMap}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : LkRbNotRed H P p) (hm : (LkTwoZoneExtInv rt H P ext ⋆ F) m) (hQ : Q (0#32, ()) m) :
    lkRbIsRedSpec (p, ()) m Q X := by
  dsimp only [lkRbIsRedSpec]
  rcases h with rfl | hsc | ⟨eo, hHp, hne⟩ | ⟨po, hPp, hne⟩
  · simp only [true_or, ↓reduceIte]; exact hQ
  · simp only [hsc, or_true, ↓reduceIte]; exact hQ
  · obtain ⟨hp0, hsf, G, hmG⟩ := lkTwoZoneExt_focus_hdr_ro hHp hm
    rw [ite_eq_right (fun hx => hx.elim hp0 (by simp [hsf]))]
    exact ⟨eo.hdr, G, hmG, by simp only [hne, ↓reduceIte]; exact hQ⟩
  · obtain ⟨hp0, hsf, G, hmG⟩ := lkTwoZoneExt_focus_persist_hdr_ro hPp hm
    rw [ite_eq_right (fun hx => hx.elim hp0 (by simp [hsf]))]
    exact ⟨po.hdr, G, hmG, by simp only [hne, ↓reduceIte]; exact hQ⟩

private theorem lkRbIsRedSpec_of_red {rt p l r v k : BitVec 64} {H : LkHeapMap} {P : LkPersistMap}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (h : LkRbRedNode H p l r v k) (hm : (LkTwoZoneExtInv rt H P ext ⋆ F) m) (hQ : Q (1#32, ()) m) :
    lkRbIsRedSpec (p, ()) m Q X := by
  rcases h with ⟨eo, hHp, htag, _⟩
  obtain ⟨hp0, hsf, G, hmG⟩ := lkTwoZoneExt_focus_hdr_ro hHp hm
  dsimp only [lkRbIsRedSpec]; rw [ite_eq_right (fun hx => hx.elim hp0 (by simp [hsf]))]
  exact ⟨eo.hdr, G, hmG, by simp only [htag, ↓reduceIte]; exact hQ⟩

private theorem lkDecExtSpec_of_ready0 {rt p : BitVec 64} {P : LkPersistMap} {H H' : LkHeapMap}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hExtFr : LkExtFramed ext F) (h0 : LkDecReady0 P H p H')
    (hm : (LkTwoZoneExtInv rt H P ext ⋆ F) m)
    (hk : ∀ r m', (∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m') →
      (LkTwoZoneExtInv rt H' P ext ⋆ F) m' → Q (r, ()) m') : lkDecExtSpec (rt, p, ()) m Q X :=
  lkDecExtSpec_of_ready hExtFr (lkDecReady_of_ready0 h0 (lkTwoZoneExt_hasDelCap_zero hm)) hm hk

private theorem lkRbMkNodeExtSpec_of_ready {rt l r k v : BitVec 64} {col : BitVec 32}
    {P : LkPersistMap} {H H_oom : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hcol : col.toNat ≤ lkMaxCtorTag) (hExtFr : LkExtFramed ext F)
    (hr : LkMkNodeReady rt P H l r v H_oom m) (hm : (LkTwoZoneExtInv rt H P ext ⋆ F) m)
    (hk : ∀ n m',
      ((n = 0#64 ∧ (∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m') ∧
        (LkTwoZoneExtInv rt H_oom P ext ⋆ F) m') ∨
       (n ≠ 0#64 ∧ isTaggedScalar n = false ∧ H n = none ∧ P n = none ∧
        (∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m') ∧ ∃ cap, lkCtorAlignedSize 3 8 ≤ cap ∧
          (LkTwoZoneExtInv rt (H.insert n (lkRbNodeObj col.toNat cap l r v k)) P ext ⋆ F) m')) →
      Q (n, ()) m') : lkRbMkNodeExtSpec (rt, col, l, r, k, v, ()) m Q X :=
  let ⟨H1, H2, hd1, hd2, hd3⟩ := hr
  ⟨H, H1, H2, H_oom, P, ext, F, hcol, hExtFr, hd1, hd2, hd3, hm, hk⟩

private def rbRotTailExpr (rt : BitVec 64) (pl : LkRbRotPlan) : Expr Val Cont [i64] :=
  Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var pl.p1, ()) fun _ =>
  Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var pl.p2, ()) fun _ =>
  Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var pl.p3, ()) fun _ =>
  Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var pl.p4, ()) fun _ =>
  Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var pl.p5, ()) fun _ =>
  Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var pl.drop, ()) fun _ =>
  Expr.call (as := [i64, i32, i64, i64, i64, i64]) (bs := [i64]) "lk_rb_mk_node"
    (Arg.var rt, Arg.imm 0, Arg.var pl.la, Arg.var pl.lb, Arg.var pl.lx, Arg.var pl.lxv, ())
    fun lb => Expr.let_ (op2 (OpCode.cmp .eq i64 Ty.bool rfl) (Arg.var lb.1) (Arg.imm 0)) fun c1 =>
    Expr.jnz (Arg.var c1.1)
    (Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var pl.d1, ()) fun _ =>
     Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var pl.d2, ()) fun _ =>
     Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var pl.d3, ()) fun _ =>
     Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var pl.d4, ()) fun _ =>
     Expr.ret (Arg.imm 0, ()))
    (Expr.call (as := [i64, i32, i64, i64, i64, i64]) (bs := [i64]) "lk_rb_mk_node"
       (Arg.var rt, Arg.imm 0, Arg.var pl.ra, Arg.var pl.rb, Arg.var pl.rx, Arg.var pl.rxv, ())
       fun rb => Expr.let_ (op2 (OpCode.cmp .eq i64 Ty.bool rfl) (Arg.var rb.1) (Arg.imm 0))
       fun c2 => Expr.jnz (Arg.var c2.1)
       (Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var lb.1, ()) fun _ =>
        Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var pl.yv, ()) fun _ =>
        Expr.ret (Arg.imm 0, ()))
       (Expr.call (as := [i64, i32, i64, i64, i64, i64]) (bs := [i64]) "lk_rb_mk_node"
          (Arg.var rt, Arg.imm 1, Arg.var lb.1, Arg.var rb.1, Arg.var pl.yk, Arg.var pl.yv, ())
          fun res => Expr.ret (Arg.var res.1, ())))

private theorem wp_rb_rot_tail {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecExtSpec)
    (hMkNode : Γ.Has "lk_rb_mk_node" lkRbMkNodeExtSpec)
    {rt : BitVec 64} {P : LkPersistMap} {H_heap H6 : LkHeapMap} {ext : AllocMap}
    {pl : LkRbRotPlan} {F : Mem 64 → Prop} {m : Mem 64} (hExtFr : LkExtFramed ext F)
    (hrot : LkRbRotReady rt P H_heap H6 pl m) (hm : (LkTwoZoneExtInv rt H_heap P ext ⋆ F) m)
    (hQ : ∀ res m', LkRbRotPost rt P H6 ext pl F m res m' → Q (res, ()) m') :
    wp Γ Q X (rbRotTailExpr rt pl) m := by
  rcases hrot with ⟨⟨hw1, hw2, hw3, hw4, hw5⟩, hdrop, ⟨H_oomL, H_oomL', hmkL, hdLseq⟩, hcontL⟩
  dsimp only [rbRotTailExpr]
  apply wp_call_of_spec; refine hInc _ _ _ _ (lkIncSpec_twoZoneExt hw1 hm fun m1 hc1 hm1 => ?_)
  apply wp_call_of_spec; refine hInc _ _ _ _ (lkIncSpec_twoZoneExt hw2 hm1 fun m2 hc2 hm2 => ?_)
  apply wp_call_of_spec; refine hInc _ _ _ _ (lkIncSpec_twoZoneExt hw3 hm2 fun m3 hc3 hm3 => ?_)
  apply wp_call_of_spec; refine hInc _ _ _ _ (lkIncSpec_twoZoneExt hw4 hm3 fun m4 hc4 hm4 => ?_)
  apply wp_call_of_spec; refine hInc _ _ _ _ (lkIncSpec_twoZoneExt hw5 hm4 fun m5 hc5 hm5 => ?_)
  have hc05 : ∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m5 :=
    fun c h => hc5 c (hc4 c (hc3 c (hc2 c (hc1 c h))))
  apply wp_call_of_spec; refine hDec _ _ _ _ (lkDecExtSpec_of_ready hExtFr
    (lkDecReady_mono hc05 hdrop) hm5 fun _ m6 hc6 hm6 => ?_)
  have hc06 : ∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m6 := fun c h => hc6 c (hc05 c h)
  apply wp_call_of_spec; refine hMkNode _ _ _ _ (lkRbMkNodeExtSpec_of_ready
    (by unfold lkMaxCtorTag; decide) hExtFr (lkMkNodeReady_mono hc06 hmkL) hm6
    fun lb m7 hresL => ?_)
  rcases hresL with ⟨rfl, hc7, hm7⟩ | ⟨hlb0, hlbS, hHlb, hPlb, hc7, capL, hcapL, hm7⟩
  · have hc07 : ∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m7 := fun c h => hc7 c (hc06 c h)
    rcases hdLseq with ⟨Hd1, hd1, Hd2, hd2, Hd3, hd3, Hd4, hd4, rfl⟩
    refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
    apply wp_call_of_spec
    refine hDec _ _ _ _ (lkDecExtSpec_of_ready0 hExtFr hd1 hm7 fun _ m8 hc8 hm8 => ?_)
    apply wp_call_of_spec
    refine hDec _ _ _ _ (lkDecExtSpec_of_ready0 hExtFr hd2 hm8 fun _ m9 hc9 hm9 => ?_)
    apply wp_call_of_spec
    refine hDec _ _ _ _ (lkDecExtSpec_of_ready0 hExtFr hd3 hm9 fun _ m10 hc10 hm10 => ?_)
    apply wp_call_of_spec
    refine hDec _ _ _ _ (lkDecExtSpec_of_ready0 hExtFr hd4 hm10 fun _ m11 hc11 hm11 => ?_)
    exact hQ 0#64 m11 ⟨fun c h => hc11 c (hc10 c (hc9 c (hc8 c (hc07 c h)))), Or.inl ⟨rfl, _, hm11⟩⟩
  · have hc07 : ∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m7 := fun c h => hc7 c (hc06 c h)
    obtain ⟨⟨H_oomR, H_oomR', hmkR, hdRseq⟩, hcontR⟩ := hcontL lb capL hlb0 hlbS hHlb hPlb hcapL
    refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp [hlb0] at ht, fun _ => ?_⟩
    apply wp_call_of_spec; refine hMkNode _ _ _ _ (lkRbMkNodeExtSpec_of_ready
      (by unfold lkMaxCtorTag; decide) hExtFr (lkMkNodeReady_of_seq0 hmkR hm7) hm7
      fun rb m8 hresR => ?_)
    rcases hresR with ⟨rfl, hc8, hm8⟩ | ⟨hrb0, hrbS, hHrb, hPrb, hc8, capR, hcapR, hm8⟩
    · have hc08 : ∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m8 := fun c h => hc8 c (hc07 c h)
      rcases hdRseq with ⟨Hr1, hr1, Hr2, hr2, rfl⟩
      refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
      apply wp_call_of_spec
      refine hDec _ _ _ _ (lkDecExtSpec_of_ready0 hExtFr hr1 hm8 fun _ m9 hc9 hm9 => ?_)
      apply wp_call_of_spec
      refine hDec _ _ _ _ (lkDecExtSpec_of_ready0 hExtFr hr2 hm9 fun _ m10 hc10 hm10 => ?_)
      exact hQ 0#64 m10 ⟨fun c h => hc10 c (hc9 c (hc08 c h)), Or.inl ⟨rfl, _, hm10⟩⟩
    · have hc08 : ∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m8 := fun c h => hc8 c (hc07 c h)
      obtain ⟨H_oomN, hmkN⟩ := hcontR rb capR hrb0 hrbS hHrb hPrb hcapR
      refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp [hrb0] at ht, fun _ => ?_⟩
      apply wp_call_of_spec; refine hMkNode _ _ _ _ (lkRbMkNodeExtSpec_of_ready
        (by unfold lkMaxCtorTag; decide) hExtFr (lkMkNodeReady_of_seq0 hmkN hm8) hm8
        fun res m9 hresN => ?_)
      rcases hresN with ⟨rfl, hc9, hm9⟩ | ⟨hn0, hnS, hHn, hPn, hc9, capN, hcapN, hm9⟩
      · exact hQ 0#64 m9 ⟨fun c h => hc9 c (hc08 c h), Or.inl ⟨rfl, _, hm9⟩⟩
      · exact hQ res m9 ⟨fun c h => hc9 c (hc08 c h), Or.inr ⟨lb, capL, rb, capR, capN, hlb0,
          hlbS, hHlb, hPlb, hcapL, hrb0, hrbS, hHrb, hPrb, hcapR, hn0, hnS, hHn, hPn, hcapN, hm9⟩⟩

private def rbSkipNoRedRedExpr (p : BitVec 64) (J : Cont [])
    (eOnC0 eOnC1 : Tup Val [i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.call (as := [i64]) (bs := [i32]) "lk_rb_is_red" (Arg.var p, ()) fun r0 =>
  Expr.let_ (op32 (OpCode.cmp .ne i32 Ty.bool rfl) (Arg.var r0.1) (Arg.imm 0)) fun b0 =>
  Expr.jnz (Arg.var b0.1)
    (Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var p, Arg.imm 0, ()) fun c0 =>
     Expr.call (as := [i64]) (bs := [i32]) "lk_rb_is_red" (Arg.var c0.1, ()) fun r1 =>
     Expr.let_ (op32 (OpCode.cmp .ne i32 Ty.bool rfl) (Arg.var r1.1) (Arg.imm 0)) fun b1 =>
     Expr.jnz (Arg.var b1.1) (eOnC0 c0)
       (Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
          (Arg.var p, Arg.imm 1, ()) fun c1 =>
        Expr.call (as := [i64]) (bs := [i32]) "lk_rb_is_red" (Arg.var c1.1, ()) fun r2 =>
        Expr.let_ (op32 (OpCode.cmp .ne i32 Ty.bool rfl) (Arg.var r2.1) (Arg.imm 0)) fun b2 =>
        Expr.jnz (Arg.var b2.1) (eOnC1 c1) (Expr.jump J ())))
    (Expr.jump J ())

private theorem wp_rb_skip_no_red_red {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hIsRed : Γ.Has "lk_rb_is_red" lkRbIsRedSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    {rt p : BitVec 64} {H : LkHeapMap} {P : LkPersistMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    {J : Cont []} {eOnC0 eOnC1 : Tup Val [i64] → Expr Val Cont [i64]}
    (hnoRR : LkRbNoRedRed H P p) (hm : (LkTwoZoneExtInv rt H P ext ⋆ F) m) (hJ : J () m) :
    wp Γ Q X (rbSkipNoRedRedExpr p J eOnC0 eOnC1) m := by
  dsimp only [rbSkipNoRedRedExpr]
  rcases hnoRR with hNR | ⟨c0, c1, cv, ck, ⟨_, hHp, htag, hpay⟩, hNR0, hNR1⟩
  · apply wp_call_of_spec; refine hIsRed _ _ _ _ (lkRbIsRedSpec_of_notRed hNR hm ?_)
    exact FC.Head.head_wp_cmp_ne rfl rfl ⟨fun ht => by simp at ht, fun _ => hJ⟩
  · apply wp_call_of_spec
    refine hIsRed _ _ _ _ (lkRbIsRedSpec_of_red ⟨_, hHp, htag, hpay⟩ hm ?_)
    refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
    apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb0 hHp hpay hm ?_)
    apply wp_call_of_spec; refine hIsRed _ _ _ _ (lkRbIsRedSpec_of_notRed hNR0 hm ?_)
    refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun ht => by simp at ht, fun _ => ?_⟩
    apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb1 hHp hpay hm ?_)
    apply wp_call_of_spec; refine hIsRed _ _ _ _ (lkRbIsRedSpec_of_notRed hNR1 hm ?_)
    exact FC.Head.head_wp_cmp_ne rfl rfl ⟨fun ht => by simp at ht, fun _ => hJ⟩

public section

theorem lk_rb_balance_wp (Γ : Env)
    (hIsRed : Γ.Has "lk_rb_is_red" lkRbIsRedSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtSpec) (hMkNode : Γ.Has "lk_rb_mk_node" lkRbMkNodeExtSpec) :
    ∀ xs m Q X, lkRbBalanceSpec xs m Q X → Func.wp Γ lk_rb_balance.body xs m Q X := by
  rintro ⟨rt, color, l, r, k, v, ⟨⟩⟩ m Q X
    ⟨H_heap, H_persist, ext, F, plan?, hExtFr, hcase, hm, hrest⟩
  dsimp only [Func.wp, lk_rb_balance, lk_rb_balance_body]
  cases hcase with
  | ll hcol hL hLL =>
    subst hcol; rcases hrest with ⟨H6, hrot, hQ⟩
    have ⟨_, hHL, _, hpL⟩ := hL; have ⟨_, hHLL, _, hpLL⟩ := hLL
    refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) fun _ _ => ?_
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) fun _ _ => ?_
      apply wp_call_of_spec; refine hIsRed _ _ _ _ (lkRbIsRedSpec_of_red hL hm ?_)
      refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
      apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb0 hHL hpL hm ?_)
      apply wp_call_of_spec; refine hIsRed _ _ _ _ (lkRbIsRedSpec_of_red hLL hm ?_)
      refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
      apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb0 hHLL hpLL hm ?_)
      apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb1 hHLL hpLL hm ?_)
      apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb2 hHLL hpLL hm ?_)
      apply wp_call_of_spec; refine hGetU64 _ _ _ _ (lkCtorGetU64Spec_of_rb hHLL hpLL hm ?_)
      apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb1 hHL hpL hm ?_)
      apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb2 hHL hpL hm ?_)
      apply wp_call_of_spec; refine hGetU64 _ _ _ _ (lkCtorGetU64Spec_of_rb hHL hpL hm ?_)
      exact wp_rb_rot_tail hInc hDec hMkNode hExtFr hrot hm hQ
  | lr hcol hL hNRa hLR =>
    subst hcol; rcases hrest with ⟨H6, hrot, hQ⟩
    have ⟨_, hHL, _, hpL⟩ := hL; have ⟨_, hHLR, _, hpLR⟩ := hLR
    refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) fun _ _ => ?_
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) fun _ _ => ?_
      apply wp_call_of_spec; refine hIsRed _ _ _ _ (lkRbIsRedSpec_of_red hL hm ?_)
      refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
      apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb0 hHL hpL hm ?_)
      apply wp_call_of_spec; refine hIsRed _ _ _ _ (lkRbIsRedSpec_of_notRed hNRa hm ?_)
      refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun ht => by simp at ht, fun _ => ?_⟩
      apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb1 hHL hpL hm ?_)
      apply wp_call_of_spec; refine hIsRed _ _ _ _ (lkRbIsRedSpec_of_red hLR hm ?_)
      refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
      apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb0 hHL hpL hm ?_)
      apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb2 hHL hpL hm ?_)
      apply wp_call_of_spec; refine hGetU64 _ _ _ _ (lkCtorGetU64Spec_of_rb hHL hpL hm ?_)
      apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb0 hHLR hpLR hm ?_)
      apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb1 hHLR hpLR hm ?_)
      apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb2 hHLR hpLR hm ?_)
      apply wp_call_of_spec; refine hGetU64 _ _ _ _ (lkCtorGetU64Spec_of_rb hHLR hpLR hm ?_)
      exact wp_rb_rot_tail hInc hDec hMkNode hExtFr hrot hm hQ
  | rl hcol hNoL hR hRL =>
    subst hcol; rcases hrest with ⟨H6, hrot, hQ⟩
    have ⟨_, hHR, _, hpR⟩ := hR; have ⟨_, hHRL, _, hpRL⟩ := hRL
    refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) fun _ _ => ?_
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun _ mJ => m = mJ) (fun _ _ mJ hmJ => ?_) (fun J hJ => ?_)
      · rcases hmJ with rfl; dsimp only [Blocks.get]
        refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) fun _ _ => ?_
        apply wp_call_of_spec; refine hIsRed _ _ _ _ (lkRbIsRedSpec_of_red hR hm ?_)
        refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
        apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb0 hHR hpR hm ?_)
        apply wp_call_of_spec; refine hIsRed _ _ _ _ (lkRbIsRedSpec_of_red hRL hm ?_)
        refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
        apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb0 hHRL hpRL hm ?_)
        apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb1 hHRL hpRL hm ?_)
        apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb2 hHRL hpRL hm ?_)
        apply wp_call_of_spec; refine hGetU64 _ _ _ _ (lkCtorGetU64Spec_of_rb hHRL hpRL hm ?_)
        apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb1 hHR hpR hm ?_)
        apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb2 hHR hpR hm ?_)
        apply wp_call_of_spec; refine hGetU64 _ _ _ _ (lkCtorGetU64Spec_of_rb hHR hpR hm ?_)
        exact wp_rb_rot_tail hInc hDec hMkNode hExtFr hrot hm hQ
      · exact wp_rb_skip_no_red_red hIsRed hGet hNoL hm (hJ () m rfl)
  | rr hcol hNoL hR hNRb hRR =>
    subst hcol; rcases hrest with ⟨H6, hrot, hQ⟩
    have ⟨_, hHR, _, hpR⟩ := hR; have ⟨_, hHRR, _, hpRR⟩ := hRR
    refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) fun _ _ => ?_
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun _ mJ => m = mJ) (fun _ _ mJ hmJ => ?_) (fun J hJ => ?_)
      · rcases hmJ with rfl; dsimp only [Blocks.get]
        refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) fun _ _ => ?_
        apply wp_call_of_spec; refine hIsRed _ _ _ _ (lkRbIsRedSpec_of_red hR hm ?_)
        refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
        apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb0 hHR hpR hm ?_)
        apply wp_call_of_spec; refine hIsRed _ _ _ _ (lkRbIsRedSpec_of_notRed hNRb hm ?_)
        refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun ht => by simp at ht, fun _ => ?_⟩
        apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb1 hHR hpR hm ?_)
        apply wp_call_of_spec; refine hIsRed _ _ _ _ (lkRbIsRedSpec_of_red hRR hm ?_)
        refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
        apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb0 hHR hpR hm ?_)
        apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb2 hHR hpR hm ?_)
        apply wp_call_of_spec; refine hGetU64 _ _ _ _ (lkCtorGetU64Spec_of_rb hHR hpR hm ?_)
        apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb0 hHRR hpRR hm ?_)
        apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb1 hHRR hpRR hm ?_)
        apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb2 hHRR hpRR hm ?_)
        apply wp_call_of_spec; refine hGetU64 _ _ _ _ (lkCtorGetU64Spec_of_rb hHRR hpRR hm ?_)
        exact wp_rb_rot_tail hInc hDec hMkNode hExtFr hrot hm hQ
      · exact wp_rb_skip_no_red_red hIsRed hGet hNoL hm (hJ () m rfl)
  | noRot hcol hNoRR =>
    rcases hrest with ⟨H_oom, hmk, hQ⟩
    refine wp_join_group (fun _ mJ => m = mJ) (fun _ _ mJ hmJ => ?_) (fun J hJ => ?_)
    · rcases hmJ with rfl; apply wp_call_of_spec
      refine hMkNode _ _ _ _ (lkRbMkNodeExtSpec_of_ready hcol hExtFr hmk hm fun res m' hres => ?_)
      rcases hres with ⟨rfl, hc', hm'⟩ | ⟨hn0, hnS, hHn, hPn, hc', cap, hcap, hm'⟩
      · exact hQ 0#64 m' hc' (Or.inl ⟨rfl, hm'⟩)
      · exact hQ res m' hc' (Or.inr ⟨hn0, hnS, hHn, hPn, cap, hcap, hm'⟩)
    · by_cases hc0 : color = 0#32
      · subst hc0; obtain ⟨hNoL, hNoR⟩ := hNoRR rfl
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun _ mJ => m = mJ) (fun _ _ mJ hmJ => ?_) (fun J1 hJ1 => ?_)
          · rcases hmJ with rfl; dsimp only [Blocks.get]
            refine wp_join_group (fun _ mJ2 => m = mJ2)
              (fun _ _ mJ2 hmJ2 => by rcases hmJ2 with rfl; exact hJ () m rfl) fun J2 hJ2 =>
              wp_rb_skip_no_red_red hIsRed hGet hNoR hm (hJ2 () m rfl)
          · exact wp_rb_skip_no_red_red hIsRed hGet hNoL hm (hJ1 () m rfl)
      · sym => fsteps; tactic => exact rfl

theorem lkRbBalanceSpec_xfree : lkRbBalanceSpec.XFree := by xfree

/-! ## 4. `lk_rb_check_inv`: Pure RB-Tree Soundness, Specification & WP Proof -/

/-- Root color query on pure `RbTree` (`false` for empty or black, `true` for red). -/
@[expose] def rbIsRed : RbTree → Bool
  | .empty => false
  | .node r _ _ _ _ => r

/-- Strict unsigned 64-bit BST key-ordering invariant within optional bounds `(lo, hi)`. -/
@[expose] def rbBstBounds (lo hi : BitVec 64) (hasLo hasHi : Bool) : RbTree → Prop
  | .empty => True
  | .node _ l k _ r => (hasLo = true → lo < k) ∧ (hasHi = true → k < hi) ∧
      rbBstBounds lo k hasLo true l ∧ rbBstBounds k hi true hasHi r

/-- Red-black no-red-red invariant: no red node has a red child. -/
@[expose] def rbNoRedRed : RbTree → Prop
  | .empty => True
  | .node isRed l _ _ r =>
      (isRed = true → rbIsRed l = false ∧ rbIsRed r = false) ∧ rbNoRedRed l ∧ rbNoRedRed r

/-- Red-black uniform black-height invariant from accumulated black-depth `bd` to target `ebh`. -/
@[expose] def rbBlackHeightFrom (bd ebh : BitVec 64) : RbTree → Prop
  | .empty => bd = ebh
  | .node isRed l _ _ r =>
      let nbd := if isRed then bd else bd + 1#64
      rbBlackHeightFrom nbd ebh l ∧ rbBlackHeightFrom nbd ebh r

/-- Complete red-black tree invariant verified by `lk_rb_check_inv`. -/
@[expose] def rbIsValid (t : RbTree) : Prop :=
  rbIsRed t = false ∧ rbBstBounds 0#64 0#64 false false t ∧
  rbNoRedRed t ∧ ∃ bh : BitVec 64, rbBlackHeightFrom 0#64 bh t

/-- Leaf+node count used as a strict termination measure for DFS traversal of `RbTree`. -/
@[expose] def rbTreeNodes : RbTree → Nat
  | .empty => 1
  | .node _ l _ _ r => 1 + rbTreeNodes l + rbTreeNodes r

/-- One explicit DFS stack frame matching the 5-word record of `lk_rb_check_inv`. -/
structure RbChkFrame where
  tree : RbTree
  lo : BitVec 64
  hi : BitVec 64
  fl : BitVec 64
  bd : BitVec 64
  deriving DecidableEq, Repr

/-- Total DFS weight across a stack of `RbChkFrame`s (strictly decreases by `1` per pop). -/
@[expose] def rbStkWeight : List RbChkFrame → Nat
  | [] => 0
  | f :: fs => rbTreeNodes f.tree + rbStkWeight fs

/-- Exact pure model of `lk_rb_check_inv`'s iterative DFS loop (stack capacity `cap = 128`). -/
@[expose] def rbCheckDfs (cap : Nat) : List RbChkFrame → Option (BitVec 64) → Bool
  | [], _ => true
  | ⟨.empty, _, _, _, bd⟩ :: rest, bh? => match bh? with
    | none => rbCheckDfs cap rest (some bd)
    | some ebh => if bd = ebh then rbCheckDfs cap rest (some ebh) else false
  | ⟨.node isRed l k _ r, lo, hi, fl, bd⟩ :: rest, bh? =>
    if ((fl &&& 1#64) ≠ 0#64 ∧ k ≤ lo) ∨ ((fl &&& 2#64) ≠ 0#64 ∧ hi ≤ k) then false
    else if isRed = true ∧ (rbIsRed l = true ∨ rbIsRed r = true) then false
    else if cap < rest.length + 2 then false
    else
      let nbd := if isRed then bd else bd + 1#64
      rbCheckDfs cap (⟨l, lo, k, fl ||| 2#64, nbd⟩ :: ⟨r, k, hi, fl ||| 1#64, nbd⟩ :: rest) bh?
termination_by stk _ => rbStkWeight stk
decreasing_by all_goals (simp [rbStkWeight, rbTreeNodes]; try omega)

/-- Pure functional model of `lk_rb_check_inv` on `RbTree`. -/
@[expose] def rbCheckInvPure : RbTree → Bool
  | .empty => true
  | .node true _ _ _ _ => false
  | t@(.node false _ _ _ _) => rbCheckDfs 128 [⟨t, 0#64, 0#64, 0#64, 0#64⟩] none

private theorem bv64_or_and_ne (fl a : BitVec 64) (i : Nat) (ha : a.getLsbD i = true) :
    ((fl ||| a) &&& a) ≠ 0#64 := fun h => by
  have hb := congrArg (·.getLsbD i) h; simp [ha] at hb

private theorem bv64_or_and_disj (fl a b : BitVec 64) (hd : (a &&& b) = 0#64) :
    ((fl ||| a) &&& b) = (fl &&& b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  have hi := congrArg (·.getLsbD i) hd
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi ⊢
  cases hb : b.getLsbD i <;> simp_all

private theorem bv64_lt_of_not_le {a b : BitVec 64} (h : ¬ b ≤ a) : a < b :=
  BitVec.lt_def.mpr (by have : ¬ b.toNat ≤ a.toNat := fun h' => h (BitVec.le_def.mpr h'); omega)

theorem rbCheckDfs_sound (cap : Nat) :
    ∀ (n : Nat) (stk : List RbChkFrame) (bh? : Option (BitVec 64)),
      rbStkWeight stk ≤ n → rbCheckDfs cap stk bh? = true →
      ∃ ebh : BitVec 64, (∀ b, bh? = some b → b = ebh) ∧
        ∀ f ∈ stk,
          rbBstBounds f.lo f.hi (decide ((f.fl &&& 1#64) ≠ 0#64))
            (decide ((f.fl &&& 2#64) ≠ 0#64)) f.tree ∧
          rbNoRedRed f.tree ∧ rbBlackHeightFrom f.bd ebh f.tree
  | _, [], bh?, _, _ => ⟨bh?.getD 0#64, fun b hb => by rw [hb]; rfl, fun _ hm => nomatch hm⟩
  | 0, f :: _, _, hle, _ => by
      have : 0 < rbTreeNodes f.tree := by cases f.tree <;> simp [rbTreeNodes] <;> omega
      simp [rbStkWeight] at hle; omega
  | n + 1, ⟨.empty, lo, hi, fl, bd⟩ :: rest, bh?, hle, h => by
      unfold rbCheckDfs at h
      have hle' : rbStkWeight rest ≤ n := by simp [rbStkWeight, rbTreeNodes] at hle; omega
      cases bh? with
      | none =>
        obtain ⟨ebh, hbe, hall⟩ := rbCheckDfs_sound cap n rest (some bd) hle' h
        refine ⟨ebh, (fun _ hb => by cases hb), fun g hg => ?_⟩
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact ⟨trivial, trivial, hbe bd rfl⟩
        · exact hall g hg'
      | some b =>
        dsimp only at h; split at h
        · rename_i hbd
          obtain ⟨ebh, hbe, hall⟩ := rbCheckDfs_sound cap n rest (some b) hle' h
          refine ⟨ebh, fun b' hb' => hbe b' hb', fun g hg => ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact ⟨trivial, trivial, hbd.trans (hbe b rfl)⟩
          · exact hall g hg'
        · exact Bool.noConfusion h
  | n + 1, ⟨.node isRed l k v r, lo, hi, fl, bd⟩ :: rest, bh?, hle, h => by
      unfold rbCheckDfs at h
      split at h; · exact Bool.noConfusion h
      rename_i hbst; split at h; · exact Bool.noConfusion h
      rename_i hrr; split at h; · exact Bool.noConfusion h
      let nbd := if isRed then bd else bd + 1#64
      let fL : RbChkFrame := ⟨l, lo, k, fl ||| 2#64, nbd⟩
      let fR : RbChkFrame := ⟨r, k, hi, fl ||| 1#64, nbd⟩
      obtain ⟨ebh, hbe, hall⟩ := rbCheckDfs_sound cap n (fL :: fR :: rest) bh?
        (by simp [rbStkWeight, fL, fR, rbTreeNodes] at hle ⊢; omega) h
      have hL := hall fL List.mem_cons_self
      have hR := hall fR (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨ebh, hbe, fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg'
      · have ⟨hnotLo, hnotHi⟩ := not_or.mp hbst
        have hBstL : rbBstBounds lo k (decide ((fl &&& 1#64) ≠ 0#64)) true l := by
          have h1 := hL.1; dsimp only [fL] at h1
          rw [bv64_or_and_disj fl 2#64 1#64 (by decide),
            decide_eq_true (bv64_or_and_ne fl 2#64 1 rfl)] at h1; exact h1
        have hBstR : rbBstBounds k hi true (decide ((fl &&& 2#64) ≠ 0#64)) r := by
          have h1 := hR.1; dsimp only [fR] at h1
          rw [bv64_or_and_disj fl 1#64 2#64 (by decide),
            decide_eq_true (bv64_or_and_ne fl 1#64 0 rfl)] at h1; exact h1
        exact ⟨⟨fun hlo => bv64_lt_of_not_le fun hle => hnotLo ⟨of_decide_eq_true hlo, hle⟩,
          fun hhi => bv64_lt_of_not_le fun hle => hnotHi ⟨of_decide_eq_true hhi, hle⟩,
          hBstL, hBstR⟩,
          ⟨fun hr => ⟨Bool.eq_false_iff.mpr fun hl => hrr ⟨hr, Or.inl hl⟩,
            Bool.eq_false_iff.mpr fun hrr' => hrr ⟨hr, Or.inr hrr'⟩⟩, hL.2.1, hR.2.1⟩,
          ⟨hL.2.2, hR.2.2⟩⟩
      · exact hall g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg'))

/-- Pure soundness of `rbCheckInvPure`: returning `true` implies all 4 red-black tree invariants. -/
theorem rbCheckInvPure_sound {t : RbTree} (h : rbCheckInvPure t = true) : rbIsValid t := by
  cases t with
  | empty => exact ⟨rfl, trivial, trivial, 0#64, rfl⟩
  | node isRed l k v r =>
    cases isRed with
    | true => simp [rbCheckInvPure] at h
    | false =>
      obtain ⟨ebh, _, hall⟩ := rbCheckDfs_sound 128 _ _ none (Nat.le_refl _) h
      have h0 := hall _ List.mem_cons_self; exact ⟨rfl, by simpa using h0.1, h0.2.1, ebh, h0.2.2⟩

/-- `lk_rb_check_inv(rt, root)`: read-only iterative DFS red-black tree invariant checker over
`LkTwoZoneInv`. Preserves both `H_heap` and `H_persist` unchanged (`0` leaks), returns `1#32` on
`LK_RB_EMPTY`, `0#32` on null/non-empty scalar, and on any realized `RbTree` guarantees that
returning `1#32` implies `rbCheckInvPure tree = true ∧ rbIsValid tree`. -/
@[expose] def lkRbCheckInvSpec : Spec [i64, i64] [i32] :=
  fun (rt, root, ()) m Q _ =>
    if root = 1#64 then Q (1#32, ()) m
    else if root = 0#64 ∨ isTaggedScalar root = true then Q (0#32, ()) m
    else ∃ (H_heap : LkHeapMap) (H_persist : LkPersistMap) (tree : RbTree) (F : Mem 64 → Prop),
      tree.Realizes H_heap root ∧ (LkTwoZoneInv rt H_heap H_persist ⋆ F) m ∧
      ∀ ok m', ((ok = 0#32 ∨ (ok = 1#32 ∧ rbCheckInvPure tree = true ∧ rbIsValid tree)) ∧
        (LkTwoZoneInv rt H_heap H_persist ⋆ F) m') → Q (ok, ()) m'

theorem lkRbCheckInvSpec_xfree : lkRbCheckInvSpec.XFree := by xfree

end

private theorem lkObjTagSpec_of_realizes {rt p k v : BitVec 64} {isRed : Bool} {l r : RbTree}
    {H : LkHeapMap} {P : LkPersistMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hreal : (RbTree.node isRed l k v r).Realizes H p)
    (hm : (LkTwoZoneExtInv rt H P ext ⋆ F) m) (hQ : Q (if isRed then 1#32 else 0#32, ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  rcases hreal with ⟨e, _, _, _, _, hsc, hHp, htag, _, _, _, _, _, _⟩
  obtain ⟨_, _, G, hmG⟩ := lkTwoZoneExt_focus_hdr_ro hHp hm
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by simp [hsc])]
  refine ⟨e.hdr, G, hmG, by rw [htag]; cases isRed <;> simpa using hQ⟩

private theorem lkRbIsRedSpec_of_realizes {rt p : BitVec 64} {sub : RbTree}
    {H : LkHeapMap} {P : LkPersistMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hreal : sub.Realizes H p)
    (hm : (LkTwoZoneExtInv rt H P ext ⋆ F) m)
    (hQ : Q (if rbIsRed sub then 1#32 else 0#32, ()) m) : lkRbIsRedSpec (p, ()) m Q X := by
  dsimp only [lkRbIsRedSpec]
  cases sub with
  | empty => have hp : p = 1#64 := hreal; subst hp; rw [ite_eq_left (Or.inr (by decide))]; exact hQ
  | node isRed _ _ _ _ =>
    rcases hreal with ⟨e, _, _, _, hp0, hsc, hHp, htag, _, _, _, _, _, _⟩
    obtain ⟨_, _, G, hmG⟩ := lkTwoZoneExt_focus_hdr_ro hHp hm
    rw [ite_eq_right (fun hx => hx.elim hp0 (by simp [hsc]))]
    exact ⟨e.hdr, G, hmG, by rw [htag]; cases isRed <;> simpa [rbIsRed] using hQ⟩

private abbrev rbChkSet5 (arr : List (BitVec 64)) (b : Nat) (w0 w1 w2 w3 w4 : BitVec 64) :
    List (BitVec 64) :=
  ((((arr.set b w0).set (b + 1) w1).set (b + 2) w2).set (b + 3) w3).set (b + 4) w4

private def rbChkStackInv (H : LkHeapMap) (arr : List (BitVec 64)) (stk : List RbChkFrame) : Prop :=
  ∃ (hlen : arr.length = 640) (hsle : stk.length ≤ 128),
  ∀ j (hj : j < stk.length),
    let f := stk[stk.length - 1 - j]'(by omega)
    ∃ ptr : BitVec 64, f.tree.Realizes H ptr ∧
      arr[j * 5]'(by omega) = ptr ∧ arr[j * 5 + 1]'(by omega) = f.lo ∧
      arr[j * 5 + 2]'(by omega) = f.hi ∧ arr[j * 5 + 3]'(by omega) = f.fl ∧
      arr[j * 5 + 4]'(by omega) = f.bd

private theorem rbChkStackInv_pop {H : LkHeapMap} {arr : List (BitVec 64)}
    {f : RbChkFrame} {rest : List RbChkFrame} (hinv : rbChkStackInv H arr (f :: rest)) :
    (∃ ptr, f.tree.Realizes H ptr ∧
      arr[rest.length * 5]'(by rcases hinv with ⟨hl, hs, _⟩; simp at hs; omega) = ptr ∧
      arr[rest.length * 5 + 1]'(by rcases hinv with ⟨hl, hs, _⟩; simp at hs; omega) = f.lo ∧
      arr[rest.length * 5 + 2]'(by rcases hinv with ⟨hl, hs, _⟩; simp at hs; omega) = f.hi ∧
      arr[rest.length * 5 + 3]'(by rcases hinv with ⟨hl, hs, _⟩; simp at hs; omega) = f.fl ∧
      arr[rest.length * 5 + 4]'(by rcases hinv with ⟨hl, hs, _⟩; simp at hs; omega) = f.bd) ∧
    rbChkStackInv H arr rest := by
  rcases hinv with ⟨hlen, hsle, hall⟩
  refine ⟨?_, hlen, by simp at hsle; omega, fun j hj => ?_⟩
  · simpa [show (f :: rest).length - 1 - rest.length = 0 by simp] using hall rest.length (by simp)
  · have h := hall j (by simp; omega)
    simp only [List.length_cons, Nat.add_sub_cancel,
      show rest.length - j = (rest.length - 1 - j) + 1 by omega, List.getElem_cons_succ] at h
    exact h

private theorem rbChkArr_addr (raw idx : BitVec 64) (off : Nat) :
    raw + (idx * 5#64 + BitVec.ofNat 64 off) * 8#64 =
      raw + BitVec.ofNat 64 (8 * (idx.toNat * 5 + off)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem rbChkArr_addr0 (raw idx : BitVec 64) :
    raw + (idx * 5#64) * 8#64 = raw + BitVec.ofNat 64 (8 * (idx.toNat * 5)) := by
  simpa using rbChkArr_addr raw idx 0

private theorem rbChkArr_load5 {raw idx : BitVec 64} {arr : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : arr.length = 640) (hidx : idx.toNat < 128) (hm : (array64 raw arr ⋆ R) m) :
    loadVal m i64 (raw + (idx * 5#64) * 8#64) = some (arr[idx.toNat * 5]'(by omega)) ∧
    loadVal m i64 (raw + (idx * 5#64 + 1#64) * 8#64) = some (arr[idx.toNat * 5 + 1]'(by omega)) ∧
    loadVal m i64 (raw + (idx * 5#64 + 2#64) * 8#64) = some (arr[idx.toNat * 5 + 2]'(by omega)) ∧
    loadVal m i64 (raw + (idx * 5#64 + 3#64) * 8#64) = some (arr[idx.toNat * 5 + 3]'(by omega)) ∧
    loadVal m i64 (raw + (idx * 5#64 + 4#64) * 8#64) =
      some (arr[idx.toNat * 5 + 4]'(by omega)) :=
  ⟨by rw [rbChkArr_addr0]; exact loadVal_array64 (by omega) hm,
   by rw [rbChkArr_addr _ _ 1]; exact loadVal_array64 (by omega) hm,
   by rw [rbChkArr_addr _ _ 2]; exact loadVal_array64 (by omega) hm,
   by rw [rbChkArr_addr _ _ 3]; exact loadVal_array64 (by omega) hm,
   by rw [rbChkArr_addr _ _ 4]; exact loadVal_array64 (by omega) hm⟩

private theorem rbChkArr_store5 {raw base : BitVec 64} {arr : List (BitVec 64)}
    (w0 w1 w2 w3 w4 : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : arr.length = 640) (hbase : base.toNat < 128) (hm : (array64 raw arr ⋆ R) m) :
    storeOk m i64 (raw + (base * 5#64) * 8#64) ∧
    let m1 := storeMem m i64 (raw + (base * 5#64) * 8#64) w0
    storeOk m1 i64 (raw + (base * 5#64 + 1#64) * 8#64) ∧
    let m2 := storeMem m1 i64 (raw + (base * 5#64 + 1#64) * 8#64) w1
    storeOk m2 i64 (raw + (base * 5#64 + 2#64) * 8#64) ∧
    let m3 := storeMem m2 i64 (raw + (base * 5#64 + 2#64) * 8#64) w2
    storeOk m3 i64 (raw + (base * 5#64 + 3#64) * 8#64) ∧
    let m4 := storeMem m3 i64 (raw + (base * 5#64 + 3#64) * 8#64) w3
    storeOk m4 i64 (raw + (base * 5#64 + 4#64) * 8#64) ∧
    (array64 raw (rbChkSet5 arr (base.toNat * 5) w0 w1 w2 w3 w4) ⋆ R)
      (storeMem m4 i64 (raw + (base * 5#64 + 4#64) * 8#64) w4) := by
  have h0 := store_array64 (i := base.toNat * 5) (v := w0) (by omega) hm
  have h1 := store_array64 (i := base.toNat * 5 + 1) (v := w1) (by simp [hlen]; omega) h0.2
  have h2 := store_array64 (i := base.toNat * 5 + 2) (v := w2) (by simp [hlen]; omega) h1.2
  have h3 := store_array64 (i := base.toNat * 5 + 3) (v := w3) (by simp [hlen]; omega) h2.2
  have h4 := store_array64 (i := base.toNat * 5 + 4) (v := w4) (by simp [hlen]; omega) h3.2
  rw [← rbChkArr_addr0] at h0 h1 h2 h3 h4; rw [← rbChkArr_addr _ _ 1] at h1 h2 h3 h4
  rw [← rbChkArr_addr _ _ 2] at h2 h3 h4; rw [← rbChkArr_addr _ _ 3] at h3 h4
  rw [← rbChkArr_addr _ _ 4] at h4; exact ⟨h0.1, h1.1, h2.1, h3.1, h4.1, h4.2⟩

private theorem rbChkStackInv_push {H : LkHeapMap} {arr : List (BitVec 64)}
    {stk : List RbChkFrame} {f : RbChkFrame} {ptr : BitVec 64}
    (hinv : rbChkStackInv H arr stk) (hlt : stk.length < 128) (hreal : f.tree.Realizes H ptr) :
    rbChkStackInv H (rbChkSet5 arr (stk.length * 5) ptr f.lo f.hi f.fl f.bd) (f :: stk) := by
  rcases hinv with ⟨hlen, hsle, hall⟩
  refine ⟨by simp [hlen], by simp; omega, fun j hj => ?_⟩
  simp only [List.length_cons] at hj ⊢
  by_cases hje : j = stk.length
  · subst hje; have h0 : stk.length + 1 - 1 - stk.length = 0 := by omega
    refine ⟨ptr, by simpa [h0] using hreal, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [h0, List.getElem_cons_zero]) <;>
      repeat rw [List.getElem_set_ne (by omega)]
    all_goals exact List.getElem_set_self _
  · obtain ⟨p0, hr0, e0, e1, e2, e3, e4⟩ := hall j (by omega)
    have hidx : stk.length + 1 - 1 - j = (stk.length - 1 - j) + 1 := by omega
    refine ⟨p0, by simp only [hidx, List.getElem_cons_succ]; exact hr0, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [hidx, List.getElem_cons_succ]) <;>
      repeat rw [List.getElem_set_ne (by omega)]
    all_goals assumption

private theorem rbScratch_arr_split {rt raw : BitVec 64} {n rawCap : Nat}
    {H_heap : LkHeapMap} {H_persist : LkPersistMap} {F : Mem 64 → Prop} {m1 : Mem 64}
    (hsz : 8 * n ≤ rawCap) (hfit : rawCap ≤ 2 ^ 64)
    (hm1 : (LkTwoZoneExtInv rt H_heap H_persist (AllocMap.insert AllocMap.empty raw rawCap) ⋆
      region raw rawCap ⋆ F) m1) :
    ∃ arr0 : List (BitVec 64), arr0.length = n ∧
      (array64 raw arr0 ⋆ (LkTwoZoneExtInv rt H_heap H_persist
        (AllocMap.insert AllocMap.empty raw rawCap) ⋆
        region (raw + BitVec.ofNat 64 (8 * n)) (rawCap - 8 * n) ⋆ F)) m1 := by
  have h1 : (region raw rawCap ⋆ (LkTwoZoneExtInv rt H_heap H_persist
      (AllocMap.insert AllocMap.empty raw rawCap) ⋆ F)) m1 := by framecalc using hm1
  rw [region_split_at (p := raw) (a := 8 * n) (b := rawCap) hsz hfit] at h1
  obtain ⟨mA, mB, hmu, hd, hrA, hrB⟩ := sep_iff.mp (sep_cast h1 (by ac_rfl) :
    (region raw (8 * n) ⋆ (region (raw + BitVec.ofNat 64 (8 * n)) (rawCap - 8 * n) ⋆
      LkTwoZoneExtInv rt H_heap H_persist (AllocMap.insert AllocMap.empty raw rawCap) ⋆ F)) m1)
  obtain ⟨arr0, harr0Len, harr0⟩ := region_to_array64 n (by omega) hrA
  exact ⟨arr0, harr0Len, sep_cast (sep_iff.mpr ⟨mA, mB, hmu, hd, harr0, hrB⟩) (by ac_rfl)⟩

private theorem rbScratch_arr_merge {rt raw : BitVec 64} {n rawCap : Nat} {arr : List (BitVec 64)}
    {H_heap : LkHeapMap} {H_persist : LkPersistMap} {F : Mem 64 → Prop} {mL : Mem 64}
    (hsz : 8 * n ≤ rawCap) (hfit : rawCap ≤ 2 ^ 64) (harrLen : arr.length = n)
    (hmL : (array64 raw arr ⋆ (LkTwoZoneExtInv rt H_heap H_persist
      (AllocMap.insert AllocMap.empty raw rawCap) ⋆
      region (raw + BitVec.ofNat 64 (8 * n)) (rawCap - 8 * n) ⋆ F)) mL) :
    (LkTwoZoneExtInv rt H_heap H_persist (AllocMap.insert AllocMap.empty raw rawCap) ⋆
      region raw rawCap ⋆ F) mL := by
  have h1 := sep_mono (P' := region raw (8 * arr.length))
    (fun _ hx => array64_to_region (by omega) hx) hmL
  have h2 : ((region raw (8 * n) ⋆ region (raw + BitVec.ofNat 64 (8 * n)) (rawCap - 8 * n)) ⋆
      (LkTwoZoneExtInv rt H_heap H_persist (AllocMap.insert AllocMap.empty raw rawCap) ⋆ F)) mL :=
    by rw [harrLen] at h1; exact sep_cast h1 (by ac_rfl)
  rw [region_merge_off (n := rawCap) rfl (by omega) hfit] at h2; exact sep_cast h2 (by ac_rfl)

public section

theorem lk_rb_check_inv_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hIsRed : Γ.Has "lk_rb_is_red" lkRbIsRedSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkRbCheckInvSpec xs m Q X → Func.wp Γ lk_rb_check_inv.body xs m Q X := by
  rintro ⟨rt, root, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, lk_rb_check_inv, lk_rb_check_inv_body]; unfold lkRbCheckInvSpec at hspec
  by_cases hr1 : root = 1#64
  · subst hr1; simp only [↓reduceIte] at hspec; sym => fsteps
  simp only [hr1, ↓reduceIte] at hspec
  by_cases hr0 : root = 0#64
  · subst hr0; simp only [true_or, ↓reduceIte] at hspec; sym => fsteps
  by_cases hsc : isTaggedScalar root = true
  · have hand := (isTaggedScalar_iff_and1_ne root).mp hsc
    simp only [hsc, or_true, ↓reduceIte] at hspec; sym => fsteps
  have hand := (isTaggedScalar_false_iff_and1_eq root).mp (Bool.eq_false_iff.mpr hsc)
  simp only [show ¬ (root = 0#64 ∨ isTaggedScalar root = true) from fun h => h.elim hr0 hsc,
    ↓reduceIte] at hspec
  rcases hspec with ⟨H_heap, H_persist, tree, F, hreal0, hm0, hQ⟩
  cases tree with
  | empty => exact absurd hreal0 hr1
  | node isRed0 l0 k0 v0 r0 =>
  have hmExt0 := lkTwoZoneInv_to_extEmpty hm0
  refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp [hr1] at ht, fun _ =>
    FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp [hr0] at ht, fun _ =>
      FC.Head.head_wp_and rfl rfl (FC.Head.head_wp_cmp_ne rfl rfl
        ⟨fun ht => by simp [hand] at ht, fun _ => ?_⟩)⟩⟩
  apply wp_call_of_spec; refine hTag _ _ _ _ (lkObjTagSpec_of_realizes hreal0 hmExt0 ?_)
  cases isRed0 with
  | true =>
    exact FC.Head.head_wp_cmp_ne rfl rfl
      ⟨fun _ => hQ 0#32 m ⟨Or.inl rfl, hm0⟩, fun hf => by simp at hf⟩
  | false =>
  refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun ht => by simp at ht, fun _ =>
    FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_mul rfl rfl ?_)⟩
  apply wp_call_of_spec; refine hMalloc _ _ _ _ (lkTwoZoneExt_malloc hmExt0 fun raw m1 hres => ?_)
  rcases hres with ⟨rfl, _, hm1⟩ | ⟨rawCap, hrawNe, _, hrawLe, hcap16, _, hrawFit, hrawNone, _, hm1⟩
  · exact FC.Head.head_wp_cmp_eq rfl rfl
      ⟨fun _ => hQ 0#32 m1 ⟨Or.inl rfl, lkTwoZoneExt_empty_to_inv hm1⟩, fun hf => by simp at hf⟩
  dsimp only [Arg.val] at hrawLe hm1; let ext := AllocMap.insert AllocMap.empty raw rawCap
  have h5120 : 5120 ≤ rawCap := by
    simpa [show ((64#64 : BitVec 64) * 2#64 * 40#64).toNat = 5120 by decide] using hrawLe
  obtain ⟨arr0, harr0Len, hmArr0⟩ := rbScratch_arr_split (n := 640) h5120 (by omega) hm1
  let Frame := LkTwoZoneExtInv rt H_heap H_persist ext ⋆ region (raw + 5120#64) (rawCap - 5120) ⋆ F
  rcases rbChkArr_store5 (raw := raw) (base := 0#64) (arr := arr0) root 0#64 0#64 0#64 0#64
    harr0Len (by decide) hmArr0 with ⟨s0, s1, s2, s3, s4, hmInit⟩
  have hinvInit : rbChkStackInv H_heap (rbChkSet5 arr0 0 root 0#64 0#64 0#64 0#64)
      [⟨.node false l0 k0 v0 r0, 0#64, 0#64, 0#64, 0#64⟩] := by
    simpa using rbChkStackInv_push (H := H_heap) (arr := arr0) (stk := [])
      (f := ⟨.node false l0 k0 v0 r0, 0#64, 0#64, 0#64, 0#64⟩) (ptr := root)
      ⟨harr0Len, Nat.zero_le _, fun _ hj => by simp at hj⟩ (by decide) hreal0
  refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp [hrawNe] at ht, fun _ => ?_⟩
  simp only [show (0#64 * 5#64 : BitVec 64) * 8#64 = 0#64 * 8#64 by decide,
    show (0#64 * 5#64 + 1#64 : BitVec 64) * 8#64 = 1#64 * 8#64 by decide,
    show (0#64 * 5#64 + 2#64 : BitVec 64) * 8#64 = 2#64 * 8#64 by decide,
    show (0#64 * 5#64 + 3#64 : BitVec 64) * 8#64 = 3#64 * 8#64 by decide,
    show (0#64 * 5#64 + 4#64 : BitVec 64) * 8#64 = 4#64 * 8#64 by decide] at s0 s1 s2 s3 s4 hmInit
  refine FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨s0,
    FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨s1,
    FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨s2,
    FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨s3,
    FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨s4, ?_⟩)⟩)⟩)⟩)⟩)
  let target := rbCheckInvPure (.node false l0 k0 v0 r0)
  refine wp_while_record (ts := [i64, i32, i64, i32])
    (α := BitVec 64 × BitVec 32 × BitVec 64 × BitVec 32 × List (BitVec 64) × List RbChkFrame)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
    (fun s => if s.2.2.2.1 = 0#32 then 0 else rbStkWeight s.2.2.2.2.2 + 1)
    (fun s => s.1.toNat = s.2.2.2.2.2.length ∧ (s.2.1 = 0#32 ∨ s.2.1 = 1#32) ∧
      (s.2.2.2.1 = 0#32 ∨ s.2.2.2.1 = 1#32) ∧ rbChkStackInv H_heap s.2.2.2.2.1 s.2.2.2.2.2 ∧
      (s.2.2.2.1 = 1#32 → rbCheckDfs 128 s.2.2.2.2.2
        (if s.2.1 = 0#32 then none else some s.2.2.1) = target))
    (fun s => array64 raw s.2.2.2.2.1) Frame
    (fun _ hL => hL (1#64, 0#32, 0#64, 1#32, rbChkSet5 arr0 0 root 0#64 0#64 0#64 0#64,
      [⟨.node false l0 k0 v0 r0, 0#64, 0#64, 0#64, 0#64⟩]) _
      ⟨rfl, Or.inl rfl, Or.inr rfl, hinvInit, fun _ => rfl⟩ hmInit)
    fun _ ⟨top, hasBh, expBh, ok, arr, stk⟩ mL ⟨htopLen, hbh01, hok01, hstkInv, hdfs⟩ hmL ih => ?_
  dsimp only [Blocks.get] at htopLen hbh01 hok01 hstkInv hdfs hmL ⊢
  refine wp_join_group
    (fun _ mE => mL = mE ∧ (ok = 0#32 ∨ (ok = 1#32 ∧ target = true ∧
      rbIsValid (.node false l0 k0 v0 r0))))
    (fun _ _ mE ⟨hmE, hokPost⟩ => ?_) (fun Jexit hJexit => ?_)
  · rcases hmE with rfl
    have hmReg := rbScratch_arr_merge (n := 640) h5120 (by omega) hstkInv.1 hmL
    apply wp_call_of_spec; refine hFree _ _ _ _ (lkTwoZoneExt_free hrawNe (by omega)
      (AllocMap.insert_self _ _ _) hmReg fun mEnd _ hmEnd => ?_)
    dsimp only [Arg.val] at hmEnd; rw [AllocMap.erase_insert_of_none hrawNone] at hmEnd
    exact hQ ok mEnd ⟨hokPost, lkTwoZoneExt_empty_to_inv hmEnd⟩
  by_cases hok0 : ok = 0#32
  · subst hok0; exact FC.Head.head_wp_cmp_ne rfl rfl
      ⟨fun ht => by simp at ht, fun _ => hJexit () mL ⟨rfl, Or.inl rfl⟩⟩
  have hok1 := hok01.resolve_left hok0; subst hok1
  refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
  cases stk with
  | nil =>
    have ht0 : top = 0#64 := BitVec.eq_of_toNat_eq (by simpa using htopLen); subst ht0
    have htr : target = true := by have := hdfs rfl; unfold rbCheckDfs at this; exact this.symm
    exact FC.Head.head_wp_cmp_ugt rfl rfl ⟨fun ht => by simp at ht, fun _ =>
      hJexit () mL ⟨rfl, Or.inr ⟨rfl, htr, rbCheckInvPure_sound htr⟩⟩⟩
  | cons f rest =>
  have htopPos : 0 < top.toNat := by simp at htopLen; omega
  have htopGt : (0#64 : BitVec 64).ult top = true := by simp [BitVec.ult, htopPos]
  refine FC.Head.head_wp_cmp_ugt rfl rfl
    ⟨fun _ => ?_, fun hf => absurd (htopGt.symm.trans hf) (by decide)⟩
  have htop'Nat : (top - 1#64).toNat = rest.length := by
    rw [bv64_sub_toNat (by change 1 ≤ top.toNat; omega), show (1#64 : BitVec 64).toNat = 1 from rfl]
    simp at htopLen; omega
  have hrestLt : rest.length < 128 := by have := hstkInv.2.1; simp at this; omega
  have harrLen : arr.length = 640 := hstkInv.1
  obtain ⟨⟨ptr, hrealF, ha0, ha1, ha2, ha3, ha4⟩, hrestInv⟩ := rbChkStackInv_pop hstkInv
  obtain ⟨hld0, hld1, hld2, hld3, hld4⟩ := rbChkArr_load5 (idx := top - 1#64) harrLen (by omega) hmL
  simp only [htop'Nat, ha0, ha1, ha2, ha3, ha4] at hld0 hld1 hld2 hld3 hld4
  have hdfs1 := hdfs rfl; rcases f with ⟨sub, lo, hi, fl, bd⟩
  dsimp only at hrealF ha0 ha1 ha2 ha3 ha4 hld0 hld1 hld2 hld3 hld4 hdfs1
  refine FC.Head.head_wp_sub rfl rfl (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_mul rfl rfl
    (FC.Head.head_wp_add rfl rfl ⟨ptr, hld0,
    FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl
    (FC.Head.head_wp_add rfl rfl ⟨lo, hld1, FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl
    (FC.Head.head_wp_add rfl rfl ⟨hi, hld2, FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl
    (FC.Head.head_wp_add rfl rfl ⟨fl, hld3, FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl
    (FC.Head.head_wp_add rfl rfl ⟨bd, hld4, ?_⟩))⟩))⟩))⟩))⟩)))
  refine wp_join_group
    (fun p mJ => ∃ arrJ stkJ,
      (if p.2.2.2.1 = 0#32 then 0 else rbStkWeight stkJ + 1) <
        rbStkWeight (⟨sub, lo, hi, fl, bd⟩ :: rest) + 1 ∧
      p.1.toNat = stkJ.length ∧ (p.2.1 = 0#32 ∨ p.2.1 = 1#32) ∧
      (p.2.2.2.1 = 0#32 ∨ p.2.2.2.1 = 1#32) ∧ rbChkStackInv H_heap arrJ stkJ ∧
      (p.2.2.2.1 = 1#32 → rbCheckDfs 128 stkJ
        (if p.2.1 = 0#32 then none else some p.2.2.1) = target) ∧ (array64 raw arrJ ⋆ Frame) mJ)
    (fun _ p mJ ⟨arrJ, stkJ, hdM, htJ, hbJ, hoJ, hiJ, hdfJ, hmJ⟩ =>
      ih (p.1, p.2.1, p.2.2.1, p.2.2.2.1, arrJ, stkJ) mJ hdM ⟨htJ, hbJ, hoJ, hiJ, hdfJ⟩ hmJ)
    fun Jnext hJnext => ?_
  cases sub with
  | empty =>
    have hp1 : ptr = 1#64 := hrealF; subst hp1; unfold rbCheckDfs at hdfs1
    have hOkE : ∀ bh, rbCheckDfs 128 rest (some bh) = target →
        Jnext (top - 1#64, 1#32, bh, 1#32, ()) mL := fun bh h => hJnext _ mL
      ⟨arr, rest, by simp [rbStkWeight, rbTreeNodes], htop'Nat, Or.inr rfl, Or.inr rfl, hrestInv,
        fun _ => by simpa using h, hmL⟩
    refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
    refine wp_join_group (fun p mJ => Jnext (top - 1#64, p.1, p.2.1, p.2.2.1, ()) mJ)
      (fun _ _ _ h => h) fun Je hJe => ?_
    by_cases hbh0 : hasBh = 0#32
    · subst hbh0; simp only [↓reduceIte] at hdfs1
      exact FC.Head.head_wp_cmp_eq rfl rfl
        ⟨fun _ => hJe _ mL (hOkE bd hdfs1), fun hf => by simp at hf⟩
    have hbh1 := hbh01.resolve_left hbh0; subst hbh1
    simp only [show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte] at hdfs1
    refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp at ht, fun _ => ?_⟩
    refine wp_join_group (fun p mJ => Je (1#32, expBh, p.1, ()) mJ)
      (fun _ _ _ h => h) fun Je2 hJe2 => ?_
    by_cases hbdEq : bd = expBh
    · subst hbdEq; simp only [↓reduceIte] at hdfs1
      exact FC.Head.head_wp_cmp_ne rfl rfl
        ⟨fun ht => by simp at ht, fun _ => hJe2 _ mL (hJe _ mL (hOkE bd hdfs1))⟩
    exact FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => hJe2 (0#32, ()) mL (hJe _ mL (hJnext _ mL
      ⟨arr, rest, by simp, htop'Nat, Or.inr rfl, Or.inl rfl, hrestInv,
        fun h => by simp at h, hmL⟩)), fun hf => by simp [hbdEq] at hf⟩
  | node isRed l k v r =>
  have hrealF' := hrealF
  rcases hrealF' with ⟨_, lc, rc, _, hptrNe0, hptrSc, hHpF, _, _, hpayF, _, rfl, hrealL, hrealR⟩
  have hptrNe1 : ptr ≠ 1#64 := fun h => by subst h; exact Bool.noConfusion hptrSc
  have hptrAnd := (isTaggedScalar_false_iff_and1_eq ptr).mp hptrSc
  have hmExtL : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆
      (array64 raw arr ⋆ region (raw + 5120#64) (rawCap - 5120) ⋆ F)) mL := by
    dsimp only [Frame] at hmL; framecalc using hmL
  have hFail : Jnext (top - 1#64, hasBh, expBh, 0#32, ()) mL := hJnext _ mL
    ⟨arr, rest, by simp, htop'Nat, hbh01, Or.inl rfl, hrestInv, fun h => by simp at h, hmL⟩
  refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp [hptrNe1] at ht, fun _ => ?_⟩
  refine wp_join_group (fun p mJ => Jnext (p.1, hasBh, expBh, p.2.1, ()) mJ)
    (fun _ _ _ h => h) fun Js0 hJs0 => ?_
  refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp [hptrNe0] at ht, fun _ =>
    FC.Head.head_wp_and rfl rfl (FC.Head.head_wp_cmp_ne rfl rfl
      ⟨fun ht => by simp [hptrAnd] at ht, fun _ => ?_⟩)⟩
  apply wp_call_of_spec; refine hTag _ _ _ _ (lkObjTagSpec_of_realizes hrealF hmExtL ?_)
  refine wp_join_group (fun p mJ => Js0 p mJ) (fun _ _ _ h => h) fun Js1 hJs1 => ?_
  refine wp_join_group (fun _ mJ => mL = mJ) (fun _ _ mJ hmJ => ?_) (fun Jtag hJtag => ?_)
  rotate_left 1
  · cases isRed
    · exact FC.Head.head_wp_cmp_ne rfl rfl ⟨fun ht => by simp at ht, fun _ => hJtag () mL rfl⟩
    · exact FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => FC.Head.head_wp_cmp_ne rfl rfl
        ⟨fun ht => by simp at ht, fun _ => hJtag () mL rfl⟩, fun hf => by simp at hf⟩
  rcases hmJ with rfl; dsimp only [Blocks.get]
  apply wp_call_of_spec; refine hGetU64 _ _ _ _ (lkCtorGetU64Spec_of_rb hHpF hpayF hmExtL ?_)
  refine wp_join_group (fun p mJ => Js1 p mJ) (fun _ _ _ h => h) fun Js2 hJs2 => ?_
  have hFail2 : Js2 (top - 1#64, 0#32, ()) mL := hJs2 _ mL (hJs1 _ mL (hJs0 _ mL hFail))
  unfold rbCheckDfs at hdfs1
  by_cases hb1 : (fl &&& 1#64) ≠ 0#64 ∧ k ≤ lo
  · refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) fun _ _ => ?_
    have hule : k.ule lo = true := by simp [BitVec.ule, BitVec.le_def.mp hb1.2]
    exact FC.Head.head_wp_and rfl rfl (FC.Head.head_wp_cmp_ne rfl rfl
      ⟨fun _ => FC.Head.head_wp_cmp_ule rfl rfl ⟨fun _ => hFail2, fun hf => by simp [hule] at hf⟩,
       fun hf => by simp [hb1.1] at hf⟩)
  refine wp_join_group (fun _ mJ => mL = mJ) (fun _ _ mJ hmJ => ?_) (fun Jb1 hJb1 => ?_)
  rotate_left 1
  · exact FC.Head.head_wp_and rfl rfl (FC.Head.head_wp_cmp_ne rfl rfl
      ⟨fun ht => FC.Head.head_wp_cmp_ule rfl rfl
        ⟨fun hle => absurd ⟨by simpa using ht, by
            simp [BitVec.ule] at hle; exact BitVec.le_def.mpr (of_decide_eq_true hle)⟩ hb1,
         fun _ => hJb1 () mL rfl⟩, fun _ => hJb1 () mL rfl⟩)
  rcases hmJ with rfl; dsimp only [Blocks.get]
  by_cases hb2 : (fl &&& 2#64) ≠ 0#64 ∧ hi ≤ k
  · refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) fun _ _ => ?_
    have huge : hi.ule k = true := by simp [BitVec.ule, BitVec.le_def.mp hb2.2]
    exact FC.Head.head_wp_and rfl rfl (FC.Head.head_wp_cmp_ne rfl rfl
      ⟨fun _ => FC.Head.head_wp_cmp_uge rfl rfl ⟨fun _ => hFail2, fun hf => by simp [huge] at hf⟩,
       fun hf => by simp [hb2.1] at hf⟩)
  rw [ite_eq_right (fun h => h.elim hb1 hb2)] at hdfs1
  refine wp_join_group (fun _ mJ => mL = mJ) (fun _ _ mJ hmJ => ?_) (fun Jb2 hJb2 => ?_)
  rotate_left 1
  · exact FC.Head.head_wp_and rfl rfl (FC.Head.head_wp_cmp_ne rfl rfl
      ⟨fun ht => FC.Head.head_wp_cmp_uge rfl rfl
        ⟨fun hge => absurd ⟨by simpa using ht, by
            simp [BitVec.ule] at hge; exact BitVec.le_def.mpr (of_decide_eq_true hge)⟩ hb2,
         fun _ => hJb2 () mL rfl⟩, fun _ => hJb2 () mL rfl⟩)
  rcases hmJ with rfl
  apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb0 hHpF hpayF hmExtL ?_)
  apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb1 hHpF hpayF hmExtL ?_)
  refine wp_join_group (fun p mJ => Js2 p mJ) (fun _ _ _ h => h) fun Js3 hJs3 => ?_
  have hFail3 : Js3 (top - 1#64, 0#32, ()) mL := hJs3 _ mL hFail2
  refine wp_join_group
    (fun _ mJ => mL = mJ ∧ ¬ (isRed = true ∧ (rbIsRed l = true ∨ rbIsRed r = true)))
    (fun _ _ mJ ⟨hmJ, hrr⟩ => ?_) (fun Jrr hJrr => ?_)
  rotate_left 1
  · cases isRed with
    | false =>
      exact FC.Head.head_wp_cmp_eq rfl rfl
        ⟨fun ht => by simp at ht, fun _ => hJrr () mL ⟨rfl, by simp⟩⟩
    | true =>
      refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
      apply wp_call_of_spec; refine hIsRed _ _ _ _ (lkRbIsRedSpec_of_realizes hrealL hmExtL ?_)
      cases hrl : rbIsRed l
      · refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun ht => by simp at ht, fun _ => ?_⟩
        apply wp_call_of_spec; refine hIsRed _ _ _ _ (lkRbIsRedSpec_of_realizes hrealR hmExtL ?_)
        cases hrr' : rbIsRed r
        · exact FC.Head.head_wp_cmp_ne rfl rfl
            ⟨fun ht => by simp at ht, fun _ => hJrr () mL ⟨rfl, by simp [hrl, hrr']⟩⟩
        · exact FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => hFail3, fun hf => by simp at hf⟩
      · exact FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => hFail3, fun hf => by simp at hf⟩
  rcases hmJ with rfl; rw [ite_eq_right hrr] at hdfs1; dsimp only [Blocks.get]
  refine wp_join_group (fun p mJ => Js3 p mJ) (fun _ _ _ h => h) fun Js4 hJs4 => ?_
  have hadd2 : ((top - 1#64) + 2#64).toNat = rest.length + 2 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, htop'Nat]; omega
  by_cases hcap : 128 < rest.length + 2
  · have hgt : (128#64 : BitVec 64).ult ((top - 1#64) + 2#64) = true := by
      simp [BitVec.ult, hadd2, hcap]
    exact FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_cmp_ugt rfl rfl
      ⟨fun _ => hJs4 _ mL hFail3, fun hf => absurd (hgt.symm.trans hf) (by decide)⟩)
  rw [ite_eq_right hcap] at hdfs1
  have hgt : (128#64 : BitVec 64).ult ((top - 1#64) + 2#64) = false := by
    simp [BitVec.ult, hadd2, hcap]
  refine FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_cmp_ugt rfl rfl
    ⟨fun ht => absurd (ht.symm.trans hgt) (by decide), fun _ => ?_⟩)
  let nbd := if isRed then bd else bd + 1#64
  let fR : RbChkFrame := ⟨r, k, hi, fl ||| 1#64, nbd⟩
  let fL : RbChkFrame := ⟨l, lo, k, fl ||| 2#64, nbd⟩
  refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
    (fun v mB => v = nbd ∧ mL = mB) (fun _ v mB ⟨hv, hmB⟩ => ?_) (fun Jbd hJbd => ?_)
  rotate_left 1
  · cases isRed
    · exact FC.Head.head_wp_cmp_eq rfl rfl
        ⟨fun _ => FC.Head.head_wp_add rfl rfl (hJbd (bd + 1#64) mL ⟨rfl, rfl⟩),
         fun hf => by simp at hf⟩
    · exact FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp at ht, fun _ => hJbd bd mL ⟨rfl, rfl⟩⟩
  subst hv; rcases hmB with rfl; dsimp only [Blocks.get]
  rcases rbChkArr_store5 (raw := raw) (base := top - 1#64) (arr := arr) rc k hi (fl ||| 1#64) nbd
    harrLen (by omega) hmL with ⟨sr0, sr1, sr2, sr3, sr4, hmR⟩
  let arrR := rbChkSet5 arr ((top - 1#64).toNat * 5) rc k hi (fl ||| 1#64) nbd
  have htop1Nat : ((top - 1#64) + 1#64).toNat = rest.length + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, htop'Nat]; omega
  rcases rbChkArr_store5 (raw := raw) (base := (top - 1#64) + 1#64) (arr := arrR) lc lo k
    (fl ||| 2#64) nbd (by simp [arrR, harrLen]) (by omega) hmR with ⟨sl0, sl1, sl2, sl3, sl4, hmL2⟩
  let arrL := rbChkSet5 arrR (((top - 1#64) + 1#64).toNat * 5) lc lo k (fl ||| 2#64) nbd
  have hinvR : rbChkStackInv H_heap arrR (fR :: rest) := by
    simpa [arrR, htop'Nat, fR] using rbChkStackInv_push hrestInv (by omega) (f := fR) hrealR
  have hinvL : rbChkStackInv H_heap arrL (fL :: fR :: rest) := by
    simpa [arrL, htop1Nat, fL] using rbChkStackInv_push hinvR (by simp; omega) (f := fL) hrealL
  have htop2Nat : (((top - 1#64) + 1#64) + 1#64).toNat = (fL :: fR :: rest).length := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, htop1Nat, List.length_cons]; omega
  have hGoL : Js4 (((top - 1#64) + 1#64) + 1#64, 1#32, ()) _ :=
    hJs4 _ _ (hJs3 _ _ (hJs2 _ _ (hJs1 _ _ (hJs0 _ _ (hJnext _ _
      ⟨arrL, fL :: fR :: rest, by simp [rbStkWeight, fL, fR, rbTreeNodes]; omega,
        htop2Nat, hbh01, Or.inr rfl, hinvL, fun _ => hdfs1, hmL2⟩)))))
  exact FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨sr0,
    FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨sr1,
    FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨sr2,
    FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl
      (FC.Head.head_wp_or rfl rfl ⟨sr3, FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl
    (FC.Head.head_wp_add rfl rfl ⟨sr4, FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl
    (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨sl0, FC.Head.head_wp_add rfl rfl
    (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨sl1, FC.Head.head_wp_add rfl rfl
    (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨sl2, FC.Head.head_wp_add rfl rfl
    (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_or rfl rfl ⟨sl3,
    FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨sl4,
    FC.Head.head_wp_add rfl rfl hGoL⟩))⟩)))⟩))⟩))⟩)))⟩))⟩)))⟩))⟩))⟩))

/-! ## 5. `lk_rb_insert`: Zipper Model, Readiness, Specification & WP Proof -/

/-- One zipper frame recording a parent node visited during `lk_rb_insert`'s descent. -/
structure RbZipFrame where
  isRed : Bool
  goRight : Bool
  sib : RbTree
  key : BitVec 64
  val : BitVec 64
  deriving DecidableEq, Repr

/-- Node count of `RbTree` for strict descent termination. -/
@[expose] def rbTreeSize : RbTree → Nat
  | .empty => 0
  | .node _ l _ _ r => 1 + rbTreeSize l + rbTreeSize r

/-- Pure zipper rebuild (`bal = false` for update, `bal = true` for Okasaki insert). -/
@[expose] def rbZipRebuild (bal : Bool) : List RbZipFrame → RbTree → RbTree
  | [], acc => acc
  | f :: rest, acc =>
    let l := if f.goRight then f.sib else acc; let r := if f.goRight then acc else f.sib
    rbZipRebuild bal rest
      (if bal then RbTree.balance f.isRed l f.key f.val r else .node f.isRed l f.key f.val r)

/-- Pure recursive Okasaki insert (used when `key` is absent from the tree). -/
@[expose] def rbInsAux (key val : BitVec 64) : RbTree → RbTree
  | .empty => .node true .empty key val .empty
  | .node isRed l k v r => if key = k then .node isRed l key val r
      else if key < k then RbTree.balance isRed (rbInsAux key val l) k v r
      else RbTree.balance isRed l k v (rbInsAux key val r)

/-- Pure recursive in-place-color key update (used when `key` is present in the tree). -/
@[expose] def rbUpdAux (key val : BitVec 64) : RbTree → RbTree
  | .empty => .empty
  | .node isRed l k v r => if key = k then .node isRed l key val r
      else if key < k then .node isRed (rbUpdAux key val l) k v r
      else .node isRed l k v (rbUpdAux key val r)

/-- Exact pure functional model of `lk_rb_insert(rt, root, key, val)`. -/
@[expose] def rbInsertModel (key val : BitVec 64) : RbTree → RbTree
  | .empty => .node false .empty key val .empty
  | t => RbTree.makeBlack (if (t.find key).isSome then rbUpdAux key val t else rbInsAux key val t)

/-- Concrete zipper stack invariant over the `128`-word (`1024` B) scratch array `stk`. -/
@[expose] def LkRbZipRealizes (H : LkHeapMap) (arr : List (BitVec 64))
    (zip : List RbZipFrame) : Prop :=
  ∃ (hlen : arr.length = 128) (hzle : zip.length ≤ 64), ∀ j (hj : j < zip.length),
    let f := zip[zip.length - 1 - j]'(by omega)
    arr[j * 2 + 1]'(by omega) = (if f.goRight then 1#64 else 0#64) ∧
    ∃ (e : LkHeapObj) (lp rp : BitVec 64),
      H (arr[j * 2]'(by omega)) = some e ∧ e.hdr.tag = (if f.isRed then 1#8 else 0#8) ∧
      e.hdr.other = 3#8 ∧ e.pay = .ctor [lp, rp, f.val] (scalarToBytes i64 f.key) ∧
      (if f.goRight then f.sib.Realizes H lp else f.sib.Realizes H rp)

/-- Freshly allocated exclusive (`rc = 1`) RB root realizing `accTree` in `H`, disjoint from its
own subtrees so FBIP `lk_rb_make_black` mutates `tag := 0` in place without invalidating children.
-/
@[expose] def LkFreshRbRoot (H : LkHeapMap) (accTree : RbTree) (acc : BitVec 64) : Prop :=
  ∃ isRed l k v r eo lp rp, accTree = .node isRed l k v r ∧
    acc ≠ 0#64 ∧ isTaggedScalar acc = false ∧ H acc = some eo ∧ eo.hdr.rc = 1#32 ∧
    eo.hdr.tag = (if isRed then 1#8 else 0#8) ∧ eo.hdr.other = 3#8 ∧
    eo.pay = .ctor [lp, rp, v] (scalarToBytes i64 k) ∧
    l.Realizes (H.erase acc) lp ∧ r.Realizes (H.erase acc) rp

/-- Readiness of a single `lk_rb_insert` balance/rebuild ascent step on `(H, arr, zip, acc)`. -/
@[expose] def LkRbInsStepReady (rt : BitVec 64) (P : LkPersistMap) (m0 : Mem 64) (bal : Bool)
    (H : LkHeapMap) (arr : List (BitVec 64)) (f : RbZipFrame) (rest : List RbZipFrame)
    (accTree : RbTree) (acc sibPtr : BitVec 64) : Prop :=
  let H1 := lkTwoZoneShareStep H f.val; let H2 := lkTwoZoneShareStep H1 sibPtr
  let lPtr := if f.goRight then sibPtr else acc; let rPtr := if f.goRight then acc else sibPtr
  let lT := if f.goRight then f.sib else accTree; let rT := if f.goRight then accTree else f.sib
  LkTwoZoneWf P H f.val ∧ LkTwoZoneWf P H1 sibPtr ∧
  ∀ mS, (∀ c, LkHasDelCap rt c m0 → LkHasDelCap rt c mS) →
    if bal = false then ∃ H_oom, LkMkNodeReady rt P H2 lPtr rPtr f.val H_oom mS
    else ∃ plan?, LkRbBalCase H2 P (if f.isRed then 1#32 else 0#32) lPtr rPtr f.key f.val plan? ∧
      match plan? with
      | none => RbTree.balance f.isRed lT f.key f.val rT = .node f.isRed lT f.key f.val rT ∧
          ∃ H_oom, LkMkNodeReady rt P H2 lPtr rPtr f.val H_oom mS
      | some pl => ∃ H6 aT bT cT dT, LkRbRotReady rt P H2 H6 pl mS ∧
          LkRbZipRealizes H6 arr rest ∧
          RbTree.balance f.isRed lT f.key f.val rT =
            .node true (.node false aT pl.lx pl.lxv bT) pl.yk pl.yv
              (.node false cT pl.rx pl.rxv dT) ∧
          aT.Realizes H6 pl.la ∧ bT.Realizes H6 pl.lb ∧
          cT.Realizes H6 pl.ra ∧ dT.Realizes H6 pl.rb

/-- `lk_rb_insert(rt, root, key, val)`: persistent path-copying Okasaki RB-tree insertion over
`LkTwoZoneInv`. Handles empty/scalar root, null root, OOM or `depth ≥ 64` abort (`0#64`, zero
leaks), key update (`found != 0`), and fresh Okasaki-balanced insertion (`found = 0`) realizing
`rbInsertModel key val tree` at `res`. -/
@[expose] def lkRbInsertSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, root, key, val, ()) m Q _ =>
    if root = 1#64 ∨ isTaggedScalar root = true then
      ∃ (H_heap H_oom : LkHeapMap) (H_persist : LkPersistMap) (F : Mem 64 → Prop),
        LkTwoZoneWf H_persist H_heap val ∧
        LkMkNodeReady rt H_persist (lkTwoZoneShareStep H_heap val) 1#64 1#64 val H_oom m ∧
        (LkTwoZoneInv rt H_heap H_persist ⋆ F) m ∧
        ∀ res m', ((res = 0#64 ∧ ∃ H', (LkTwoZoneInv rt H' H_persist ⋆ F) m') ∨
          (res ≠ 0#64 ∧ ∃ H', (rbInsertModel key val .empty).Realizes H' res ∧
            (LkTwoZoneInv rt H' H_persist ⋆ F) m')) → Q (res, ()) m'
    else if root = 0#64 then Q (0#64, ()) m
    else
      ∃ (H_heap : LkHeapMap) (H_persist : LkPersistMap) (tree : RbTree) (F : Mem 64 → Prop),
        tree.Realizes H_heap root ∧ (LkTwoZoneInv rt H_heap H_persist ⋆ F) m ∧
        (∀ isRed cl cr ck cv lp clP crP m1, (RbTree.node isRed cl ck cv cr).Realizes H_heap lp →
          ck = key → (∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m1) →
          ∀ eo, H_heap lp = some eo → eo.pay = .ctor [clP, crP, cv] (scalarToBytes i64 ck) →
          let H1 := lkTwoZoneShareStep H_heap clP; let H2 := lkTwoZoneShareStep H1 crP
          LkTwoZoneWf H_persist H_heap clP ∧ LkTwoZoneWf H_persist H1 crP ∧
          LkTwoZoneWf H_persist H2 val ∧
          ∃ H_oom, LkMkNodeReady rt H_persist (lkTwoZoneShareStep H2 val) clP crP val H_oom m1) ∧
        (LkTwoZoneWf H_persist H_heap val ∧
          ∀ m1, (∀ c, LkHasDelCap rt c m → LkHasDelCap rt c m1) →
            ∃ H_oom, LkMkNodeReady rt H_persist (lkTwoZoneShareStep H_heap val)
              1#64 1#64 val H_oom m1) ∧
        (∀ bal H arr f rest accTree acc sibPtr,
          LkFreshRbRoot H accTree acc → LkRbZipRealizes H arr rest → f.sib.Realizes H sibPtr →
          LkRbInsStepReady rt H_persist m bal H arr f rest accTree acc sibPtr) ∧
        ∀ res m', ((res = 0#64 ∧ ∃ H_oom, (LkTwoZoneInv rt H_oom H_persist ⋆ F) m') ∨
          (res ≠ 0#64 ∧ ∃ H', (rbInsertModel key val tree).Realizes H' res ∧
            (LkTwoZoneInv rt H' H_persist ⋆ F) m')) → Q (res, ()) m'

theorem lkRbInsertSpec_xfree : lkRbInsertSpec.XFree := by xfree

end

private abbrev LkHeapMono (H1 H2 : LkHeapMap) : Prop :=
  ∀ p e, H1 p = some e → ∃ e', H2 p = some e' ∧
    e'.hdr.tag = e.hdr.tag ∧ e'.hdr.other = e.hdr.other ∧ e'.pay = e.pay

private theorem rbTree_realizes_mono {H1 H2 : LkHeapMap} (hmono : LkHeapMono H1 H2) :
    ∀ {t : RbTree} {p : BitVec 64}, t.Realizes H1 p → t.Realizes H2 p
  | .empty, _, h => h
  | .node _ _ _ _ _, _, ⟨e, lp, rp, sc, h0, hsc, hH, htag, hoth, hpay, hlen, heq, hl, hr⟩ =>
    let ⟨e', hH', ht', ho', hp'⟩ := hmono _ e hH
    ⟨e', lp, rp, sc, h0, hsc, hH', ht'.trans htag, ho'.trans hoth, hp'.trans hpay,
      hlen, heq, rbTree_realizes_mono hmono hl, rbTree_realizes_mono hmono hr⟩

private theorem lkIncRcN_tag_other (h : LeanObjHdr) :
    (lkIncRcN h 1).tag = h.tag ∧ (lkIncRcN h 1).other = h.other := by
  unfold lkIncRcN; split
  · exact ⟨rfl, rfl⟩
  · split
    · split <;> exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩

private theorem lkHeap_mono_inc (H : LkHeapMap) (q : BitVec 64) :
    LkHeapMono H (lkTwoZoneShareStep H q) := by
  intro p e hHp; unfold lkTwoZoneShareStep
  by_cases hskip : q = 0#64 ∨ isTaggedScalar q = true
  · rw [ite_eq_left hskip]; exact ⟨e, hHp, rfl, rfl, rfl⟩
  · rw [ite_eq_right hskip]; unfold LkHeapMap.incAtN
    cases hHq : H q with
    | none => exact ⟨e, hHp, rfl, rfl, rfl⟩
    | some eq =>
      by_cases hpq : p = q
      · subst hpq; rw [hHq, Option.some.injEq] at hHp; subst hHp
        exact ⟨_, lkHeapMap_insert_self _ _ _, (lkIncRcN_tag_other eq.hdr).1,
          (lkIncRcN_tag_other eq.hdr).2, rfl⟩
      · exact ⟨e, by dsimp only; rw [lkHeapMap_insert_ne _ hpq]; exact hHp, rfl, rfl, rfl⟩

private theorem lkHeap_mono_trans {H1 H2 H3 : LkHeapMap}
    (h12 : LkHeapMono H1 H2) (h23 : LkHeapMono H2 H3) : LkHeapMono H1 H3 :=
  fun p e hp =>
    let ⟨e1, h1, ht1, ho1, hp1⟩ := h12 p e hp
    let ⟨e2, h2, ht2, ho2, hp2⟩ := h23 p e1 h1
    ⟨e2, h2, ht2.trans ht1, ho2.trans ho1, hp2.trans hp1⟩

private theorem lkHeap_mono_insert_fresh {H : LkHeapMap} {n : BitVec 64} {eo : LkHeapObj}
    (hn : H n = none) : LkHeapMono H (H.insert n eo) := fun p e hHp =>
  ⟨e, by rw [lkHeapMap_insert_ne _ fun h => by subst h; rw [hn] at hHp; nomatch hHp]; exact hHp,
    rfl, rfl, rfl⟩

private theorem lkHeap_mono_erase (H : LkHeapMap) (p : BitVec 64) :
    LkHeapMono (H.erase p) H := fun q e hq => by
  by_cases hqp : q = p
  · subst hqp; simp [LkHeapMap.erase] at hq
  · rw [lkHeapMap_erase_ne _ hqp] at hq; exact ⟨e, hq, rfl, rfl, rfl⟩

private theorem lkHeap_mono_erase_insert (H : LkHeapMap) (p : BitVec 64) (eo : LkHeapObj) :
    LkHeapMono (H.erase p) (H.insert p eo) := fun q e hq => by
  by_cases hqp : q = p
  · subst hqp; simp [LkHeapMap.erase] at hq
  · rw [lkHeapMap_erase_ne _ hqp] at hq
    exact ⟨e, by rw [lkHeapMap_insert_ne _ hqp]; exact hq, rfl, rfl, rfl⟩

private theorem lkRbZipRealizes_mono {H1 H2 : LkHeapMap} {arr : List (BitVec 64)}
    {zip : List RbZipFrame} (hmono : LkHeapMono H1 H2) (hz : LkRbZipRealizes H1 arr zip) :
    LkRbZipRealizes H2 arr zip := by
  rcases hz with ⟨hl, hle, hall⟩; refine ⟨hl, hle, fun j hj => ?_⟩
  obtain ⟨hdir, e, lp, rp, hH, htag, hoth, hpay, hsib⟩ := hall j hj
  obtain ⟨e', hH', ht', ho', hp'⟩ := hmono _ e hH
  refine ⟨hdir, e', lp, rp, hH', ht'.trans htag, ho'.trans hoth, hp'.trans hpay, ?_⟩
  cases hgr : (zip[zip.length - 1 - j]'(by omega)).goRight <;>
    simp only [hgr, Bool.false_eq_true, ↓reduceIte] at hsib ⊢ <;>
    exact rbTree_realizes_mono hmono hsib

private theorem lkRbZipRealizes_pop {H : LkHeapMap} {arr : List (BitVec 64)}
    {f : RbZipFrame} {rest : List RbZipFrame} (hz : LkRbZipRealizes H arr (f :: rest)) :
    (arr[rest.length * 2 + 1]'(by rcases hz with ⟨hl, hs, _⟩; simp at hs; omega) =
        (if f.goRight then 1#64 else 0#64) ∧
      ∃ (e : LkHeapObj) (lp rp : BitVec 64),
        H (arr[rest.length * 2]'(by rcases hz with ⟨hl, hs, _⟩; simp at hs; omega)) = some e ∧
        e.hdr.tag = (if f.isRed then 1#8 else 0#8) ∧ e.hdr.other = 3#8 ∧
        e.pay = .ctor [lp, rp, f.val] (scalarToBytes i64 f.key) ∧
        (if f.goRight then f.sib.Realizes H lp else f.sib.Realizes H rp)) ∧
    LkRbZipRealizes H arr rest := by
  rcases hz with ⟨hl, hs, hall⟩
  refine ⟨?_, hl, by simp at hs; omega, fun j hj => ?_⟩
  · simpa [show (f :: rest).length - 1 - rest.length = 0 by simp] using hall rest.length (by simp)
  · have h := hall j (by simp; omega)
    simp only [List.length_cons, Nat.add_sub_cancel,
      show rest.length - j = (rest.length - 1 - j) + 1 by omega, List.getElem_cons_succ] at h
    exact h

private theorem lkRbZipRealizes_push {H : LkHeapMap} {arr : List (BitVec 64)}
    {zip : List RbZipFrame} {f : RbZipFrame} {p lp rp : BitVec 64} {e : LkHeapObj}
    (hz : LkRbZipRealizes H arr zip) (hlt : zip.length < 64)
    (hH : H p = some e) (htag : e.hdr.tag = (if f.isRed then 1#8 else 0#8))
    (hoth : e.hdr.other = 3#8) (hpay : e.pay = .ctor [lp, rp, f.val] (scalarToBytes i64 f.key))
    (hsib : if f.goRight then f.sib.Realizes H lp else f.sib.Realizes H rp) :
    LkRbZipRealizes H ((arr.set (zip.length * 2) p).set (zip.length * 2 + 1)
      (if f.goRight then 1#64 else 0#64)) (f :: zip) := by
  rcases hz with ⟨hl, hs, hall⟩
  refine ⟨by simp [hl], by simp; omega, fun j hj => ?_⟩
  simp only [List.length_cons] at hj ⊢
  by_cases hje : j = zip.length
  · subst hje; have h0 : zip.length + 1 - 1 - zip.length = 0 := by omega
    refine ⟨by simp only [h0, List.getElem_cons_zero, List.getElem_set_self],
      e, lp, rp, ?_, by simpa [h0] using htag, hoth, by simpa [h0] using hpay,
      by simpa [h0] using hsib⟩
    rw [List.getElem_set_ne (by omega), List.getElem_set_self]; exact hH
  · have hidx : zip.length + 1 - 1 - j = (zip.length - 1 - j) + 1 := by omega
    simp only [hidx, List.getElem_cons_succ]
    repeat rw [List.getElem_set_ne (by omega)]
    exact hall j (by omega)

private theorem lkFreshRbRoot_to_realizes {H : LkHeapMap} {t : RbTree} {p : BitVec 64}
    (hf : LkFreshRbRoot H t p) : t.Realizes H p := by
  rcases hf with ⟨_, _, k, _, _, eo, lp, rp, rfl, hp0, hsc, hH, _, htag, hoth, hpay, hl, hr⟩
  exact ⟨eo, lp, rp, scalarToBytes i64 k, hp0, hsc, hH, htag, hoth, hpay, Int.toBytes_length 8 _,
    rfl, rbTree_realizes_mono (lkHeap_mono_erase H p) hl,
    rbTree_realizes_mono (lkHeap_mono_erase H p) hr⟩

private theorem lkFreshRbRoot_of_mkNode {H : LkHeapMap} {l r : RbTree}
    {n lp rp k v : BitVec 64} {isRed : Bool} {cap : Nat}
    (hn0 : n ≠ 0#64) (hnsc : isTaggedScalar n = false) (hHn : H n = none)
    (hl : l.Realizes H lp) (hr : r.Realizes H rp) :
    LkFreshRbRoot (H.insert n (lkRbNodeObj (if isRed then 1 else 0) cap lp rp v k))
      (.node isRed l k v r) n := by
  have her : (H.insert n (lkRbNodeObj (if isRed then 1 else 0) cap lp rp v k)).erase n = H := by
    funext q; by_cases hq : q = n <;> simp [LkHeapMap.erase, LkHeapMap.insert, hq, hHn]
  refine ⟨isRed, l, k, v, r, _, lp, rp, rfl, hn0, hnsc, lkHeapMap_insert_self _ _ _, rfl,
    by dsimp only; cases isRed <;> decide, rfl, rfl, by rwa [her], by rwa [her]⟩

private theorem lkFreshRbRoot_of_rot {H6 : LkHeapMap} {pl : LkRbRotPlan}
    {aT bT cT dT : RbTree} {lb rb res : BitVec 64} {capL capR capN : Nat}
    (hlb0 : lb ≠ 0#64) (hlbS : isTaggedScalar lb = false) (hHlb : H6 lb = none)
    (hrb0 : rb ≠ 0#64) (hrbS : isTaggedScalar rb = false)
    (hHrb : (H6.insert lb (lkRbNodeObj 0 capL pl.la pl.lb pl.lxv pl.lx)) rb = none)
    (hres0 : res ≠ 0#64) (hresS : isTaggedScalar res = false)
    (hHres : ((H6.insert lb (lkRbNodeObj 0 capL pl.la pl.lb pl.lxv pl.lx)).insert rb
      (lkRbNodeObj 0 capR pl.ra pl.rb pl.rxv pl.rx)) res = none)
    (ha : aT.Realizes H6 pl.la) (hb : bT.Realizes H6 pl.lb)
    (hc : cT.Realizes H6 pl.ra) (hd : dT.Realizes H6 pl.rb) :
    let H7 := H6.insert lb (lkRbNodeObj 0 capL pl.la pl.lb pl.lxv pl.lx)
    let H8 := H7.insert rb (lkRbNodeObj 0 capR pl.ra pl.rb pl.rxv pl.rx)
    LkFreshRbRoot (H8.insert res (lkRbNodeObj 1 capN lb rb pl.yv pl.yk))
      (.node true (.node false aT pl.lx pl.lxv bT) pl.yk pl.yv (.node false cT pl.rx pl.rxv dT))
      res :=
  lkFreshRbRoot_of_mkNode (isRed := true) (k := pl.yk) (v := pl.yv) (cap := capN) hres0 hresS hHres
    (rbTree_realizes_mono
      (lkHeap_mono_insert_fresh (eo := lkRbNodeObj 0 capR pl.ra pl.rb pl.rxv pl.rx) hHrb)
      (lkFreshRbRoot_to_realizes (lkFreshRbRoot_of_mkNode (isRed := false)
        (k := pl.lx) (v := pl.lxv) (cap := capL) hlb0 hlbS hHlb ha hb)))
    (lkFreshRbRoot_to_realizes (lkFreshRbRoot_of_mkNode (isRed := false)
      (k := pl.rx) (v := pl.rxv) (cap := capR) hrb0 hrbS hHrb
      (rbTree_realizes_mono (lkHeap_mono_insert_fresh hHlb) hc)
      (rbTree_realizes_mono (lkHeap_mono_insert_fresh hHlb) hd)))

private theorem lkRbMakeBlackSpec_of_fresh {rt acc : BitVec 64} {H : LkHeapMap}
    {P : LkPersistMap} {t : RbTree} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hf : LkFreshRbRoot H t acc) (hm : (LkTwoZoneInv rt H P ⋆ F) m)
    (hQ : ∀ H' m', (RbTree.makeBlack t).Realizes H' acc → (LkTwoZoneInv rt H' P ⋆ F) m' →
      Q (acc, ()) m') : lkRbMakeBlackSpec (rt, acc, ()) m Q X := by
  rcases hf with ⟨isRed, l, k, v, r, eo, lp, rp, rfl, ha0, hsc, hH, hrc1, htag, hoth, hpay, hl, hr⟩
  dsimp only [lkRbMakeBlackSpec]; rw [ite_eq_right (fun hx => hx.elim ha0 (by simp [hsc]))]
  refine ⟨H, P, eo, lp, rp, v, k, F, hH, hpay, hm, ?_⟩
  cases isRed with
  | false =>
    rw [ite_eq_left (by simpa using htag)]
    exact hQ H m (lkFreshRbRoot_to_realizes ⟨false, l, k, v, r, eo, lp, rp, rfl, ha0, hsc, hH,
      hrc1, htag, hoth, hpay, hl, hr⟩) hm
  | true =>
    rw [ite_eq_right (by rw [htag]; decide), ite_eq_left (by unfold lkRcIsExcl; simp [hrc1])]
    intro m' _ hm'; let eo' : LkHeapObj := { eo with hdr := { eo.hdr with tag := 0#8 } }
    exact hQ (H.insert acc eo') m' ⟨eo', lp, rp, scalarToBytes i64 k, ha0, hsc,
      lkHeapMap_insert_self _ _ _, rfl, hoth, hpay, Int.toBytes_length 8 _, rfl,
      rbTree_realizes_mono (lkHeap_mono_erase_insert H acc eo') hl,
      rbTree_realizes_mono (lkHeap_mono_erase_insert H acc eo') hr⟩ hm'

private theorem rbIns_stk_addr (raw d : BitVec 64) (off : Nat) (hd : d.toNat < 64) :
    raw + ((d <<< 1#64) + BitVec.ofNat 64 off) * 8#64 =
      raw + BitVec.ofNat 64 (8 * (d.toNat * 2 + off)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hsh : (d <<< 1#64).toNat = d.toNat * 2 := by
    rw [show d <<< 1#64 = d <<< (1 : Nat) from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.toNat_mul, BitVec.toNat_add, hsh, BitVec.toNat_ofNat]; omega

private theorem rbIns_stk_addr0 (raw d : BitVec 64) (hd : d.toNat < 64) :
    raw + (d <<< 1#64) * 8#64 = raw + BitVec.ofNat 64 (8 * (d.toNat * 2)) := by
  simpa using rbIns_stk_addr raw d 0 hd

private theorem rbIns_extFramed {raw : BitVec 64} {rawCap : Nat} {arr : List (BitVec 64)}
    {F : Mem 64 → Prop} (hlen : arr.length = 128) :
    LkExtFramed (AllocMap.insert AllocMap.empty raw rawCap)
      (array64 raw arr ⋆ region (raw + 1024#64) (rawCap - 1024) ⋆ F) :=
  lkExtFramed_insert (fun _ hm => sep_mem_of_left hm (fun _ h =>
    mem_dom_of_array64_pos (by omega) h)) (lkExtFramed_empty _)

private theorem rbIns_free_oom_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    {rt raw : BitVec 64} {rawCap : Nat} {H : LkHeapMap} {P : LkPersistMap}
    {arr : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hrawNe : raw ≠ 0#64) (h1024 : 1024 ≤ rawCap) (hfit : rawCap ≤ 2 ^ 64)
    (harrLen : arr.length = 128)
    (hm : (LkTwoZoneExtInv rt H P (AllocMap.insert AllocMap.empty raw rawCap) ⋆
      (array64 raw arr ⋆ region (raw + 1024#64) (rawCap - 1024) ⋆ F)) m)
    (hQ : ∀ m', (LkTwoZoneInv rt H P ⋆ F) m' → Q (0#64, ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
      (Arg.var rt, Arg.var raw, ()) fun _ => Expr.ret (Arg.imm 0, ())) m := by
  have hmReg := rbScratch_arr_merge (n := 128) (mL := m) h1024 hfit harrLen (by framecalc using hm)
  apply wp_call_of_spec; refine hFree _ _ _ _ (lkTwoZoneExt_free hrawNe (by omega)
    (AllocMap.insert_self _ _ _) hmReg fun mEnd _ hmEnd => ?_)
  dsimp only [Arg.val] at hmEnd
  rw [AllocMap.erase_insert_of_none (by simp [AllocMap.empty])] at hmEnd
  exact hQ mEnd (lkTwoZoneExt_empty_to_inv hmEnd)

private def rbAscentLoopExpr (bal : Bool) (rt raw depth0 acc0 : BitVec 64) : Expr Val Cont [i64] :=
  let fnName := if bal then "lk_rb_balance" else "lk_rb_mk_node"
  Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun s =>
    Expr.let_ (op2 (OpCode.cmp .ugt i64 Ty.bool rfl) (Arg.var s.1) (Arg.imm 0)) fun c0 =>
    Expr.jnz (Arg.var c0.1)
      (Expr.let_ (op2 (.sub i64) (Arg.var s.1) (Arg.imm 1)) fun d1 =>
       Expr.let_ (op2 (.shl i64) (Arg.var d1.1) (Arg.imm 1)) fun sh0 =>
       Expr.let_ (op2 (.mul i64) (Arg.var sh0.1) (Arg.imm 8)) fun o0 =>
       Expr.let_ (op2 (.add i64) (Arg.var raw) (Arg.var o0.1)) fun a0 =>
       Expr.load i64 (Arg.var a0.1) fun p =>
       Expr.let_ (op2 (.shl i64) (Arg.var d1.1) (Arg.imm 1)) fun sh1 =>
       Expr.let_ (op2 (.add i64) (Arg.var sh1.1) (Arg.imm 1)) fun i1 =>
       Expr.let_ (op2 (.mul i64) (Arg.var i1.1) (Arg.imm 8)) fun o1 =>
       Expr.let_ (op2 (.add i64) (Arg.var raw) (Arg.var o1.1)) fun a1 =>
       Expr.load i64 (Arg.var a1.1) fun dir =>
       Expr.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var p, ()) fun pcol =>
       Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get_uint64" (Arg.var p, Arg.imm 24, ())
         fun pk => Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
         (Arg.var p, Arg.imm 2, ()) fun pv =>
       Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var pv.1, ()) fun _ =>
       Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun accN =>
         Expr.let_ (op2 (OpCode.cmp .eq i64 Ty.bool rfl) (Arg.var accN.1) (Arg.imm 0)) fun c1 =>
         Expr.jnz (Arg.var c1.1) (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
           (Arg.var rt, Arg.var raw, ()) fun _ => Expr.ret (Arg.imm 0, ()))
           (Expr.jump Js.1 (Arg.var d1.1, Arg.var accN.1, ()))) Blocks.nil) fun Jacc =>
       Expr.let_ (op2 (OpCode.cmp .eq i64 Ty.bool rfl) (Arg.var dir) (Arg.imm 0)) fun cd =>
       Expr.jnz (Arg.var cd.1)
         (Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var p, Arg.imm 1, ())
            fun sib => Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var sib.1, ()) fun _ =>
          Expr.call (as := [i64, i32, i64, i64, i64, i64]) (bs := [i64]) fnName
            (Arg.var rt, Arg.var pcol.1, Arg.var s.2.1, Arg.var sib.1,
              Arg.var pk.1, Arg.var pv.1, ()) fun n => Expr.jump Jacc.1 (Arg.var n.1, ()))
         (Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var p, Arg.imm 0, ())
            fun sib => Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var sib.1, ()) fun _ =>
          Expr.call (as := [i64, i32, i64, i64, i64, i64]) (bs := [i64]) fnName
            (Arg.var rt, Arg.var pcol.1, Arg.var sib.1, Arg.var s.2.1,
              Arg.var pk.1, Arg.var pv.1, ()) fun n => Expr.jump Jacc.1 (Arg.var n.1, ())))
      (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var raw, ())
         fun _ => Expr.call (as := [i64, i64]) (bs := [i64]) "lk_rb_make_black"
         (Arg.var rt, Arg.var s.2.1, ()) fun res => Expr.ret (Arg.var res.1, ()))) Blocks.nil)
    fun Js => Expr.jump Js.1 (Arg.var depth0, Arg.var acc0, ())

private theorem wp_rb_ascent_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {bal : Bool}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec)
    (hMkNode : Γ.Has "lk_rb_mk_node" lkRbMkNodeExtSpec)
    (hMakeBlack : Γ.Has "lk_rb_make_black" lkRbMakeBlackSpec)
    (hBalance : Γ.Has "lk_rb_balance" lkRbBalanceSpec)
    {rt raw depth0 acc0 : BitVec 64} {rawCap : Nat} {H0 : LkHeapMap} {P : LkPersistMap}
    {arr : List (BitVec 64)} {zip0 : List RbZipFrame} {accT0 target : RbTree}
    {F : Mem 64 → Prop} {m0 mInit : Mem 64}
    (hrawNe : raw ≠ 0#64) (h1024 : 1024 ≤ rawCap) (hfit : rawCap ≤ 2 ^ 64)
    (hdepth0 : depth0.toNat = zip0.length)
    (hcap0 : ∀ c, LkHasDelCap rt c m0 → LkHasDelCap rt c mInit)
    (hz0 : LkRbZipRealizes H0 arr zip0) (hf0 : LkFreshRbRoot H0 accT0 acc0)
    (htgt : rbZipRebuild bal zip0 accT0 = target)
    (hAscOk : ∀ H f rest accTree acc sibPtr,
      LkFreshRbRoot H accTree acc → LkRbZipRealizes H arr rest → f.sib.Realizes H sibPtr →
      LkRbInsStepReady rt P m0 bal H arr f rest accTree acc sibPtr)
    (hmInit : (LkTwoZoneExtInv rt H0 P (AllocMap.insert AllocMap.empty raw rawCap) ⋆
      (array64 raw arr ⋆ region (raw + 1024#64) (rawCap - 1024) ⋆ F)) mInit)
    (hQ : ∀ res m', ((res = 0#64 ∧ ∃ H_oom, (LkTwoZoneInv rt H_oom P ⋆ F) m') ∨
      (res ≠ 0#64 ∧ ∃ H', (RbTree.makeBlack target).Realizes H' res ∧
        (LkTwoZoneInv rt H' P ⋆ F) m')) → Q (res, ()) m') :
    wp Γ Q X (rbAscentLoopExpr bal rt raw depth0 acc0) mInit := by
  let ext := AllocMap.insert AllocMap.empty raw rawCap
  let Frame := array64 raw arr ⋆ region (raw + 1024#64) (rawCap - 1024) ⋆ F
  dsimp only [rbAscentLoopExpr]
  refine wp_while_record_mem (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × LkHeapMap × List RbZipFrame × RbTree)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.2.1.length)
    (fun s mL => s.1.toNat = s.2.2.2.1.length ∧ (∀ c, LkHasDelCap rt c m0 → LkHasDelCap rt c mL) ∧
      LkRbZipRealizes s.2.2.1 arr s.2.2.2.1 ∧ LkFreshRbRoot s.2.2.1 s.2.2.2.2 s.2.1 ∧
      rbZipRebuild bal s.2.2.2.1 s.2.2.2.2 = target ∧
      (LkTwoZoneExtInv rt s.2.2.1 P ext ⋆ Frame) mL)
    (fun _ hL => hL (depth0, acc0, H0, zip0, accT0) mInit ⟨hdepth0, hcap0, hz0, hf0, htgt, hmInit⟩)
    fun _ ⟨d, acc, Hc, zip, accT⟩ mL ⟨hdLen, hcapL, hzL, hfL, hreb, hmL⟩ ih => ?_
  dsimp only [Blocks.get] at hdLen hcapL hzL hfL hreb hmL ⊢
  cases zip with
  | nil =>
    have hd0 : d = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hdLen); subst hd0
    refine FC.Head.head_wp_cmp_ugt rfl rfl ⟨fun ht => by simp at ht, fun _ => ?_⟩
    have hmReg := rbScratch_arr_merge (n := 128) (mL := mL) h1024 hfit hzL.1
      (by dsimp only [ext, Frame] at hmL; rw [show BitVec.ofNat 64 (8 * 128) = 1024#64 from rfl,
        show 8 * 128 = 1024 from rfl]; framecalc using hmL)
    apply wp_call_of_spec; refine hFree _ _ _ _ (lkTwoZoneExt_free hrawNe (by omega)
      (AllocMap.insert_self _ _ _) hmReg fun mF _ hmF => ?_)
    dsimp only [Arg.val] at hmF
    rw [AllocMap.erase_insert_of_none (by simp [AllocMap.empty])] at hmF
    have haccNe : acc ≠ 0#64 := by rcases hfL with ⟨_, _, _, _, _, _, _, _, _, h0, _⟩; exact h0
    apply wp_call_of_spec; refine hMakeBlack _ _ _ _ (lkRbMakeBlackSpec_of_fresh hfL
      (lkTwoZoneExt_empty_to_inv hmF) fun H' mEnd hrEnd hmEnd => hQ acc mEnd
        (Or.inr ⟨haccNe, H', by simpa [rbZipRebuild] using hreb ▸ hrEnd, hmEnd⟩))
  | cons f rest =>
    have hdGt : (0#64 : BitVec 64).ult d = true := by
      have : 0 < d.toNat := by simp at hdLen; omega
      simp [BitVec.ult, this]
    refine FC.Head.head_wp_cmp_ugt rfl rfl
      ⟨fun _ => ?_, fun hf => absurd (hdGt.symm.trans hf) (by decide)⟩
    have hd1Nat : (d - 1#64).toNat = rest.length := by
      rw [bv64_sub_toNat (by simp at hdLen; change 1 ≤ d.toNat; omega),
        show (1#64 : BitVec 64).toNat = 1 from rfl]; simp at hdLen; omega
    have hrestLt : rest.length < 64 := by have := hzL.2.1; simp at this; omega
    have harrLen : arr.length = 128 := hzL.1
    obtain ⟨⟨hdirEq, ep, lp, rp, hHp, hptag, _, hppay, hsibR⟩, hrestZ⟩ := lkRbZipRealizes_pop hzL
    let p := arr[rest.length * 2]'(by omega)
    have hmArr : (array64 raw arr ⋆ (LkTwoZoneExtInv rt Hc P ext ⋆
        region (raw + 1024#64) (rawCap - 1024) ⋆ F)) mL := by
      dsimp only [Frame] at hmL; framecalc using hmL
    have hldP := loadVal_array64 (i := (d - 1#64).toNat * 2) (by omega) hmArr
    have hldD := loadVal_array64 (i := (d - 1#64).toNat * 2 + 1) (by omega) hmArr
    rw [← rbIns_stk_addr0 raw (d - 1#64) (by omega)] at hldP
    rw [← rbIns_stk_addr raw (d - 1#64) 1 (by omega)] at hldD
    simp only [hd1Nat, hdirEq] at hldP hldD
    refine FC.Head.head_wp_sub rfl rfl (FC.Head.head_wp_shl rfl rfl (FC.Head.head_wp_mul rfl rfl
      (FC.Head.head_wp_add rfl rfl ⟨p, hldP,
      FC.Head.head_wp_shl rfl rfl (FC.Head.head_wp_add rfl rfl
      (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨_, hldD, ?_⟩)))⟩)))
    obtain ⟨_, hscP, Gp, hmGp⟩ := lkTwoZoneExt_focus_hdr_ro hHp hmL
    apply wp_call_of_spec; refine hTag _ _ _ _ ?_; dsimp only [lkObjTagSpec, vals, Arg.val]
    rw [ite_eq_right (by dsimp only [p]; simp [hscP])]; refine ⟨ep.hdr, Gp, hmGp, ?_⟩
    have hpcolEq : ep.hdr.tag.setWidth 32 = if f.isRed then 1#32 else 0#32 := by
      rw [hptag]; cases f.isRed <;> decide
    apply wp_call_of_spec; refine hGetU64 _ _ _ _ (lkCtorGetU64Spec_of_rb hHp hppay hmL ?_)
    apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb2 hHp hppay hmL ?_)
    let sibPtr := if f.goRight then lp else rp
    have hsibR' : f.sib.Realizes Hc sibPtr := by
      dsimp only [sibPtr]; cases hgr : f.goRight <;> simpa [hgr] using hsibR
    obtain ⟨hwfPv, hwfSib, hStep⟩ := hAscOk Hc f rest accT acc sibPtr hfL hrestZ hsibR'
    apply wp_call_of_spec; refine hInc _ _ _ _ (lkIncSpec_twoZoneExt hwfPv hmL fun m1 hc1 hm1 => ?_)
    obtain ⟨e1, hHp1, _, _, hp1⟩ := lkHeap_mono_inc Hc f.val p ep hHp
    have hppay1 : e1.pay = .ctor [lp, rp, f.val] (scalarToBytes i64 f.key) := hp1.trans hppay
    let nextT := if bal then RbTree.balance f.isRed (if f.goRight then f.sib else accT) f.key f.val
        (if f.goRight then accT else f.sib)
      else .node f.isRed (if f.goRight then f.sib else accT) f.key f.val
        (if f.goRight then accT else f.sib)
    refine wp_join_group
      (fun r mJ => (∀ c, LkHasDelCap rt c m0 → LkHasDelCap rt c mJ) ∧
        ((r.1 = 0#64 ∧ ∃ Ho, (LkTwoZoneExtInv rt Ho P ext ⋆ Frame) mJ) ∨
         (r.1 ≠ 0#64 ∧ ∃ Hn, LkRbZipRealizes Hn arr rest ∧ LkFreshRbRoot Hn nextT r.1 ∧
           (LkTwoZoneExtInv rt Hn P ext ⋆ Frame) mJ)))
      (fun _ ⟨accN, ()⟩ mJ ⟨hcJ, hresJ⟩ => ?_) (fun Jacc hJacc => ?_)
    · rcases hresJ with ⟨rfl, Ho, hmJ⟩ | ⟨hn0, Hn, hzN, hfN, hmJ⟩
      · refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
        exact rbIns_free_oom_wp hFree hrawNe h1024 hfit harrLen hmJ fun mE hmE =>
          hQ 0#64 mE (Or.inl ⟨rfl, Ho, hmE⟩)
      · refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp [hn0] at ht, fun _ => ?_⟩
        exact ih (d - 1#64, accN, Hn, rest, nextT) mJ (by simp)
          ⟨hd1Nat, hcJ, hzN, hfN, by simpa [rbZipRebuild, nextT] using hreb, hmJ⟩
    · have hDoStep : ∀ m2, (∀ c, LkHasDelCap rt c m0 → LkHasDelCap rt c m2) →
          (LkTwoZoneExtInv rt (lkTwoZoneShareStep (lkTwoZoneShareStep Hc f.val) sibPtr) P ext ⋆
            Frame) m2 →
          wp Γ Q X (Expr.call (as := [i64, i32, i64, i64, i64, i64]) (bs := [i64])
            (if bal then "lk_rb_balance" else "lk_rb_mk_node")
            (Arg.var rt, Arg.var (ep.hdr.tag.setWidth 32),
              Arg.var (if f.goRight then sibPtr else acc),
              Arg.var (if f.goRight then acc else sibPtr),
              Arg.var f.key, Arg.var f.val, ()) fun n => Expr.jump Jacc (Arg.var n.1, ())) m2 := by
        intro m2 hc2 hm2
        let H2 := lkTwoZoneShareStep (lkTwoZoneShareStep Hc f.val) sibPtr
        have hmono02 := lkHeap_mono_trans (lkHeap_mono_inc Hc f.val) (lkHeap_mono_inc _ sibPtr)
        have hz2 := lkRbZipRealizes_mono hmono02 hrestZ
        have haccR2 := rbTree_realizes_mono hmono02 (lkFreshRbRoot_to_realizes hfL)
        have hsibR2 := rbTree_realizes_mono hmono02 hsibR'
        have hL2 : (if f.goRight then f.sib else accT).Realizes H2
            (if f.goRight then sibPtr else acc) := by cases f.goRight <;> assumption
        have hR2 : (if f.goRight then accT else f.sib).Realizes H2
            (if f.goRight then acc else sibPtr) := by cases f.goRight <;> assumption
        have hcolLe : (if f.isRed then 1#32 else 0#32 : BitVec 32).toNat ≤ lkMaxCtorTag := by
          unfold lkMaxCtorTag; cases f.isRed <;> decide
        have hcolNat : (if f.isRed then 1#32 else 0#32 : BitVec 32).toNat =
            if f.isRed then 1 else 0 := by cases f.isRed <;> rfl
        have hMkPost : ∀ (H_oom : LkHeapMap) (n : BitVec 64) (m3 : Mem 64),
            nextT = .node f.isRed (if f.goRight then f.sib else accT) f.key f.val
              (if f.goRight then accT else f.sib) →
            (∀ c, LkHasDelCap rt c m2 → LkHasDelCap rt c m3) →
            ((n = 0#64 ∧ (LkTwoZoneExtInv rt H_oom P ext ⋆ Frame) m3) ∨
             (n ≠ 0#64 ∧ isTaggedScalar n = false ∧ H2 n = none ∧ P n = none ∧
              ∃ cap, lkCtorAlignedSize 3 8 ≤ cap ∧ (LkTwoZoneExtInv rt (H2.insert n (lkRbNodeObj
                (if f.isRed then 1#32 else 0#32 : BitVec 32).toNat cap
                (if f.goRight then sibPtr else acc) (if f.goRight then acc else sibPtr)
                f.val f.key)) P ext ⋆ Frame) m3)) → Jacc (n, ()) m3 := by
          intro H_oom n m3 hnt hc3 hres
          rcases hres with ⟨rfl, hm3⟩ | ⟨hn0, hnS, hHn, _, cap, _, hm3⟩
          · exact hJacc (0#64, ()) m3 ⟨fun c h => hc3 c (hc2 c h), Or.inl ⟨rfl, H_oom, hm3⟩⟩
          · rw [hcolNat] at hm3
            exact hJacc (n, ()) m3 ⟨fun c h => hc3 c (hc2 c h), Or.inr ⟨hn0, _,
              lkRbZipRealizes_mono (lkHeap_mono_insert_fresh hHn) hz2,
              by rw [hnt]; exact lkFreshRbRoot_of_mkNode (isRed := f.isRed) hn0 hnS hHn hL2 hR2,
              hm3⟩⟩
        have hSt := hStep m2 hc2
        cases bal with
        | false =>
          simp only [↓reduceIte] at hSt ⊢; rcases hSt with ⟨H_oom, hmkR⟩
          apply wp_call_of_spec; rw [hpcolEq]
          refine hMkNode _ _ _ _ (lkRbMkNodeExtSpec_of_ready hcolLe (rbIns_extFramed harrLen)
            hmkR hm2 fun n m3 hres => ?_)
          rcases hres with ⟨rfl, hc3, hm3⟩ | ⟨hn0, hnS, hHn, hPn, hc3, cap, hcap, hm3⟩
          · exact hMkPost H_oom 0#64 m3 rfl hc3 (Or.inl ⟨rfl, hm3⟩)
          · exact hMkPost H_oom n m3 rfl hc3 (Or.inr ⟨hn0, hnS, hHn, hPn, cap, hcap, hm3⟩)
        | true =>
          simp only [Bool.true_eq_false, ↓reduceIte] at hSt ⊢; rcases hSt with ⟨plan?, hbc, hpl⟩
          apply wp_call_of_spec; rw [hpcolEq]
          refine hBalance _ _ _ _ ⟨H2, P, ext, Frame, plan?, rbIns_extFramed harrLen, hbc, hm2, ?_⟩
          cases plan? with
          | none => rcases hpl with ⟨hbalEq, H_oom, hmkR⟩
                    exact ⟨H_oom, hmkR, fun n m3 hc3 hres => hMkPost H_oom n m3 hbalEq hc3 hres⟩
          | some pl =>
            rcases hpl with ⟨H6, aT, bT, cT, dT, hrot, hz6, hbalEq, ha6, hb6, hc6, hd6⟩
            refine ⟨H6, hrot, fun n m3 ⟨hc3, hres⟩ => ?_⟩
            rcases hres with ⟨rfl, H_oom, hm3⟩ |
              ⟨lb, capL, rb, capR, capN, hlb0, hlbS, hHlb, _, _, hrb0, hrbS, hHrb, _, _,
               hn0, hnS, hHn, _, _, hm3⟩
            · dsimp only [Arg.val] at hm3
              exact hJacc (0#64, ()) m3 ⟨fun c h => hc3 c (hc2 c h), Or.inl ⟨rfl, H_oom, hm3⟩⟩
            · dsimp only [Arg.val] at hm3
              have hz9 := lkRbZipRealizes_mono
                (lkHeap_mono_insert_fresh (eo := lkRbNodeObj 1 capN lb rb pl.yv pl.yk) hHn)
                (lkRbZipRealizes_mono
                  (lkHeap_mono_insert_fresh (eo := lkRbNodeObj 0 capR pl.ra pl.rb pl.rxv pl.rx)
                    hHrb)
                  (lkRbZipRealizes_mono
                    (lkHeap_mono_insert_fresh (eo := lkRbNodeObj 0 capL pl.la pl.lb pl.lxv pl.lx)
                      hHlb) hz6))
              exact hJacc (n, ()) m3 ⟨fun c h => hc3 c (hc2 c h), Or.inr ⟨hn0, _, hz9,
                by dsimp only [nextT]; rw [hbalEq]
                   exact lkFreshRbRoot_of_rot hlb0 hlbS hHlb hrb0 hrbS hHrb hn0 hnS hHn
                     ha6 hb6 hc6 hd6, hm3⟩⟩
      cases hgr : f.goRight with
      | false =>
        refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
        apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb1 hHp1 hppay1 hm1 ?_)
        apply wp_call_of_spec; refine hInc _ _ _ _ (lkIncSpec_twoZoneExt
          (by simpa [sibPtr, hgr] using hwfSib) hm1 fun m2 hc2 hm2 => by
            simpa [sibPtr, hgr] using hDoStep m2 (fun c h => hc2 c (hc1 c (hcapL c h)))
              (by simpa [sibPtr, hgr] using hm2))
      | true =>
        refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp at ht, fun _ => ?_⟩
        apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb0 hHp1 hppay1 hm1 ?_)
        apply wp_call_of_spec; refine hInc _ _ _ _ (lkIncSpec_twoZoneExt
          (by simpa [sibPtr, hgr] using hwfSib) hm1 fun m2 hc2 hm2 => by
            simpa [sibPtr, hgr] using hDoStep m2 (fun c h => hc2 c (hc1 c (hcapL c h)))
              (by simpa [sibPtr, hgr] using hm2))

public section

theorem lk_rb_insert_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec)
    (hMkNode : Γ.Has "lk_rb_mk_node" lkRbMkNodeExtSpec)
    (hMakeBlack : Γ.Has "lk_rb_make_black" lkRbMakeBlackSpec)
    (hBalance : Γ.Has "lk_rb_balance" lkRbBalanceSpec) :
    ∀ xs m Q X, lkRbInsertSpec xs m Q X → Func.wp Γ lk_rb_insert.body xs m Q X := by
  rintro ⟨rt, root, key, val, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, lk_rb_insert, lk_rb_insert_body, lkRbInsertSpec] at hspec ⊢
  by_cases hemp : root = 1#64 ∨ isTaggedScalar root = true
  · rw [ite_eq_left hemp] at hspec
    rcases hspec with ⟨H_heap, H_oom, H_persist, F, hwfV, hmkV, hm0, hQ⟩
    refine wp_join_group (fun _ mJ => m = mJ) (fun _ _ mJ hmJ => ?_) (fun Jemp hJemp => ?_)
    · rcases hmJ with rfl
      apply wp_call_of_spec; refine hInc _ _ _ _ (lkIncSpec_twoZoneExt hwfV
        (lkTwoZoneInv_to_extEmpty hm0) fun m1 hc1 hm1 => ?_)
      apply wp_call_of_spec; refine hMkNode _ _ _ _ (lkRbMkNodeExtSpec_of_ready
        (by unfold lkMaxCtorTag; decide) (lkExtFramed_empty F) (lkMkNodeReady_mono hc1 hmkV) hm1
        fun res m2 hres => ?_)
      rcases hres with ⟨rfl, _, hm2⟩ | ⟨hn0, hnS, hHn, _, _, cap, _, hm2⟩
      · exact hQ 0#64 m2 (Or.inl ⟨rfl, _, lkTwoZoneExt_empty_to_inv hm2⟩)
      · exact hQ res m2 (Or.inr ⟨hn0, _, lkFreshRbRoot_to_realizes
          (lkFreshRbRoot_of_mkNode (isRed := false) hn0 hnS hHn rfl rfl),
          lkTwoZoneExt_empty_to_inv hm2⟩)
    · rcases hemp with rfl | hsc
      · exact FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ => hJemp () m rfl, fun hf => by simp at hf⟩
      · have hand := (isTaggedScalar_iff_and1_ne root).mp hsc
        exact FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ => hJemp () m rfl, fun _ =>
          FC.Head.head_wp_and rfl rfl (FC.Head.head_wp_cmp_ne rfl rfl
            ⟨fun _ => hJemp () m rfl, fun hf => by simp [hand] at hf⟩)⟩
  rw [ite_eq_right hemp] at hspec; have ⟨hrNe1, hscF⟩ := not_or.mp hemp
  have hand := (isTaggedScalar_false_iff_and1_eq root).mp (Bool.eq_false_iff.mpr hscF)
  refine wp_join_group (fun _ _ => False) (fun _ _ _ h => False.elim h) fun _ _ => ?_
  refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp [hrNe1] at ht, fun _ =>
    FC.Head.head_wp_and rfl rfl (FC.Head.head_wp_cmp_ne rfl rfl
      ⟨fun ht => by simp [hand] at ht, fun _ => ?_⟩)⟩
  by_cases hr0 : root = 0#64
  · subst hr0; rw [ite_eq_left rfl] at hspec
    exact FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ => hspec, fun hf => by simp at hf⟩
  rw [ite_eq_right hr0] at hspec
  rcases hspec with ⟨H_heap, H_persist, tree, F, hreal0, hm0, hFoundOk, ⟨hwfVal, hFreshOk⟩,
    hAscOk, hQ⟩
  cases htreeE : tree with
  | empty => rw [htreeE] at hreal0; exact absurd hreal0 hrNe1
  | node isR0 l0 k0 v0 r0 =>
  rw [htreeE] at hreal0 hQ
  refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp [hr0] at ht, fun _ =>
    FC.Head.head_wp_mul rfl rfl ?_⟩
  apply wp_call_of_spec; refine hMalloc _ _ _ _
    (lkTwoZoneExt_malloc (lkTwoZoneInv_to_extEmpty hm0) fun raw m1 hres => ?_)
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨rawCap, hrawNe, _, hrawLe, hcap16, _, hrawFit, hrawNone, hc1, hm1⟩
  · exact FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ =>
      hQ 0#64 m1 (Or.inl ⟨rfl, _, lkTwoZoneExt_empty_to_inv hm1⟩), fun hf => by simp at hf⟩
  dsimp only [Arg.val] at hrawLe hm1 hc1
  have h1024 : 1024 ≤ rawCap := by
    simpa [show ((64#64 : BitVec 64) * 16#64).toNat = 1024 by decide] using hrawLe
  obtain ⟨arr0, harr0Len, hmArr0⟩ := rbScratch_arr_split (n := 128) h1024 (by omega) hm1
  let ext := AllocMap.insert AllocMap.empty raw rawCap; let tree0 := RbTree.node isR0 l0 k0 v0 r0
  let TailF := region (raw + 1024#64) (rawCap - 1024) ⋆ F
  obtain ⟨mTZ, mRest0, hmu0, hd0, hmTZ, hmRest0⟩ := sep_iff.mp (sep_cast hmArr0
    (by dsimp only [ext, TailF]; rw [show BitVec.ofNat 64 (8 * 128) = 1024#64 from rfl,
      show 8 * 128 = 1024 from rfl]; ac_rfl) :
    (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ (array64 raw arr0 ⋆ TailF)) m1)
  have hmEq0 : (Eq mTZ ⋆ (array64 raw arr0 ⋆ TailF)) m1 :=
    sep_iff.mpr ⟨mTZ, mRest0, hmu0, hd0, rfl, hmRest0⟩
  refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp [hrawNe] at ht, fun _ => ?_⟩
  refine wp_while_record_mem (ts := [i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 32 × List (BitVec 64) × List RbZipFrame × RbTree)
    (fun s => (s.1, s.2.1, s.2.2.1, ()))
    (fun s => if s.2.2.1 ≠ 0#32 then 0 else rbTreeSize s.2.2.2.2.2 + 1)
    (fun s mL => s.1.toNat = s.2.2.2.2.1.length ∧ (s.2.2.1 = 0#32 ∨ s.2.2.1 = 1#32) ∧
      LkRbZipRealizes H_heap s.2.2.2.1 s.2.2.2.2.1 ∧ s.2.2.2.2.2.Realizes H_heap s.2.1 ∧
      (s.2.2.2.2.2.find key).isSome = (tree0.find key).isSome ∧
      ((tree0.find key).isSome = true →
        rbZipRebuild false s.2.2.2.2.1 (rbUpdAux key val s.2.2.2.2.2) = rbUpdAux key val tree0) ∧
      ((tree0.find key).isSome = false →
        rbZipRebuild true s.2.2.2.2.1 (rbInsAux key val s.2.2.2.2.2) = rbInsAux key val tree0) ∧
      (s.2.2.1 = 1#32 → ∃ cR cl cv cr, s.2.2.2.2.2 = .node cR cl key cv cr) ∧
      (Eq mTZ ⋆ (array64 raw s.2.2.2.1 ⋆ TailF)) mL)
    (fun _ hL => hL (0#64, root, 0#32, arr0, [], tree0) m1
      ⟨rfl, Or.inl rfl, ⟨harr0Len, Nat.zero_le _, fun _ hj => by simp at hj⟩, hreal0, rfl,
        fun _ => rfl, fun _ => rfl, fun h => by simp at h, hmEq0⟩)
    fun _ ⟨d, cur, found, arr, zip, curT⟩ mL
      ⟨hdLen, hf01, hzL, hcurR, hfindEq, hupdEq, hinsEq, hfndNode, hmEqL⟩ ih => ?_
  dsimp only [Blocks.get] at hdLen hf01 hzL hcurR hfindEq hupdEq hinsEq hfndNode hmEqL ⊢
  have hmExtL : (LkTwoZoneExtInv rt H_heap H_persist ext ⋆ (array64 raw arr ⋆ TailF)) mL :=
    sep_mono (fun _ h => h ▸ hmTZ) hmEqL
  have hcapL : ∀ c, LkHasDelCap rt c m → LkHasDelCap rt c mL := fun c hc =>
    lkTwoZoneExt_hasDelCap_of_eq_subheap hmTZ hmEq0 hmEqL c (hc1 c hc)
  have harrLen : arr.length = 128 := hzL.1
  refine wp_join_group
    (fun _ mE => mL = mE ∧ (found = 1#32 ∨ (found = 0#32 ∧ curT = .empty)))
    (fun _ _ mE ⟨hmE, hexit⟩ => ?_) (fun Jexit hJexit => ?_)
  · rcases hmE with rfl; dsimp only [Blocks.get]
    have hAfterLeaf : ∀ (bal cR : Bool) (lT rT tgt : RbTree)
        (lp rp acc : BitVec 64) (H_in H_oom0 : LkHeapMap) (mA : Mem 64),
        LkHeapMono H_heap H_in → lT.Realizes H_in lp → rT.Realizes H_in rp →
        rbZipRebuild bal zip (.node cR lT key val rT) = tgt →
        RbTree.makeBlack tgt = rbInsertModel key val tree0 →
        ((acc = 0#64 ∧ (∀ c, LkHasDelCap rt c m → LkHasDelCap rt c mA) ∧
          (LkTwoZoneExtInv rt H_oom0 H_persist ext ⋆
            (array64 raw arr ⋆ region (raw + 1024#64) (rawCap - 1024) ⋆ F)) mA) ∨
         (acc ≠ 0#64 ∧ isTaggedScalar acc = false ∧ H_in acc = none ∧ H_persist acc = none ∧
          (∀ c, LkHasDelCap rt c m → LkHasDelCap rt c mA) ∧ ∃ cap, lkCtorAlignedSize 3 8 ≤ cap ∧
            (LkTwoZoneExtInv rt (H_in.insert acc
              (lkRbNodeObj (if cR then 1 else 0) cap lp rp val key)) H_persist ext ⋆
              (array64 raw arr ⋆ region (raw + 1024#64) (rawCap - 1024) ⋆ F)) mA)) →
        wp Γ Q X (Expr.let_ (op2 (OpCode.cmp .eq i64 Ty.bool rfl) (Arg.var acc) (Arg.imm 0))
          fun c0 => Expr.jnz (Arg.var c0.1)
            (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
              (Arg.var rt, Arg.var raw, ()) fun _ => Expr.ret (Arg.imm 0, ()))
            (rbAscentLoopExpr bal rt raw d acc)) mA := by
      intro bal cR lT rT tgt lp rp acc H_in H_oom0 mA hmono hlR hrR hreb hmod hres
      rcases hres with ⟨rfl, _, hmA⟩ | ⟨ha0, haS, hHa, _, hcA, cap, _, hmA⟩
      · refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
        exact rbIns_free_oom_wp hFree hrawNe h1024 (by omega) harrLen hmA fun mE hmE =>
          hQ 0#64 mE (Or.inl ⟨rfl, H_oom0, hmE⟩)
      · refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp [ha0] at ht, fun _ => ?_⟩
        refine wp_rb_ascent_loop (bal := bal) (F := F) hFree hTag hInc hGet hGetU64 hMkNode
          hMakeBlack hBalance hrawNe h1024 (by omega) hdLen hcA
          (lkRbZipRealizes_mono (lkHeap_mono_insert_fresh hHa) (lkRbZipRealizes_mono hmono hzL))
          (lkFreshRbRoot_of_mkNode (isRed := cR) (cap := cap) ha0 haS hHa hlR hrR) hreb
          (fun H f r' aT a s => hAscOk bal H arr f r' aT a s) hmA fun res mEnd hEnd =>
            hQ res mEnd (hEnd.imp id fun ⟨hn0, H', hr', hm'⟩ => ⟨hn0, H', hmod ▸ hr', hm'⟩)
    rcases hexit with rfl | ⟨rfl, hcurEmpty⟩
    · refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
      obtain ⟨cR, cl, cv, cr, hcurEq⟩ := hfndNode rfl; subst hcurEq
      have hfindT : (tree0.find key).isSome = true := by rw [← hfindEq]; simp [RbTree.find]
      have hcurR' := hcurR
      rcases hcurR' with ⟨eoC, clP, crP, _, _, _, hHcur, _, _, hcpay, _, rfl, hclR, hcrR⟩
      apply wp_call_of_spec; refine hTag _ _ _ _ (lkObjTagSpec_of_realizes hcurR hmExtL ?_)
      apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb0 hHcur hcpay hmExtL ?_)
      apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb1 hHcur hcpay hmExtL ?_)
      obtain ⟨hwfCl, hwfCr, hwfV', H_oom0, hmk0⟩ :=
        hFoundOk cR cl cr key cv cur clP crP mL hcurR rfl hcapL eoC hHcur hcpay
      apply wp_call_of_spec
      refine hInc _ _ _ _ (lkIncSpec_twoZoneExt hwfCl hmExtL fun m2 hc2 hm2 => ?_)
      apply wp_call_of_spec
      refine hInc _ _ _ _ (lkIncSpec_twoZoneExt hwfCr hm2 fun m3 hc3 hm3 => ?_)
      apply wp_call_of_spec
      refine hInc _ _ _ _ (lkIncSpec_twoZoneExt hwfV' hm3 fun m4 hc4 hm4 => ?_)
      have hcL4 : ∀ c, LkHasDelCap rt c mL → LkHasDelCap rt c m4 :=
        fun c h => hc4 c (hc3 c (hc2 c h))
      have hcolLe : (if cR then 1#32 else 0#32 : BitVec 32).toNat ≤ lkMaxCtorTag := by
        unfold lkMaxCtorTag; cases cR <;> decide
      have hcolNat : (if cR = true then 1#32 else 0#32).toNat = if cR = true then 1 else 0 := by
        cases cR <;> rfl
      have hmono04 := lkHeap_mono_trans (lkHeap_mono_inc H_heap clP)
        (lkHeap_mono_trans (lkHeap_mono_inc _ crP) (lkHeap_mono_inc _ val))
      apply wp_call_of_spec; refine hMkNode _ _ _ _ (lkRbMkNodeExtSpec_of_ready hcolLe
        (rbIns_extFramed harrLen) (lkMkNodeReady_mono hcL4 hmk0)
        (by dsimp only [ext, TailF, Arg.val] at hm4 ⊢; framecalc using hm4)
        fun acc m5 hres5 => hAfterLeaf false cR cl cr (rbUpdAux key val tree0) clP crP acc _ H_oom0
          m5 hmono04 (rbTree_realizes_mono hmono04 hclR) (rbTree_realizes_mono hmono04 hcrR)
          (by simpa [rbUpdAux] using hupdEq hfindT) (by simp [rbInsertModel, tree0, hfindT])
          (by rcases hres5 with ⟨rfl, hc5, hm5⟩ | ⟨ha0, haS, hHa, hPa, hc5, cap, hcap, hm5⟩
              · exact Or.inl ⟨rfl, fun c h => hc5 c (hcL4 c (hcapL c h)), hm5⟩
              · dsimp only [Arg.val] at hm5; rw [hcolNat] at hm5
                exact Or.inr ⟨ha0, haS, hHa, hPa, fun c h => hc5 c (hcL4 c (hcapL c h)),
                  cap, hcap, hm5⟩))
    · subst hcurEmpty
      have hfindF : (tree0.find key).isSome = false := by rw [← hfindEq]; simp [RbTree.find]
      refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun ht => by simp at ht, fun _ => ?_⟩
      obtain ⟨H_oom0, hmk0⟩ := hFreshOk mL hcapL
      apply wp_call_of_spec
      refine hInc _ _ _ _ (lkIncSpec_twoZoneExt hwfVal hmExtL fun m2 hc2 hm2 => ?_)
      apply wp_call_of_spec; refine hMkNode _ _ _ _ (lkRbMkNodeExtSpec_of_ready
        (by unfold lkMaxCtorTag; decide) (rbIns_extFramed harrLen) (lkMkNodeReady_mono hc2 hmk0)
        (by dsimp only [ext, TailF, Arg.val] at hm2 ⊢; framecalc using hm2) fun acc m3 hres3 =>
        hAfterLeaf true true .empty .empty (rbInsAux key val tree0) 1#64 1#64 acc _ H_oom0 m3
          (lkHeap_mono_inc H_heap val) rfl rfl (by simpa [rbInsAux] using hinsEq hfindF)
          (by simp [rbInsertModel, tree0, hfindF])
          (by rcases hres3 with ⟨rfl, hc3, hm3⟩ | ⟨ha0, haS, hHa, hPa, hc3, cap, hcap, hm3⟩
              · exact Or.inl ⟨rfl, fun c h => hc3 c (hc2 c (hcapL c h)), hm3⟩
              · dsimp only [Arg.val] at hm3
                exact Or.inr ⟨ha0, haS, hHa, hPa, fun c h => hc3 c (hc2 c (hcapL c h)),
                  cap, hcap, hm3⟩))
  · by_cases hf0 : found = 0#32
    · subst hf0
      refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩
      cases curT with
      | empty =>
        have hcur1 : cur = 1#64 := hcurR; subst hcur1
        exact FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => FC.Head.head_wp_and rfl rfl
          (FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp at ht, fun _ =>
            hJexit () mL ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩), fun hf => by simp at hf⟩
      | node cR cl ck cv cr =>
        have hcurR' := hcurR
        rcases hcurR' with ⟨eoC, clP, crP, _, hcNe0, hcSc, hHcur, hctag, hcoth, hcpay, _, rfl,
          hclR, hcrR⟩
        have hcAnd := (isTaggedScalar_false_iff_and1_eq cur).mp hcSc
        refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => FC.Head.head_wp_and rfl rfl
          (FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ => ?_, fun hf => by simp [hcAnd] at hf⟩),
          fun hf => by simp [hcNe0] at hf⟩
        apply wp_call_of_spec; refine hGetU64 _ _ _ _ (lkCtorGetU64Spec_of_rb hHcur hcpay hmExtL ?_)
        refine wp_join_group
          (fun p mJ => ∃ arrJ zipJ curTJ,
            (if p.2.2.1 ≠ 0#32 then 0 else rbTreeSize curTJ + 1) <
              rbTreeSize (.node cR cl ck cv cr) + 1 ∧
            p.1.toNat = zipJ.length ∧ (p.2.2.1 = 0#32 ∨ p.2.2.1 = 1#32) ∧
            LkRbZipRealizes H_heap arrJ zipJ ∧ curTJ.Realizes H_heap p.2.1 ∧
            (curTJ.find key).isSome = (tree0.find key).isSome ∧
            ((tree0.find key).isSome = true →
              rbZipRebuild false zipJ (rbUpdAux key val curTJ) = rbUpdAux key val tree0) ∧
            ((tree0.find key).isSome = false →
              rbZipRebuild true zipJ (rbInsAux key val curTJ) = rbInsAux key val tree0) ∧
            (p.2.2.1 = 1#32 → ∃ cR' cl' cv' cr', curTJ = .node cR' cl' key cv' cr') ∧
            (Eq mTZ ⋆ (array64 raw arrJ ⋆ TailF)) mJ)
          (fun _ p mJ ⟨arrJ, zipJ, curTJ, hdec, hdJ, hfJ, hzJ, hrJ, hfnJ, huJ, hiJ, hfnN, hmJ⟩ =>
            ih (p.1, p.2.1, p.2.2.1, arrJ, zipJ, curTJ) mJ hdec
              ⟨hdJ, hfJ, hzJ, hrJ, hfnJ, huJ, hiJ, hfnN, hmJ⟩)
          fun Jstep hJstep => ?_
        by_cases hkeq : key = ck
        · subst hkeq; exact FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ => hJstep (d, cur, 1#32, ()) mL
            ⟨arr, zip, .node cR cl key cv cr, by simp, hdLen, Or.inr rfl, hzL, hcurR, hfindEq,
              hupdEq, hinsEq, fun _ => ⟨cR, cl, cv, cr, rfl⟩, hmEqL⟩, fun hf => by simp at hf⟩
        refine FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => by simp [hkeq] at ht, fun _ => ?_⟩
        by_cases hd64 : 64 ≤ d.toNat
        · have huge : (64#64 : BitVec 64).ule d = true := by simp [BitVec.ule, hd64]
          refine FC.Head.head_wp_cmp_uge rfl rfl ⟨fun _ => ?_, fun hf => by simp [huge] at hf⟩
          exact rbIns_free_oom_wp hFree hrawNe h1024 (by omega) harrLen
            (by dsimp only [ext, TailF] at hmExtL; framecalc using hmExtL) fun mE hmE =>
            hQ 0#64 mE (Or.inl ⟨rfl, H_heap, hmE⟩)
        have hlt64 : d.toNat < 64 := by omega
        have huge : (64#64 : BitVec 64).ule d = false := by simp [BitVec.ule, hd64]
        refine FC.Head.head_wp_cmp_uge rfl rfl ⟨fun ht => by simp [huge] at ht, fun _ => ?_⟩
        have hst0 := store_array64 (a := raw) (xs := arr) (i := d.toNat * 2) (v := cur) (m := mL)
          (R := Eq mTZ ⋆ TailF) (hi := by omega) (by framecalc using hmEqL)
        rw [← rbIns_stk_addr0 raw d hlt64] at hst0
        have hd1Nat : (d + 1#64).toNat = zip.length + 1 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hdLen]; omega
        refine FC.Head.head_wp_shl rfl rfl (FC.Head.head_wp_mul rfl rfl
          (FC.Head.head_wp_add rfl rfl ⟨hst0.1, ?_⟩))
        let goR := !key.ult ck; let dirV : BitVec 64 := if goR then 1#64 else 0#64
        let nextP := if goR then crP else clP; let nextT := if goR then cr else cl
        let sibT := if goR then cl else cr
        have hst1 := store_array64 (a := raw) (xs := arr.set (d.toNat * 2) cur)
          (i := d.toNat * 2 + 1) (v := dirV) (R := Eq mTZ ⋆ TailF)
          (hi := by simp [harrLen]; omega) hst0.2
        rw [← rbIns_stk_addr raw d 1 hlt64] at hst1
        have hmExt2 := sep_mono (P := Eq mTZ) (P' := LkTwoZoneExtInv rt H_heap H_persist ext)
          (fun _ h => h ▸ hmTZ) (sep_cast hst1.2 (by ac_rfl) :
            (Eq mTZ ⋆ (array64 raw ((arr.set (d.toNat * 2) cur).set (d.toNat * 2 + 1) dirV) ⋆
              TailF)) _)
        have hklt_iff : key < ck ↔ key.ult ck = true := by simp [BitVec.ult, BitVec.lt_def]
        refine wp_join_group
          (fun p mJ => nextP = p.1 ∧ (Eq mTZ ⋆ (array64 raw
            ((arr.set (d.toNat * 2) cur).set (d.toNat * 2 + 1) dirV) ⋆ TailF)) mJ)
          (fun _ ⟨nc, ()⟩ mJ ⟨hnc, hmJ⟩ => by
            rcases hnc with rfl
            have hzN := lkRbZipRealizes_push hzL (by omega) (f := ⟨cR, goR, sibT, ck, cv⟩)
              hHcur hctag hcoth hcpay (by dsimp only [sibT]; cases goR <;> assumption)
            simp only [← hdLen] at hzN
            refine FC.Head.head_wp_add rfl rfl (hJstep (d + 1#64, nextP, 0#32, ()) mJ
              ⟨_, ⟨cR, goR, sibT, ck, cv⟩ :: zip, nextT,
                by dsimp only [nextT]; cases goR <;> simp [rbTreeSize] <;> omega,
                hd1Nat, Or.inl rfl, hzN, by dsimp only [nextT, nextP]; cases goR <;> assumption,
                ?_, ?_, ?_, fun h => by simp at h, hmJ⟩)
            · rw [← hfindEq]; dsimp only [nextT, goR]; by_cases h : key.ult ck = true
              · simp [RbTree.find, hkeq, hklt_iff.mpr h, h]
              · simp [RbTree.find, hkeq, show ¬ key < ck from fun h' => h (hklt_iff.mp h'), h]
            · intro ht; dsimp only [nextT, sibT, goR]; by_cases h : key.ult ck = true
              · simpa [rbZipRebuild, rbUpdAux, hkeq, hklt_iff.mpr h, h] using hupdEq ht
              · simpa [rbZipRebuild, rbUpdAux, hkeq,
                  show ¬ key < ck from fun h' => h (hklt_iff.mp h'), h] using hupdEq ht
            · intro hf; dsimp only [nextT, sibT, goR]; by_cases h : key.ult ck = true
              · simpa [rbZipRebuild, rbInsAux, hkeq, hklt_iff.mpr h, h] using hinsEq hf
              · simpa [rbZipRebuild, rbInsAux, hkeq,
                  show ¬ key < ck from fun h' => h (hklt_iff.mp h'), h] using hinsEq hf)
          fun Jdir hJdir => ?_
        refine FC.Head.head_wp_cmp_ult rfl rfl ⟨fun ht => ?_, fun hf => ?_⟩
        · dsimp only [Arg.val] at ht; have hgo : goR = false := by simp [goR, ht]
          dsimp only [dirV, nextP] at hst1 hmExt2 hJdir; simp only [hgo] at hst1 hmExt2 hJdir
          refine FC.Head.head_wp_shl rfl rfl (FC.Head.head_wp_add rfl rfl
            (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨hst1.1, ?_⟩)))
          apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb0 hHcur hcpay hmExt2 ?_)
          exact hJdir (clP, ()) _ ⟨rfl, sep_cast hst1.2 (by ac_rfl)⟩
        · dsimp only [Arg.val] at hf; have hgo : goR = true := by simp [goR, hf]
          dsimp only [dirV, nextP] at hst1 hmExt2 hJdir; simp only [hgo] at hst1 hmExt2 hJdir
          refine FC.Head.head_wp_shl rfl rfl (FC.Head.head_wp_add rfl rfl
            (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨hst1.1, ?_⟩)))
          apply wp_call_of_spec; refine hGet _ _ _ _ (lkCtorGetSpec_of_rb1 hHcur hcpay hmExt2 ?_)
          exact hJdir (crP, ()) _ ⟨rfl, sep_cast hst1.2 (by ac_rfl)⟩
    · have hf1 := hf01.resolve_left hf0; subst hf1
      exact FC.Head.head_wp_cmp_eq rfl rfl
        ⟨fun ht => by simp at ht, fun _ => hJexit () mL ⟨rfl, Or.inl rfl⟩⟩

end

end LeanQbe.T.Examples.LeanKernel.Runtime.ProofsRbMap
