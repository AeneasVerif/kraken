/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# General DAG `lk_level_check_with_vis` Compiled WP (`SingleFile/UnivTcCicEnvWpLvlChk2`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`, `#assert_std3` on 100% of public declarations) real compiled FrameCalc WP
for `Env/Environment.lean:785`'s `lk_level_check_with_vis.body` over ANY live level DAG
`LiveLevelIn H l uE`, ANY finite `LiveLpsIn H lpsP lps`, and ANY
`LkTwoZoneExtInv rt H LkPersistMap.empty ext` (completing `[P0-6]` WP #1!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicEnvWpLvlChk2 leaked arch imports: {arch.toList}"

private theorem liveLevelIn_func' {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ (p : BitVec 64) (u1 u2 : LkLevel), LiveLevelIn H p u1 → LiveLevelIn H p u2 → u1 = u2 := by
  intro p u1; induction u1 generalizing p with
  | zero =>
    intro u2 h1 h2; rw [h1] at h2
    cases u2 with
    | zero => rfl
    | succ _ | param _ | mvar _ => rcases h2 with ⟨_, hc, _⟩; exact absurd hc.2.1 (by decide)
    | max _ _ | imax _ _ => rcases h2 with ⟨_, _, hc, _⟩; exact absurd hc.2.1 (by decide)
  | succ a ih =>
    intro u2 h1 h2; rcases h1 with ⟨ap, hc1, ha1⟩
    cases u2 with
    | zero => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
    | succ b =>
      rcases h2 with ⟨bp, hc2, hb2⟩
      obtain ⟨_, _, o1, ho1, _, _, hp1⟩ := liveCtor_heap_some_c' hc1
      obtain ⟨_, _, o2, ho2, _, _, hp2⟩ := liveCtor_heap_some_c' hc2
      rw [ho1] at ho2; injection ho2 with heq; subst heq; rw [hp1] at hp2; injection hp2 with hL
      injection hL with hEq; subst hEq; rw [ih ap b ha1 hb2]
    | max _ _ | imax _ _ =>
      rcases h2 with ⟨_, _, hc2, _⟩
      obtain ⟨_, _, o1, ho1, ht1, _, _⟩ := liveCtor_heap_some_c' hc1
      obtain ⟨_, _, o2, ho2, ht2, _, _⟩ := liveCtor_heap_some_c' hc2
      rw [ho1] at ho2; injection ho2 with heq; subst heq; omega
    | param _ | mvar _ =>
      rcases h2 with ⟨_, hc2, _⟩
      obtain ⟨_, _, o1, ho1, ht1, _, _⟩ := liveCtor_heap_some_c' hc1
      obtain ⟨_, _, o2, ho2, ht2, _, _⟩ := liveCtor_heap_some_c' hc2
      rw [ho1] at ho2; injection ho2 with heq; subst heq; omega
  | max a1 b1 iha ihb =>
    intro u2 h1 h2; rcases h1 with ⟨ap, bp, hc1, ha1, hb1⟩
    cases u2 with
    | zero => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
    | max a2 b2 =>
      rcases h2 with ⟨ap2, bp2, hc2, ha2, hb2⟩
      obtain ⟨_, _, o1, ho1, _, _, hp1⟩ := liveCtor_heap_some_c' hc1
      obtain ⟨_, _, o2, ho2, _, _, hp2⟩ := liveCtor_heap_some_c' hc2
      rw [ho1] at ho2; injection ho2 with heq; subst heq; rw [hp1] at hp2; injection hp2 with hL
      injection hL with h1e htl; injection htl with h2e; subst h1e; subst h2e
      rw [iha ap a2 ha1 ha2, ihb bp b2 hb1 hb2]
    | succ _ | param _ | mvar _ =>
      rcases h2 with ⟨_, hc2, _⟩
      obtain ⟨_, _, o1, ho1, ht1, _, _⟩ := liveCtor_heap_some_c' hc1
      obtain ⟨_, _, o2, ho2, ht2, _, _⟩ := liveCtor_heap_some_c' hc2
      rw [ho1] at ho2; injection ho2 with heq; subst heq; omega
    | imax _ _ =>
      rcases h2 with ⟨_, _, hc2, _⟩
      obtain ⟨_, _, o1, ho1, ht1, _, _⟩ := liveCtor_heap_some_c' hc1
      obtain ⟨_, _, o2, ho2, ht2, _, _⟩ := liveCtor_heap_some_c' hc2
      rw [ho1] at ho2; injection ho2 with heq; subst heq; omega
  | imax a1 b1 iha ihb =>
    intro u2 h1 h2; rcases h1 with ⟨ap, bp, hc1, ha1, hb1⟩
    cases u2 with
    | zero => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
    | imax a2 b2 =>
      rcases h2 with ⟨ap2, bp2, hc2, ha2, hb2⟩
      obtain ⟨_, _, o1, ho1, _, _, hp1⟩ := liveCtor_heap_some_c' hc1
      obtain ⟨_, _, o2, ho2, _, _, hp2⟩ := liveCtor_heap_some_c' hc2
      rw [ho1] at ho2; injection ho2 with heq; subst heq; rw [hp1] at hp2; injection hp2 with hL
      injection hL with h1e htl; injection htl with h2e; subst h1e; subst h2e
      rw [iha ap a2 ha1 ha2, ihb bp b2 hb1 hb2]
    | succ _ | param _ | mvar _ =>
      rcases h2 with ⟨_, hc2, _⟩
      obtain ⟨_, _, o1, ho1, ht1, _, _⟩ := liveCtor_heap_some_c' hc1
      obtain ⟨_, _, o2, ho2, ht2, _, _⟩ := liveCtor_heap_some_c' hc2
      rw [ho1] at ho2; injection ho2 with heq; subst heq; omega
    | max _ _ =>
      rcases h2 with ⟨_, _, hc2, _⟩
      obtain ⟨_, _, o1, ho1, ht1, _, _⟩ := liveCtor_heap_some_c' hc1
      obtain ⟨_, _, o2, ho2, ht2, _, _⟩ := liveCtor_heap_some_c' hc2
      rw [ho1] at ho2; injection ho2 with heq; subst heq; omega
  | param nm1 =>
    intro u2 h1 h2; rcases h1 with ⟨np1, hc1, hn1⟩
    cases u2 with
    | zero => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
    | param nm2 =>
      rcases h2 with ⟨np2, hc2, hn2⟩
      obtain ⟨_, _, o1, ho1, _, _, hp1⟩ := liveCtor_heap_some_c' hc1
      obtain ⟨_, _, o2, ho2, _, _, hp2⟩ := liveCtor_heap_some_c' hc2
      rw [ho1] at ho2; injection ho2 with heq; subst heq; rw [hp1] at hp2; injection hp2 with hL
      injection hL with hne; subst hne; rw [liveNameIn_func hwf hn1 hn2]
    | succ _ | mvar _ =>
      rcases h2 with ⟨_, hc2, _⟩
      obtain ⟨_, _, o1, ho1, ht1, _, _⟩ := liveCtor_heap_some_c' hc1
      obtain ⟨_, _, o2, ho2, ht2, _, _⟩ := liveCtor_heap_some_c' hc2
      rw [ho1] at ho2; injection ho2 with heq; subst heq; omega
    | max _ _ | imax _ _ =>
      rcases h2 with ⟨_, _, hc2, _⟩
      obtain ⟨_, _, o1, ho1, ht1, _, _⟩ := liveCtor_heap_some_c' hc1
      obtain ⟨_, _, o2, ho2, ht2, _, _⟩ := liveCtor_heap_some_c' hc2
      rw [ho1] at ho2; injection ho2 with heq; subst heq; omega
  | mvar nm1 =>
    intro u2 h1 h2; rcases h1 with ⟨np1, hc1, hn1⟩
    cases u2 with
    | zero => rw [h2] at hc1; exact absurd hc1.2.1 (by decide)
    | mvar nm2 =>
      rcases h2 with ⟨np2, hc2, hn2⟩
      obtain ⟨_, _, o1, ho1, _, _, hp1⟩ := liveCtor_heap_some_c' hc1
      obtain ⟨_, _, o2, ho2, _, _, hp2⟩ := liveCtor_heap_some_c' hc2
      rw [ho1] at ho2; injection ho2 with heq; subst heq; rw [hp1] at hp2; injection hp2 with hL
      injection hL with hne; subst hne; rw [liveNameIn_func hwf hn1 hn2]
    | succ _ | param _ =>
      rcases h2 with ⟨_, hc2, _⟩
      obtain ⟨_, _, o1, ho1, ht1, _, _⟩ := liveCtor_heap_some_c' hc1
      obtain ⟨_, _, o2, ho2, ht2, _, _⟩ := liveCtor_heap_some_c' hc2
      rw [ho1] at ho2; injection ho2 with heq; subst heq; omega
    | max _ _ | imax _ _ =>
      rcases h2 with ⟨_, _, hc2, _⟩
      obtain ⟨_, _, o1, ho1, ht1, _, _⟩ := liveCtor_heap_some_c' hc1
      obtain ⟨_, _, o2, ho2, ht2, _, _⟩ := liveCtor_heap_some_c' hc2
      rw [ho1] at ho2; injection ho2 with heq; subst heq; omega
where
  liveCtor_heap_some_c' {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
      {objs : List (BitVec 64)} {sc : List UInt8}
      (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      ∃ o, H p = some o ∧ o.hdr.tag.toNat = tag ∧ o.hdr.other.toNat = objs.length ∧
        o.pay = .ctor objs sc := by
    rcases hc with ⟨hne, hns, ⟨o, ho, ht, hoth, hp⟩ | ⟨_, hpers, _⟩⟩
    · exact ⟨hne, hns, o, ho, ht, hoth, hp⟩
    · cases hpers

private theorem liveLpsIn_func {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ (p : BitVec 64) (xs ys : List LkName), LiveLpsIn H p xs → LiveLpsIn H p ys → xs = ys := by
  intro p xs; induction xs generalizing p with
  | nil =>
    intro ys hx hy; rw [hx] at hy; cases ys with
    | nil => rfl
    | cons _ _ => rcases hy with ⟨_, _, hc, _⟩; exact absurd hc.2.1 (by decide)
  | cons a atl ih =>
    intro ys hx hy; rcases hx with ⟨hp, tp, hc1, ha, htl⟩
    cases ys with
    | nil => rw [hy] at hc1; exact absurd hc1.2.1 (by decide)
    | cons b btl =>
      rcases hy with ⟨hp2, tp2, hc2, hb, htl2⟩
      rcases hc1 with ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hp1, _⟩⟩
      · rcases hc2 with ⟨_, _, ⟨o2, ho2, _, _, hp2'⟩ | ⟨_, hp2', _⟩⟩
        · rw [ho1] at ho2; injection ho2 with heq; subst heq; rw [hp1] at hp2'
          injection hp2' with hL; injection hL with h1 h2; injection h2 with h3
          subst h1; subst h3; rw [liveNameIn_func hwf ha hb, ih tp btl htl htl2]
        · cases hp2'
      · cases hp1

private theorem lkHeapObjsMem_ext1' {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj} {m : Mem 64},
      p ∈ addrs → H p = some o → lkHeapObjsMem H addrs m →
      ∃ R, (o.atPtr p ⋆ R) m
  | [], _, _, _, hmem, _, _ => absurd hmem List.not_mem_nil
  | a :: rest, p, o, m, hmem, ho, hm => by
    unfold lkHeapObjsMem at hm
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [ho] at hm; exact ⟨lkHeapObjsMem H rest, hm⟩
    · obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
      obtain ⟨R, hR⟩ := lkHeapObjsMem_ext1' hrest ho h2
      have hComb : ((match H a with | some oa => oa.atPtr a | none => fun _ => False) ⋆
          (o.atPtr p ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, h1, hR⟩
      exact ⟨_, by fperm hComb⟩

private theorem liveHeapInv_obj_atPtr {rt p : BitVec 64} {H : LkHeapMap} {o : LkHeapObj}
    {m : Mem 64} (hinv : LkLiveHeapInv rt H m) (ho : H p = some o) :
    ∃ R, (o.atPtr p ⋆ R) m := by
  rcases hinv with ⟨Fh, hmCore⟩
  rcases sep_iff.mp hmCore with ⟨mC, mF, huM, hdM, hC, hF⟩
  rcases hC with ⟨_, _, _, _, _, hdom, _, hmO⟩
  obtain ⟨mO, mR, huO, hdO, hObjs, hRest⟩ := sep_iff.mp (by fperm hmO :
    (lkHeapObjsMem H _ ⋆ _) mC)
  obtain ⟨R0, hR0⟩ := lkHeapObjsMem_ext1' ((hdom p).mp ⟨o, ho⟩) ho hObjs
  have h1 : ((o.atPtr p ⋆ R0) ⋆ _) mC := sep_iff.mpr ⟨mO, mR, huO, hdO, hR0, hRest⟩
  have h2 : (((o.atPtr p ⋆ R0) ⋆ _) ⋆ Fh) m := sep_iff.mpr ⟨mC, mF, huM, hdM, h1, hF⟩
  exact ⟨_, by fperm h2⟩

private theorem leanObjHdr_eq_of_toWord {h1 h2 : LeanObjHdr} (hw : h1.toWord = h2.toWord) :
    h1 = h2 := by
  have h := congrArg LeanObjHdr.fromWord hw
  rwa [LeanObjHdr.fromWord_toWord, LeanObjHdr.fromWord_toWord] at h

private theorem leanObjHdr_atPtr_eq {p : BitVec 64} {h1 h2 : LeanObjHdr} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ R2) m) : h1 = h2 := by
  have c1 : (cell64 p h1.toWord ⋆ R1) m := hm1
  have c2 : (cell64 p h2.toWord ⋆ R2) m := hm2
  exact leanObjHdr_eq_of_toWord
    (Option.some.inj ((loadVal_cell64 c1).symm.trans (loadVal_cell64 c2)))

private theorem list_exists_snoc {α : Type} : ∀ {xs : List α}, xs ≠ [] → ∃ ys y, xs = ys ++ [y]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: tl, _ =>
    let ⟨ys, z, hz⟩ := list_exists_snoc (xs := y :: tl) (by simp)
    ⟨x :: ys, z, by simp [hz]⟩

private theorem liveLevel_nonZero_props {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    {cur : BitVec 64} {u : LkLevel} (hu : LiveLevelIn H cur u) (hne1 : cur ≠ 1#64) :
    cur ≠ 0#64 ∧ isTaggedScalar cur = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ R) m ∧
      (hdr.tag = 1#8 → hdr.other = 1#8 ∧ 24 ≤ hdr.csSz.toNat ∧
        ∃ (a : LkLevel) (ap : BitVec 64), u = .succ a ∧ LiveLevelIn H ap a ∧
        (∃ Ra, (cell64 (cur + 8#64) ap ⋆ Ra) m) ∧
        (∃ Rd, (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
          cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) u.data ⋆ Rd) m)) ∧
      (hdr.tag = 2#8 → hdr.other = 2#8 ∧ 32 ≤ hdr.csSz.toNat ∧
        ∃ (a b : LkLevel) (ap bp : BitVec 64), u = .max a b ∧
        LiveLevelIn H ap a ∧ LiveLevelIn H bp b ∧
        (∃ Ra, (cell64 (cur + 8#64) ap ⋆ Ra) m) ∧ (∃ Rb, (cell64 (cur + 16#64) bp ⋆ Rb) m) ∧
        (∃ Rd, (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
          cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) u.data ⋆ Rd) m)) ∧
      (hdr.tag = 3#8 → hdr.other = 2#8 ∧ 32 ≤ hdr.csSz.toNat ∧
        ∃ (a b : LkLevel) (ap bp : BitVec 64), u = .imax a b ∧
        LiveLevelIn H ap a ∧ LiveLevelIn H bp b ∧
        (∃ Ra, (cell64 (cur + 8#64) ap ⋆ Ra) m) ∧ (∃ Rb, (cell64 (cur + 16#64) bp ⋆ Rb) m) ∧
        (∃ Rd, (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
          cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) u.data ⋆ Rd) m)) ∧
      (hdr.tag = 4#8 → hdr.other = 1#8 ∧ 24 ≤ hdr.csSz.toNat ∧
        ∃ (nm : LkName) (np : BitVec 64), u = .param nm ∧ LiveNameIn H np nm ∧
        (isTaggedScalar np = true ∨ LkLiveObjAt H np) ∧
        (∃ Rn, (cell64 (cur + 8#64) np ⋆ Rn) m) ∧
        (∃ Rd, (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
          cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) u.data ⋆ Rd) m)) ∧
      (hdr.tag = 1#8 ∨ hdr.tag = 2#8 ∨ hdr.tag = 3#8 ∨ hdr.tag = 4#8 ∨ hdr.tag = 5#8) := by
  have mkData : ∀ {tag : Nat} {objs : List (BitVec 64)}
      (hc : LkTwoZoneCtor H LkPersistMap.empty cur tag objs (scalarToBytes i64 u.data)),
      ∃ hdr R, (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ R) m ∧ hdr.tag.toNat = tag ∧
        hdr.other.toNat = objs.length ∧ 8 + objs.length * 8 + 8 ≤ hdr.csSz.toNat ∧
        (∃ Rd, (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
          cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) u.data ⋆ Rd) m) := by
    intro tag objs hc
    obtain ⟨hdr, F, ht, ho, _, hmC⟩ := liveCtor_sep hinv hc
    have hcsGe : 8 + objs.length * 8 + 8 ≤ hdr.csSz.toNat := by
      rcases hc with ⟨_, _, ⟨o, hoH, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
      · have h1 := (hcs cur o hoH) objs (scalarToBytes i64 u.data) hpay
        have hEq : o.hdr = hdr := by
          obtain ⟨R0, hR0'⟩ := liveHeapInv_obj_atPtr hinv hoH
          dsimp only [LkHeapObj.atPtr] at hR0'
          rw [hpay] at hR0'; dsimp only [LkObjPayload.atPtr] at hR0'
          exact leanObjHdr_atPtr_eq (by fperm hR0') (by fperm hmC)
        have hsl : (scalarToBytes i64 u.data).length = 8 := by simp [scalarToBytes, Ty.bytes,
          Ty.size]
        rw [← hEq]; omega
      · cases hp
    have h8 : hdr.other.setWidth 64 <<< 3 = BitVec.ofNat 64 (objs.length * 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by have := hdr.other.isLt; omega),
        ho, Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hdr.other.isLt; omega),
        Nat.mod_eq_of_lt (by have := hdr.other.isLt; omega)]
    have hadd : cur + 8#64 + (hdr.other.setWidth 64 <<< 3) =
        cur + BitVec.ofNat 64 (8 + objs.length * 8) := by
      rw [h8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]
    rw [bytes_scalarToBytes_i64, ← hadd] at hmC
    exact ⟨hdr, array64 (cur + 8#64) objs ⋆
      cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) u.data ⋆ F,
      by fperm hmC, ht, ho, hcsGe, array64 (cur + 8#64) objs ⋆ F, by fperm hmC⟩
  cases u with
  | zero => exact absurd hu hne1
  | succ a =>
    rcases hu with ⟨ap, hc, ha⟩
    obtain ⟨hdr, R, hmH, ht, hoth, hcsGe, hD⟩ := mkData hc
    have ht1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq ht
    have ho1 : hdr.other = 1#8 := BitVec.eq_of_toNat_eq hoth
    obtain ⟨Ra, hRa⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    rw [show cur + BitVec.ofNat 64 (8 + 0 * 8) = cur + 8#64 from rfl] at hRa
    exact ⟨hc.1, hc.2.1, hdr, R, hmH,
      (fun _ => ⟨ho1, by simpa using hcsGe, a, ap, rfl, ha, ⟨Ra, hRa⟩, hD⟩),
      (fun h => by rw [ht1] at h; cases h), (fun h => by rw [ht1] at h; cases h),
      (fun h => by rw [ht1] at h; cases h), Or.inl ht1⟩
  | max a b =>
    rcases hu with ⟨ap, bp, hc, ha, hb⟩
    obtain ⟨hdr, R, hmH, ht, hoth, hcsGe, hD⟩ := mkData hc
    have ht2 : hdr.tag = 2#8 := BitVec.eq_of_toNat_eq ht
    have ho2 : hdr.other = 2#8 := BitVec.eq_of_toNat_eq hoth
    obtain ⟨Ra, hRa⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    obtain ⟨Rb, hRb⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
    rw [show cur + BitVec.ofNat 64 (8 + 0 * 8) = cur + 8#64 from rfl] at hRa
    rw [show cur + BitVec.ofNat 64 (8 + 1 * 8) = cur + 16#64 from rfl] at hRb
    exact ⟨hc.1, hc.2.1, hdr, R, hmH,
      (fun h => by rw [ht2] at h; cases h),
      (fun _ => ⟨ho2, by simpa using hcsGe, a, b, ap, bp, rfl, ha, hb, ⟨Ra, hRa⟩, ⟨Rb, hRb⟩, hD⟩),
      (fun h => by rw [ht2] at h; cases h), (fun h => by rw [ht2] at h; cases h),
      Or.inr (Or.inl ht2)⟩
  | imax a b =>
    rcases hu with ⟨ap, bp, hc, ha, hb⟩
    obtain ⟨hdr, R, hmH, ht, hoth, hcsGe, hD⟩ := mkData hc
    have ht3 : hdr.tag = 3#8 := BitVec.eq_of_toNat_eq ht
    have ho2 : hdr.other = 2#8 := BitVec.eq_of_toNat_eq hoth
    obtain ⟨Ra, hRa⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    obtain ⟨Rb, hRb⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
    rw [show cur + BitVec.ofNat 64 (8 + 0 * 8) = cur + 8#64 from rfl] at hRa
    rw [show cur + BitVec.ofNat 64 (8 + 1 * 8) = cur + 16#64 from rfl] at hRb
    exact ⟨hc.1, hc.2.1, hdr, R, hmH,
      (fun h => by rw [ht3] at h; cases h), (fun h => by rw [ht3] at h; cases h),
      (fun _ => ⟨ho2, by simpa using hcsGe, a, b, ap, bp, rfl, ha, hb, ⟨Ra, hRa⟩, ⟨Rb, hRb⟩, hD⟩),
      (fun h => by rw [ht3] at h; cases h), Or.inr (Or.inr (Or.inl ht3))⟩
  | param nm =>
    rcases hu with ⟨np, hc, hn⟩
    obtain ⟨hdr, R, hmH, ht, hoth, hcsGe, hD⟩ := mkData hc
    have ht4 : hdr.tag = 4#8 := BitVec.eq_of_toNat_eq ht
    have ho1 : hdr.other = 1#8 := BitVec.eq_of_toNat_eq hoth
    have hnpObj : isTaggedScalar np = true ∨ LkLiveObjAt H np := by
      cases nm with
      | anonymous => rw [hn]; exact Or.inl (by decide)
      | str _ _ =>
        rcases hn with ⟨_, _, hcN, _⟩
        rcases hcN with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
        · exact Or.inr (Or.inr (Or.inr ⟨o, ho⟩))
        · cases hp
      | num _ _ =>
        rcases hn with ⟨_, _, hcN, _⟩
        rcases hcN with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
        · exact Or.inr (Or.inr (Or.inr ⟨o, ho⟩))
        · cases hp
    obtain ⟨Rn, hRn⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    rw [show cur + BitVec.ofNat 64 (8 + 0 * 8) = cur + 8#64 from rfl] at hRn
    exact ⟨hc.1, hc.2.1, hdr, R, hmH,
      (fun h => by rw [ht4] at h; cases h), (fun h => by rw [ht4] at h; cases h),
      (fun h => by rw [ht4] at h; cases h),
      (fun _ => ⟨ho1, by simpa using hcsGe, nm, np, rfl, hn, hnpObj, ⟨Rn, hRn⟩, hD⟩),
      Or.inr (Or.inr (Or.inr (Or.inl ht4)))⟩
  | mvar nm =>
    rcases hu with ⟨np, hc, _⟩
    obtain ⟨hdr, R, hmH, ht, _, _, _⟩ := mkData hc
    have ht5 : hdr.tag = 5#8 := BitVec.eq_of_toNat_eq ht
    exact ⟨hc.1, hc.2.1, hdr, R, hmH,
      (fun h => by rw [ht5] at h; cases h), (fun h => by rw [ht5] at h; cases h),
      (fun h => by rw [ht5] at h; cases h), (fun h => by rw [ht5] at h; cases h),
      Or.inr (Or.inr (Or.inr (Or.inr ht5)))⟩

private theorem lkHmapExt_insert_comm {visE stk : BitVec 64} {visAC sCap : Nat}
    {extBase : AllocMap} (hnone : lkHmapExt visE visAC extBase stk = none) :
    AllocMap.insert (lkHmapExt visE visAC extBase) stk sCap =
      lkHmapExt visE visAC (AllocMap.insert extBase stk sCap) := by
  funext q; unfold lkHmapExt
  by_cases hv0 : visE = 0#64
  · rw [ite_eq_left hv0, ite_eq_left hv0]
  · rw [ite_eq_right hv0, ite_eq_right hv0]
    have hne : stk ≠ visE := fun h => by
      subst h; unfold lkHmapExt at hnone; rw [ite_eq_right hv0, AllocMap.insert_self] at hnone
      cases hnone
    by_cases hqs : q = stk
    · subst hqs; rw [AllocMap.insert_self, AllocMap.insert_ne _ hne, AllocMap.insert_self]
    · by_cases hqv : q = visE
      · subst hqv; rw [AllocMap.insert_ne _ hqs, AllocMap.insert_self, AllocMap.insert_self]
      · rw [AllocMap.insert_ne _ hqs, AllocMap.insert_ne _ hqv,
          AllocMap.insert_ne _ hqv, AllocMap.insert_ne _ hqs]

private theorem lkLevel_data_bits (u : LkLevel) :
    ((u.data >>> (32 : Nat)) &&& 1#64) = (if u.structHasMVar then 1#64 else 0#64) ∧
    ((u.data >>> (33 : Nat)) &&& 1#64) = (if u.structHasParam then 1#64 else 0#64) := by
  have hhp : lkLvlDataHasMVar u.data = u.structHasMVar ∧
      lkLvlDataHasParam u.data = u.structHasParam := by
    induction u with
    | zero => exact ⟨by decide, by decide⟩
    | mvar _ =>
      simp only [LkLevel.data, LkLevel.structHasMVar, LkLevel.structHasParam]
      exact ⟨lkLvlDataHasMVar_mkData _ _ _ _, lkLvlDataHasParam_mkData _ _ _ _⟩
    | param _ =>
      simp only [LkLevel.data, LkLevel.structHasMVar, LkLevel.structHasParam]
      exact ⟨lkLvlDataHasMVar_mkData _ _ _ _, lkLvlDataHasParam_mkData _ _ _ _⟩
    | succ a ih =>
      simp only [LkLevel.data, LkLevel.structHasMVar, LkLevel.structHasParam]
      rw [ih.1, ih.2]
      exact ⟨lkLvlDataHasMVar_mkData _ _ _ _, lkLvlDataHasParam_mkData _ _ _ _⟩
    | max a b iha ihb =>
      simp only [LkLevel.data, LkLevel.structHasMVar, LkLevel.structHasParam]
      rw [iha.1, iha.2, ihb.1, ihb.2]
      exact ⟨lkLvlDataHasMVar_mkData _ _ _ _, lkLvlDataHasParam_mkData _ _ _ _⟩
    | imax a b iha ihb =>
      simp only [LkLevel.data, LkLevel.structHasMVar, LkLevel.structHasParam]
      rw [iha.1, iha.2, ihb.1, ihb.2]
      exact ⟨lkLvlDataHasMVar_mkData _ _ _ _, lkLvlDataHasParam_mkData _ _ _ _⟩
  have bit01 : ∀ (x : BitVec 64) (b : Bool),
      ((x &&& 1#64) == 1#64) = b → (x &&& 1#64) = if b then 1#64 else 0#64 := by
    intro x b h; cases b with
    | true => simpa using h
    | false =>
      have hne : (x &&& 1#64) ≠ 1#64 := by simpa using h
      apply BitVec.eq_of_toNat_eq
      have hlt : (x &&& 1#64).toNat < 2 := by
        rw [BitVec.toNat_and]; change x.toNat &&& 1 < 2
        have := Nat.and_le_right (n := x.toNat) (m := 1); omega
      have hne1 : (x &&& 1#64).toNat ≠ 1 := fun h1 => hne (BitVec.eq_of_toNat_eq h1)
      change (x &&& 1#64).toNat = 0; omega
  exact ⟨bit01 _ _ hhp.1, bit01 _ _ hhp.2⟩

private theorem leanObjHdr_toWord_fields (hdr : LeanObjHdr) :
    (hdr.toWord >>> (56 : Nat)).setWidth 32 = hdr.tag.setWidth 32 ∧
    ((hdr.toWord >>> (48 : Nat)) &&& 255#64).setWidth 32 = hdr.other.setWidth 32 ∧
    ((hdr.toWord >>> (32 : Nat)) &&& 65535#64) = hdr.csSz.setWidth 64 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := leanObjHdr_toWord_tag hdr
    have h2 : (hdr.toWord >>> (56 : Nat)) = (hdr.toWord >>> (56 : Nat)) &&& 255#64 := by
      apply BitVec.eq_of_toNat_eq
      have hlt : (hdr.toWord >>> (56 : Nat)).toNat < 256 := by
        rw [BitVec.toNat_ushiftRight]; have := hdr.toWord.isLt; omega
      rw [BitVec.toNat_and]; change _ = _ &&& 255
      rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt hlt]
    rw [h2, h1]; exact BitVec.setWidth_setWidth_of_le hdr.tag (by decide)
  · rw [leanObjHdr_toWord_other hdr]; exact BitVec.setWidth_setWidth_of_le hdr.other (by decide)
  · have hcs := congrArg LeanObjHdr.csSz (LeanObjHdr.fromWord_toWord hdr)
    have hEq : hdr.csSz = BitVec.setWidth 16 (hdr.toWord >>> (32 : Nat)) := hcs.symm
    rw [hEq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have hlt : (hdr.toWord >>> (32 : Nat)).toNat % 65536 < 2 ^ 64 := by omega
    rw [show (65535#64 : BitVec 64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show 2 ^ 16 = 65536 from rfl, Nat.mod_eq_of_lt hlt]

private theorem array64_focus_pair {stk : BitVec 64} {ws : List (BitVec 64)} {idx : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hidx : 2 * idx + 1 < ws.length) (hfit : 8 * ws.length < 2 ^ 64)
    (hm : (array64 stk ws ⋆ R) m) :
    (cell64 (stk + BitVec.ofNat 64 (16 * idx)) (ws[2 * idx]'(by omega)) ⋆
     cell64 (stk + BitVec.ofNat 64 (16 * idx + 8)) (ws[2 * idx + 1]'hidx) ⋆
     array64 stk (ws.take (2 * idx)) ⋆
     array64 (stk + BitVec.ofNat 64 (16 * idx + 16)) (ws.drop (2 * idx + 2)) ⋆ R) m := by
  have hsp1 : ws = ws.take (2 * idx) ++
      (ws[2 * idx]'(by omega) :: ws[2 * idx + 1]'hidx :: ws.drop (2 * idx + 2)) := by
    have h0 := (List.take_append_drop (2 * idx) ws).symm
    have hd1 := List.drop_eq_getElem_cons (i := 2 * idx) (l := ws) (by omega)
    have hd2 := List.drop_eq_getElem_cons (i := 2 * idx + 1) (l := ws) hidx
    rw [hd1, hd2] at h0; exact h0
  have htl : (ws.take (2 * idx)).length = 2 * idx := by rw [List.length_take]; omega
  have ha1 : array64 stk ws =
      (array64 stk (ws.take (2 * idx)) ⋆
       array64 (stk + BitVec.ofNat 64 (16 * idx))
         (ws[2 * idx]'(by omega) :: ws[2 * idx + 1]'hidx :: ws.drop (2 * idx + 2))) := by
    have h0 : array64 stk ws = array64 stk (ws.take (2 * idx) ++
        (ws[2 * idx]'(by omega) :: ws[2 * idx + 1]'hidx :: ws.drop (2 * idx + 2))) :=
      congrArg (array64 stk) hsp1
    rw [h0, array64_append, htl, show 8 * (2 * idx) = 16 * idx by omega]
  rw [ha1, array64_cons, array64_cons] at hm
  have h1 : stk + BitVec.ofNat 64 (16 * idx) + 8 = stk + BitVec.ofNat 64 (16 * idx + 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 * idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * idx + 8 < 2 ^ 64)]
  have h2 : stk + BitVec.ofNat 64 (16 * idx + 8) + 8 = stk + BitVec.ofNat 64 (16 * idx + 16) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 * idx + 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * idx + 16 < 2 ^ 64)]
  rw [h1, h2] at hm; fperm hm

private theorem array64_unfocus_pair {stk v0 v1 : BitVec 64} {ws : List (BitVec 64)} {idx : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hidx : 2 * idx + 1 < ws.length) (hfit : 8 * ws.length < 2 ^ 64)
    (hm : (cell64 (stk + BitVec.ofNat 64 (16 * idx)) v0 ⋆
     cell64 (stk + BitVec.ofNat 64 (16 * idx + 8)) v1 ⋆
     array64 stk (ws.take (2 * idx)) ⋆
     array64 (stk + BitVec.ofNat 64 (16 * idx + 16)) (ws.drop (2 * idx + 2)) ⋆ R) m) :
    (array64 stk ((ws.set (2 * idx) v0).set (2 * idx + 1) v1) ⋆ R) m := by
  have hsp : (ws.set (2 * idx) v0).set (2 * idx + 1) v1 =
      ws.take (2 * idx) ++ (v0 :: v1 :: ws.drop (2 * idx + 2)) := by
    apply List.ext_getElem (by simp; omega)
    intro j hj1 hj2
    have htl : (ws.take (2 * idx)).length = 2 * idx := by rw [List.length_take]; omega
    by_cases hlt : j < 2 * idx
    · rw [List.getElem_append_left (by omega), List.getElem_take,
        List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    · rw [List.getElem_append_right (by omega)]
      simp only [htl]
      by_cases hj0 : j = 2 * idx
      · subst hj0; simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [List.getElem_set_ne (by omega), List.getElem_set_self]
      · by_cases hj1' : j = 2 * idx + 1
        · subst hj1'; simp only [show 2 * idx + 1 - 2 * idx = 1 by omega, List.getElem_cons_succ,
            List.getElem_cons_zero, List.getElem_set_self]
        · have hge2 : j - 2 * idx = (j - (2 * idx + 2)) + 2 := by omega
          simp only [hge2, List.getElem_cons_succ, List.getElem_drop,
            show 2 * idx + 2 + (j - (2 * idx + 2)) = j by omega]
          rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  have h1 : stk + BitVec.ofNat 64 (16 * idx) + 8 = stk + BitVec.ofNat 64 (16 * idx + 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 * idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * idx + 8 < 2 ^ 64)]
  have h2 : stk + BitVec.ofNat 64 (16 * idx + 8) + 8 = stk + BitVec.ofNat 64 (16 * idx + 16) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 * idx + 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * idx + 16 < 2 ^ 64)]
  have ha : array64 stk ((ws.set (2 * idx) v0).set (2 * idx + 1) v1) =
      (array64 stk (ws.take (2 * idx)) ⋆
       cell64 (stk + BitVec.ofNat 64 (16 * idx)) v0 ⋆
       cell64 (stk + BitVec.ofNat 64 (16 * idx + 8)) v1 ⋆
       array64 (stk + BitVec.ofNat 64 (16 * idx + 16)) (ws.drop (2 * idx + 2))) := by
    rw [hsp, array64_append, List.length_take, Nat.min_eq_left (by omega),
      show 8 * (2 * idx) = 16 * idx by omega, array64_cons, array64_cons, h1, h2]
    ac_rfl
  rw [ha]; fperm hm

private theorem bv64_stk_addr0 (stk t : BitVec 64) (ht : t.toNat ≤ 0x01000000) :
    stk + (t <<< (1 : Nat)) * (8 : BitVec 64) = stk + BitVec.ofNat 64 (16 * t.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show ((8 : BitVec 64)).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_stk_addr1 (stk t : BitVec 64) (ht : t.toNat ≤ 0x01000000) :
    stk + ((t <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (16 * t.toNat + 8) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show ((1 : BitVec 64)).toNat = 1 from rfl, show ((8 : BitVec 64)).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private def LkStkPairRest (stk : BitVec 64) (ws : List (BitVec 64)) (idx : Nat)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 stk (ws.take (2 * idx)) ⋆
  array64 (stk + BitVec.ofNat 64 (16 * idx + 16)) (ws.drop (2 * idx + 2)) ⋆ R

private theorem array64_focus_pair_bv {stk t : BitVec 64} {ws : List (BitVec 64)} {idx : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ht : t.toNat = idx) (htLe : idx ≤ 0x01000000)
    (hidx : 2 * idx + 1 < ws.length) (hfit : 8 * ws.length < 2 ^ 64)
    (hm : (array64 stk ws ⋆ R) m) :
    (cell64 (stk + (t <<< (1 : Nat)) * (8 : BitVec 64)) (ws[2 * idx]'(by omega)) ⋆
     cell64 (stk + ((t <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) (ws[2 * idx + 1]'hidx) ⋆
     LkStkPairRest stk ws idx R) m := by
  rw [bv64_stk_addr0 stk t (by omega), bv64_stk_addr1 stk t (by omega), ht]
  unfold LkStkPairRest; have h := array64_focus_pair hidx hfit hm; fperm h

private theorem array64_unfocus_pair_bv {stk t v0 v1 : BitVec 64} {ws : List (BitVec 64)} {idx :
  Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (stk + (t <<< (1 : Nat)) * (8 : BitVec 64)) v0 ⋆
     cell64 (stk + ((t <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) v1 ⋆
     LkStkPairRest stk ws idx R) m)
    (ht : t.toNat = idx) (htLe : idx ≤ 0x01000000)
    (hidx : 2 * idx + 1 < ws.length) (hfit : 8 * ws.length < 2 ^ 64) :
    (array64 stk ((ws.set (2 * idx) v0).set (2 * idx + 1) v1) ⋆ R) m := by
  rw [bv64_stk_addr0 stk t (by omega), bv64_stk_addr1 stk t (by omega), ht] at hm
  unfold LkStkPairRest at hm; exact array64_unfocus_pair hidx hfit (by fperm hm)

private theorem lkLvlChk_grow_arith {cap t : BitVec 64} {n : Nat}
    (hcapPos : 0 < cap.toNat) (hcapLe : cap.toNat ≤ 0x01000000) (ht : t.toNat = n) (hn : n ≤
      cap.toNat) :
    (n + 3 ≤ cap.toNat → BitVec.ult cap (t + (3 : BitVec 64)) = false) ∧
    (¬ n + 3 ≤ cap.toNat → BitVec.ult cap (t + (3 : BitVec 64)) = true) ∧
    (cap <<< (1 : Nat)).toNat = 2 * cap.toNat ∧
    BitVec.ule (cap <<< (1 : Nat)) cap = false ∧
    (2 * cap.toNat ≤ 0x01000000 → BitVec.ult (0x01000000 : BitVec 64) (cap <<< (1 : Nat)) = false) ∧
    (¬ 2 * cap.toNat ≤ 0x01000000 →
      BitVec.ult (0x01000000 : BitVec 64) (cap <<< (1 : Nat)) = true) := by
  have h3 : ((3 : BitVec 64)).toNat = 3 := rfl
  have hM : ((0x01000000 : BitVec 64)).toNat = 0x01000000 := rfl
  have ht3 : (t + (3 : BitVec 64)).toNat = n + 3 := by
    rw [bv64_add_toNat (by rw [ht, h3]; omega), ht, h3]
  have hnc : (cap <<< (1 : Nat)).toNat = 2 * cap.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨fun h => by unfold BitVec.ult; rw [ht3]; exact decide_eq_false (by omega),
    fun h => by unfold BitVec.ult; rw [ht3]; exact decide_eq_true (by omega), hnc,
    by unfold BitVec.ule; rw [hnc]; exact decide_eq_false (by omega),
    fun h => by unfold BitVec.ult; rw [hnc, hM]; exact decide_eq_false (by omega),
    fun h => by unfold BitVec.ult; rw [hnc, hM]; exact decide_eq_true (by omega)⟩

private theorem lkLvlChk_post_bin_ok {lps : List LkName} {u a b : LkLevel} {expHp0 : BitVec 32}
    (hu : u = .max a b ∨ u = .imax a b) (hParA : LkLevelParamsIn lps a)
    (hParB : LkLevelParamsIn lps b) (hExp0 : expHp0 = if a.structHasParam then 1#32 else 0#32) :
    LkLevelParamsIn lps u ∧
    (b.structHasParam = true → (1#32 : BitVec 32) = if u.structHasParam then 1#32 else 0#32) ∧
    (b.structHasParam = false → expHp0 = if u.structHasParam then 1#32 else 0#32) := by
  rcases hu with rfl | rfl <;>
    exact ⟨⟨hParA, hParB⟩, fun h => by simp [LkLevel.structHasParam, h],
      fun h => by simpa [LkLevel.structHasParam, h] using hExp0⟩

private theorem liveLps_cons_props {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    {p : BitVec 64} {hd : LkName} {tl : List LkName} (h : LiveLpsIn H p (hd :: tl)) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (hp tp : BitVec 64),
      LiveNameIn H hp hd ∧ LiveLpsIn H tp tl ∧ hp ≠ 0#64 ∧
      hdr.tag = 1#8 ∧ hdr.other = 2#8 ∧ 24 ≤ hdr.csSz.toNat ∧
      (∃ R0, (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R0) m) ∧
      (∃ R1, (cell64 (p + 8#64) hp ⋆ R1) m) ∧
      (∃ R2, (cell64 (p + 16#64) tp ⋆ R2) m) := by
  rcases h with ⟨hp, tp, hc, hhd, htl⟩
  obtain ⟨hdr, F, ht, ho, _, hmC⟩ := liveCtor_sep hinv hc
  have hcsGe : 24 ≤ hdr.csSz.toNat := by
    rcases hc with ⟨_, _, ⟨o, hoH, _, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · have h1 := (hcs p o hoH) [hp, tp] [] hpay
      have hEq : o.hdr = hdr := by
        obtain ⟨R0, hR0'⟩ := liveHeapInv_obj_atPtr hinv hoH
        dsimp only [LkHeapObj.atPtr] at hR0'
        rw [hpay] at hR0'; dsimp only [LkObjPayload.atPtr] at hR0'
        exact leanObjHdr_atPtr_eq (by fperm hR0') (by fperm hmC)
      rw [← hEq]; simpa using h1.1
    · cases hp0
  have hhp0 : hp ≠ 0#64 := by
    cases hd with
    | anonymous => rw [hhd]; decide
    | str _ _ => rcases hhd with ⟨_, _, hcN, _⟩; exact hcN.1
    | num _ _ => rcases hhd with ⟨_, _, hcN, _⟩; exact hcN.1
  obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
  obtain ⟨R2, hR2⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
  rw [show p + BitVec.ofNat 64 (8 + 0 * 8) = p + 8#64 from rfl] at hR1
  rw [show p + BitVec.ofNat 64 (8 + 1 * 8) = p + 16#64 from rfl] at hR2
  exact ⟨hc.1, hc.2.1, hdr, hp, tp, hhd, htl, hhp0, BitVec.eq_of_toNat_eq ht,
    BitVec.eq_of_toNat_eq ho, hcsGe, ⟨_, by fperm hmC⟩, ⟨R1, hR1⟩, ⟨R2, hR2⟩⟩

private def LkVisOk (H : LkHeapMap) (lps : List LkName) (extBase : AllocMap)
    (visE visCap visLen : BitVec 64)
    (visEs : List (BitVec 64 × BitVec 64 × BitVec 64)) (visAC : Nat) : Prop :=
  (visE ≠ 0#64 → extBase visE = none) ∧
  (visE = 0#64 ↔ visCap = 0#64) ∧ (visE = 0#64 → visLen = 0#64) ∧
  (visE ≠ 0#64 → visEs.length = visCap.toNat ∧ visCap.toNat ≤ 0x08000000 ∧
    visLen.toNat ≤ visCap.toNat ∧ lkHmapCountUsed visEs ≤ visLen.toNat ∧
    visCap.toNat * 24 ≤ visAC ∧ visAC ≤ 2 ^ 64 ∧
    (∀ e ∈ visEs, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
    ∀ e ∈ visEs, e.2.2 = 1#64 → LkVisLvlSem H lps e.1 e.2.1)

private theorem lkVis_getOr_step {H : LkHeapMap} {lps : List LkName} {extBase : AllocMap}
    {vis k visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {visAC : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hV : LkVisOk H lps extBase visE visCap visLen visEs visAC)
    (hm : (lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
      lkSlot24BufFoot visE visCap visEs visAC ⋆ R) m)
    (hQ : ∀ cv,
      (cv ≠ 0#64 → (cv >>> (62 : Nat)) = 2#64 → LkVisLvlSem H lps k cv) →
      Q (cv, ()) m) :
    lkHmapGetOrSpec (vis, k, 0#64, ()) m Q X := by
  dsimp only [lkHmapGetOrSpec]
  refine ⟨visE, visCap, visLen, 0#64, visEs,
    (if visE = 0#64 then emp
     else region (visE + BitVec.ofNat 64 (visCap.toNat * 24))
            (visAC - visCap.toNat * 24)) ⋆ R,
    fun _ he0 => ⟨(hV.2.2.2 he0).1, by have := (hV.2.2.2 he0).2.1; omega⟩, ?_, ?_⟩
  · unfold lkSlot24BufFoot at hm
    by_cases he0 : visE = 0#64
    · rw [ite_eq_left he0] at hm; rw [ite_eq_left he0, ite_eq_left (Or.inr he0)]
      simp only [sep_emp] at hm ⊢; fperm hm
    · have hc0 : visCap ≠ 0#64 := fun h => he0 (hV.2.1.mpr h)
      rw [ite_eq_right he0] at hm
      rw [ite_eq_right he0, ite_eq_right (not_or.mpr ⟨hc0, he0⟩)]; fperm hm
  · refine hQ _ fun hnz hblk => ?_
    by_cases he0 : visE = 0#64
    · simp [he0] at hnz
    · have hc0 : visCap ≠ 0#64 := fun h => he0 (hV.2.1.mpr h)
      rw [ite_eq_right (not_or.mpr ⟨hc0, he0⟩)] at hnz hblk ⊢
      cases hlk : lkHmapLookup visEs visCap k with
      | none => rw [hlk] at hnz; exact absurd rfl hnz
      | some pr =>
        simp only [Option.map_some, Option.getD_some] at hblk ⊢
        obtain ⟨e, he, hu1, hk1, hv1⟩ := lkHmapLookup_mem (hV.2.2.2 he0).1 hlk
        have hsem := (hV.2.2.2 he0).2.2.2.2.2.2.2 e he hu1
        rw [hk1, hv1] at hsem; exact hsem

private theorem lkVis_insert_step {rt vis stk key val : BitVec 64} {sCap : Nat}
    {H : LkHeapMap} {lps : List LkName} {extBase : AllocMap}
    {visE visCap visLen : BitVec 64} {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {visAC : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hV : LkVisOk H lps extBase visE visCap visLen visEs visAC)
    (hstkExt : lkHmapExt visE visAC extBase stk = none)
    (hSemNew : LkVisLvlSem H lps key val)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (AllocMap.insert (lkHmapExt visE visAC extBase) stk sCap) ⋆
      lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
      lkSlot24BufFoot visE visCap visEs visAC ⋆ R) m)
    (hQ : ∀ ok visE' visCap' visLen' visEs' visAC' m',
      LkVisOk H lps extBase visE' visCap' visLen' visEs' visAC' →
      lkHmapExt visE' visAC' extBase stk = none →
      (LkTwoZoneExtInv rt H LkPersistMap.empty
          (AllocMap.insert (lkHmapExt visE' visAC' extBase) stk sCap) ⋆
        lkHmapHdrMem vis visE' visCap' visLen' 0#64 ⋆
        lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ R) m' →
      Q (ok, ()) m') :
    lkHmapInsertSemSpec (rt, vis, key, val, ()) m Q X := by
  have hextBaseStk : extBase stk = none := by
    unfold lkHmapExt at hstkExt; split at hstkExt
    · exact hstkExt
    · by_cases hEq : stk = visE
      · subst hEq; rw [AllocMap.insert_self] at hstkExt; cases hstkExt
      · rw [AllocMap.insert_ne _ hEq] at hstkExt; exact hstkExt
  have hneVis : visE ≠ 0#64 → visE ≠ stk := fun hne0 hEq => by
    subst hEq; unfold lkHmapExt at hstkExt; rw [ite_eq_right hne0, AllocMap.insert_self] at hstkExt
    cases hstkExt
  rw [lkHmapExt_insert_comm hstkExt] at hm
  refine lkTwoZoneExt_hmap_insert_step
    (extBase := AllocMap.insert extBase stk sCap)
    (Sem := LkVisLvlSem H lps)
    (fun hne0 => by rw [AllocMap.insert_ne _ (hneVis hne0)]; exact hV.1 hne0)
    hV.2 hm fun ok visE' visCap' visLen' visEs' visAC' m' hBN' hWf' hm' => ?_
  have hV' : LkVisOk H lps extBase visE' visCap' visLen' visEs' visAC' :=
    ⟨fun hne => by
      have h1 := hBN' hne
      by_cases hEq : visE' = stk
      · subst hEq; rw [AllocMap.insert_self] at h1; cases h1
      · rw [AllocMap.insert_ne _ hEq] at h1; exact h1,
     hWf'.1, hWf'.2.1, fun hne => by
      obtain ⟨a, b, c, d, e, f, h01, hs⟩ := hWf'.2.2 hne
      exact ⟨a, b, c, d, e, f, h01, fun ent hent hu1 => by
        rcases hs ent hent hu1 with ⟨rfl, rfl⟩ | hOld
        · exact hSemNew
        · exact hOld⟩⟩
  have hstkExt' : lkHmapExt visE' visAC' extBase stk = none := by
    unfold lkHmapExt; by_cases hv0 : visE' = 0#64
    · rw [ite_eq_left hv0]; exact hextBaseStk
    · rw [ite_eq_right hv0]
      have hne : stk ≠ visE' := fun h => by
        have h1 := hBN' hv0; subst h; rw [AllocMap.insert_self] at h1; cases h1
      rw [AllocMap.insert_ne _ hne]; exact hextBaseStk
  rw [← lkHmapExt_insert_comm hstkExt'] at hm'
  exact hQ ok visE' visCap' visLen' visEs' visAC' m' hV' hstkExt' hm'

private theorem lkTwoZoneExt_free_buf' {rt p : BitVec 64} {cap : Nat} {H : LkHeapMap}
    {extRest : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hp0 : p ≠ 0#64) (hcapPos : 0 < cap) (hextNone : extRest p = none)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest p cap) ⋆
      region p cap ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty extRest ⋆ F) m' → Q () m') :
    c0MheapFreeSpec (rt, p, ()) m Q X := by
  rcases sep_pure_l.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty (AllocMap.insert extRest p cap) ⋆
      (region p cap ⋆ F)) m) with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 (AllocMap.insert extRest p cap) 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ region p cap ⋆ F)) m)
  have hlive_p : w.live p = some cap := w.extra p cap (AllocMap.insert_self _ _ _)
  have hdisj := lkZoneCore_disjoint_of_region (p := p) (cap := cap)
    (F := LkPersistMem LkPersistMap.empty ⋆ F) w hcapPos (by fperm hmW)
  dsimp only [c0MheapFreeSpec]
  refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ F, ?_⟩
  rw [ite_eq_right hp0]
  refine ⟨cap, hlive_p, by dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW,
    fun regs' m' _ hm' => hQ m' ?_⟩
  have hcore := lkZoneCore_erase_extra (rm' := w.rm) (extraLive' := extRest)
    w w.delLen w.delLe w.hMinCap w.liveObjs ⟨rfl, rfl⟩
    (fun q c hqc => by
      have hqp : q ≠ p := fun h => by subst h; rw [hextNone] at hqc; cases hqc
      exact ⟨hqp, w.extra q c (by rw [AllocMap.insert_ne _ hqp]; exact hqc)⟩)
    hdisj (by fperm hm')
  exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩

private abbrev LkStkFrame := BitVec 64 × LkLevel × Bool

private def LkLvlChkInv (rt vis l : BitVec 64) (H : LkHeapMap) (uE : LkLevel)
    (lps : List LkName) (extBase : AllocMap) (F : Mem 64 → Prop)
    (st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List LkStkFrame) (mL : Mem 64) : Prop :=
  let (cap, stk, top, res, fs) := st
  ∃ (sCap : Nat) (ws : List (BitVec 64))
    (visE visCap visLen : BitVec 64)
    (visEs : List (BitVec 64 × BitVec 64 × BitVec 64)) (visAC : Nat),
    stk ≠ 0#64 ∧ 16 ≤ cap.toNat ∧ cap.toNat ≤ 0x01000000 ∧
    ws.length = 2 * cap.toNat ∧ 16 * cap.toNat ≤ sCap ∧ sCap ≤ 2 ^ 64 ∧
    top.toNat = fs.length ∧ fs.length ≤ cap.toNat ∧ lkStkWordsOk fs ws ∧
    (∀ fr ∈ fs, LiveLevelIn H fr.1 fr.2.1 ∧
      (fr.2.2 = true → fr.1 ≠ 1#64 ∧
        ((∃ a, fr.2.1 = .succ a) ∨ (∃ a b, fr.2.1 = .max a b) ∨
         (∃ a b, fr.2.1 = .imax a b)))) ∧
    (res = 0#64 → LkLevelParamsIn lps uE ∨ ∃ fr ∈ fs, fr.1 = l) ∧
    (res ≠ 0#64 → res = 2#64 ∨ res = 4#64 ∨ res = 6#64 ∨
      isTaggedScalar res = true ∨ LkLiveObjAt H res) ∧
    lkHmapExt visE visAC extBase stk = none ∧
    LkVisOk H lps extBase visE visCap visLen visEs visAC ∧
    (LkTwoZoneExtInv rt H LkPersistMap.empty
       (AllocMap.insert (lkHmapExt visE visAC extBase) stk sCap) ⋆
     array64 stk ws ⋆
     region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
     lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
     lkSlot24BufFoot visE visCap visEs visAC ⋆ F) mL

private theorem lkLvlChk_break_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rt vis : BitVec 64} {H : LkHeapMap} {uE : LkLevel} {lps : List LkName}
    {extBase : AllocMap} {F : Mem 64 → Prop}
    {cap stk res : BitVec 64} {sCap : Nat} {ws : List (BitVec 64)}
    {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {visAC : Nat} {mB : Mem 64}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hstk0 : stk ≠ 0#64) (hcapPos : 16 ≤ cap.toNat) (hcapLe : cap.toNat ≤ 0x01000000)
    (hwsLen : ws.length = 2 * cap.toNat) (hsCapLe : 16 * cap.toNat ≤ sCap) (hsCapFit : sCap ≤ 2 ^
      64)
    (hstkExtNone : lkHmapExt visE visAC extBase stk = none)
    (hVOk : LkVisOk H lps extBase visE visCap visLen visEs visAC)
    (hr0 : res = 0#64 → LkLevelParamsIn lps uE)
    (hrNe : res ≠ 0#64 → res = 2#64 ∨ res = 4#64 ∨ res = 6#64 ∨
      isTaggedScalar res = true ∨ LkLiveObjAt H res)
    (hmB : (LkTwoZoneExtInv rt H LkPersistMap.empty
         (AllocMap.insert (lkHmapExt visE visAC extBase) stk sCap) ⋆
       array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
       lkSlot24BufFoot visE visCap visEs visAC ⋆ F) mB)
    (hRet : ∀ (undef visE' visCap' visLen' : BitVec 64)
        (visEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (visAC' : Nat) (m' : Mem 64),
        (visE' ≠ 0#64 → extBase visE' = none) →
        ((visE' = 0#64 ↔ visCap' = 0#64) ∧ (visE' = 0#64 → visLen' = 0#64) ∧
          (visE' ≠ 0#64 → visEs'.length = visCap'.toNat ∧ visCap'.toNat ≤ 0x08000000 ∧
            visCap'.toNat * 24 ≤ visAC' ∧ visAC' ≤ 2 ^ 64)) →
        (undef = 0#64 → LkLevelParamsIn lps uE) →
        (undef ≠ 0#64 → undef = 2#64 ∨ undef = 4#64 ∨ undef = 6#64 ∨
          isTaggedScalar undef = true ∨ LkLiveObjAt H undef) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty (lkHmapExt visE' visAC' extBase) ⋆
          lkHmapHdrMem vis visE' visCap' visLen' 0#64 ⋆
          lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ F) m' →
        Q (undef, ()) m') :
    wp Γ Q X (Expr.call "c0_mheap_free" (as := [i64, i64]) (bs := [])
      (Arg.var rt, Arg.var stk, PUnit.unit) fun _ =>
      Expr.ret (rs := [i64]) (Arg.var res, PUnit.unit)) mB := by
  have hmReg : (LkTwoZoneExtInv rt H LkPersistMap.empty
      (AllocMap.insert (lkHmapExt visE visAC extBase) stk sCap) ⋆
      region stk sCap ⋆
      (lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
       lkSlot24BufFoot visE visCap visEs visAC ⋆ F)) mB := by
    have hR1 := sep_mono (P' := region stk (16 * cap.toNat))
      (fun _ ha => by
        have := array64_to_region (by omega) ha
        rwa [show 8 * ws.length = 16 * cap.toNat by omega] at this)
      (by fperm hmB : (array64 stk ws ⋆
        (region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
         LkTwoZoneExtInv rt H LkPersistMap.empty
           (AllocMap.insert (lkHmapExt visE visAC extBase) stk sCap) ⋆
         lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
         lkSlot24BufFoot visE visCap visEs visAC ⋆ F)) mB)
    have hMrg : ((region stk (16 * cap.toNat) ⋆
        region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat)) ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty
           (AllocMap.insert (lkHmapExt visE visAC extBase) stk sCap) ⋆
         lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
         lkSlot24BufFoot visE visCap visEs visAC ⋆ F)) mB := by fperm hR1
    rw [region_merge_eq (a := stk) (n1 := 16 * cap.toNat)
      (n2 := sCap - 16 * cap.toNat) (n := sCap) (by omega) hsCapFit] at hMrg
    fperm hMrg
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
  refine lkTwoZoneExt_free_buf' hstk0 (by omega) hstkExtNone hmReg fun mF hmF => ?_
  have hq := hRet res visE visCap visLen visEs visAC mF hVOk.1
    ⟨hVOk.2.1, hVOk.2.2.1, fun hne =>
      let ⟨a, b, _, _, c, d, _, _⟩ := hVOk.2.2.2 hne; ⟨a, b, c, d⟩⟩
    hr0 hrNe (by fperm hmF)
  clear hRet; sym => fsteps

private theorem lkLvlChk_done_of_pop {H : LkHeapMap} {lps : List LkName} {l cur : BitVec 64}
    {uE u : LkLevel} {fs : List LkStkFrame} {post : Bool}
    (hwf : LkHeapWf H) (huE : LiveLevelIn H l uE) (hu : LiveLevelIn H cur u)
    (hDone : LkLevelParamsIn lps uE ∨ ∃ fr ∈ fs ++ [(cur, u, post)], fr.1 = l)
    (hCur : LkLevelParamsIn lps u) :
    LkLevelParamsIn lps uE ∨ ∃ fr ∈ fs, fr.1 = l := by
  rcases hDone with h | ⟨fr, hfr, heq⟩
  · exact Or.inl h
  · rcases List.mem_append.mp hfr with hIn | hLast
    · exact Or.inr ⟨fr, hIn, heq⟩
    · simp only [List.mem_singleton] at hLast; subst hLast
      have h1 : cur = l := heq; subst h1
      rw [liveLevelIn_func' hwf cur uE u huE hu]; exact Or.inl hCur

private theorem lkLvlChk_done_push {lps : List LkName} {l cur : BitVec 64}
    {uE u : LkLevel} {fs extra : List LkStkFrame}
    (hDone : LkLevelParamsIn lps uE ∨ ∃ fr ∈ fs ++ [(cur, u, false)], fr.1 = l) :
    LkLevelParamsIn lps uE ∨ ∃ fr ∈ (fs ++ [(cur, u, true)]) ++ extra, fr.1 = l := by
  rcases hDone with h | ⟨fr, hfr, heq⟩
  · exact Or.inl h
  · rcases List.mem_append.mp hfr with hIn | hLast
    · exact Or.inr ⟨fr, List.mem_append_left _ (List.mem_append_left _ hIn), heq⟩
    · simp only [List.mem_singleton] at hLast; subst hLast
      exact Or.inr ⟨(cur, u, true), List.mem_append_left _ (by simp), heq⟩

private theorem lkLvlChk_ret {rt vis : BitVec 64} {H : LkHeapMap} {uE : LkLevel}
    {lps : List LkName} {ext0 : AllocMap} {visE0 : BitVec 64}
    {F : Mem 64 → Prop} {Q : Post [i64]}
    (hQ : ∀ (undef : BitVec 64) (ext' : AllocMap)
        (visE' visCap' visLen' visTombs' : BitVec 64)
        (visEs' : List (BitVec 64 × BitVec 64 × BitVec 64)) (visAC' : Nat) (m' : Mem 64),
        (visE' = 0#64 → ext' = (if visE0 = 0#64 then ext0 else AllocMap.erase ext0 visE0)) →
        (visE' ≠ 0#64 → visCap' ≠ 0#64 ∧ ext' visE' = some visAC' ∧
          AllocMap.erase ext' visE' = (if visE0 = 0#64 then ext0 else AllocMap.erase ext0 visE0) ∧
          visEs'.length = visCap'.toNat ∧ visCap'.toNat ≤ 0x08000000 ∧
          visCap'.toNat * 24 ≤ visAC' ∧ visAC' ≤ 2 ^ 64) →
        (undef = 0#64 → LkLevelParamsIn lps uE) →
        (undef ≠ 0#64 → undef = 2#64 ∨ undef = 4#64 ∨ undef = 6#64 ∨
          isTaggedScalar undef = true ∨ LkLiveObjAt H undef) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext' ⋆
         lkHmapHdrMem vis visE' visCap' visLen' visTombs' ⋆
         lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ F) m' →
        Q (undef, ()) m')
    {undef visE' visCap' visLen' : BitVec 64}
    {visEs' : List (BitVec 64 × BitVec 64 × BitVec 64)} {visAC' : Nat} {m' : Mem 64}
    (hBN : visE' ≠ 0#64 → (if visE0 = 0#64 then ext0 else AllocMap.erase ext0 visE0) visE' = none)
    (hW : (visE' = 0#64 ↔ visCap' = 0#64) ∧ (visE' = 0#64 → visLen' = 0#64) ∧
      (visE' ≠ 0#64 → visEs'.length = visCap'.toNat ∧ visCap'.toNat ≤ 0x08000000 ∧
        visCap'.toNat * 24 ≤ visAC' ∧ visAC' ≤ 2 ^ 64))
    (hu0 : undef = 0#64 → LkLevelParamsIn lps uE)
    (huNe : undef ≠ 0#64 → undef = 2#64 ∨ undef = 4#64 ∨ undef = 6#64 ∨
      isTaggedScalar undef = true ∨ LkLiveObjAt H undef)
    (hm' : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (lkHmapExt visE' visAC' (if visE0 = 0#64 then ext0 else AllocMap.erase ext0 visE0)) ⋆
      lkHmapHdrMem vis visE' visCap' visLen' 0#64 ⋆
      lkSlot24BufFoot visE' visCap' visEs' visAC' ⋆ F) m') :
    Q (undef, ()) m' := by
  let extBase := if visE0 = 0#64 then ext0 else AllocMap.erase ext0 visE0
  refine hQ undef (lkHmapExt visE' visAC' extBase) visE' visCap' visLen' 0#64 visEs' visAC' m'
    (fun h0 => by unfold lkHmapExt; rw [ite_eq_left h0])
    (fun hne => by
      obtain ⟨hl, hc, ha, hf⟩ := hW.2.2 hne
      refine ⟨fun h => hne (hW.1.mpr h), ?_, ?_, hl, hc, ha, hf⟩
      · unfold lkHmapExt; rw [ite_eq_right hne, AllocMap.insert_self]
      · funext q; unfold lkHmapExt; rw [ite_eq_right hne]
        by_cases hq : q = visE'
        · subst hq; simp [AllocMap.erase]; exact (hBN hne).symm
        · simp [AllocMap.erase, AllocMap.insert, hq]; rfl)
    hu0 huNe hm'

private theorem lkLvlChk_split_init_stk {sraw : BitVec 64} {sCap0 : Nat}
    {R : Mem 64 → Prop} {m1 : Mem 64} (hs256 : 256 ≤ sCap0) (hsFit0 : sCap0 ≤ 2 ^ 64)
    (hm1 : (region sraw sCap0 ⋆ R) m1) :
    ∃ w0 w1 wsTail0, wsTail0.length = 30 ∧
      (cell64 sraw w0 ⋆ cell64 (sraw + 8#64) w1 ⋆
       array64 (sraw + 16#64) wsTail0 ⋆ region (sraw + 256#64) (sCap0 - 256) ⋆ R) m1 := by
  have hsp0 : (region sraw 256 ⋆ (region (sraw + 256#64) (sCap0 - 256) ⋆ R)) m1 := by
    have h1 := sep_mono (P' := region sraw 256 ⋆ region (sraw + 256#64) (sCap0 - 256))
      (fun _ hr => by
        rw [← region_merge_eq (a := sraw) (n1 := 256) (n2 := sCap0 - 256) (n := sCap0)
          (by omega) hsFit0] at hr; exact hr) hm1
    fperm h1
  obtain ⟨mArr0, mRest0, hu0, hd0, hmReg0, hmRest0⟩ := sep_iff.mp hsp0
  obtain ⟨ws0, hws0Len, hmArr0⟩ := region_to_array64 32 (by omega) hmReg0
  rcases ws0 with _ | ⟨w0, _ | ⟨w1, wsTail0⟩⟩ <;> try (simp at hws0Len)
  rw [array64_cons, array64_cons,
    show sraw + 8 + 8 = sraw + 16#64 by rw [BitVec.add_assoc]; rfl] at hmArr0
  have h0 := sep_iff.mpr ⟨mArr0, mRest0, hu0, hd0, hmArr0, hmRest0⟩
  exact ⟨w0, w1, wsTail0, hws0Len, by fperm h0⟩

private theorem lkLvlChk_ofNat_and1 (k : Nat) :
    ((BitVec.ofNat 64 (k + 1) &&& 1#64) = 0#64) ↔ (k + 1) % 2 = 0 := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, BitVec.toNat_ofNat] at ht
    change (k + 1) % 2 ^ 64 &&& 1 = 0 at ht
    rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show 2 ^ 1 = 2 from rfl] at ht
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    change (k + 1) % 2 ^ 64 &&& 1 = 0
    rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show 2 ^ 1 = 2 from rfl]
    omega

private theorem lkLvlChk_lps_ne_zero {H : LkHeapMap} {p : BitVec 64} {lps : List LkName}
    (h : LiveLpsIn H p lps) : p ≠ 0#64 := by
  cases lps with
  | nil => rw [h]; decide
  | cons _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

private theorem liveLevel_comp_chs {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) {cur : BitVec 64} {u : LkLevel}
    (hu : LiveLevelIn H cur u) :
    (∀ a, u = .succ a → ∃ ap R0, LiveLevelIn H ap a ∧ (cell64 (cur + 8#64) ap ⋆ R0) m) ∧
    (∀ a b, (u = .max a b ∨ u = .imax a b) →
      ∃ ap bp R0 R1, LiveLevelIn H ap a ∧ LiveLevelIn H bp b ∧
        (cell64 (cur + 8#64) ap ⋆ R0) m ∧ (cell64 (cur + 16#64) bp ⋆ R1) m) := by
  refine ⟨fun a heq => ?_, fun a b heq => ?_⟩
  · subst heq; rcases hu with ⟨ap, hc, ha⟩
    obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    rw [show cur + BitVec.ofNat 64 (8 + 0 * 8) = cur + 8#64 from rfl] at hR0
    exact ⟨ap, R0, ha, hR0⟩
  · rcases heq with rfl | rfl <;> (
      rcases hu with ⟨ap, bp, hc, ha, hb⟩
      obtain ⟨R0, hR0⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
      obtain ⟨R1, hR1⟩ := liveCtor_field_cell64 hinv hc (i := 1) (by simp)
      rw [show cur + BitVec.ofNat 64 (8 + 0 * 8) = cur + 8#64 from rfl] at hR0
      rw [show cur + BitVec.ofNat 64 (8 + 1 * 8) = cur + 16#64 from rfl] at hR1
      exact ⟨ap, bp, R0, R1, ha, hb, hR0, hR1⟩)

private theorem liveLevel_post_info {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    {cur : BitVec 64} {u : LkLevel} (hu : LiveLevelIn H cur u) (hne1 : cur ≠ 1#64)
    (hComp : (∃ a, u = .succ a) ∨ (∃ a b, u = .max a b) ∨ (∃ a b, u = .imax a b)) :
    isTaggedScalar cur = false ∧
    ∃ (hdr : LeanObjHdr) (R0 Rd : Mem 64 → Prop) (a : LkLevel) (ap : BitVec 64)
      (Ra : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ R0) m ∧
      (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
        cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) u.data ⋆ Rd) m ∧
      LiveLevelIn H ap a ∧ (cell64 (cur + 8#64) ap ⋆ Ra) m ∧
      ((hdr.tag = 1#8 ∧ u = .succ a) ∨
       ((hdr.tag = 2#8 ∨ hdr.tag = 3#8) ∧ ∃ b bp Rb,
          (u = .max a b ∨ u = .imax a b) ∧ LiveLevelIn H bp b ∧
          (cell64 (cur + 16#64) bp ⋆ Rb) m)) := by
  obtain ⟨_, hns, hdr, R0, hmH, hT1, hT2, hT3, hT4, hTags⟩ :=
    liveLevel_nonZero_props hinv hcs hu hne1
  rcases hTags with ht1 | ht2 | ht3 | ht4 | ht5
  · obtain ⟨_, _, a, ap, hu1, ha, ⟨Ra, hRa⟩, ⟨Rd, hRd⟩⟩ := hT1 ht1
    exact ⟨hns, hdr, R0, Rd, a, ap, Ra, hmH, hRd, ha, hRa, Or.inl ⟨ht1, hu1⟩⟩
  · obtain ⟨_, _, a, b, ap, bp, hu2, ha, hb, ⟨Ra, hRa⟩, ⟨Rb, hRb⟩, ⟨Rd, hRd⟩⟩ := hT2 ht2
    exact ⟨hns, hdr, R0, Rd, a, ap, Ra, hmH, hRd, ha, hRa,
      Or.inr ⟨Or.inl ht2, b, bp, Rb, Or.inl hu2, hb, hRb⟩⟩
  · obtain ⟨_, _, a, b, ap, bp, hu3, ha, hb, ⟨Ra, hRa⟩, ⟨Rb, hRb⟩, ⟨Rd, hRd⟩⟩ := hT3 ht3
    exact ⟨hns, hdr, R0, Rd, a, ap, Ra, hmH, hRd, ha, hRa,
      Or.inr ⟨Or.inr ht3, b, bp, Rb, Or.inr hu3, hb, hRb⟩⟩
  · obtain ⟨_, _, _, _, hu4, _⟩ := hT4 ht4
    rcases hComp with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> (rw [hu4] at h; cases h)
  · rcases hComp with ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · rcases hu with ⟨_, hc, _⟩; obtain ⟨hdr', _, ht', _, _, hmC⟩ := liveCtor_sep hinv hc
      have hEq := leanObjHdr_atPtr_eq hmH (by fperm hmC)
      rw [← hEq, ht5] at ht'; cases ht'
    · rcases hu with ⟨_, _, hc, _⟩; obtain ⟨hdr', _, ht', _, _, hmC⟩ := liveCtor_sep hinv hc
      have hEq := leanObjHdr_atPtr_eq hmH (by fperm hmC)
      rw [← hEq, ht5] at ht'; cases ht'
    · rcases hu with ⟨_, _, hc, _⟩; obtain ⟨hdr', _, ht', _, _, hmC⟩ := liveCtor_sep hinv hc
      have hEq := leanObjHdr_atPtr_eq hmH (by fperm hmC)
      rw [← hEq, ht5] at ht'; cases ht'

private theorem lkLvlChk_zero_of_one {H : LkHeapMap} {u : LkLevel}
    (h : LiveLevelIn H 1#64 u) : u = .zero := by
  cases u with
  | zero => rfl
  | succ _ | param _ | mvar _ => rcases h with ⟨_, hc, _⟩; exact absurd hc.2.1 (by decide)
  | max _ _ | imax _ _ => rcases h with ⟨_, _, hc, _⟩; exact absurd hc.2.1 (by decide)

private theorem lkLvlChk_tag123_arith {hdr : LeanObjHdr}
    (ht123 : hdr.tag = 1#8 ∨ hdr.tag = 2#8 ∨ hdr.tag = 3#8)
    (hOth : (hdr.tag = 1#8 → hdr.other = 1#8 ∧ 24 ≤ hdr.csSz.toNat) ∧
            (hdr.tag = 2#8 → hdr.other = 2#8 ∧ 32 ≤ hdr.csSz.toNat) ∧
            (hdr.tag = 3#8 → hdr.other = 2#8 ∧ 32 ≤ hdr.csSz.toNat)) :
    (hdr.toWord >>> (56 : Nat)).setWidth 32 = hdr.tag.setWidth 32 ∧
    hdr.tag.setWidth 32 ≠ 5#32 ∧ hdr.tag.setWidth 32 ≠ 4#32 ∧
    ((hdr.tag.setWidth 32 == 1#32) || (hdr.tag.setWidth 32 == 2#32) ||
     (hdr.tag.setWidth 32 == 3#32)) = true ∧
    ((hdr.toWord >>> (48 : Nat)) &&& 255#64).setWidth 32 =
      (if hdr.tag.setWidth 32 == 1#32 then 1#32 else 2#32) ∧
    ((hdr.toWord >>> (32 : Nat)) &&& 65535#64).ult
      (if hdr.tag.setWidth 32 == 1#32 then 24#64 else 32#64) = false := by
  have hF := leanObjHdr_toWord_fields hdr
  refine ⟨hF.1, ?_, ?_, ?_, ?_, ?_⟩
  · rcases ht123 with h | h | h <;> (rw [h]; decide)
  · rcases ht123 with h | h | h <;> (rw [h]; decide)
  · rcases ht123 with h | h | h <;> (rw [h]; rfl)
  · rw [hF.2.1]; rcases ht123 with h | h | h
    · rw [h, (hOth.1 h).1]; rfl
    · rw [h, (hOth.2.1 h).1]; rfl
    · rw [h, (hOth.2.2 h).1]; rfl
  · rw [hF.2.2]; unfold BitVec.ult
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.csSz.isLt; omega)]
    rcases ht123 with h | h | h
    · have := (hOth.1 h).2; rw [h]
      change decide (hdr.csSz.toNat < 24) = false; exact decide_eq_false (by omega)
    · have := (hOth.2.1 h).2; rw [h]
      change decide (hdr.csSz.toNat < 32) = false; exact decide_eq_false (by omega)
    · have := (hOth.2.2 h).2; rw [h]
      change decide (hdr.csSz.toNat < 32) = false; exact decide_eq_false (by omega)

private theorem lkLvlChk_hdr_exact_arith {hdr : LeanObjHdr} {t o : BitVec 8} {minSz : Nat}
    (ht : hdr.tag = t) (ho : hdr.other = o) (hcs : minSz ≤ hdr.csSz.toNat) (hmin : minSz < 2 ^ 64) :
    (hdr.toWord >>> (56 : Nat)).setWidth 32 = t.setWidth 32 ∧
    ((hdr.toWord >>> (48 : Nat)) &&& 255#64).setWidth 32 = o.setWidth 32 ∧
    ((hdr.toWord >>> (32 : Nat)) &&& 65535#64).ult (BitVec.ofNat 64 minSz) = false := by
  have hF := leanObjHdr_toWord_fields hdr
  refine ⟨by rw [hF.1, ht], by rw [hF.2.1, ho], ?_⟩
  rw [hF.2.2]; unfold BitVec.ult
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.csSz.isLt; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmin]
  exact decide_eq_false (by omega)

private theorem lkLvlChk_post_bval_sem {H : LkHeapMap} {lps : List LkName}
    {cur : BitVec 64} {u : LkLevel} (hu : LiveLevelIn H cur u) (hpar : LkLevelParamsIn lps u) :
    LkVisLvlSem H lps cur
      (if u.structHasParam then 0x8000000000000002#64 else 0x8000000000000001#64) := by
  intro _
  refine ⟨u, hu, hpar, ?_⟩
  cases u.structHasParam <;> simp

private theorem lkLvlChk_init_inv {rt vis l sraw : BitVec 64} {H : LkHeapMap} {uE : LkLevel}
    {lps : List LkName} {extBase : AllocMap} {F : Mem 64 → Prop}
    {visE0 visCap0 visLen0 : BitVec 64} {visEs0 : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {visAC0 sCap0 : Nat} {wsTail0 : List (BitVec 64)} {m2 : Mem 64}
    (hsraw0 : sraw ≠ 0#64) (hwsTailLen : wsTail0.length = 30)
    (hs256 : 256 ≤ sCap0) (hsFit0 : sCap0 ≤ 2 ^ 64)
    (huE : LiveLevelIn H l uE) (hsExtNone : lkHmapExt visE0 visAC0 extBase sraw = none)
    (hVOk0 : LkVisOk H lps extBase visE0 visCap0 visLen0 visEs0 visAC0)
    (hm2 : (cell64 sraw l ⋆ cell64 (sraw + 8#64) 0#64 ⋆ array64 (sraw + 16#64) wsTail0 ⋆
      region (sraw + 256#64) (sCap0 - 256) ⋆
      LkTwoZoneExtInv rt H LkPersistMap.empty
        (AllocMap.insert (lkHmapExt visE0 visAC0 extBase) sraw sCap0) ⋆
      lkHmapHdrMem vis visE0 visCap0 visLen0 0#64 ⋆
      lkSlot24BufFoot visE0 visCap0 visEs0 visAC0 ⋆ F) m2) :
    LkLvlChkInv rt vis l H uE lps extBase F (16#64, sraw, 1#64, 0#64, [(l, uE, false)]) m2 :=
  ⟨sCap0, l :: 0#64 :: wsTail0, visE0, visCap0, visLen0, visEs0, visAC0,
   hsraw0, by decide, by decide, by simp [hwsTailLen], hs256, hsFit0, rfl, by simp,
   ⟨by simp [hwsTailLen], fun i hi => by
     have hi0 : i = 0 := by simp at hi; omega
     subst hi0; simp⟩,
   fun fr hfr => by simp at hfr; subst hfr; exact ⟨huE, fun h => by cases h⟩,
   fun _ => Or.inr ⟨(l, uE, false), List.mem_cons_self, rfl⟩, fun h => absurd rfl h,
   hsExtNone, hVOk0, by
     have hA : (array64 sraw (l :: 0#64 :: wsTail0) ⋆ region (sraw + 256#64) (sCap0 - 256) ⋆
         LkTwoZoneExtInv rt H LkPersistMap.empty
           (AllocMap.insert (lkHmapExt visE0 visAC0 extBase) sraw sCap0) ⋆
         lkHmapHdrMem vis visE0 visCap0 visLen0 0#64 ⋆
         lkSlot24BufFoot visE0 visCap0 visEs0 visAC0 ⋆ F) m2 := by
       rw [array64_cons, array64_cons,
         show sraw + 8 + 8 = sraw + 16#64 by rw [BitVec.add_assoc]; rfl]; fperm hm2
     fperm hA⟩

private theorem lkLvlChk_exit_hr0 {lps : List LkName} {l top res : BitVec 64} {uE : LkLevel}
    {fs : List LkStkFrame} (htopEq : top.toNat = fs.length)
    (hDoneR : res = 0#64 → LkLevelParamsIn lps uE ∨ ∃ fr ∈ fs, fr.1 = l)
    (hExit : top = 0#64 ∨ res ≠ 0#64) : res = 0#64 → LkLevelParamsIn lps uE := fun hr0 => by
  rcases hExit with rfl | hne
  · rcases hDoneR hr0 with hok | ⟨fr, hfr, _⟩
    · exact hok
    · have hnil : fs = [] := List.eq_nil_of_length_eq_zero (by simpa using htopEq.symm)
      rw [hnil] at hfr; cases hfr
  · exact absurd hr0 hne

private theorem lkLvlChk_push1_inv {rt vis l cur ap' capG stkG top vE1 vC1 vL1 : BitVec 64}
    {H : LkHeapMap} {uE a : LkLevel} {lps : List LkName} {extBase : AllocMap} {F : Mem 64 → Prop}
    {fs' : List LkStkFrame} {wsG : List (BitVec 64)} {vEs1 : List (BitVec 64 × BitVec 64 × BitVec
      64)}
    {sCapG vAC1 : Nat} {mG2 : Mem 64}
    (hskG : stkG ≠ 0#64) (hcPosG : 16 ≤ capG.toNat) (hcLeG : capG.toNat ≤ 0x01000000)
    (hfitG : fs'.length + 3 ≤ capG.toNat) (hwlG : wsG.length = 2 * capG.toNat)
    (hsLeG : 16 * capG.toNat ≤ sCapG) (hsFitG : sCapG ≤ 2 ^ 64)
    (htopSub : (top - (1 : BitVec 64)).toNat = fs'.length)
    (hwsOkG : lkStkWordsOk fs' wsG)
    (hfs'Live : ∀ fr ∈ fs', LiveLevelIn H fr.1 fr.2.1 ∧
      (fr.2.2 = true → fr.1 ≠ 1#64 ∧
        ((∃ a, fr.2.1 = .succ a) ∨ (∃ a b, fr.2.1 = .max a b) ∨ (∃ a b, fr.2.1 = .imax a b))))
    (hcurLive : LiveLevelIn H cur (.succ a)) (hcur1 : cur ≠ 1#64) (ha' : LiveLevelIn H ap' a)
    (hDoneR : LkLevelParamsIn lps uE ∨ ∃ fr ∈ fs' ++ [(cur, .succ a, false)], fr.1 = l)
    (hseG : lkHmapExt vE1 vAC1 extBase stkG = none) (hV1 : LkVisOk H lps extBase vE1 vC1 vL1 vEs1
      vAC1)
    (hm2 : (array64 stkG (((wsG.set (2 * fs'.length) cur).set (2 * fs'.length + 1) 1#64).set
        (2 * (fs'.length + 1)) ap' |>.set (2 * (fs'.length + 1) + 1) 0#64) ⋆
      LkTwoZoneExtInv rt H LkPersistMap.empty
        (AllocMap.insert (lkHmapExt vE1 vAC1 extBase) stkG sCapG) ⋆
      region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat) ⋆
      lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1 ⋆ F) mG2) :
    (1 + lkStkMeasure ((fs' ++ [(cur, .succ a, true)]) ++ [(ap', a, false)]) <
      1 + lkStkMeasure (fs' ++ [(cur, .succ a, false)])) ∧
    LkLvlChkInv rt vis l H uE lps extBase F
      (capG, stkG, (top - (1 : BitVec 64)) + (1 : BitVec 64) + (1 : BitVec 64), 0#64,
       (fs' ++ [(cur, .succ a, true)]) ++ [(ap', a, false)]) mG2 := by
  have h1nat : ((1 : BitVec 64)).toNat = 1 := rfl
  have ht1n : ((top - (1 : BitVec 64)) + (1 : BitVec 64)).toNat = fs'.length + 1 := by
    rw [bv64_add_toNat (by rw [htopSub, h1nat]; omega), htopSub, h1nat]
  have hOk2 := lkStkWordsOk_push (p := ap') (u := a) (post := false)
    (lkStkWordsOk_push (p := cur) (u := .succ a) (post := true) hwsOkG (by omega))
    (by simp [hwlG]; omega)
  refine ⟨by simp only [lkStkMeasure_append, lkStkMeasure, lkLevelTreeSize,
      ↓reduceIte, Bool.false_eq_true]; omega,
    sCapG, (((wsG.set (2 * fs'.length) cur).set (2 * fs'.length + 1) 1#64).set
      (2 * (fs'.length + 1)) ap').set (2 * (fs'.length + 1) + 1) 0#64,
    vE1, vC1, vL1, vEs1, vAC1, hskG, hcPosG, hcLeG, by simp [hwlG], hsLeG, hsFitG,
    by rw [bv64_add_toNat (by rw [ht1n, h1nat]; omega), ht1n, h1nat]; simp, by simp; omega,
    by simpa using hOk2,
    fun fr hfr => by
      simp only [List.mem_append, List.mem_singleton] at hfr
      rcases hfr with (h1 | rfl) | rfl
      · exact hfs'Live fr h1
      · exact ⟨hcurLive, fun _ => ⟨hcur1, Or.inl ⟨a, rfl⟩⟩⟩
      · exact ⟨ha', fun h => by cases h⟩,
    fun _ => lkLvlChk_done_push (extra := [(ap', a, false)]) hDoneR,
    fun h => absurd rfl h, hseG, hV1, by fperm hm2⟩

private theorem lkLvlChk_push2_inv {rt vis l cur bp' ap'' capG stkG top vE1 vC1 vL1 : BitVec 64}
    {H : LkHeapMap} {uE u a b : LkLevel} {lps : List LkName} {extBase : AllocMap} {F : Mem 64 →
      Prop}
    {fs' : List LkStkFrame} {wsG : List (BitVec 64)} {vEs1 : List (BitVec 64 × BitVec 64 × BitVec
      64)}
    {sCapG vAC1 : Nat} {mG3 : Mem 64}
    (hskG : stkG ≠ 0#64) (hcPosG : 16 ≤ capG.toNat) (hcLeG : capG.toNat ≤ 0x01000000)
    (hfitG : fs'.length + 3 ≤ capG.toNat) (hwlG : wsG.length = 2 * capG.toNat)
    (hsLeG : 16 * capG.toNat ≤ sCapG) (hsFitG : sCapG ≤ 2 ^ 64)
    (htopSub : (top - (1 : BitVec 64)).toNat = fs'.length)
    (hwsOkG : lkStkWordsOk fs' wsG)
    (hfs'Live : ∀ fr ∈ fs', LiveLevelIn H fr.1 fr.2.1 ∧
      (fr.2.2 = true → fr.1 ≠ 1#64 ∧
        ((∃ a, fr.2.1 = .succ a) ∨ (∃ a b, fr.2.1 = .max a b) ∨ (∃ a b, fr.2.1 = .imax a b))))
    (huBin : u = .max a b ∨ u = .imax a b)
    (hcurLive : LiveLevelIn H cur u) (hcur1 : cur ≠ 1#64)
    (hb' : LiveLevelIn H bp' b) (ha'' : LiveLevelIn H ap'' a)
    (hDoneR : LkLevelParamsIn lps uE ∨ ∃ fr ∈ fs' ++ [(cur, u, false)], fr.1 = l)
    (hseG : lkHmapExt vE1 vAC1 extBase stkG = none) (hV1 : LkVisOk H lps extBase vE1 vC1 vL1 vEs1
      vAC1)
    (hm3 : (array64 stkG ((((((wsG.set (2 * fs'.length) cur).set (2 * fs'.length + 1) 1#64).set
        (2 * (fs'.length + 1)) bp').set (2 * (fs'.length + 1) + 1) 0#64).set
        (2 * (fs'.length + 2)) ap'').set (2 * (fs'.length + 2) + 1) 0#64) ⋆
      LkTwoZoneExtInv rt H LkPersistMap.empty
        (AllocMap.insert (lkHmapExt vE1 vAC1 extBase) stkG sCapG) ⋆
      region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat) ⋆
      lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1 ⋆ F) mG3) :
    (1 + lkStkMeasure ((fs' ++ [(cur, u, true)]) ++ [(bp', b, false), (ap'', a, false)]) <
      1 + lkStkMeasure (fs' ++ [(cur, u, false)])) ∧
    LkLvlChkInv rt vis l H uE lps extBase F
      (capG, stkG, (top - (1 : BitVec 64)) + (1 : BitVec 64) + (1 : BitVec 64) + (1 : BitVec 64),
       0#64, (fs' ++ [(cur, u, true)]) ++ [(bp', b, false), (ap'', a, false)]) mG3 := by
  have h1nat : ((1 : BitVec 64)).toNat = 1 := rfl
  have ht1n : ((top - (1 : BitVec 64)) + (1 : BitVec 64)).toNat = fs'.length + 1 := by
    rw [bv64_add_toNat (by rw [htopSub, h1nat]; omega), htopSub, h1nat]
  have ht2n : (((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64)).toNat = fs'.length + 2
    := by
    rw [bv64_add_toNat (by rw [ht1n, h1nat]; omega), ht1n, h1nat]
  have hSzBin : lkLevelTreeSize u = 1 + lkLevelTreeSize a + lkLevelTreeSize b := by
    rcases huBin with rfl | rfl <;> rfl
  have hCompBin : (∃ a, u = .succ a) ∨ (∃ a b, u = .max a b) ∨ (∃ a b, u = .imax a b) := by
    rcases huBin with rfl | rfl
    · exact Or.inr (Or.inl ⟨a, b, rfl⟩)
    · exact Or.inr (Or.inr ⟨a, b, rfl⟩)
  have hOk3 := lkStkWordsOk_push (p := ap'') (u := a) (post := false)
    (lkStkWordsOk_push (p := bp') (u := b) (post := false)
      (lkStkWordsOk_push (p := cur) (u := u) (post := true) hwsOkG (by omega))
      (by simp [hwlG]; omega)) (by simp [hwlG]; omega)
  refine ⟨by simp only [lkStkMeasure_append, lkStkMeasure, hSzBin,
      ↓reduceIte, Bool.false_eq_true]; omega,
    sCapG, (((((wsG.set (2 * fs'.length) cur).set (2 * fs'.length + 1) 1#64).set
      (2 * (fs'.length + 1)) bp').set (2 * (fs'.length + 1) + 1) 0#64).set
      (2 * (fs'.length + 2)) ap'').set (2 * (fs'.length + 2) + 1) 0#64,
    vE1, vC1, vL1, vEs1, vAC1, hskG, hcPosG, hcLeG, by simp [hwlG], hsLeG, hsFitG,
    by rw [bv64_add_toNat (by rw [ht2n, h1nat]; omega), ht2n, h1nat]; simp, by simp; omega,
    by simpa [List.append_assoc] using hOk3,
    fun fr hfr => by
      rcases List.mem_append.mp hfr with h12 | h34
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hfs'Live fr h1
        · rw [List.mem_singleton.mp h2]; exact ⟨hcurLive, fun _ => ⟨hcur1, hCompBin⟩⟩
      · rcases List.mem_cons.mp h34 with rfl | h4
        · exact ⟨hb', fun h => by cases h⟩
        · rw [List.mem_singleton.mp h4]; exact ⟨ha'', fun h => by cases h⟩,
    fun _ => lkLvlChk_done_push (extra := [(bp', b, false), (ap'', a, false)]) hDoneR,
    fun h => absurd rfl h, hseG, hV1, by fperm hm3⟩

/-! ### Sub-`Expr` Extractors & Factored Branch WPs for `lk_level_check_with_vis` -/

private def kLetL {ts : List Ty} (x : Tup Val ts) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := ts') _ k => if h : ts' = ts then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kLoadL (x : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (t := t') _ k => if h : t' = i64 then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kCallL {bs : List Ty} (x : Tup Val bs) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call _ (bs := bs') _ k _ => if h : bs' = bs then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kJnzTL : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t | _ => .ret (.imm 0, ())
private def kJnzEL : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ e => e | _ => .ret (.imm 0, ())
private def kGrpB0L {ts : List Ty} (J : Cont ts) (x : Tup Val ts) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) b _ =>
    if h : s = [ts] then Blocks.get (h ▸ b (h ▸ (J, ()))) .here x else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kGrpEL {ts : List Ty} (J : Cont ts) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) _ e => if h : s = [ts] then e (h ▸ (J, ())) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
private def kSkipStoreL : Nat → Expr Val Cont [i64] → Expr Val Cont [i64]
  | 0, e => e
  | n + 1, .let_ (ts := ts') _ k =>
    if h : ts' = [Ty.bits 64] then kSkipStoreL n (k (h ▸ ((0#64 : BitVec 64),
      ()))) else .ret (.imm 0, ())
  | _ + 1, .store _ _ k => k
  | _ + 1, _ => .ret (.imm 0, ())
private def kSkipLoadL (v : BitVec 64) : Nat → Expr Val Cont [i64] → Expr Val Cont [i64]
  | 0, e => e
  | n + 1, .let_ (ts := ts') _ k =>
    if h : ts' = [Ty.bits 64] then kSkipLoadL v n (k (h ▸ ((0#64 : BitVec 64),
      ()))) else .ret (.imm 0, ())
  | _ + 1, .load (t := t') _ k => if h : t' = Ty.bits 64 then k (h ▸ v) else .ret (.imm 0, ())
  | _ + 1, _ => .ret (.imm 0, ())
private abbrev kFL (e : Expr Val Cont [i64]) := e |> kLetL (ts := [Ty.bool]) (false, ()) |> kJnzEL
private abbrev kTL (e : Expr Val Cont [i64]) := e |> kLetL (ts := [Ty.bool]) (true, ()) |> kJnzTL
private abbrev kL0L (e : Expr Val Cont [i64]) := e |> kLetL (ts := [Ty.bits 64]) (0#64, ())

private def lvlChkIterExpr (rt pool vis l lpsP : BitVec 64)
    (Jbrk L Jcont : Cont [i64, i64, i64, i64])
    (cap stk top cur post : BitVec 64) : Expr Val Cont [i64] :=
  lk_level_check_with_vis_body Val Cont (rt, pool, vis, l, lpsP, ())
  |> kFL |> kFL
  |> kFL
  |> kFL |> kL0L |> kFL
  |> kCallL (bs := [i64]) (0#64, ()) |> kFL
  |> kL0L |> kCallL (bs := [i64]) (0#64, ()) |> kFL
  |> kSkipStoreL 5 |> kSkipStoreL 5
  |> kGrpEL Jbrk |> kGrpB0L L (cap, stk, top, 0#64, ())
  |> kTL |> kTL
  |> kLetL (ts := [Ty.bits 64]) (top - (1 : BitVec 64), ())
  |> kSkipLoadL cur 6 |> kSkipLoadL post 6
  |> kGrpEL Jcont

private def lvlChkPostTrueExpr (rt pool vis l lpsP : BitVec 64)
    (Jbrk L Jcont : Cont [i64, i64, i64, i64]) (cap stk top cur : BitVec 64) :
    Expr Val Cont [i64] :=
  lvlChkIterExpr rt pool vis l lpsP Jbrk L Jcont cap stk top cur 1#64 |> kFL

private def lvlChkTagSplitExpr (rt pool vis l lpsP : BitVec 64)
    (Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]) (cap stk top cur hdrW : BitVec 64) :
    Expr Val Cont [i64] :=
  lvlChkIterExpr rt pool vis l lpsP Jbrk L Jcont cap stk top cur 0#64
  |> kTL |> kFL |> kFL |> kL0L |> kFL
  |> kCallL (bs := [i64]) (0#64, ()) |> kFL
  |> kLoadL hdrW
  |> kL0L |> kLetL (ts := [Ty.bits 64]) ((hdrW >>> 32) &&& 65535#64, ())
  |> kL0L |> kL0L |> kLetL (ts := [Ty.bits 32]) (((hdrW >>> 48) &&& 255#64).setWidth 32, ())
  |> kL0L |> kLetL (ts := [Ty.bits 32]) ((hdrW >>> 56).setWidth 32, ())
  |> kFL |> kGrpEL Jtag

private def lvlChkTag4Expr (rt pool vis l lpsP : BitVec 64)
    (Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]) (cap stk top cur hdrW : BitVec 64) :
    Expr Val Cont [i64] :=
  lvlChkTagSplitExpr rt pool vis l lpsP Jbrk L Jcont Jtag cap stk top cur hdrW |> kTL |> kFL |> kFL

private def lvlChkTag123Expr (rt pool vis l lpsP : BitVec 64)
    (Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]) (cap stk top cur hdrW : BitVec 64) :
    Expr Val Cont [i64] :=
  lvlChkTagSplitExpr rt pool vis l lpsP Jbrk L Jcont Jtag cap stk top cur hdrW |> kFL

private theorem lk_lvl_chk_tag123_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rt pool vis l lpsP cap stk top cur : BitVec 64} {H : LkHeapMap} {uE u : LkLevel}
    {lps : List LkName} {extBase : AllocMap} {F : Mem 64 → Prop} {fs' : List LkStkFrame}
    {sCap visAC : Nat} {ws : List (BitVec 64)} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {hdr : LeanObjHdr} {mL : Mem 64}
    {Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hstk0 : stk ≠ 0#64) (hcapPos : 16 ≤ cap.toNat) (hcapLe : cap.toNat ≤ 0x01000000)
    (hwsLen : ws.length = 2 * cap.toNat) (hsCapLe : 16 * cap.toNat ≤ sCap) (hsCapFit : sCap ≤ 2 ^
      64)
    (hfsLe : (fs' ++ [(cur, u, false)]).length ≤ cap.toNat)
    (htopSub : (top - (1 : BitVec 64)).toNat = fs'.length) (hwsOk' : lkStkWordsOk fs' ws)
    (hcurLive : LiveLevelIn H cur u) (hcur1 : cur ≠ 1#64)
    (hfs'Live : ∀ fr ∈ fs', LiveLevelIn H fr.1 fr.2.1 ∧
      (fr.2.2 = true → fr.1 ≠ 1#64 ∧
        ((∃ a, fr.2.1 = .succ a) ∨ (∃ a b, fr.2.1 = .max a b) ∨ (∃ a b, fr.2.1 = .imax a b))))
    (hDoneR : LkLevelParamsIn lps uE ∨ ∃ fr ∈ fs' ++ [(cur, u, false)], fr.1 = l)
    (hstkExtN : lkHmapExt visE visAC extBase stk = none)
    (hVOk : LkVisOk H lps extBase visE visCap visLen visEs visAC)
    (ht123 : hdr.tag = 1#8 ∨ hdr.tag = 2#8 ∨ hdr.tag = 3#8)
    (hT1 : hdr.tag = 1#8 → hdr.other = 1#8 ∧ 24 ≤ hdr.csSz.toNat ∧ ∃ a, u = .succ a)
    (hT2 : hdr.tag = 2#8 → hdr.other = 2#8 ∧ 32 ≤ hdr.csSz.toNat ∧ ∃ a b, u = .max a b)
    (hT3 : hdr.tag = 3#8 → hdr.other = 2#8 ∧ 32 ≤ hdr.csSz.toNat ∧ ∃ a b, u = .imax a b)
    (hmL : (LkTwoZoneExtInv rt H LkPersistMap.empty
         (AllocMap.insert (lkHmapExt visE visAC extBase) stk sCap) ⋆ array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆ F) mL)
    (hFail : ∀ (errR vE vC vL : BitVec 64) vEs vAC mE, errR ≠ 0#64 →
      (errR = 2#64 ∨ errR = 4#64 ∨ errR = 6#64 ∨ isTaggedScalar errR = true ∨ LkLiveObjAt H errR) →
      lkHmapExt vE vAC extBase stk = none → LkVisOk H lps extBase vE vC vL vEs vAC →
      (LkTwoZoneExtInv rt H LkPersistMap.empty
         (AllocMap.insert (lkHmapExt vE vAC extBase) stk sCap) ⋆ array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis vE vC vL 0#64 ⋆ lkSlot24BufFoot vE vC vEs vAC ⋆ F) mE →
      Jbrk (cap, stk, top - (1 : BitVec 64), errR, ()) mE)
    (hJtag : ∀ xs m', wp Γ Q X (Expr.jump Jcont (Arg.var xs.1, Arg.var xs.2.1, Arg.var xs.2.2.1,
      Arg.var xs.2.2.2.1, ())) m' → Jtag xs m')
    (hJcont : ∀ xs m', wp Γ Q X (Expr.jump L (Arg.var xs.1, Arg.var xs.2.1, Arg.var xs.2.2.1,
      Arg.var xs.2.2.2.1, ())) m' → Jcont xs m')
    (ih : ∀ (st' : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List LkStkFrame) (ml' : Mem 64),
      ((if st'.2.2.2.1 ≠ 0#64 then 0 else 1 + lkStkMeasure st'.2.2.2.2) <
        1 + lkStkMeasure (fs' ++ [(cur, u, false)])) →
      LkLvlChkInv rt vis l H uE lps extBase F st' ml' →
      L (st'.1, st'.2.1, st'.2.2.1, st'.2.2.2.1, ()) ml') :
    wp Γ Q X (lvlChkTag123Expr rt pool vis l lpsP Jbrk L Jcont Jtag cap stk top cur hdr.toWord) mL
      := by
  dsimp only [lvlChkTag123Expr, lvlChkTagSplitExpr, lvlChkIterExpr, kTL, kFL, kL0L,
    kLetL, kLoadL, kCallL, kJnzTL, kJnzEL, kGrpB0L, kGrpEL, kSkipStoreL, kSkipLoadL,
    lk_level_check_with_vis_body, Blocks.get]
  obtain ⟨hTag32, _, _, _, hWantOth, hCsOk⟩ :=
    lkLvlChk_tag123_arith ht123
      ⟨fun h => let ⟨a, b, _⟩ := hT1 h; ⟨a, b⟩,
       fun h => let ⟨a, b, _⟩ := hT2 h; ⟨a, b⟩,
       fun h => let ⟨a, b, _⟩ := hT3 h; ⟨a, b⟩⟩
  rintro ⟨_J123, ⟨⟩⟩ ⟨hJ123, _⟩
  have hDo123 : _J123 () mL := by
    refine hJ123 () mL ?_; clear hJ123; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jwant, ⟨⟩⟩ ⟨hJwant, _⟩
      have hAfterWant : ∀ (wO : BitVec 32),
          wO = (if hdr.tag.setWidth 32 == 1#32 then 1#32 else 2#32) →
          _Jwant (wO, ()) mL := by
        intro wO hwO; refine hJwant (wO, ()) mL ?_; clear hJwant; sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jmin, ⟨⟩⟩ ⟨hJmin, _⟩
          have hAfterMin : ∀ (mSz : BitVec 64),
              mSz = (if hdr.tag.setWidth 32 == 1#32 then 24#64 else 32#64) →
              _Jmin (mSz, ()) mL := by
            intro mSz hmSz; refine hJmin (mSz, ()) mL ?_; clear hJmin
            rw [← hwO] at hWantOth; rw [← hmSz] at hCsOk
            sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
                refine lkVis_insert_step hVOk hstkExtN (fun h => by cases h)
                  (by fperm hmL) fun ok1 vE1 vC1 vL1 vEs1 vAC1 m1 hV1 hSE1 hm1 => ?_
                by_cases hok1 : ok1 = 0#64
                · subst hok1
                  have hJ :=
                    hFail 2#64 vE1 vC1 vL1 vEs1 vAC1 m1 (by decide) (Or.inl rfl) hSE1 hV1
                      (by fperm hm1)
                  clear hm1; sym => fsteps_nogrp; ftactic => exact hJ
                · sym => fsteps_nogrp; ftactic =>
                    rintro ⟨_Jgrow, ⟨⟩⟩ ⟨hJgrow, _⟩
                    have hPush : ∀ (capG stkG : BitVec 64) (sCapG : Nat) (wsG : List (BitVec 64))
                      (mG : Mem 64),
                        stkG ≠ 0#64 → 16 ≤ capG.toNat → capG.toNat ≤ 0x01000000 →
                        fs'.length + 3 ≤ capG.toNat → wsG.length = 2 * capG.toNat →
                        16 * capG.toNat ≤ sCapG → sCapG ≤ 2 ^ 64 →
                        lkStkWordsOk fs' wsG → lkHmapExt vE1 vAC1 extBase stkG = none →
                        (LkTwoZoneExtInv rt H LkPersistMap.empty
                           (AllocMap.insert (lkHmapExt vE1 vAC1 extBase) stkG sCapG) ⋆
                             array64 stkG wsG ⋆
                         region (stkG + BitVec.ofNat 64 (16 * capG.toNat)) (sCapG - 16 * capG.toNat)
                           ⋆
                         lkHmapHdrMem vis vE1 vC1 vL1 0#64 ⋆ lkSlot24BufFoot vE1 vC1 vEs1 vAC1 ⋆
                           F) mG →
                        _Jgrow (capG, stkG, 0#64, ()) mG := by
                      intro capG stkG sCapG wsG mG hskG hcPosG hcLeG hfitG hwlG hsLeG hsFitG hwsOkG
                        hseG hmG
                      refine hJgrow (capG, stkG, 0#64, ()) mG ?_; clear hJgrow
                      have ht1n : ((top - (1 : BitVec 64)) + (1 : BitVec 64)).toNat = fs'.length + 1
                        := by
                        rw [bv64_add_toNat (by rw [htopSub,
                          show ((1 : BitVec 64)).toNat = 1 from rfl]; omega),
                          htopSub]; rfl
                      rcases ht123 with ht1 | ht23
                      · obtain ⟨_, _, a, rfl⟩ := hT1 ht1
                        have hw1 : wO = 1#32 := by rw [hwO, ht1]; rfl
                        subst hw1
                        have hmF1 := array64_focus_pair_bv (t := top - (1 : BitVec 64)) (idx :=
                          fs'.length)
                          htopSub (by omega) (by omega) (by omega) (by fperm hmG : (array64 stkG wsG
                            ⋆ _) mG)
                        clear hmG; sym => fsteps_nogrp; ftactic =>
                          rename_i mG1 hmG1
                          let wsG1 := (wsG.set (2 * fs'.length) cur).set (2 * fs'.length + 1) 1#64
                          have hwl1 : wsG1.length = 2 * capG.toNat := by simp only [wsG1,
                            List.length_set, hwlG]
                          have hws1 := array64_unfocus_pair_bv (ws := wsG) (by fperm hmG1 :
                            (cell64 (stkG + ((top - (1 : BitVec 64)) <<< (1 : Nat)) * (8 : BitVec
                              64)) cur ⋆
                             cell64 (stkG + (((top - (1 : BitVec 64)) <<< (1 : Nat)) + (1 : BitVec
                               64)) * (8 : BitVec 64)) 1#64 ⋆
                             LkStkPairRest stkG wsG fs'.length _) mG1) htopSub (by omega) (by omega)
                               (by omega)
                          clear hmG1
                          have hinvG1 := lkTwoZoneExt_to_liveHeapInv (by fperm hws1 :
                            (LkTwoZoneExtInv rt H LkPersistMap.empty _ ⋆ _) mG1) hcs
                          obtain ⟨ap', Ra1, ha', hRa1⟩ :=
                            (liveLevel_comp_chs hinvG1 hcurLive).1 a rfl
                          rintro ⟨_Jwant2, ⟨⟩⟩ ⟨hJwant2, _⟩
                          have hJ2 : _Jwant2 ((top - (1 : BitVec 64)) + (1 : BitVec 64), ()) mG1 :=
                            by
                            refine hJwant2 _ mG1 ?_; clear hJwant2; sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                              refine ⟨ap', Ra1, by simpa using hRa1, ?_⟩
                              have hmF2 := array64_focus_pair_bv (ws := wsG1)
                                (t := (top - (1 : BitVec 64)) + (1 : BitVec 64)) (idx :=
                                  fs'.length + 1)
                                ht1n (by omega) (by omega) (by omega) (by fperm hws1 : (array64 stkG
                                  wsG1 ⋆ _) mG1)
                              clear hws1 hRa1; sym => fsteps_nogrp; ftactic =>
                                rename_i mG2 hmG2
                                have hws2 := array64_unfocus_pair_bv (ws := wsG1) (by fperm hmG2 :
                                  (cell64 (stkG + (((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<<
                                    (1 : Nat)) * (8 : BitVec 64)) ap' ⋆
                                   cell64 (stkG + ((((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<<
                                     (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) 0#64 ⋆
                                   LkStkPairRest stkG wsG1 (fs'.length + 1) _) mG2) ht1n (by omega)
                                     (by omega) (by omega)
                                obtain ⟨hLt, hInv⟩ :=
                                  lkLvlChk_push1_inv hskG hcPosG hcLeG hfitG hwlG hsLeG
                                  hsFitG htopSub hwsOkG hfs'Live hcurLive hcur1 ha' hDoneR hseG hV1
                                    (by fperm hws2)
                                have hJ := ih _ mG2 (by
                                  dsimp only
                                  rw [ite_eq_right (by intro h; exact h rfl)]
                                  exact hLt) hInv
                                clear hmG2 hws2 hJtag hJcont
                                sym => fsteps_nogrp; ftactic => exact hJ
                          clear hws1 hinvG1 hRa1 hJwant2 hJtag hJcont; sym => fsteps_nogrp
                      · have hw2 : wO = 2#32 := by
                          rw [hwO]; rcases ht23 with h | h <;> (rw [h]; rfl)
                        subst hw2
                        have ⟨a, b, huBin⟩ : ∃ a b, u = .max a b ∨ u = .imax a b := by
                          rcases ht23 with ht2 | ht3
                          · obtain ⟨_, _, a, b, rfl⟩ := hT2 ht2; exact ⟨a, b, Or.inl rfl⟩
                          · obtain ⟨_, _, a, b, rfl⟩ := hT3 ht3; exact ⟨a, b, Or.inr rfl⟩
                        have hmF1 := array64_focus_pair_bv (t := top - (1 : BitVec 64)) (idx :=
                          fs'.length)
                          htopSub (by omega) (by omega) (by omega) (by fperm hmG : (array64 stkG wsG
                            ⋆ _) mG)
                        clear hmG; sym => fsteps_nogrp; ftactic =>
                          rename_i mG1 hmG1
                          let wsG1 := (wsG.set (2 * fs'.length) cur).set (2 * fs'.length + 1) 1#64
                          have hwl1 : wsG1.length = 2 * capG.toNat := by simp only [wsG1,
                            List.length_set, hwlG]
                          have hws1 := array64_unfocus_pair_bv (ws := wsG) (by fperm hmG1 :
                            (cell64 (stkG + ((top - (1 : BitVec 64)) <<< (1 : Nat)) * (8 : BitVec
                              64)) cur ⋆
                             cell64 (stkG + (((top - (1 : BitVec 64)) <<< (1 : Nat)) + (1 : BitVec
                               64)) * (8 : BitVec 64)) 1#64 ⋆
                             LkStkPairRest stkG wsG fs'.length _) mG1) htopSub (by omega) (by omega)
                               (by omega)
                          clear hmG1
                          have hinvG1 := lkTwoZoneExt_to_liveHeapInv (by fperm hws1 :
                            (LkTwoZoneExtInv rt H LkPersistMap.empty _ ⋆ _) mG1) hcs
                          obtain ⟨ap', bp', Ra1, Rb1, ha', hb', hRa1, hRb1⟩ :=
                            (liveLevel_comp_chs hinvG1 hcurLive).2 a b huBin
                          rintro ⟨_Jwant2, ⟨⟩⟩ ⟨hJwant2, _⟩
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                            refine ⟨bp', Rb1, by
                              rw [show cur + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = cur +
                                16#64
                                by rw [BitVec.add_assoc]; rfl]; exact hRb1, ?_⟩
                            have hmF2 := array64_focus_pair_bv (ws := wsG1)
                              (t := (top - (1 : BitVec 64)) + (1 : BitVec 64)) (idx :=
                                fs'.length + 1)
                              ht1n (by omega) (by omega) (by omega) (by fperm hws1 : (array64 stkG
                                wsG1 ⋆ _) mG1)
                            clear hws1 hRa1 hRb1; sym => fsteps_nogrp; ftactic =>
                              rename_i mG2 hmG2
                              let wsG2 :=
                                (wsG1.set (2 * (fs'.length + 1)) bp').set (2 * (fs'.length + 1) + 1)
                                  0#64
                              have hwl2 : wsG2.length = 2 * capG.toNat := by simp only [wsG2,
                                List.length_set, hwl1]
                              have hws2 := array64_unfocus_pair_bv (ws := wsG1) (by fperm hmG2 :
                                (cell64 (stkG + (((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1
                                  : Nat)) * (8 : BitVec 64)) bp' ⋆
                                 cell64 (stkG + ((((top - (1 : BitVec 64)) + (1 : BitVec 64)) <<< (1
                                   : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) 0#64 ⋆
                                 LkStkPairRest stkG wsG1 (fs'.length + 1) _) mG2) ht1n (by omega)
                                   (by omega) (by omega)
                              clear hmG2
                              have hinvG2 := lkTwoZoneExt_to_liveHeapInv (by fperm hws2 :
                                (LkTwoZoneExtInv rt H LkPersistMap.empty _ ⋆ _) mG2) hcs
                              obtain ⟨ap'', _, Ra2, _, ha'', _, hRa2, _⟩ :=
                                (liveLevel_comp_chs hinvG2 hcurLive).2 a b huBin
                              have hJ2 : _Jwant2 (((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 :
                                BitVec 64), ()) mG2 := by
                                refine hJwant2 _ mG2 ?_; clear hJwant2
                                sym => fsteps_nogrp; ftactic =>
                                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                                  refine ⟨ap'', Ra2, by simpa using hRa2, ?_⟩
                                  have ht2n : (((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 :
                                    BitVec 64)).toNat = fs'.length + 2 := by
                                    rw [bv64_add_toNat (by rw [ht1n,
                                      show ((1 : BitVec 64)).toNat = 1 from rfl]; omega), ht1n]; rfl
                                  have hmF3 := array64_focus_pair_bv (ws := wsG2)
                                    (t :=
                                      ((top - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64))
                                    (idx := fs'.length + 2) ht2n (by omega) (by omega) (by omega)
                                    (by fperm hws2 : (array64 stkG wsG2 ⋆ _) mG2)
                                  clear hws2 hRa2; sym => fsteps_nogrp; ftactic =>
                                    rename_i mG3 hmG3
                                    have hws3 := array64_unfocus_pair_bv (ws :=
                                      wsG2) (by fperm hmG3 :
                                      (cell64 (stkG + ((((top - (1 : BitVec 64)) + (1 : BitVec 64))
                                        + (1 : BitVec 64)) <<< (1 : Nat)) * (8 : BitVec 64)) ap'' ⋆
                                       cell64 (stkG + (((((top - (1 : BitVec 64)) + (1 : BitVec 64))
                                         + (1 : BitVec 64)) <<< (1 : Nat)) + (1 : BitVec 64)) * (8 :
                                           BitVec 64)) 0#64 ⋆
                                       LkStkPairRest stkG wsG2 (fs'.length + 2) _) mG3) ht2n (by
                                         omega) (by omega) (by omega)
                                    obtain ⟨hLt, hInv⟩ :=
                                      lkLvlChk_push2_inv hskG hcPosG hcLeG hfitG hwlG hsLeG
                                      hsFitG htopSub hwsOkG hfs'Live huBin hcurLive hcur1 hb' ha''
                                        hDoneR hseG hV1 (by fperm hws3)
                                    have hJ := ih _ mG3 (by
                                      dsimp only
                                      rw [ite_eq_right (by intro h; exact h rfl)]
                                      exact hLt) hInv
                                    clear hmG3 hws3 hJtag hJcont
                                    sym => fsteps_nogrp; ftactic => exact hJ
                              clear hws2 hinvG2 hRa2 hJwant2 hJtag hJcont; sym => fsteps_nogrp
                    clear hJgrow
                    have hfs'Le : fs'.length ≤ cap.toNat := by
                      rw [List.length_append] at hfsLe; change fs'.length + 1 ≤ cap.toNat at hfsLe
                      omega
                    obtain ⟨hGA0, hGA1, hncapNat, hN1, hN2F, hN2T⟩ :=
                      lkLvlChk_grow_arith (by omega) hcapLe htopSub hfs'Le
                    by_cases hGrow : fs'.length + 3 ≤ cap.toNat
                    · have hNoGrow := hGA0 hGrow
                      have hJ := hPush cap stk sCap ws m1 hstk0 hcapPos hcapLe hGrow
                        hwsLen hsCapLe hsCapFit hwsOk' hSE1 (by fperm hm1)
                      clear hm1; sym => fsteps_nogrp; ftactic => exact hJ
                    · have hDoGrow := hGA1 hGrow
                      by_cases hNcapOk : 2 * cap.toNat ≤ 0x01000000
                      · have hN2 := hN2F hNcapOk; sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
                          refine array64_realloc_step hstk0 (by omega) (by rw [hncapNat]; omega) (by
                            rw [hncapNat]; omega)
                            hwsLen hsCapLe hsCapFit hSE1 (by fperm hm1) fun np mR hresR => ?_
                          rcases hresR with ⟨rfl, hmR⟩ | ⟨newCap, ws', hnp0, hncLe, hncFit, hnpSE,
                            hws'Len, htake, hmR⟩
                          · have hJ :=
                            hFail 2#64 vE1 vC1 vL1 vEs1 vAC1 mR (by decide) (Or.inl rfl) hSE1 hV1
                              (by fperm hmR)
                            clear hmR hm1; sym => fsteps_nogrp; ftactic => exact hJ
                          · have hJ :=
                              hPush (cap <<< (1 : Nat)) np newCap ws' mR hnp0
                                (by rw [hncapNat]; omega) (by rw [hncapNat]; omega)
                                (by rw [hncapNat]; omega) hws'Len hncLe hncFit
                                (lkStkWordsOk_of_take hwsOk' hwsLen
                                  (by rw [hws'Len, hncapNat]; omega) htake)
                                hnpSE (by fperm hmR)
                            clear hmR hm1; sym => fsteps_nogrp; ftactic => exact hJ
                      · have hN2 := hN2T hNcapOk
                        have hJ :=
                          hFail 2#64 vE1 vC1 vL1 vEs1 vAC1 m1 (by decide) (Or.inl rfl) hSE1 hV1
                            (by fperm hm1)
                        clear hm1; sym => fsteps_nogrp; ftactic => exact hJ
          clear hJmin
          rcases ht123 with ht1 | ht2 | ht3
          · have hT := hTag32; rw [ht1] at hT
            have hJ := hAfterMin 24#64 (by rw [ht1]; rfl)
            clear hTag32; sym => fsteps_nogrp; ftactic => exact hJ
          · have hT := hTag32; rw [ht2] at hT
            have hJ := hAfterMin 32#64 (by rw [ht2]; rfl)
            clear hTag32; sym => fsteps_nogrp; ftactic => exact hJ
          · have hT := hTag32; rw [ht3] at hT
            have hJ := hAfterMin 32#64 (by rw [ht3]; rfl)
            clear hTag32; sym => fsteps_nogrp; ftactic => exact hJ
      clear hJwant
      rcases ht123 with ht1 | ht2 | ht3
      · have hT := hTag32; rw [ht1] at hT
        have hJ := hAfterWant 1#32 (by rw [ht1]; rfl)
        clear hTag32; sym => fsteps_nogrp; ftactic => exact hJ
      · have hT := hTag32; rw [ht2] at hT
        have hJ := hAfterWant 2#32 (by rw [ht2]; rfl)
        clear hTag32; sym => fsteps_nogrp; ftactic => exact hJ
      · have hT := hTag32; rw [ht3] at hT
        have hJ := hAfterWant 2#32 (by rw [ht3]; rfl)
        clear hTag32; sym => fsteps_nogrp; ftactic => exact hJ
  clear hJ123
  rcases ht123 with h | h | h <;> (rw [h] at hTag32; sym => fsteps_nogrp)

private theorem lk_lvl_chk_tag4_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rt pool vis l lpsP cap stk top cur np : BitVec 64} {H : LkHeapMap} {nm : LkName}
    {lps : List LkName} {extBase : AllocMap} {F Rn Rd : Mem 64 → Prop}
    {sCap visAC : Nat} {ws : List (BitVec 64)} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {hdr : LeanObjHdr} {mL : Mem 64}
    {Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]}
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hNameEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec) (hTail : Γ.Has "lk_list_tail" lkListTailSpec)
    (hmpz : UnivTcCicRuntimeWpBase.LkHeapMpzBounded H) (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hwfH : LkHeapWf H) (hinvL : LkLiveHeapInv rt H mL) (hlps : LiveLpsIn H lpsP lps)
    (hcurLive : LiveLevelIn H cur (.param nm)) (hnmLive : LiveNameIn H np nm)
    (hnpObj : isTaggedScalar np = true ∨ LkLiveObjAt H np)
    (hRn : (cell64 (cur + 8#64) np ⋆ Rn) mL)
    (hRd : (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
      cell64 (cur + 8#64 + (hdr.other.setWidth 64 <<< 3)) (LkLevel.param nm).data ⋆ Rd) mL)
    (hstkExtN : lkHmapExt visE visAC extBase stk = none)
    (hVOk : LkVisOk H lps extBase visE visCap visLen visEs visAC)
    (hmL : (LkTwoZoneExtInv rt H LkPersistMap.empty
         (AllocMap.insert (lkHmapExt visE visAC extBase) stk sCap) ⋆ array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆ F) mL)
    (hFail : ∀ (errR vE vC vL : BitVec 64) vEs vAC mE, errR ≠ 0#64 →
      (errR = 2#64 ∨ errR = 4#64 ∨ errR = 6#64 ∨ isTaggedScalar errR = true ∨ LkLiveObjAt H errR) →
      lkHmapExt vE vAC extBase stk = none → LkVisOk H lps extBase vE vC vL vEs vAC →
      (LkTwoZoneExtInv rt H LkPersistMap.empty
         (AllocMap.insert (lkHmapExt vE vAC extBase) stk sCap) ⋆ array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis vE vC vL 0#64 ⋆ lkSlot24BufFoot vE vC vEs vAC ⋆ F) mE →
      Jbrk (cap, stk, top - (1 : BitVec 64), errR, ()) mE)
    (hContPop : ∀ (vE vC vL : BitVec 64) vEs vAC mC, LkLevelParamsIn lps (.param nm) →
      lkHmapExt vE vAC extBase stk = none → LkVisOk H lps extBase vE vC vL vEs vAC →
      (LkTwoZoneExtInv rt H LkPersistMap.empty
         (AllocMap.insert (lkHmapExt vE vAC extBase) stk sCap) ⋆ array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis vE vC vL 0#64 ⋆ lkSlot24BufFoot vE vC vEs vAC ⋆ F) mC →
      Jcont (cap, stk, top - (1 : BitVec 64), 0#64, ()) mC)
    (hJtag : ∀ xs m', wp Γ Q X (Expr.jump Jcont (Arg.var xs.1, Arg.var xs.2.1, Arg.var xs.2.2.1,
      Arg.var xs.2.2.2.1, ())) m' → Jtag xs m') :
    wp Γ Q X (lvlChkTag4Expr rt pool vis l lpsP Jbrk L Jcont Jtag cap stk top cur hdr.toWord) mL :=
      by
  dsimp only [lvlChkTag4Expr, lvlChkTagSplitExpr, lvlChkIterExpr, kTL, kFL, kL0L,
    kLetL, kLoadL, kCallL, kJnzTL, kJnzEL, kGrpB0L, kGrpEL, kSkipStoreL, kSkipLoadL,
    lk_level_check_with_vis_body, Blocks.get]
  have hBits := lkLevel_data_bits (.param nm)
  simp only [LkLevel.structHasMVar, LkLevel.structHasParam, Bool.false_eq_true, ↓reduceIte] at hBits
  apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
  refine ⟨hdr, (LkLevel.param nm).data, Rd, hRd, ?_⟩; clear hRd Rd
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine ⟨np, Rn, by simpa using hRn, ?_⟩; clear hRn Rn
    by_cases hnpBad : np = 0#64 ∨ np = 2#64 ∨ np = 4#64 ∨ np = 6#64
    · have hJ := hFail 6#64 visE visCap visLen visEs visAC mL (by decide)
        (Or.inr (Or.inr (Or.inl rfl))) hstkExtN hVOk hmL
      rcases hnpBad with rfl | rfl | rfl | rfl <;> (sym => fsteps_nogrp; ftactic => exact hJ)
    · have hnp0 : np ≠ 0#64 := fun h => hnpBad (Or.inl h)
      have hnp2 : np ≠ 2#64 := fun h => hnpBad (Or.inr (Or.inl h))
      have hnp4 : np ≠ 4#64 := fun h => hnpBad (Or.inr (Or.inr (Or.inl h)))
      have hnp6 : np ≠ 6#64 := fun h => hnpBad (Or.inr (Or.inr (Or.inr h)))
      have hlps0 : lpsP ≠ 0#64 := lkLvlChk_lps_ne_zero hlps
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_JifLps, ⟨⟩⟩ ⟨hJifLps, _⟩
        have hInsParam : nm ∈ lps → _JifLps (0#64, ()) mL := fun hnmIn => by
          refine hJifLps (0#64, ()) mL ?_; clear hJifLps
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
            refine lkVis_insert_step hVOk hstkExtN
              (fun _ => ⟨.param nm, hcurLive, hnmIn, by simp [LkLevel.structHasParam]⟩)
              (by fperm hmL) fun ok1 vE1 vC1 vL1 vEs1 vAC1 m1 hV1 hSE1 hm1 => ?_
            by_cases hok1 : ok1 = 0#64
            · subst hok1
              have hJ :=
                hFail 2#64 vE1 vC1 vL1 vEs1 vAC1 m1 (by decide) (Or.inl rfl) hSE1 hV1 (by fperm hm1)
              clear hm1; sym => fsteps_nogrp; ftactic => exact hJ
            · have hJ := hJtag (cap, stk, top - (1 : BitVec 64), 0#64, ()) m1
                (hContPop vE1 vC1 vL1 vEs1 vAC1 m1 hnmIn hSE1 hV1 (by fperm hm1))
              clear hJtag hm1; sym => fsteps_nogrp
        clear hJifLps; sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jfloyd, ⟨⟩⟩ ⟨hJfloyd, _⟩
          let FSt := BitVec 64 × BitVec 64 × BitVec 32 × List LkName × List LkName × List LkName
          refine wp_while_record_mem (ts := [i64, i64, i64, i32]) (α := FSt)
            (fun fst => (fst.1, fst.2.1, BitVec.ofNat 64 fst.2.2.2.2.2.length, fst.2.2.1, ()))
            (fun fst => fst.2.2.2.1.length)
            (fun fst mF => let (p, slow, found, ps, ss, seen) := fst
              mL = mF ∧ LiveLpsIn H p ps ∧ LiveLpsIn H slow ss ∧
              seen ++ ps = lps ∧ ss.length + seen.length / 2 = lps.length ∧
              (found ≠ 0#32 ↔ nm ∈ seen))
            (fun _Lf hLf => hLf (lpsP, lpsP, 0#32, lps, lps, []) mL
              ⟨rfl, hlps, hlps, rfl, by simp, by simp⟩)
            fun _Lf ⟨p, slow, found, ps, ss, seen⟩ mF
              ⟨rfl, hpLive, hsLive, hseenEq, hssLen, hfoundIff⟩ ihF => ?_
          dsimp only [Blocks.get]
          cases ps with
          | nil =>
            have hp1 : p = 1#64 := hpLive; subst hp1
            have hseenFull : seen = lps := by simpa using hseenEq
            subst hseenFull
            sym => fsteps_nogrp; ftactic =>
              refine hJfloyd _ mL ?_; clear hJfloyd
              by_cases hfd0 : found = 0#32
              · subst hfd0
                have hJ := hFail np visE visCap visLen visEs visAC mL hnp0
                  (Or.inr (Or.inr (Or.inr hnpObj))) hstkExtN hVOk hmL
                sym => fsteps; ftactic => exact hJ
              · have hJ := hInsParam (hfoundIff.mp hfd0)
                sym => fsteps; ftactic => exact hJ
          | cons hd tl =>
            obtain ⟨hp0, hpns, phdr, hp, tp, hhd, htl, hhp0, hpt1, hpo2, hpcs24,
              ⟨Rp0, hRp0⟩, ⟨Rp1, hRp1⟩, ⟨Rp2, hRp2⟩⟩ := liveLps_cons_props hinvL hcs hpLive
            have hpAnd := (isTaggedScalar_false_iff_and1_eq p).mp hpns
            obtain ⟨hPt32, hPo32, hPcsOk⟩ := lkLvlChk_hdr_exact_arith hpt1 hpo2 hpcs24 (by decide)
            have hPhCell : (cell64 p phdr.toWord ⋆ Rp0) mL := hRp0
            have hmLSave : True → _ ∧ _ ∧ _ ∧ _ := fun _ => ⟨hmL, hRp0, hRp1, hRp2⟩
            clear hmL hRp0 hRp1 hRp2
            sym => fsteps_nogrp; ftactic =>
              have ⟨hmL, hRp0, hRp1, hRp2⟩ := hmLSave trivial; clear hmLSave hPhCell
              apply wp_call_of_spec; apply hHead; dsimp only [vals, Arg.val]
              refine ⟨hp, Rp1, hRp1, ?_⟩; clear hRp1 Rp1
              sym => fsteps_nogrp; ftactic =>
                rintro ⟨_Jfd, ⟨⟩⟩ ⟨hJfd, _⟩
                have hStepFd : ∀ (found' : BitVec 32), (found' ≠ 0#32 ↔ nm ∈ seen ++ [hd]) →
                    _Jfd (found', ()) mL := by
                  intro found' hfd'; refine hJfd (found', ()) mL ?_; clear hJfd
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hTail; dsimp only [vals, Arg.val]
                    refine ⟨tp, Rp2, hRp2, ?_⟩; clear hRp2 Rp2
                    have hstepAdd : BitVec.ofNat 64 seen.length + 1#64 = BitVec.ofNat 64
                      (seen.length + 1) := by
                      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
                    have hlpsLen : seen.length + (tl.length + 1) = lps.length := by
                      have := congrArg List.length hseenEq; simp at this; omega
                    sym => fsteps_nogrp; ftactic =>
                      rintro ⟨_Jslow, ⟨⟩⟩ ⟨hJslow, _⟩
                      have hStepSlow : ∀ (slow' : BitVec 64) (ss' : List LkName),
                          LiveLpsIn H slow' ss' → ss'.length + (seen.length + 1) / 2 = lps.length →
                          _Jslow (slow', ()) mL := by
                        intro slow' ss' hss'Live hss'Len; refine hJslow (slow', ()) mL ?_
                        clear hJslow
                        have htpNe : tp ≠ slow' := fun hEq => by
                          subst hEq
                          have :=
                            congrArg List.length (liveLpsIn_func hwfH tp tl ss' htl hss'Live); omega
                        have hJ := ihF (tp, slow', found', tl, ss', seen ++ [hd]) mL (by simp)
                          ⟨rfl, htl, hss'Live, by simpa [List.append_assoc] using hseenEq,
                           by simpa using hss'Len, hfd'⟩
                        sym => fsteps_nogrp; ftactic =>
                          simpa [hstepAdd, List.length_append] using hJ
                      clear hJslow
                      by_cases hEven : (seen.length + 1) % 2 = 0
                      · have hAnd0 := (lkLvlChk_ofNat_and1 seen.length).mpr hEven
                        cases ss with
                        | nil => simp at hssLen; omega
                        | cons sh stl =>
                          obtain ⟨_, _, _, _, stp, _, hstl, _, _, _, _, _, _, ⟨Rs2, hRs2⟩⟩ :=
                            liveLps_cons_props hinvL hcs hsLive
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hTail; dsimp only [vals, Arg.val]
                            refine ⟨stp, Rs2, hRs2, ?_⟩; clear hRs2 Rs2
                            have hJ := hStepSlow stp stl hstl (by simp at hssLen; omega)
                            sym => fsteps_nogrp; ftactic => exact hJ
                      · have hAnd1 : (BitVec.ofNat 64 (seen.length + 1) &&& 1#64) ≠ 0#64 :=
                          fun h => hEven ((lkLvlChk_ofNat_and1 seen.length).mp h)
                        have hJ := hStepSlow slow ss hsLive (by omega)
                        sym => fsteps_nogrp; ftactic => exact hJ
                clear hJfd
                by_cases hfd0 : found = 0#32
                · subst hfd0; by_cases hhpEq : hp = np
                  · subst hhpEq
                    have hJ := hStepFd 1#32 (by simp [liveNameIn_func hwfH hhd hnmLive])
                    sym => fsteps_nogrp; ftactic => exact hJ
                  · sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hNameEq; dsimp only [vals, Arg.val]
                      refine ⟨LiveNatIn H, nm, hd, lkNatPairCompat_of_liveHeapInv hinvL hmpz,
                        lkNameMemAt_det_of_wf hwfH, liveNameIn_to_lkNameMemAt hinvL hnmLive,
                        liveNameIn_to_lkNameMemAt hinvL hhd, ?_⟩
                      by_cases hnmHd : nm = hd
                      · subst hnmHd; have hJ := hStepFd 1#32 (by simp)
                        sym => fsteps_nogrp; ftactic => exact hJ
                      · rw [beq_eq_false_iff_ne.mpr hnmHd]
                        have hJ := hStepFd 0#32 (by
                          simp only [not_true_eq_false, List.mem_append, List.mem_singleton,
                            false_iff, not_or]; exact ⟨fun h => (hfoundIff.mpr h) rfl, hnmHd⟩)
                        sym => fsteps_nogrp; ftactic => exact hJ
                · have hJ := hStepFd found (by
                    simp only [List.mem_append, List.mem_singleton]
                    exact ⟨fun h => Or.inl (hfoundIff.mp h), fun _ => hfd0⟩)
                  sym => fsteps_nogrp; ftactic => exact hJ

private theorem lk_lvl_chk_post_true_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {rt pool vis l lpsP cap stk top cur : BitVec 64} {H : LkHeapMap} {u : LkLevel}
    {lps : List LkName} {extBase : AllocMap} {F : Mem 64 → Prop}
    {sCap visAC : Nat} {ws : List (BitVec 64)} {visE visCap visLen : BitVec 64}
    {visEs : List (BitVec 64 × BitVec 64 × BitVec 64)} {mL : Mem 64}
    {Jbrk L Jcont : Cont [i64, i64, i64, i64]}
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o) (hwfH : LkHeapWf H)
    (hinvL : LkLiveHeapInv rt H mL) (hcurLive : LiveLevelIn H cur u) (hcur1 : cur ≠ 1#64)
    (hComp : (∃ a, u = .succ a) ∨ (∃ a b, u = .max a b) ∨ (∃ a b, u = .imax a b))
    (hstkExtN : lkHmapExt visE visAC extBase stk = none)
    (hVOk : LkVisOk H lps extBase visE visCap visLen visEs visAC)
    (hmL : (LkTwoZoneExtInv rt H LkPersistMap.empty
         (AllocMap.insert (lkHmapExt visE visAC extBase) stk sCap) ⋆ array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis visE visCap visLen 0#64 ⋆ lkSlot24BufFoot visE visCap visEs visAC ⋆ F) mL)
    (hFail : ∀ (errR vE vC vL : BitVec 64) vEs vAC mE, errR ≠ 0#64 →
      (errR = 2#64 ∨ errR = 4#64 ∨ errR = 6#64 ∨ isTaggedScalar errR = true ∨ LkLiveObjAt H errR) →
      lkHmapExt vE vAC extBase stk = none → LkVisOk H lps extBase vE vC vL vEs vAC →
      (LkTwoZoneExtInv rt H LkPersistMap.empty
         (AllocMap.insert (lkHmapExt vE vAC extBase) stk sCap) ⋆ array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis vE vC vL 0#64 ⋆ lkSlot24BufFoot vE vC vEs vAC ⋆ F) mE →
      Jbrk (cap, stk, top - (1 : BitVec 64), errR, ()) mE)
    (hContPop : ∀ (vE vC vL : BitVec 64) vEs vAC mC, LkLevelParamsIn lps u →
      lkHmapExt vE vAC extBase stk = none → LkVisOk H lps extBase vE vC vL vEs vAC →
      (LkTwoZoneExtInv rt H LkPersistMap.empty
         (AllocMap.insert (lkHmapExt vE vAC extBase) stk sCap) ⋆ array64 stk ws ⋆
       region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
       lkHmapHdrMem vis vE vC vL 0#64 ⋆ lkSlot24BufFoot vE vC vEs vAC ⋆ F) mC →
      Jcont (cap, stk, top - (1 : BitVec 64), 0#64, ()) mC) :
    wp Γ Q X (lvlChkPostTrueExpr rt pool vis l lpsP Jbrk L Jcont cap stk top cur) mL := by
  dsimp only [lvlChkPostTrueExpr, lvlChkIterExpr, kTL, kFL, kL0L,
    kLetL, kLoadL, kCallL, kJnzTL, kJnzEL, kGrpB0L, kGrpEL, kSkipStoreL, kSkipLoadL,
    lk_level_check_with_vis_body, Blocks.get]
  obtain ⟨hcurns, hdr, R0, Rd, a, ap, Ra, hmH, hRd, ha, hRa, hPostCases⟩ :=
    liveLevel_post_info hinvL hcs hcurLive hcur1 hComp
  have hBits := lkLevel_data_bits u; clear hComp hinvL
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by simp [hcurns])]; refine ⟨hdr, R0, hmH, ?_⟩; clear hmH R0 hcurns
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
    refine ⟨hdr, u.data, Rd, hRd, ?_⟩; clear hRd Rd
    by_cases hmv : u.structHasMVar = true
    · rw [ite_eq_left hmv] at hBits
      have hJ := hFail 4#64 visE visCap visLen visEs visAC mL (by decide)
        (Or.inr (Or.inl rfl)) hstkExtN hVOk hmL
      sym => fsteps_nogrp; ftactic => exact hJ
    · rw [ite_eq_right hmv] at hBits; sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ⟨ap, Ra, by simpa using hRa, ?_⟩; clear hRa Ra
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jch0, ⟨⟩⟩ ⟨hJch0, _⟩
          have hAfterCh0 : ∀ (expHp0 : BitVec 32), LkLevelParamsIn lps a →
              expHp0 = (if a.structHasParam then 1#32 else 0#32) →
              _Jch0 (0#64, expHp0, ()) mL := by
            intro expHp0 hParA hExp0; refine hJch0 (0#64, expHp0, ()) mL ?_; clear hJch0
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_Jch1, ⟨⟩⟩ ⟨hJch1, _⟩
              have hAfterCh1 : ∀ (expHp : BitVec 32), LkLevelParamsIn lps u →
                  expHp = (if u.structHasParam then 1#32 else 0#32) →
                  _Jch1 (0#64, expHp, ()) mL := by
                intro expHp hParU hExpU; refine hJch1 (0#64, expHp, ()) mL ?_; clear hJch1
                have hHpEq : ((u.data >>> (33 : Nat)) &&& 1#64).setWidth 32 = expHp := by
                  rw [hBits.2, hExpU]; cases u.structHasParam <;> rfl
                sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_Jbval, ⟨⟩⟩ ⟨hJbval, _⟩
                  have hInsBval : _Jbval (if u.structHasParam then 0x8000000000000002#64
                      else 0x8000000000000001#64, ()) mL := by
                    refine hJbval _ mL ?_; clear hJbval; sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
                      refine lkVis_insert_step hVOk hstkExtN (lkLvlChk_post_bval_sem hcurLive hParU)
                        (by fperm hmL) fun ok1 vE1 vC1 vL1 vEs1 vAC1 m1 hV1 hSE1 hm1 => ?_
                      by_cases hok1 : ok1 = 0#64
                      · subst hok1
                        have hJ :=
                          hFail 2#64 vE1 vC1 vL1 vEs1 vAC1 m1 (by decide) (Or.inl rfl) hSE1 hV1 (by
                            fperm hm1)
                        clear hm1; sym => fsteps_nogrp; ftactic => exact hJ
                      · have hJ := hContPop vE1 vC1 vL1 vEs1 vAC1 m1 hParU hSE1 hV1 (by fperm hm1)
                        clear hm1; sym => fsteps_nogrp; ftactic => exact hJ
                  clear hJbval
                  cases hup : u.structHasParam with
                  | true =>
                    rw [hup] at hExpU hInsBval; simp only [↓reduceIte] at hExpU hInsBval
                    subst hExpU; sym => fsteps_nogrp
                  | false =>
                    rw [hup] at hExpU hInsBval
                    simp only [Bool.false_eq_true, ↓reduceIte] at hExpU hInsBval
                    subst hExpU; sym => fsteps_nogrp
              clear hJch1; sym => fsteps_nogrp; ftactic =>
                rintro ⟨_J23, ⟨⟩⟩ ⟨hJ23, _⟩
                rcases hPostCases with ⟨ht1, rfl⟩ | ⟨ht23, b, bp, Rb, hu23, hb, hRb⟩
                · have ht1_32 : hdr.tag.setWidth 32 = 1#32 := by rw [ht1]; rfl
                  have hJ := hAfterCh1 expHp0 hParA hExp0
                  clear hJ23; sym => fsteps_nogrp; ftactic => exact hJ
                · have hDo23 : _J23 () mL := by
                    refine hJ23 () mL ?_; clear hJ23; sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                      refine ⟨bp, Rb, by
                        rw [show cur + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = cur + 16#64
                          by rw [BitVec.add_assoc]; rfl]; exact hRb, ?_⟩; clear hRb Rb
                      sym => fsteps_nogrp; ftactic =>
                        rintro ⟨_Jch1b, ⟨⟩⟩ ⟨hJch1b, _⟩
                        have hAfter1b := fun (expHp : BitVec 32) hParU hExpU =>
                          hJch1b (0#64, expHp, ()) mL (hAfterCh1 expHp hParU hExpU)
                        clear hJch1b
                        by_cases hbp1 : bp = 1#64
                        · subst hbp1; have hb0 := lkLvlChk_zero_of_one hb; subst hb0
                          obtain ⟨hpU, _, hExF⟩ := lkLvlChk_post_bin_ok hu23 hParA trivial hExp0
                          have hJ := hAfter1b expHp0 hpU (hExF rfl)
                          sym => fsteps_nogrp; ftactic => exact hJ
                        · sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
                            refine lkVis_getOr_step hVOk (by fperm hmL) fun v1 hv1Sem => ?_
                            by_cases hv1Blk : (v1 >>> (62 : Nat)) = 2#64
                            · have hv1Nz : v1 ≠ 0#64 := fun h => by rw [h] at hv1Blk; cases hv1Blk
                              obtain ⟨b', hb', hParB', hHpB⟩ := hv1Sem hv1Nz hv1Blk hv1Blk
                              have hbEq : b = b' := liveLevelIn_func' hwfH bp b b' hb hb'
                              subst hbEq
                              obtain ⟨hpU, hExT, hExF⟩ :=
                                lkLvlChk_post_bin_ok hu23 hParA hParB' hExp0
                              sym => fsteps_nogrp; ftactic =>
                                rintro ⟨_Jhp1, ⟨⟩⟩ ⟨hJhp1, _⟩
                                by_cases hBhp : (v1 &&& 3#64) = 2#64
                                · have hJ := hJhp1 (1#32,
                                  ()) mL (hAfter1b 1#32 hpU (hExT (hHpB.mp hBhp)))
                                  clear hJhp1; sym => fsteps_nogrp; ftactic => exact hJ
                                · have hJ := hJhp1 (expHp0, ()) mL
                                    (hAfter1b expHp0 hpU (hExF (Bool.eq_false_iff.mpr fun h => hBhp
                                      (hHpB.mpr h))))
                                  clear hJhp1; sym => fsteps_nogrp; ftactic => exact hJ
                            · have hJ := hFail 6#64 visE visCap visLen visEs visAC mL (by decide)
                                (Or.inr (Or.inr (Or.inl rfl))) hstkExtN hVOk hmL
                              sym => fsteps_nogrp; ftactic => exact hJ
                  clear hJ23
                  rcases ht23 with ht2 | ht3
                  · have ht2_32 : hdr.tag.setWidth 32 = 2#32 := by rw [ht2]; rfl
                    sym => fsteps_nogrp
                  · have ht3_32 : hdr.tag.setWidth 32 = 3#32 := by rw [ht3]; rfl
                    sym => fsteps_nogrp
          clear hJch0
          by_cases hap1 : ap = 1#64
          · subst hap1; have ha0 := lkLvlChk_zero_of_one ha; subst ha0
            have hJ := hAfterCh0 0#32 trivial rfl
            sym => fsteps_nogrp; ftactic => exact hJ
          · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
              refine lkVis_getOr_step hVOk (by fperm hmL) fun v0 hv0Sem => ?_
              by_cases hv0Blk : (v0 >>> (62 : Nat)) = 2#64
              · have hv0Nz : v0 ≠ 0#64 := fun h => by rw [h] at hv0Blk; cases hv0Blk
                obtain ⟨a', ha', hParA', hHpA⟩ := hv0Sem hv0Nz hv0Blk hv0Blk
                have haEq : a = a' := liveLevelIn_func' hwfH ap a a' ha ha'
                subst haEq; sym => fsteps_nogrp; ftactic =>
                  rintro ⟨_Jhp0, ⟨⟩⟩ ⟨hJhp0, _⟩
                  by_cases hAhp : (v0 &&& 3#64) = 2#64
                  · have hJ := hJhp0 (1#32, ()) mL (hAfterCh0 1#32 hParA' (by simp [hHpA.mp hAhp]))
                    clear hJhp0; sym => fsteps_nogrp; ftactic => exact hJ
                  · have haf := Bool.eq_false_iff.mpr fun h => hAhp (hHpA.mpr h)
                    have hJ := hJhp0 (0#32, ()) mL (hAfterCh0 0#32 hParA' (by simp [haf]))
                    clear hJhp0; sym => fsteps_nogrp; ftactic => exact hJ
              · have hJ := hFail 6#64 visE visCap visLen visEs visAC mL (by decide)
                  (Or.inr (Or.inr (Or.inl rfl))) hstkExtN hVOk hmL
                sym => fsteps_nogrp; ftactic => exact hJ

public section

/-- **General DAG Compiled FrameCalc WP for `lk_level_check_with_vis.body`
(`Env/Environment.lean:785`, `[P0-6]` WP #1):**
Covers arbitrary live level DAG `LiveLevelIn H l uE`, arbitrary finite `LiveLpsIn H lpsP lps`,
Floyd tortoise-and-hare `lparams` search, stack reallocation, `vis` rehash/OOM, and exact
zero-leak restoration of `LkTwoZoneExtInv rt H LkPersistMap.empty ext'`! -/
theorem lk_level_check_with_vis_live_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec) (hNameEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec) (hTail : Γ.Has "lk_list_tail" lkListTailSpec) :
    ∀ xs m Q X, lkLevelCheckWithVisLiveSpec xs m Q X →
      Func.wp Γ lk_level_check_with_vis.body xs m Q X := by
  dsimp [lk_level_check_with_vis]
  rintro ⟨rt, pool, vis, l, lpsP, ⟨⟩⟩ m Q X
    ⟨hrt0, hvis0, H, uE, lps, ext0, visE0, visCap0, visLen0, visTombs0, visEs0, visAC0, F,
      hmpz, hcs, huE, hlps, _hExtFr0, rfl, hVisEc0, hVisZ0, hVisNz0, hm0, hQ⟩
  unfold Func.wp lk_level_check_with_vis_body
  let extBase : AllocMap := if visE0 = 0#64 then ext0 else AllocMap.erase ext0 visE0
  have hExtBaseEq : ext0 = lkHmapExt visE0 visAC0 extBase := by
    funext q; unfold lkHmapExt; dsimp only [extBase]; by_cases hv0 : visE0 = 0#64
    · rw [ite_eq_left hv0, ite_eq_left hv0]
    · rw [ite_eq_right hv0, ite_eq_right hv0]; by_cases hq : q = visE0
      · subst hq; rw [AllocMap.insert_self]; exact (hVisNz0 hv0).1
      · rw [AllocMap.insert_ne _ hq, AllocMap.erase_ne _ hq]
  have hExtBaseNone0 : visE0 ≠ 0#64 → extBase visE0 = none := fun hv0 => by
    dsimp only [extBase]; rw [ite_eq_right hv0, AllocMap.erase_self]
  have hVOk0 : LkVisOk H lps extBase visE0 visCap0 visLen0 visEs0 visAC0 :=
    ⟨hExtBaseNone0, hVisEc0, hVisZ0, fun hne =>
      let ⟨_, a, b, c, d, e, f, g, h⟩ := hVisNz0 hne; ⟨a, b, c, d, e, f, g, h⟩⟩
  have hRet := fun undef vE vC vL vEs vAC m' hBN hW hu0 huNe hm' =>
    lkLvlChk_ret (ext0 := ext0) (visE0 := visE0) hQ (undef := undef) (visE' := vE) (visCap' := vC)
      (visLen' := vL) (visEs' := vEs) (visAC' := vAC) (m' := m') hBN hW hu0 huNe hm'
  rw [hExtBaseEq] at hm0
  by_cases hl1 : l = 1#64
  · subst hl1; have hu0 := lkLvlChk_zero_of_one huE; subst hu0
    have hq := hRet 0#64 visE0 visCap0 visLen0 visEs0 visAC0 m hExtBaseNone0
      ⟨hVisEc0, hVisZ0, fun hne => let ⟨_, a, b, _, _, c, d, _, _⟩ := hVisNz0 hne; ⟨a, b, c, d⟩⟩
      (fun _ => trivial) (fun h => absurd rfl h) hm0
    clear hQ hRet; sym => fsteps
  · have hwfH : LkHeapWf H := lkTwoZoneExt_heapWf (by fperm hm0 :
      (LkTwoZoneExtInv rt H LkPersistMap.empty (lkHmapExt visE0 visAC0 extBase) ⋆ _) m)
    have hinv0 : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv (by fperm hm0 :
      (LkTwoZoneExtInv rt H LkPersistMap.empty (lkHmapExt visE0 visAC0 extBase) ⋆ _) m) hcs
    obtain ⟨hl0, hlns, _⟩ := liveLevel_nonZero_props hinv0 hcs huE hl1
    have hand0 := (isTaggedScalar_false_iff_and1_eq l).mp hlns
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
      refine lkVis_getOr_step hVOk0 (by fperm hm0) fun c0 hc0Sem => ?_
      by_cases hc0z : c0 ≠ 0#64
      · by_cases hblk : (c0 >>> (62 : Nat)) = 2#64
        · obtain ⟨u', hu', hpar, _⟩ := hc0Sem hc0z hblk hblk
          have hq := hRet 0#64 visE0 visCap0 visLen0 visEs0 visAC0 m hExtBaseNone0
            ⟨hVisEc0, hVisZ0, fun hne => let ⟨_, a, b, _, _, c, d, _, _⟩ := hVisNz0 hne
            ⟨a, b, c, d⟩⟩
            (fun _ => by rwa [liveLevelIn_func' hwfH l uE u' huE hu']) (fun h => absurd rfl h) hm0
          clear hQ hRet; sym => fsteps
        · have hq := hRet 6#64 visE0 visCap0 visLen0 visEs0 visAC0 m hExtBaseNone0
            ⟨hVisEc0, hVisZ0, fun hne => let ⟨_, a, b, _, _, c, d, _, _⟩ := hVisNz0 hne
            ⟨a, b, c, d⟩⟩
            (fun h => by cases h) (fun _ => Or.inr (Or.inr (Or.inl rfl))) hm0
          clear hQ hRet; sym => fsteps
      · have hc0Eq : c0 = 0#64 := Decidable.of_not_not hc0z
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
          refine lkTwoZoneExt_malloc_buf (by fperm hm0 :
            (LkTwoZoneExtInv rt H LkPersistMap.empty (lkHmapExt visE0 visAC0 extBase) ⋆
              (lkHmapHdrMem vis visE0 visCap0 visLen0 0#64 ⋆
               lkSlot24BufFoot visE0 visCap0 visEs0 visAC0 ⋆ F)) m) fun sraw m1 hres => ?_
          rcases hres with ⟨rfl, hm1⟩ |
            ⟨sCap0, hsraw0, _, hs256, _, _, _, hsFit0, hsExtNone, _, hm1⟩
          · have hq := hRet 2#64 visE0 visCap0 visLen0 visEs0 visAC0 m1 hExtBaseNone0
              ⟨hVisEc0, hVisZ0, fun hne => let ⟨_, a, b, _, _, c, d, _, _⟩ := hVisNz0 hne
              ⟨a, b, c, d⟩⟩
              (fun h => by cases h) (fun _ => Or.inl rfl) (by fperm hm1)
            clear hQ hRet; sym => fsteps
          · obtain ⟨w0, w1, wsTail0, hwsTailLen, hm1Cell⟩ :=
              lkLvlChk_split_init_stk (by simpa using hs256) (by omega) (by fperm hm1 :
                (region sraw sCap0 ⋆ (LkTwoZoneExtInv rt H LkPersistMap.empty
                  (AllocMap.insert (lkHmapExt visE0 visAC0 extBase) sraw sCap0) ⋆
                  lkHmapHdrMem vis visE0 visCap0 visLen0 0#64 ⋆
                  lkSlot24BufFoot visE0 visCap0 visEs0 visAC0 ⋆ F)) m1)
            clear hm1
            sym => fsteps_nogrp; ftactic =>
              rename_i m2 hm2
              have hInitInv := lkLvlChk_init_inv hsraw0 hwsTailLen (by simpa using hs256)
                (by omega) huE hsExtNone hVOk0 (by fperm hm2)
              clear hQ _hExtFr0 hVisEc0 hVisZ0 hVisNz0 hm0 hExtBaseEq hExtBaseNone0 hVOk0
                hinv0 hl0 hlns hand0 hc0Sem hc0z hc0Eq hsraw0 hs256 hsFit0 hsExtNone
                hwsTailLen hm1Cell hm2
              rintro ⟨_Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩
              let St := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List LkStkFrame
              refine wp_while_record_mem (ts := [i64, i64, i64, i64]) (α := St)
                (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()))
                (fun st => if st.2.2.2.1 ≠ 0#64 then 0 else 1 + lkStkMeasure st.2.2.2.2)
                (LkLvlChkInv rt vis l H uE lps extBase F)
                (fun _L hL => hL (16#64, sraw, 1#64, 0#64, [(l, uE, false)]) m2 hInitInv)
                fun _L ⟨cap, stk, top, res, fs⟩ mL
                  ⟨sCap, ws, visE, visCap, visLen, visEs, visAC, hstk0, hcapPos, hcapLe, hwsLen,
                    hsCapLe, hsCapFit, htopEq, hfsLe, hwsOk, hfsLive, hDoneR, hResOk, hstkExtN,
                    hVOk, hmL⟩ ih => ?_
              clear hInitInv; dsimp only [Blocks.get]
              by_cases hExit : top = 0#64 ∨ res ≠ 0#64
              · have hExitJ := hJbrk (cap, stk, top, res, ()) mL (lkLvlChk_break_wp hFree hstk0
                  (by omega) hcapLe hwsLen hsCapLe hsCapFit hstkExtN hVOk
                  (lkLvlChk_exit_hr0 htopEq hDoneR hExit) hResOk hmL hRet)
                rcases hExit with rfl | hne
                · sym => fsteps_nogrp; ftactic => exact hExitJ
                · by_cases ht0 : top = 0#64
                  · subst ht0; sym => fsteps_nogrp; ftactic => exact hExitJ
                  · have htp : 0 < top.toNat :=
                    Nat.pos_of_ne_zero fun h => ht0 (BitVec.eq_of_toNat_eq h)
                    sym => fsteps_nogrp; ftactic => exact hExitJ
              · have htop0 : top ≠ 0#64 := fun h => hExit (Or.inl h)
                have hres0 : res = 0#64 := Decidable.of_not_not fun h => hExit (Or.inr h)
                subst hres0
                have hfsNe : fs ≠ [] := fun h =>
                  htop0 (BitVec.eq_of_toNat_eq (by rw [htopEq, h]; rfl))
                obtain ⟨fs', ⟨cur, u, post⟩, rfl⟩ := list_exists_snoc hfsNe
                have htopPos : 0 < top.toNat := by simp at htopEq; omega
                have htopSub : (top - (1 : BitVec 64)).toNat = fs'.length := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                    (by rw [show ((1 : BitVec 64)).toNat = 1 from rfl]; omega)),
                    show ((1 : BitVec 64)).toNat = 1 from rfl]; simp at htopEq ⊢; omega
                have hltTop : BitVec.ult 0#64 top = true := by
                  unfold BitVec.ult; exact decide_eq_true htopPos
                obtain ⟨hidxLt, hws0Eq, hws1Eq, hwsOk'⟩ := lkStkWordsOk_pop hwsOk
                have hpopLive := hfsLive (cur, u, post) (by simp)
                have hfs'Live : ∀ fr ∈ fs', LiveLevelIn H fr.1 fr.2.1 ∧
                    (fr.2.2 = true → fr.1 ≠ 1#64 ∧
                      ((∃ a, fr.2.1 = .succ a) ∨ (∃ a b, fr.2.1 = .max a b) ∨
                       (∃ a b, fr.2.1 = .imax a b))) :=
                         fun fr hfr => hfsLive fr (List.mem_append_left _ hfr)
                have hinvL : LkLiveHeapInv rt H mL := lkTwoZoneExt_to_liveHeapInv (by fperm hmL :
                  (LkTwoZoneExtInv rt H LkPersistMap.empty _ ⋆ _) mL) hcs
                have hmFocus := array64_focus_pair_bv (t := top - (1 : BitVec 64)) (idx :=
                  fs'.length)
                  htopSub (by simp at hfsLe; omega) (by omega) (by omega)
                  (by fperm hmL : (array64 stk ws ⋆ _) mL)
                rw [hws0Eq, hws1Eq] at hmFocus
                have hFail : ∀ (errR vE vC vL : BitVec 64) vEs vAC mE, errR ≠ 0#64 →
                    (errR = 2#64 ∨ errR = 4#64 ∨ errR = 6#64 ∨
                      isTaggedScalar errR = true ∨ LkLiveObjAt H errR) →
                    lkHmapExt vE vAC extBase stk = none → LkVisOk H lps extBase vE vC vL vEs vAC →
                    (LkTwoZoneExtInv rt H LkPersistMap.empty
                       (AllocMap.insert (lkHmapExt vE vAC extBase) stk sCap) ⋆ array64 stk ws ⋆
                     region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
                     lkHmapHdrMem vis vE vC vL 0#64 ⋆ lkSlot24BufFoot vE vC vEs vAC ⋆ F) mE →
                    _Jbrk (cap, stk, top - (1 : BitVec 64), errR, ()) mE :=
                  fun errR vE vC vL vEs vAC mE hne hok hse hvo hmE =>
                    hJbrk _ mE (lkLvlChk_break_wp (visE := vE) (visCap := vC) (visLen := vL)
                      (visEs := vEs) (visAC := vAC) hFree hstk0 (by omega) hcapLe hwsLen hsCapLe
                      hsCapFit hse hvo (fun h => absurd h hne) (fun _ => hok) hmE hRet)
                have hmLSave : True → _ := fun _ => hmL; clear hmL
                sym => fsteps_nogrp; ftactic =>
                  have hmL := hmLSave trivial; clear hmLSave hmFocus
                  rintro ⟨_Jcont, ⟨⟩⟩ ⟨hJcont, _⟩
                  have hContL := fun (vE vC vL : BitVec 64) vEs vAC mC hCurPar hse hvo hmC =>
                    ih (cap, stk, top - (1 : BitVec 64), 0#64, fs') mC
                      (by cases post <;> simp only [not_true_eq_false, ↓reduceIte,
                            lkStkMeasure_append, lkStkMeasure, Bool.false_eq_true] <;> omega)
                      ⟨sCap, ws, vE, vC, vL, vEs, vAC, hstk0, hcapPos, hcapLe, hwsLen, hsCapLe,
                       hsCapFit, htopSub, by simp at hfsLe; omega, hwsOk', hfs'Live,
                       fun _ => lkLvlChk_done_of_pop hwfH huE hpopLive.1 (hDoneR rfl) hCurPar,
                       fun h => absurd rfl h, hse, hvo, hmC⟩
                  have hContPop := fun (vE vC vL : BitVec 64) vEs vAC mC hCurPar hse hvo hmC =>
                    hJcont (cap, stk, top - (1 : BitVec 64), 0#64, ()) mC
                      (hContL vE vC vL vEs vAC mC hCurPar hse hvo hmC)
                  cases post with
                  | false =>
                    by_cases hcur1 : cur = 1#64
                    · subst hcur1; have huZero := lkLvlChk_zero_of_one hpopLive.1; subst huZero
                      have hJ := hContL visE visCap visLen visEs visAC mL trivial hstkExtN hVOk hmL
                      sym => fsteps_nogrp; ftactic => exact hJ
                    · obtain ⟨hcur0, hcurns, hdr, RH, hmH, hT1, hT2, hT3, hT4, hTags⟩ :=
                        liveLevel_nonZero_props hinvL hcs hpopLive.1 hcur1
                      have hcurAnd := (isTaggedScalar_false_iff_and1_eq cur).mp hcurns
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
                        refine lkVis_getOr_step hVOk (by fperm hmL) fun cv hcvSem => ?_
                        by_cases hcvz : cv ≠ 0#64
                        · by_cases hcvBlk : (cv >>> (62 : Nat)) = 2#64
                          · obtain ⟨u', hu', hpar', _⟩ := hcvSem hcvz hcvBlk hcvBlk
                            have hJ := hContL visE visCap visLen visEs visAC mL
                              (by rwa [liveLevelIn_func' hwfH cur u u' hpopLive.1 hu']) hstkExtN
                                hVOk hmL
                            sym => fsteps_nogrp; ftactic => exact hJ
                          · have hJ := hFail 6#64 visE visCap visLen visEs visAC mL (by decide)
                              (Or.inr (Or.inr (Or.inl rfl))) hstkExtN hVOk hmL
                            sym => fsteps_nogrp; ftactic => exact hJ
                        · have hcvEq : cv = 0#64 := Decidable.of_not_not hcvz
                          have hmHdrCell : (cell64 cur hdr.toWord ⋆ RH) mL := hmH
                          have hTags' : (hdr.tag = 1#8 ∨ hdr.tag = 2#8 ∨ hdr.tag = 3#8) ∨
                              hdr.tag = 4#8 ∨ hdr.tag = 5#8 := by
                            rcases hTags with h | h | h | h | h
                            · exact Or.inl (Or.inl h)
                            · exact Or.inl (Or.inr (Or.inl h))
                            · exact Or.inl (Or.inr (Or.inr h))
                            · exact Or.inr (Or.inl h)
                            · exact Or.inr (Or.inr h)
                          rcases hTags' with ht123 | ht4 | ht5
                          · obtain ⟨hTag32, hTagNe5, hTagNe4, _, _, _⟩ :=
                              lkLvlChk_tag123_arith ht123
                                ⟨fun h => let ⟨a, b, _⟩ := hT1 h; ⟨a, b⟩,
                                 fun h => let ⟨a, b, _⟩ := hT2 h; ⟨a, b⟩,
                                 fun h => let ⟨a, b, _⟩ := hT3 h; ⟨a, b⟩⟩
                            have hmLSave : True → _ ∧ _ := fun _ => ⟨hmL, hmH⟩; clear hmL hmH
                            sym => fsteps_nogrp; ftactic =>
                              have ⟨hmL, hmH⟩ := hmLSave trivial; clear hmLSave hmHdrCell
                              rintro ⟨_Jtag, ⟨⟩⟩ ⟨hJtag, _⟩
                              sym => fsteps_nogrp; ftactic =>
                                have hSub := lk_lvl_chk_tag123_wp (rt := rt) (pool := pool) (vis :=
                                  vis)
                                  (l := l) (lpsP := lpsP) (Jbrk := _Jbrk) (L := _L) (Jcont :=
                                    _Jcont)
                                  (Jtag := _Jtag) hRealloc hIns hGet hcs hstk0 hcapPos
                                  hcapLe hwsLen hsCapLe hsCapFit hfsLe htopSub hwsOk' hpopLive.1
                                  hcur1 hfs'Live (hDoneR rfl) hstkExtN hVOk ht123
                                  (fun h => let ⟨o, c, a, _, hu, _⟩ := hT1 h; ⟨o, c, a, hu⟩)
                                  (fun h => let ⟨o, c, a, b, _, _, hu, _⟩ := hT2 h
                                  ⟨o, c, a, b, hu⟩)
                                  (fun h => let ⟨o, c, a, b, _, _, hu, _⟩ := hT3 h
                                  ⟨o, c, a, b, hu⟩)
                                  hmL hFail hJtag hJcont fun st' ml' hlt hinv' =>
                                    ih st' ml' (by
                                      simp only [not_true_eq_false, ↓reduceIte]
                                      exact hlt) hinv'
                                dsimp only [lvlChkTag123Expr, lvlChkTagSplitExpr, lvlChkIterExpr,
                                  kTL, kFL, kL0L,
                                  kLetL, kLoadL, kCallL, kJnzTL, kJnzEL, kGrpB0L, kGrpEL,
                                    kSkipStoreL, kSkipLoadL,
                                  lk_level_check_with_vis_body, Blocks.get] at hSub
                                exact hSub
                          · obtain ⟨ho1, hcs24, nm, np, rfl, hnmLive, hnpObj, ⟨Rn, hRn⟩, ⟨Rd,
                            hRd⟩⟩ := hT4 ht4
                            obtain ⟨hTag32, hOth32, hCsOk⟩ :=
                              lkLvlChk_hdr_exact_arith ht4 ho1 hcs24 (by decide)
                            have hmLSave : True → _ ∧ _ ∧ _ ∧ _ := fun _ => ⟨hmL, hmH, hRn, hRd⟩
                            clear hmL hmH hRn hRd
                            sym => fsteps_nogrp; ftactic =>
                              have ⟨hmL, hmH, hRn, hRd⟩ := hmLSave trivial; clear hmLSave hmHdrCell
                              rintro ⟨_Jtag, ⟨⟩⟩ ⟨hJtag, _⟩
                              sym => fsteps_nogrp; ftactic =>
                                have hSub := lk_lvl_chk_tag4_wp (rt := rt) (pool := pool) (vis :=
                                  vis)
                                  (l := l) (lpsP := lpsP) (Jbrk := _Jbrk) (L := _L) (Jcont :=
                                    _Jcont)
                                  (Jtag := _Jtag) hIns hGet hData hNameEq hHead hTail
                                  hmpz hcs hwfH hinvL hlps hpopLive.1 hnmLive hnpObj
                                  hRn hRd hstkExtN hVOk hmL hFail hContPop hJtag
                                dsimp only [lvlChkTag4Expr, lvlChkTagSplitExpr, lvlChkIterExpr,
                                  kTL, kFL, kL0L,
                                  kLetL, kLoadL, kCallL, kJnzTL, kJnzEL, kGrpB0L, kGrpEL,
                                    kSkipStoreL, kSkipLoadL,
                                  lk_level_check_with_vis_body, Blocks.get] at hSub
                                exact hSub
                          · have hTag32 : (hdr.toWord >>> (56 : Nat)).setWidth 32 = 5#32 := by
                              rw [(leanObjHdr_toWord_fields hdr).1, ht5]; rfl
                            have hJ := hFail 4#64 visE visCap visLen visEs visAC mL (by decide)
                              (Or.inr (Or.inl rfl)) hstkExtN hVOk hmL
                            clear hmL hmH; sym => fsteps_nogrp; ftactic => exact hJ
                  | true =>
                    obtain ⟨hcur1, hComp⟩ := hpopLive.2 rfl
                    sym => fsteps_nogrp; ftactic =>
                      have hSub := lk_lvl_chk_post_true_wp (Q := Q) (X := X) (rt := rt)
                        (pool := pool) (vis := vis) (l := l) (lpsP := lpsP)
                        (Jbrk := _Jbrk) (L := _L) (Jcont := _Jcont)
                        hGetOr hIns hTag hGet hData hcs hwfH hinvL
                        hpopLive.1 hcur1 hComp hstkExtN hVOk hmL hFail hContPop
                      dsimp only [lvlChkPostTrueExpr, lvlChkIterExpr, kTL, kFL, kL0L,
                        kLetL, kLoadL, kCallL, kJnzTL, kJnzEL, kGrpB0L, kGrpEL, kSkipStoreL,
                          kSkipLoadL,
                        lk_level_check_with_vis_body, Blocks.get] at hSub
                      exact hSub

end

#assert_std3 lk_level_check_with_vis_live_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk2
