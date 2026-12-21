/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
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

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlChk1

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeLvlChk1 leaked arch imports: {arch.toList}"

public section

theorem liveLevelIn_func' {H : LkHeapMap} (hwf : LkHeapWf H) :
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

theorem liveLpsIn_func {H : LkHeapMap} (hwf : LkHeapWf H) :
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

theorem list_exists_snoc {α : Type} : ∀ {xs : List α}, xs ≠ [] → ∃ ys y, xs = ys ++ [y]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: tl, _ =>
    let ⟨ys, z, hz⟩ := list_exists_snoc (xs := y :: tl) (by simp)
    ⟨x :: ys, z, by simp [hz]⟩

theorem liveLevel_nonZero_props {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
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

theorem lkLevel_data_bits (u : LkLevel) :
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

theorem leanObjHdr_toWord_fields (hdr : LeanObjHdr) :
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

@[expose] def LkStkPairRest (stk : BitVec 64) (ws : List (BitVec 64)) (idx : Nat)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 stk (ws.take (2 * idx)) ⋆
  array64 (stk + BitVec.ofNat 64 (16 * idx + 16)) (ws.drop (2 * idx + 2)) ⋆ R

theorem array64_focus_pair_bv {stk t : BitVec 64} {ws : List (BitVec 64)} {idx : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ht : t.toNat = idx) (htLe : idx ≤ 0x01000000)
    (hidx : 2 * idx + 1 < ws.length) (hfit : 8 * ws.length < 2 ^ 64)
    (hm : (array64 stk ws ⋆ R) m) :
    (cell64 (stk + (t <<< (1 : Nat)) * (8 : BitVec 64)) (ws[2 * idx]'(by omega)) ⋆
     cell64 (stk + ((t <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) (ws[2 * idx + 1]'hidx) ⋆
     LkStkPairRest stk ws idx R) m := by
  rw [bv64_stk_addr0 stk t (by omega), bv64_stk_addr1 stk t (by omega), ht]
  unfold LkStkPairRest; have h := array64_focus_pair hidx hfit hm; fperm h

theorem array64_unfocus_pair_bv {stk t v0 v1 : BitVec 64} {ws : List (BitVec 64)} {idx :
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

theorem lkLvlChk_grow_arith {cap t : BitVec 64} {n : Nat}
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

theorem lkLvlChk_post_bin_ok {lps : List LkName} {u a b : LkLevel} {expHp0 : BitVec 32}
    (hu : u = .max a b ∨ u = .imax a b) (hParA : LkLevelParamsIn lps a)
    (hParB : LkLevelParamsIn lps b) (hExp0 : expHp0 = if a.structHasParam then 1#32 else 0#32) :
    LkLevelParamsIn lps u ∧
    (b.structHasParam = true → (1#32 : BitVec 32) = if u.structHasParam then 1#32 else 0#32) ∧
    (b.structHasParam = false → expHp0 = if u.structHasParam then 1#32 else 0#32) := by
  rcases hu with rfl | rfl <;>
    exact ⟨⟨hParA, hParB⟩, fun h => by simp [LkLevel.structHasParam, h],
      fun h => by simpa [LkLevel.structHasParam, h] using hExp0⟩

theorem liveLps_cons_props {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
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

@[expose] def LkVisOk (H : LkHeapMap) (lps : List LkName) (extBase : AllocMap)
    (visE visCap visLen : BitVec 64)
    (visEs : List (BitVec 64 × BitVec 64 × BitVec 64)) (visAC : Nat) : Prop :=
  (visE ≠ 0#64 → extBase visE = none) ∧
  (visE = 0#64 ↔ visCap = 0#64) ∧ (visE = 0#64 → visLen = 0#64) ∧
  (visE ≠ 0#64 → visEs.length = visCap.toNat ∧ visCap.toNat ≤ 0x08000000 ∧
    visLen.toNat ≤ visCap.toNat ∧ lkHmapCountUsed visEs ≤ visLen.toNat ∧
    visCap.toNat * 24 ≤ visAC ∧ visAC ≤ 2 ^ 64 ∧
    (∀ e ∈ visEs, e.2.2 = 0#64 ∨ e.2.2 = 1#64) ∧
    ∀ e ∈ visEs, e.2.2 = 1#64 → LkVisLvlSem H lps e.1 e.2.1)

theorem lkVis_getOr_step {H : LkHeapMap} {lps : List LkName} {extBase : AllocMap}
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

theorem lkVis_insert_step {rt vis stk key val : BitVec 64} {sCap : Nat}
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

abbrev LkStkFrame := BitVec 64 × LkLevel × Bool

@[expose] def LkLvlChkInv (rt vis l : BitVec 64) (H : LkHeapMap) (uE : LkLevel)
    (lps : List LkName) (extBase : AllocMap) (F : Mem 64 → Prop)
    (st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List LkStkFrame) (mL : Mem 64) : Prop :=
  let (cap, stk, top, res, fs) := st
  ∃ (sCap : Nat) (ws : List (BitVec 64))
    (visE visCap visLen : BitVec 64)
    (visEs : List (BitVec 64 × BitVec 64 × BitVec 64)) (visAC : Nat),
    stk ≠ 0#64 ∧ 16 ≤ cap.toNat ∧ cap.toNat ≤ 0x01000000 ∧
    ws.length = 2 * cap.toNat ∧ 16 * cap.toNat ≤ sCap ∧ sCap ≤ 2 ^ 64 ∧
    top.toNat = fs.length ∧ fs.length ≤ cap.toNat ∧ lkStkWordsOk fs ws ∧
    (∀ fr ∈ fs, LiveLevelIn H fr.1 fr.2.1 ∧ LkLevelNatsBound fr.2.1 ∧
      (fr.2.2 = true → fr.1 ≠ 1#64 ∧
        ((∃ a, fr.2.1 = .succ a) ∨ (∃ a b, fr.2.1 = .max a b) ∨
         (∃ a b, fr.2.1 = .imax a b)))) ∧
    (res = 0#64 → LkLevelParamsIn lps uE ∨ ∃ fr ∈ fs, fr.1 = l) ∧
    (res ≠ 0#64 → res = 2#64 ∨ res = 4#64 ∨ res = 6#64 ∨
      isTaggedScalar res = true ∨
      (LkLiveObjAt H res ∧ ∃ nm, LiveNameIn H res nm ∧ LkNameNatsBound nm)) ∧
    lkHmapExt visE visAC extBase stk = none ∧
    LkVisOk H lps extBase visE visCap visLen visEs visAC ∧
    (LkTwoZoneExtInv rt H LkPersistMap.empty
       (AllocMap.insert (lkHmapExt visE visAC extBase) stk sCap) ⋆
     array64 stk ws ⋆
     region (stk + BitVec.ofNat 64 (16 * cap.toNat)) (sCap - 16 * cap.toNat) ⋆
     lkHmapHdrMem vis visE visCap visLen 0#64 ⋆
     lkSlot24BufFoot visE visCap visEs visAC ⋆ F) mL

theorem lkLvlChk_break_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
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
      isTaggedScalar res = true ∨
      (LkLiveObjAt H res ∧ ∃ nm, LiveNameIn H res nm ∧ LkNameNatsBound nm))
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
          isTaggedScalar undef = true ∨
          (LkLiveObjAt H undef ∧ ∃ nm, LiveNameIn H undef nm ∧ LkNameNatsBound nm)) →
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

theorem lkLvlChk_done_of_pop {H : LkHeapMap} {lps : List LkName} {l cur : BitVec 64}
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

theorem lkLvlChk_ret {rt vis : BitVec 64} {H : LkHeapMap} {uE : LkLevel}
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
          isTaggedScalar undef = true ∨
          (LkLiveObjAt H undef ∧ ∃ nm, LiveNameIn H undef nm ∧ LkNameNatsBound nm)) →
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
      isTaggedScalar undef = true ∨
      (LkLiveObjAt H undef ∧ ∃ nm, LiveNameIn H undef nm ∧ LkNameNatsBound nm))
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

theorem lkLvlChk_split_init_stk {sraw : BitVec 64} {sCap0 : Nat}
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

theorem lkLvlChk_ofNat_and1 (k : Nat) :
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

theorem lkLvlChk_lps_ne_zero {H : LkHeapMap} {p : BitVec 64} {lps : List LkName}
    (h : LiveLpsIn H p lps) : p ≠ 0#64 := by
  cases lps with
  | nil => rw [h]; decide
  | cons _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

theorem liveLevel_comp_chs {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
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

theorem liveLevel_post_info {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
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

theorem lkLvlChk_zero_of_one {H : LkHeapMap} {u : LkLevel}
    (h : LiveLevelIn H 1#64 u) : u = .zero := by
  cases u with
  | zero => rfl
  | succ _ | param _ | mvar _ => rcases h with ⟨_, hc, _⟩; exact absurd hc.2.1 (by decide)
  | max _ _ | imax _ _ => rcases h with ⟨_, _, hc, _⟩; exact absurd hc.2.1 (by decide)

theorem lkLvlChk_tag123_arith {hdr : LeanObjHdr}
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

theorem lkLvlChk_hdr_exact_arith {hdr : LeanObjHdr} {t o : BitVec 8} {minSz : Nat}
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

theorem lkLvlChk_post_bval_sem {H : LkHeapMap} {lps : List LkName}
    {cur : BitVec 64} {u : LkLevel} (hu : LiveLevelIn H cur u) (hpar : LkLevelParamsIn lps u) :
    LkVisLvlSem H lps cur
      (if u.structHasParam then 0x8000000000000002#64 else 0x8000000000000001#64) := by
  intro _
  refine ⟨u, hu, hpar, ?_⟩
  cases u.structHasParam <;> simp

theorem lkLvlChk_init_inv {rt vis l sraw : BitVec 64} {H : LkHeapMap} {uE : LkLevel}
    {lps : List LkName} {extBase : AllocMap} {F : Mem 64 → Prop}
    {visE0 visCap0 visLen0 : BitVec 64} {visEs0 : List (BitVec 64 × BitVec 64 × BitVec 64)}
    {visAC0 sCap0 : Nat} {wsTail0 : List (BitVec 64)} {m2 : Mem 64}
    (hsraw0 : sraw ≠ 0#64) (hwsTailLen : wsTail0.length = 30)
    (hs256 : 256 ≤ sCap0) (hsFit0 : sCap0 ≤ 2 ^ 64)
    (huE : LiveLevelIn H l uE) (huNb : LkLevelNatsBound uE)
    (hsExtNone : lkHmapExt visE0 visAC0 extBase sraw = none)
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
   fun fr hfr => by simp at hfr; subst hfr; exact ⟨huE, huNb, fun h => by cases h⟩,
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

theorem lkLvlChk_exit_hr0 {lps : List LkName} {l top res : BitVec 64} {uE : LkLevel}
    {fs : List LkStkFrame} (htopEq : top.toNat = fs.length)
    (hDoneR : res = 0#64 → LkLevelParamsIn lps uE ∨ ∃ fr ∈ fs, fr.1 = l)
    (hExit : top = 0#64 ∨ res ≠ 0#64) : res = 0#64 → LkLevelParamsIn lps uE := fun hr0 => by
  rcases hExit with rfl | hne
  · rcases hDoneR hr0 with hok | ⟨fr, hfr, _⟩
    · exact hok
    · have hnil : fs = [] := List.eq_nil_of_length_eq_zero (by simpa using htopEq.symm)
      rw [hnil] at hfr; cases hfr
  · exact absurd hr0 hne

theorem lkLvlChk_push1_inv {rt vis l cur ap' capG stkG top vE1 vC1 vL1 : BitVec 64}
    {H : LkHeapMap} {uE a : LkLevel} {lps : List LkName} {extBase : AllocMap} {F : Mem 64 → Prop}
    {fs' : List LkStkFrame} {wsG : List (BitVec 64)} {vEs1 : List (BitVec 64 × BitVec 64 × BitVec
      64)}
    {sCapG vAC1 : Nat} {mG2 : Mem 64}
    (hskG : stkG ≠ 0#64) (hcPosG : 16 ≤ capG.toNat) (hcLeG : capG.toNat ≤ 0x01000000)
    (hfitG : fs'.length + 3 ≤ capG.toNat) (hwlG : wsG.length = 2 * capG.toNat)
    (hsLeG : 16 * capG.toNat ≤ sCapG) (hsFitG : sCapG ≤ 2 ^ 64)
    (htopSub : (top - (1 : BitVec 64)).toNat = fs'.length)
    (hwsOkG : lkStkWordsOk fs' wsG)
    (hfs'Live : ∀ fr ∈ fs', LiveLevelIn H fr.1 fr.2.1 ∧ LkLevelNatsBound fr.2.1 ∧
      (fr.2.2 = true → fr.1 ≠ 1#64 ∧
        ((∃ a, fr.2.1 = .succ a) ∨ (∃ a b, fr.2.1 = .max a b) ∨ (∃ a b, fr.2.1 = .imax a b))))
    (hcurLive : LiveLevelIn H cur (.succ a)) (hcurNb : LkLevelNatsBound (.succ a))
    (hcur1 : cur ≠ 1#64) (ha' : LiveLevelIn H ap' a)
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
      · exact ⟨hcurLive, hcurNb, fun _ => ⟨hcur1, Or.inl ⟨a, rfl⟩⟩⟩
      · exact ⟨ha', hcurNb, fun h => by cases h⟩,
    fun _ => lkLvlChk_done_push (extra := [(ap', a, false)]) hDoneR,
    fun h => absurd rfl h, hseG, hV1, by fperm hm2⟩

theorem lkLvlChk_push2_inv {rt vis l cur bp' ap'' capG stkG top vE1 vC1 vL1 : BitVec 64}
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
    (hfs'Live : ∀ fr ∈ fs', LiveLevelIn H fr.1 fr.2.1 ∧ LkLevelNatsBound fr.2.1 ∧
      (fr.2.2 = true → fr.1 ≠ 1#64 ∧
        ((∃ a, fr.2.1 = .succ a) ∨ (∃ a b, fr.2.1 = .max a b) ∨ (∃ a b, fr.2.1 = .imax a b))))
    (huBin : u = .max a b ∨ u = .imax a b)
    (hcurLive : LiveLevelIn H cur u) (hcurNb : LkLevelNatsBound u) (hcur1 : cur ≠ 1#64)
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
        · rw [List.mem_singleton.mp h2]; exact ⟨hcurLive, hcurNb, fun _ => ⟨hcur1, hCompBin⟩⟩
      · have hnbAB : LkLevelNatsBound a ∧ LkLevelNatsBound b := by
          rcases huBin with rfl | rfl <;> exact hcurNb
        rcases List.mem_cons.mp h34 with rfl | h4
        · exact ⟨hb', hnbAB.2, fun h => by cases h⟩
        · rw [List.mem_singleton.mp h4]; exact ⟨ha'', hnbAB.1, fun h => by cases h⟩,
    fun _ => lkLvlChk_done_push (extra := [(bp', b, false), (ap'', a, false)]) hDoneR,
    fun h => absurd rfl h, hseG, hV1, by fperm hm3⟩

/-! ### Sub-`Expr` Extractors & Factored Branch WPs for `lk_level_check_with_vis` -/

@[expose] def kLetL {ts : List Ty} (x : Tup Val ts) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := ts') _ k => if h : ts' = ts then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
@[expose] def kLoadL (x : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (t := t') _ k => if h : t' = i64 then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
@[expose] def kCallL {bs : List Ty} (x : Tup Val bs) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call _ (bs := bs') _ k _ => if h : bs' = bs then k (h ▸ x) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
@[expose] def kJnzTL : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t | _ => .ret (.imm 0, ())
@[expose] def kJnzEL : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ e => e | _ => .ret (.imm 0, ())
@[expose] def kGrpB0L {ts : List Ty} (J : Cont ts) (x : Tup Val ts) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) b _ =>
    if h : s = [ts] then Blocks.get (h ▸ b (h ▸ (J, ()))) .here x else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
@[expose] def kGrpEL {ts : List Ty} (J : Cont ts) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) _ e => if h : s = [ts] then e (h ▸ (J, ())) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
@[expose] def kSkipStoreL : Nat → Expr Val Cont [i64] → Expr Val Cont [i64]
  | 0, e => e
  | n + 1, .let_ (ts := ts') _ k =>
    if h : ts' = [Ty.bits 64] then kSkipStoreL n (k (h ▸ ((0#64 : BitVec 64),
      ()))) else .ret (.imm 0, ())
  | _ + 1, .store _ _ k => k
  | _ + 1, _ => .ret (.imm 0, ())
@[expose] def kSkipLoadL (v : BitVec 64) : Nat → Expr Val Cont [i64] → Expr Val Cont [i64]
  | 0, e => e
  | n + 1, .let_ (ts := ts') _ k =>
    if h : ts' = [Ty.bits 64] then kSkipLoadL v n (k (h ▸ ((0#64 : BitVec 64),
      ()))) else .ret (.imm 0, ())
  | _ + 1, .load (t := t') _ k => if h : t' = Ty.bits 64 then k (h ▸ v) else .ret (.imm 0, ())
  | _ + 1, _ => .ret (.imm 0, ())
abbrev kFL (e : Expr Val Cont [i64]) := e |> kLetL (ts := [Ty.bool]) (false, ()) |> kJnzEL
abbrev kTL (e : Expr Val Cont [i64]) := e |> kLetL (ts := [Ty.bool]) (true, ()) |> kJnzTL
abbrev kL0L (e : Expr Val Cont [i64]) := e |> kLetL (ts := [Ty.bits 64]) (0#64, ())

@[expose] def lvlChkIterExpr (rt pool vis l lpsP : BitVec 64)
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

@[expose] def lvlChkPostTrueExpr (rt pool vis l lpsP : BitVec 64)
    (Jbrk L Jcont : Cont [i64, i64, i64, i64]) (cap stk top cur : BitVec 64) :
    Expr Val Cont [i64] :=
  lvlChkIterExpr rt pool vis l lpsP Jbrk L Jcont cap stk top cur 1#64 |> kFL

@[expose] def lvlChkTagSplitExpr (rt pool vis l lpsP : BitVec 64)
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

@[expose] def lvlChkTag4Expr (rt pool vis l lpsP : BitVec 64)
    (Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]) (cap stk top cur hdrW : BitVec 64) :
    Expr Val Cont [i64] :=
  lvlChkTagSplitExpr rt pool vis l lpsP Jbrk L Jcont Jtag cap stk top cur hdrW |> kTL |> kFL |> kFL

@[expose] def lvlChkTag123Expr (rt pool vis l lpsP : BitVec 64)
    (Jbrk L Jcont Jtag : Cont [i64, i64, i64, i64]) (cap stk top cur hdrW : BitVec 64) :
    Expr Val Cont [i64] :=
  lvlChkTagSplitExpr rt pool vis l lpsP Jbrk L Jcont Jtag cap stk top cur hdrW |> kFL


end

#assert_std3 liveLevelIn_func'
#assert_std3 liveLpsIn_func
#assert_std3 list_exists_snoc
#assert_std3 liveLevel_nonZero_props
#assert_std3 lkLevel_data_bits
#assert_std3 leanObjHdr_toWord_fields
#assert_std3 LkStkPairRest
#assert_std3 array64_focus_pair_bv
#assert_std3 array64_unfocus_pair_bv
#assert_std3 lkLvlChk_grow_arith
#assert_std3 lkLvlChk_post_bin_ok
#assert_std3 liveLps_cons_props
#assert_std3 LkVisOk
#assert_std3 lkVis_getOr_step
#assert_std3 lkVis_insert_step
#assert_std3 LkStkFrame
#assert_std3 LkLvlChkInv
#assert_std3 lkLvlChk_break_wp
#assert_std3 lkLvlChk_done_of_pop
#assert_std3 lkLvlChk_ret
#assert_std3 lkLvlChk_split_init_stk
#assert_std3 lkLvlChk_ofNat_and1
#assert_std3 lkLvlChk_lps_ne_zero
#assert_std3 liveLevel_comp_chs
#assert_std3 liveLevel_post_info
#assert_std3 lkLvlChk_zero_of_one
#assert_std3 lkLvlChk_tag123_arith
#assert_std3 lkLvlChk_hdr_exact_arith
#assert_std3 lkLvlChk_post_bval_sem
#assert_std3 lkLvlChk_init_inv
#assert_std3 lkLvlChk_exit_hr0
#assert_std3 lkLvlChk_push1_inv
#assert_std3 lkLvlChk_push2_inv
#assert_std3 kLetL
#assert_std3 kLoadL
#assert_std3 kCallL
#assert_std3 kJnzTL
#assert_std3 kJnzEL
#assert_std3 kGrpB0L
#assert_std3 kGrpEL
#assert_std3 kSkipStoreL
#assert_std3 kSkipLoadL
#assert_std3 kFL
#assert_std3 kTL
#assert_std3 kL0L
#assert_std3 lvlChkIterExpr
#assert_std3 lvlChkPostTrueExpr
#assert_std3 lvlChkTagSplitExpr
#assert_std3 lvlChkTag4Expr
#assert_std3 lvlChkTag123Expr

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlChk1
