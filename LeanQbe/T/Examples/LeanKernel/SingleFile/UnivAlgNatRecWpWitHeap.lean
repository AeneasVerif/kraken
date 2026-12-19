/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Concrete `12`-Object Finite Heap Witness (`SingleFile/UnivAlgNatRecWpWitHeap`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) concrete finite `Mem 64` witness
constructed with `0` hypotheses via the verified `c0MultiHeapMod` allocator, inhabiting
`SfUnifiedTcInvAt` with:
- non-empty `sfAlgWitLkEnv1` (`cap = 1`, holding a real `.ctorInfo` entry for `"Quot.mk"`),
- concrete `"Quot.mk"` `LkName` object (`LiveNameIn H pNmQM sfAlgWitC0`),
- concrete `.const "Quot.mk" []` expression (`LiveExprIn H pExprC (.const sfAlgWitC0 [])`),
- concrete `LkRecursorVal` with non-empty `rules = [sfAlgWitRule0]` matching `"Quot.mk"`,
- exact `LkRcInv` across all `12` heap objects (zero cycles, exact refcounts).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpWitHeap

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgNatRecWpWitHeap leaked arch imports: {arch.toList}"

public section

/-! ## 1. Concrete Witness Kernel Values (`"Quot.mk"`, `.ctorInfo`, `rv.rules = [rule0]`) -/

@[expose] def sfAlgWitC0 : LkName := lkStrName2 "Quot" "mk"
@[expose] def sfAlgWitCv0 : LkConstantVal := ⟨sfAlgWitC0, [], .sort .zero⟩
@[expose] def sfAlgWitCtorVal0 : LkConstructorVal := ⟨sfAlgWitCv0, .anonymous, 0, 0, 0, false⟩
@[expose] def sfAlgWitCInfo0 : LkConstInfo := .ctorInfo sfAlgWitCtorVal0
@[expose] def sfAlgWitRule0 : LkRecursorRule := ⟨sfAlgWitC0, 0, .sort .zero⟩
@[expose] def sfAlgWitRv1 : LkRecursorVal :=
  ⟨sfAlgWitCv0, [], 0, 0, 0, 0, [sfAlgWitRule0], false, false⟩
@[expose] def sfAlgWitLkEnv1 : LkEnv :=
  { constants := [(sfAlgWitC0, sfAlgWitCInfo0)], quotInit := false, trustLevel := 0 }

end

/-! ## 2. Private Concrete Memory & `12`-Block MultiHeap Allocation Helpers -/

private def witNmQuot_w : LkName := .str .anonymous "Quot".toUTF8.toList
private def witEnvEntriesAddr_w : BitVec 64 := 0x10800#64

private theorem at_append_sep_w {P Q : Mem 64 → Prop} {bs1 bs2 : List UInt8}
    {p q : BitVec 64} {n1 n2 : Nat}
    (h1len : bs1.length = n1) (h2len : bs2.length = n2)
    (hle : n1 + n2 ≤ 2 ^ 64) (hq : p + BitVec.ofNat 64 n1 = q)
    (h1 : P (bs1.At p)) (h2 : Q (bs2.At q)) :
    (P ⋆ Q) ((bs1 ++ bs2).At p) := by
  have hlen : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
  rw [← hq, ← h1len] at h2
  rw [List.At_append bs1 bs2 p hlen]
  exact sep_iff.mpr ⟨bs1.At p, bs2.At (p + BitVec.ofNat 64 bs1.length), rfl,
    List.disjoint_At_append bs1 bs2 p hlen, h1, h2⟩

private theorem i32_pair_at_w (p : BitVec 64) (a b : BitVec 32) :
    (cell (t := i32) p a ⋆ cell (t := i32) (p + 4#64) b) ((bytesOf (t := i32) [a, b]).At p) := by
  have h := array_bytes (t := i32) p [a, b] (by simp [Ty.bytes, Ty.size])
  rw [array_cons, array_cons, array_nil, sep_emp] at h; exact h

private theorem array64_2_w (p a b : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b) ((bytes64 [a, b]).At p) := by
  have h := array64_bytes p [a, b] (by simp)
  rw [array64_cons, array64_cons, array64_nil, sep_emp] at h; exact h

private theorem array64_3_w (p a b c : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) ((bytes64 [a, b, c]).At p) := by
  have h := array64_bytes p [a, b, c] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ cell64 (p + 8#64 + 8#64) c)) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_4_w (p a b c d : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆ cell64 (p + 24#64) d)
      ((bytes64 [a, b, c, d]).At p) := by
  have h := array64_bytes p [a, b, c, d] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆
    (cell64 (p + 8#64 + 8#64) c ⋆ cell64 (p + 8#64 + 8#64 + 8#64) d))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_5_w (p a b c d e : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆
     cell64 (p + 24#64) d ⋆ cell64 (p + 32#64) e) ((bytes64 [a, b, c, d, e]).At p) := by
  have h := array64_bytes p [a, b, c, d, e] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
    sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ (cell64 (p + 8#64 + 8#64) c ⋆
    (cell64 (p + 8#64 + 8#64 + 8#64) d ⋆ cell64 (p + 8#64 + 8#64 + 8#64 + 8#64) e)))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem array64_6_w (p a b c d e f : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c ⋆
     cell64 (p + 24#64) d ⋆ cell64 (p + 32#64) e ⋆ cell64 (p + 40#64) f)
      ((bytes64 [a, b, c, d, e, f]).At p) := by
  have h := array64_bytes p [a, b, c, d, e, f] (by simp)
  rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_cons,
    array64_nil, sep_emp] at h
  change (cell64 p a ⋆ (cell64 (p + 8#64) b ⋆ (cell64 (p + 8#64 + 8#64) c ⋆
    (cell64 (p + 8#64 + 8#64 + 8#64) d ⋆ (cell64 (p + 8#64 + 8#64 + 8#64 + 8#64) e ⋆
     cell64 (p + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) f))))) _ at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
    show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl] at h; fperm h

private theorem region_replace_w {a : BitVec 64} {n : Nat} {P F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ F) m) (mNew : Mem 64) (hNew : P mNew) (hReg : region a n mNew) :
    ∃ m', (P ⋆ F) m' := by
  obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp hm
  rcases h1 with ⟨bs1, hlen1, rfl⟩; rcases hReg with ⟨bs2, hlen2, rfl⟩
  have hdisj : (bs2.At a) ∩ m2 = ∅ := by
    apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr; intro k hk
    have hki := Std.ExtHashMap.mem_inter_iff.mp hk
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs2 a k).mp hki.1
    exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd _)
      (Std.ExtHashMap.mem_inter_iff.mpr ⟨(mem_At_iff bs1 a _).mpr ⟨i, by omega, rfl⟩, hki.2⟩)
  exact ⟨bs2.At a ∪ m2, sep_iff.mpr ⟨bs2.At a, m2, rfl, hdisj, hNew, h2⟩⟩

private theorem region_to_mheapSlot_w (mh : BitVec 64) {m : Mem 64}
    (hm : region mh 1552 m) : mheapSlot mh m := by
  have h1 : region mh 1552 = (region mh 8 ⋆ region (mh + 8#64) 1544) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h2 : region (mh + 8#64) 1544 = (region (mh + 8#64) 8 ⋆ region (mh + 8#64 + 8#64) 1536) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h3 : region (mh + 16#64) 1536 =
      (region (mh + 16#64) 512 ⋆ region (mh + 16#64 + 512#64) 1024) :=
    (region_merge_eq (by decide) (by decide)).symm
  have h4 : region (mh + 528#64) 1024 =
      (region (mh + 528#64) 512 ⋆ region (mh + 528#64 + 512#64) 512) :=
    (region_merge_eq (by decide) (by decide)).symm
  have ha1 : mh + 8#64 + 8#64 = mh + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : mh + 16#64 + 512#64 = mh + 528#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : mh + 528#64 + 512#64 = mh + 1040#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, ha1, h3, ha2, h4, ha3] at hm
  rcases sep_iff.mp hm with ⟨m1, m2345, hu1, hd1, hm1, hm2345⟩
  rcases sep_iff.mp hm2345 with ⟨m2, m345, hu2, hd2, hm2, hm345⟩
  rcases sep_iff.mp hm345 with ⟨m3, m45, hu3, hd3, hm3, hm45⟩
  rcases sep_iff.mp hm45 with ⟨m4, m5, hu4, hd4, hm4, hm5⟩
  obtain ⟨nr, hnr⟩ := region_to_cell_bits (b := 8) hm1
  obtain ⟨act, hact⟩ := region_to_cell_bits (b := 8) hm2
  obtain ⟨hs, hhs, hmh⟩ := region_to_array64 64 (by decide) hm3
  obtain ⟨bs, hbs, hmb⟩ := region_to_array64 64 (by decide) hm4
  obtain ⟨es, hes, hme⟩ := region_to_array64 64 (by decide) hm5
  refine ⟨nr, act, hs, bs, es, hhs, hbs, hes, ?_⟩
  have hall : (cell64 mh nr ⋆ (cell64 (mh + 8#64) act ⋆
      (array64 (mh + 16#64) hs ⋆ (array64 (mh + 528#64) bs ⋆ array64 (mh + 1040#64) es)))) m :=
    sep_iff.mpr ⟨m1, m2345, hu1, hd1, hnr,
      sep_iff.mpr ⟨m2, m345, hu2, hd2, hact,
        sep_iff.mpr ⟨m3, m45, hu3, hd3, hmh,
          sep_iff.mpr ⟨m4, m5, hu4, hd4, hmb, hme⟩⟩⟩⟩
  fperm hall

private theorem mheap_run_step_w {fn : Fn} (hfn : fn ∈ c0MultiHeapMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hspec : c0MultiHeapEnv fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    ∃ r m', Q r m' := by
  haveI : ModuleNoStackAlloc c0MultiHeapMod := ⟨by decide⟩
  have hsig : fn.sig ∈ c0MultiHeapMod.sigs := by
    simp only [Module.sigs, List.mem_append]; exact Or.inl (List.mem_map.mpr ⟨fn, hfn, rfl⟩)
  obtain ⟨_, _, _, res, _, hne, hok⟩ :=
    envTerminates_of_moduleOk c0MultiHeapMod_moduleOk rfl fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False) ⟨hsig, hspec⟩
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim hok
  | ok r m' => exact ⟨r, m', hok⟩

private theorem mem_c0Mheap_w {f : Fn} (hf : f ∈ c0_mheap_fns) : f ∈ c0MultiHeapMod.fns := by
  rw [c0MultiHeapMod_fns]; exact List.mem_append_right _ hf

private theorem wit_add_and_alloc_w (regs : List RegionEntry) {live : AllocMap}
    {F : Mem 64 → Prop} {base sz : BitVec 64} {m : Mem 64}
    (hlen : regs.length < mheapMaxRegions)
    (hbaseFit : base.toNat + 33500 < 2 ^ 64) (hpad0 : initPad base = 0)
    (hdisjR : ∀ r ∈ regs,
      base.toNat + 33500 ≤ r.base.toNat ∨ r.base.toNat + r.cap ≤ base.toNat)
    (hszPos : 0 < sz.toNat) (hszLe : sz.toNat ≤ 80)
    (hm : (MultiHeapInv sfuWitRt regs live ⋆ region base 33500 ⋆ F) m) :
    ∃ (p : BitVec 64) (regs' : List RegionEntry) (m' : Mem 64),
      p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧ live p = none ∧
      (∀ r ∈ regs', (r.base = base ∧ r.cap = 33500) ∨
        ∃ r0 ∈ regs, r.base = r0.base ∧ r.cap = r0.cap) ∧
      regs'.length = regs.length + 1 ∧
      (MultiHeapInv sfuWitRt regs' (live.insert p (allocCap sz.toNat)) ⋆
       region p (allocCap sz.toNat) ⋆ F) m' := by
  have hSat := c0MultiHeapEnv_sat.right
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  let rNew : RegionEntry :=
    { h := base + BitVec.ofNat 64 (initPad base), base := base, cap := 33500
      live := AllocMap.empty }
  obtain ⟨⟨_, ⟨⟩⟩, m1, hm1⟩ := mheap_run_step_w (fn := c0_mheap_add_region)
    (mem_c0Mheap_w (by simp [c0_mheap_fns]))
    (has_c0_mheap_add_region hSat (sfuWitRt, base, 33500#64, ()) m
      (fun (ok1, ()) m1 => (MultiHeapInv sfuWitRt (regs ++ [rNew]) live ⋆ F) m1) _
      ⟨regs, live, F, by rw [hcap33500]; fperm hm, fun ok1 m1 hres => by
        rcases hres with ⟨_, hbad, _⟩ | ⟨_, _, _, _, _, _, hm1⟩
        · exfalso; rcases hbad with h1 | h2 | h3 | h4 | ⟨r, hr, hnd⟩
          · omega
          · exact absurd h2 (by decide)
          · rw [hcap33500] at h3; omega
          · rw [hcap33500, hpad0] at h4; unfold heapBytes pageStride at h4; omega
          · rw [hcap33500] at hnd; exact hnd (hdisjR r hr)
        · rw [hcap33500] at hm1; exact hm1⟩)
  obtain ⟨⟨p, ⟨⟩⟩, m2, hp0, hpAl, hpNone, regs', hgeom, hm2⟩ :=
    mheap_run_step_w (fn := c0_mheap_malloc) (mem_c0Mheap_w (by simp [c0_mheap_fns]))
      (has_c0_mheap_malloc hSat (sfuWitRt, sz, ()) m1
        (fun (p, ()) m2 => p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ live p = none ∧
          ∃ regs', SameRegionsGeom (regs ++ [rNew]) regs' ∧
            (MultiHeapInv sfuWitRt regs' (live.insert p (allocCap sz.toNat)) ⋆
             region p (allocCap sz.toNat) ⋆ F) m2) _
        ⟨regs ++ [rNew], live, F, hm1, fun p m2 hres => by
          rcases hres with ⟨_, hoom, _⟩ |
              ⟨regs', cap', hgeom, hp0, hpal, _, hcapAc, _, _, _, hnone, hm2⟩
          · exfalso
            have hrM : rNew ∈ regs ++ [rNew] := List.mem_append_right _ List.mem_cons_self
            exact not_mayOom_small_empty (by omega) (hoom rNew hrM)
          · subst hcapAc; exact ⟨hp0, hpal, hnone, regs', hgeom, hm2⟩⟩)
  have hpNs : isTaggedScalar p = false := by
    unfold isTaggedScalar; simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    change p.toNat % 2 = 0; omega
  have hlen' : regs'.length = regs.length + 1 := by
    have := hgeom.1; simp at this; omega
  have hmemR : ∀ r ∈ regs', (r.base = base ∧ r.cap = 33500) ∨
      ∃ r0 ∈ regs, r.base = r0.base ∧ r.cap = r0.cap := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi0 : i < (regs ++ [rNew]).length := by rw [← hgeom.1]; exact hi
    have hgi := hgeom.2 i hi0 hi
    have hmem0 := List.getElem_mem hi0
    rcases List.mem_append.mp hmem0 with hL | hR
    · exact Or.inr ⟨_, hL, hgi.2.1, hgi.2.2⟩
    · rw [List.mem_singleton] at hR
      exact Or.inl ⟨hgi.2.1.trans (by rw [hR]), hgi.2.2.trans (by rw [hR])⟩
  exact ⟨p, regs', m2, hp0, hpAl, hpNs, hpNone, hmemR, hlen', hm2⟩

private def witSepReg80_w : List (BitVec 64) → Mem 64 → Prop
  | [] => emp
  | p :: ps => region p 80 ⋆ witSepReg80_w ps

private def witInsLive80_w : List (BitVec 64) → AllocMap → AllocMap
  | [], live => live
  | p :: ps, live => witInsLive80_w ps (live.insert p 80)

private def witInsHeap_w : List (BitVec 64 × LkHeapObj) → LkHeapMap
  | [] => LkHeapMap.empty
  | (p, o) :: xs => (witInsHeap_w xs).insert p o

private def witSepObjs_w : List (BitVec 64 × LkHeapObj) → Mem 64 → Prop
  | [] => emp
  | (p, o) :: xs => o.atPtr p ⋆ witSepObjs_w xs

private theorem wit_alloc_n80_w (n : Nat) : ∀ (base : BitVec 64) (regs : List RegionEntry)
    (live : AllocMap) (F : Mem 64 → Prop) (m : Mem 64),
    regs.length + n ≤ mheapMaxRegions →
    base ≠ 0#64 → base.toNat % 16 = 0 → base.toNat + n * 0x10000 < 2 ^ 64 →
    (∀ r ∈ regs, r.base.toNat + r.cap ≤ base.toNat) →
    (MultiHeapInv sfuWitRt regs live ⋆ region base (n * 0x10000) ⋆ F) m →
    ∃ (ps : List (BitVec 64)) (regs' : List RegionEntry) (m' : Mem 64),
      ps.length = n ∧ ps.Nodup ∧ (∀ p ∈ ps, live p = none) ∧
      (∀ p ∈ ps, p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false) ∧
      (MultiHeapInv sfuWitRt regs' (witInsLive80_w ps live) ⋆ witSepReg80_w ps ⋆ F) m' := by
  induction n with
  | zero =>
    intro _ regs live F m _ _ _ _ _ hm
    refine ⟨[], regs, m, rfl, List.nodup_nil, (fun _ h => by cases h),
      (fun _ h => by cases h), ?_⟩
    simp only [witInsLive80_w, witSepReg80_w, Nat.zero_mul, region_zero] at hm ⊢
    exact hm
  | succ k ih =>
    intro base regs live F m hlen hb0 hbal hbfit hdisj hm
    have hsplit1 : (k + 1) * 0x10000 = 33500 + (32036 + k * 0x10000) := by omega
    rw [hsplit1, region_split (by omega), region_split (by omega)] at hm
    have hnextEq : base + BitVec.ofNat 64 33500 + BitVec.ofNat 64 32036 = base + 0x10000#64 := by
      rw [BitVec.add_assoc]; congr 1
    rw [hnextEq] at hm
    have hpad0 : initPad base = 0 := by
      unfold initPad; rw [ite_eq_right hb0, hbal]
    obtain ⟨p, regs1, m1, hp0, hpal, hpns, hpnone, hrm1, hrl1, hm1⟩ :=
      wit_add_and_alloc_w regs (base := base) (sz := 72#64)
        (F := region (base + BitVec.ofNat 64 33500) 32036 ⋆
          region (base + 0x10000#64) (k * 0x10000) ⋆ F)
        (by omega) (by omega) hpad0 (fun r hr => Or.inr (hdisj r hr))
        (by decide) (by decide) (by fperm hm)
    have hac72 : allocCap (72#64 : BitVec 64).toNat = 80 := by decide
    rw [hac72] at hm1
    have hbNextTo : (base + 0x10000#64).toNat = base.toNat + 0x10000 := by
      rw [BitVec.toNat_add, show (0x10000#64 : BitVec 64).toNat = 0x10000 by decide,
        Nat.mod_eq_of_lt (by omega)]
    have hbNext0 : base + 0x10000#64 ≠ 0#64 := fun h => by
      have htn := congrArg BitVec.toNat h
      rw [hbNextTo] at htn; change base.toNat + 0x10000 = 0 at htn; omega
    obtain ⟨ps, regs2, m2, hpsLen, hpsNd, hpsNone, hpsWf, hm2⟩ :=
      ih (base + 0x10000#64) regs1 (live.insert p 80)
        (region p 80 ⋆ region (base + BitVec.ofNat 64 33500) 32036 ⋆ F) m1
        (by omega) hbNext0 (by rw [hbNextTo]; omega) (by rw [hbNextTo]; omega)
        (fun r hr => by
          rcases hrm1 r hr with ⟨hb, hc⟩ | ⟨r0, hr0, hb, hc⟩
          · rw [hb, hc, hbNextTo]; omega
          · rw [hb, hc, hbNextTo]; have := hdisj r0 hr0; omega)
        (by fperm hm1)
    have hpNotMem : p ∉ ps := fun hmem => by
      have h := hpsNone p hmem; rw [AllocMap.insert_self] at h; cases h
    have hpsNone0 : ∀ q ∈ ps, live q = none := fun q hq => by
      have hne : q ≠ p := fun h => hpNotMem (h ▸ hq)
      have h := hpsNone q hq; rwa [AllocMap.insert_ne live hne] at h
    obtain ⟨mKeep, _, _, _, hKeep, _⟩ := sep_iff.mp (by
      dsimp only [witInsLive80_w, witSepReg80_w]; fperm hm2 :
      ((MultiHeapInv sfuWitRt regs2 (witInsLive80_w (p :: ps) live) ⋆
        witSepReg80_w (p :: ps) ⋆ F) ⋆ region (base + BitVec.ofNat 64 33500) 32036) m2)
    exact ⟨p :: ps, regs2, mKeep, by simp [hpsLen], List.nodup_cons.mpr ⟨hpNotMem, hpsNd⟩,
      fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ hpnone) (hpsNone0 q),
      fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ ⟨hp0, hpal, hpns⟩) (hpsWf q), hKeep⟩

private theorem wit_extract_12_blocks_w :
    ∃ (ps : List (BitVec 64)) (regs : List RegionEntry) (m : Mem 64),
      ps.length = 12 ∧ ps.Nodup ∧
      (∀ p ∈ ps, p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false) ∧
      (MultiHeapInv sfuWitRt regs (witInsLive80_w ps AllocMap.empty) ⋆
       witSepReg80_w ps ⋆ region (sfuWitRt + 1552#64) 528) m := by
  let slab0 : Mem 64 := (List.replicate 0xE0000 0).At 0#64
  have h0 : region 0#64 0xE0000 slab0 := ⟨List.replicate 0xE0000 0, List.length_replicate, rfl⟩
  rw [show (0xE0000 : Nat) = 0x10000 + (1552 + (528 + (63456 + 12 * 0x10000))) from rfl] at h0
  rw [region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide)] at h0
  have a1 : (0#64 : BitVec 64) + BitVec.ofNat 64 0x10000 = sfuWitRt := by decide
  have a2 : sfuWitRt + BitVec.ofNat 64 1552 + BitVec.ofNat 64 528 + BitVec.ofNat 64 63456 =
      0x20000#64 := by decide
  rw [a1, a2] at h0
  let Rsl : Mem 64 → Prop :=
    region 0#64 0x10000 ⋆ region (sfuWitRt + 1552#64 + 528#64) 63456
  have hmInit0 : (mheapSlot sfuWitRt ⋆ (region (sfuWitRt + 1552#64) 528 ⋆
      region 0x20000#64 (12 * 0x10000) ⋆ Rsl)) slab0 := by
    dsimp only [Rsl]; sep_frame h0; exact fun _ => region_to_mheapSlot_w sfuWitRt
  have hSat := c0MultiHeapEnv_sat.right
  obtain ⟨_, m1, hm1⟩ := mheap_run_step_w (fn := c0_mheap_init)
    (mem_c0Mheap_w (by simp [c0_mheap_fns]))
    (has_c0_mheap_init hSat (sfuWitRt, ()) slab0
      (fun () m1 => (MultiHeapInv sfuWitRt [] AllocMap.empty ⋆
        (region (sfuWitRt + 1552#64) 528 ⋆ region 0x20000#64 (12 * 0x10000) ⋆ Rsl)) m1) _
      ⟨_, hmInit0, fun _ h => h⟩)
  obtain ⟨ps, regs, m2, hlen, hnd, _, hwf, hm2⟩ :=
    wit_alloc_n80_w 12 0x20000#64 [] AllocMap.empty
      (region (sfuWitRt + 1552#64) 528 ⋆ Rsl) m1
      (by decide) (by decide) (by decide) (by decide) (fun _ h => by cases h) (by fperm hm1)
  obtain ⟨mKeep, _, _, _, hKeep, _⟩ := sep_iff.mp (by fperm hm2 :
    ((MultiHeapInv sfuWitRt regs (witInsLive80_w ps AllocMap.empty) ⋆
      witSepReg80_w ps ⋆ region (sfuWitRt + 1552#64) 528) ⋆ Rsl) m2)
  exact ⟨ps, regs, mKeep, hlen, hnd, hwf, hKeep⟩

private theorem witCtor80_mem_w (p : BitVec 64) (hdr : LeanObjHdr) (objs : List (BitVec 64))
    (sc : List UInt8) (hlen : 8 + objs.length * 8 + sc.length ≤ 80) :
    ∃ mObj, ({ hdr := hdr, cap := 80, pay := .ctor objs sc } : LkHeapObj).atPtr p mObj ∧
      region p 80 mObj := by
  let endOff := 8 + objs.length * 8 + sc.length
  let bs : List UInt8 := bytes64 (hdr.toWord :: objs) ++ sc ++ List.replicate (80 - endOff) 0
  have h1len : (bytes64 (hdr.toWord :: objs)).length = 8 + objs.length * 8 := by
    simp [bytes64_length]; omega
  have hbsLen : bs.length = 80 := by simp [bs, h1len, endOff]; omega
  refine ⟨bs.At p, ?_, ⟨bs, hbsLen, rfl⟩⟩
  have hArr := array64_bytes p (hdr.toWord :: objs) (by simp; omega)
  have hSc : bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc
      (sc.At (p + BitVec.ofNat 64 (8 + objs.length * 8))) := rfl
  have hSl : region (p + BitVec.ofNat 64 endOff) (80 - endOff)
      ((List.replicate (80 - endOff) 0).At (p + BitVec.ofNat 64 endOff)) :=
    ⟨List.replicate (80 - endOff) 0, List.length_replicate, rfl⟩
  have hAdd1 : p + BitVec.ofNat 64 (8 + objs.length * 8) + BitVec.ofNat 64 sc.length =
      p + BitVec.ofNat 64 endOff := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have s2 := at_append_sep_w (n1 := sc.length) (n2 := 80 - endOff) rfl List.length_replicate
    (by omega) hAdd1 hSc hSl
  have s1 := at_append_sep_w (n1 := 8 + objs.length * 8) (n2 := sc.length + (80 - endOff))
    h1len (by simp) (by omega) rfl hArr s2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [bs, endOff] at s1 ⊢
  change (cell64 p _ ⋆ _) _
  rw [array64_cons] at s1; simp only [List.append_assoc]; fperm s1

private theorem witStr80_mem_w (p : BitVec 64) (hdr : LeanObjHdr) (bs : List UInt8)
    (hlen : 32 + (bs.length + 1) ≤ 80) :
    let obj : LkHeapObj :=
      { hdr := hdr, cap := 80
        pay := .string (bs.length + 1) (bs.length + 1) bs.length (bs ++ [0]) }
    ∃ mObj, obj.atPtr p mObj ∧ region p 80 mObj := by
  let data := bs ++ [0]
  have hdLen : data.length = bs.length + 1 := by simp [data]
  let endOff := 32 + data.length
  let ws : List (BitVec 64) :=
    [hdr.toWord, BitVec.ofNat 64 (bs.length + 1), BitVec.ofNat 64 (bs.length + 1),
     BitVec.ofNat 64 bs.length]
  let allB : List UInt8 := bytes64 ws ++ data ++ List.replicate (80 - endOff) 0
  have hallLen : allB.length = 80 := by simp [allB, ws, bytes64_length, endOff, hdLen]; omega
  refine ⟨allB.At p, ?_, ⟨allB, hallLen, rfl⟩⟩
  have h1 := array64_4_w p hdr.toWord (BitVec.ofNat 64 (bs.length + 1))
    (BitVec.ofNat 64 (bs.length + 1)) (BitVec.ofNat 64 bs.length)
  have h2 : bytes (p + 32#64) data (data.At (p + 32#64)) := rfl
  have h3 : region (p + BitVec.ofNat 64 endOff) (80 - endOff)
      ((List.replicate (80 - endOff) 0).At (p + BitVec.ofNat 64 endOff)) :=
    ⟨List.replicate (80 - endOff) 0, List.length_replicate, rfl⟩
  have hAdd : p + 32#64 + BitVec.ofNat 64 data.length = p + BitVec.ofNat 64 endOff := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have s2 := at_append_sep_w (n1 := data.length) (n2 := 80 - endOff) rfl List.length_replicate
    (by omega) hAdd h2 h3
  have s1 := at_append_sep_w (n1 := 32) (n2 := data.length + (80 - endOff))
    (by simp [bytes64_length]) (by simp) (by omega) rfl h1 s2
  unfold LkHeapObj.atPtr LkObjPayload.atPtr; dsimp only [allB, ws, data, endOff] at s1 ⊢
  change (cell64 p _ ⋆ _) _; rw [← List.append_assoc] at s1; fperm s1

private theorem wit_replace_objs_w :
    ∀ (xs : List (BitVec 64 × LkHeapObj)) {F : Mem 64 → Prop} {m : Mem 64},
      (∀ po ∈ xs, ∃ mO, po.2.atPtr po.1 mO ∧ region po.1 80 mO) →
      (witSepReg80_w (xs.map Prod.fst) ⋆ F) m →
      ∃ m', (witSepObjs_w xs ⋆ F) m'
  | [], _, m, _, hm => ⟨m, hm⟩
  | (p, o) :: tl, F, m, hall, hm => by
    obtain ⟨mO, hOm, hOreg⟩ := hall (p, o) List.mem_cons_self
    obtain ⟨m1, hm1⟩ := region_replace_w (F := witSepReg80_w (tl.map Prod.fst) ⋆ F)
      (by simp only [List.map_cons, witSepReg80_w] at hm; fperm hm) mO hOm hOreg
    obtain ⟨m2, hm2⟩ := wit_replace_objs_w tl
      (fun po hpo => hall po (List.mem_cons_of_mem _ hpo)) (by fperm hm1)
    exact ⟨m2, by dsimp only [witSepObjs_w]; fperm hm2⟩

private theorem witInsLive80_iff_w : ∀ (ps : List (BitVec 64)) (live : AllocMap) (q : BitVec 64)
    (c : Nat), witInsLive80_w ps live q = some c ↔
      (q ∈ ps ∧ c = 80) ∨ (q ∉ ps ∧ live q = some c)
  | [], live, q, c => by simp [witInsLive80_w]
  | p :: ps, live, q, c => by
    rw [witInsLive80_w, witInsLive80_iff_w ps (live.insert p 80) q c]
    by_cases hqp : q = p
    · subst hqp; simp only [AllocMap.insert_self, Option.some.injEq, List.mem_cons, true_or,
        true_and, not_true_eq_false, false_and, or_false]
      exact ⟨fun h => h.elim (fun h1 => h1.2) (fun h2 => h2.2.symm),
        fun h => if hm : q ∈ ps then Or.inl ⟨hm, h⟩ else Or.inr ⟨hm, h.symm⟩⟩
    · simp only [AllocMap.insert_ne live hqp, List.mem_cons, hqp, false_or]

private theorem witInsHeap_iff_w : ∀ (xs : List (BitVec 64 × LkHeapObj)),
    (xs.map Prod.fst).Nodup →
    ∀ q o, witInsHeap_w xs q = some o ↔ (q, o) ∈ xs
  | [], _, q, o => by simp [witInsHeap_w, LkHeapMap.empty]
  | (p, op) :: tl, hnd, q, o => by
    obtain ⟨hpNot, hndTl⟩ := List.nodup_cons.mp hnd
    simp only [witInsHeap_w, LkHeapMap.insert, List.mem_cons, Prod.mk.injEq]
    by_cases hqp : q = p
    · subst hqp; simp only [↓reduceIte, Option.some.injEq, true_and]
      exact ⟨fun h => Or.inl h.symm, fun h => h.elim Eq.symm fun hmem =>
        absurd (List.mem_map.mpr ⟨(q, o), hmem, rfl⟩) hpNot⟩
    · simp only [hqp, ↓reduceIte, false_and, false_or]
      exact witInsHeap_iff_w tl hndTl q o

private theorem lkHeapObjsMem_of_sepObjs_w : ∀ (xs : List (BitVec 64 × LkHeapObj))
    (H : LkHeapMap) {F : Mem 64 → Prop} {m : Mem 64},
    (∀ po ∈ xs, H po.1 = some po.2) →
    (witSepObjs_w xs ⋆ F) m → (lkHeapObjsMem H (xs.map Prod.fst) ⋆ F) m
  | [], _, _, m, _, hm => hm
  | (p, o) :: tl, H, F, m, hall, hm => by
    have hp := hall (p, o) List.mem_cons_self
    simp only [List.map_cons, lkHeapObjsMem, hp]
    have h1 := lkHeapObjsMem_of_sepObjs_w tl H (F := o.atPtr p ⋆ F)
      (fun po hpo => hall po (List.mem_cons_of_mem _ hpo))
      (by dsimp only [witSepObjs_w] at hm; fperm hm)
    fperm h1

private def witEntries12_w (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : BitVec 64) :
    List (BitVec 64 × LkHeapObj) :=
  [ (p0, { hdr := { rc := 1#32, csSz := 0#16, other := 0#8, tag := 249#8 }, cap := 80
           pay := .string 5 5 4 ("Quot".toUTF8.toList ++ [0]) })
  , (p1, { hdr := { rc := 1#32, csSz := 80#16, other := 2#8, tag := 1#8 }, cap := 80
           pay := .ctor [1#64, p0] (scalarToBytes i64 witNmQuot_w.hash) })
  , (p2, { hdr := { rc := 1#32, csSz := 0#16, other := 0#8, tag := 249#8 }, cap := 80
           pay := .string 3 3 2 ("mk".toUTF8.toList ++ [0]) })
  , (p3, { hdr := { rc := 4#32, csSz := 80#16, other := 2#8, tag := 1#8 }, cap := 80
           pay := .ctor [p1, p2] (scalarToBytes i64 sfAlgWitC0.hash) })
  , (p4, { hdr := { rc := 2#32, csSz := 80#16, other := 1#8, tag := 3#8 }, cap := 80
           pay := .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data) })
  , (p5, { hdr := { rc := 1#32, csSz := 80#16, other := 2#8, tag := 4#8 }, cap := 80
           pay := .ctor [p3, 1#64] (scalarToBytes i64 (LkExpr.const sfAlgWitC0 []).data) })
  , (p6, { hdr := { rc := 2#32, csSz := 80#16, other := 3#8, tag := 0#8 }, cap := 80
           pay := .ctor [p3, 1#64, p4] [] })
  , (p7, { hdr := { rc := 1#32, csSz := 80#16, other := 5#8, tag := 0#8 }, cap := 80
           pay := .ctor [p6, 1#64, 1#64, 1#64, 1#64] [0] })
  , (p8, { hdr := { rc := 1#32, csSz := 80#16, other := 1#8, tag := 6#8 }, cap := 80
           pay := .ctor [p7] [] })
  , (p9, { hdr := { rc := 1#32, csSz := 80#16, other := 3#8, tag := 0#8 }, cap := 80
           pay := .ctor [p3, 1#64, p4] [] })
  , (p10, { hdr := { rc := 1#32, csSz := 80#16, other := 2#8, tag := 1#8 }, cap := 80
            pay := .ctor [p9, 1#64] [] })
  , (p11, { hdr := { rc := 1#32, csSz := 80#16, other := 7#8, tag := 0#8 }, cap := 80
            pay := .ctor [p6, 1#64, 1#64, 1#64, 1#64, 1#64, p10] [0, 0] }) ]

private theorem witTail528_mem_w (H : LkHeapMap) (p3 p8 : BitVec 64)
    (hNm : LiveNameIn H p3 sfAlgWitC0) (hCi : LiveCInfoIn H p8 sfAlgWitCInfo0) :
    let rm12 : LkRtMeta :=
      { delStack := 0#64, delLen := 0, delCap := 0
        liveObjs := 12, liveMpzLimbs := 0, oomDrops := 0 }
    let R_env : BitVec 64 → Nat := rcAdd1 (rcUnit p3) p8
    ∃ mT,
      (lkRtMetaMem sfuWitRt rm12 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
       sfuWitEmptyCaches.mem sfuWitSt ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
         0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
       lkEnvLiveMemVerCov H R_env sfuWitEnvP 0#64 sfAlgWitLkEnv1 ⋆
       lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64) mT ∧
      (∃ Rc, (cell64 (sfuWitEnvP + 8#64) 1#64 ⋆ Rc) mT) ∧
      region (sfuWitRt + 1552#64) 528 mT := by
  let rm12 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0
      liveObjs := 12, liveMpzLimbs := 0, oomDrops := 0 }
  let R_env : BitVec 64 → Nat := rcAdd1 (rcUnit p3) p8
  let metaBytes12 : List UInt8 := bytes64 [0#64, 0#64, 0#64, 12#64, 0#64, 0#64]
  let envBytes1 : List UInt8 :=
    bytes64 [witEnvEntriesAddr_w, 1#64, 1#64, 0#64] ++ bytesOf (t := i32) [0#32, 0#32] ++
    bytes64 [0#64, 0#64, 0#64]
  let entBytes : List UInt8 := bytes64 [p3, sfAlgWitC0.hash, p8, 1#64]
  let tailBytes : List UInt8 :=
    metaBytes12 ++ sfuWitStBytes ++ sfuWitTcBytes sfuWitHooks ++ envBytes1 ++
    sfuWitHooksBytes ++ entBytes
  have hMeta12 : lkRtMetaMem sfuWitRt rm12 (metaBytes12.At (sfuWitRt + 1552#64)) := by
    unfold lkRtMetaMem; dsimp only [rm12, metaBytes12]
    have h := array64_6_w (sfuWitRt + 1552#64) 0#64 0#64 0#64 12#64 0#64 0#64
    have e1 : sfuWitRt + 1552#64 + 8#64 = sfuWitRt + 1560#64 := by decide
    have e2 : sfuWitRt + 1552#64 + 16#64 = sfuWitRt + 1568#64 := by decide
    have e3 : sfuWitRt + 1552#64 + 24#64 = sfuWitRt + 1576#64 := by decide
    have e4 : sfuWitRt + 1552#64 + 32#64 = sfuWitRt + 1584#64 := by decide
    have e5 : sfuWitRt + 1552#64 + 40#64 = sfuWitRt + 1592#64 := by decide
    rw [e1, e2, e3, e4, e5] at h; fperm h
  have hSt : (cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
      cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
      sfuWitEmptyCaches.mem sfuWitSt ⋆
      cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64)) (sfuWitStBytes.At sfuWitSt) := by
    have h0 := array64_3_w sfuWitSt sfuWitRt 0#64 sfuWitEnvP
    have hReg : region (sfuWitSt + 24#64) 16 ((bytes64 [0#64, 0#64]).At (sfuWitSt + 24#64)) :=
      array64_to_region (by decide) (array64_bytes (sfuWitSt + 24#64) [0#64, 0#64] (by decide))
    have mkMap : ∀ p : BitVec 64, sfuWitEmptyMap.mem p ((bytes64 [0#64, 0#64, 0#64]).At p) :=
      fun p => by
        unfold SfMapState.mem sfuWitEmptyMap lkExprMapHdrMem lkExprMapBufFoot
        simp only [↓reduceIte, sep_emp]; exact array64_3_w p 0#64 0#64 0#64
    have mkPset : ∀ p : BitVec 64, sfuWitEmptyPset.mem p ((bytes64 [0#64, 0#64, 0#64]).At p) :=
      fun p => by
        unfold SfPsetState.mem sfuWitEmptyPset lkExprPsetHdrMem lkExprPsetBufFoot
        simp only [↓reduceIte, sep_emp]; exact array64_3_w p 0#64 0#64 0#64
    have hVer : cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64)
        ((bytes64 [lkTcEnvVerTag sfuWitEnvP 0#64]).At (sfuWitSt + 208#64)) := by
      have h := array64_bytes (sfuWitSt + 208#64) [lkTcEnvVerTag sfuWitEnvP 0#64] (by decide)
      rw [array64_cons, array64_nil, sep_emp] at h; exact h
    have r8 := at_append_sep_w (n1 := 24) (n2 := 8) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkPset (sfuWitSt + 184#64)) hVer
    have r7 := at_append_sep_w (n1 := 24) (n2 := 32) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkPset (sfuWitSt + 160#64)) r8
    have r6 := at_append_sep_w (n1 := 24) (n2 := 56) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 136#64)) r7
    have r5 := at_append_sep_w (n1 := 24) (n2 := 80) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 112#64)) r6
    have r4 := at_append_sep_w (n1 := 24) (n2 := 104) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 88#64)) r5
    have r3 := at_append_sep_w (n1 := 24) (n2 := 128) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 64#64)) r4
    have r2 := at_append_sep_w (n1 := 24) (n2 := 152) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) (mkMap (sfuWitSt + 40#64)) r3
    have r1 := at_append_sep_w (n1 := 16) (n2 := 176) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) hReg r2
    have r0 := at_append_sep_w (n1 := 24) (n2 := 192) (by simp [bytes64_length])
      (by simp [bytes64_length]) (by decide) (by decide) h0 r1
    unfold SfTcCaches.mem sfuWitEmptyCaches; dsimp only [sfuWitStBytes]
    simp only [List.append_assoc]; fperm r0
  have hTc : lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
      0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ((sfuWitTcBytes sfuWitHooks).At sfuWitTc) := by
    have h1 := array64_4_w sfuWitTc sfuWitSt 1#64 0#64 0#64
    have h2 := i32_pair_at_w (sfuWitTc + 32#64) 0#32 0#32
    have h3 := array64_4_w (sfuWitTc + 40#64) 1#64 0#64 100#64 100#64
    have h4 := i32_pair_at_w (sfuWitTc + 72#64) 0#32 0#32
    have h5 := array64_5_w (sfuWitTc + 80#64) 0#64 0#64 0#64 sfuWitHooks 1024#64
    have s4 := at_append_sep_w (n1 := 8) (n2 := 40)
      (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length])
      (by decide) (by decide) h4 h5
    have s3 := at_append_sep_w (n1 := 32) (n2 := 48) (by simp [bytes64_length])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h3 s4
    have s2 := at_append_sep_w (n1 := 8) (n2 := 80)
      (by simp [bytesOf_length, Ty.bytes, Ty.size])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h2 s3
    have s1 := at_append_sep_w (n1 := 32) (n2 := 88) (by simp [bytes64_length])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h1 s2
    unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem; dsimp only [sfuWitTcBytes]
    have e1 : sfuWitTc + 8#64 + 8#64 = sfuWitTc + 16#64 := by decide
    have e2 : sfuWitTc + 8#64 + 16#64 = sfuWitTc + 24#64 := by decide
    have e3 : sfuWitTc + 32#64 + 4#64 = sfuWitTc + 36#64 := by decide
    have e4 : sfuWitTc + 40#64 + 8#64 = sfuWitTc + 48#64 := by decide
    have e5 : sfuWitTc + 40#64 + 16#64 = sfuWitTc + 56#64 := by decide
    have e6 : sfuWitTc + 40#64 + 24#64 = sfuWitTc + 64#64 := by decide
    have e7 : sfuWitTc + 72#64 + 4#64 = sfuWitTc + 76#64 := by decide
    have e8 : sfuWitTc + 72#64 + 8#64 = sfuWitTc + 80#64 := by decide
    have e9 : sfuWitTc + 72#64 + 16#64 = sfuWitTc + 88#64 := by decide
    have e10 : sfuWitTc + 72#64 + 24#64 = sfuWitTc + 96#64 := by decide
    have e11 : sfuWitTc + 80#64 + 8#64 = sfuWitTc + 88#64 := by decide
    have e12 : sfuWitTc + 80#64 + 16#64 = sfuWitTc + 96#64 := by decide
    have e13 : sfuWitTc + 80#64 + 24#64 = sfuWitTc + 104#64 := by decide
    have e14 : sfuWitTc + 80#64 + 32#64 = sfuWitTc + 112#64 := by decide
    rw [e1, e2, e8, e9, e10]; rw [e3, e4, e5, e6, e7, e11, e12, e13, e14] at s1
    simp only [List.append_assoc]; fperm s1
  have hEnvHdr : (lkEnvStructMem sfuWitEnvP witEnvEntriesAddr_w 1#64 1#64 0#64 0#32 0#32 ⋆
      cell64 (sfuWitEnvP + 40#64) 0#64 ⋆ cell64 (sfuWitEnvP + 48#64) 0#64 ⋆
      cell64 (sfuWitEnvP + 56#64) 0#64) (envBytes1.At sfuWitEnvP) := by
    have h1 := array64_4_w sfuWitEnvP witEnvEntriesAddr_w 1#64 1#64 0#64
    have h2 := i32_pair_at_w (sfuWitEnvP + 32#64) 0#32 0#32
    have h3 := array64_3_w (sfuWitEnvP + 40#64) 0#64 0#64 0#64
    have s2 := at_append_sep_w (n1 := 8) (n2 := 24)
      (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length])
      (by decide) (by decide) h2 h3
    have s1 := at_append_sep_w (n1 := 32) (n2 := 32) (by simp [bytes64_length])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h1 s2
    have e1 : sfuWitEnvP + 32#64 + 4#64 = sfuWitEnvP + 36#64 := by decide
    have e2 : sfuWitEnvP + 40#64 + 8#64 = sfuWitEnvP + 48#64 := by decide
    have e3 : sfuWitEnvP + 40#64 + 16#64 = sfuWitEnvP + 56#64 := by decide
    rw [e1, e2, e3] at s1
    unfold lkEnvStructMem; dsimp only [envBytes1]; simp only [List.append_assoc]; fperm s1
  have hHooks : lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
      (sfuWitHooksBytes.At sfuWitHooks) := by
    have h1 := array64_2_w sfuWitHooks 0x90000#64 0#64
    have h2 := i32_pair_at_w (sfuWitHooks + 16#64) 0#32 1#32
    have h3 := array64_3_w (sfuWitHooks + 24#64) 0#64 0#64 0#64
    have s2 := at_append_sep_w (n1 := 8) (n2 := 24)
      (by simp [bytesOf_length, Ty.bytes, Ty.size]) (by simp [bytes64_length])
      (by decide) (by decide) h2 h3
    have s1 := at_append_sep_w (n1 := 16) (n2 := 32) (by simp [bytes64_length])
      (by simp [bytes64_length, bytesOf_length, Ty.bytes, Ty.size]) (by decide) (by decide) h1 s2
    have e1 : sfuWitHooks + 16#64 + 4#64 = sfuWitHooks + 20#64 := by decide
    have e2 : sfuWitHooks + 24#64 + 8#64 = sfuWitHooks + 32#64 := by decide
    have e3 : sfuWitHooks + 24#64 + 16#64 = sfuWitHooks + 40#64 := by decide
    rw [e1, e2, e3] at s1
    unfold lkAccelHooksMem; dsimp only [sfuWitHooksBytes]; simp only [List.append_assoc]; fperm s1
  let ent0 : LkEnvEntryVal := ⟨p3, sfAlgWitC0.hash, p8, 1#64⟩
  have hEnt0 : lkEnvEntriesMem witEnvEntriesAddr_w [ent0] (entBytes.At witEnvEntriesAddr_w) := by
    simp only [lkEnvEntriesMem, LkEnvEntryVal.atPtr, sep_emp]
    exact array64_4_w witEnvEntriesAddr_w p3 sfAlgWitC0.hash p8 1#64
  have h56 := at_append_sep_w (n1 := 48) (n2 := 32)
    (by simp [sfuWitHooksBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by simp [entBytes, bytes64_length]) (by decide) (by decide) hHooks hEnt0
  have h456 := at_append_sep_w (n1 := 64) (n2 := 80)
    (by simp [envBytes1, bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by simp [sfuWitHooksBytes, entBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by decide) hEnvHdr h56
  have h3456 := at_append_sep_w (n1 := 120) (n2 := 144)
    (by simp [sfuWitTcBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by simp [envBytes1, sfuWitHooksBytes, entBytes, bytes64_length, bytesOf_length,
      Ty.bytes, Ty.size])
    (by decide) (by decide) hTc h456
  have h23456 := at_append_sep_w (n1 := 216) (n2 := 264)
    (by simp [sfuWitStBytes, bytes64_length])
    (by simp [sfuWitTcBytes, envBytes1, sfuWitHooksBytes, entBytes, bytes64_length,
      bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by decide) hSt h3456
  have h123456 := at_append_sep_w (n1 := 48) (n2 := 480)
    (by simp [metaBytes12, bytes64_length])
    (by simp [sfuWitStBytes, sfuWitTcBytes, envBytes1, sfuWitHooksBytes, entBytes,
      bytes64_length, bytesOf_length, Ty.bytes, Ty.size])
    (by decide) (by decide) hMeta12 h23456
  have hlen528 : tailBytes.length = 528 := by
    simp [tailBytes, metaBytes12, sfuWitStBytes, sfuWitTcBytes, envBytes1, sfuWitHooksBytes,
      entBytes, bytes64_length, bytesOf_length, Ty.bytes, Ty.size]
  have hEnvCov : (lkEnvLiveMemVerCov H R_env sfuWitEnvP 0#64 sfAlgWitLkEnv1 ⋆
      (lkRtMetaMem sfuWitRt rm12 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
       sfuWitEmptyCaches.mem sfuWitSt ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
         0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
       lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64))
      (tailBytes.At (sfuWitRt + 1552#64)) := by
    have hRaw : ((lkEnvStructMem sfuWitEnvP witEnvEntriesAddr_w 1#64 1#64 0#64 0#32 0#32 ⋆
        cell64 (sfuWitEnvP + 40#64) 0#64 ⋆ cell64 (sfuWitEnvP + 48#64) 0#64 ⋆
        cell64 (sfuWitEnvP + 56#64) 0#64 ⋆
        (if (1#64 : BitVec 64) = 0#64 then emp else lkEnvEntriesMem witEnvEntriesAddr_w [ent0])) ⋆
        (lkRtMetaMem sfuWitRt rm12 ⋆
         cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
         cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
         sfuWitEmptyCaches.mem sfuWitSt ⋆
         cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
         lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
           0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
         lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64))
        (tailBytes.At (sfuWitRt + 1552#64)) := by
      rw [ite_eq_right (by decide)]; dsimp only [tailBytes]; simp only [List.append_assoc]
      fperm h123456
    refine sep_mono (fun mE hmE => ?_) hRaw
    refine ⟨⟨by decide, witEnvEntriesAddr_w, 1#64, 1#64, 0#64, 0#64, 0#64, 0#32, 0#32, [ent0],
        rfl, rfl, rfl, (fun _ => by decide),
        (fun ent hmem _ => by
          rw [List.mem_singleton] at hmem; subst hmem
          refine ⟨TwoZoneReach.root (by
              dsimp only [rcSupp, R_env, rcAdd1, rcUnit, ent0]
              by_cases h : p3 = p8 <;> simp only [h, ↓reduceIte] <;> omega),
            TwoZoneReach.root (by
              dsimp only [rcSupp, R_env, rcAdd1, rcUnit, ent0]; simp only [↓reduceIte]; omega),
            sfAlgWitC0, sfAlgWitCInfo0, hNm, rfl, hCi, rfl, by simp [LkEnv.find?, sfAlgWitLkEnv1]⟩),
        (fun nm ci hfind => by
          simp only [LkEnv.find?, sfAlgWitLkEnv1, List.find?_cons, List.find?_nil] at hfind
          by_cases hq : (sfAlgWitC0 == nm) = true
          · rw [hq] at hfind; simp only [Option.map_some, Option.some.injEq] at hfind
            have hnmEq : sfAlgWitC0 = nm := beq_iff_eq.mp hq
            subst hnmEq; subst hfind
            exact ⟨ent0, List.mem_singleton.mpr rfl, by dsimp only [ent0]; decide, hNm, rfl, hCi⟩
          · rw [Bool.eq_false_iff.mpr hq] at hfind; cases hfind),
        hmE⟩,
      ⟨_, by fperm hmE⟩,
      fun cap Rc hcap _ => by
        have hEq : cap = 1#64 := Option.some.inj ((loadVal_cell64 hcap).symm.trans
          (loadVal_cell64 (by unfold lkEnvStructMem at hmE; fperm hmE)))
        subst hEq; exact ⟨by decide, by decide⟩⟩
  have hCap1 : ∃ Rc, (cell64 (sfuWitEnvP + 8#64) 1#64 ⋆ Rc)
      (tailBytes.At (sfuWitRt + 1552#64)) := by
    have hRaw : (cell64 (sfuWitEnvP + 8#64) 1#64 ⋆
        (lkRtMetaMem sfuWitRt rm12 ⋆
         cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
         cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
         sfuWitEmptyCaches.mem sfuWitSt ⋆
         cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
         lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
           0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
         cell64 sfuWitEnvP witEnvEntriesAddr_w ⋆ cell64 (sfuWitEnvP + 16#64) 1#64 ⋆
         cell64 (sfuWitEnvP + 24#64) 0#64 ⋆ cell (t := i32) (sfuWitEnvP + 32#64) 0#32 ⋆
         cell (t := i32) (sfuWitEnvP + 36#64) 0#32 ⋆ cell64 (sfuWitEnvP + 40#64) 0#64 ⋆
         cell64 (sfuWitEnvP + 48#64) 0#64 ⋆ cell64 (sfuWitEnvP + 56#64) 0#64 ⋆
         lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆
         lkEnvEntriesMem witEnvEntriesAddr_w [ent0])) (tailBytes.At (sfuWitRt + 1552#64)) := by
      unfold lkEnvStructMem at h123456; dsimp only [tailBytes]; simp only [List.append_assoc]
      fperm h123456
    exact ⟨_, hRaw⟩
  exact ⟨tailBytes.At (sfuWitRt + 1552#64), by fperm hEnvCov, hCap1, ⟨tailBytes, hlen528, rfl⟩⟩

private theorem wit_heap12_inv_w (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : BitVec 64)
    (hpsNd : ([p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11] : List (BitVec 64)).Nodup)
    (hpsWf : ∀ p ∈ ([p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11] : List (BitVec 64)),
      p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false) :
    let addrs : List (BitVec 64) := [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11]
    let xs := witEntries12_w p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
    let H := witInsHeap_w xs
    let live12 := witInsLive80_w addrs AllocMap.empty
    let R_env : BitVec 64 → Nat := rcAdd1 (rcUnit p3) p8
    let R0 : BitVec 64 → Nat := rcAdd1 (rcUnit p11) p5
    (∀ q o, H q = some o →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
      live12 q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ q ∧ live12 mpD = some lcap) ∧
    LkHeapWf H ∧ LkHeapNoDanglingH H ∧ LkHeapTcWf 16 H ∧ LkHeapMpzWf H ∧
    LkHeapMpzBoundWf H ∧ (∀ q o, H q = some o → LkObjCsSzWf o) ∧
    LkRcInv H (fun p => (rcUnit 1#64 p + sfTcCachesMapRc sfuWitEmptyCaches p + 0) +
      rcFull R_env R0 p) ∧
    (∀ p, rcSupp (fun q => (rcUnit 1#64 q + sfTcCachesMapRc sfuWitEmptyCaches q + 0) +
      rcFull R_env R0 q) p → LkLiveObjAtH H p) := by
  let addrs : List (BitVec 64) := [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11]
  let xs := witEntries12_w p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  have hMapFst : xs.map Prod.fst = addrs := rfl
  let H := witInsHeap_w xs
  let live12 := witInsLive80_w addrs AllocMap.empty
  let R_env : BitVec 64 → Nat := rcAdd1 (rcUnit p3) p8
  let R0 : BitVec 64 → Nat := rcAdd1 (rcUnit p11) p5
  have hAt : ∀ po ∈ xs, H po.1 = some po.2 := fun po hpo =>
    (witInsHeap_iff_w xs (hMapFst ▸ hpsNd) po.1 po.2).mpr hpo
  have hDom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs := fun q => by
    constructor
    · rintro ⟨o, ho⟩; rw [← hMapFst]
      exact List.mem_map.mpr ⟨(q, o), (witInsHeap_iff_w xs (hMapFst ▸ hpsNd) q o).mp ho, rfl⟩
    · intro hq; rw [← hMapFst] at hq
      obtain ⟨⟨q', o⟩, hmem, rfl⟩ := List.mem_map.mp hq
      exact ⟨o, hAt (q', o) hmem⟩
  have hSc8 : ∀ w : BitVec 64, (scalarToBytes i64 w).length = 8 :=
    fun w => scalarToBytes_length i64 w
  have hQlen : "Quot".toUTF8.toList.length = 4 := by rw [byteArray_toList_eq_data_toList]; decide
  have hMlen : "mk".toUTF8.toList.length = 2 := by rw [byteArray_toList_eq_data_toList]; decide
  have hObjWf : ∀ q o, H q = some o →
      q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
      live12 q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ q ∧ live12 mpD = some lcap := by
    intro q o hq
    have hmem := (witInsHeap_iff_w xs (hMapFst ▸ hpsNd) q o).mp hq
    have hqIn : q ∈ addrs := hMapFst ▸ List.mem_map.mpr ⟨(q, o), hmem, rfl⟩
    obtain ⟨hq0, hqal, hqns⟩ := hpsWf q hqIn
    have hlive80 : live12 q = some 80 := (witInsLive80_iff_w addrs AllocMap.empty q 80).mpr
      (Or.inl ⟨hqIn, rfl⟩)
    simp only [xs, witEntries12_w, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨hq0, hqns, hqal, by simp, hlive80,
        ⟨rfl, by simp, by simp, by rw [List.length_append, hQlen]; rfl, by simp, by simp⟩,
        fun _ _ h => by cases h⟩
    · exact ⟨hq0, hqns, hqal, by simp, hlive80,
        ⟨by simp [lkMaxCtorTag], rfl, by simp [lkMaxCtorNumObjs], by simp [hSc8], by simp⟩,
        fun _ _ h => by cases h⟩
    · exact ⟨hq0, hqns, hqal, by simp, hlive80,
        ⟨rfl, by simp, by simp, by rw [List.length_append, hMlen]; rfl, by simp, by simp⟩,
        fun _ _ h => by cases h⟩
    · exact ⟨hq0, hqns, hqal, by simp, hlive80,
        ⟨by simp [lkMaxCtorTag], rfl, by simp [lkMaxCtorNumObjs], by simp [hSc8], by simp⟩,
        fun _ _ h => by cases h⟩
    · exact ⟨hq0, hqns, hqal, by simp, hlive80,
        ⟨by simp [lkMaxCtorTag], rfl, by simp [lkMaxCtorNumObjs], by simp [hSc8], by simp⟩,
        fun _ _ h => by cases h⟩
    · exact ⟨hq0, hqns, hqal, by simp, hlive80,
        ⟨by simp [lkMaxCtorTag], rfl, by simp [lkMaxCtorNumObjs], by simp [hSc8], by simp⟩,
        fun _ _ h => by cases h⟩
    all_goals exact ⟨hq0, hqns, hqal, by simp, hlive80,
      ⟨by simp [lkMaxCtorTag], rfl, by simp [lkMaxCtorNumObjs], by simp, by simp⟩,
      fun _ _ h => by cases h⟩
  have hwfH : LkHeapWf H := fun q o hq => ⟨(hObjWf q o hq).1, (hObjWf q o hq).2.1⟩
  have hLiveMem : ∀ q ∈ addrs, LkLiveObjAtH H q := fun q hq =>
    Or.inr (Or.inr ((hDom q).mpr hq))
  have hndH : LkHeapNoDanglingH H := fun q o hq c hc => by
    have hmem := (witInsHeap_iff_w xs (hMapFst ▸ hpsNd) q o).mp hq
    simp only [xs, witEntries12_w, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    all_goals simp only [LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
    all_goals try exact False.elim hc
    all_goals try (rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inr (Or.inl (by decide)) | exact hLiveMem _ (by simp [addrs]))
  have hmpzH : LkHeapMpzWf H := fun q o _ _ _ _ _ hq hpy => by
    have hmem := (witInsHeap_iff_w xs (hMapFst ▸ hpsNd) q o).mp hq
    simp only [xs, witEntries12_w, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy
  have hmpzBH : LkHeapMpzBoundWf H := fun q o _ _ _ _ _ hq hpy => by
    have hmem := (witInsHeap_iff_w xs (hMapFst ▸ hpsNd) q o).mp hq
    simp only [xs, witEntries12_w, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy
  have htcH : LkHeapTcWf 16 H := by
    have hNoExprTag : ∀ {q tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty q tag objs sc →
        (tag = 5 ∨ (tag = 6 ∧ objs.length = 3) ∨ tag = 7 ∨ tag = 8 ∨ tag = 10 ∨ tag = 11) →
        False := fun {q tag objs _} hc hbad => by
      rcases hc with ⟨_, _, ⟨o, ho, ht, hoth, _⟩ | ⟨_, hp, _⟩⟩
      · have hmem := (witInsHeap_iff_w xs (hMapFst ▸ hpsNd) q o).mp ho
        simp only [xs, witEntries12_w, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
          ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          (simp at ht hoth; rcases hbad with h | ⟨h1, h2⟩ | h | h | h | h <;> omega)
      · simp [LkPersistMap.empty] at hp
    refine ⟨hmpzBH, hndH, fun q e he => ?_⟩
    cases e with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => exact ⟨Nat.zero_le _, trivial⟩
    | app _ _ => rcases he with ⟨_, _, hc, _⟩; exact False.elim (hNoExprTag hc (by simp))
    | lam _ _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hNoExprTag hc (by simp))
    | forallE _ _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hNoExprTag hc (by simp))
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hNoExprTag hc (by simp))
    | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact False.elim (hNoExprTag hc (by simp))
    | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hNoExprTag hc (by simp))
  have hcs0H : ∀ q o, H q = some o → LkObjCsSzWf o := fun q o hq objs sc hpy => by
    have hmem := (witInsHeap_iff_w xs (hMapFst ▸ hpsNd) q o).mp hq
    simp only [xs, witEntries12_w, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      cases hpy <;> exact ⟨by simp [hSc8], by simp⟩
  have hrcInv : LkRcInv H (fun p => (rcUnit 1#64 p + sfTcCachesMapRc sfuWitEmptyCaches p + 0) +
      rcFull R_env R0 p) := by
    have hMap0 : ∀ x, sfTcCachesMapRc sfuWitEmptyCaches x = 0 := fun x => by
      simp [sfTcCachesMapRc, sfuWitEmptyCaches, sfuWitEmptyMap, sfMapSlotRc]
    have h1Ne : ∀ q ∈ addrs, q ≠ 1#64 := fun q hq h1 => by
      have hns := (hpsWf q hq).2.2; rw [h1] at hns; exact Bool.noConfusion hns
    have hA0 := hAt _ (List.mem_cons_self : (p0, _) ∈ xs)
    have hA1 := hAt _ (List.mem_cons_of_mem _ List.mem_cons_self : (p1, _) ∈ xs)
    have hA2 := hAt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self) : (p2, _) ∈ xs)
    have hA3 := hAt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)) : (p3, _) ∈ xs)
    have hA4 := hAt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))) : (p4, _) ∈ xs)
    have hA5 := hAt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) : (p5, _) ∈ xs)
    have hA6 := hAt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))))) : (p6, _) ∈ xs)
    have hA7 := hAt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))) : (p7, _) ∈ xs)
    have hA8 := hAt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))) : (p8, _) ∈ xs)
    have hA9 := hAt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))))))) : (p9, _) ∈ xs)
    have hA10 := hAt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))))))) : (p10, _) ∈ xs)
    have hA11 := hAt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))) : (p11, _) ∈ xs)
    have hpsUn := hpsNd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false,
      not_false_eq_true] at hpsUn
    rcases hpsUn with ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩,
      ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _⟩,
      ⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩,
      ⟨_, _, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
    refine ⟨addrs, hpsNd, hDom, fun q o hq => ?_⟩
    have hmem := (witInsHeap_iff_w xs (hMapFst ▸ hpsNd) q o).mp hq
    simp only [xs, witEntries12_w, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨hqE, rfl⟩ | ⟨hqE, rfl⟩ | ⟨hqE, rfl⟩ | ⟨hqE, rfl⟩ | ⟨hqE, rfl⟩ | ⟨hqE, rfl⟩ |
      ⟨hqE, rfl⟩ | ⟨hqE, rfl⟩ | ⟨hqE, rfl⟩ | ⟨hqE, rfl⟩ | ⟨hqE, rfl⟩ | ⟨hqE, rfl⟩
    all_goals
      rw [hqE]
      refine Or.inr ⟨?_, by simp, by simp⟩
      simp only [lkInDeg, addrs, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10, hA11,
        LkObjPayload.children, List.count_cons, List.count_nil, hMap0, rcUnit, rcFull, rcAdd1,
        R_env, R0, beq_iff_eq, ↓reduceIte]
      repeat (first
        | rw [ite_eq_left rfl]
        | rw [ite_eq_right (by assumption)]
        | rw [ite_eq_right (Ne.symm (by assumption))]
        | rw [ite_eq_right (h1Ne _ (by simp [addrs]))]
        | rw [ite_eq_right (Ne.symm (h1Ne _ (by simp [addrs])))])
      decide
  have hRlive : ∀ p, rcSupp (fun q => (rcUnit 1#64 q + sfTcCachesMapRc sfuWitEmptyCaches q + 0) +
      rcFull R_env R0 q) p → LkLiveObjAtH H p := by
    intro p hp; dsimp only [R_env, R0] at hp
    unfold rcSupp rcUnit sfTcCachesMapRc sfMapSlotRc rcFull rcAdd1 at hp
    simp only [sfuWitEmptyCaches, sfuWitEmptyMap] at hp
    by_cases h1 : p = 1#64; · subst h1; exact Or.inr (Or.inl (by decide))
    by_cases h2 : p = p3; · subst h2; exact hLiveMem p (by simp [addrs])
    by_cases h3 : p = p8; · subst h3; exact hLiveMem p (by simp [addrs])
    by_cases h4 : p = p11; · subst h4; exact hLiveMem p (by simp [addrs])
    by_cases h5 : p = p5; · subst h5; exact hLiveMem p (by simp [addrs])
    simp only [h1, h2, h3, h4, h5, ↓reduceIte] at hp; omega
  exact ⟨hObjWf, hwfH, hndH, htcH, hmpzH, hmpzBH, hcs0H, hrcInv, hRlive⟩

public section

/-! ## 3. Concrete `0`-Hypothesis `12`-Object `SfUnifiedTcInvAt` Inhabitation Theorem -/

/-- Constructs a concrete `12`-object finite `Mem 64` (via `c0MultiHeapMod`, `0` hypotheses!)
inhabiting `SfUnifiedTcInvAt` with non-empty `sfAlgWitLkEnv1` (`cap = 1`, `.ctorInfo` for
`"Quot.mk"`), `LiveNameIn H pNmQM "Quot.mk"`, `LiveExprIn H pExprC (.const "Quot.mk" [])`, and
`LiveRecValIn H pRv sfAlgWitRv1` (`rules = [sfAlgWitRule0]`). -/
theorem sfAlgWit_rec_base :
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pNmQM pExprC pCInfo pRv : BitVec 64) (H : LkHeapMap) (m0 : Mem 64),
      let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc sfAlgWitLkEnv1
          (fun _ => 0) (fun _ => True) :=
        { base := (sfuWitCfgModeV budC oc).base
          R_env := rcAdd1 (rcUnit pNmQM) pCInfo
          envPNe := (sfuWitCfgModeV budC oc).envPNe }
      LiveNameIn H pNmQM sfAlgWitC0 ∧
      LiveExprIn H pExprC (.const sfAlgWitC0 []) ∧
      LiveRecValIn H pRv sfAlgWitRv1 ∧
      (∃ Rc, (cell64 (sfuWitEnvP + 8#64) 1#64 ⋆ Rc) m0) ∧
      SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
        (rcAdd1 (rcUnit pRv) pExprC, AllocMap.empty, emp) .empty [] 100 m0 := by
  obtain ⟨budC, oc, _⟩ := sfUnifiedCicMeta_empty
  obtain ⟨ps, regs, mRaw, hpsLen, hpsNd, hpsWf, hmRaw⟩ := wit_extract_12_blocks_w
  rcases ps with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ |
    ⟨p7, _ | ⟨p8, _ | ⟨p9, _ | ⟨p10, _ | ⟨p11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hpsLen)
  let addrs : List (BitVec 64) := [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11]
  let xs := witEntries12_w p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  have hMapFst : xs.map Prod.fst = addrs := rfl
  let H : LkHeapMap := witInsHeap_w xs
  let live12 : AllocMap := witInsLive80_w addrs AllocMap.empty
  have hAt : ∀ po ∈ xs, H po.1 = some po.2 := fun po hpo =>
    (witInsHeap_iff_w xs (hMapFst ▸ hpsNd) po.1 po.2).mpr hpo
  have hDom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs := fun q => by
    constructor
    · rintro ⟨o, ho⟩; rw [← hMapFst]
      exact List.mem_map.mpr ⟨(q, o), (witInsHeap_iff_w xs (hMapFst ▸ hpsNd) q o).mp ho, rfl⟩
    · intro hq; rw [← hMapFst] at hq
      obtain ⟨⟨q', o⟩, hmem, rfl⟩ := List.mem_map.mp hq
      exact ⟨o, hAt (q', o) hmem⟩
  have hSc8 : ∀ w : BitVec 64, (scalarToBytes i64 w).length = 8 :=
    fun w => scalarToBytes_length i64 w
  have hQlen : "Quot".toUTF8.toList.length = 4 := by rw [byteArray_toList_eq_data_toList]; decide
  have hMlen : "mk".toUTF8.toList.length = 2 := by rw [byteArray_toList_eq_data_toList]; decide
  have hMemEach : ∀ po ∈ xs, ∃ mO, po.2.atPtr po.1 mO ∧ region po.1 80 mO := by
    intro po hpo
    simp only [xs, witEntries12_w, List.mem_cons, List.not_mem_nil, or_false] at hpo
    rcases hpo with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := witStr80_mem_w p0 { rc := 1#32, csSz := 0#16, other := 0#8, tag := 249#8 }
        "Quot".toUTF8.toList (by rw [hQlen]; decide)
      dsimp only at h; rwa [hQlen] at h
    · exact witCtor80_mem_w p1 _ _ _ (by simp [hSc8])
    · have h := witStr80_mem_w p2 { rc := 1#32, csSz := 0#16, other := 0#8, tag := 249#8 }
        "mk".toUTF8.toList (by rw [hMlen]; decide)
      dsimp only at h; rwa [hMlen] at h
    · exact witCtor80_mem_w p3 _ _ _ (by simp [hSc8])
    · exact witCtor80_mem_w p4 _ _ _ (by simp [hSc8])
    · exact witCtor80_mem_w p5 _ _ _ (by simp [hSc8])
    all_goals exact witCtor80_mem_w _ _ _ _ (by simp)
  have mkCtor : ∀ (po : BitVec 64 × LkHeapObj), po ∈ xs →
      ∀ {objs sc}, po.2.pay = .ctor objs sc →
      LkTwoZoneCtor H LkPersistMap.empty po.1 po.2.hdr.tag.toNat objs sc :=
    fun po hpo {objs sc} hpay => by
      have hP := hpsWf po.1 (by
        change po.1 ∈ addrs; rw [← hMapFst]; exact List.mem_map.mpr ⟨po, hpo, rfl⟩)
      exact ⟨hP.1, hP.2.2, Or.inl ⟨po.2, hAt po hpo, rfl, by
        simp only [xs, witEntries12_w, List.mem_cons, List.not_mem_nil, or_false] at hpo
        rcases hpo with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          cases hpay <;> rfl, hpay⟩⟩
  have hM0 : (p0, _) ∈ xs := List.mem_cons_self
  have hM1 : (p1, _) ∈ xs := List.mem_cons_of_mem _ List.mem_cons_self
  have hM2 : (p2, _) ∈ xs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hM3 : (p3, _) ∈ xs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))
  have hM4 : (p4, _) ∈ xs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hM5 : (p5, _) ∈ xs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hM6 : (p6, _) ∈ xs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hM7 : (p7, _) ∈ xs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  have hM8 : (p8, _) ∈ xs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)))))))
  have hM9 : (p9, _) ∈ xs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))))))
  have hM10 : (p10, _) ∈ xs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
  have hM11 : (p11, _) ∈ xs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self))))))))))
  have hStrQ : LiveStrIn H p0 "Quot".toUTF8.toList := by
    have hP := hpsWf p0 (by simp)
    exact ⟨hP.1, hP.2.2, by rw [hQlen]; decide,
      Or.inl ⟨_, 5, 5, 4, hAt _ hM0, rfl, rfl, by rw [hQlen]⟩⟩
  have hStrM : LiveStrIn H p2 "mk".toUTF8.toList := by
    have hP := hpsWf p2 (by simp)
    exact ⟨hP.1, hP.2.2, by rw [hMlen]; decide,
      Or.inl ⟨_, 3, 3, 2, hAt _ hM2, rfl, rfl, by rw [hMlen]⟩⟩
  have hNmQ : LiveNameIn H p1 witNmQuot_w := ⟨1#64, p0, mkCtor _ hM1 rfl, rfl, hStrQ⟩
  have hNmQM : LiveNameIn H p3 sfAlgWitC0 := ⟨p1, p2, mkCtor _ hM3 rfl, hNmQ, hStrM⟩
  have hSort : LiveExprIn H p4 (.sort .zero) :=
    ⟨1#64, mkCtor _ hM4 rfl, rfl,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have hExprC : LiveExprIn H p5 (.const sfAlgWitC0 []) :=
    ⟨p3, 1#64, mkCtor _ hM5 rfl, hNmQM, rfl, fun _ h => by cases h⟩
  have hCv : LkConstantVal.Realizes H LkPersistMap.empty sfAlgWitCv0 p6 :=
    ⟨p3, 1#64, p4, mkCtor _ hM6 rfl, hNmQM, rfl, hSort⟩
  have hCtorV : LkConstructorVal.Realizes H LkPersistMap.empty sfAlgWitCtorVal0 p7 :=
    ⟨p6, 1#64, 1#64, 1#64, 1#64, mkCtor _ hM7 rfl, hCv, rfl,
      Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩), Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩),
      Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩)⟩
  have hCInfo : LiveCInfoIn H p8 sfAlgWitCInfo0 := ⟨p7, mkCtor _ hM8 rfl, hCtorV⟩
  have hRule0 : LiveRecRuleIn H p9 sfAlgWitRule0 :=
    ⟨p3, 1#64, p4, mkCtor _ hM9 rfl, hNmQM, Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩), hSort⟩
  have hRules : LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty)
      [sfAlgWitRule0] p10 :=
    ⟨p9, 1#64, mkCtor _ hM10 rfl, hRule0, rfl⟩
  have hRv : LiveRecValIn H p11 sfAlgWitRv1 :=
    ⟨p6, 1#64, 1#64, 1#64, 1#64, 1#64, p10, mkCtor _ hM11 rfl, hCv, rfl,
      Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩), Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩),
      Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩), Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩), hRules⟩
  let rm12 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0
      liveObjs := 12, liveMpzLimbs := 0, oomDrops := 0 }
  obtain ⟨mObjs, hmObjs⟩ := wit_replace_objs_w xs
    (F := MultiHeapInv sfuWitRt regs live12 ⋆ region (sfuWitRt + 1552#64) 528) hMemEach
    (by rw [hMapFst]; fperm hmRaw)
  obtain ⟨mT, hTm, hCap1T, hTreg⟩ := witTail528_mem_w H p3 p8 hNmQM hCInfo
  obtain ⟨m0, hm0All⟩ := region_replace_w
    (P := fun m => (lkRtMetaMem sfuWitRt rm12 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
       sfuWitEmptyCaches.mem sfuWitSt ⋆
       cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
         0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
       lkEnvLiveMemVerCov H (rcAdd1 (rcUnit p3) p8) sfuWitEnvP 0#64 sfAlgWitLkEnv1 ⋆
       lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64) m ∧
      (∃ Rc, (cell64 (sfuWitEnvP + 8#64) 1#64 ⋆ Rc) m))
    (F := MultiHeapInv sfuWitRt regs live12 ⋆ witSepObjs_w xs)
    (by fperm hmObjs) mT ⟨hTm, hCap1T⟩ hTreg
  obtain ⟨m1, m2, rfl, hd12, ⟨hT1, ⟨Rc1, hCap1M⟩⟩, hF2⟩ := sep_iff.mp hm0All
  have hCap1 : ∃ Rc, (cell64 (sfuWitEnvP + 8#64) 1#64 ⋆ Rc) (m1 ∪ m2) := by
    have h := sep_iff.mpr ⟨m1, m2, rfl, hd12, hCap1M, hF2⟩
    exact ⟨_, by fperm h⟩
  have hm0 := sep_iff.mpr ⟨m1, m2, rfl, hd12, hT1, hF2⟩
  obtain ⟨hObjWf, hwfH, hndH, htcH, hmpzH, hmpzBH, hcs0H, hrcInv, hRlive⟩ :=
    wit_heap12_inv_w p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 hpsNd hpsWf
  let Frest : Mem 64 → Prop :=
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ region (sfuWitSt + 24#64) 16 ⋆
    sfuWitEmptyCaches.mem sfuWitSt ⋆
    cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
      0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
    lkEnvLiveMemVerCov H (rcAdd1 (rcUnit p3) p8) sfuWitEnvP 0#64 sfAlgWitLkEnv1 ⋆
    lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
  have hObjsAt : (MultiHeapInv sfuWitRt regs live12 ⋆ lkRtMetaMem sfuWitRt rm12 ⋆
      lkDelStackMem rm12 [] [] 0 ⋆ lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ Frest) (m1 ∪ m2) := by
    have hL := lkHeapObjsMem_of_sepObjs_w xs H hAt
      (F := MultiHeapInv sfuWitRt regs live12 ⋆ lkRtMetaMem sfuWitRt rm12 ⋆ Frest)
      (by dsimp only [Frest, rm12]; fperm hm0)
    rw [hMapFst] at hL
    have hP : (LkPersistMem LkPersistMap.empty ⋆
        (lkHeapObjsMem H addrs ⋆ MultiHeapInv sfuWitRt regs live12 ⋆
          lkRtMetaMem sfuWitRt rm12 ⋆ Frest)) (m1 ∪ m2) :=
      sep_mono (fun _ h => ⟨[], List.nodup_nil, fun _ => by simp [LkPersistMap.empty],
        fun _ _ h0 => by simp [LkPersistMap.empty] at h0, h⟩)
        (by change (emp ⋆ _) _; rw [emp_sep]; fperm hL)
    unfold lkDelStackMem; simp only [rm12, lkHeapObjsMem, ↓reduceIte, sep_emp]
    fperm hP
  have hCore : (LkZoneCoreInv sfuWitRt H [] LkHeapMap.empty 0 AllocMap.empty 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ Frest)) (m1 ∪ m2) := by
    refine sep_mono (fun _ hc =>
      ⟨regs, live12, rm12, addrs, [], 0, hpsNd, List.nodup_nil, (fun _ => Or.inr rfl), hDom,
       (fun _ => by simp [LkHeapMap.empty]), rfl, Nat.le_refl 0, Nat.le_refl 0, rfl,
       (fun _ => ⟨rfl, rfl, rfl⟩), (fun h => absurd h (by decide)),
       (fun _ _ h => by simp [AllocMap.empty] at h),
       (fun q o ho => by
         rcases ho with h1 | h2
         · exact hObjWf q o h1
         · simp [LkHeapMap.empty] at h2),
       (fun q => by
         constructor
         · rintro ⟨c, hq⟩
           rcases (witInsLive80_iff_w addrs AllocMap.empty q c).mp hq with ⟨hIn, _⟩ | ⟨_, h0⟩
           · exact Or.inl hIn
           · simp [AllocMap.empty] at h0
         · rintro (hq | hq | ⟨h0, _⟩ | ⟨_, hq⟩ | ⟨r, o, lc, hr, hmp⟩)
           · exact ⟨80, (witInsLive80_iff_w addrs AllocMap.empty q 80).mpr (Or.inl ⟨hq, rfl⟩)⟩
           · cases hq
           · cases h0
           · cases hq
           · rcases hr with h1 | h2
             · have hmem := (witInsHeap_iff_w xs (hMapFst ▸ hpsNd) r o).mp h1
               simp only [xs, witEntries12_w, List.mem_cons, List.not_mem_nil, or_false,
                 Prod.mk.injEq] at hmem
               rcases hmem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
                 ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                 simp [LkObjPayload.mpzBuf?] at hmp
             · simp [LkHeapMap.empty] at h2),
       hc⟩) (by fperm hObjsAt)
  have hTwoZone :
      (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty AllocMap.empty ⋆ Frest) (m1 ∪ m2) :=
    sep_mono (fun _ h => ⟨fun _ => Or.inr rfl, h⟩) (by fperm hCore)
  let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc sfAlgWitLkEnv1
      (fun _ => 0) (fun _ => True) :=
    { base := (sfuWitCfgModeV budC oc).base, R_env := rcAdd1 (rcUnit p3) p8
      envPNe := (sfuWitCfgModeV budC oc).envPNe }
  have hHooksNe : cfg.base.hooks ≠ 0#64 := show sfuWitHooks ≠ 0#64 by decide
  have hSound := sfUnifiedModeVAccelSound_miss_witness cfg hHooksNe
  have hbufEmp : allocMapUnion sfuWitEmptyCaches.bufLive AllocMap.empty = AllocMap.empty := by
    funext q; simp [allocMapUnion, sfuWitEmptyCaches, sfuWitEmptyMap, sfuWitEmptyPset,
      SfTcCaches.bufLive, AllocMap.empty]
  have hMem0 : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
        (allocMapUnion sfuWitEmptyCaches.bufLive AllocMap.empty) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st 1#64 0#64 cfg.base.pool cfg.base.defSafety
         0#32 1#64 0#64 100#64 100#64 0#32 0#32 0#64 0#64 0#64 cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
       sfuWitEmptyCaches.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer sfAlgWitLkEnv1 ⋆
       SfUnifiedHooksMem cfg sfMissCodeSpecEnv ⋆ emp) (m1 ∪ m2) := by
    dsimp only [cfg, sfuWitCfgModeV]; rw [hbufEmp, sep_emp]
    have hH := sep_mono (P' := SfUnifiedHooksMem cfg sfMissCodeSpecEnv)
      (fun _ hx => Or.inr ⟨hHooksNe, 0x90000#64, 0#64, 0#32, 1#32, 0#64, 0#64, 0#64, hx, hSound⟩)
      (by dsimp only [Frest] at hTwoZone; fperm hTwoZone :
        (lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ _) (m1 ∪ m2))
    dsimp only [cfg, sfuWitCfgModeV] at hH; fperm hH
  have hCachesWfH : SfUnifiedCachesWf (fun k => k ≤ 8) budC VEnv.empty oc sfAlgWitLkEnv1 []
      (fun _ => 0) SfFVarStore.empty H (fun _ => 0) sfuWitEmptyCaches := by
    have hM : sfuWitEmptyMap.Wf := ⟨Nat.zero_le _, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl,
      fun h => absurd rfl h⟩
    have hP : sfuWitEmptyPset.Wf := ⟨Nat.zero_le _, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl,
      fun h => absurd rfl h⟩
    refine ⟨hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
      hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
      hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
      hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
      hM, (fun _ h => by cases h), (fun _ h _ => by cases h),
      hP, (fun _ h => by cases h), (fun _ h _ => by cases h), (fun _ h _ => by cases h),
      hP, (fun _ h => by cases h), (fun _ h _ => by cases h), (fun _ h _ => by cases h)⟩
  have hInv0 : SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H
      (rcAdd1 (rcUnit p11) p5, AllocMap.empty, emp) .empty [] 100 (m1 ∪ m2) :=
    ⟨lkExtFramed_empty emp,
     ⟨1#64, 0#64, 0#32, 1#64, 0#64, 100#64, 100#64, 0#32, 0#32, 0#64, 0#64, 0#64⟩,
     sfuWitEmptyCaches, fun _ => 0, fun _ => Or.inr rfl, hwfH, hndH, htcH, hmpzH, hmpzBH, hcs0H,
     hrcInv, hRlive, hCachesWfH, by decide, sfCtxCompatCastB_empty, trivial, rfl, rfl, Or.inl rfl,
     hMem0⟩
  exact ⟨budC, oc, p3, p5, p8, p11, H, m1 ∪ m2, hNmQM, hExprC, hRv, hCap1, hInv0⟩

end

/-! ## 4. Direct `#assert_std3` Audit Guards (100% of Public Declarations) -/

#assert_std3 sfAlgWitC0
#assert_std3 sfAlgWitCv0
#assert_std3 sfAlgWitCtorVal0
#assert_std3 sfAlgWitCInfo0
#assert_std3 sfAlgWitRule0
#assert_std3 sfAlgWitRv1
#assert_std3 sfAlgWitLkEnv1
#assert_std3 sfAlgWit_rec_base

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpWitHeap
