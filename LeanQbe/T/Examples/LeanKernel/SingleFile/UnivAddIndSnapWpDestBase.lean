/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Populated-Cache & Shared-`ngPfx` `sfDecGenSpec` Preservation Base
(`SingleFile/UnivAddIndSnapWpDestBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-E5 `hTc-C` Part-1c base shard
proving arbitrary-depth `sfDecGenSpec_pres_live` over `LkLiveHeapExtCoreDel` + `SfLiveDecState`
(handling BOTH non-freeing in-place RC decrements on `H`/`Hpriv` AND arbitrary-depth iterative
freeing `sfDecDrainLoopSpec` over `Hpriv`, preserving `H ⊆_heap H'`, `P`, `kept`, and `live`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDestBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
  (lkExprMapHdrMem lkExprMapEntriesMem LkExprMapEntryVal
   lkExprPsetHdrMem lkExprPsetEntriesMem LkExprPairEntryVal)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors (lkStrHdr)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndSnapWpDestBase leaked arch imports: {arch.toList}"

/-! ## 1. General `LkLiveHeapExtCoreDel`, `lkHeapObjsMem` Helpers, & `SfLiveDecState` -/

private theorem sfHdr_agree {a : BitVec 64} {h1 h2 : LeanObjHdr} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (LeanObjHdr.bytesRep.atPtr a h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr a h2 ⋆ R2) m) : h1 = h2 := by
  change (cell64 a h1.toWord ⋆ R1) m at hm1
  change (cell64 a h2.toWord ⋆ R2) m at hm2
  have hw := sfCell64_agree hm1 hm2
  rw [← LeanObjHdr.fromWord_toWord h1, ← LeanObjHdr.fromWord_toWord h2, hw]

private theorem c64_eq_d {a v1 v2 : BitVec 64} {m : Mem 64}
    (h1 : m =*> cell64 a v1) (h2 : m =*> cell64 a v2) : v1 = v2 :=
  let ⟨_, hm1⟩ := h1; let ⟨_, hm2⟩ := h2; sfCell64_agree hm1 hm2

private theorem sep_mem_of_frame {P : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64}
    (h : m =*> P) (hp : ∀ mP, P mP → k ∈ mP) : k ∈ m :=
  let ⟨_, hR⟩ := h; sep_mem_of_left hR hp

public theorem reg_merge_d {a : BitVec 64} {n1 n2 n : Nat} {m : Mem 64}
    (hsum : n1 + n2 = n) (hfit : n ≤ 2 ^ 64)
    (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) m) : region a n m := by
  rwa [region_merge_eq hsum hfit] at hm

public theorem sfNameGenMem_region16_d {p a b : BitVec 64} {m : Mem 64}
    (h : sfNameGenMem p a b m) : region p 16 m := by
  unfold sfNameGenMem at h
  exact reg_merge_d rfl (by decide)
    (sep_mono (fun _ => cell64_to_region8) (sep_mono_r (fun _ => cell64_to_region8) h))

public theorem lkExprMapHdrMem_region24_d {p a b c : BitVec 64} {m : Mem 64}
    (h : lkExprMapHdrMem p a b c m) : region p 24 m := by
  unfold lkExprMapHdrMem at h
  have h1 : (region p 16 ⋆ cell64 (p + 16#64) c) m :=
    sep_mono (P := cell64 p a ⋆ cell64 (p + 8#64) b) (fun _ hx => reg_merge_d (n := 16) rfl
      (by decide) (sep_mono (fun _ => cell64_to_region8)
        (sep_mono_r (fun _ => cell64_to_region8) hx))) h
  exact reg_merge_d (n := 24) rfl (by decide) (sep_mono_r (fun _ => cell64_to_region8) h1)

public theorem lkExprPsetHdrMem_region24_d {p a b c : BitVec 64} {m : Mem 64}
    (h : lkExprPsetHdrMem p a b c m) : region p 24 m :=
  lkExprMapHdrMem_region24_d h

public theorem lkHeapLe_refl_d (H : LkHeapMap) : H ⊆_heap H :=
  fun _ o _ h => ⟨o, h, rfl, rfl, rfl, rfl⟩

public theorem lkHeapLe_trans_d {H1 H2 H3 : LkHeapMap}
    (h12 : H1 ⊆_heap H2) (h23 : H2 ⊆_heap H3) : H1 ⊆_heap H3 := by
  intro p o hp h1
  obtain ⟨o2, h2, ht1, ho1, hc1, hp1⟩ := h12 p o hp h1
  obtain ⟨o3, h3, ht2, ho2, hc2, hp2⟩ := h23 p o2 hp h2
  exact ⟨o3, h3, ht2.trans ht1, ho2.trans ho1, hc2.trans hc1, hp2.trans hp1⟩

private theorem lkHeapLe_decShared_d {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (hp : H p = some o) (hgt : 1 < o.hdr.rc.toNat) (hlt : o.hdr.rc.toNat < 2 ^ 31) :
    H ⊆_heap (H.insert p { o with hdr := lkDecRc1 o.hdr }) := by
  intro q oq _ hq
  by_cases hqp : q = p
  · subst q; rw [hp] at hq; injection hq with eq; subst eq
    have hstep : (lkDecRc1 o.hdr).tag = o.hdr.tag ∧ (lkDecRc1 o.hdr).other = o.hdr.other ∧
        (lkDecRc1 o.hdr).csSz = o.hdr.csSz := by
      unfold lkDecRc1; rw [ite_eq_left ⟨hgt, hlt⟩]; exact ⟨rfl, rfl, rfl⟩
    exact ⟨{ o with hdr := lkDecRc1 o.hdr }, by simp [LkHeapMap.insert],
      rfl, hstep.1, hstep.2.1, hstep.2.2⟩
  · exact ⟨oq, by simp [LkHeapMap.insert, hqp, hq], rfl, rfl, rfl, rfl⟩

private theorem lkDecRc1_props_d {h : LeanObjHdr}
    (hgt : 1 < h.rc.toNat) (hlt : h.rc.toNat < 2 ^ 31) :
    (lkDecRc1 h).rc.toNat = h.rc.toNat - 1 ∧ (lkDecRc1 h).rc ≠ 0#32 ∧
    (lkDecRc1 h).tag = h.tag ∧ (lkDecRc1 h).other = h.other ∧ (lkDecRc1 h).csSz = h.csSz := by
  unfold lkDecRc1; rw [ite_eq_left ⟨hgt, hlt⟩]
  have hsub : (h.rc - 1#32).toNat = h.rc.toNat - 1 := by
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
    rw [BitVec.toNat_sub_of_le (by show (1#32 : BitVec 32).toNat ≤ h.rc.toNat; omega), h1]
  refine ⟨hsub, fun hz => by
    have := congrArg BitVec.toNat hz; rw [hsub] at this; simp at this; omega, rfl, rfl, rfl⟩

public theorem lkHeapObjsMem_eq_on_d {H1 H2 : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)}, (∀ a ∈ addrs, H1 a = H2 a) →
      lkHeapObjsMem H1 addrs = lkHeapObjsMem H2 addrs
  | [], _ => rfl
  | a :: tl, h => by
    unfold lkHeapObjsMem
    rw [h a List.mem_cons_self, lkHeapObjsMem_eq_on_d fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem list_not_mem_erase_d {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {a : α}, xs.Nodup → a ∉ xs.erase a
  | [], _, _ => by simp
  | x :: tl, a, hnd => by
    have ⟨hni, hndTl⟩ := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa; simp [List.erase_cons_head, hni]
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨Ne.symm hxa, list_not_mem_erase_d hndTl⟩

private theorem lkHeapObjsMem_split_d {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj},
      addrs.Nodup → p ∈ addrs → H p = some o →
      lkHeapObjsMem H addrs = (o.atPtr p ⋆ lkHeapObjsMem (H.erase p) (addrs.erase p))
  | [], _, _, _, hm, _ => by cases hm
  | a :: tl, p, o, hnd, hm, hp => by
    have ⟨hani, hndTl⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hm with rfl | htl
    · change (match H p with | some o => o.atPtr p | none => fun _ => False) ⋆
        lkHeapObjsMem H tl = _
      simp only [hp, List.erase_cons_head]
      congr 1
      exact lkHeapObjsMem_eq_on_d fun x hx => by
        have hxp : x ≠ p := fun h => hani (h ▸ hx)
        simp [LkHeapMap.erase, hxp]
    · have hap : a ≠ p := fun h => hani (h ▸ htl)
      have hbeq : (a == p) = false := beq_false_of_ne hap
      have h1 : (a :: tl).erase p = a :: tl.erase p := by simp [hbeq]
      rw [h1]
      change (match H a with | some o => o.atPtr a | none => fun _ => False) ⋆
        lkHeapObjsMem H tl =
        (o.atPtr p ⋆ ((match (H.erase p) a with | some o => o.atPtr a | none => fun _ => False) ⋆
          lkHeapObjsMem (H.erase p) (tl.erase p)))
      rw [show (H.erase p) a = H a by simp [LkHeapMap.erase, hap],
        lkHeapObjsMem_split_d hndTl htl hp]
      ac_rfl

private theorem lkHeapObjsMem_append_d {H : LkHeapMap} :
    ∀ (xs ys : List (BitVec 64)),
      lkHeapObjsMem H (xs ++ ys) = (lkHeapObjsMem H xs ⋆ lkHeapObjsMem H ys)
  | [], ys => by simp [lkHeapObjsMem, emp_sep]
  | a :: tl, ys => by
    simp only [List.cons_append, lkHeapObjsMem, lkHeapObjsMem_append_d tl ys]
    ac_rfl

private theorem lkHeapObjsMem_update_d {H : LkHeapMap} {addrs : List (BitVec 64)}
    {p : BitVec 64} {o o' : LkHeapObj} (hnd : addrs.Nodup) (hm : p ∈ addrs) (hp : H p = some o) :
    lkHeapObjsMem (H.insert p o') addrs =
      (o'.atPtr p ⋆ lkHeapObjsMem (H.erase p) (addrs.erase p)) := by
  have h1 :=
    lkHeapObjsMem_split_d (H := H.insert p o') (o := o') hnd hm (by simp [LkHeapMap.insert])
  rw [h1]; congr 1
  exact lkHeapObjsMem_eq_on_d fun x hx => by
    have hxp : x ≠ p := fun h => by subst h; exact list_not_mem_erase_d hnd hx
    simp [LkHeapMap.erase, LkHeapMap.insert, hxp]

public theorem lkHeapObjsMem_filter_split_d {H : LkHeapMap} (f : BitVec 64 → Bool) :
    ∀ (xs : List (BitVec 64)),
      lkHeapObjsMem H xs =
        (lkHeapObjsMem H (xs.filter f) ⋆ lkHeapObjsMem H (xs.filter fun x => !f x))
  | [] => by simp [lkHeapObjsMem, emp_sep]
  | a :: tl => by
    cases hfa : f a
    · simp only [List.filter_cons, hfa, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        lkHeapObjsMem, lkHeapObjsMem_filter_split_d f tl]
      ac_rfl
    · simp only [List.filter_cons, hfa, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        lkHeapObjsMem, lkHeapObjsMem_filter_split_d f tl]
      ac_rfl

public theorem sfPrivChildRefs_eq_on_d {H1 H2 : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {q : BitVec 64}, (∀ a ∈ addrs, H1 a = H2 a) →
      sfPrivChildRefs H1 addrs q = sfPrivChildRefs H2 addrs q
  | [], _, _ => rfl
  | a :: tl, q, h => by
    unfold sfPrivChildRefs
    rw [h a List.mem_cons_self, sfPrivChildRefs_eq_on_d fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem sfPrivChildRefs_split_d {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj} {q : BitVec 64},
      addrs.Nodup → p ∈ addrs → H p = some o →
      sfPrivChildRefs H addrs q =
        o.pay.children.count q + sfPrivChildRefs (H.erase p) (addrs.erase p) q
  | [], _, _, _, _, hm, _ => by cases hm
  | a :: tl, p, o, q, hnd, hm, hp => by
    have ⟨hani, hndTl⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hm with rfl | htl
    · change (match H p with | some o => o.pay.children.count q | none => 0) +
        sfPrivChildRefs H tl q = _
      simp only [hp, List.erase_cons_head]
      congr 1
      exact sfPrivChildRefs_eq_on_d fun x hx => by
        have hxp : x ≠ p := fun h => hani (h ▸ hx)
        simp [LkHeapMap.erase, hxp]
    · have hap : a ≠ p := fun h => hani (h ▸ htl)
      have hbeq : (a == p) = false := beq_false_of_ne hap
      have h1 : (a :: tl).erase p = a :: tl.erase p := by simp [hbeq]
      rw [h1]
      change (match H a with | some o => o.pay.children.count q | none => 0) +
        sfPrivChildRefs H tl q =
        o.pay.children.count q +
        ((match (H.erase p) a with | some o => o.pay.children.count q | none => 0) +
          sfPrivChildRefs (H.erase p) (tl.erase p) q)
      rw [show (H.erase p) a = H a by simp [LkHeapMap.erase, hap],
        sfPrivChildRefs_split_d hndTl htl hp]
      omega

private theorem sfPrivChildRefs_append_d {H : LkHeapMap} :
    ∀ (xs ys : List (BitVec 64)) (q : BitVec 64),
      sfPrivChildRefs H (xs ++ ys) q = sfPrivChildRefs H xs q + sfPrivChildRefs H ys q
  | [], ys, q => by simp [sfPrivChildRefs]
  | a :: tl, ys, q => by
    simp only [List.cons_append, sfPrivChildRefs, sfPrivChildRefs_append_d tl ys q]; omega

private theorem sfPrivChildRefs_update_hdr_d {H : LkHeapMap} {addrs : List (BitVec 64)}
    {p : BitVec 64} {o : LkHeapObj} {h' : LeanObjHdr} {q : BitVec 64}
    (hnd : addrs.Nodup) (hm : p ∈ addrs) (hp : H p = some o) :
    sfPrivChildRefs (H.insert p { o with hdr := h' }) addrs q = sfPrivChildRefs H addrs q := by
  rw [sfPrivChildRefs_split_d (o := { o with hdr := h' }) hnd hm (by simp [LkHeapMap.insert]),
    sfPrivChildRefs_split_d (o := o) hnd hm hp]
  congr 1
  exact sfPrivChildRefs_eq_on_d fun x hx => by
    have hxp : x ≠ p := fun h => by subst h; exact list_not_mem_erase_d hnd hx
    simp [LkHeapMap.erase, LkHeapMap.insert, hxp]

public theorem sfPrivChildRefs_filter_le_d {H : LkHeapMap} (f : BitVec 64 → Bool) :
    ∀ (xs : List (BitVec 64)) (q : BitVec 64),
      sfPrivChildRefs H (xs.filter f) q ≤ sfPrivChildRefs H xs q
  | [], _ => Nat.zero_le _
  | a :: tl, q => by
    have ih := sfPrivChildRefs_filter_le_d (H := H) f tl q
    cases hfa : f a <;> simp [hfa, sfPrivChildRefs] <;> omega

private theorem list_mem_erase_iff_d {α : Type} [DecidableEq α] {xs : List α} {a x : α}
    (hnd : xs.Nodup) : x ∈ xs.erase a ↔ x ≠ a ∧ x ∈ xs := by
  constructor
  · intro hx
    refine ⟨fun h => by subst h; exact list_not_mem_erase_d hnd hx,
      List.mem_of_mem_erase hx⟩
  · intro ⟨hne, hx⟩; exact (List.mem_erase_of_ne hne).mpr hx

private theorem lkDelStackMem_eq_d {rm : LkRtMeta} {dsQ dsRest : List (BitVec 64)}
    {dsCapBytes : Nat} (hcap : rm.delCap = 16) :
    lkDelStackMem rm dsQ dsRest dsCapBytes =
      (array64 rm.delStack (dsQ ++ dsRest) ⋆ region (rm.delStack + 128#64) (dsCapBytes - 128)) := by
  unfold lkDelStackMem; rw [hcap]; simp

private theorem array64_len16_dom_d {base : BitVec 64} {xs : List (BitVec 64)}
    (hxl : xs.length = 16) {mA : Mem 64} (hA : array64 base xs mA) (q : BitVec 64) :
    q ∈ mA ↔ ∃ i < 128, q = base + BitVec.ofNat 64 i := by
  have hreg : region base 128 mA := by
    have h := array64_to_region (by omega : 8 * xs.length ≤ 2 ^ 64) hA
    simpa [hxl] using h
  exact region_mem_iff hreg q

public theorem live_eq_of_extCoreLocal_q {rt q : BitVec 64} {cq : Nat} :
    SfHeapExtCoreLocal rt
      (fun mx => ∃ regs live R, (MultiHeapInv rt regs live ⋆ R) mx ∧ live q = some cq) := by
  apply sfHeapExtCoreLocal_of_coreLocal
  intro H m1 m2 mc R1 R2 hmc hm1 hm2 ⟨regsA, liveA, RA, hA, hlvA⟩
  rcases hmc with ⟨regsC, liveC, rmC, addrsC, _, _, _, hC⟩
  obtain ⟨mMh, mRC, huC, hdC, hMhC, _⟩ := sep_iff.mp
    (by fperm hC :
      (MultiHeapInv rt regsC liveC ⋆ (lkRtMetaMem rt rmC ⋆ lkHeapObjsMem H addrsC)) mc)
  obtain ⟨_, mR1, hu1, hd1, rfl, _⟩ := sep_iff.mp hm1
  obtain ⟨_, hAEq, _⟩ := sep_tighten_r hA
  have hC1 : (MultiHeapInv rt regsC liveC ⋆ (Eq mRC ⋆ Eq mR1)) m1 := by
    have t : ((MultiHeapInv rt regsC liveC ⋆ Eq mRC) ⋆ Eq mR1) m1 :=
      sep_iff.mpr ⟨mc, mR1, hu1, hd1, sep_iff.mpr ⟨mMh, mRC, huC, hdC, hMhC, rfl⟩, rfl⟩
    rwa [sep_assoc] at t
  obtain ⟨_, hC1Eq, _⟩ := sep_tighten_r hC1
  obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hC1Eq hAEq
  subst hlvEq
  obtain ⟨_, mR2, hu2, hd2, rfl, _⟩ := sep_iff.mp hm2
  have hC2 : (MultiHeapInv rt regsC liveC ⋆ (Eq mRC ⋆ Eq mR2)) m2 := by
    have t : ((MultiHeapInv rt regsC liveC ⋆ Eq mRC) ⋆ Eq mR2) m2 :=
      sep_iff.mpr ⟨mc, mR2, hu2, hd2, sep_iff.mpr ⟨mMh, mRC, huC, hdC, hMhC, rfl⟩, rfl⟩
    rwa [sep_assoc] at t
  exact ⟨regsC, liveC, Eq mRC ⋆ Eq mR2, hC2, hlvA⟩

public theorem live_q_of_extCore {rt q : BitVec 64} {cq : Nat} {H : LkHeapMap}
    {P : Mem 64 → Prop} {m : Mem 64} (hCore : (LkLiveHeapExtCore rt H ⋆ P) m)
    (hq : ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m → live q = some cq) :
    ∃ regs live R, (MultiHeapInv rt regs live ⋆ R) m ∧ live q = some cq := by
  obtain ⟨mC, mP, hu, hd, ⟨regs, live, rm, addrs, dsR, dsC, _, _, _, _, _, _, hC⟩, _⟩ :=
    sep_iff.mp hCore
  have hMh : (MultiHeapInv rt regs live ⋆
      (lkRtMetaMem rt rm ⋆ lkDelStackMem rm [] dsR dsC ⋆ lkHeapObjsMem H addrs ⋆ Eq mP)) m := by
    have t := sep_iff.mpr ⟨mC, mP, hu, hd, hC, rfl⟩; fperm t
  exact ⟨regs, live, _, hMh, hq regs live _ hMh⟩

public theorem live_q_elim {rt q : BitVec 64} {cq : Nat} {m' : Mem 64}
    (h : ∃ regs live R, (MultiHeapInv rt regs live ⋆ R) m' ∧ live q = some cq) :
    ∀ regs' live' R', (MultiHeapInv rt regs' live' ⋆ R') m' → live' q = some cq := by
  rcases h with ⟨regsA, liveA, RA, hA, hlvA⟩
  intro regs' live' R' hm'
  obtain ⟨_, hAEq, _⟩ := sep_tighten_r hA
  obtain ⟨_, h'Eq, _⟩ := sep_tighten_r hm'
  obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hAEq h'Eq
  rwa [← hlvEq]

public section

/-- General `del_stack`-aware `LkLiveHeapExtCore` (`rm.delLen = dsQ.length`), collapsing to
`LkLiveHeapExtCore rt H` when `dsQ = []`! -/
@[expose] def LkLiveHeapExtCoreDel (rt : BitVec 64) (H : LkHeapMap)
    (dsQ : List (BitVec 64)) (m : Mem 64) : Prop :=
  ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (addrs dsRest : List (BitVec 64)) (dsCapBytes : Nat),
    addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
    (∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)) ∧
    rm.delLen = dsQ.length ∧
    (rm.delCap = 0 → dsQ = [] ∧ rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0) ∧
    (0 < rm.delCap →
      rm.delStack ≠ 0#64 ∧ dsQ.length + dsRest.length = rm.delCap ∧
      rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ live rm.delStack = some dsCapBytes) ∧
    (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
     lkDelStackMem rm dsQ dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs) m

theorem extCore_iff_delNil {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64} :
    LkLiveHeapExtCore rt H m ↔ LkLiveHeapExtCoreDel rt H [] m := by
  constructor
  · rintro ⟨regs, live, rm, addrs, dsR, dsC, h1, h2, h3, h4, h5, h6, hm⟩
    exact ⟨regs, live, rm, addrs, dsR, dsC, h1, h2, h3, h4,
      fun hz => ⟨rfl, h5 hz⟩, fun hpos => by
        have hc := h6 hpos; exact ⟨hc.1, by simpa using hc.2.1, hc.2.2⟩, hm⟩
  · rintro ⟨regs, live, rm, addrs, dsR, dsC, h1, h2, h3, h4, h5, h6, hm⟩
    exact ⟨regs, live, rm, addrs, dsR, dsC, h1, h2, h3, h4,
      fun hz => (h5 hz).2, fun hpos => by
        have hc := h6 hpos; exact ⟨hc.1, by simpa using hc.2.1, hc.2.2⟩, hm⟩

/-- Complete invariant threaded through every step of `sfDecGenSpec` / `sfDecDrainLoopSpec` /
`sfExprMapDestroyGenSpec` / `sfExprPsetDestroyGenSpec` / `sfTcStateDestroyGenSpec`:
tracks surviving caller heap `H`, private unqueued heap `Hpriv`, queued `del_stack` heap `Hq`,
remaining handle list `refs`, framed memory `P`, and caller-owned scratch blocks `kept`! -/
structure SfLiveDecState (rt : BitVec 64) (H Hpriv : LkHeapMap)
    (privAddrs : List (BitVec 64)) (Hq : LkHeapMap) (dsQ refs : List (BitVec 64))
    (P : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)) (m : Mem 64) : Prop where
  mem : (LkLiveHeapExtCoreDel rt H dsQ ⋆ lkHeapObjsMem Hpriv privAddrs ⋆
    lkHeapObjsMem Hq dsQ ⋆ P) m
  own : SfScratchOwned (sfScratchOwn rt) kept m
  disjP : ∀ bp ∈ kept, ∀ mP, P mP → bp.2 ∈ mP
  ndP : privAddrs.Nodup
  ndQ : dsQ.Nodup
  disjPQ : ∀ p, Hpriv p = none ∨ Hq p = none
  domP : ∀ p, (∃ o, Hpriv p = some o) ↔ p ∈ privAddrs
  domQ : ∀ p, (∃ o, Hq p = some o) ↔ p ∈ dsQ
  objWf : ∀ p o, (Hpriv p = some o ∨ Hq p = some o) →
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
    8 ≤ o.cap ∧ o.cap ≤ 2 ^ 64 ∧
    o.hdr.rc ≠ 0#32 ∧ o.hdr.rc.toNat < 2 ^ 31 ∧
    o.pay.Wf o.hdr o.cap ∧ o.pay.mpzBuf? = none ∧
    ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m → live p = some o.cap
  rcPriv : ∀ p o, Hpriv p = some o →
    refs.count p + sfPrivChildRefs Hpriv privAddrs p + sfPrivChildRefs Hq dsQ p ≤ o.hdr.rc.toNat
  rcQueued : ∀ p o, Hq p = some o →
    refs.count p + sfPrivChildRefs Hpriv privAddrs p + sfPrivChildRefs Hq dsQ p = 0
  rcExt : ∀ q, q ≠ 0#64 → isTaggedScalar q = false → Hpriv q = none → Hq q = none →
    0 < refs.count q + sfPrivChildRefs Hpriv privAddrs q + sfPrivChildRefs Hq dsQ q →
    ∃ o, H q = some o ∧
      refs.count q + sfPrivChildRefs Hpriv privAddrs q + sfPrivChildRefs Hq dsQ q < o.hdr.rc.toNat ∧
      o.hdr.rc.toNat < 2 ^ 31

end

private theorem extCoreDel_live_agree {rt : BitVec 64} {H : LkHeapMap} {dsQ : List (BitVec 64)}
    {P : Mem 64 → Prop} {m : Mem 64}
    (_hm : (LkLiveHeapExtCoreDel rt H dsQ ⋆ P) m)
    {regs live} {R : Mem 64 → Prop} (hMh : (MultiHeapInv rt regs live ⋆ R) m) :
    ∀ {regs0 live0 R0}, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 = live := by
  intro regs0 live0 R0 hm0
  obtain ⟨_, hEq1, _⟩ := sep_tighten_r hm0
  obtain ⟨_, hEq2, _⟩ := sep_tighten_r hMh
  exact (multiHeapInv_det_split hEq1 hEq2).2.1

private theorem sfLiveDecState_mono_live_q {rt : BitVec 64} {H Hpriv : LkHeapMap}
    {privAddrs : List (BitVec 64)} {Hq : LkHeapMap} {dsQ refs : List (BitVec 64)}
    {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64}
    (st : SfLiveDecState rt H Hpriv privAddrs Hq dsQ refs P kept m)
    {q : BitVec 64} {cq : Nat}
    (hq : ∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m → live q = some cq) :
    ∃ regs live R, (MultiHeapInv rt regs live ⋆ R) m ∧ live q = some cq := by
  obtain ⟨mC, mR, hu, hd, ⟨regs, live, rm, addrs, dsR, dsC, _, _, _, _, _, _, hC⟩, _⟩ :=
    sep_iff.mp (by fperm st.mem : (LkLiveHeapExtCoreDel rt H dsQ ⋆ _) m)
  have hMh : (MultiHeapInv rt regs live ⋆
      (lkRtMetaMem rt rm ⋆ lkDelStackMem rm dsQ dsR dsC ⋆ lkHeapObjsMem H addrs ⋆ Eq mR)) m := by
    have t := sep_iff.mpr ⟨mC, mR, hu, hd, hC, rfl⟩; fperm t
  exact ⟨regs, live, _, hMh, hq regs live _ hMh⟩

/-! ## 2. General `del_push`, In-Place Header Dec, & Arbitrary-Depth `sfDecGenSpec` Preservation -/

private theorem sfLiveExtCoreDel_push_pres {rt c : BitVec 64} {H : LkHeapMap}
    {dsQ : List (BitVec 64)} {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {m : Mem 64} {Q : Post [i64]}
    (hCore : (LkLiveHeapExtCoreDel rt H dsQ ⋆ P) m)
    (hOwn : SfScratchOwned (sfScratchOwn rt) kept m)
    (hPush : sfDelPushGenSpec (rt, c, ()) m Q (fun _ _ _ _ => False)) :
    sfDelPushGenSpec (rt, c, ()) m
      (fun (ok, ()) m1 => Q (ok, ()) m1 ∧
        (ok = 1#64 →
          (LkLiveHeapExtCoreDel rt H (dsQ ++ [c]) ⋆ P) m1 ∧
          SfScratchOwned (sfScratchOwn rt) kept m1 ∧
          ∀ q cq, (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
            ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m1 → live1 q = some cq))
      (fun _ _ _ _ => False) := by
  obtain ⟨mCore, mP, huCP, hdCP,
    ⟨regs0, live0, rm0, addrs0, dsR0, dsC0, hnd, hdom, hwf, hd0, hc0, hcp, hCoreM⟩, hPmP⟩ :=
    sep_iff.mp hCore
  have hm0 : (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm0 ⋆
      (lkDelStackMem rm0 dsQ dsR0 dsC0 ⋆ lkHeapObjsMem H addrs0 ⋆ P))) m := by
    have t := sep_iff.mpr ⟨mCore, mP, huCP, hdCP, hCoreM, hPmP⟩; fperm t
  have hKept0 : ∀ bp ∈ kept, live0 bp.2 = some (allocCap bp.1.toNat) := by
    intro bp hbp
    obtain ⟨regsB, liveB, RB, hmB, hlvB⟩ := hOwn bp hbp
    obtain ⟨_, hm0Eq, _⟩ := sep_tighten_r hm0
    obtain ⟨_, hmBEq, _⟩ := sep_tighten_r hmB
    obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hm0Eq hmBEq
    rwa [hlvEq]
  rcases hPush with hGrow | hFast
  · rcases hGrow with ⟨regs1, live1, rm1, R1, hds1, hdl1, hdc1, hno1, hm1, hk1⟩
    obtain ⟨mA0, hMh0Eq, hA0⟩ := sep_tighten_r hm0
    obtain ⟨mA1, hMh1Eq, hA1⟩ := sep_tighten_r (by fperm hm1 :
      (MultiHeapInv rt regs1 live1 ⋆ (lkRtMetaMem rt rm1 ⋆ R1)) m)
    obtain ⟨rfl, rfl, hAEq⟩ := multiHeapInv_det_split hMh0Eq hMh1Eq
    subst hAEq
    obtain ⟨mB0, hRm0Eq, hB0⟩ := sep_tighten_r hA0
    obtain ⟨mB1, hRm1Eq, hB1⟩ := sep_tighten_r hA1
    have hBEq : mB0 = mB1 := lkRtMetaMem_det_split hRm0Eq hRm1Eq
    subst hBEq
    have hRmEq := lkRtMetaMem_same_fields hRm0Eq hRm1Eq
    have hdc0 : rm0.delCap = 0 := by
      by_cases hz : rm0.delCap = 0
      · exact hz
      · have ⟨_, _, hle, hfit, _⟩ := hcp (Nat.pos_of_ne_zero hz)
        have hlt : rm0.delCap < 2 ^ 64 := by omega
        have heq := congrArg BitVec.toNat hRmEq.2.2.2.1
        rw [hdc1] at heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at heq; omega
    have hdsQNil : dsQ = [] := (hc0 hdc0).1
    subst hdsQNil
    have hm1Eq : (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm1 ⋆ Eq mB0) m := by
      obtain ⟨m1a, _, hu1a, hd1a, h1a, rfl⟩ := sep_iff.mp hMh0Eq
      have t : (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm1 ⋆ Eq mB0)) m :=
        sep_iff.mpr ⟨m1a, mA0, hu1a, hd1a, h1a, hRm1Eq⟩
      fperm t
    refine Or.inl ⟨regs0, live0, rm1, Eq mB0, hds1, hdl1, hdc1, hno1, hm1Eq,
      fun np regs' cap rest m' hgeom hnpNe hnpAl h128 hcapEq hfit hlvNone hrestL hm' => ?_⟩
    refine ⟨hk1 np regs' cap rest m' hgeom hnpNe hnpAl h128 hcapEq hfit hlvNone hrestL
      (sep_mono_r (fun _ h => h ▸ hB1) hm'), fun _ => ?_⟩
    have hm'B0 : (MultiHeapInv rt regs' (live0.insert np cap) ⋆
        lkRtMetaMem rt { rm1 with delStack := np, delLen := 1, delCap := 16 } ⋆
        lkDelStackMem { rm1 with delStack := np, delLen := 1, delCap := 16 } [c] rest cap ⋆
        lkHeapObjsMem H addrs0 ⋆ P) m' := by
      have t := sep_mono_r (fun _ h => h ▸ hB0) hm'
      unfold lkDelStackMem at t; rw [ite_eq_left hdc0] at t
      rw [lkDelStackMem_eq_d
        (by rfl : ({ rm1 with delStack := np, delLen := 1, delCap := 16 }.delCap) = 16)]
      dsimp only; fperm t
    have hCore' : (LkLiveHeapExtCoreDel rt H ([] ++ [c]) ⋆ P) m' := by
      have h1 : ((MultiHeapInv rt regs' (live0.insert np cap) ⋆
          lkRtMetaMem rt { rm1 with delStack := np, delLen := 1, delCap := 16 } ⋆
          lkDelStackMem { rm1 with delStack := np, delLen := 1, delCap := 16 } [c] rest cap ⋆
          lkHeapObjsMem H addrs0) ⋆ P) m' := by fperm hm'B0
      exact sep_mono (fun _ hc =>
        ⟨regs', live0.insert np cap, { rm1 with delStack := np, delLen := 1, delCap := 16 },
         addrs0, rest, cap, hnd, hdom, fun q o hqo => by
          have w := hwf q o hqo
          have hqn : q ≠ np := fun heq => by rw [heq, hlvNone] at w; cases w.2.2.2.2.1
          refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
            by rw [AllocMap.insert_ne _ hqn]; exact w.2.2.2.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun mpD lc hmb => ?_⟩
          have wm := w.2.2.2.2.2.2.2 mpD lc hmb
          have hmn : mpD ≠ np := fun heq => by rw [heq, hlvNone] at wm; cases wm.2.2
          exact ⟨wm.1, wm.2.1, by rw [AllocMap.insert_ne _ hmn]; exact wm.2.2⟩,
         rfl, fun h => by dsimp only at h; omega, fun _ =>
          ⟨hnpNe, by simp [hrestL], by dsimp only; omega, hfit, AllocMap.insert_self _ _ _⟩, hc⟩) h1
    refine ⟨hCore', fun bp hbp => ?_, fun q cq hq0 regs'1 live'1 R'1 hm'1 => ?_⟩
    · have hlv := hKept0 bp hbp
      have hne : bp.2 ≠ np := fun heq => by rw [heq, hlvNone] at hlv; cases hlv
      exact ⟨regs', live0.insert np cap, _, by fperm hm'B0,
        by rw [AllocMap.insert_ne _ hne]; exact hlv⟩
    · have hlvq : live0 q = some cq := hq0 regs0 live0 _ hm0
      have hqn : q ≠ np := fun heq => by rw [heq, hlvNone] at hlvq; cases hlvq
      have hEqL := extCoreDel_live_agree hCore' (by fperm hm'B0 :
        (MultiHeapInv rt regs' (live0.insert np cap) ⋆ _) m') hm'1
      rw [hEqL, AllocMap.insert_ne _ hqn]; exact hlvq
  · rcases hFast with ⟨rm1, ds1, R1, hlt1, hcap1, hlen1, hm1, hk1⟩
    obtain ⟨mA0, hMh0Eq, hA0⟩ := sep_tighten_r hm0
    have hRm1In : (lkRtMetaMem rt rm1 ⋆ (array64 rm1.delStack ds1 ⋆ R1)) m := by fperm hm1
    have hRm0In : (lkRtMetaMem rt rm0 ⋆
        (MultiHeapInv rt regs0 live0 ⋆ lkDelStackMem rm0 dsQ dsR0 dsC0 ⋆
         lkHeapObjsMem H addrs0 ⋆ P)) m := by fperm hm0
    have hRmEq := lkRtMetaMem_same_fields hRm0In hRm1In
    have hdsEq : rm0.delStack = rm1.delStack := hRmEq.2.1
    have hcap0 : rm0.delCap = 16 := by
      by_cases hz : rm0.delCap = 0
      · have heq := congrArg BitVec.toNat hRmEq.2.2.2.1
        rw [hz, hcap1] at heq; simp at heq
      · have ⟨_, _, hle, hfit, _⟩ := hcp (Nat.pos_of_ne_zero hz)
        have hlt : rm0.delCap < 2 ^ 64 := by omega
        have heq := congrArg BitVec.toNat hRmEq.2.2.2.1
        rw [hcap1] at heq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at heq; exact heq
    have ⟨hdsNe, hlenSum, h128, hfit, hdsLive⟩ := hcp (by omega : 0 < rm0.delCap)
    have hdelLenEq : rm0.delLen = rm1.delLen := by
      have heq := congrArg BitVec.toNat hRmEq.2.2.1
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rm0.delLen < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rm1.delLen < 2 ^ 64)] at heq
      exact heq
    have hlenAll : (dsQ ++ dsR0).length = 16 := by simp; omega
    have hdsR0Pos : 0 < dsR0.length := by omega
    cases hdsR : dsR0 with
    | nil => simp [hdsR] at hdsR0Pos
    | cons d0 dsR0' =>
      rw [hdsR] at hm0 hlenAll hlenSum
      have hm0Flat : (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
          array64 rm0.delStack (dsQ ++ d0 :: dsR0') ⋆
          region (rm0.delStack + 128#64) (dsC0 - 128) ⋆ lkHeapObjsMem H addrs0 ⋆ P) m := by
        rw [lkDelStackMem_eq_d hcap0] at hm0; fperm hm0
      obtain ⟨mR1, hm1Eq, hR1⟩ := sep_tighten_r (by fperm hm1 :
        ((lkRtMetaMem rt rm1 ⋆ array64 rm1.delStack ds1) ⋆ R1) m)
      have hDomA : ∀ ma, (lkRtMetaMem rt rm0 ⋆ array64 rm0.delStack (dsQ ++ d0 :: dsR0')) ma →
          ∀ k, k ∈ ma ↔ (∃ i < 48, k = (rt + 1552#64) + BitVec.ofNat 64 i) ∨
            (∃ i < 128, k = rm0.delStack + BitVec.ofNat 64 i) :=
        fun _ h => sep_dom_iff (fun _ hr => region_mem_iff (lkRtMetaMem_region48 hr))
          (fun _ ha => array64_len16_dom_d hlenAll ha) h
      have hDomB : ∀ mb, (lkRtMetaMem rt rm1 ⋆ array64 rm1.delStack ds1) mb →
          ∀ k, k ∈ mb ↔ (∃ i < 48, k = (rt + 1552#64) + BitVec.ofNat 64 i) ∨
            (∃ i < 128, k = rm0.delStack + BitVec.ofNat 64 i) :=
        fun _ h => sep_dom_iff (fun _ hr => region_mem_iff (lkRtMetaMem_region48 hr))
          (fun _ ha => by rw [hdsEq]; exact array64_len16_dom_d hlen1 ha) h
      have hDsArrEq : ds1 = dsQ ++ d0 :: dsR0' := by
        have ha1 : (array64 rm0.delStack ds1 ⋆ (lkRtMetaMem rt rm1 ⋆ R1)) m := by
          rw [hdsEq]; fperm hm1
        have ha0 : (array64 rm0.delStack (dsQ ++ d0 :: dsR0') ⋆
            (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
             region (rm0.delStack + 128#64) (dsC0 - 128) ⋆ lkHeapObjsMem H addrs0 ⋆ P)) m := by
          fperm hm0Flat
        have hArrDet : ∀ (a : BitVec 64) (xs ys : List (BitVec 64)) (Ra Rb : Mem 64 → Prop),
            xs.length = ys.length → (array64 a xs ⋆ Ra) m → (array64 a ys ⋆ Rb) m → xs = ys := by
          intro a xs; induction xs generalizing a with
          | nil => intro ys _ _ hl _ _; cases ys <;> simp at hl ⊢
          | cons x tx ih =>
            intro ys Ra Rb hl hxa hya
            cases ys with
            | nil => simp at hl
            | cons y ty =>
              rw [array64_cons] at hxa hya
              have hxy : x = y := sfCell64_agree (by fperm hxa) (by fperm hya)
              subst hxy; congr 1
              exact ih (a + 8#64) ty (cell64 a x ⋆ Ra) (cell64 a x ⋆ Rb)
                (by simp at hl; exact hl) (by fperm hxa) (by fperm hya)
        exact hArrDet rm0.delStack ds1 (dsQ ++ d0 :: dsR0') _ _ (by omega) ha1 ha0
      have hSetEq : ds1.set rm1.delLen c = (dsQ ++ [c]) ++ dsR0' := by
        rw [hDsArrEq, ← hdelLenEq, hd0]
        simp [List.set_append_right, List.append_assoc]
      have hRmUpdEq : lkRtMetaMem rt { rm1 with delLen := rm1.delLen + 1 } =
          lkRtMetaMem rt { rm0 with delLen := rm0.delLen + 1 } := by
        unfold lkRtMetaMem; dsimp only
        rw [← hRmEq.2.1, ← hRmEq.2.2.2.1, ← hRmEq.2.2.2.2.1, ← hRmEq.2.2.2.2.2.1,
          ← hRmEq.2.2.2.2.2.2, ← hdelLenEq]
      refine Or.inr ⟨rm1, ds1, Eq mR1, hlt1, hcap1, hlen1, by fperm hm1Eq, fun m' hm' => ?_⟩
      obtain ⟨mLeft, mBlk0, huL, hdL, hLeft, hBlk0⟩ := sep_iff.mp
        (by fperm hm0Flat :
          ((MultiHeapInv rt regs0 live0 ⋆ region (rm0.delStack + 128#64) (dsC0 - 128) ⋆
            lkHeapObjsMem H addrs0 ⋆ P) ⋆
           (lkRtMetaMem rt rm0 ⋆ array64 rm0.delStack (dsQ ++ d0 :: dsR0'))) m)
      obtain ⟨mBlk1, mR1', hu1, hd1, hBlk1, rfl⟩ := sep_iff.mp hm1Eq
      have hmLeftEq : mLeft = mR1 := by
        apply Std.ExtHashMap.ext_getElem?; intro k
        let domK := fun k => (∃ i < 48, k = (rt + 1552#64) + BitVec.ofNat 64 i) ∨
          (∃ i < 128, k = rm0.delStack + BitVec.ofNat 64 i)
        by_cases hk : domK k
        · have h0 : k ∈ mBlk0 := (hDomA mBlk0 hBlk0 k).mpr hk
          have h1 : k ∈ mBlk1 := (hDomB mBlk1 hBlk1 k).mpr hk
          have hnl : k ∉ mLeft := fun hl =>
            (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdL k)
              (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hl, h0⟩)
          have hnr : k ∉ mR1 := fun hr =>
            (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
              (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨h1, hr⟩)
          rw [Std.ExtHashMap.getElem?_eq_none hnl, Std.ExtHashMap.getElem?_eq_none hnr]
        · have h0 : k ∉ mBlk0 := fun h => hk ((hDomA mBlk0 hBlk0 k).mp h)
          have h1 : k ∉ mBlk1 := fun h => hk ((hDomB mBlk1 hBlk1 k).mp h)
          have hmA : m[k]? = mLeft[k]? := by
            rw [← huL, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
              Std.ExtHashMap.getElem?_eq_none h0, Option.none_or]
          have hmB : m[k]? = mR1[k]? := by
            rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
              Std.ExtHashMap.getElem?_eq_none h1, Option.or_none]
          exact hmA.symm.trans hmB
      subst hmLeftEq
      have hm'All : (MultiHeapInv rt regs0 live0 ⋆
          lkRtMetaMem rt { rm0 with delLen := rm0.delLen + 1 } ⋆
          lkDelStackMem { rm0 with delLen := rm0.delLen + 1 } (dsQ ++ [c]) dsR0' dsC0 ⋆
          lkHeapObjsMem H addrs0 ⋆ P) m' := by
        have t1 := sep_mono_r (fun _ hx => hx ▸ hLeft) (by fperm hm' :
          ((lkRtMetaMem rt { rm1 with delLen := rm1.delLen + 1 } ⋆
            array64 rm1.delStack (ds1.set rm1.delLen c)) ⋆ Eq mLeft) m')
        rw [hRmUpdEq, ← hdsEq, hSetEq] at t1
        rw [lkDelStackMem_eq_d (by dsimp only; exact hcap0)]
        dsimp only; fperm t1
      have hCore' : (LkLiveHeapExtCoreDel rt H (dsQ ++ [c]) ⋆ P) m' := by
        have h1 : ((MultiHeapInv rt regs0 live0 ⋆
            lkRtMetaMem rt { rm0 with delLen := rm0.delLen + 1 } ⋆
            lkDelStackMem { rm0 with delLen := rm0.delLen + 1 } (dsQ ++ [c]) dsR0' dsC0 ⋆
            lkHeapObjsMem H addrs0) ⋆ P) m' := by fperm hm'All
        exact sep_mono (fun _ hc =>
          ⟨regs0, live0, { rm0 with delLen := rm0.delLen + 1 }, addrs0, dsR0', dsC0,
           hnd, hdom, hwf, by dsimp only; simp [hd0], fun h => by dsimp only at h; omega,
           fun _ => ⟨hdsNe, by dsimp only; simp at hlenSum ⊢; omega, h128, hfit, hdsLive⟩, hc⟩) h1
      refine ⟨hk1 m' (sep_mono_r (fun _ h => h ▸ hR1) hm'), fun _ => ⟨hCore', ?_, ?_⟩⟩
      · exact fun bp hbp => ⟨regs0, live0,
          lkRtMetaMem rt { rm0 with delLen := rm0.delLen + 1 } ⋆
          lkDelStackMem { rm0 with delLen := rm0.delLen + 1 } (dsQ ++ [c]) dsR0' dsC0 ⋆
          lkHeapObjsMem H addrs0 ⋆ P, by fperm hm'All, hKept0 bp hbp⟩
      · intro q cq hq0 regs'1 live'1 R'1 hm'1
        have hEqL := extCoreDel_live_agree hCore' (by fperm hm'All :
          (MultiHeapInv rt regs0 live0 ⋆ _) m') hm'1
        rw [hEqL]; exact hq0 regs0 live0 _ hm0

/-- In-place non-freeing header decrement on `p ∈ H` (`o.hdr.rc > 1`): preserves
`SfLiveDecState` with `H' = H.insert p { o with hdr := lkDecRc1 o.hdr }` (`H ⊆_heap H'`),
`P`, `kept`, and `live` on every pointer! -/
private theorem sfLiveDec_decHdr_H {rt p : BitVec 64} {H Hpriv : LkHeapMap}
    {privAddrs : List (BitVec 64)} {Hq : LkHeapMap} {dsQ rest : List (BitVec 64)}
    {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m m' mR : Mem 64}
    {o : LkHeapObj} {oldH : LeanObjHdr}
    (st : SfLiveDecState rt H Hpriv privAddrs Hq dsQ (p :: rest) P kept m)
    (hpH : H p = some o) (hgt : 1 < o.hdr.rc.toNat) (hlt : o.hdr.rc.toNat < 2 ^ 31)
    (hmHdr : (LeanObjHdr.bytesRep.atPtr p oldH ⋆ Eq mR) m)
    (hmHdr' : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 oldH) ⋆ Eq mR) m') :
    let H' := H.insert p { o with hdr := lkDecRc1 o.hdr }
    H ⊆_heap H' ∧
    SfLiveDecState rt H' Hpriv privAddrs Hq dsQ rest P kept m' ∧
    ∀ q cq, (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
      ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m' → live1 q = some cq := by
  intro H'
  obtain ⟨mC, mRest, huC, hdC,
    ⟨regs0, live0, rm0, addrs0, dsR0, dsC0, hnd, hdom, hwf, hd0, hc0, hcp, hCoreM⟩, hRest⟩ :=
    sep_iff.mp (by fperm st.mem :
      (LkLiveHeapExtCoreDel rt H dsQ ⋆
        (lkHeapObjsMem Hpriv privAddrs ⋆ lkHeapObjsMem Hq dsQ ⋆ P)) m)
  have hpIn : p ∈ addrs0 := (hdom p).mp ⟨o, hpH⟩
  have hmSplit : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
      lkDelStackMem rm0 dsQ dsR0 dsC0 ⋆ o.pay.atPtr p o.cap ⋆
      lkHeapObjsMem (H.erase p) (addrs0.erase p) ⋆
      lkHeapObjsMem Hpriv privAddrs ⋆ lkHeapObjsMem Hq dsQ ⋆ P) ⋆
      LeanObjHdr.bytesRep.atPtr p o.hdr) m := by
    have t := sep_iff.mpr ⟨mC, mRest, huC, hdC, hCoreM, hRest⟩
    rw [lkHeapObjsMem_split_d hnd hpIn hpH] at t
    unfold LkHeapObj.atPtr at t; fperm t
  have hHdrEq : oldH = o.hdr := sfHdr_agree hmHdr (by fperm hmSplit)
  subst hHdrEq
  have hm'Flat : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
      lkDelStackMem rm0 dsQ dsR0 dsC0 ⋆ o.pay.atPtr p o.cap ⋆
      lkHeapObjsMem (H.erase p) (addrs0.erase p) ⋆
      lkHeapObjsMem Hpriv privAddrs ⋆ lkHeapObjsMem Hq dsQ ⋆ P) ⋆
      LeanObjHdr.bytesRep.atPtr p (lkDecRc1 o.hdr)) m' :=
    sep_cell64_replace hmSplit hmHdr hmHdr'
  have ⟨hrcSub, hrcNe, htagEq, hothEq, hcsEq⟩ := lkDecRc1_props_d hgt hlt
  have hCore' : (LkLiveHeapExtCoreDel rt H' dsQ ⋆
      (lkHeapObjsMem Hpriv privAddrs ⋆ lkHeapObjsMem Hq dsQ ⋆ P)) m' := by
    have hObjs' : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
        lkDelStackMem rm0 dsQ dsR0 dsC0 ⋆ lkHeapObjsMem H' addrs0) ⋆
        (lkHeapObjsMem Hpriv privAddrs ⋆ lkHeapObjsMem Hq dsQ ⋆ P)) m' := by
      rw [lkHeapObjsMem_update_d hnd hpIn hpH]; unfold LkHeapObj.atPtr; fperm hm'Flat
    refine sep_mono (fun _ hc => ⟨regs0, live0, rm0, addrs0, dsR0, dsC0, hnd, ?_, ?_,
      hd0, hc0, hcp, hc⟩) hObjs'
    · intro q; by_cases hqp : q = p
      · subst q; simp [H', LkHeapMap.insert, hpIn]
      · simp [H', LkHeapMap.insert, hqp, hdom q]
    · intro q oq hq
      by_cases hqp : q = p
      · subst q; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        have w := hwf p o hpH
        refine ⟨w.1, w.2.1, w.2.2.1, hrcNe, w.2.2.2.2.1, ?_, ?_, w.2.2.2.2.2.2.2⟩
        · cases hpy : o.pay with
          | ctor objs sc =>
            have hw0 := w.2.2.2.2.2.1; simp only [LkObjPayload.Wf, hpy] at hw0 ⊢
            rw [htagEq, hothEq]; exact hw0
          | string _ _ _ _ =>
            have hw0 := w.2.2.2.2.2.1; simp only [LkObjPayload.Wf, hpy] at hw0 ⊢
            rw [htagEq]; exact hw0
          | sarray _ _ _ =>
            have hw0 := w.2.2.2.2.2.1; simp only [LkObjPayload.Wf, hpy] at hw0 ⊢
            rw [htagEq, hothEq]; exact hw0
          | array _ _ | closure _ _ _ _ _ | thunk _ _ | task _ _ | ref _ =>
            have hw0 := w.2.2.2.2.2.1; simp only [LkObjPayload.Wf, hpy] at hw0 ⊢
            rw [htagEq]; exact hw0
          | external _ _ | mpz _ _ _ _ _ | promise _ =>
            have hw0 := w.2.2.2.2.2.1; simp only [LkObjPayload.Wf, hpy] at hw0 ⊢
            rw [htagEq]; exact hw0
        · intro objs sc hpy; have hw0 := w.2.2.2.2.2.2.1 objs sc hpy
          dsimp only at hw0 ⊢; rw [hcsEq]; exact hw0
      · simp only [H', LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q oq hq
  have hLivePres : ∀ q cq, (∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m →
      live1 q = some cq) →
      ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m' → live1 q = some cq := by
    intro q cq hq0 regs1 live1 R1 hm1
    have hEqL := extCoreDel_live_agree hCore' (by fperm hm'Flat :
      (MultiHeapInv rt regs0 live0 ⋆ _) m') hm1
    rw [hEqL]; exact hq0 regs0 live0 _ (by fperm hmSplit)
  have hCountDrop : ∀ q, (p :: rest).count q = (if p = q then 1 else 0) + rest.count q := by
    intro q; simp [List.count_cons, beq_iff_eq]; split <;> omega
  refine ⟨lkHeapLe_decShared_d hpH hgt hlt,
    { mem := by fperm hCore'
      own := fun bp hbp => by
        obtain ⟨regsB, liveB, RB, hmB, hlvB⟩ := st.own bp hbp
        refine ⟨regs0, live0, _, by fperm hm'Flat, ?_⟩
        exact hLivePres bp.2 (allocCap bp.1.toNat) (fun r1 l1 R1 h1 => by
          rw [extCoreDel_live_agree (by fperm st.mem) hmB h1]; exact hlvB)
          regs0 live0 _ (by fperm hm'Flat)
      disjP := st.disjP
      ndP := st.ndP
      ndQ := st.ndQ
      disjPQ := st.disjPQ
      domP := st.domP
      domQ := st.domQ
      objWf := fun q oq hqo =>
        let w := st.objWf q oq hqo
        ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
         w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1, hLivePres q oq.cap w.2.2.2.2.2.2.2.2.2⟩
      rcPriv := fun q oq hq => by
        have h0 := st.rcPriv q oq hq; rw [hCountDrop q] at h0; omega
      rcQueued := fun q oq hq => by
        have h0 := st.rcQueued q oq hq; rw [hCountDrop q] at h0; omega
      rcExt := fun q hq0 hqNs hqP hqQ hpos => by
        have hpos0 : 0 < (p :: rest).count q + sfPrivChildRefs Hpriv privAddrs q +
            sfPrivChildRefs Hq dsQ q := by rw [hCountDrop q]; omega
        obtain ⟨oq, hHq, hltQ, hlt31⟩ := st.rcExt q hq0 hqNs hqP hqQ hpos0
        by_cases hqp : q = p
        · subst q; rw [hpH] at hHq; injection hHq with eq; subst eq
          rw [hCountDrop p] at hltQ; simp only [↓reduceIte] at hltQ
          exact ⟨{ o with hdr := lkDecRc1 o.hdr }, by simp [H', LkHeapMap.insert],
            by rw [hrcSub]; omega, by rw [hrcSub]; omega⟩
        · rw [hCountDrop q] at hltQ; simp only [Ne.symm hqp, ↓reduceIte, Nat.zero_add] at hltQ
          exact ⟨oq, by simp [H', LkHeapMap.insert, hqp, hHq], hltQ, hlt31⟩ },
    hLivePres⟩

/-- In-place non-freeing header decrement on `p ∈ Hpriv` (`o.hdr.rc > 1`): preserves
`SfLiveDecState` with `H` unchanged, `Hpriv' = Hpriv.insert p { o with hdr := lkDecRc1 o.hdr }`,
`P`, `kept`, and `live` on every pointer! -/
private theorem sfLiveDec_decHdr_Hpriv {rt p : BitVec 64} {H Hpriv : LkHeapMap}
    {privAddrs : List (BitVec 64)} {Hq : LkHeapMap} {dsQ rest : List (BitVec 64)}
    {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m m' mR : Mem 64}
    {o : LkHeapObj} {oldH : LeanObjHdr}
    (st : SfLiveDecState rt H Hpriv privAddrs Hq dsQ (p :: rest) P kept m)
    (hpP : Hpriv p = some o) (hgt : 1 < o.hdr.rc.toNat) (hlt : o.hdr.rc.toNat < 2 ^ 31)
    (hmHdr : (LeanObjHdr.bytesRep.atPtr p oldH ⋆ Eq mR) m)
    (hmHdr' : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 oldH) ⋆ Eq mR) m') :
    let Hpriv' := Hpriv.insert p { o with hdr := lkDecRc1 o.hdr }
    SfLiveDecState rt H Hpriv' privAddrs Hq dsQ rest P kept m' ∧
    ∀ q cq, (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
      ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m' → live1 q = some cq := by
  intro Hpriv'
  have hpIn : p ∈ privAddrs := (st.domP p).mp ⟨o, hpP⟩
  obtain ⟨mC, mRest, huC, hdC,
    ⟨regs0, live0, rm0, addrs0, dsR0, dsC0, hnd, hdom, hwf, hd0, hc0, hcp, hCoreM⟩, hRest⟩ :=
    sep_iff.mp (by fperm st.mem :
      (LkLiveHeapExtCoreDel rt H dsQ ⋆
        (lkHeapObjsMem Hpriv privAddrs ⋆ lkHeapObjsMem Hq dsQ ⋆ P)) m)
  have hmSplit : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
      lkDelStackMem rm0 dsQ dsR0 dsC0 ⋆ lkHeapObjsMem H addrs0 ⋆ o.pay.atPtr p o.cap ⋆
      lkHeapObjsMem (Hpriv.erase p) (privAddrs.erase p) ⋆ lkHeapObjsMem Hq dsQ ⋆ P) ⋆
      LeanObjHdr.bytesRep.atPtr p o.hdr) m := by
    have t := sep_iff.mpr ⟨mC, mRest, huC, hdC, hCoreM, hRest⟩
    rw [lkHeapObjsMem_split_d st.ndP hpIn hpP] at t
    unfold LkHeapObj.atPtr at t; fperm t
  have hHdrEq : oldH = o.hdr := sfHdr_agree hmHdr (by fperm hmSplit)
  subst hHdrEq
  have hm'Flat : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
      lkDelStackMem rm0 dsQ dsR0 dsC0 ⋆ lkHeapObjsMem H addrs0 ⋆ o.pay.atPtr p o.cap ⋆
      lkHeapObjsMem (Hpriv.erase p) (privAddrs.erase p) ⋆ lkHeapObjsMem Hq dsQ ⋆ P) ⋆
      LeanObjHdr.bytesRep.atPtr p (lkDecRc1 o.hdr)) m' :=
    sep_cell64_replace hmSplit hmHdr hmHdr'
  have ⟨hrcSub, hrcNe, htagEq, hothEq, _⟩ := lkDecRc1_props_d hgt hlt
  have hMem' : (LkLiveHeapExtCoreDel rt H dsQ ⋆ lkHeapObjsMem Hpriv' privAddrs ⋆
      lkHeapObjsMem Hq dsQ ⋆ P) m' := by
    have hObjs' : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
        lkDelStackMem rm0 dsQ dsR0 dsC0 ⋆ lkHeapObjsMem H addrs0) ⋆
        (lkHeapObjsMem Hpriv' privAddrs ⋆ lkHeapObjsMem Hq dsQ ⋆ P)) m' := by
      rw [lkHeapObjsMem_update_d st.ndP hpIn hpP]; unfold LkHeapObj.atPtr; fperm hm'Flat
    have t := sep_mono (P' := LkLiveHeapExtCoreDel rt H dsQ)
      (fun _ hc => ⟨regs0, live0, rm0, addrs0, dsR0, dsC0, hnd, hdom, hwf, hd0, hc0, hcp, hc⟩)
      hObjs'
    fperm t
  have hLivePres : ∀ q cq, (∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m →
      live1 q = some cq) →
      ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m' → live1 q = some cq := by
    intro q cq hq0 regs1 live1 R1 hm1
    have hEqL := extCoreDel_live_agree (by fperm hMem') (by fperm hm'Flat :
      (MultiHeapInv rt regs0 live0 ⋆ _) m') hm1
    rw [hEqL]; exact hq0 regs0 live0 _ (by fperm hmSplit)
  have hCountDrop : ∀ q, (p :: rest).count q = (if p = q then 1 else 0) + rest.count q := by
    intro q; simp [List.count_cons, beq_iff_eq]; split <;> omega
  have hChildEq : ∀ q, sfPrivChildRefs Hpriv' privAddrs q = sfPrivChildRefs Hpriv privAddrs q :=
    fun q => sfPrivChildRefs_update_hdr_d st.ndP hpIn hpP
  refine ⟨
    { mem := hMem'
      own := fun bp hbp => by
        obtain ⟨regsB, liveB, RB, hmB, hlvB⟩ := st.own bp hbp
        refine ⟨regs0, live0, _, by fperm hm'Flat, ?_⟩
        exact hLivePres bp.2 (allocCap bp.1.toNat) (fun r0 l0 R0 h0 => by
          rw [extCoreDel_live_agree (by fperm st.mem) hmB h0]; exact hlvB)
          regs0 live0 _ (by fperm hm'Flat)
      disjP := st.disjP
      ndP := st.ndP
      ndQ := st.ndQ
      disjPQ := fun q => by
        by_cases hqp : q = p
        · subst q; right; rcases st.disjPQ p with h | h
          · rw [hpP] at h; cases h
          · exact h
        · rcases st.disjPQ q with h | h
          · exact Or.inl (by simp [Hpriv', LkHeapMap.insert, hqp, h])
          · exact Or.inr h
      domP := fun q => by
        by_cases hqp : q = p
        · subst q; simp [Hpriv', LkHeapMap.insert, hpIn]
        · simp [Hpriv', LkHeapMap.insert, hqp, st.domP q]
      domQ := st.domQ
      objWf := fun q oq hqo => by
        rcases hqo with hqP | hqQ
        · by_cases hqp : q = p
          · subst q; simp only [Hpriv', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hqP
            subst hqP
            have w := st.objWf p o (Or.inl hpP)
            refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, hrcNe,
              by dsimp only; rw [hrcSub]; omega, ?_,
              w.2.2.2.2.2.2.2.2.1, hLivePres p o.cap w.2.2.2.2.2.2.2.2.2⟩
            cases hpy : o.pay with
            | ctor objs sc =>
              have hw0 := w.2.2.2.2.2.2.2.1; simp only [LkObjPayload.Wf, hpy] at hw0 ⊢
              rw [htagEq, hothEq]; exact hw0
            | string _ _ _ _ =>
              have hw0 := w.2.2.2.2.2.2.2.1; simp only [LkObjPayload.Wf, hpy] at hw0 ⊢
              rw [htagEq]; exact hw0
            | sarray _ _ _ =>
              have hw0 := w.2.2.2.2.2.2.2.1; simp only [LkObjPayload.Wf, hpy] at hw0 ⊢
              rw [htagEq, hothEq]; exact hw0
            | array _ _ | closure _ _ _ _ _ | thunk _ _ | task _ _ | ref _ =>
              have hw0 := w.2.2.2.2.2.2.2.1; simp only [LkObjPayload.Wf, hpy] at hw0 ⊢
              rw [htagEq]; exact hw0
            | external _ _ | mpz _ _ _ _ _ | promise _ =>
              have hw0 := w.2.2.2.2.2.2.2.1; simp only [LkObjPayload.Wf, hpy] at hw0 ⊢
              rw [htagEq]; exact hw0
          · simp only [Hpriv', LkHeapMap.insert, hqp, ↓reduceIte] at hqP
            have w := st.objWf q oq (Or.inl hqP)
            exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
              w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1, hLivePres q oq.cap w.2.2.2.2.2.2.2.2.2⟩
        · have w := st.objWf q oq (Or.inr hqQ)
          exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
            w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1, hLivePres q oq.cap w.2.2.2.2.2.2.2.2.2⟩
      rcPriv := fun q oq hq => by
        rw [hChildEq q]
        by_cases hqp : q = p
        · subst q; simp only [Hpriv', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq
          have h0 := st.rcPriv p o hpP; rw [hCountDrop p] at h0; simp only [↓reduceIte] at h0
          dsimp only; rw [hrcSub]; omega
        · simp only [Hpriv', LkHeapMap.insert, hqp, ↓reduceIte] at hq
          have h0 := st.rcPriv q oq hq; rw [hCountDrop q] at h0; omega
      rcQueued := fun q oq hq => by
        rw [hChildEq q]; have h0 := st.rcQueued q oq hq; rw [hCountDrop q] at h0; omega
      rcExt := fun q hq0 hqNs hqP hqQ hpos => by
        rw [hChildEq q] at hpos ⊢
        have hqp : q ≠ p := fun h => by subst h; simp [Hpriv', LkHeapMap.insert] at hqP
        simp only [Hpriv', LkHeapMap.insert, hqp, ↓reduceIte] at hqP
        have hpos0 : 0 < (p :: rest).count q + sfPrivChildRefs Hpriv privAddrs q +
            sfPrivChildRefs Hq dsQ q := by rw [hCountDrop q]; omega
        obtain ⟨oq, hHq, hltQ, hlt31⟩ := st.rcExt q hq0 hqNs hqP hqQ hpos0
        rw [hCountDrop q] at hltQ; simp only [Ne.symm hqp, ↓reduceIte, Nat.zero_add] at hltQ
        exact ⟨oq, hHq, hltQ, hlt31⟩ },
    hLivePres⟩

private theorem sfLiveDec_dropScalar {rt p : BitVec 64} {H Hpriv : LkHeapMap}
    {privAddrs : List (BitVec 64)} {Hq : LkHeapMap} {dsQ rest : List (BitVec 64)}
    {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64}
    (hsc : p = 0#64 ∨ isTaggedScalar p = true)
    (st : SfLiveDecState rt H Hpriv privAddrs Hq dsQ (p :: rest) P kept m) :
    SfLiveDecState rt H Hpriv privAddrs Hq dsQ rest P kept m := by
  have hCountDrop : ∀ q, (p :: rest).count q = (if p = q then 1 else 0) + rest.count q := by
    intro q; simp [List.count_cons, beq_iff_eq]; split <;> omega
  exact
    { mem := st.mem, own := st.own, disjP := st.disjP, ndP := st.ndP, ndQ := st.ndQ,
      disjPQ := st.disjPQ, domP := st.domP, domQ := st.domQ, objWf := st.objWf,
      rcPriv := fun q oq hq => by have h0 := st.rcPriv q oq hq; rw [hCountDrop q] at h0; omega,
      rcQueued := fun q oq hq => by have h0 := st.rcQueued q oq hq; rw [hCountDrop q] at h0; omega,
      rcExt := fun q hq0 hqNs hqP hqQ hpos => by
        have hqp : p ≠ q := by
          intro h; subst h
          rcases hsc with rfl | ht
          · exact hq0 rfl
          · rw [hqNs] at ht; cases ht
        have hpos0 : 0 < (p :: rest).count q + sfPrivChildRefs Hpriv privAddrs q +
            sfPrivChildRefs Hq dsQ q := by rw [hCountDrop q]; omega
        obtain ⟨oq, hHq, hltQ, hlt31⟩ := st.rcExt q hq0 hqNs hqP hqQ hpos0
        rw [hCountDrop q, ite_eq_right hqp, Nat.zero_add] at hltQ
        exact ⟨oq, hHq, hltQ, hlt31⟩ }

private theorem sfDecChildGenSpec_pres_live {rt c : BitVec 64} {H Hpriv : LkHeapMap}
    {privAddrs : List (BitVec 64)} {Hq : LkHeapMap} {dsQ rest : List (BitVec 64)}
    {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post [i64]}
    (st : SfLiveDecState rt H Hpriv privAddrs Hq dsQ (c :: rest) P kept m)
    (hDC : sfDecChildGenSpec (rt, c, ()) m Q (fun _ _ _ _ => False)) :
    sfDecChildGenSpec (rt, c, ()) m
      (fun (ok, ()) m1 => Q (ok, ()) m1 ∧
        (ok = 1#64 →
          ∃ H' Hpriv' privAddrs' Hq' dsQ',
            H ⊆_heap H' ∧
            SfLiveDecState rt H' Hpriv' privAddrs' Hq' dsQ' rest P kept m1 ∧
            ∀ q cq, (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
              ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m1 → live1 q = some cq))
      (fun _ _ _ _ => False) := by
  dsimp only [sfDecChildGenSpec] at hDC ⊢
  by_cases hsc : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left hsc] at hDC ⊢
    exact ⟨hDC, fun _ => ⟨H, Hpriv, privAddrs, Hq, dsQ, lkHeapLe_refl_d H,
      sfLiveDec_dropScalar hsc st, fun _ _ hq0 _ _ _ h1 => hq0 _ _ _ h1⟩⟩
  · rw [ite_eq_right hsc] at hDC ⊢
    have ⟨hc0, hcNst⟩ := not_or.mp hsc
    have hcNs : isTaggedScalar c = false := Bool.eq_false_iff.mpr hcNst
    rcases hDC with ⟨hdr, R, hmHdr, hbr⟩
    have hCountPos : 0 < (c :: rest).count c + sfPrivChildRefs Hpriv privAddrs c +
        sfPrivChildRefs Hq dsQ c := by rw [List.count_cons_self]; omega
    have hNotQ : Hq c = none := by
      cases hqc : Hq c with
      | none => rfl
      | some oQ => have := st.rcQueued c oQ hqc; omega
    by_cases h1 : hdr.rc = 1#32
    · rw [ite_eq_left h1] at hbr
      cases hcP : Hpriv c with
      | none =>
        exfalso
        obtain ⟨oH, hHc, hltC, _⟩ := st.rcExt c hc0 hcNs hcP hNotQ hCountPos
        obtain ⟨mC, mRest, huC, hdC,
          ⟨regs0, live0, rm0, addrs0, dsR0, dsC0, hnd, hdom, _, _, _, _, hCoreM⟩, hRest⟩ :=
          sep_iff.mp (by fperm st.mem : (LkLiveHeapExtCoreDel rt H dsQ ⋆ _) m)
        obtain ⟨Rh, hmH⟩ : ∃ R, (LeanObjHdr.bytesRep.atPtr c oH.hdr ⋆ R) m := by
          have t := sep_iff.mpr ⟨mC, mRest, huC, hdC, hCoreM, hRest⟩
          rw [lkHeapObjsMem_split_d hnd ((hdom c).mp ⟨oH, hHc⟩) hHc] at t
          unfold LkHeapObj.atPtr at t; exact ⟨_, by fperm t⟩
        have hEq := sfHdr_agree hmHdr hmH
        rw [hEq] at h1; rw [h1] at hltC; simp at hltC
      | some oC =>
        have hcIn : c ∈ privAddrs := (st.domP c).mp ⟨oC, hcP⟩
        obtain ⟨Rc, hmC⟩ : ∃ R, (LeanObjHdr.bytesRep.atPtr c oC.hdr ⋆ R) m := by
          have t := st.mem
          rw [lkHeapObjsMem_split_d st.ndP hcIn hcP] at t
          unfold LkHeapObj.atPtr at t; exact ⟨_, by fperm t⟩
        have hEq := sfHdr_agree hmHdr hmC
        have hrc1 : oC.hdr.rc = 1#32 := hEq ▸ h1
        have hTot1 : (c :: rest).count c + sfPrivChildRefs Hpriv privAddrs c +
            sfPrivChildRefs Hq dsQ c ≤ 1 := by
          have := st.rcPriv c oC hcP; rwa [hrc1] at this
        have hRestZero : rest.count c = 0 ∧ sfPrivChildRefs Hpriv privAddrs c = 0 ∧
            sfPrivChildRefs Hq dsQ c = 0 := by
          rw [List.count_cons_self] at hTot1; omega
        have hPush := sfLiveExtCoreDel_push_pres
          (P := lkHeapObjsMem Hpriv privAddrs ⋆ lkHeapObjsMem Hq dsQ ⋆ P)
          (by fperm st.mem) st.own hbr
        refine ⟨hdr, R, hmHdr, ?_⟩
        rw [ite_eq_left h1]
        refine sfDelPushGenSpec_mono _ _ _ _ _ _ hPush fun ⟨ok, ⟨⟩⟩ m1 ⟨⟨hok, hq1⟩, hPost⟩ =>
          ⟨hok, hq1, fun _ => ?_⟩
        obtain ⟨hCore1, hOwn1, hLive1⟩ := hPost hok
        let Hpriv' := Hpriv.erase c
        let privAddrs' := privAddrs.erase c
        let Hq' := Hq.insert c oC
        let dsQ' := dsQ ++ [c]
        have hcNotQ : c ∉ dsQ := fun hin => by
          obtain ⟨o0, ho0⟩ := (st.domQ c).mpr hin; rw [hNotQ] at ho0; cases ho0
        have hObjsMove : (lkHeapObjsMem Hpriv privAddrs ⋆ lkHeapObjsMem Hq dsQ) =
            (lkHeapObjsMem Hpriv' privAddrs' ⋆ lkHeapObjsMem Hq' dsQ') := by
          rw [lkHeapObjsMem_split_d st.ndP hcIn hcP]
          have hqEq : lkHeapObjsMem Hq' dsQ' = (lkHeapObjsMem Hq dsQ ⋆ oC.atPtr c) := by
            rw [lkHeapObjsMem_append_d]
            congr 1
            · exact lkHeapObjsMem_eq_on_d fun x hx => by
                have hxc : x ≠ c := fun h => hcNotQ (h ▸ hx)
                simp [Hq', LkHeapMap.insert, hxc]
            · change (match Hq' c with | some o => o.atPtr c | none => fun _ => False) ⋆ emp = _
              rw [show Hq' c = some oC by simp [Hq', LkHeapMap.insert], sep_emp]
          rw [hqEq]; ac_rfl
        have hChildSum : ∀ q, sfPrivChildRefs Hpriv' privAddrs' q + sfPrivChildRefs Hq' dsQ' q =
            sfPrivChildRefs Hpriv privAddrs q + sfPrivChildRefs Hq dsQ q := by
          intro q
          rw [sfPrivChildRefs_split_d st.ndP hcIn hcP]
          have hqCh : sfPrivChildRefs Hq' dsQ' q =
              sfPrivChildRefs Hq dsQ q + oC.pay.children.count q := by
            rw [sfPrivChildRefs_append_d]
            congr 1
            · exact sfPrivChildRefs_eq_on_d fun x hx => by
                have hxc : x ≠ c := fun h => hcNotQ (h ▸ hx)
                simp [Hq', LkHeapMap.insert, hxc]
            · simp [sfPrivChildRefs, show Hq' c = some oC by simp [Hq', LkHeapMap.insert]]
          rw [hqCh]; dsimp only [Hpriv', privAddrs']; omega
        have hCountDrop : ∀ q, (c :: rest).count q = (if c = q then 1 else 0) + rest.count q := by
          intro q; simp [List.count_cons, beq_iff_eq]; split <;> omega
        refine ⟨H, Hpriv', privAddrs', Hq', dsQ', lkHeapLe_refl_d H,
          { mem := by
              have t : (LkLiveHeapExtCoreDel rt H dsQ' ⋆
                  (lkHeapObjsMem Hpriv privAddrs ⋆ lkHeapObjsMem Hq dsQ) ⋆ P) m1 := by fperm hCore1
              rw [hObjsMove] at t; fperm t
            own := hOwn1
            disjP := st.disjP
            ndP := st.ndP.erase c
            ndQ := List.nodup_append.mpr ⟨st.ndQ, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
              fun x hx y hy => by
                simp only [List.mem_singleton] at hy; subst hy; exact fun h => hcNotQ (h ▸ hx)⟩
            disjPQ := fun q => by
              by_cases hqc : q = c
              · subst q; exact Or.inl (by simp [Hpriv', LkHeapMap.erase])
              · rcases st.disjPQ q with h | h
                · exact Or.inl (by simp [Hpriv', LkHeapMap.erase, hqc, h])
                · exact Or.inr (by simp [Hq', LkHeapMap.insert, hqc, h])
            domP := fun q => by
              rw [list_mem_erase_iff_d st.ndP, ← st.domP q]
              by_cases hqc : q = c
              · subst q; simp [Hpriv', LkHeapMap.erase]
              · simp [Hpriv', LkHeapMap.erase, hqc]
            domQ := fun q => by
              by_cases hqc : q = c
              · subst q; simp [Hq', dsQ', LkHeapMap.insert]
              · simp [Hq', dsQ', LkHeapMap.insert, hqc, st.domQ q]
            objWf := fun q oq hqo => by
              have hOld : Hpriv q = some oq ∨ Hq q = some oq := by
                rcases hqo with hP | hQ
                · by_cases hqc : q = c
                  · subst q; simp [Hpriv', LkHeapMap.erase] at hP
                  · simp [Hpriv', LkHeapMap.erase, hqc] at hP; exact Or.inl hP
                · by_cases hqc : q = c
                  · subst q; simp [Hq', LkHeapMap.insert] at hQ; subst hQ; exact Or.inl hcP
                  · simp [Hq', LkHeapMap.insert, hqc] at hQ; exact Or.inr hQ
              have w := st.objWf q oq hOld
              exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
                w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
                hLive1 q oq.cap w.2.2.2.2.2.2.2.2.2⟩
            rcPriv := fun q oq hq => by
              have hqc : q ≠ c := fun h => by subst h; simp [Hpriv', LkHeapMap.erase] at hq
              simp only [Hpriv', LkHeapMap.erase, hqc, ↓reduceIte] at hq
              have h0 := st.rcPriv q oq hq; rw [hCountDrop q] at h0; have := hChildSum q; omega
            rcQueued := fun q oq hq => by
              by_cases hqc : q = c
              · subst q; have := hChildSum c; omega
              · simp only [Hq', LkHeapMap.insert, hqc, ↓reduceIte] at hq
                have h0 := st.rcQueued q oq hq; rw [hCountDrop q] at h0; have := hChildSum q; omega
            rcExt := fun q hq0 hqNs hqP hqQ hpos => by
              have hqc : q ≠ c := fun h => by subst h; simp [Hq', LkHeapMap.insert] at hqQ
              simp only [Hpriv', LkHeapMap.erase, hqc, ↓reduceIte] at hqP
              simp only [Hq', LkHeapMap.insert, hqc, ↓reduceIte] at hqQ
              have hcs := hChildSum q
              have hpos0 : 0 < (c :: rest).count q + sfPrivChildRefs Hpriv privAddrs q +
                  sfPrivChildRefs Hq dsQ q := by rw [hCountDrop q]; omega
              obtain ⟨oq, hHq, hltQ, hlt31⟩ := st.rcExt q hq0 hqNs hqP hqQ hpos0
              rw [hCountDrop q, ite_eq_right (Ne.symm hqc), Nat.zero_add] at hltQ
              exact ⟨oq, hHq, by omega, hlt31⟩ },
          hLive1⟩
    · rw [ite_eq_right h1] at hbr
      rcases hbr with ⟨hgt1, hlt31, hk⟩
      obtain ⟨mR, hmHdrEq, hRm⟩ := sep_tighten_r hmHdr
      refine ⟨hdr, Eq mR, hmHdrEq, ?_⟩
      rw [ite_eq_right h1]
      refine ⟨hgt1, hlt31, fun m1 hm1 => ⟨hk m1 (sep_mono_r (fun _ h => h ▸ hRm) hm1), fun _ => ?_⟩⟩
      cases hcP : Hpriv c with
      | some oC =>
        have hcIn : c ∈ privAddrs := (st.domP c).mp ⟨oC, hcP⟩
        obtain ⟨Rc, hmC⟩ : ∃ R, (LeanObjHdr.bytesRep.atPtr c oC.hdr ⋆ R) m := by
          have t := st.mem; rw [lkHeapObjsMem_split_d st.ndP hcIn hcP] at t
          unfold LkHeapObj.atPtr at t; exact ⟨_, by fperm t⟩
        have hEq := sfHdr_agree hmHdr hmC
        obtain ⟨st1, hLive1⟩ := sfLiveDec_decHdr_Hpriv st hcP (hEq ▸ hgt1) (hEq ▸ hlt31) hmHdrEq hm1
        exact ⟨H, _, privAddrs, Hq, dsQ, lkHeapLe_refl_d H, st1, hLive1⟩
      | none =>
        obtain ⟨oH, hHc, hltC, hltH31⟩ := st.rcExt c hc0 hcNs hcP hNotQ hCountPos
        obtain ⟨hLe1, st1, hLive1⟩ := sfLiveDec_decHdr_H st hHc (by omega) hltH31 hmHdrEq hm1
        exact ⟨_, Hpriv, privAddrs, Hq, dsQ, hLe1, st1, hLive1⟩

private theorem sfDropChildrenLoopSpec_pres_live {rt cur : BitVec 64} {objs : List (BitVec 64)}
    {oTail : Mem 64 → Prop} :
    ∀ {idx : Nat} {cs objsRem : List (BitVec 64)} {H Hpriv : LkHeapMap}
      {privAddrs : List (BitVec 64)} {Hq : LkHeapMap} {dsQ rest : List (BitVec 64)}
      {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post [i64]},
      cs.length = objsRem.length →
      idx + objsRem.length = objs.length →
      objs.length * 8 ≤ 2 ^ 64 →
      SfLiveDecState rt H Hpriv privAddrs Hq dsQ (objsRem ++ rest)
        (array64 (cur + 8#64) (List.replicate idx 1#64 ++ objsRem) ⋆ oTail ⋆ P) kept m →
      sfDropChildrenLoopSpec rt cur idx cs m Q →
      sfDropChildrenLoopSpec rt cur idx cs m
        (fun (ok, ()) m1 => Q (ok, ()) m1 ∧
          (ok = 1#64 →
            ∃ H' Hpriv' privAddrs' Hq' dsQ',
              H ⊆_heap H' ∧
              SfLiveDecState rt H' Hpriv' privAddrs' Hq' dsQ' rest
                (array64 (cur + 8#64) (List.replicate objs.length 1#64) ⋆ oTail ⋆ P) kept m1 ∧
              ∀ q cq, (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
                ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m1 → live1 q = some cq))
  | idx, [], [], H, Hpriv, privAddrs, Hq, dsQ, rest, P, kept, m, Q, _, hsum, _, st, hlp => by
    simp only [List.length_nil, Nat.add_zero] at hsum; subst hsum
    simp only [List.nil_append, List.append_nil] at st
    exact ⟨hlp, fun _ => ⟨H, Hpriv, privAddrs, Hq, dsQ, lkHeapLe_refl_d H, st,
      fun _ _ hq0 _ _ _ h1 => hq0 _ _ _ h1⟩⟩
  | _, [], _ :: _, _, _, _, _, _, _, _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | idx, c :: csRest, y :: yRest, H, Hpriv, privAddrs, Hq, dsQ, rest, P, kept, m, Q,
      hlen, hsum, hfit, st, hlp => by
    rcases hlp with ⟨⟨R0, hCell0⟩, hStep⟩
    have hLenArr : (List.replicate idx 1#64 ++ y :: yRest).length = objs.length := by
      simp at hsum ⊢; omega
    have hiLt : idx < (List.replicate idx 1#64 ++ y :: yRest).length := by
      rw [hLenArr]; simp at hsum; omega
    have hElemEq : (List.replicate idx 1#64 ++ y :: yRest)[idx]'hiLt = y := by simp
    have hcy : c = y := by
      have hmSt := st.mem
      obtain ⟨Ra0, hArr0⟩ :
          ∃ Ra, (array64 (cur + 8#64) (List.replicate idx 1#64 ++ y :: yRest) ⋆ Ra) m := by
        framecalc using hmSt
      have hSp0 := sf_array64_split_idx hiLt (by rw [hLenArr]; exact hfit) hArr0
      rw [hElemEq] at hSp0
      exact sfCell64_agree hCell0 (by fperm hSp0)
    subst hcy
    have hDC := sfDecChildGenSpec_pres_live (c := c) (rest := yRest ++ rest) st hStep
    refine ⟨⟨R0, hCell0⟩, sfDecChildGenSpec_mono _ _ _ _ _ _ hDC
      fun ⟨ok, ⟨⟩⟩ m1 ⟨⟨hok, R1, hm1, hk2⟩, hPost⟩ => ?_⟩
    obtain ⟨H1, Hpriv1, privAddrs1, Hq1, dsQ1, hLe1, st1, hLive1⟩ := hPost hok
    obtain ⟨mR1, hm1Eq, hR1⟩ := sep_tighten_r hm1
    refine ⟨hok, Eq mR1, hm1Eq, fun m2 hm2 => ?_⟩
    have hSetEq : (List.replicate idx 1#64 ++ c :: yRest).set idx 1#64 =
        List.replicate (idx + 1) 1#64 ++ yRest := by
      have hAux : ∀ k (v x : BitVec 64) tl,
          (List.replicate k v ++ x :: tl).set k v = List.replicate (k + 1) v ++ tl := by
        intro k; induction k with
        | zero => intro _ _ _; rfl
        | succ k ih =>
          intro v x tl
          simp only [List.replicate_succ, List.cons_append, List.set_cons_succ, ih]
      exact hAux idx 1#64 c yRest
    obtain ⟨mC1, mRest1, huC1, hdC1,
      ⟨regs1, live1, rm1, addrs1, dsR1, dsC1, hnd1, hdom1, hwf1, hd1, hc1, hcp1, hCoreM1⟩,
      hRest1⟩ :=
      sep_iff.mp (by fperm st1.mem :
        (LkLiveHeapExtCoreDel rt H1 dsQ1 ⋆ (lkHeapObjsMem Hpriv1 privAddrs1 ⋆
          lkHeapObjsMem Hq1 dsQ1 ⋆ array64 (cur + 8#64) (List.replicate idx 1#64 ++ c :: yRest) ⋆
          oTail ⋆ P)) m1)
    have hm1Arr : (array64 (cur + 8#64) (List.replicate idx 1#64 ++ c :: yRest) ⋆
        (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆ lkDelStackMem rm1 dsQ1 dsR1 dsC1 ⋆
         lkHeapObjsMem H1 addrs1 ⋆ lkHeapObjsMem Hpriv1 privAddrs1 ⋆
         lkHeapObjsMem Hq1 dsQ1 ⋆ oTail ⋆ P)) m1 := by
      have t := sep_iff.mpr ⟨mC1, mRest1, huC1, hdC1, hCoreM1, hRest1⟩; fperm t
    have hSp := sf_array64_split_idx hiLt (by rw [hLenArr]; exact hfit) hm1Arr
    rw [hElemEq] at hSp
    have hm2Sp := sep_cell64_replace (by fperm hSp) hm1Eq hm2
    have hm2Arr := sf_array64_merge_idx hiLt (by rw [hLenArr]; exact hfit) (v := 1#64)
      (by fperm hm2Sp)
    rw [hSetEq] at hm2Arr
    have hCore2 : (LkLiveHeapExtCoreDel rt H1 dsQ1 ⋆ lkHeapObjsMem Hpriv1 privAddrs1 ⋆
        lkHeapObjsMem Hq1 dsQ1 ⋆
        (array64 (cur + 8#64) (List.replicate (idx + 1) 1#64 ++ yRest) ⋆ oTail ⋆ P)) m2 := by
      have h1 : ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆
          lkDelStackMem rm1 dsQ1 dsR1 dsC1 ⋆ lkHeapObjsMem H1 addrs1) ⋆
          (lkHeapObjsMem Hpriv1 privAddrs1 ⋆ lkHeapObjsMem Hq1 dsQ1 ⋆
           array64 (cur + 8#64) (List.replicate (idx + 1) 1#64 ++ yRest) ⋆ oTail ⋆ P)) m2 := by
        fperm hm2Arr
      have t := sep_mono (P' := LkLiveHeapExtCoreDel rt H1 dsQ1)
        (fun _ hc => ⟨regs1, live1, rm1, addrs1, dsR1, dsC1, hnd1, hdom1, hwf1, hd1, hc1, hcp1, hc⟩)
        h1
      fperm t
    have hLive12 : ∀ q cq, (∀ regsA liveA RA, (MultiHeapInv rt regsA liveA ⋆ RA) m1 →
        liveA q = some cq) →
        ∀ regsB liveB RB, (MultiHeapInv rt regsB liveB ⋆ RB) m2 → liveB q = some cq := by
      intro q cq hq1 regsB liveB RB hm2B
      have hEqL := extCoreDel_live_agree (by fperm hCore2) (by fperm hm2Arr :
        (MultiHeapInv rt regs1 live1 ⋆ _) m2) hm2B
      rw [hEqL]; exact hq1 regs1 live1 _ (by fperm hm1Arr)
    have hDisj2 : ∀ bp ∈ kept, ∀ mP,
        (array64 (cur + 8#64) (List.replicate (idx + 1) 1#64 ++ yRest) ⋆ oTail ⋆ P) mP →
        bp.2 ∈ mP := by
      intro bp hbp mP hmP
      have hbpOld := st1.disjP bp hbp
      have hSubDom : ∀ m1a m2a,
          (array64 (cur + 8#64) (List.replicate idx 1#64 ++ c :: yRest)) m1a →
          (array64 (cur + 8#64) (List.replicate (idx + 1) 1#64 ++ yRest)) m2a →
          ∀ k, k ∈ m1a ↔ k ∈ m2a := fun _ _ ha1 ha2 k => by
        have r1 := array64_to_region (by rw [hLenArr]; omega) ha1
        have r2 := array64_to_region (by simp at hsum ⊢; omega) ha2
        rw [hLenArr] at r1
        rw [show (List.replicate (idx + 1) 1#64 ++ yRest).length = objs.length by
          simp at hsum ⊢; omega] at r2
        exact (region_mem_iff r1 k).trans (region_mem_iff r2 k).symm
      obtain ⟨mArr, mTp, huTp, hdTp, hArr2, hTp⟩ := sep_iff.mp
        (by fperm hmP : (array64 (cur + 8#64) (List.replicate (idx + 1) 1#64 ++ yRest) ⋆
          (oTail ⋆ P)) mP)
      by_cases hInArr : bp.2 ∈ mArr
      · rw [← huTp, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl hInArr
      · obtain ⟨mArr1, _, _, _, hArr1, _⟩ := sep_iff.mp hm1Arr
        have hDisj1 : mArr1.inter mTp = ∅ := by
          rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
          rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
          have hk2 : k ∈ mArr := (hSubDom mArr1 mArr hArr1 hArr2 k).mp hk.1
          exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdTp k)
            (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk2, hk.2⟩)
        have hInOld : bp.2 ∈ mArr1.union mTp := hbpOld (mArr1.union mTp)
          (by have t := sep_iff.mpr ⟨mArr1, mTp, rfl, hDisj1, hArr1, hTp⟩; fperm t)
        rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hInOld
        rcases hInOld with hA | hT
        · exact absurd ((hSubDom mArr1 mArr hArr1 hArr2 bp.2).mp hA) hInArr
        · rw [← huTp, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inr hT
    have st2 : SfLiveDecState rt H1 Hpriv1 privAddrs1 Hq1 dsQ1 (yRest ++ rest)
        (array64 (cur + 8#64) (List.replicate (idx + 1) 1#64 ++ yRest) ⋆ oTail ⋆ P) kept m2 :=
      { mem := hCore2
        own := fun bp hbp => by
          obtain ⟨regsB, liveB, RB, hmB, hlvB⟩ := st1.own bp hbp
          exact ⟨regs1, live1, _, by fperm hm2Arr,
            hLive12 bp.2 (allocCap bp.1.toNat) (fun r0 l0 R0 h0 => by
              rw [extCoreDel_live_agree (by fperm st1.mem) hmB h0]; exact hlvB)
              regs1 live1 _ (by fperm hm2Arr)⟩
        disjP := hDisj2
        ndP := st1.ndP, ndQ := st1.ndQ, disjPQ := st1.disjPQ, domP := st1.domP, domQ := st1.domQ,
        objWf := fun q oq hqo =>
          let w := st1.objWf q oq hqo
          ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
           w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1, hLive12 q oq.cap w.2.2.2.2.2.2.2.2.2⟩,
        rcPriv := st1.rcPriv, rcQueued := st1.rcQueued, rcExt := st1.rcExt }
    have ih := sfDropChildrenLoopSpec_pres_live (idx := idx + 1) (cs := csRest) (objsRem := yRest)
      (by simp at hlen; exact hlen) (by simp at hsum ⊢; omega) hfit st2
      (hk2 m2 (sep_mono_r (fun _ h => h ▸ hR1) hm2))
    exact sfDropChildrenLoopSpec_mono rt cur (idx + 1) csRest m2 _ _
      (fun ⟨ok2, ⟨⟩⟩ m3 ⟨hq3, hPost3⟩ =>
        ⟨hq3, fun hok2 =>
          let ⟨H2, Hpriv2, privAddrs2, Hq2, dsQ2, hLe2, st3, hLive2⟩ := hPost3 hok2
          ⟨H2, Hpriv2, privAddrs2, Hq2, dsQ2, lkHeapLe_trans_d hLe1 hLe2, st3,
           fun q cq hq0 r3 l3 R3 hm3 => hLive2 q cq (hLive12 q cq (hLive1 q cq hq0)) r3 l3 R3 hm3⟩⟩)
      ih

private theorem sfDropChildrenGenSpec_pres_live {rt cur : BitVec 64} {oCur : LkHeapObj}
    {H Hpriv : LkHeapMap} {privAddrs : List (BitVec 64)} {Hq : LkHeapMap}
    {dsQ rest : List (BitVec 64)} {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {m : Mem 64} {Q : Post [i64]}
    (hCurWf : oCur.pay.Wf oCur.hdr oCur.cap) (hCurNoMpz : oCur.pay.mpzBuf? = none)
    (st : SfLiveDecState rt H Hpriv privAddrs Hq dsQ (oCur.pay.children ++ rest)
      (oCur.atPtr cur ⋆ P) kept m)
    (hDC : sfDropChildrenGenSpec (rt, cur, ()) m Q (fun _ _ _ _ => False)) :
    sfDropChildrenGenSpec (rt, cur, ()) m
      (fun (ok, ()) m1 => Q (ok, ()) m1 ∧
        (ok = 1#64 →
          ∃ H' Hpriv' privAddrs' Hq' dsQ',
            H ⊆_heap H' ∧
            SfLiveDecState rt H' Hpriv' privAddrs' Hq' dsQ' rest
              (cell64 cur oCur.hdr.toWord ⋆ region (cur + 8#64) (oCur.cap - 8) ⋆ P) kept m1 ∧
            ∀ q cq, (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
              ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m1 → live1 q = some cq))
      (fun _ _ _ _ => False) := by
  rcases hDC with ⟨hdr, R, hmHdr, hbr⟩
  have hHdrEq : hdr = oCur.hdr := sfHdr_agree hmHdr
    (by have t := st.mem; unfold LkHeapObj.atPtr at t; fperm t)
  subst hHdrEq
  refine ⟨oCur.hdr, R, hmHdr, ?_⟩
  by_cases hstr : oCur.hdr.tag = 249#8
  · rw [ite_eq_left hstr] at hbr ⊢
    have hChNil : oCur.pay.children = [] := by
      cases hpy : oCur.pay with
      | string _ _ _ _ => rfl
      | ctor _ _ => simp [LkObjPayload.Wf, hpy, hstr, lkMaxCtorTag] at hCurWf
      | array _ _ => simp [LkObjPayload.Wf, hpy, hstr, lkTagArray] at hCurWf
      | sarray _ _ _ => rfl
      | closure _ _ _ _ _ => simp [LkObjPayload.Wf, hpy, hstr, lkTagClosure] at hCurWf
      | thunk _ _ => simp [LkObjPayload.Wf, hpy, hstr, lkTagThunk] at hCurWf
      | task _ _ => simp [LkObjPayload.Wf, hpy, hstr, lkTagTask] at hCurWf
      | ref _ => simp [LkObjPayload.Wf, hpy, hstr, lkTagRef] at hCurWf
      | external _ _ => simp [LkObjPayload.Wf, hpy, hstr, lkTagExternal] at hCurWf
      | mpz _ _ _ _ _ => simp [LkObjPayload.Wf, hpy, hstr, lkTagMpz] at hCurWf
      | promise _ => simp [LkObjPayload.Wf, hpy, hstr, lkTagPromise] at hCurWf
    rw [hChNil, List.nil_append] at st
    have hMemReg : (LkLiveHeapExtCoreDel rt H dsQ ⋆ lkHeapObjsMem Hpriv privAddrs ⋆
        lkHeapObjsMem Hq dsQ ⋆ (cell64 cur oCur.hdr.toWord ⋆
        region (cur + 8#64) (oCur.cap - 8) ⋆ P)) m := by
      have t1 : (oCur.pay.atPtr cur oCur.cap ⋆ (cell64 cur oCur.hdr.toWord ⋆
          LkLiveHeapExtCoreDel rt H dsQ ⋆ lkHeapObjsMem Hpriv privAddrs ⋆
          lkHeapObjsMem Hq dsQ ⋆ P)) m := by
        have t0 := st.mem
        change (LkLiveHeapExtCoreDel rt H dsQ ⋆ lkHeapObjsMem Hpriv privAddrs ⋆
          lkHeapObjsMem Hq dsQ ⋆ ((cell64 cur oCur.hdr.toWord ⋆ oCur.pay.atPtr cur oCur.cap) ⋆
          P)) m at t0
        fperm t0
      have t2 := sep_mono (P' := region (cur + 8#64) (oCur.cap - 8))
        (fun _ hx => lkObjPayload_to_region hCurWf hCurNoMpz hx) t1
      fperm t2
    have hDisjReg : ∀ bp ∈ kept, ∀ mP,
        (cell64 cur oCur.hdr.toWord ⋆ region (cur + 8#64) (oCur.cap - 8) ⋆ P) mP → bp.2 ∈ mP := by
      intro bp hbp mP hmP
      obtain ⟨m1, m2, hu, hd, hR1, hR2⟩ := sep_iff.mp
        (by fperm hmP : ((cell64 cur oCur.hdr.toWord ⋆ region (cur + 8#64) (oCur.cap - 8)) ⋆ P) mP)
      by_cases hin : bp.2 ∈ m1
      · rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl hin
      · obtain ⟨mO, _, _, _, hOm, _⟩ := sep_iff.mp (by fperm st.mem : (oCur.atPtr cur ⋆ _) m)
        have hDomEq : ∀ k, k ∈ mO ↔ k ∈ m1 := fun k => by
          have h1 : (cell64 cur oCur.hdr.toWord ⋆ region (cur + 8#64) (oCur.cap - 8)) mO := by
            unfold LkHeapObj.atPtr at hOm
            exact sep_mono_r (fun _ => lkObjPayload_to_region hCurWf hCurNoMpz) hOm
          exact (sep_dom_iff (fun _ hc => region_mem_iff (cell64_to_region8 hc))
            (fun _ hr => region_mem_iff hr) h1 k).trans
            (sep_dom_iff (fun _ hc => region_mem_iff (cell64_to_region8 hc))
              (fun _ hr => region_mem_iff hr) hR1 k).symm
        have hDisjO : mO.inter m2 = ∅ := by
          rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
          rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
          exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k)
            (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]
                exact ⟨(hDomEq k).mp hk.1, hk.2⟩)
        have hInOld : bp.2 ∈ mO.union m2 := st.disjP bp hbp (mO.union m2)
          (sep_iff.mpr ⟨mO, m2, rfl, hDisjO, hOm, hR2⟩)
        rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hInOld
        rcases hInOld with hA | hB
        · exact absurd ((hDomEq bp.2).mp hA) hin
        · rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inr hB
    exact ⟨hbr, fun _ => ⟨H, Hpriv, privAddrs, Hq, dsQ, lkHeapLe_refl_d H,
      { st with mem := hMemReg, disjP := hDisjReg }, fun _ _ hq0 _ _ _ h1 => hq0 _ _ _ h1⟩⟩
  · rw [ite_eq_right hstr] at hbr ⊢
    rcases hbr with ⟨htag, cs, hcsLen, hlp⟩
    cases hpy : oCur.pay with
    | ctor objs sc =>
      simp only [LkObjPayload.Wf, hpy] at hCurWf
      have hLenEq : cs.length = objs.length := by omega
      have hfit8 : objs.length * 8 ≤ 2 ^ 64 := by have := oCur.hdr.other.isLt; omega
      let oTail : Mem 64 → Prop :=
        cell64 cur oCur.hdr.toWord ⋆
        bytes (cur + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
        region (cur + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
          (oCur.cap - (8 + objs.length * 8 + sc.length))
      have hObjEq : oCur.atPtr cur = (array64 (cur + 8#64) objs ⋆ oTail) := by
        funext mx; apply propext
        change (cell64 cur oCur.hdr.toWord ⋆ oCur.pay.atPtr cur oCur.cap) mx ↔ _
        unfold LkObjPayload.atPtr; rw [hpy]; dsimp only [oTail]
        constructor <;> intro hx <;> fperm hx
      have st0 : SfLiveDecState rt H Hpriv privAddrs Hq dsQ (objs ++ rest)
          (array64 (cur + 8#64) (List.replicate 0 1#64 ++ objs) ⋆ oTail ⋆ P) kept m := by
        simp only [List.replicate_zero, List.nil_append]
        have hCh : oCur.pay.children = objs := by rw [hpy]; rfl
        rw [hCh] at st
        refine { st with mem := ?_, disjP := ?_ }
        · have t := st.mem; rw [hObjEq] at t; fperm t
        · intro bp hbp mP hmP; exact st.disjP bp hbp mP (by rw [hObjEq]; fperm hmP)
      have hLoop := sfDropChildrenLoopSpec_pres_live (objs := objs) (oTail := oTail)
        (idx := 0) (cs := cs) (objsRem := objs) hLenEq (by simp) hfit8 st0 hlp
      refine ⟨htag, cs, hcsLen, sfDropChildrenLoopSpec_mono rt cur 0 cs m _ _
        (fun ⟨ok, ⟨⟩⟩ m1 ⟨hq1, hPost⟩ => ⟨hq1, fun hok => ?_⟩) hLoop⟩
      obtain ⟨H', Hpriv', privAddrs', Hq', dsQ', hLe', st1, hLive'⟩ := hPost hok
      let oDone : LkHeapObj := { oCur with pay := .ctor (List.replicate objs.length 1#64) sc }
      have hDoneWf : oDone.pay.Wf oDone.hdr oDone.cap := by
        simp only [oDone, LkObjPayload.Wf, List.length_replicate]; exact hCurWf
      have hDonePayEq : oDone.pay.atPtr cur oDone.cap =
          (array64 (cur + 8#64) (List.replicate objs.length 1#64) ⋆
           bytes (cur + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
           region (cur + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
             (oCur.cap - (8 + objs.length * 8 + sc.length))) := by
        unfold LkObjPayload.atPtr; dsimp only [oDone]; simp only [List.length_replicate]
      have hMem1 : (LkLiveHeapExtCoreDel rt H' dsQ' ⋆ lkHeapObjsMem Hpriv' privAddrs' ⋆
          lkHeapObjsMem Hq' dsQ' ⋆
          (cell64 cur oCur.hdr.toWord ⋆ region (cur + 8#64) (oCur.cap - 8) ⋆ P)) m1 := by
        have t1 : (oDone.pay.atPtr cur oDone.cap ⋆ (cell64 cur oCur.hdr.toWord ⋆
            LkLiveHeapExtCoreDel rt H' dsQ' ⋆ lkHeapObjsMem Hpriv' privAddrs' ⋆
            lkHeapObjsMem Hq' dsQ' ⋆ P)) m1 := by
          have t0 := st1.mem; dsimp only [oTail] at t0; rw [hDonePayEq]; fperm t0
        have t2 := sep_mono (P' := region (cur + 8#64) (oCur.cap - 8))
          (fun _ hx => lkObjPayload_to_region hDoneWf rfl hx) t1
        fperm t2
      have hDisj1 : ∀ bp ∈ kept, ∀ mP,
          (cell64 cur oCur.hdr.toWord ⋆ region (cur + 8#64) (oCur.cap - 8) ⋆ P) mP →
          bp.2 ∈ mP := by
        intro bp hbp mP hmP
        obtain ⟨m1a, m2a, hu, hd, hR1, hR2⟩ := sep_iff.mp (by fperm hmP :
          ((cell64 cur oCur.hdr.toWord ⋆ region (cur + 8#64) (oCur.cap - 8)) ⋆ P) mP)
        by_cases hin : bp.2 ∈ m1a
        · rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl hin
        · obtain ⟨mD, _, _, _, hDm, _⟩ := sep_iff.mp
            (by have t := st1.mem; dsimp only [oTail] at t
                fperm t : ((cell64 cur oCur.hdr.toWord ⋆
                  (array64 (cur + 8#64) (List.replicate objs.length 1#64) ⋆
                   bytes (cur + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
                   region (cur + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
                     (oCur.cap - (8 + objs.length * 8 + sc.length)))) ⋆ _) m1)
          have hDomEq : ∀ k, k ∈ mD ↔ k ∈ m1a := fun k => by
            have h1 : (cell64 cur oCur.hdr.toWord ⋆ region (cur + 8#64) (oCur.cap - 8)) mD := by
              rw [← hDonePayEq] at hDm
              exact sep_mono_r (fun _ => lkObjPayload_to_region hDoneWf rfl) hDm
            exact (sep_dom_iff (fun _ hc => region_mem_iff (cell64_to_region8 hc))
              (fun _ hr => region_mem_iff hr) h1 k).trans
              (sep_dom_iff (fun _ hc => region_mem_iff (cell64_to_region8 hc))
                (fun _ hr => region_mem_iff hr) hR1 k).symm
          have hDisjD : mD.inter m2a = ∅ := by
            rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
            rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
            exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k)
              (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]
                  exact ⟨(hDomEq k).mp hk.1, hk.2⟩)
          have hInOld : bp.2 ∈ mD.union m2a := st1.disjP bp hbp (mD.union m2a)
            (by have t := sep_iff.mpr ⟨mD, m2a, rfl, hDisjD, hDm, hR2⟩
                dsimp only [oTail]; fperm t)
          rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hInOld
          rcases hInOld with hA | hB
          · exact absurd ((hDomEq bp.2).mp hA) hin
          · rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inr hB
      exact ⟨H', Hpriv', privAddrs', Hq', dsQ', hLe',
        { st1 with mem := hMem1, disjP := hDisj1 }, hLive'⟩
    | string _ _ _ _ | array _ _ | sarray _ _ _ | closure _ _ _ _ _ | thunk _ _ | task _ _ =>
      exfalso
      simp [LkObjPayload.Wf, hpy, lkMaxCtorTag, lkTagString, lkTagArray, lkTagSArray,
        lkTagClosure, lkTagThunk, lkTagTask] at hCurWf htag
      omega
    | ref _ | external _ _ | mpz _ _ _ _ _ | promise _ =>
      exfalso
      simp [LkObjPayload.Wf, hpy, lkMaxCtorTag, lkTagRef, lkTagExternal, lkTagMpz, lkTagPromise]
        at hCurWf htag
      omega

private theorem sfDecDrainLoopSpec_pres_live {rt : BitVec 64} :
    ∀ {n : Nat} {cur : BitVec 64} {oCur : LkHeapObj} {H Hpriv : LkHeapMap}
      {privAddrs : List (BitVec 64)} {Hq : LkHeapMap} {dsQ rest : List (BitVec 64)}
      {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post [i32]},
      cur ≠ 0#64 → 8 ≤ oCur.cap → oCur.cap ≤ 2 ^ 64 →
      oCur.pay.Wf oCur.hdr oCur.cap → oCur.pay.mpzBuf? = none →
      (∀ regs live R, (MultiHeapInv rt regs live ⋆ R) m → live cur = some oCur.cap) →
      (∀ bp ∈ kept, ∀ mP, P mP → bp.2 ∈ mP) →
      SfLiveDecState rt H Hpriv privAddrs Hq dsQ (oCur.pay.children ++ rest)
        (oCur.atPtr cur ⋆ P) kept m →
      sfDecDrainLoopSpec rt n cur m Q →
      sfDecDrainLoopSpec rt n cur m
        (fun (r, ()) m' => Q (r, ()) m' ∧
          ∃ H' Hpriv' privAddrs',
            H ⊆_heap H' ∧
            SfLiveDecState rt H' Hpriv' privAddrs' LkHeapMap.empty [] rest P kept m' ∧
            ∀ q cq, (∀ mP, P mP → q ∈ mP) →
              (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
              ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m' → live1 q = some cq)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => False.elim h
  | n + 1, cur, oCur, H, Hpriv, privAddrs, Hq, dsQ, rest, P, kept, m, Q,
      hcur0, hcap8, hcapFit, hCurWf, hCurNoMpz, hLiveCur, hDisjP, st, hlp => by
    have hDrop := sfDropChildrenGenSpec_pres_live hCurWf hCurNoMpz st hlp
    refine sfDropChildrenGenSpec_mono _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hDrop
      fun ⟨ok, ⟨⟩⟩ m1 ⟨⟨hok, w0, cap1, regs1, live1, rm1, R1, hcur1, hle8, hfit1, hlv1,
        hlo1, hloLt1, hm1, hk2⟩, hPost⟩ => ?_
    obtain ⟨H1, Hpriv1, privAddrs1, Hq1, dsQ1, hLe1, st1, hLive1⟩ := hPost hok
    have hLiveCur1 := hLive1 cur oCur.cap hLiveCur
    obtain ⟨mC1, mRest1, huC1, hdC1,
      ⟨regs0, live0, rm0, addrs0, dsR0, dsC0, hnd0, hdom0, hwf0, hd0, hc0, hcp0, hCoreM0⟩,
      hRest1⟩ :=
      sep_iff.mp (by fperm st1.mem :
        (LkLiveHeapExtCoreDel rt H1 dsQ1 ⋆ (lkHeapObjsMem Hpriv1 privAddrs1 ⋆
          lkHeapObjsMem Hq1 dsQ1 ⋆ cell64 cur oCur.hdr.toWord ⋆
          region (cur + 8#64) (oCur.cap - 8) ⋆ P)) m1)
    have hm1Core : (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
        cell64 cur oCur.hdr.toWord ⋆ region (cur + 8#64) (oCur.cap - 8) ⋆
        (lkDelStackMem rm0 dsQ1 dsR0 dsC0 ⋆ lkHeapObjsMem H1 addrs0 ⋆
         lkHeapObjsMem Hpriv1 privAddrs1 ⋆ lkHeapObjsMem Hq1 dsQ1 ⋆ P)) m1 := by
      have t := sep_iff.mpr ⟨mC1, mRest1, huC1, hdC1, hCoreM0, hRest1⟩; fperm t
    obtain ⟨mA0, hMh0Eq, hA0⟩ := sep_tighten_r (by fperm hm1Core :
      (MultiHeapInv rt regs0 live0 ⋆ _) m1)
    obtain ⟨mA1, hMh1Eq, hA1⟩ := sep_tighten_r (by fperm hm1 :
      (MultiHeapInv rt regs1 live1 ⋆ _) m1)
    obtain ⟨rfl, rfl, hAEq⟩ := multiHeapInv_det_split hMh0Eq hMh1Eq
    subst hAEq
    have hCapEq : cap1 = oCur.cap := Option.some.inj (hlv1.symm.trans (hLiveCur1 regs0 live0 _
      (by fperm hm1Core)))
    subst hCapEq
    have hRmEq := lkRtMetaMem_same_fields
      (by fperm hm1Core : (lkRtMetaMem rt rm0 ⋆ _) m1)
      (by fperm hm1 : (lkRtMetaMem rt rm1 ⋆ _) m1)
    have hcurReg : (region cur oCur.cap ⋆ (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
        lkDelStackMem rm0 dsQ1 dsR0 dsC0 ⋆ lkHeapObjsMem H1 addrs0 ⋆
        lkHeapObjsMem Hpriv1 privAddrs1 ⋆ lkHeapObjsMem Hq1 dsQ1 ⋆ P)) m1 := by
      have t := sep_mono (P' := region cur oCur.cap) (fun _ hx =>
        reg_merge_d (n1 := 8) (n2 := oCur.cap - 8) (by omega) hcapFit
          (sep_mono (fun _ => cell64_to_region8) hx)) (by fperm hm1Core :
        ((cell64 cur oCur.hdr.toWord ⋆ region (cur + 8#64) (oCur.cap - 8)) ⋆ _) m1)
      fperm t
    -- Disjointness of `cur` from `H1`, `Hpriv1`, `Hq1`, `delStack`, and `P`!
    have hCurNeP : ∀ q, (∀ mP, P mP → q ∈ mP) → q ≠ cur := fun q hq heq => by
      subst heq
      exact sep_disjoint_mem_ne (by fperm hcurReg : (region q oCur.cap ⋆ (P ⋆ _)) m1)
        (fun _ hr => region_mem_base (by omega) hr) (fun _ hp => sep_mem_of_left hp hq) rfl
    have hCurNeKept : ∀ bp ∈ kept, bp.2 ≠ cur := fun bp hbp => hCurNeP bp.2 (hDisjP bp hbp)
    have hCurNeH : ∀ q o, H1 q = some o → q ≠ cur := fun q o hq heq => by
      subst heq
      exact sep_disjoint_mem_ne (by fperm hcurReg :
          (region q oCur.cap ⋆ (lkHeapObjsMem H1 addrs0 ⋆ _)) m1)
        (fun _ hr => region_mem_base (by omega) hr) (fun _ ho =>
          sep_mem_of_left ho fun _ => lkHeapObjsMem_obj_mem ((hdom0 q).mp ⟨o, hq⟩) hq) rfl
    have hCurNeMpz : ∀ q o mpD lc, H1 q = some o → o.pay.mpzBuf? = some (mpD, lc) → mpD ≠ cur := by
      intro q o mpD lc hq hmb heq; subst heq
      have hw := hwf0 q o hq
      have hl16 : 16 ≤ lc := by
        obtain ⟨mMh, _, _, _, hMh, _⟩ := sep_iff.mp (by fperm hm1Core :
          (MultiHeapInv rt regs0 live0 ⋆ _) m1)
        exact multiHeapInv_live_ge16 hMh (hw.2.2.2.2.2.2.2 mpD lc hmb).2.2
      exact sep_disjoint_mem_ne
        (by fperm hcurReg : (region mpD oCur.cap ⋆ (lkHeapObjsMem H1 addrs0 ⋆ _)) m1)
        (fun _ hr => region_mem_base (by omega) hr)
        (fun _ ho => sep_mem_of_left ho fun _ =>
          lkHeapObjsMem_mpz_mem ((hdom0 q).mp ⟨o, hq⟩) hq hmb hw.2.2.2.2.2.1 (by omega)) rfl
    have hCurNePriv : ∀ q o, (Hpriv1 q = some o ∨ Hq1 q = some o) → q ≠ cur := by
      intro q o hqo heq; subst heq
      rcases hqo with hqP | hqQ
      · exact sep_disjoint_mem_ne
          (by fperm hcurReg : (region q oCur.cap ⋆ (lkHeapObjsMem Hpriv1 privAddrs1 ⋆ _)) m1)
          (fun _ hr => region_mem_base (by omega) hr)
          (fun _ ho => sep_mem_of_left ho fun _ =>
            lkHeapObjsMem_obj_mem ((st1.domP q).mp ⟨o, hqP⟩) hqP) rfl
      · exact sep_disjoint_mem_ne
          (by fperm hcurReg : (region q oCur.cap ⋆ (lkHeapObjsMem Hq1 dsQ1 ⋆ _)) m1)
          (fun _ hr => region_mem_base (by omega) hr)
          (fun _ ho => sep_mem_of_left ho fun _ =>
            lkHeapObjsMem_obj_mem ((st1.domQ q).mp ⟨o, hqQ⟩) hqQ) rfl
    have hCurNeDs : 0 < rm0.delCap → rm0.delStack ≠ cur := by
      intro hpos heq
      have hc := hcp0 hpos
      exact sep_disjoint_mem_ne
        (by fperm hcurReg : (region cur oCur.cap ⋆ (lkDelStackMem rm0 dsQ1 dsR0 dsC0 ⋆ _)) m1)
        (fun _ hr => region_mem_base (by omega) hr)
        (fun _ hd => sep_mem_of_left hd fun _ hD => by
          unfold lkDelStackMem at hD; rw [ite_eq_right (Nat.ne_of_gt hpos)] at hD
          cases hcat : dsQ1 ++ dsR0 with
          | nil =>
            have hlen0 : (dsQ1 ++ dsR0).length = 0 := by rw [hcat]; rfl
            rw [List.length_append] at hlen0; have hlenS := hc.2.1; omega
          | cons a tl =>
            rw [hcat, heq, array64_cons] at hD
            exact sep_mem_of_left (by fperm hD : (cell64 cur a ⋆ _) _)
              (fun _ => cell64_mem_base)) rfl
    -- Cancel `MultiHeapInv`, `lkRtMetaMem`, and `region cur oCur.cap` to identify `mRest0 = mR1`!
    obtain ⟨mB0, hRm0Eq, hB0⟩ := sep_tighten_r (by fperm hA0 : (lkRtMetaMem rt rm0 ⋆ _) mA0)
    obtain ⟨mB1, hRm1Eq, hB1⟩ := sep_tighten_r (by fperm hA1 : (lkRtMetaMem rt rm1 ⋆ _) mA0)
    have hBEq : mB0 = mB1 := lkRtMetaMem_det_split hRm0Eq hRm1Eq
    subst hBEq
    obtain ⟨mReg0, mRest0, huR0, hdR0, hReg0, hRest0⟩ := sep_iff.mp
      (by fperm hB0 : ((cell64 cur oCur.hdr.toWord ⋆ region (cur + 8#64) (oCur.cap - 8)) ⋆
        (lkDelStackMem rm0 dsQ1 dsR0 dsC0 ⋆ lkHeapObjsMem H1 addrs0 ⋆
         lkHeapObjsMem Hpriv1 privAddrs1 ⋆ lkHeapObjsMem Hq1 dsQ1 ⋆ P)) mB0)
    obtain ⟨mReg1, mR1, huR1, hdR1, hReg1, hR1⟩ := sep_iff.mp
      (by fperm hB1 : ((cell64 cur w0 ⋆ region (cur + 8#64) (oCur.cap - 8)) ⋆ R1) mB0)
    have hDom0 : ∀ k, k ∈ mReg0 ↔ ∃ i < oCur.cap, k = cur + BitVec.ofNat 64 i :=
      region_mem_iff (reg_merge_d (n1 := 8) (n2 := oCur.cap - 8) (by omega) hcapFit
        (sep_mono (fun _ => cell64_to_region8) hReg0))
    have hDom1 : ∀ k, k ∈ mReg1 ↔ ∃ i < oCur.cap, k = cur + BitVec.ofNat 64 i :=
      region_mem_iff (reg_merge_d (n1 := 8) (n2 := oCur.cap - 8) (by omega) hcapFit
        (sep_mono (fun _ => cell64_to_region8) hReg1))
    have hRestEq : mRest0 = mR1 := by
      apply Std.ExtHashMap.ext_getElem?; intro k
      by_cases hk : ∃ i < oCur.cap, k = cur + BitVec.ofNat 64 i
      · have h0 : k ∈ mReg0 := (hDom0 k).mpr hk
        have h1 : k ∈ mReg1 := (hDom1 k).mpr hk
        have hn0 : k ∉ mRest0 := fun hr =>
          (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdR0 k)
            (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨h0, hr⟩)
        have hn1 : k ∉ mR1 := fun hr =>
          (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdR1 k)
            (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨h1, hr⟩)
        rw [Std.ExtHashMap.getElem?_eq_none hn0, Std.ExtHashMap.getElem?_eq_none hn1]
      · have h0 : k ∉ mReg0 := fun h => hk ((hDom0 k).mp h)
        have h1 : k ∉ mReg1 := fun h => hk ((hDom1 k).mp h)
        have ha : mB0[k]? = mRest0[k]? := by
          rw [← huR0, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
            Std.ExtHashMap.getElem?_eq_none h0, Option.or_none]
        have hb : mB0[k]? = mR1[k]? := by
          rw [← huR1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
            Std.ExtHashMap.getElem?_eq_none h1, Option.or_none]
        exact ha.symm.trans hb
    subst hRestEq
    have hm1Eq : (cell64 cur w0 ⋆ region (cur + 8#64) (oCur.cap - 8) ⋆
        MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm1 ⋆ Eq mRest0) m1 := by
      obtain ⟨mMh1, _, huM1, hdM1, hMh1, rfl⟩ := sep_iff.mp hMh1Eq
      obtain ⟨mRm1, _, huRm1, hdRm1, hRm1, rfl⟩ := sep_iff.mp hRm1Eq
      have tB : ((cell64 cur w0 ⋆ region (cur + 8#64) (oCur.cap - 8)) ⋆ Eq mRest0) mB0 :=
        sep_iff.mpr ⟨mReg1, mRest0, huR1, hdR1, hReg1, rfl⟩
      have tA : (lkRtMetaMem rt rm1 ⋆ ((cell64 cur w0 ⋆ region (cur + 8#64) (oCur.cap - 8)) ⋆
          Eq mRest0)) mA0 := sep_iff.mpr ⟨mRm1, mB0, huRm1, hdRm1, hRm1, tB⟩
      have t1 : (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm1 ⋆
          ((cell64 cur w0 ⋆ region (cur + 8#64) (oCur.cap - 8)) ⋆ Eq mRest0))) m1 :=
        sep_iff.mpr ⟨mMh1, mA0, huM1, hdM1, hMh1, tA⟩
      fperm t1
    refine ⟨hok, w0, oCur.cap, regs0, live0, rm1, Eq mRest0, hcur1, hle8, hfit1, hlv1,
      hlo1, hloLt1, hm1Eq, fun regs2 m2 hgeom => ?_⟩
    have h2 := hk2 regs2 m2 hgeom
    have hRm0LenLt : rm0.delLen < 2 ^ 64 := by
      by_cases hcz : rm0.delCap = 0
      · have := (hc0 hcz).1; rw [hd0, this]; decide
      · have := hcp0 (Nat.pos_of_ne_zero hcz); omega
    have hRmDecEq : ∀ dl', lkRtMetaMem rt { rm1 with liveObjs := rm1.liveObjs - 1, delLen := dl' } =
        lkRtMetaMem rt { rm0 with delLen := dl', liveObjs := rm1.liveObjs - 1 } := by
      intro dl'; unfold lkRtMetaMem; dsimp only
      rw [← hRmEq.2.1, ← hRmEq.2.2.2.1, ← hRmEq.2.2.2.2.2.1, ← hRmEq.2.2.2.2.2.2]
    have hH1Er : ∀ q o, H1 q = some o →
        q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
        o.hdr.rc ≠ 0#32 ∧ (live0.erase cur) q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
        LkObjCsSzWf o ∧
        (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
          mpD ≠ 0#64 ∧ mpD ≠ q ∧ (live0.erase cur) mpD = some lcap) := by
      intro q o hq; have w := hwf0 q o hq
      refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
        by rw [AllocMap.erase_ne _ (hCurNeH q o hq)]; exact w.2.2.2.2.1,
        w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun mpD lc hmb => ?_⟩
      have wm := w.2.2.2.2.2.2.2 mpD lc hmb
      exact ⟨wm.1, wm.2.1, by rw [AllocMap.erase_ne _ (hCurNeMpz q o mpD lc hq hmb)]; exact wm.2.2⟩
    by_cases hd1z : rm1.delLen = 0
    · rw [dite_eq_left hd1z] at h2 ⊢
      intro hm2
      have hrm0z : rm0.delLen = 0 := by
        have heq := congrArg BitVec.toNat hRmEq.2.2.1
        rw [hd1z] at heq; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRm0LenLt] at heq
        exact heq
      have hdsQNil : dsQ1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hdsQNil
      have hHqEmp : Hq1 = LkHeapMap.empty := by
        funext q; cases h : Hq1 q with
        | none => rfl
        | some o => exact False.elim (List.not_mem_nil ((st1.domQ q).mp ⟨o, h⟩))
      subst hHqEmp
      let rm2 : LkRtMeta := { rm0 with liveObjs := rm1.liveObjs - 1 }
      have hRm2Eq : lkRtMetaMem rt { rm1 with liveObjs := rm1.liveObjs - 1 } =
          lkRtMetaMem rt rm2 := by
        unfold lkRtMetaMem; dsimp only [rm2]
        rw [← hRmEq.2.1, ← hRmEq.2.2.1, ← hRmEq.2.2.2.1, ← hRmEq.2.2.2.2.2.1,
          ← hRmEq.2.2.2.2.2.2]
      have hm2All : (MultiHeapInv rt regs2 (live0.erase cur) ⋆ lkRtMetaMem rt rm2 ⋆
          lkDelStackMem rm2 [] dsR0 dsC0 ⋆ lkHeapObjsMem H1 addrs0 ⋆
          lkHeapObjsMem Hpriv1 privAddrs1 ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ P) m2 := by
        have t := sep_mono_r (fun _ h => h ▸ hRest0) hm2
        rw [hRm2Eq] at t
        have hDsEq : lkDelStackMem rm2 [] dsR0 dsC0 = lkDelStackMem rm0 [] dsR0 dsC0 := rfl
        rw [hDsEq]; fperm t
      have hCore2 : (LkLiveHeapExtCoreDel rt H1 [] ⋆ lkHeapObjsMem Hpriv1 privAddrs1 ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ P) m2 := by
        have h1 : ((MultiHeapInv rt regs2 (live0.erase cur) ⋆ lkRtMetaMem rt rm2 ⋆
            lkDelStackMem rm2 [] dsR0 dsC0 ⋆ lkHeapObjsMem H1 addrs0) ⋆
            (lkHeapObjsMem Hpriv1 privAddrs1 ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ P)) m2 := by
          fperm hm2All
        have t := sep_mono (P' := LkLiveHeapExtCoreDel rt H1 [])
          (fun _ hc => ⟨regs2, live0.erase cur, rm2, addrs0, dsR0, dsC0, hnd0, hdom0, hH1Er,
            hrm0z, fun hcz => hc0 hcz, fun hpos =>
              let hc := hcp0 hpos
              ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
               by rw [AllocMap.erase_ne _ (hCurNeDs hpos)]; exact hc.2.2.2.2⟩, hc⟩) h1
        fperm t
      have hLive12 : ∀ q cq, q ≠ cur →
          (∀ regsA liveA RA, (MultiHeapInv rt regsA liveA ⋆ RA) m1 → liveA q = some cq) →
          ∀ regsB liveB RB, (MultiHeapInv rt regsB liveB ⋆ RB) m2 → liveB q = some cq := by
        intro q cq hne hq1 regsB liveB RB hm2B
        have hEqL := extCoreDel_live_agree (by fperm hCore2) (by fperm hm2All :
          (MultiHeapInv rt regs2 (live0.erase cur) ⋆ _) m2) hm2B
        rw [hEqL, AllocMap.erase_ne _ hne]; exact hq1 regs0 live0 _ (by fperm hm1Core)
      refine ⟨h2 (sep_mono_r (fun _ h => h ▸ hR1) hm2), H1, Hpriv1, privAddrs1, hLe1,
        { mem := hCore2
          own := fun bp hbp => by
            obtain ⟨regsB, liveB, RB, hmB, hlvB⟩ := st1.own bp hbp
            exact ⟨regs2, live0.erase cur, _, by fperm hm2All,
              hLive12 bp.2 (allocCap bp.1.toNat) (hCurNeKept bp hbp) (fun r0 l0 R0 h0 => by
                rw [extCoreDel_live_agree (by fperm st1.mem) hmB h0]; exact hlvB)
                regs2 (live0.erase cur) _ (by fperm hm2All)⟩
          disjP := hDisjP
          ndP := st1.ndP, ndQ := List.nodup_nil, disjPQ := fun _ => Or.inr rfl,
          domP := st1.domP, domQ := st1.domQ,
          objWf := fun q oq hqo =>
            let w := st1.objWf q oq hqo
            ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
             w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
             hLive12 q oq.cap (hCurNePriv q oq hqo) w.2.2.2.2.2.2.2.2.2⟩,
          rcPriv := st1.rcPriv, rcQueued := st1.rcQueued, rcExt := st1.rcExt },
        fun q cq hqP hq0 rB lB RB hm2B =>
          hLive12 q cq (hCurNeP q hqP) (hLive1 q cq hq0) rB lB RB hm2B⟩
    · rw [dite_eq_right hd1z] at h2 ⊢
      refine ⟨h2.1, fun hm2 => ?_⟩
      have hDelLenEq : rm0.delLen = rm1.delLen := by
        have heq := congrArg BitVec.toNat hRmEq.2.2.1
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRm0LenLt,
          Nat.mod_eq_of_lt h2.1] at heq
        exact heq
      have hdsQNe : dsQ1 ≠ [] := fun h => by subst h; simp at hd0; omega
      have hCapPos : 0 < rm0.delCap := by
        by_cases hcz : rm0.delCap = 0
        · exact absurd (hc0 hcz).1 hdsQNe
        · exact Nat.pos_of_ne_zero hcz
      have ⟨hdsNe, hlenSum, h128, hfitDs, hdsLive⟩ := hcp0 hCapPos
      have hSplitLast : ∃ dsQ0 nxt, dsQ1 = dsQ0 ++ [nxt] := by
        cases hrev : dsQ1.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hdsQNe
        | cons nxt rev0 =>
          refine ⟨rev0.reverse, nxt, ?_⟩
          have := congrArg List.reverse hrev
          simpa [List.reverse_reverse, List.reverse_cons] using this
      obtain ⟨dsQ0, nxt, hdsQEq⟩ := hSplitLast
      have hnxtIn : nxt ∈ dsQ1 := by rw [hdsQEq]; simp
      obtain ⟨oNxt, hHqNxt⟩ := (st1.domQ nxt).mpr hnxtIn
      let rm2 : LkRtMeta := { rm0 with liveObjs := rm1.liveObjs - 1, delLen := rm0.delLen - 1 }
      have hRm2Eq :
          lkRtMetaMem rt { rm1 with liveObjs := rm1.liveObjs - 1, delLen := rm1.delLen - 1 } =
          lkRtMetaMem rt rm2 := by
        unfold lkRtMetaMem; dsimp only [rm2]
        rw [← hRmEq.2.1, ← hDelLenEq, ← hRmEq.2.2.2.1, ← hRmEq.2.2.2.2.2.1,
          ← hRmEq.2.2.2.2.2.2]
      have hm2All : (MultiHeapInv rt regs2 (live0.erase cur) ⋆ lkRtMetaMem rt rm2 ⋆
          lkDelStackMem rm2 dsQ0 (nxt :: dsR0) dsC0 ⋆ lkHeapObjsMem H1 addrs0 ⋆
          lkHeapObjsMem Hpriv1 privAddrs1 ⋆ lkHeapObjsMem Hq1 dsQ1 ⋆ P) m2 := by
        have t := sep_mono_r (fun _ h => h ▸ hRest0) hm2
        rw [hRm2Eq] at t
        have hDsEq : lkDelStackMem rm2 dsQ0 (nxt :: dsR0) dsC0 =
            lkDelStackMem rm0 dsQ1 dsR0 dsC0 := by
          unfold lkDelStackMem
          dsimp only [rm2]
          rw [ite_eq_right (Nat.ne_of_gt hCapPos), ite_eq_right (Nat.ne_of_gt hCapPos),
            hdsQEq, List.append_assoc]; rfl
        rw [hDsEq]; fperm t
      rcases h2.2 (sep_mono_r (fun _ h => h ▸ hR1) hm2) with ⟨ds, Rd, hleDs, hfdDs, hmDs, hNext⟩
      have hdsLen0 : (dsQ1 ++ dsR0).length = rm0.delCap := by simp; omega
      obtain ⟨Rds2, hm2Ds⟩ : ∃ R, (array64 rm0.delStack (dsQ1 ++ dsR0) ⋆ R) m2 := by
        have t := hm2All; unfold lkDelStackMem at t
        dsimp only [rm2] at t; rw [ite_eq_right (Nat.ne_of_gt hCapPos)] at t
        rw [hdsQEq, List.append_assoc]; exact ⟨_, by fperm t⟩
      have hPopIdx : rm1.delLen - 1 < (dsQ1 ++ dsR0).length := by omega
      have hElemPop : (dsQ1 ++ dsR0)[rm1.delLen - 1]'hPopIdx = nxt := by
        have hidx : rm1.delLen - 1 = dsQ0.length := by
          rw [← hDelLenEq, hd0, hdsQEq]; simp
        simp [hdsQEq, hidx]
      have hPopEq : ds[rm1.delLen - 1]'(by omega) = nxt := by
        have h1 := sf_array64_split_idx (i := rm1.delLen - 1) (by omega) hfdDs hmDs
        have h2a := sf_array64_split_idx (i := rm1.delLen - 1) hPopIdx (by omega) hm2Ds
        rw [← hRmEq.2.1] at h1
        rw [hElemPop] at h2a
        exact sfCell64_agree (by fperm h1) (by fperm h2a)
      -- Split `nxt` out of `(Hq1, dsQ1)` into `(oNxt.atPtr nxt, Hq0, dsQ0)`!
      have hndQ0 : dsQ0.Nodup ∧ nxt ∉ dsQ0 := by
        have h1 := st1.ndQ; rw [hdsQEq, List.nodup_append] at h1
        exact ⟨h1.1, fun hin => h1.2.2 nxt hin nxt List.mem_cons_self rfl⟩
      let Hq0 := Hq1.erase nxt
      have hEraseQ : dsQ1.erase nxt = dsQ0 := by
        have h1 : ∀ xs : List (BitVec 64), nxt ∉ xs → (xs ++ [nxt]).erase nxt = xs := by
          intro xs; induction xs with
          | nil => intro _; simp
          | cons a tl ih =>
            intro hni
            have hne : a ≠ nxt := fun h => hni (h ▸ List.mem_cons_self)
            have hbeq : (a == nxt) = false := beq_false_of_ne hne
            simp only [List.cons_append, List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
            congr 1; exact ih (fun h => hni (List.mem_cons_of_mem _ h))
        rw [hdsQEq]; exact h1 dsQ0 hndQ0.2
      have hSplitQ : lkHeapObjsMem Hq1 dsQ1 = (oNxt.atPtr nxt ⋆ lkHeapObjsMem Hq0 dsQ0) := by
        rw [lkHeapObjsMem_split_d st1.ndQ hnxtIn hHqNxt, hEraseQ]
      have hSplitChQ : ∀ q, sfPrivChildRefs Hq1 dsQ1 q =
          oNxt.pay.children.count q + sfPrivChildRefs Hq0 dsQ0 q := fun q => by
        rw [sfPrivChildRefs_split_d st1.ndQ hnxtIn hHqNxt, hEraseQ]
      have hCore2 : (LkLiveHeapExtCoreDel rt H1 dsQ0 ⋆ lkHeapObjsMem Hpriv1 privAddrs1 ⋆
          lkHeapObjsMem Hq0 dsQ0 ⋆ (oNxt.atPtr nxt ⋆ P)) m2 := by
        have h1 : ((MultiHeapInv rt regs2 (live0.erase cur) ⋆ lkRtMetaMem rt rm2 ⋆
            lkDelStackMem rm2 dsQ0 (nxt :: dsR0) dsC0 ⋆ lkHeapObjsMem H1 addrs0) ⋆
            (lkHeapObjsMem Hpriv1 privAddrs1 ⋆ lkHeapObjsMem Hq0 dsQ0 ⋆
              oNxt.atPtr nxt ⋆ P)) m2 := by
          rw [hSplitQ] at hm2All; fperm hm2All
        have t := sep_mono (P' := LkLiveHeapExtCoreDel rt H1 dsQ0)
          (fun _ hc => ⟨regs2, live0.erase cur, rm2, addrs0, nxt :: dsR0, dsC0, hnd0, hdom0,
            hH1Er, by dsimp only [rm2]; rw [hd0, hdsQEq]; simp,
            fun hcz => by dsimp only [rm2] at hcz; omega,
            fun _ => ⟨hdsNe, by dsimp only [rm2]; rw [hdsQEq] at hlenSum; simp at hlenSum ⊢; omega,
              h128, hfitDs, by rw [AllocMap.erase_ne _ (hCurNeDs hCapPos)]; exact hdsLive⟩, hc⟩) h1
        fperm t
      have hLive12 : ∀ q cq, q ≠ cur →
          (∀ regsA liveA RA, (MultiHeapInv rt regsA liveA ⋆ RA) m1 → liveA q = some cq) →
          ∀ regsB liveB RB, (MultiHeapInv rt regsB liveB ⋆ RB) m2 → liveB q = some cq := by
        intro q cq hne hq1 regsB liveB RB hm2B
        have hEqL := extCoreDel_live_agree (by fperm hCore2) (by fperm hm2All :
          (MultiHeapInv rt regs2 (live0.erase cur) ⋆ _) m2) hm2B
        rw [hEqL, AllocMap.erase_ne _ hne]; exact hq1 regs0 live0 _ (by fperm hm1Core)
      have wNxt := st1.objWf nxt oNxt (Or.inr hHqNxt)
      have st2 : SfLiveDecState rt H1 Hpriv1 privAddrs1 Hq0 dsQ0 (oNxt.pay.children ++ rest)
          (oNxt.atPtr nxt ⋆ P) kept m2 :=
        { mem := hCore2
          own := fun bp hbp => by
            obtain ⟨regsB, liveB, RB, hmB, hlvB⟩ := st1.own bp hbp
            exact ⟨regs2, live0.erase cur, _, by fperm hm2All,
              hLive12 bp.2 (allocCap bp.1.toNat) (hCurNeKept bp hbp) (fun r0 l0 R0 h0 => by
                rw [extCoreDel_live_agree (by fperm st1.mem) hmB h0]; exact hlvB)
                regs2 (live0.erase cur) _ (by fperm hm2All)⟩
          disjP := fun bp hbp mP hmP =>
            sep_mem_of_left (by fperm hmP : (P ⋆ oNxt.atPtr nxt) mP) (hDisjP bp hbp)
          ndP := st1.ndP
          ndQ := hndQ0.1
          disjPQ := fun q => by
            by_cases hqn : q = nxt
            · subst q; exact Or.inr (by simp [Hq0, LkHeapMap.erase])
            · rcases st1.disjPQ q with h | h
              · exact Or.inl h
              · exact Or.inr (by simp [Hq0, LkHeapMap.erase, hqn, h])
          domP := st1.domP
          domQ := fun q => by
            rw [← hEraseQ, list_mem_erase_iff_d st1.ndQ, ← st1.domQ q]
            by_cases hqn : q = nxt
            · subst q; simp [Hq0, LkHeapMap.erase]
            · simp [Hq0, LkHeapMap.erase, hqn]
          objWf := fun q oq hqo => by
            have hOld : Hpriv1 q = some oq ∨ Hq1 q = some oq := by
              rcases hqo with hP | hQ
              · exact Or.inl hP
              · by_cases hqn : q = nxt
                · subst q; simp [Hq0, LkHeapMap.erase] at hQ
                · simp [Hq0, LkHeapMap.erase, hqn] at hQ; exact Or.inr hQ
            have w := st1.objWf q oq hOld
            exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
              w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
              hLive12 q oq.cap (hCurNePriv q oq hOld) w.2.2.2.2.2.2.2.2.2⟩
          rcPriv := fun q oq hq => by
            have h0 := st1.rcPriv q oq hq; rw [hSplitChQ q] at h0
            rw [List.count_append]; omega
          rcQueued := fun q oq hq => by
            have hqn : q ≠ nxt := fun h => by subst h; simp [Hq0, LkHeapMap.erase] at hq
            simp only [Hq0, LkHeapMap.erase, hqn, ↓reduceIte] at hq
            have h0 := st1.rcQueued q oq hq; rw [hSplitChQ q] at h0
            rw [List.count_append]; omega
          rcExt := fun q hq0 hqNs hqP hqQ hpos => by
            have hqn : q ≠ nxt := fun h => by
              subst h
              have h0 := st1.rcQueued q oNxt hHqNxt
              rw [hSplitChQ q] at h0; rw [List.count_append] at hpos; omega
            simp only [Hq0, LkHeapMap.erase, hqn, ↓reduceIte] at hqQ
            rw [List.count_append] at hpos ⊢
            have hsp := hSplitChQ q
            obtain ⟨oq, hHq, hltQ, hlt31⟩ := st1.rcExt q hq0 hqNs hqP hqQ (by omega)
            exact ⟨oq, hHq, by omega, hlt31⟩ }
      refine ⟨ds, Rd, hleDs, hfdDs, hmDs, ?_⟩
      rw [hPopEq] at hNext ⊢
      have ih := sfDecDrainLoopSpec_pres_live wNxt.1 wNxt.2.2.2.1 wNxt.2.2.2.2.1
        wNxt.2.2.2.2.2.2.2.1 wNxt.2.2.2.2.2.2.2.2.1
        (hLive12 nxt oNxt.cap (hCurNePriv nxt oNxt (Or.inr hHqNxt)) wNxt.2.2.2.2.2.2.2.2.2)
        hDisjP st2 hNext
      exact sfDecDrainLoopSpec_mono rt n nxt m2 _ _
        (fun ⟨r, ⟨⟩⟩ m3 ⟨hq3, H2, Hpriv2, privAddrs2, hLe2, st3, hLive2⟩ =>
          ⟨hq3, H2, Hpriv2, privAddrs2, lkHeapLe_trans_d hLe1 hLe2, st3,
           fun q cq hqP hq0 r3 l3 R3 hm3 =>
             hLive2 q cq hqP (hLive12 q cq (hCurNeP q hqP) (hLive1 q cq hq0)) r3 l3 R3 hm3⟩)
        ih

public section

/-- **General Zero-Mock Freeing `sfDecGenSpec` Preservation (`sfDecGenSpec_pres_live`)**:
Handles ALL real-C0 `lk_dec` cases over `SfLiveDecState`:
1. Scalars & null (`no-op`),
2. Shared `H` objects (`rc ≥ 2 → rc - 1`, preserving `H ⊆_heap H'`),
3. Shared `Hpriv` objects (`rc ≥ 2 → rc - 1` inside `Hpriv`), AND
4. Last-ref `rc = 1` `Hpriv` objects (arbitrary-depth iterative freeing `sfDecDrainLoopSpec`
   across `del_cap = 0 -> 16` growth & `del_cap = 16` fast push!),
preserving `H ⊆_heap H'`, `P`, `kept`, and `live` on every pointer inside `P`! -/
theorem sfDecGenSpec_pres_live {rt p : BitVec 64} {H Hpriv : LkHeapMap}
    {privAddrs rest : List (BitVec 64)} {P : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post [i32]}
    (st : SfLiveDecState rt H Hpriv privAddrs LkHeapMap.empty [] (p :: rest) P kept m)
    (hDec : sfDecGenSpec (rt, p, ()) m Q (fun _ _ _ _ => False)) :
    sfDecGenSpec (rt, p, ()) m
      (fun (r, ()) m' => Q (r, ()) m' ∧
        ∃ H' Hpriv' privAddrs',
          H ⊆_heap H' ∧
          SfLiveDecState rt H' Hpriv' privAddrs' LkHeapMap.empty [] rest P kept m' ∧
          ∀ q cq, (∀ mP, P mP → q ∈ mP) →
            (∀ regs0 live0 R0, (MultiHeapInv rt regs0 live0 ⋆ R0) m → live0 q = some cq) →
            ∀ regs1 live1 R1, (MultiHeapInv rt regs1 live1 ⋆ R1) m' → live1 q = some cq)
      (fun _ _ _ _ => False) := by
  rcases hDec with hnf | ⟨hp0, hpNs, hdr, Rhdr, n, hrc1, hmHdr, hlp⟩
  · refine Or.inl ?_; dsimp only [lkDecNonFreeSpec] at hnf ⊢
    by_cases hsc : p = 0#64 ∨ isTaggedScalar p = true
    · rw [ite_eq_left hsc] at hnf ⊢
      exact ⟨hnf, H, Hpriv, privAddrs, lkHeapLe_refl_d H, sfLiveDec_dropScalar hsc st,
        fun _ _ _ hq0 _ _ _ h1 => hq0 _ _ _ h1⟩
    · rw [ite_eq_right hsc] at hnf ⊢
      have ⟨hp0, hpNst⟩ := not_or.mp hsc
      have hpNs : isTaggedScalar p = false := Bool.eq_false_iff.mpr hpNst
      rcases hnf with ⟨hdr, R, hnl, hmH, hk⟩
      obtain ⟨mR, hmHEq, hRm⟩ := sep_tighten_r hmH
      have hCountPos : 0 < (p :: rest).count p + sfPrivChildRefs Hpriv privAddrs p +
          sfPrivChildRefs LkHeapMap.empty [] p := by rw [List.count_cons_self]; omega
      refine ⟨hdr, Eq mR, hnl, hmHEq, fun m1 hm1 =>
        ⟨hk m1 (sep_mono_r (fun _ h => h ▸ hRm) hm1), ?_⟩⟩
      cases hpP : Hpriv p with
      | some oP =>
        have hpIn : p ∈ privAddrs := (st.domP p).mp ⟨oP, hpP⟩
        obtain ⟨Rp, hmP⟩ : ∃ R, (LeanObjHdr.bytesRep.atPtr p oP.hdr ⋆ R) m := by
          have t := st.mem; rw [lkHeapObjsMem_split_d st.ndP hpIn hpP] at t
          unfold LkHeapObj.atPtr at t; exact ⟨_, by fperm t⟩
        have hEq := sfHdr_agree hmH hmP
        have hne1 : oP.hdr.rc ≠ 1#32 := fun h => by
          rw [hEq, h] at hnl; exact absurd hnl (by decide)
        have w := st.objWf p oP (Or.inl hpP)
        have hgt1 : 1 < oP.hdr.rc.toNat := by
          have hpos : 0 < oP.hdr.rc.toNat := by
            have := w.2.2.2.2.2.1; exact Nat.pos_of_ne_zero fun hz =>
              this (BitVec.eq_of_toNat_eq hz)
          have hne1n : oP.hdr.rc.toNat ≠ 1 := fun h =>
            hne1 (BitVec.eq_of_toNat_eq h)
          omega
        obtain ⟨st1, hLive1⟩ := sfLiveDec_decHdr_Hpriv st hpP hgt1 w.2.2.2.2.2.2.1 hmHEq hm1
        exact ⟨H, _, privAddrs, lkHeapLe_refl_d H, st1, fun q cq _ => hLive1 q cq⟩
      | none =>
        obtain ⟨oH, hHp, hltP, hlt31⟩ := st.rcExt p hp0 hpNs hpP rfl hCountPos
        obtain ⟨hLe1, st1, hLive1⟩ := sfLiveDec_decHdr_H st hHp (by omega) hlt31 hmHEq hm1
        exact ⟨_, Hpriv, privAddrs, hLe1, st1, fun q cq _ => hLive1 q cq⟩
  · have hCountPos : 0 < (p :: rest).count p + sfPrivChildRefs Hpriv privAddrs p +
        sfPrivChildRefs LkHeapMap.empty [] p := by rw [List.count_cons_self]; omega
    cases hpP : Hpriv p with
    | none =>
      exfalso
      obtain ⟨oH, hHp, hltP, _⟩ := st.rcExt p hp0 hpNs hpP rfl hCountPos
      obtain ⟨mC, mRest, huC, hdC,
        ⟨regs0, live0, rm0, addrs0, dsR0, dsC0, hnd, hdom, _, _, _, _, hCoreM⟩, hRest⟩ :=
        sep_iff.mp (by fperm st.mem : (LkLiveHeapExtCoreDel rt H [] ⋆ _) m)
      obtain ⟨Rh, hmH⟩ : ∃ R, (LeanObjHdr.bytesRep.atPtr p oH.hdr ⋆ R) m := by
        have t := sep_iff.mpr ⟨mC, mRest, huC, hdC, hCoreM, hRest⟩
        rw [lkHeapObjsMem_split_d hnd ((hdom p).mp ⟨oH, hHp⟩) hHp] at t
        unfold LkHeapObj.atPtr at t; exact ⟨_, by fperm t⟩
      have hEq := sfHdr_agree hmHdr hmH
      rw [hEq] at hrc1; rw [hrc1] at hltP; simp at hltP
    | some oP =>
      have hpIn : p ∈ privAddrs := (st.domP p).mp ⟨oP, hpP⟩
      obtain ⟨Rp, hmP⟩ : ∃ R, (LeanObjHdr.bytesRep.atPtr p oP.hdr ⋆ R) m := by
        have t := st.mem; rw [lkHeapObjsMem_split_d st.ndP hpIn hpP] at t
        unfold LkHeapObj.atPtr at t; exact ⟨_, by fperm t⟩
      have hEq := sfHdr_agree hmHdr hmP
      have hrcP1 : oP.hdr.rc = 1#32 := hEq ▸ hrc1
      have hTot1 : (p :: rest).count p + sfPrivChildRefs Hpriv privAddrs p +
          sfPrivChildRefs LkHeapMap.empty [] p ≤ 1 := by
        have := st.rcPriv p oP hpP; rwa [hrcP1] at this
      have hRestZero : rest.count p = 0 ∧ sfPrivChildRefs Hpriv privAddrs p = 0 := by
        rw [List.count_cons_self] at hTot1
        simp only [sfPrivChildRefs, Nat.add_zero] at hTot1; omega
      let Hpriv' := Hpriv.erase p
      let privAddrs' := privAddrs.erase p
      have hSplitCh : ∀ q, sfPrivChildRefs Hpriv privAddrs q =
          oP.pay.children.count q + sfPrivChildRefs Hpriv' privAddrs' q :=
        fun q => sfPrivChildRefs_split_d st.ndP hpIn hpP
      have hCountDrop : ∀ q, (p :: rest).count q = (if p = q then 1 else 0) + rest.count q := by
        intro q; simp [List.count_cons, beq_iff_eq]; split <;> omega
      have wP := st.objWf p oP (Or.inl hpP)
      have st0 : SfLiveDecState rt H Hpriv' privAddrs' LkHeapMap.empty []
          (oP.pay.children ++ rest) (oP.atPtr p ⋆ P) kept m :=
        { mem := by
            have t := st.mem; rw [lkHeapObjsMem_split_d st.ndP hpIn hpP] at t; fperm t
          own := st.own
          disjP := fun bp hbp mP hmP =>
            sep_mem_of_left (by fperm hmP : (P ⋆ oP.atPtr p) mP) (st.disjP bp hbp)
          ndP := st.ndP.erase p
          ndQ := List.nodup_nil
          disjPQ := fun _ => Or.inr rfl
          domP := fun q => by
            rw [list_mem_erase_iff_d st.ndP, ← st.domP q]
            by_cases hqp : q = p
            · subst q; simp [Hpriv', LkHeapMap.erase]
            · simp [Hpriv', LkHeapMap.erase, hqp]
          domQ := st.domQ
          objWf := fun q oq hqo => by
            have hOld : Hpriv q = some oq ∨ LkHeapMap.empty q = some oq := by
              rcases hqo with hP | hQ
              · by_cases hqp : q = p
                · subst q; simp [Hpriv', LkHeapMap.erase] at hP
                · simp [Hpriv', LkHeapMap.erase, hqp] at hP; exact Or.inl hP
              · cases hQ
            exact st.objWf q oq hOld
          rcPriv := fun q oq hq => by
            have hqp : q ≠ p := fun h => by subst h; simp [Hpriv', LkHeapMap.erase] at hq
            simp only [Hpriv', LkHeapMap.erase, hqp, ↓reduceIte] at hq
            have h0 := st.rcPriv q oq hq; rw [hSplitCh q, hCountDrop q] at h0
            rw [List.count_append]; omega
          rcQueued := fun _ _ h => by cases h
          rcExt := fun q hq0 hqNs hqP _ hpos => by
            have hqp : q ≠ p := fun h => by
              subst h; rw [List.count_append] at hpos; have hsp := hSplitCh q
              simp only [sfPrivChildRefs, Nat.add_zero] at hpos; omega
            simp only [Hpriv', LkHeapMap.erase, hqp, ↓reduceIte] at hqP
            rw [List.count_append] at hpos ⊢
            have hsp := hSplitCh q; have hcd := hCountDrop q
            obtain ⟨oq, hHq, hltQ, hlt31⟩ := st.rcExt q hq0 hqNs hqP rfl (by omega)
            rw [hsp, hcd, ite_eq_right (Ne.symm hqp), Nat.zero_add] at hltQ
            exact ⟨oq, hHq, by omega, hlt31⟩ }
      exact Or.inr ⟨hp0, hpNs, hdr, Rhdr, n, hrc1, hmHdr,
        sfDecDrainLoopSpec_pres_live hp0 wP.2.2.2.1 wP.2.2.2.2.1 wP.2.2.2.2.2.2.2.1
          wP.2.2.2.2.2.2.2.2.1 wP.2.2.2.2.2.2.2.2.2 st.disjP st0 hlp⟩

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 reg_merge_d
#assert_std3 sfNameGenMem_region16_d
#assert_std3 lkExprMapHdrMem_region24_d
#assert_std3 lkExprPsetHdrMem_region24_d
#assert_std3 lkHeapLe_refl_d
#assert_std3 lkHeapLe_trans_d
#assert_std3 lkHeapObjsMem_eq_on_d
#assert_std3 lkHeapObjsMem_filter_split_d
#assert_std3 sfPrivChildRefs_eq_on_d
#assert_std3 sfPrivChildRefs_filter_le_d
#assert_std3 live_eq_of_extCoreLocal_q
#assert_std3 live_q_of_extCore
#assert_std3 live_q_elim
#assert_std3 LkLiveHeapExtCoreDel
#assert_std3 extCore_iff_delNil
#assert_std3 SfLiveDecState
#assert_std3 sfDecGenSpec_pres_live

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDestBase
