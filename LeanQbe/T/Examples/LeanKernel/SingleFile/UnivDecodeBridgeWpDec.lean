/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpOps
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Unconditional OOM-Safe `lk_dec` with `RawMap` & RC Worklist Conservation (`UnivDecodeBridgeWpDec`)

Architecture-free (`0` ISA imports, `set_option framecalc.check true`, `XPost := False`,
`0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`, `#assert_std3` on 100% of
public declarations) Wave-C Track-1 (`SF-C1`) `lk_dec` verification directly on compiled
`Runtime/LeanObj.lean` bodies with caller-owned `RawMap` allocations live in `rt->mh`:

1. **`lk_del_push_fresh_wp`:** extends `lkDelPushSpec` with `c0MheapRealloc_delStack`'s exact
   freshness witness
   `(if rm.delCap = 0 then live np = none else (live.erase rm.delStack) np = none)`,
   eliminating ANY side condition (`LkExtFramed`) on the caller frame `R`!
2. **`lk_dec_child_disj_wp`, `lk_drop_children_disj_wp`, `lk_dec_disj_wp`:**
   unconditional OOM-safe (sticky-freeze on `del_stack` OOM, zero `LkHasDelCap` precondition)
   FrameCalc WPs over `LkDecodeZoneCoreInv rt H Hq Q raw extraObjs popLive` across all 11
   upstream `lean.h` payload tags, preserving `LkObjCsSzWf`, `LkDecodeMpzWf`, and `LkRawDisj`.
3. **ST RC Conservation under `LkWorklistDropOomSafe` & `lk_dec_obj_wp`:**
   proves that every `LkWorklistDropOomSafe` trace from a last-ref root preserves `LkDecodeRcCons`,
   `LkDecodeNoDangling`, and `LkHeapLeOn (HeapReach H (fun q => 0 < rest q)) H H'`, discharging
   `lkDecObjSpec lkDecodeModel` unconditionally and supplying `lkDecObjChain_wp` for 1..5-arg OOM
   rollbacks!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpOps
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDecodeBridgeWpDec leaked arch imports: {arch.toList}"

public section

/-! ## 1. Freshness-Preserving `lk_del_push` Contract & WP (`lk_del_push_fresh_wp`) -/

/-- Exact `lk_del_push` spec propagating `c0MheapRealloc_delStack`'s buffer freshness
`(if rm.delCap = 0 then live np = none else (live.erase rm.delStack) np = none)`. -/
@[expose] def lkDelPushFreshSpec : Spec [i64, i64] [i64] :=
  fun (rt, o, ()) m Qpost _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (Q dsRest : List (BitVec 64)) (dsCapBytes : Nat) (R : Mem 64 → Prop),
      rm.delLen = Q.length ∧ rm.delLen ≤ rm.delCap ∧
      (rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0) ∧
      (0 < rm.delCap →
        rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
        rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ Q.length + dsRest.length = rm.delCap) ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
       lkDelStackMem rm Q dsRest dsCapBytes ⋆ R) m ∧
      if Q.length < rm.delCap then
        ∀ m',
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt { rm with delLen := Q.length + 1 } ⋆
           lkDelStackMem { rm with delLen := Q.length + 1 } (Q ++ [o]) dsRest.tail dsCapBytes ⋆
           R) m' → Qpost (1#64, ()) m'
      else
        ∀ ok m',
          ((ok = 0#64 ∧
            (0x08000000 < rm.delCap ∨
             MultiMayOom regs ((if rm.delCap = 0 then 16 else rm.delCap * 2) * 8)) ∧
            (MultiHeapInv rt regs live ⋆
             lkRtMetaMem rt { rm with oomDrops := (BitVec.ofNat 64 rm.oomDrops + 1#64).toNat } ⋆
             lkDelStackMem rm Q dsRest dsCapBytes ⋆ R) m') ∨
           (ok = 1#64 ∧
            ∃ (regs' : List RegionEntry) (np : BitVec 64) (newCap newCapBytes : Nat)
              (dsRest' : List (BitVec 64)),
              SameRegionsGeom regs regs' ∧
              newCap = (if rm.delCap = 0 then 16 else rm.delCap * 2) ∧
              np ≠ 0#64 ∧ np.toNat % 16 = 0 ∧ newCap * 8 ≤ newCapBytes ∧
              newCapBytes ≤ 2 ^ 64 ∧ (Q ++ [o]).length + dsRest'.length = newCap ∧
              (if rm.delCap = 0 then live np = none
               else (AllocMap.erase live rm.delStack) np = none) ∧
              let live' :=
                if rm.delCap = 0 then AllocMap.insert live np newCapBytes
                else AllocMap.insert (AllocMap.erase live rm.delStack) np newCapBytes
              let rm' := { rm with delStack := np, delLen := Q.length + 1, delCap := newCap }
              (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
               lkDelStackMem rm' (Q ++ [o]) dsRest' newCapBytes ⋆ R) m')) →
          Qpost (ok, ()) m'

theorem lkDelPushFreshSpec_xfree : lkDelPushFreshSpec.XFree := by xfree

theorem lk_del_push_fresh_wp (Γ : Env) (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) :
    ∀ xs m Qpost X, lkDelPushFreshSpec xs m Qpost X → Func.wp Γ lk_del_push.body xs m Qpost X := by
  dsimp [lk_del_push]; rintro ⟨rt, o, ⟨⟩⟩ m Qpost X
    ⟨regs, live, rm, Q, dsRest, dsCapBytes, R, hdelLen, hdelLe, hcap0, hcapPos, hm, hPost⟩
  have hcap_lt64 : rm.delCap < 2 ^ 64 := by
    by_cases h0 : rm.delCap = 0; · omega
    · have ⟨_, _, _, _, _⟩ := hcapPos (by omega); omega
  have hlen_tn : (BitVec.ofNat 64 rm.delLen).toNat = Q.length := by
    rw [hdelLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap_tn : (BitVec.ofNat 64 rm.delCap).toNat = rm.delCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  unfold Func.wp lk_del_push_body; unfold lkRtMetaMem at hm
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun _ m1 =>
      ∃ (regs1 : List RegionEntry) (live1 : AllocMap) (rm1 : LkRtMeta)
        (dsRest1 : List (BitVec 64)) (dsCapBytes1 : Nat),
        rm1.delLen = Q.length ∧ Q.length < rm1.delCap ∧ rm1.delCap * 8 ≤ dsCapBytes1 ∧
        dsCapBytes1 ≤ 2 ^ 64 ∧ Q.length + dsRest1.length = rm1.delCap ∧
        (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆
         lkDelStackMem rm1 Q dsRest1 dsCapBytes1 ⋆ R) m1 ∧
        ∀ m2, (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt { rm1 with delLen := Q.length + 1 } ⋆
          lkDelStackMem { rm1 with delLen := Q.length + 1 } (Q ++ [o]) dsRest1.tail
            dsCapBytes1 ⋆ R) m2 → Qpost (1#64, ()) m2) ?_ ?_
    · intro _J _ m1 ⟨regs1, live1, rm1, dsRest1, dsCapBytes1, hlen1, hlt1, hle1, hfit1,
          hsum1, hm1, hQ1⟩
      cases hds : dsRest1 with
      | nil => simp [hds] at hsum1; omega
      | cons d dsTail =>
          rw [hds] at hm1 hsum1; unfold lkDelStackMem at hm1
          rw [ite_eq_right (by omega : rm1.delCap ≠ 0)] at hm1; unfold lkRtMetaMem at hm1
          have hq_idx : Q.length < (Q ++ d :: dsTail).length := by simp
          have hmul : (BitVec.ofNat 64 rm.delLen * 8#64).toNat / 8 = Q.length := by
            rw [BitVec.toNat_mul, hlen_tn, show (8#64 : BitVec 64).toNat = 8 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
          have hq_add1 : BitVec.ofNat 64 rm.delLen + 1#64 = BitVec.ofNat 64 (Q.length + 1) := by
            rw [hdelLen, BitVec.ofNat_add]
          have hsetEq : (Q ++ d :: dsTail).set Q.length o = (Q ++ [o]) ++ dsTail := by
            induction Q with
            | nil => rfl
            | cons a as _ => simp [List.set_cons_succ]
          sym => fsteps; tactic =>
            rename_i m2 hm2; unfold lkRtMetaMem lkDelStackMem; dsimp only
            rw [ite_eq_right (by omega : rm1.delCap ≠ 0), hds, List.tail_cons,
              ← hsetEq, ← hq_add1]
            have hhm2 : (array64 rm1.delStack ((Q ++ d :: dsTail).set Q.length o) ⋆
                cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen + 1#64) ⋆
                cell64 (rt + 1552#64) rm1.delStack ⋆
                cell64 (rt + 1568#64) (BitVec.ofNat 64 rm1.delCap) ⋆
                cell64 (rt + 1576#64) (BitVec.ofNat 64 rm1.liveObjs) ⋆
                cell64 (rt + 1584#64) (BitVec.ofNat 64 rm1.liveMpzLimbs) ⋆
                cell64 (rt + 1592#64) (BitVec.ofNat 64 rm1.oomDrops) ⋆
                MultiHeapInv rt regs1 live1 ⋆
                region (rm1.delStack + BitVec.ofNat 64 (rm1.delCap * 8))
                  (dsCapBytes1 - rm1.delCap * 8) ⋆ R) m2 := by framecalc using hm2
            framecalc using hhm2
    · intro J hJ; by_cases hlt : Q.length < rm.delCap
      · rw [ite_eq_left hlt] at hPost
        have hne_bv : BitVec.ofNat 64 rm.delLen ≠ BitVec.ofNat 64 rm.delCap := fun heq => by
          have := congrArg BitVec.toNat heq; rw [hlen_tn, hcap_tn] at this; omega
        have ⟨_, _, hle, hfit, hsum⟩ := hcapPos (by omega)
        sym => fsteps_nogrp; tactic =>
          exact ⟨regs, live, rm, dsRest, dsCapBytes, hdelLen, hlt, hle, hfit, hsum,
            by unfold lkRtMetaMem; framecalc using hm, hPost⟩
      · rw [ite_eq_right hlt] at hPost
        have heq_len : Q.length = rm.delCap := by omega
        have heq_bv : BitVec.ofNat 64 rm.delLen = BitVec.ofNat 64 rm.delCap := by
          rw [hdelLen, heq_len]
        sym => fsteps_nogrp; ftactic =>
          let newCapNat := if rm.delCap = 0 then 16 else rm.delCap * 2
          refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
            (fun v m1 => v = BitVec.ofNat 64 newCapNat ∧ m1 = m) ?_ ?_
          · intro _J2 v m1 ⟨hv, rfl⟩; subst hv
            refine wp_join_group (fun _ m' => 0x08000000 < rm.delCap ∧ m' = m1) ?_ ?_
            · intro _J3 _ m' ⟨hbig, hm'⟩; subst hm'; dsimp only [Blocks.get]
              sym => fsteps; tactic =>
                rename_i hm2; left; refine ⟨rfl, Or.inl hbig, ?_⟩
                unfold lkRtMetaMem; dsimp only; rw [BitVec.ofNat_toNat]; framecalc using hm2
            · intro J3 hJ3; by_cases hbig : 0x08000000 < rm.delCap
              · have hnc_eq : newCapNat = rm.delCap * 2 := by
                  simp [newCapNat, show rm.delCap ≠ 0 by omega]
                have hbad : (BitVec.ofNat 64 newCapNat).ult (BitVec.ofNat 64 rm.delCap) = true ∨
                    (0x10000000#64 : BitVec 64).ult (BitVec.ofNat 64 newCapNat) = true := by
                  by_cases hwrap : newCapNat < 2 ^ 64
                  · right; have htn : (BitVec.ofNat 64 newCapNat).toNat = newCapNat := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwrap]
                    unfold BitVec.ult; rw [htn]
                    simp only [show (0x10000000#64 : BitVec 64).toNat = 0x10000000 from rfl,
                      decide_eq_true_eq]; omega
                  · left; unfold BitVec.ult; rw [hcap_tn, BitVec.toNat_ofNat, hnc_eq,
                      show (rm.delCap * 2) % 2 ^ 64 = rm.delCap * 2 - 2 ^ 64 by omega]
                    simp only [decide_eq_true_eq]; omega
                refine FC.Head.head_wp_cmp_ult rfl rfl ?_
                rcases hbad with h1 | h2
                · exact ⟨fun _ => hJ3 () m1 ⟨hbig, rfl⟩,
                    fun hf => absurd (h1.symm.trans hf) (by decide)⟩
                · by_cases h1 : (BitVec.ofNat 64 newCapNat).ult (BitVec.ofNat 64 rm.delCap) = true
                  · exact ⟨fun _ => hJ3 () m1 ⟨hbig, rfl⟩,
                      fun hf => absurd (h1.symm.trans hf) (by decide)⟩
                  · exact ⟨fun ht => absurd (ht.symm.trans (Bool.eq_false_iff.mpr h1)) (by decide),
                      fun _ => FC.Head.head_wp_cmp_ugt rfl rfl
                        ⟨fun _ => hJ3 () m1 ⟨hbig, rfl⟩,
                         fun hf => absurd (h2.symm.trans hf) (by decide)⟩⟩
              · have hnc_le : newCapNat ≤ 0x10000000 := by dsimp only [newCapNat]; split <;> omega
                have hnc_gt : rm.delCap < newCapNat := by dsimp only [newCapNat]; split <;> omega
                have hnc_tn : (BitVec.ofNat 64 newCapNat).toNat = newCapNat := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hg1 : (BitVec.ofNat 64 newCapNat).ult (BitVec.ofNat 64 rm.delCap) = false := by
                  unfold BitVec.ult; rw [hnc_tn, hcap_tn]; simp; omega
                have hg2 : (0x10000000#64 : BitVec 64).ult (BitVec.ofNat 64 newCapNat) = false := by
                  unfold BitVec.ult; rw [hnc_tn]; simp; omega
                refine FC.Head.head_wp_cmp_ult rfl rfl
                  ⟨fun ht => absurd (ht.symm.trans hg1) (by decide), fun _ =>
                   FC.Head.head_wp_cmp_ugt rfl rfl
                     ⟨fun ht => absurd (ht.symm.trans hg2) (by decide), fun _ => ?_⟩⟩
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
                  exact c0MheapRealloc_delStack (F := lkRtMetaMem rt rm ⋆ R) (by omega) hnc_gt
                    hnc_le hcap0 hcapPos (by unfold lkRtMetaMem; framecalc using hm)
                    fun np m2 hres => by
                    dsimp only; clear hm
                    rcases hres with ⟨rfl, hoom, hm2⟩ | ⟨hnp_ne, regs', newCapBytes, dsR', hgeom,
                        hnp_al, hsz_le', hnp_fit, hdsR'_len, hfresh_np, hm2⟩
                    · unfold lkRtMetaMem at hm2
                      sym => fsteps; tactic =>
                        rename_i hm3; left; refine ⟨rfl, Or.inr hoom, ?_⟩
                        unfold lkRtMetaMem; dsimp only; rw [BitVec.ofNat_toNat]
                        framecalc using hm3
                    · dsimp only at hm2; unfold lkRtMetaMem at hm2
                      sym => fsteps; tactic =>
                        rename_i hm3
                        let live1 := if rm.delCap = 0 then AllocMap.insert live np newCapBytes
                          else AllocMap.insert (AllocMap.erase live rm.delStack) np newCapBytes
                        let rm1 := { rm with delStack := np, delCap := newCapNat }
                        refine ⟨regs', live1, rm1, dsR', newCapBytes, hdelLen,
                          by dsimp only [rm1, newCapNat]; split <;> omega, hsz_le', hnp_fit,
                          hdsR'_len, ?_, fun m4 hm4 => ?_⟩
                        · unfold lkRtMetaMem lkDelStackMem
                          rw [ite_eq_right (by dsimp only [rm1, newCapNat]; split <;> omega)]
                          framecalc using hm3
                        · apply hPost 1#64 m4; right
                          refine ⟨rfl, regs', np, newCapNat, newCapBytes, dsR'.tail, hgeom,
                            rfl, hnp_ne, hnp_al, hsz_le', hnp_fit,
                            by cases dsR' with
                               | nil => simp at hdsR'_len; dsimp only [newCapNat] at hdsR'_len
                                        split at hdsR'_len <;> omega
                               | cons _ _ => simp at hdsR'_len ⊢; omega,
                            hfresh_np, by simpa using hm4⟩
          · intro J2 hJ2; by_cases hcz : rm.delCap = 0
            · have hbv0 : BitVec.ofNat 64 rm.delCap = 0#64 := by rw [hcz]
              have hnc16 : newCapNat = 16 := by simp [newCapNat, hcz]
              sym => fsteps; tactic => exact ⟨by rw [hnc16]; rfl, rfl⟩
            · have hbv_ne : BitVec.ofNat 64 rm.delCap ≠ 0#64 := fun hz => by
                have := congrArg BitVec.toNat hz; rw [hcap_tn] at this; exact hcz this
              have hnc2 : BitVec.ofNat 64 rm.delCap <<< (1 : BitVec 64) =
                  BitVec.ofNat 64 newCapNat := by
                apply BitVec.eq_of_toNat_eq
                change (BitVec.ofNat 64 rm.delCap <<< (1 : Nat)).toNat = _
                rw [BitVec.toNat_shiftLeft, hcap_tn, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
                simp [newCapNat, hcz]
              sym => fsteps; tactic => exact ⟨hnc2, rfl⟩

end

/-! ## 2. Private `LkDecodeZoneData` Repack Helpers (`0` `LkExtFramed`!) -/

private theorem lkDecodeZone_unpack {rt : BitVec 64} {H Hq : LkHeapMap} {Q : List (BitVec 64)}
    {raw : RawMap} {extraObjs : Nat} {popLive : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkDecodeZoneCoreInv rt H Hq Q raw extraObjs popLive ⋆ F) m) :
    ∃ w : LkDecodeZoneData rt H Hq Q raw extraObjs popLive, (w.mem ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, hw⟩, hF⟩ := sep_iff.mp hm
  exact ⟨w, sep_iff.mpr ⟨m1, m2, hu, hd, hw, hF⟩⟩

private theorem lkDecodeZone_pack {rt : BitVec 64} {H Hq : LkHeapMap} {Q : List (BitVec 64)}
    {raw : RawMap} {extraObjs : Nat} {popLive : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (w : LkDecodeZoneData rt H Hq Q raw extraObjs popLive) (hm : (w.mem ⋆ F) m) :
    (LkDecodeZoneCoreInv rt H Hq Q raw extraObjs popLive ⋆ F) m :=
  sep_mono (fun _ h => ⟨w, h⟩) hm

private theorem lkDecodeZone_disjoint_of_region {rt p : BitVec 64} {cap extraObjs : Nat}
    {H Hq : LkHeapMap} {Q : List (BitVec 64)} {raw : RawMap} {popLive : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (w : LkDecodeZoneData rt H Hq Q raw extraObjs popLive) (hpos : 0 < cap)
    (hm : (region p cap ⋆ w.mem ⋆ F) m) :
    p ∉ w.addrs ∧ p ∉ Q ∧ (0 < w.rm.delCap → p ≠ w.rm.delStack) ∧
    (∀ q o lc, (H q = some o ∨ Hq q = some o) → o.pay.mpzBuf? = some (p, lc) → False) := by
  dsimp only [LkDecodeZoneData.mem] at hm
  refine ⟨fun hp => ?_, fun hp => ?_, fun hcp heq => ?_, fun q o lc hqo hmb => ?_⟩
  · obtain ⟨o, hHo⟩ := (w.domH p).mpr hp
    exact sep_disjoint_mem_ne
      (show (region p cap ⋆ (lkHeapObjsMem H w.addrs ⋆ _)) m by framecalc using hm)
      (fun _ => region_mem_base hpos)
      (fun _ h => sep_mem_of_left h (fun _ => lkHeapObjsMem_mem_of_mem w.nd hp hHo)) rfl
  · obtain ⟨o, hQo⟩ := (w.domQ p).mpr hp
    exact sep_disjoint_mem_ne
      (show (region p cap ⋆ (lkHeapObjsMem Hq Q ⋆ _)) m by framecalc using hm)
      (fun _ => region_mem_base hpos)
      (fun _ h => sep_mem_of_left h (fun _ => lkHeapObjsMem_mem_of_mem w.qnd hp hQo)) rfl
  · subst heq
    have hsum := (w.capPos hcp).2.2.2.2
    exact sep_disjoint_mem_ne
      (show (region w.rm.delStack cap ⋆ (lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ _)) m by
        framecalc using hm)
      (fun _ => region_mem_base hpos)
      (fun _ h => sep_mem_of_left h (fun _ => lkDelStackMem_mem_base hcp hsum)) rfl
  · have hlc16 : 16 ≤ lc := by
      obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp
        (show (MultiHeapInv rt w.regs w.live ⋆ _) m by framecalc using hm)
      exact multiHeapInv_live_ge16 hmh ((w.objWf q o hqo).2.2.2.2.2.2.2 p lc hmb).2.2
    rcases hqo with hHq | hQq
    · exact sep_disjoint_mem_ne
        (show (region p cap ⋆ (lkHeapObjsMem H w.addrs ⋆ _)) m by framecalc using hm)
        (fun _ => region_mem_base hpos)
        (fun _ h => sep_mem_of_left h (fun _ =>
          lkHeapObjsMem_mem_mpzBuf_of_mem w.nd ((w.domH q).mp ⟨o, hHq⟩) hHq hmb (by omega))) rfl
    · exact sep_disjoint_mem_ne
        (show (region p cap ⋆ (lkHeapObjsMem Hq Q ⋆ _)) m by framecalc using hm)
        (fun _ => region_mem_base hpos)
        (fun _ h => sep_mem_of_left h (fun _ =>
          lkHeapObjsMem_mem_mpzBuf_of_mem w.qnd ((w.domQ q).mp ⟨o, hQq⟩) hQq hmb (by omega))) rfl

private theorem lkDecodeZone_update_hdr {rt c : BitVec 64} {eo : LkHeapObj} {hdr' : LeanObjHdr}
    {H Hq : LkHeapMap} {Q : List (BitVec 64)} {raw : RawMap} {extraObjs : Nat} {popLive : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hHc : H c = some eo) (hrc' : hdr'.rc ≠ 0#32)
    (htag : hdr'.tag = eo.hdr.tag) (hoth : hdr'.other = eo.hdr.other)
    (hcs : hdr'.csSz = eo.hdr.csSz)
    (hm : (LkDecodeZoneCoreInv rt H Hq Q raw extraObjs popLive ⋆ F) m) :
    ∃ G : Mem 64 → Prop,
      (LeanObjHdr.bytesRep.atPtr c eo.hdr ⋆ G) m ∧
      ∀ m', (LeanObjHdr.bytesRep.atPtr c hdr' ⋆ G) m' →
        (LkDecodeZoneCoreInv rt (H.insert c { eo with hdr := hdr' }) Hq Q raw extraObjs popLive ⋆
          F) m' := by
  obtain ⟨w, hmW⟩ := lkDecodeZone_unpack hm
  have hc_mem := (w.domH c).mp ⟨eo, hHc⟩; have hwf_c := w.objWf c eo (Or.inl hHc)
  let eo' : LkHeapObj := { eo with hdr := hdr' }
  have hpay' : eo'.pay.Wf eo'.hdr eo'.cap := by
    have h0 := hwf_c.2.2.2.2.2.1
    cases hp : eo.pay <;> rw [hp] at h0 <;> simpa [eo', hp, LkObjPayload.Wf, htag, hoth] using h0
  have hcs' : LkObjCsSzWf eo' := fun objs sc hp => by
    have h0 := hwf_c.2.2.2.2.2.2.1 objs sc hp; simpa [eo', hcs] using h0
  have hcongr := lkHeapObjsMem_congr (w.addrs.erase c) fun q hq =>
    (lkHeapMap_insert_ne H (ne_of_mem_erase_nodup w.nd hq) eo').symm
  have hsplit := lkHeapObjsMem_split_mem H w.nd hc_mem hHc
  have hsplit' := lkHeapObjsMem_split_mem (H.insert c eo') w.nd hc_mem (lkHeapMap_insert_self _ _ _)
  dsimp only [LkDecodeZoneData.mem] at hmW; rw [hsplit] at hmW; unfold LkHeapObj.atPtr at hmW
  let G : Mem 64 → Prop := eo.pay.atPtr c eo.cap ⋆ lkHeapObjsMem H (w.addrs.erase c) ⋆
    MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
    lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem Hq Q ⋆ F
  refine ⟨G, by dsimp only [G]; framecalc using hmW, fun m' hm' => ?_⟩
  let w' : LkDecodeZoneData rt (H.insert c eo') Hq Q raw extraObjs popLive :=
    { w with
      disjHQ := fun q => by
        by_cases hqc : q = c
        · subst hqc; exact Or.inr ((w.disjHQ q).resolve_left (by simp [hHc]))
        · rw [lkHeapMap_insert_ne _ hqc]; exact w.disjHQ q,
      domH := fun q => by
        by_cases hqc : q = c
        · subst hqc; simp [lkHeapMap_insert_self, hc_mem]
        · simp [lkHeapMap_insert_ne _ hqc, w.domH q],
      rawDisj := fun q d hqd => by
        have ⟨h1, h2, h3, h4⟩ := w.rawDisj q d hqd
        have hqc : q ≠ c := fun heq => by subst heq; rw [hHc] at h1; cases h1
        refine ⟨by rw [lkHeapMap_insert_ne _ hqc]; exact h1, h2, h3, fun r obj lc hro hmb => ?_⟩
        rcases hro with hH | hQ
        · by_cases hrc : r = c
          · subst r; rw [lkHeapMap_insert_self, Option.some.injEq] at hH; subst hH
            exact h4 c eo lc (Or.inl hHc) hmb
          · rw [lkHeapMap_insert_ne _ hrc] at hH; exact h4 r obj lc (Or.inl hH) hmb
        · exact h4 r obj lc (Or.inr hQ) hmb,
      objWf := fun q obj hqo => by
        rcases hqo with h1 | h2
        · by_cases hqc : q = c
          · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
            exact ⟨hwf_c.1, hwf_c.2.1, hwf_c.2.2.1, hrc', hwf_c.2.2.2.2.1, hpay', hcs',
              hwf_c.2.2.2.2.2.2.2⟩
          · rw [lkHeapMap_insert_ne _ hqc] at h1; exact w.objWf q obj (Or.inl h1)
        · exact w.objWf q obj (Or.inr h2),
      mpzWf := fun q obj ma ms md ls lc hqo hpay => by
        rcases hqo with h1 | h2
        · by_cases hqc : q = c
          · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
            exact w.mpzWf c eo ma ms md ls lc (Or.inl hHc) hpay
          · rw [lkHeapMap_insert_ne _ hqc] at h1
            exact w.mpzWf q obj ma ms md ls lc (Or.inl h1) hpay
        · exact w.mpzWf q obj ma ms md ls lc (Or.inr h2) hpay,
      liveDom := fun q => by
        rw [w.liveDom q]
        refine or5_congr Iff.rfl Iff.rfl Iff.rfl Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
        · rintro ⟨r, obj, lc, h1 | h2, hmb⟩
          · by_cases hrc : r = c
            · subst r; rw [hHc, Option.some.injEq] at h1; subst h1
              exact ⟨c, eo', lc, Or.inl (lkHeapMap_insert_self _ _ _), hmb⟩
            · exact ⟨r, obj, lc, Or.inl (by rw [lkHeapMap_insert_ne _ hrc]; exact h1), hmb⟩
          · exact ⟨r, obj, lc, Or.inr h2, hmb⟩
        · rintro ⟨r, obj, lc, h1 | h2, hmb⟩
          · by_cases hrc : r = c
            · subst r; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
              exact ⟨c, eo, lc, Or.inl hHc, hmb⟩
            · rw [lkHeapMap_insert_ne _ hrc] at h1; exact ⟨r, obj, lc, Or.inl h1, hmb⟩
          · exact ⟨r, obj, lc, Or.inr h2, hmb⟩ }
  refine lkDecodeZone_pack w' ?_
  dsimp only [LkDecodeZoneData.mem, w']; rw [hsplit', ← hcongr]
  unfold LkHeapObj.atPtr; dsimp only [eo', G] at hm' ⊢; framecalc using hm'

private theorem lkDecodeZone_push_fast_repack {rt c : BitVec 64} {eo : LkHeapObj}
    {H Hq : LkHeapMap} {Q : List (BitVec 64)} {raw : RawMap} {extraObjs : Nat}
    {popLive : AllocMap} {R : Mem 64 → Prop} {m1 : Mem 64}
    (w : LkDecodeZoneData rt H Hq Q raw extraObjs popLive)
    (hHc : H c = some eo) (hq_lt : Q.length < w.rm.delCap)
    (hm1 : (MultiHeapInv rt w.regs w.live ⋆
            lkRtMetaMem rt { w.rm with delLen := Q.length + 1 } ⋆
            lkDelStackMem { w.rm with delLen := Q.length + 1 } (Q ++ [c]) w.dsRest.tail
              w.dsCapBytes ⋆
            (eo.atPtr c ⋆ lkHeapObjsMem H (w.addrs.erase c) ⋆ lkHeapObjsMem Hq Q ⋆ R)) m1) :
    (LkDecodeZoneCoreInv rt (H.erase c) (Hq.insert c eo) (Q ++ [c]) raw extraObjs popLive ⋆
      R) m1 := by
  have hc_mem := (w.domH c).mp ⟨eo, hHc⟩; have hwf_c := w.objWf c eo (Or.inl hHc)
  have hc_notQ : c ∉ Q := fun hmemQ => by
    obtain ⟨_, hq⟩ := (w.domQ c).mpr hmemQ
    rcases w.disjHQ c with h1 | h2
    · rw [hHc] at h1; cases h1
    · rw [hq] at h2; cases h2
  have hqnd' : (Q ++ [c]).Nodup := by
    rw [List.nodup_append]
    exact ⟨w.qnd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      fun x hx y hy heq => by simp at hy; subst hy; subst heq; exact hc_notQ hx⟩
  have hcongrH := lkHeapObjsMem_congr (w.addrs.erase c) fun q hq =>
    (lkHeapMap_erase_ne H (ne_of_mem_erase_nodup w.nd hq)).symm
  have hcongrQ := lkHeapObjsMem_congr Q fun q hq =>
    (lkHeapMap_insert_ne Hq (p := c) (q := q) (fun heq => by subst heq; exact hc_notQ hq) eo).symm
  have hlen_er : (w.addrs.erase c).length + 1 = w.addrs.length := by
    rw [List.length_erase_of_mem hc_mem]; have := List.length_pos_of_mem hc_mem; omega
  have hmv : ∀ r o, (H r = some o ∨ Hq r = some o) ↔
      ((H.erase c) r = some o ∨ (Hq.insert c eo) r = some o) := fun r o => by
    by_cases hrc : r = c
    · subst hrc; simp [hHc, (w.disjHQ r).resolve_left (by simp [hHc]),
        lkHeapMap_erase_self, lkHeapMap_insert_self]
    · simp [lkHeapMap_erase_ne _ hrc, lkHeapMap_insert_ne _ hrc]
  let w' : LkDecodeZoneData rt (H.erase c) (Hq.insert c eo) (Q ++ [c]) raw extraObjs popLive :=
    { w with
      rm := { w.rm with delLen := Q.length + 1 }, addrs := w.addrs.erase c,
      dsRest := w.dsRest.tail, nd := List.Nodup.erase c w.nd, qnd := hqnd',
      disjHQ := fun q => by
        by_cases hqc : q = c
        · subst hqc; exact Or.inl (lkHeapMap_erase_self _ _)
        · rw [lkHeapMap_erase_ne _ hqc, lkHeapMap_insert_ne _ hqc]; exact w.disjHQ q,
      domH := fun q => by
        by_cases hqc : q = c
        · subst hqc
          exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
            fun h => absurd h (List.Nodup.not_mem_erase w.nd)⟩
        · simp only [lkHeapMap_erase_ne _ hqc, List.mem_erase_of_ne hqc]; exact w.domH q,
      domQ := fun q => by
        by_cases hqc : q = c
        · subst hqc; simp [lkHeapMap_insert_self]
        · simp only [lkHeapMap_insert_ne _ hqc, List.mem_append, List.mem_singleton,
            hqc, or_false]; exact w.domQ q,
      delLen := by simp, delLe := by dsimp only; omega,
      liveObjs := by have := w.liveObjs; simp; omega,
      cap0 := fun h0 => by dsimp only at h0; omega,
      capPos := fun hpos => by
        have ⟨a, b, d, e, hsum⟩ := w.capPos hpos; refine ⟨a, b, d, e, ?_⟩
        cases hds : w.dsRest with
        | nil => rw [hds] at hsum; simp at hsum; omega
        | cons _ _ => rw [hds] at hsum; simp at hsum ⊢; omega,
      rawDisj := fun q d hqd => by
        have ⟨h1, h2, h3, h4⟩ := w.rawDisj q d hqd
        have hqc : q ≠ c := fun heq => by subst heq; rw [hHc] at h1; cases h1
        exact ⟨by rw [lkHeapMap_erase_ne _ hqc]; exact h1,
          by rw [lkHeapMap_insert_ne _ hqc]; exact h2, h3,
          fun r obj lc hro hmb => h4 r obj lc ((hmv r obj).mpr hro) hmb⟩,
      objWf := fun q o hqo => w.objWf q o ((hmv q o).mpr hqo),
      mpzWf := fun q o ma ms md ls lc hqo => w.mpzWf q o ma ms md ls lc ((hmv q o).mpr hqo),
      liveDom := fun q => by
        rw [w.liveDom q]
        have hsm : (q ∈ w.addrs ∨ q ∈ Q) ↔ (q ∈ w.addrs.erase c ∨ q ∈ Q ++ [c]) := by
          by_cases hqc : q = c; · subst hqc; simp [hc_mem]
          · simp [List.mem_erase_of_ne hqc, hqc]
        refine or5_congr_ab hsm (or_congr Iff.rfl ⟨?_, ?_⟩)
        · rintro ⟨r, o, lc, hro, hmb⟩; exact ⟨r, o, lc, (hmv r o).mp hro, hmb⟩
        · rintro ⟨r, o, lc, hro, hmb⟩; exact ⟨r, o, lc, (hmv r o).mpr hro, hmb⟩ }
  refine lkDecodeZone_pack w' ?_
  dsimp only [LkDecodeZoneData.mem, w']
  rw [lkHeapObjsMem_append_singleton _ Q c (lkHeapMap_insert_self _ c eo), ← hcongrH, ← hcongrQ]
  framecalc using hm1

private theorem lkDecodeZone_push_grow_repack {rt c np : BitVec 64} {eo : LkHeapObj}
    {H Hq : LkHeapMap} {Q dsRest' : List (BitVec 64)} {raw : RawMap}
    {extraObjs newCap newCapBytes : Nat} {popLive : AllocMap} {regs' : List RegionEntry}
    {R : Mem 64 → Prop} {m m1 : Mem 64}
    (w : LkDecodeZoneData rt H Hq Q raw extraObjs popLive)
    (hHc : H c = some eo)
    (hPopMem : ∀ q d, popLive q = some d → ∀ mR, R mR → q ∈ mR)
    (hm_pre : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
               lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
               (eo.atPtr c ⋆ lkHeapObjsMem H (w.addrs.erase c) ⋆ lkHeapObjsMem Hq Q ⋆ R)) m)
    (hnc : newCap = (if w.rm.delCap = 0 then 16 else w.rm.delCap * 2))
    (hnp_ne : np ≠ 0#64) (hnc_le : newCap * 8 ≤ newCapBytes) (hnc_fit : newCapBytes ≤ 2 ^ 64)
    (hsum' : (Q ++ [c]).length + dsRest'.length = newCap)
    (hfresh_np : if w.rm.delCap = 0 then w.live np = none
                 else (AllocMap.erase w.live w.rm.delStack) np = none)
    (hm1 :
      let live' :=
        if w.rm.delCap = 0 then AllocMap.insert w.live np newCapBytes
        else AllocMap.insert (AllocMap.erase w.live w.rm.delStack) np newCapBytes
      let rm' := { w.rm with delStack := np, delLen := Q.length + 1, delCap := newCap }
      (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
       lkDelStackMem rm' (Q ++ [c]) dsRest' newCapBytes ⋆
       (eo.atPtr c ⋆ lkHeapObjsMem H (w.addrs.erase c) ⋆ lkHeapObjsMem Hq Q ⋆ R)) m1) :
    (LkDecodeZoneCoreInv rt (H.erase c) (Hq.insert c eo) (Q ++ [c]) raw extraObjs popLive ⋆
      R) m1 := by
  dsimp only at hm1
  let live' : AllocMap :=
    if w.rm.delCap = 0 then AllocMap.insert w.live np newCapBytes
    else AllocMap.insert (AllocMap.erase w.live w.rm.delStack) np newCapBytes
  let rm' : LkRtMeta := { w.rm with delStack := np, delLen := Q.length + 1, delCap := newCap }
  have hnc_pos : 0 < newCap := by subst hnc; split <;> omega
  have hPopDisj : ∀ q d, popLive q = some d → 0 < w.rm.delCap → q ≠ w.rm.delStack := by
    intro q d hqd hpos heq; subst heq
    have hsum := (w.capPos hpos).2.2.2.2
    exact sep_disjoint_mem_ne
      (show (lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ (R ⋆ _)) m by framecalc using hm_pre)
      (fun _ => lkDelStackMem_mem_base hpos hsum)
      (fun _ h => sep_mem_of_left h (hPopMem _ d hqd)) rfl
  have hds_disj : 0 < w.rm.delCap →
      w.rm.delStack ∉ w.addrs ∧ w.rm.delStack ∉ Q ∧
      (∀ d, raw w.rm.delStack = some d → False) ∧
      (∀ d, popLive w.rm.delStack = some d → False) ∧
      (∀ q o lc, (H q = some o ∨ Hq q = some o) →
        o.pay.mpzBuf? = some (w.rm.delStack, lc) → False) := fun hpos => by
    have hsplit_c := lkHeapObjsMem_split_mem H w.nd ((w.domH c).mp ⟨eo, hHc⟩) hHc
    have hm_ds : (lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
        (lkHeapObjsMem H w.addrs ⋆ (lkHeapObjsMem Hq Q ⋆
         MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆ R))) m := by
      rw [hsplit_c]; framecalc using hm_pre
    have hsum := (w.capPos hpos).2.2.2.2
    refine ⟨fun hp => ?_, fun hp => ?_,
      fun d hd => (w.rawDisj _ d hd).2.2.1 hpos rfl,
      fun d hd => hPopDisj _ d hd hpos rfl,
      fun q o lc hqo hmb => ?_⟩
    · obtain ⟨o, hHo⟩ := (w.domH _).mpr hp
      exact sep_disjoint_mem_ne hm_ds (fun _ hds => lkDelStackMem_mem_base hpos hsum hds)
        (fun _ h => sep_mem_of_left h (fun _ hm' => lkHeapObjsMem_mem_of_mem w.nd hp hHo hm')) rfl
    · obtain ⟨o, hQo⟩ := (w.domQ _).mpr hp
      exact sep_disjoint_mem_ne (show (lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
          (lkHeapObjsMem Hq Q ⋆ _)) m by framecalc using hm_ds)
        (fun _ hds => lkDelStackMem_mem_base hpos hsum hds)
        (fun _ h => sep_mem_of_left h (fun _ hm' => lkHeapObjsMem_mem_of_mem w.qnd hp hQo hm')) rfl
    · have hlc16 : 16 ≤ lc := by
        obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp
          (show (MultiHeapInv rt w.regs w.live ⋆ _) m by framecalc using hm_pre)
        exact multiHeapInv_live_ge16 hmh ((w.objWf q o hqo).2.2.2.2.2.2.2 _ lc hmb).2.2
      rcases hqo with hHq | hQq
      · exact sep_disjoint_mem_ne hm_ds (fun _ hds => lkDelStackMem_mem_base hpos hsum hds)
          (fun _ h => sep_mem_of_left h (fun _ hm' =>
            lkHeapObjsMem_mem_mpzBuf_of_mem w.nd ((w.domH q).mp ⟨o, hHq⟩) hHq hmb
              (by omega) hm')) rfl
      · exact sep_disjoint_mem_ne (show (lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
            (lkHeapObjsMem Hq Q ⋆ _)) m by framecalc using hm_ds)
          (fun _ hds => lkDelStackMem_mem_base hpos hsum hds)
          (fun _ h => sep_mem_of_left h (fun _ hm' =>
            lkHeapObjsMem_mem_mpzBuf_of_mem w.qnd ((w.domQ q).mp ⟨o, hQq⟩) hQq hmb
              (by omega) hm')) rfl
  -- From `hfresh_np` + `hds_disj`, `np` is disjoint from `addrs`, `Q`, `raw`, `popLive`, `mpzBufs`.
  have hnp_not_live_other :
      ∀ (hnotds : 0 < w.rm.delCap → np ≠ w.rm.delStack), w.live np = none := by
    intro hnotds
    by_cases h0 : w.rm.delCap = 0
    · rw [ite_eq_left h0] at hfresh_np; exact hfresh_np
    · rw [ite_eq_right h0, AllocMap.erase_ne _ (hnotds (by omega))] at hfresh_np; exact hfresh_np
  have hnp_notA : np ∉ w.addrs := fun hp => by
    obtain ⟨o, hHo⟩ := (w.domH np).mpr hp
    have hnotds : 0 < w.rm.delCap → np ≠ w.rm.delStack := fun hpos heq =>
      (hds_disj hpos).1 (heq ▸ hp)
    have hl := (w.objWf np o (Or.inl hHo)).2.2.2.2.1
    rw [hnp_not_live_other hnotds] at hl; cases hl
  have hnp_notQ : np ∉ Q := fun hp => by
    obtain ⟨o, hQo⟩ := (w.domQ np).mpr hp
    have hnotds : 0 < w.rm.delCap → np ≠ w.rm.delStack := fun hpos heq =>
      (hds_disj hpos).2.1 (heq ▸ hp)
    have hl := (w.objWf np o (Or.inr hQo)).2.2.2.2.1
    rw [hnp_not_live_other hnotds] at hl; cases hl
  have hnp_notRaw : ∀ d, raw np = some d → False := fun d hd => by
    have hnotds : 0 < w.rm.delCap → np ≠ w.rm.delStack := fun hpos heq =>
      (w.rawDisj np d hd).2.2.1 hpos heq
    have hl := w.rawInLive np d hd
    rw [hnp_not_live_other hnotds] at hl; cases hl
  have hnp_notPop : ∀ d, popLive np = some d → False := fun d hd => by
    have hnotds : 0 < w.rm.delCap → np ≠ w.rm.delStack := fun hpos heq =>
      hPopDisj np d hd hpos heq
    have hl := w.popInLive np d hd
    rw [hnp_not_live_other hnotds] at hl; cases hl
  have hnp_notMpz : ∀ q o lc, (H q = some o ∨ Hq q = some o) →
      o.pay.mpzBuf? = some (np, lc) → False := fun q o lc hqo hmb => by
    have hnotds : 0 < w.rm.delCap → np ≠ w.rm.delStack := fun hpos heq =>
      (hds_disj hpos).2.2.2.2 q o lc hqo (heq ▸ hmb)
    have hl := ((w.objWf q o hqo).2.2.2.2.2.2.2 np lc hmb).2.2
    rw [hnp_not_live_other hnotds] at hl; cases hl
  have hlive_eq : ∀ q, q ≠ np → (0 < w.rm.delCap → q ≠ w.rm.delStack) → live' q = w.live q := by
    intro q hqnp hqds; dsimp only [live']
    by_cases h0 : w.rm.delCap = 0
    · rw [ite_eq_left h0, AllocMap.insert_ne _ hqnp]
    · rw [ite_eq_right h0, AllocMap.insert_ne _ hqnp, AllocMap.erase_ne _ (hqds (by omega))]
  have hlive_np : live' np = some newCapBytes := by
    dsimp only [live']; split <;> exact AllocMap.insert_self _ _ _
  have hc_mem := (w.domH c).mp ⟨eo, hHc⟩
  have hc_notQ : c ∉ Q := fun hmemQ => by
    obtain ⟨_, hq⟩ := (w.domQ c).mpr hmemQ
    rcases w.disjHQ c with h1 | h2
    · rw [hHc] at h1; cases h1
    · rw [hq] at h2; cases h2
  have hqnd' : (Q ++ [c]).Nodup := by
    rw [List.nodup_append]
    exact ⟨w.qnd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      fun x hx y hy heq => by simp at hy; subst hy; subst heq; exact hc_notQ hx⟩
  have hcongrH := lkHeapObjsMem_congr (w.addrs.erase c) fun q hq =>
    (lkHeapMap_erase_ne H (ne_of_mem_erase_nodup w.nd hq)).symm
  have hcongrQ := lkHeapObjsMem_congr Q fun q hq =>
    (lkHeapMap_insert_ne Hq (p := c) (q := q) (fun heq => by subst heq; exact hc_notQ hq) eo).symm
  have hlen_er : (w.addrs.erase c).length + 1 = w.addrs.length := by
    rw [List.length_erase_of_mem hc_mem]; have := List.length_pos_of_mem hc_mem; omega
  have hmv : ∀ r o, (H r = some o ∨ Hq r = some o) ↔
      ((H.erase c) r = some o ∨ (Hq.insert c eo) r = some o) := fun r o => by
    by_cases hrc : r = c
    · subst hrc; simp [hHc, (w.disjHQ r).resolve_left (by simp [hHc]),
        lkHeapMap_erase_self, lkHeapMap_insert_self]
    · simp [lkHeapMap_erase_ne _ hrc, lkHeapMap_insert_ne _ hrc]
  let w' : LkDecodeZoneData rt (H.erase c) (Hq.insert c eo) (Q ++ [c]) raw extraObjs popLive :=
    { w with
      regs := regs', live := live', rm := rm', addrs := w.addrs.erase c, dsRest := dsRest',
      dsCapBytes := newCapBytes, nd := List.Nodup.erase c w.nd, qnd := hqnd',
      disjHQ := fun q => by
        by_cases hqc : q = c
        · subst hqc; exact Or.inl (lkHeapMap_erase_self _ _)
        · rw [lkHeapMap_erase_ne _ hqc, lkHeapMap_insert_ne _ hqc]; exact w.disjHQ q,
      domH := fun q => by
        by_cases hqc : q = c
        · subst hqc
          exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
            fun h => absurd h (List.Nodup.not_mem_erase w.nd)⟩
        · simp only [lkHeapMap_erase_ne _ hqc, List.mem_erase_of_ne hqc]; exact w.domH q,
      domQ := fun q => by
        by_cases hqc : q = c
        · subst hqc; simp [lkHeapMap_insert_self]
        · simp only [lkHeapMap_insert_ne _ hqc, List.mem_append, List.mem_singleton,
            hqc, or_false]; exact w.domQ q,
      delLen := by simp [rm'], delLe := by dsimp only [rm']; simp at hsum'; omega,
      liveObjs := by have := w.liveObjs; dsimp only [rm']; simp; omega,
      cap0 := fun h0 => by dsimp only [rm'] at h0; omega,
      capPos := fun _ => ⟨hnp_ne, hlive_np, hnc_le, hnc_fit, hsum'⟩,
      rawInLive := fun q d hqd => by
        have hqnp : q ≠ np := fun heq => hnp_notRaw d (heq ▸ hqd)
        have hqds : 0 < w.rm.delCap → q ≠ w.rm.delStack := fun hp heq =>
          (w.rawDisj q d hqd).2.2.1 hp heq
        rw [hlive_eq q hqnp hqds]; exact w.rawInLive q d hqd,
      popInLive := fun q d hqd => by
        have hqnp : q ≠ np := fun heq => hnp_notPop d (heq ▸ hqd)
        have hqds : 0 < w.rm.delCap → q ≠ w.rm.delStack := fun hp heq =>
          hPopDisj q d hqd hp heq
        rw [hlive_eq q hqnp hqds]; exact w.popInLive q d hqd,
      rawDisj := fun q d hqd => by
        have ⟨h1, h2, _, h4⟩ := w.rawDisj q d hqd
        have hqc : q ≠ c := fun heq => by subst heq; rw [hHc] at h1; cases h1
        have hqnp : q ≠ np := fun heq => hnp_notRaw d (heq ▸ hqd)
        exact ⟨by rw [lkHeapMap_erase_ne _ hqc]; exact h1,
          by rw [lkHeapMap_insert_ne _ hqc]; exact h2,
          fun _ => hqnp, fun r obj lc hro hmb => h4 r obj lc ((hmv r obj).mpr hro) hmb⟩,
      objWf := fun q o hqo => by
        have hqo0 := (hmv q o).mpr hqo
        have hwf_q := w.objWf q o hqo0
        have hq_mem : q ∈ w.addrs ∨ q ∈ Q :=
          hqo0.elim (fun h1 => Or.inl ((w.domH q).mp ⟨o, h1⟩))
            (fun h2 => Or.inr ((w.domQ q).mp ⟨o, h2⟩))
        have hqnp : q ≠ np := fun heq => hq_mem.elim (fun h => hnp_notA (heq ▸ h))
          (fun h => hnp_notQ (heq ▸ h))
        have hqds : 0 < w.rm.delCap → q ≠ w.rm.delStack := fun hp heq =>
          hq_mem.elim (fun h => (hds_disj hp).1 (heq ▸ h))
            (fun h => (hds_disj hp).2.1 (heq ▸ h))
        refine ⟨hwf_q.1, hwf_q.2.1, hwf_q.2.2.1, hwf_q.2.2.2.1,
          by rw [hlive_eq q hqnp hqds]; exact hwf_q.2.2.2.2.1, hwf_q.2.2.2.2.2.1,
          hwf_q.2.2.2.2.2.2.1, fun d l hdl => ?_⟩
        have ⟨a, b, hl⟩ := hwf_q.2.2.2.2.2.2.2 d l hdl
        have hdnp : d ≠ np := fun heq => hnp_notMpz q o l hqo0 (heq ▸ hdl)
        have hdds : 0 < w.rm.delCap → d ≠ w.rm.delStack := fun hp heq =>
          (hds_disj hp).2.2.2.2 q o l hqo0 (heq ▸ hdl)
        exact ⟨a, b, by rw [hlive_eq d hdnp hdds]; exact hl⟩,
      mpzWf := fun q o ma ms md ls lc hqo => w.mpzWf q o ma ms md ls lc ((hmv q o).mpr hqo),
      liveDom := fun q => by
        by_cases hqnp : q = np
        · subst hqnp
          exact ⟨fun _ => Or.inr (Or.inr (Or.inl ⟨hnc_pos, rfl⟩)), fun _ => ⟨newCapBytes, hlive_np⟩⟩
        · by_cases hqds : 0 < w.rm.delCap ∧ q = w.rm.delStack
          · rcases hqds with ⟨hpos, rfl⟩
            have hnone : live' w.rm.delStack = none := by
              dsimp only [live']; rw [ite_eq_right (by omega : w.rm.delCap ≠ 0),
                AllocMap.insert_ne _ hqnp, AllocMap.erase_self]
            refine ⟨fun ⟨_, h⟩ => (by rw [hnone] at h; cases h), fun h => False.elim ?_⟩
            rcases h with h1 | h2 | ⟨_, h3⟩ | ⟨d, h4⟩ | ⟨d, h5⟩ | ⟨r, o, lc, hro, hmb⟩
            · exact (hds_disj hpos).1 (List.mem_of_mem_erase h1)
            · rcases List.mem_append.mp h2 with hQ | hC
              · exact (hds_disj hpos).2.1 hQ
              · simp at hC; subst hC; exact (hds_disj hpos).1 hc_mem
            · exact hqnp h3
            · exact (hds_disj hpos).2.2.1 d h4
            · exact (hds_disj hpos).2.2.2.1 d h5
            · exact (hds_disj hpos).2.2.2.2 r o lc ((hmv r o).mpr hro) hmb
          · have hqds' : 0 < w.rm.delCap → q ≠ w.rm.delStack := fun hp heq => hqds ⟨hp, heq⟩
            rw [hlive_eq q hqnp hqds', w.liveDom q]
            have hsm : (q ∈ w.addrs ∨ q ∈ Q) ↔ (q ∈ w.addrs.erase c ∨ q ∈ Q ++ [c]) := by
              by_cases hqc : q = c; · subst hqc; simp [hc_mem]
              · simp [List.mem_erase_of_ne hqc, hqc]
            have hds_iff : (0 < w.rm.delCap ∧ q = w.rm.delStack) ↔ (0 < newCap ∧ q = np) :=
              ⟨fun h => absurd h hqds, fun ⟨_, h⟩ => absurd h hqnp⟩
            have hmpz_iff :
                (∃ r o lc, (H r = some o ∨ Hq r = some o) ∧ o.pay.mpzBuf? = some (q, lc)) ↔
                (∃ r o lc, ((H.erase c) r = some o ∨ (Hq.insert c eo) r = some o) ∧
                  o.pay.mpzBuf? = some (q, lc)) :=
              ⟨fun ⟨r, o, lc, hro, hmb⟩ => ⟨r, o, lc, (hmv r o).mp hro, hmb⟩,
               fun ⟨r, o, lc, hro, hmb⟩ => ⟨r, o, lc, (hmv r o).mpr hro, hmb⟩⟩
            have h5 := or_congr hsm (or_congr hds_iff
              (or_congr (Iff.rfl (a := ∃ d, raw q = some d))
                (or_congr (Iff.rfl (a := ∃ d, popLive q = some d)) hmpz_iff)))
            simpa only [or_assoc] using h5 }
  refine lkDecodeZone_pack w' ?_
  dsimp only [LkDecodeZoneData.mem, w']
  rw [lkHeapObjsMem_append_singleton _ Q c (lkHeapMap_insert_self _ c eo), ← hcongrH, ← hcongrQ]
  framecalc using hm1

private theorem lkDecodeZone_oom_freeze_repack {rt c : BitVec 64} {eo : LkHeapObj}
    {H Hq : LkHeapMap} {Q : List (BitVec 64)} {raw : RawMap} {extraObjs : Nat}
    {popLive : AllocMap} {R : Mem 64 → Prop} {m2 : Mem 64}
    (w : LkDecodeZoneData rt H Hq Q raw extraObjs popLive)
    (hHc : H c = some eo)
    (hm2 : (cell64 c ({ eo.hdr with rc := lkRcStuckSt } : LeanObjHdr).toWord ⋆
            eo.pay.atPtr c eo.cap ⋆ lkHeapObjsMem H (w.addrs.erase c) ⋆
            MultiHeapInv rt w.regs w.live ⋆
            lkRtMetaMem rt { w.rm with oomDrops := (BitVec.ofNat 64 w.rm.oomDrops + 1#64).toNat } ⋆
            lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem Hq Q ⋆ R) m2) :
    (LkDecodeZoneCoreInv rt (H.insert c { eo with hdr := { eo.hdr with rc := lkRcStuckSt } })
       Hq Q raw extraObjs popLive ⋆ R) m2 := by
  let rm1 : LkRtMeta := { w.rm with oomDrops := (BitVec.ofNat 64 w.rm.oomDrops + 1#64).toNat }
  have hdel_eq : lkDelStackMem rm1 Q w.dsRest w.dsCapBytes =
      lkDelStackMem w.rm Q w.dsRest w.dsCapBytes := rfl
  have hc_mem := (w.domH c).mp ⟨eo, hHc⟩; have hwf_c := w.objWf c eo (Or.inl hHc)
  let eo' : LkHeapObj := { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }
  have hpay_wf' : eo'.pay.Wf eo'.hdr eo'.cap := by
    have h0 := hwf_c.2.2.2.2.2.1
    cases hp : eo.pay <;> rw [hp] at h0 <;> simpa [eo', hp, LkObjPayload.Wf] using h0
  have hcs_wf' : LkObjCsSzWf eo' := fun objs sc hp => hwf_c.2.2.2.2.2.2.1 objs sc hp
  have hcongr := lkHeapObjsMem_congr (w.addrs.erase c) fun q hq =>
    (lkHeapMap_insert_ne H (ne_of_mem_erase_nodup w.nd hq) eo').symm
  let w' : LkDecodeZoneData rt (H.insert c eo') Hq Q raw extraObjs popLive :=
    { w with
      rm := rm1,
      disjHQ := fun q => by
        by_cases hqc : q = c
        · subst hqc; exact Or.inr ((w.disjHQ q).resolve_left (by simp [hHc]))
        · rw [lkHeapMap_insert_ne _ hqc]; exact w.disjHQ q,
      domH := fun q => by
        by_cases hqc : q = c
        · subst hqc; simp [lkHeapMap_insert_self, hc_mem]
        · simp [lkHeapMap_insert_ne _ hqc, w.domH q],
      rawDisj := fun q d hqd => by
        have ⟨h1, h2, h3, h4⟩ := w.rawDisj q d hqd
        have hqc : q ≠ c := fun heq => by subst heq; rw [hHc] at h1; cases h1
        refine ⟨by rw [lkHeapMap_insert_ne _ hqc]; exact h1, h2, h3, fun r obj lc hro hmb => ?_⟩
        rcases hro with hH | hQ
        · by_cases hrc : r = c
          · subst r; rw [lkHeapMap_insert_self, Option.some.injEq] at hH; subst hH
            exact h4 c eo lc (Or.inl hHc) hmb
          · rw [lkHeapMap_insert_ne _ hrc] at hH; exact h4 r obj lc (Or.inl hH) hmb
        · exact h4 r obj lc (Or.inr hQ) hmb,
      objWf := fun q o hqo => by
        rcases hqo with h1 | h2
        · by_cases hqc : q = c
          · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
            exact ⟨hwf_c.1, hwf_c.2.1, hwf_c.2.2.1, (by decide : lkRcStuckSt ≠ 0#32),
              hwf_c.2.2.2.2.1, hpay_wf', hcs_wf', hwf_c.2.2.2.2.2.2.2⟩
          · rw [lkHeapMap_insert_ne _ hqc] at h1; exact w.objWf q o (Or.inl h1)
        · exact w.objWf q o (Or.inr h2),
      mpzWf := fun q o ma ms md ls lc hqo hpay => by
        rcases hqo with h1 | h2
        · by_cases hqc : q = c
          · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
            exact w.mpzWf c eo ma ms md ls lc (Or.inl hHc) hpay
          · rw [lkHeapMap_insert_ne _ hqc] at h1; exact w.mpzWf q o ma ms md ls lc (Or.inl h1) hpay
        · exact w.mpzWf q o ma ms md ls lc (Or.inr h2) hpay,
      liveDom := fun q => by
        rw [w.liveDom q]
        refine or5_congr Iff.rfl Iff.rfl Iff.rfl Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
        · rintro ⟨r, o, lc, h1 | h2, hmb⟩
          · by_cases hrc : r = c
            · subst r; rw [hHc, Option.some.injEq] at h1; subst h1
              exact ⟨c, eo', lc, Or.inl (lkHeapMap_insert_self _ _ _), hmb⟩
            · exact ⟨r, o, lc, Or.inl (by rw [lkHeapMap_insert_ne _ hrc]; exact h1), hmb⟩
          · exact ⟨r, o, lc, Or.inr h2, hmb⟩
        · rintro ⟨r, o, lc, h1 | h2, hmb⟩
          · by_cases hrc : r = c
            · subst r; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
              exact ⟨c, eo, lc, Or.inl hHc, hmb⟩
            · rw [lkHeapMap_insert_ne _ hrc] at h1; exact ⟨r, o, lc, Or.inl h1, hmb⟩
          · exact ⟨r, o, lc, Or.inr h2, hmb⟩ }
  refine lkDecodeZone_pack w' ?_
  dsimp only [LkDecodeZoneData.mem, w']
  rw [hdel_eq, lkHeapObjsMem_split_mem (H.insert c eo') w.nd hc_mem (lkHeapMap_insert_self _ c eo')]
  unfold LkHeapObj.atPtr; rw [← hcongr]
  change (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt rm1 ⋆
    lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
    ((cell64 c ({ eo.hdr with rc := lkRcStuckSt } : LeanObjHdr).toWord ⋆ eo.pay.atPtr c eo.cap) ⋆
     lkHeapObjsMem H (w.addrs.erase c)) ⋆ lkHeapObjsMem Hq Q ⋆ R) m2
  framecalc using hm2

private theorem lkDecodeZone_erase_pop {rt p : BitVec 64} {cap extraObjs extraObjs' : Nat}
    {H Hq : LkHeapMap} {Q : List (BitVec 64)} {raw : RawMap} {popLive' : AllocMap}
    {rm' : LkRtMeta} {regs' : List RegionEntry} {F : Mem 64 → Prop} {m' : Mem 64}
    (w : LkDecodeZoneData rt H Hq Q raw extraObjs (AllocMap.insert popLive' p cap))
    (hdelLen : rm'.delLen = Q.length) (hdelLe : rm'.delLen ≤ rm'.delCap)
    (hliveObjs : rm'.liveObjs = w.addrs.length + Q.length + extraObjs')
    (hdelSame : rm'.delCap = w.rm.delCap ∧ rm'.delStack = w.rm.delStack)
    (hpop' : ∀ q c, popLive' q = some c → q ≠ p ∧ w.live q = some c)
    (hdisj : p ∉ w.addrs ∧ p ∉ Q ∧ (0 < w.rm.delCap → p ≠ w.rm.delStack) ∧
      (∀ q o lc, (H q = some o ∨ Hq q = some o) → o.pay.mpzBuf? = some (p, lc) → False))
    (hm' : ((MultiHeapInv rt regs' (AllocMap.erase w.live p) ⋆ lkRtMetaMem rt rm' ⋆
      lkDelStackMem rm' Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem Hq Q) ⋆
      F) m') :
    (LkDecodeZoneCoreInv rt H Hq Q raw extraObjs' popLive' ⋆ F) m' := by
  have hp_notRaw : raw p = none := by
    cases hr : raw p with
    | none => rfl
    | some c =>
      have := w.rawDisjPop p c hr; rw [AllocMap.insert_self] at this; cases this
  let w' : LkDecodeZoneData rt H Hq Q raw extraObjs' popLive' :=
    { w with
      regs := regs', live := AllocMap.erase w.live p, rm := rm',
      delLen := hdelLen, delLe := hdelLe, liveObjs := hliveObjs,
      cap0 := fun h0 => by rw [hdelSame.1] at h0; rw [hdelSame.2]; exact w.cap0 h0,
      capPos := fun hpos => by
        rw [hdelSame.1] at hpos; rw [hdelSame.1, hdelSame.2]
        have ⟨a, b, d, e, f⟩ := w.capPos hpos
        exact ⟨a, by rw [AllocMap.erase_ne _ (Ne.symm (hdisj.2.2.1 hpos))]; exact b, d, e, f⟩,
      rawInLive := fun q c hqc => by
        have hqp : q ≠ p := fun heq => by subst heq; rw [hp_notRaw] at hqc; cases hqc
        rw [AllocMap.erase_ne _ hqp]; exact w.rawInLive q c hqc,
      popInLive := fun q c hqc => by
        have ⟨hne, hl⟩ := hpop' q c hqc; rw [AllocMap.erase_ne _ hne]; exact hl,
      rawDisj := fun q c hqc => by
        have ⟨h1, h2, h3, h4⟩ := w.rawDisj q c hqc
        exact ⟨h1, h2, fun hp => by rw [hdelSame.2]; exact h3 (hdelSame.1 ▸ hp), h4⟩,
      rawDisjPop := fun q c hqc => by
        have hqp : q ≠ p := fun heq => by subst heq; rw [hp_notRaw] at hqc; cases hqc
        have h0 := w.rawDisjPop q c hqc; rwa [AllocMap.insert_ne _ hqp] at h0,
      objWf := fun q o hqo => by
        have hwf := w.objWf q o hqo
        have hqp : q ≠ p := fun heq => by
          subst heq; rcases hqo with h1 | h2
          · exact hdisj.1 ((w.domH q).mp ⟨o, h1⟩)
          · exact hdisj.2.1 ((w.domQ q).mp ⟨o, h2⟩)
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
          by rw [AllocMap.erase_ne _ hqp]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, fun d l hdl => ?_⟩
        have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2.2 d l hdl
        have hdne : d ≠ p := fun heq => hdisj.2.2.2 q o l hqo (heq ▸ hdl)
        exact ⟨a, b, by rw [AllocMap.erase_ne _ hdne]; exact hl⟩,
      liveDom := fun q => by
        by_cases hqp : q = p
        · subst hqp
          refine ⟨fun ⟨_, h⟩ => by simp [AllocMap.erase] at h, fun h => False.elim ?_⟩
          rcases h with h1 | h2 | ⟨hp, h3⟩ | ⟨_, h4⟩ | ⟨c, h5⟩ | ⟨r, o, lc, hro, hmb⟩
          · exact hdisj.1 h1
          · exact hdisj.2.1 h2
          · rw [hdelSame.1] at hp; rw [hdelSame.2] at h3; exact hdisj.2.2.1 hp h3
          · rw [hp_notRaw] at h4; cases h4
          · exact (hpop' _ c h5).1 rfl
          · exact hdisj.2.2.2 r o lc hro hmb
        · rw [AllocMap.erase_ne _ hqp, w.liveDom q, hdelSame.1, hdelSame.2,
            AllocMap.insert_ne _ hqp] }
  exact lkDecodeZone_pack w' hm'

public section

/-! ## 3. Unconditional OOM-Safe `lk_dec_child`, `lk_drop_children`, & `lk_dec` with `RawMap` -/

/-- Unconditional OOM-safe `lk_dec_child` spec over `LkDecodeZoneCoreInv` (0 `LkExtFramed`). -/
@[expose] def lkDecChildDisjSpec : Spec [i64, i64] [i64] :=
  fun (rt, c, ()) m Qpost _ =>
    ∃ (H Hq : LkHeapMap) (Q : List (BitVec 64)) (raw : RawMap) (extraObjs : Nat)
      (popLive : AllocMap) (R : Mem 64 → Prop)
      (P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop),
      (∀ q d, popLive q = some d → ∀ mR, R mR → q ∈ mR) ∧
      LkDecChildOomPost H Hq LkPersistMap.empty Q c P ∧
      (LkDecodeZoneCoreInv rt H Hq Q raw extraObjs popLive ⋆ R) m ∧
      ∀ H' Q' Hq' m',
        P H' Q' Hq' →
        (LkDecodeZoneCoreInv rt H' Hq' Q' raw extraObjs popLive ⋆ R) m' → Qpost (1#64, ()) m'

theorem lkDecChildDisjSpec_xfree : lkDecChildDisjSpec.XFree := by xfree

theorem lk_dec_child_disj_wp (Γ : Env) (hDelPush : Γ.Has "lk_del_push" lkDelPushFreshSpec) :
    ∀ xs m Qpost X, lkDecChildDisjSpec xs m Qpost X →
      Func.wp Γ lk_dec_child.body xs m Qpost X := by
  dsimp [lk_dec_child]; rintro ⟨rt, c, ⟨⟩⟩ m Qpost X
    ⟨H, Hq, Q, raw, extraObjs, popLive, R, P, hPopD, hP, hm, hPost⟩
  unfold Func.wp lk_dec_child_body
  by_cases hskip : c = 0#64 ∨ isTaggedScalar c = true
  · unfold LkDecChildOomPost at hP; rw [ite_eq_left hskip] at hP
    rcases hskip with rfl | hsc
    · sym => fsteps; tactic => exact hPost H Q Hq _ hP hm
    · have hand := (isTaggedScalar_iff_and1_ne c).mp hsc
      by_cases hc0 : c = 0#64; · subst hc0; exact absurd rfl hand
      · sym => fsteps; tactic => exact hPost H Q Hq _ hP hm
  · unfold LkDecChildOomPost at hP; rw [ite_eq_right hskip] at hP
    have ⟨hc0, hsc_ne⟩ := not_or.mp hskip
    have hand0 := (isTaggedScalar_false_iff_and1_eq c).mp (Bool.eq_false_iff.mpr hsc_ne)
    simp only [LkPersistMap.empty] at hP
    cases hHc : H c with
    | none => rw [hHc] at hP; exact False.elim hP
    | some eo =>
        rw [hHc] at hP; dsimp only at hP
        obtain ⟨w, hmW⟩ := lkDecodeZone_unpack hm
        have hc_mem := (w.domH c).mp ⟨eo, hHc⟩; have hwf_c := w.objWf c eo (Or.inl hHc)
        have hlow := leanObjHdr_toWord_low32 eo.hdr
        have htn := FC.bv32_setWidth64_toNat eo.hdr.rc
        have hrc_tn : (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat = eo.hdr.rc.toNat := by rw [hlow, htn]
        have hrc_ne0 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0#64 := fun hz => by
          rw [hlow] at hz; exact hwf_c.2.2.2.1 ((bv32_setWidth64_eq_zero_iff eo.hdr.rc).mp hz)
        have hm_c : (cell64 c eo.hdr.toWord ⋆ (eo.pay.atPtr c eo.cap ⋆
            lkHeapObjsMem H (w.addrs.erase c) ⋆ MultiHeapInv rt w.regs w.live ⋆
            lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
            lkHeapObjsMem Hq Q ⋆ R)) m := by
          dsimp only [LkDecodeZoneData.mem] at hmW
          rw [lkHeapObjsMem_split_mem H w.nd hc_mem hHc] at hmW
          unfold LkHeapObj.atPtr at hmW
          change (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
            lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
            ((cell64 c eo.hdr.toWord ⋆ eo.pay.atPtr c eo.cap) ⋆
              lkHeapObjsMem H (w.addrs.erase c)) ⋆ lkHeapObjsMem Hq Q ⋆ R) m at hmW
          framecalc using hmW
        by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
        · rw [ite_eq_left hlast] at hP; rcases hP with ⟨hP_push, hP_oom⟩
          unfold lkRcIsLastRef lkRcLastMt at hlast
          simp only [Bool.or_eq_true, beq_iff_eq] at hlast
          have hm_pre : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
              lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
              (eo.atPtr c ⋆ lkHeapObjsMem H (w.addrs.erase c) ⋆ lkHeapObjsMem Hq Q ⋆ R)) m := by
            unfold LkHeapObj.atPtr
            change (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
              lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
              ((cell64 c eo.hdr.toWord ⋆ eo.pay.atPtr c eo.cap) ⋆
                lkHeapObjsMem H (w.addrs.erase c) ⋆ lkHeapObjsMem Hq Q ⋆ R)) m
            framecalc using hm_c
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (fun _ m' => m' = m) ?_ ?_
            · intro _J _ m' hm_eq; subst hm_eq; dsimp only [Blocks.get]
              refine wp_join_group (fun _ m2 =>
                ∃ H' Q' Hq', P H' Q' Hq' ∧
                  (LkDecodeZoneCoreInv rt H' Hq' Q' raw extraObjs popLive ⋆ R) m2)
                (fun _ _ m2 ⟨H', Q', Hq', hP', hm2⟩ => hPost H' Q' Hq' m2 hP' hm2)
                fun J hJ => ?_
              apply wp_call_of_spec; apply hDelPush; dsimp only [vals, Arg.val, lkDelPushFreshSpec]
              refine ⟨w.regs, w.live, w.rm, Q, w.dsRest, w.dsCapBytes,
                eo.atPtr c ⋆ lkHeapObjsMem H (w.addrs.erase c) ⋆ lkHeapObjsMem Hq Q ⋆ R,
                w.delLen, w.delLe, w.cap0, w.capPos, hm_pre, ?_⟩
              by_cases hq_lt : Q.length < w.rm.delCap
              · rw [ite_eq_left hq_lt]; intro m1 hm1
                refine FC.Head.head_wp_cmp_eq rfl rfl
                  ⟨fun ht => absurd ht (by decide), fun _ => hJ () m1
                    ⟨_, _, _, hP_push, lkDecodeZone_push_fast_repack w hHc hq_lt hm1⟩⟩
              · rw [ite_eq_right hq_lt]; intro ok m1 hres
                rcases hres with ⟨rfl, _, hm1⟩ |
                    ⟨rfl, regs', np, newCap, newCapBytes, dsRest', _, hnc, hnp_ne, _,
                     hnc_le, hnc_fit, hsum', hfresh_np, hm1⟩
                · have hfrz : (eo.hdr.toWord &&& 0xFFFFFFFF00000000#64) |||
                      (0x80010000#64 : BitVec 64) =
                      ({ eo.hdr with rc := lkRcStuckSt } : LeanObjHdr).toWord := by
                    simpa [lkRcStuckSt] using leanObjHdr_withRc_toWord eo.hdr lkRcStuckSt
                  have hm1_c : (cell64 c eo.hdr.toWord ⋆ (eo.pay.atPtr c eo.cap ⋆
                      lkHeapObjsMem H (w.addrs.erase c) ⋆ MultiHeapInv rt w.regs w.live ⋆
                      lkRtMetaMem rt
                        { w.rm with oomDrops := (BitVec.ofNat 64 w.rm.oomDrops + 1#64).toNat } ⋆
                      lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem Hq Q ⋆ R)) m1 := by
                    unfold LkHeapObj.atPtr at hm1
                    change (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt _ ⋆
                      lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
                      ((cell64 c eo.hdr.toWord ⋆ eo.pay.atPtr c eo.cap) ⋆
                       lkHeapObjsMem H (w.addrs.erase c) ⋆ lkHeapObjsMem Hq Q ⋆ R)) m1 at hm1
                    framecalc using hm1
                  clear hm_c hm_pre hm1
                  refine FC.Head.head_wp_cmp_eq rfl rfl
                    ⟨fun _ => FC.Head.head_wp_and rfl rfl
                      (FC.Head.head_wp_zext_lit (by decide) rfl
                        (FC.Head.head_wp_or rfl rfl ?_)),
                     fun hf => absurd hf (by decide)⟩
                  have ⟨hok_st, hm2⟩ := store_cell64
                    ((eo.hdr.toWord &&& 0xFFFFFFFF00000000#64) ||| 0x80010000#64) hm1_c
                  refine ⟨hok_st, hJ () _ ⟨_, _, _, hP_oom, ?_⟩⟩
                  have hm2' : (cell64 c ({ eo.hdr with rc := lkRcStuckSt } : LeanObjHdr).toWord ⋆
                      eo.pay.atPtr c eo.cap ⋆ lkHeapObjsMem H (w.addrs.erase c) ⋆
                      MultiHeapInv rt w.regs w.live ⋆
                      lkRtMetaMem rt
                        { w.rm with oomDrops := (BitVec.ofNat 64 w.rm.oomDrops + 1#64).toNat } ⋆
                      lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem Hq Q ⋆ R)
                      (storeMem m1 i64 c
                        ((eo.hdr.toWord &&& 0xFFFFFFFF00000000#64) ||| 0x80010000#64)) := by
                    rw [← hfrz]; framecalc using hm2
                  exact lkDecodeZone_oom_freeze_repack w hHc hm2'
                · refine FC.Head.head_wp_cmp_eq rfl rfl
                    ⟨fun ht => absurd ht (by decide), fun _ => hJ () m1
                      ⟨_, _, _, hP_push,
                        lkDecodeZone_push_grow_repack w hHc hPopD hm_pre hnc hnp_ne hnc_le
                          hnc_fit hsum' hfresh_np hm1⟩⟩
            · intro J hJ
              rcases hlast with hrc1 | hrcM1
              · have hrc_eq1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 == 1#64) = true := by
                  simp [hlow, hrc1]
                exact FC.Head.head_wp_cmp_eq rfl rfl
                  ⟨fun _ => hJ () m rfl, fun hf => absurd (hrc_eq1.symm.trans hf) (by decide)⟩
              · have hrc_ne1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 == 1#64) = false := by
                  simp only [beq_eq_false_iff_ne]
                  intro h1; have htn1 := congrArg BitVec.toNat h1
                  rw [hrc_tn, hrcM1] at htn1; exact absurd htn1 (by decide)
                have hrc_eqM1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 == 0xFFFFFFFF#64) = true := by
                  simp [hlow, hrcM1]
                exact FC.Head.head_wp_cmp_eq rfl rfl
                  ⟨fun ht => absurd (ht.symm.trans hrc_ne1) (by decide),
                   fun _ => FC.Head.head_wp_cmp_eq rfl rfl
                     ⟨fun _ => hJ () m rfl,
                      fun hf => absurd (hrc_eqM1.symm.trans hf) (by decide)⟩⟩
        · rw [ite_eq_right hlast] at hP
          have hnotlast : eo.hdr.rc ≠ 1#32 ∧ eo.hdr.rc ≠ 0xFFFFFFFF#32 := by
            unfold lkRcIsLastRef lkRcLastMt at hlast
            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hlast; exact hlast
          have hrc_ne1 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 1#64 := fun h1 =>
            hnotlast.1 (BitVec.eq_of_toNat_eq (by
              have := congrArg BitVec.toNat h1; rw [hrc_tn] at this; exact this))
          have hrc_neM1 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0xFFFFFFFF#64 := fun h1 =>
            hnotlast.2 (BitVec.eq_of_toNat_eq (by
              have := congrArg BitVec.toNat h1; rw [hrc_tn] at this; exact this))
          by_cases hst : eo.hdr.rc.toNat ≤ 0x7FFFFFFF
          · have hgt1 : 1 < eo.hdr.rc.toNat := by
              have : eo.hdr.rc.toNat ≠ 0 := fun hz => hwf_c.2.2.2.1 (BitVec.eq_of_toNat_eq hz)
              have : eo.hdr.rc.toNat ≠ 1 := fun h1 => hnotlast.1 (BitVec.eq_of_toNat_eq h1)
              omega
            have hst_le : (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ 0x7FFFFFFF := by
              rw [hrc_tn]; exact hst
            have ⟨hstep_hdr, hrc'_ne0, hsub⟩ := lkDecRc1_shared_eq eo.hdr hgt1 (by omega)
            obtain ⟨G, hmG, hRe⟩ := lkDecodeZone_update_hdr hHc hrc'_ne0
              (by rw [hstep_hdr]) (by rw [hstep_hdr]) (by rw [hstep_hdr]) hm
            change (cell64 c eo.hdr.toWord ⋆ G) m at hmG; clear hm_c
            sym => fsteps; tactic =>
              rename_i m1 hm1
              have hm1' : (LeanObjHdr.bytesRep.atPtr c (lkDecRc1 eo.hdr) ⋆ G) m1 := by
                change (cell64 c (lkDecRc1 eo.hdr).toWord ⋆ G) m1
                rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hsub]; framecalc using hm1
              refine hPost _ _ _ _ hP ?_
              rw [show LkHeapMap.decSharedAt H c =
                LkHeapMap.insert H c { eo with hdr := lkDecRc1 eo.hdr } by
                  simp [LkHeapMap.decSharedAt, hHc]]
              exact hRe m1 hm1'
          · by_cases hsd : eo.hdr.rc.toNat ≤ 0xA0000000
            · have hst_gt : ¬ ((eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ 0x7FFFFFFF) := by
                rw [hrc_tn]; exact hst
              have hsd_le : (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ 0xA0000000 := by
                rw [hrc_tn]; exact hsd
              have hnoop : LkHeapMap.decSharedAt H c = H := by
                unfold LkHeapMap.decSharedAt; rw [hHc]; dsimp only
                rw [lkDecRc1_stickyDrop_frozen eo.hdr (by omega) (by exact hsd)]
                funext q; by_cases hqc : q = c
                · subst hqc; simp [LkHeapMap.insert, hHc]
                · simp [LkHeapMap.insert, hqc]
              sym => fsteps; tactic => exact hPost _ _ _ _ hP (by rw [hnoop]; exact hm)
            · have hst_gt : ¬ ((eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ 0x7FFFFFFF) := by
                rw [hrc_tn]; exact hst
              have hsd_gt : ¬ ((eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ 0xA0000000) := by
                rw [hrc_tn]; exact hsd
              have hltM1 : eo.hdr.rc.toNat < 0xFFFFFFFF := by
                have := eo.hdr.rc.isLt
                have hne : eo.hdr.rc.toNat ≠ 0xFFFFFFFF := fun h1 =>
                  hnotlast.2 (BitVec.eq_of_toNat_eq h1)
                omega
              have ⟨hstep_hdr, hrc'_ne0, hadd⟩ :=
                lkDecRc1_activeMt_eq eo.hdr (by change 0xA0000000 < _; omega) hltM1
              obtain ⟨G, hmG, hRe⟩ := lkDecodeZone_update_hdr hHc hrc'_ne0
                (by rw [hstep_hdr]) (by rw [hstep_hdr]) (by rw [hstep_hdr]) hm
              change (cell64 c eo.hdr.toWord ⋆ G) m at hmG; clear hm_c
              sym => fsteps; tactic =>
                rename_i m1 hm1
                have hm1' : (LeanObjHdr.bytesRep.atPtr c (lkDecRc1 eo.hdr) ⋆ G) m1 := by
                  change (cell64 c (lkDecRc1 eo.hdr).toWord ⋆ G) m1
                  rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hadd]; framecalc using hm1
                refine hPost _ _ _ _ hP ?_
                rw [show LkHeapMap.decSharedAt H c =
                  LkHeapMap.insert H c { eo with hdr := lkDecRc1 eo.hdr } by
                    simp [LkHeapMap.decSharedAt, hHc]]
                exact hRe m1 hm1'

/-- Unconditional OOM-safe `lk_drop_children` spec over `LkDecodeZoneCoreInv` (0 `LkExtFramed`). -/
@[expose] def lkDropChildrenDisjSpec : Spec [i64, i64] [i64] :=
  fun (rt, cur, ()) m Qpost _ =>
    ∃ (o_cur : LkHeapObj) (H Hq : LkHeapMap) (Q : List (BitVec 64)) (raw : RawMap)
      (R : Mem 64 → Prop) (P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop),
      o_cur.pay.Wf o_cur.hdr o_cur.cap ∧
      (∀ mpD lcap, o_cur.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ 0#64 ∧ mpD ≠ cur) ∧
      LkDecChildrenOomPost LkPersistMap.empty H Q Hq o_cur.pay.children P ∧
      (LkDecodeZoneCoreInv rt H Hq Q raw 1 (lkExtraLiveOfObj cur o_cur) ⋆ o_cur.atPtr cur ⋆ R) m ∧
      ∀ H' Q' Hq' m',
        P H' Q' Hq' →
        (LkDecodeZoneCoreInv rt H' Hq' Q' raw 1 (AllocMap.insert AllocMap.empty cur o_cur.cap) ⋆
         LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
         region (cur + 8#64) (o_cur.cap - 8) ⋆ R) m' →
        Qpost (1#64, ()) m'

theorem lkDropChildrenDisjSpec_xfree : lkDropChildrenDisjSpec.XFree := by xfree

end

private theorem lk_drop_finish_pay_disj {rt cur : BitVec 64} {hdr : LeanObjHdr} {cap : Nat}
    {pay : LkObjPayload} {H' Hq' : LkHeapMap} {Q' : List (BitVec 64)} {raw : RawMap}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hwf : pay.Wf hdr cap) (hno : pay.mpzBuf? = none)
    (hm' : (LkDecodeZoneCoreInv rt H' Hq' Q' raw 1 (AllocMap.insert AllocMap.empty cur cap) ⋆
            LeanObjHdr.bytesRep.atPtr cur hdr ⋆ pay.atPtr cur cap ⋆ R) m') :
    (LkDecodeZoneCoreInv rt H' Hq' Q' raw 1 (AllocMap.insert AllocMap.empty cur cap) ⋆
     LeanObjHdr.bytesRep.atPtr cur hdr ⋆ region (cur + 8#64) (cap - 8) ⋆ R) m' := by
  have hm_reg := sep_mono (P' := region (cur + 8#64) (cap - 8))
    (fun _ hx => lkObjPayload_to_region hwf hno hx)
    (show (pay.atPtr cur cap ⋆ (LkDecodeZoneCoreInv rt H' Hq' Q' raw 1
      (AllocMap.insert AllocMap.empty cur cap) ⋆ LeanObjHdr.bytesRep.atPtr cur hdr ⋆ R)) m' by
      framecalc using hm')
  framecalc using hm_reg

private theorem lk_drop_children_disj_loop {Γ : Env}
    (hDecChild : Γ.Has "lk_dec_child" lkDecChildDisjSpec)
    {rt base : BitVec 64} {objs : List (BitVec 64)} {nBv : BitVec 64}
    {H Hq : LkHeapMap} {Q : List (BitVec 64)} {raw : RawMap} {popLive : AllocMap}
    {F : Mem 64 → Prop} {P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    {Qpost : Post [i64]} {X : XPost} {m : Mem 64}
    (hn : nBv.toNat = objs.length) (hfit : objs.length * 8 < 2 ^ 64)
    (hPopMem : ∀ q d, popLive q = some d → ∀ mR, F mR → q ∈ mR)
    (hP : LkDecChildrenOomPost LkPersistMap.empty H Q Hq objs P)
    (hm : (LkDecodeZoneCoreInv rt H Hq Q raw 1 popLive ⋆ array64 base objs ⋆ F) m)
    (hDone : ∀ H' Q' Hq' xs' m', P H' Q' Hq' → xs'.length = objs.length →
      (LkDecodeZoneCoreInv rt H' Hq' Q' raw 1 popLive ⋆ array64 base xs' ⋆ F) m' →
      Qpost (1#64, ()) m') :
    wp Γ Qpost X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p =>
          Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p.fst, Arg.var nBv, ())) fun p1 =>
          Expr.jnz (Arg.var p1.fst)
            (Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p2 =>
             Expr.let_ (Op.mk (.add i64) (Arg.var base, Arg.var p2.fst, ())) fun p3 =>
             Expr.load i64 (Arg.var p3.fst) fun ld =>
             Expr.call (as := [i64, i64]) (bs := [i64]) "lk_dec_child"
               (Arg.var rt, Arg.var ld, ()) fun p4 =>
             Expr.let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p4.fst, Arg.imm 0, ())) fun p5 =>
             Expr.jnz (Arg.var p5.fst)
               (Expr.ret (Arg.imm 0, ()))
               (Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p6 =>
                Expr.let_ (Op.mk (.add i64) (Arg.var base, Arg.var p6.fst, ())) fun p7 =>
                Expr.store (t := i64) (Arg.imm 1) (Arg.var p7.fst)
                  (Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p8 =>
                   Expr.jump Js.fst (Arg.var p8.fst, ()))))
            (Expr.ret (Arg.imm 1, ()))) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())) m := by
  refine wp_while_record (ts := [i64])
    (α := BitVec 64 × List (BitVec 64) × LkHeapMap × List (BitVec 64) × LkHeapMap)
    (fun s => (s.1, ())) (fun s => objs.length - s.1.toNat)
    (fun s => s.1.toNat ≤ objs.length ∧ s.2.1.length = objs.length ∧
      s.2.1.drop s.1.toNat = objs.drop s.1.toNat ∧
      LkDecChildrenOomPost LkPersistMap.empty s.2.2.1 s.2.2.2.1 s.2.2.2.2
        (objs.drop s.1.toNat) P)
    (fun s => LkDecodeZoneCoreInv rt s.2.2.1 s.2.2.2.2 s.2.2.2.1 raw 1 popLive ⋆
      array64 base s.2.1)
    F
    (fun _L hL => hL (0#64, objs, H, Q, Hq) m
      ⟨Nat.zero_le _, rfl, rfl, by simpa using hP⟩ (by framecalc using hm))
    fun _L ⟨i, xs, Hc, Qc, Hqc⟩ m1 ⟨hi_le, hxs_len, hxs_drop, hP_c⟩ hm1 ih => ?_
  dsimp only [Blocks.get] at hi_le hxs_len hxs_drop hP_c hm1 ⊢
  by_cases hilt : i.toNat < objs.length
  · have hult : i.ult nBv = true := by unfold BitVec.ult; rw [hn]; simp [hilt]
    have hxsi_eq : xs[i.toNat]'(by omega) = objs[i.toNat]'hilt := by
      have h0 := congrArg (fun l => l[0]?) hxs_drop
      rw [List.getElem?_eq_getElem (by simp [hxs_len]; omega), List.getElem_drop,
        List.getElem?_eq_getElem (by simp; omega), List.getElem_drop, Option.some.injEq] at h0
      simpa using h0
    rw [List.drop_eq_getElem_cons hilt, LkDecChildrenOomPost] at hP_c
    have hi_mul : base + i * 8#64 = base + BitVec.ofNat 64 (8 * i.toNat) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have hld : loadVal m1 i64 (base + i * 8#64) = some objs[i.toNat] := by
      rw [hi_mul, ← hxsi_eq]; exact loadVal_array64 (by omega)
        (by framecalc using hm1 : (array64 base xs ⋆ _) m1)
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    refine FC.Head.head_wp_cmp_ult rfl rfl
      ⟨fun _ => ?_, fun hf => absurd (hult.symm.trans hf) (by decide)⟩
    refine FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨objs[i.toNat], hld, ?_⟩)
    apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildDisjSpec]
    refine ⟨Hc, Hqc, Qc, raw, 1, popLive, array64 base xs ⋆ F,
      fun H1 Q1 Hq1 =>
        LkDecChildrenOomPost LkPersistMap.empty H1 Q1 Hq1 (objs.drop (i.toNat + 1)) P,
      fun q d hqd mR hmR => sep_mem_of_left (sep_cast hmR (sep_comm _ _)) (hPopMem q d hqd),
      hP_c, by framecalc using hm1, fun H1 Q1 Hq1 m2 hP1 hm2 =>
        FC.Head.head_wp_cmp_eq rfl rfl ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩⟩
    refine FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ?_)
    have hst := store_array64 (a := base) (xs := xs) (i := i.toNat) 1#64 (by omega)
      (by framecalc using hm2 : (array64 base xs ⋆ _) m2)
    refine ⟨by change storeOk m2 i64 (base + i * 8#64); rw [hi_mul]; exact hst.1,
      FC.Head.head_wp_add rfl rfl ?_⟩
    have hdrop1 : (xs.set i.toNat 1#64).drop (i.toNat + 1) = objs.drop (i.toNat + 1) := by
      rw [list_drop_set_eq, show i.toNat + 1 = i.toNat + 1 from rfl,
        ← List.drop_drop, hxs_drop, List.drop_drop]
    refine ih (i + 1#64, xs.set i.toNat 1#64, H1, Q1, Hq1) _ (by dsimp only; rw [hi1]; omega)
      ⟨by dsimp only; rw [hi1]; omega, by simp [hxs_len], by dsimp only; rw [hi1]; exact hdrop1,
       by dsimp only; rw [hi1]; exact hP1⟩ ?_
    change ((LkDecodeZoneCoreInv rt H1 Hq1 Q1 raw 1 popLive ⋆
      array64 base (xs.set i.toNat 1#64)) ⋆ F) (storeMem m2 i64 (base + i * 8#64) 1#64)
    have hst2 := hst.2
    rw [hi_mul]; framecalc using hst2
  · have hult : i.ult nBv = false := by unfold BitVec.ult; rw [hn]; simp [hilt]
    rw [show i.toNat = objs.length by omega, List.drop_length, LkDecChildrenOomPost] at hP_c
    exact FC.Head.head_wp_cmp_ult rfl rfl ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
      fun _ => hDone Hc Qc Hqc xs m1 hP_c hxs_len (by framecalc using hm1)⟩

private theorem lk_drop_children_disj_mpz {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    {rt cur : BitVec 64} {o_cur : LkHeapObj} {mpAlloc mpSize : BitVec 32} {mpD : BitVec 64}
    {limbs : List (BitVec 64)} {limbCap : Nat} {H Hq : LkHeapMap} {Q : List (BitVec 64)}
    {raw : RawMap} {R : Mem 64 → Prop} {m : Mem 64} {Qpost : Post [i64]} {X : XPost}
    (hpay : o_cur.pay = .mpz mpAlloc mpSize mpD limbs limbCap)
    (htag_eq2 : o_cur.hdr.tag.toNat = 250) (hcap_le : 24 ≤ o_cur.cap)
    (hcap_fit : o_cur.cap ≤ 2 ^ 64)
    (hmpNe : mpD ≠ 0#64 → mpSize.toInt.natAbs = limbs.length ∧ limbs.length ≤ mpAlloc.toNat ∧
      limbs.length * 8 ≤ limbCap ∧ limbCap ≤ 2 ^ 64)
    (hmpzNe : ∀ d l, o_cur.pay.mpzBuf? = some (d, l) → d ≠ 0#64 ∧ d ≠ cur)
    (htag_tn : ((o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64).toNat = o_cur.hdr.tag.toNat)
    (htag_bv : (o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64 =
      BitVec.ofNat 64 o_cur.hdr.tag.toNat)
    (hm : (LkDecodeZoneCoreInv rt H Hq Q raw 1 (lkExtraLiveOfObj cur o_cur) ⋆
      (LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
       (LkObjPayload.mpz mpAlloc mpSize mpD limbs limbCap).atPtr cur o_cur.cap) ⋆ R) m)
    (hPost : ∀ m',
      (LkDecodeZoneCoreInv rt H Hq Q raw 1 (AllocMap.insert AllocMap.empty cur o_cur.cap) ⋆
      LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ region (cur + 8#64) (o_cur.cap - 8) ⋆ R) m' →
      Qpost (1#64, ()) m') :
    wp Γ Qpost X (lk_drop_children_body Val Cont (rt, cur, ())) m := by
  unfold lk_drop_children_body
  by_cases hmpD0 : mpD = 0#64
  · rw [show lkExtraLiveOfObj cur o_cur = AllocMap.insert AllocMap.empty cur o_cur.cap by
      simp [lkExtraLiveOfObj, hpay, LkObjPayload.mpzBuf?, hmpD0]] at hm
    unfold LkObjPayload.atPtr at hm; dsimp only at hm; rw [ite_eq_left hmpD0, sep_emp] at hm
    subst hmpD0
    have hm_mpz0 : (cell64 cur o_cur.hdr.toWord ⋆ cell64 (cur + 16#64) 0#64 ⋆
        cell (t := i32) (cur + 8#64) mpAlloc ⋆ cell (t := i32) (cur + 12#64) mpSize ⋆
        region (cur + 24#64) (o_cur.cap - 24) ⋆ LkDecodeZoneCoreInv rt H Hq Q raw 1
          (AllocMap.insert AllocMap.empty cur o_cur.cap) ⋆ R) m := by
      change (LkDecodeZoneCoreInv rt H Hq Q raw 1 _ ⋆
        (cell64 cur o_cur.hdr.toWord ⋆
          (cell (t := i32) (cur + 8#64) mpAlloc ⋆ cell (t := i32) (cur + 12#64) mpSize ⋆
            cell64 (cur + 16#64) 0#64 ⋆ region (cur + 24#64) (o_cur.cap - 24))) ⋆ R) m at hm
      framecalc using hm
    sym => fsteps; ftactic =>
      refine ⟨0#64, loadVal_cell64
        (by framecalc using hm_mpz0 : (cell64 (cur + 16#64) 0#64 ⋆ _) m), ?_⟩
      sym => fsteps; tactic =>
        have h1 : (LkObjPayload.mpz mpAlloc mpSize 0#64 [] 0).Wf o_cur.hdr o_cur.cap :=
          ⟨htag_eq2, hcap_le, hcap_fit, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
        exact lk_drop_finish_pay_disj (cur := cur) (R := R) h1 (by simp [LkObjPayload.mpzBuf?])
          (by unfold LkObjPayload.atPtr; dsimp only; simp only [↓reduceIte, sep_emp]
              framecalc using hm)
  · rw [show lkExtraLiveOfObj cur o_cur =
        AllocMap.insert (AllocMap.insert AllocMap.empty cur o_cur.cap) mpD limbCap by
      simp [lkExtraLiveOfObj, hpay, LkObjPayload.mpzBuf?, hmpD0]] at hm
    have ⟨_, hmpD_ne_cur⟩ := hmpzNe mpD limbCap (by simp [hpay, LkObjPayload.mpzBuf?, hmpD0])
    have ⟨_, _, hlim_le, hlim_fit⟩ := hmpNe hmpD0
    obtain ⟨w, hmW⟩ := lkDecodeZone_unpack (by framecalc using hm :
      (LkDecodeZoneCoreInv rt H Hq Q raw 1 _ ⋆ _) m)
    have hlive_mpD : w.live mpD = some limbCap :=
      w.popInLive mpD limbCap (AllocMap.insert_self _ _ _)
    let bodyF := cell64 cur o_cur.hdr.toWord ⋆ cell (t := i32) (cur + 8#64) mpAlloc ⋆
      cell (t := i32) (cur + 12#64) mpSize ⋆ cell64 (cur + 16#64) mpD ⋆
      region (cur + 24#64) (o_cur.cap - 24) ⋆ R
    have hlim_reg_m : (region mpD limbCap ⋆ w.mem ⋆ bodyF) m := by
      unfold LkObjPayload.atPtr at hmW; dsimp only at hmW; rw [ite_eq_right hmpD0] at hmW
      have hmW' : ((array64 mpD limbs ⋆
          region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (limbCap - limbs.length * 8)) ⋆
          (w.mem ⋆ bodyF)) m := by
        dsimp only [bodyF]
        have hhdr : LeanObjHdr.bytesRep.atPtr cur o_cur.hdr = cell64 cur o_cur.hdr.toWord := rfl
        rw [hhdr] at hmW; framecalc using hmW
      have h2 := sep_mono (P' := region mpD limbCap) (fun _ hx => by
        have h3 := sep_mono (P' := region mpD (8 * limbs.length))
          (fun _ ha => array64_to_region (by omega) ha) hx
        rwa [region_merge_off (n := limbCap) (by congr 2; omega) (by omega) hlim_fit] at h3) hmW'
      framecalc using h2
    have hmpD_ge16 : 16 ≤ limbCap := by
      have hlim_u := hlim_reg_m; dsimp only [LkDecodeZoneData.mem] at hlim_u
      obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp
        (show (MultiHeapInv rt w.regs w.live ⋆ _) m by framecalc using hlim_u)
      exact multiHeapInv_live_ge16 hmh hlive_mpD
    have hdisj_mpD := lkDecodeZone_disjoint_of_region w (by omega) hlim_reg_m
    dsimp only [bodyF, LkDecodeZoneData.mem] at hlim_reg_m; clear hm hmW
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
      refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm Q w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem Hq Q ⋆ bodyF, ?_⟩
      rw [ite_eq_right hmpD0]
      refine ⟨limbCap, hlive_mpD, by dsimp only [bodyF]; framecalc using hlim_reg_m,
        fun regs' m1 _ hm1 => ?_⟩
      dsimp only [bodyF] at hm1; unfold lkRtMetaMem at hm1
      sym => fsteps; tactic =>
        rename_i m2 hm2
        let rm' := { w.rm with liveMpzLimbs := (BitVec.ofNat 64 w.rm.liveMpzLimbs - 1#64).toNat }
        have hm2_pack : (MultiHeapInv rt regs' (AllocMap.erase w.live mpD) ⋆
            lkRtMetaMem rt rm' ⋆ lkDelStackMem rm' Q w.dsRest w.dsCapBytes ⋆
            lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem Hq Q ⋆
            (LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
              (LkObjPayload.mpz mpAlloc mpSize 0#64 [] 0).atPtr cur o_cur.cap ⋆ R)) m2 := by
          unfold LkObjPayload.atPtr lkRtMetaMem; dsimp only [rm']
          rw [BitVec.ofNat_toNat 64 _, BitVec.setWidth_eq, ite_eq_left rfl, sep_emp]
          have hdelEq : lkDelStackMem rm' Q w.dsRest w.dsCapBytes =
              lkDelStackMem w.rm Q w.dsRest w.dsCapBytes := rfl
          have hhdr : LeanObjHdr.bytesRep.atPtr cur o_cur.hdr = cell64 cur o_cur.hdr.toWord := rfl
          rw [hdelEq, hhdr]; framecalc using hm2
        have hres := lkDecodeZone_erase_pop (rm' := rm') (regs' := regs')
          (popLive' := AllocMap.insert AllocMap.empty cur o_cur.cap)
          (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
                (LkObjPayload.mpz mpAlloc mpSize 0#64 [] 0).atPtr cur o_cur.cap ⋆ R)
          w w.delLen w.delLe w.liveObjs ⟨rfl, rfl⟩
          (fun q c hqc => by
            by_cases hqm : q = mpD
            · subst hqm; rw [AllocMap.insert_ne _ hmpD_ne_cur] at hqc; simp [AllocMap.empty] at hqc
            · exact ⟨hqm, w.popInLive q c (by rw [AllocMap.insert_ne _ hqm]; exact hqc)⟩)
          hdisj_mpD hm2_pack
        have h1 : (LkObjPayload.mpz mpAlloc mpSize 0#64 [] 0).Wf o_cur.hdr o_cur.cap :=
          ⟨htag_eq2, hcap_le, hcap_fit, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
        exact lk_drop_finish_pay_disj (cur := cur) (R := R) h1 (by simp [LkObjPayload.mpzBuf?])
          (by framecalc using hres)

public section

theorem lk_drop_children_disj_wp (Γ : Env)
    (hDecChild : Γ.Has "lk_dec_child" lkDecChildDisjSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDropChildrenDisjSpec xs m Qpost X →
      Func.wp Γ lk_drop_children.body xs m Qpost X := by
  dsimp [lk_drop_children]; rintro ⟨rt, cur, ⟨⟩⟩ m Qpost X
    ⟨o_cur, H, Hq, Q, raw, R, P, hwf, hmpzNe, hP, hm, hPost⟩
  unfold Func.wp lk_drop_children_body
  have htag_eq :
      (o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64 = o_cur.hdr.tag.setWidth 64 := by
    change (o_cur.hdr.toWord >>> (56 : Nat)) &&& 255#64 = _; exact leanObjHdr_toWord_tag o_cur.hdr
  have htag_tn :
      ((o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64).toNat = o_cur.hdr.tag.toNat := by
    rw [htag_eq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := o_cur.hdr.tag.isLt; omega)]
  have htag_bv : (o_cur.hdr.toWord >>> (56 : BitVec 64)) &&& 255#64 =
      BitVec.ofNat 64 o_cur.hdr.tag.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [htag_tn, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := o_cur.hdr.tag.isLt; omega)]
  have hm_hdr : (cell64 cur o_cur.hdr.toWord ⋆ (o_cur.pay.atPtr cur o_cur.cap ⋆
      LkDecodeZoneCoreInv rt H Hq Q raw 1 (lkExtraLiveOfObj cur o_cur) ⋆ R)) m := by
    change (LkDecodeZoneCoreInv rt H Hq Q raw 1 _ ⋆
      (cell64 cur o_cur.hdr.toWord ⋆ o_cur.pay.atPtr cur o_cur.cap) ⋆ R) m at hm
    framecalc using hm
  unfold LkHeapObj.atPtr at hm
  cases hpay : o_cur.pay with
  | ctor objs scalars =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveOfObj cur o_cur = AllocMap.insert AllocMap.empty cur o_cur.cap by
        simp [lkExtraLiveOfObj, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_le, hoth_eq, hobj_le, hcap_le, hcap_fit⟩
      unfold lkMaxCtorTag at htag_le
      have hoth_tn : ((o_cur.hdr.toWord >>> (48 : BitVec 64)) &&& 255#64).toNat = objs.length := by
        have h1 :
            (o_cur.hdr.toWord >>> (48 : BitVec 64)) &&& 255#64 = o_cur.hdr.other.setWidth 64 := by
          change (o_cur.hdr.toWord >>> (48 : Nat)) &&& 255#64 = _
          exact leanObjHdr_toWord_other o_cur.hdr
        rw [h1, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by have := o_cur.hdr.other.isLt; omega), hoth_eq]
      sym => fsteps_nogrp; ftactic =>
        refine lk_drop_children_disj_loop
          (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
            bytes (cur + BitVec.ofNat 64 (8 + objs.length * 8)) scalars ⋆
            region (cur + BitVec.ofNat 64 (8 + objs.length * 8 + scalars.length))
              (o_cur.cap - (8 + objs.length * 8 + scalars.length)) ⋆ R)
          hDecChild hoth_tn (by omega)
          (lkSingleExtra_mem_of_pred fun _ h =>
            sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
              sep_mem_of_left h (fun _ => cell64_mem_base)))) hP
          (by unfold LkObjPayload.atPtr at hm; dsimp only at hm; framecalc using hm)
          fun H' Q' Hq' xs' m' hP' hxl hm' =>
          hPost H' Q' Hq' m' hP' (lk_drop_finish_pay_disj (pay := .ctor xs' scalars)
            (by simpa [LkObjPayload.Wf, hxl] using hwf0) rfl
            (by unfold LkObjPayload.atPtr; dsimp only; rw [hxl]; framecalc using hm'))
  | array arrCap elems =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveOfObj cur o_cur = AllocMap.insert AllocMap.empty cur o_cur.cap by
        simp [lkExtraLiveOfObj, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, helems_le, hcap_le, hcap_fit⟩
      unfold lkTagArray at htag_eq2
      have hlen_tn : (BitVec.ofNat 64 elems.length).toNat = elems.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
      sym => fsteps_nogrp; ftactic =>
        refine ⟨BitVec.ofNat 64 elems.length, loadVal_cell64 (by framecalc using hm :
          (cell64 (cur + 8#64) _ ⋆ _) m), FC.Head.head_wp_add rfl rfl ?_⟩
        dsimp only [Arg.val]
        refine lk_drop_children_disj_loop
          (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆
            cell64 (cur + 8#64) (BitVec.ofNat 64 elems.length) ⋆
            cell64 (cur + 16#64) (BitVec.ofNat 64 arrCap) ⋆
            region (cur + BitVec.ofNat 64 (24 + elems.length * 8))
              (o_cur.cap - (24 + elems.length * 8)) ⋆ R)
          hDecChild hlen_tn (by omega)
          (lkSingleExtra_mem_of_pred fun _ h =>
            sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
              sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base))))) hP
          (by framecalc using hm) fun H' Q' Hq' xs' m' hP' hxl hm' =>
          hPost H' Q' Hq' m' hP' (lk_drop_finish_pay_disj (pay := .array arrCap xs')
            (by simpa [LkObjPayload.Wf, hxl] using hwf0) rfl
            (by unfold LkObjPayload.atPtr; dsimp only; rw [hxl]; framecalc using hm'))
  | closure funPtr arity numFixed pad objs =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveOfObj cur o_cur = AllocMap.insert AllocMap.empty cur o_cur.cap by
        simp [lkExtraLiveOfObj, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hnf_eq, hnf_lt, hcap_le, hcap_fit⟩
      unfold lkTagClosure at htag_eq2
      have hnf_tn : (numFixed.setWidth 64).toNat = objs.length := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := numFixed.isLt; omega), hnf_eq]
      unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
      sym => fsteps_nogrp; ftactic =>
        refine ⟨numFixed, loadVal_cell (t := i16) (by decide) (by framecalc using hm :
          (cell (t := i16) (cur + 18#64) numFixed ⋆ _) m), ?_⟩
        sym => fsteps_nogrp; ftactic =>
          refine lk_drop_children_disj_loop
            (F := LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) funPtr ⋆
              cell (t := i16) (cur + 16#64) arity ⋆ cell (t := i16) (cur + 18#64) numFixed ⋆
              cell (t := i32) (cur + 20#64) pad ⋆
              region (cur + BitVec.ofNat 64 (24 + objs.length * 8))
                (o_cur.cap - (24 + objs.length * 8)) ⋆ R)
            hDecChild hnf_tn (by have := numFixed.isLt; omega)
            (lkSingleExtra_mem_of_pred fun _ h =>
              sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
                sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
                  sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base)))))))
            hP (by framecalc using hm) fun H' Q' Hq' xs' m' hP' hxl hm' =>
            hPost H' Q' Hq' m' hP' (lk_drop_finish_pay_disj
              (pay := .closure funPtr arity numFixed pad xs')
              (by simpa [LkObjPayload.Wf, hxl] using hwf0) rfl
              (by unfold LkObjPayload.atPtr; dsimp only; rw [hxl]; framecalc using hm'))
  | thunk val cls =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveOfObj cur o_cur = AllocMap.insert AllocMap.empty cur o_cur.cap by
        simp [lkExtraLiveOfObj, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit⟩; unfold lkTagThunk at htag_eq2
      simp only [LkObjPayload.children, LkDecChildrenOomPost] at hP
      unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
      sym => fsteps; ftactic =>
        refine ⟨val, loadVal_cell64
          (by framecalc using hm_hdr : (cell64 (cur + 8#64) val ⋆ _) m), ?_⟩
        apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildDisjSpec]
        refine ⟨H, Hq, Q, raw, 1, AllocMap.insert AllocMap.empty cur o_cur.cap,
          LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) val ⋆
          cell64 (cur + 16#64) cls ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆ R,
          fun H1 Q1 Hq1 => LkDecChildOomPost H1 Hq1 LkPersistMap.empty Q1 cls P,
          lkSingleExtra_mem_of_pred (fun _ h =>
            sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
              sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base))))),
          hP, by framecalc using hm, fun H1 Q1 Hq1 m1 hP1 hm1 => ?_⟩
        sym => fsteps; ftactic =>
          rename_i m1' hm1'
          apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildDisjSpec]
          refine ⟨H1, Hq1, Q1, raw, 1, AllocMap.insert AllocMap.empty cur o_cur.cap,
            LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) 1#64 ⋆
            cell64 (cur + 16#64) cls ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆ R, P,
            lkSingleExtra_mem_of_pred (fun _ h =>
              sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
                sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base))))),
            hP1, by framecalc using hm1', fun H2 Q2 Hq2 m2 hP2 hm2 => ?_⟩
          sym => fsteps; tactic =>
            rename_i m2' hm2'
            exact hPost H2 Q2 Hq2 m2' hP2 (lk_drop_finish_pay_disj (pay := .thunk 1#64 1#64)
              hwf0 rfl (by unfold LkObjPayload.atPtr; dsimp only; framecalc using hm2'))
  | task val imp =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveOfObj cur o_cur = AllocMap.insert AllocMap.empty cur o_cur.cap by
        simp [lkExtraLiveOfObj, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit⟩; unfold lkTagTask at htag_eq2
      simp only [LkObjPayload.children, LkDecChildrenOomPost] at hP
      unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
      sym => fsteps; ftactic =>
        refine ⟨val, loadVal_cell64
          (by framecalc using hm_hdr : (cell64 (cur + 8#64) val ⋆ _) m), ?_⟩
        apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildDisjSpec]
        refine ⟨H, Hq, Q, raw, 1, AllocMap.insert AllocMap.empty cur o_cur.cap,
          LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) val ⋆
          cell64 (cur + 16#64) imp ⋆ region (cur + 24#64) (o_cur.cap - 24) ⋆ R, P,
          lkSingleExtra_mem_of_pred (fun _ h =>
            sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
              sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base))))),
          hP, by framecalc using hm, fun H1 Q1 Hq1 m1 hP1 hm1 => ?_⟩
        sym => fsteps; tactic =>
          rename_i m1' hm1'
          exact hPost H1 Q1 Hq1 m1' hP1 (lk_drop_finish_pay_disj (pay := .task 1#64 imp)
            hwf0 rfl (by unfold LkObjPayload.atPtr; dsimp only; framecalc using hm1'))
  | ref val | promise val =>
      rw [hpay] at hwf hP hm hm_hdr
      rw [show lkExtraLiveOfObj cur o_cur = AllocMap.insert AllocMap.empty cur o_cur.cap by
        simp [lkExtraLiveOfObj, hpay, LkObjPayload.mpzBuf?]] at hm hm_hdr
      have hwf0 := hwf; rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit⟩
      try unfold lkTagRef at htag_eq2
      try unfold lkTagPromise at htag_eq2
      simp only [LkObjPayload.children, LkDecChildrenOomPost] at hP
      unfold LkObjPayload.atPtr at hm_hdr hm; dsimp only at hm_hdr hm
      sym => fsteps; ftactic =>
        refine ⟨val, loadVal_cell64
          (by framecalc using hm_hdr : (cell64 (cur + 8#64) val ⋆ _) m), ?_⟩
        apply wp_call_of_spec; apply hDecChild; dsimp only [vals, Arg.val, lkDecChildDisjSpec]
        refine ⟨H, Hq, Q, raw, 1, AllocMap.insert AllocMap.empty cur o_cur.cap,
          LeanObjHdr.bytesRep.atPtr cur o_cur.hdr ⋆ cell64 (cur + 8#64) val ⋆
          region (cur + 16#64) (o_cur.cap - 16) ⋆ R, P,
          lkSingleExtra_mem_of_pred (fun _ h =>
            sep_mem_of_left h (fun _ h => sep_mem_of_left h (fun _ h =>
              sep_mem_of_left h (fun _ => cell64_mem_base)))),
          hP, by framecalc using hm, fun H1 Q1 Hq1 m1 hP1 hm1 => ?_⟩
        sym => fsteps; tactic =>
          rename_i m1' hm1'
          first
          | exact hPost H1 Q1 Hq1 m1' hP1 (lk_drop_finish_pay_disj (pay := .ref 1#64)
              hwf0 rfl (by unfold LkObjPayload.atPtr; dsimp only; framecalc using hm1'))
          | exact hPost H1 Q1 Hq1 m1' hP1 (lk_drop_finish_pay_disj (pay := .promise 1#64)
              hwf0 rfl (by unfold LkObjPayload.atPtr; dsimp only; framecalc using hm1'))
  | mpz mpAlloc mpSize mpD limbs limbCap =>
      rw [hpay] at hwf hP hm
      rcases hwf with ⟨htag_eq2, hcap_le, hcap_fit, _, hmpNe⟩; unfold lkTagMpz at htag_eq2
      simp only [LkObjPayload.children, LkDecChildrenOomPost] at hP
      exact lk_drop_children_disj_mpz hFree hpay htag_eq2 hcap_le hcap_fit hmpNe hmpzNe
        htag_tn htag_bv hm (fun m' hm' => hPost H Q Hq m' hP hm')
  | sarray _ _ _ | string _ _ _ _ | external _ _ =>
      have hno : o_cur.pay.mpzBuf? = none := by simp [hpay, LkObjPayload.mpzBuf?]
      rw [show lkExtraLiveOfObj cur o_cur = AllocMap.insert AllocMap.empty cur o_cur.cap by
        simp [lkExtraLiveOfObj, hno]] at hm hm_hdr
      have htag_leaf : 247 < o_cur.hdr.tag.toNat ∧ o_cur.hdr.tag.toNat ≠ 250 ∧
          o_cur.hdr.tag.toNat ≠ 251 ∧ o_cur.hdr.tag.toNat ≠ 252 ∧ o_cur.hdr.tag.toNat ≠ 253 := by
        have ht := hwf; rw [hpay] at ht; have h1 := ht.1
        first
        | (unfold lkTagSArray at h1; omega)
        | (unfold lkTagString at h1; omega)
        | (unfold lkTagExternal at h1; omega)
      rw [hpay] at hP; simp only [LkObjPayload.children, LkDecChildrenOomPost] at hP
      have hm_c : (cell64 cur o_cur.hdr.toWord ⋆ _) m := hm_hdr
      sym => fsteps; tactic =>
        exact hPost H Q Hq m hP (lk_drop_finish_pay_disj hwf hno (by framecalc using hm))

/-- Unconditional OOM-safe `lk_dec` spec over `LkDecodeZoneCoreInv` (`0` `LkExtFramed`!). -/
@[expose] def lkDecDisjSpec : Spec [i64, i64] [i32] :=
  fun (rt, p, ()) m Qpost _ =>
    ∃ (H : LkHeapMap) (raw : RawMap) (F : Mem 64 → Prop),
      (LkDecodeZoneCoreInv rt H LkHeapMap.empty [] raw 0 AllocMap.empty ⋆ F) m ∧
      (((p = 0#64 ∨ isTaggedScalar p = true ∨
         ∃ eo, H p = some eo ∧ lkRcIsLastRef eo.hdr.rc = false) ∧
        ∀ m', (LkDecodeZoneCoreInv rt (H.decSharedAt p) LkHeapMap.empty [] raw 0 AllocMap.empty ⋆
          F) m' → Qpost (0#32, ()) m') ∨
       (∃ (eo : LkHeapObj) (steps : Nat) (PostH : LkHeapMap → Prop),
          H p = some eo ∧ lkRcIsLastRef eo.hdr.rc = true ∧
          LkWorklistDropOomSafe LkPersistMap.empty PostH steps p eo (H.erase p) [] LkHeapMap.empty ∧
          ∀ H' m', PostH H' →
            (LkDecodeZoneCoreInv rt H' LkHeapMap.empty [] raw 0 AllocMap.empty ⋆ F) m' →
            Qpost (1#32, ()) m'))

theorem lkDecDisjSpec_xfree : lkDecDisjSpec.XFree := by xfree

theorem lk_dec_disj_wp (Γ : Env)
    (hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenDisjSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Qpost X, lkDecDisjSpec xs m Qpost X → Func.wp Γ lk_dec.body xs m Qpost X := by
  dsimp [lk_dec]; rintro ⟨rt, p, ⟨⟩⟩ m Qpost X ⟨H, raw, F, hm, hbr⟩
  rcases hbr with ⟨hnonfree, hQ⟩ | ⟨eo, steps0, PostH, hHp, hlast, hdrop, hQ⟩
  · -- Non-freeing path: scalar/null/shared/sticky
    unfold Func.wp lk_dec_body
    rcases hnonfree with rfl | hsc | ⟨eo, hHp, hnl⟩
    · have hEq : H.decSharedAt 0#64 = H := by
        unfold LkHeapMap.decSharedAt
        cases h0 : H 0#64 with
        | none => rfl
        | some o =>
          obtain ⟨w, _⟩ := lkDecodeZone_unpack hm; exact absurd rfl (w.objWf 0#64 o (Or.inl h0)).1
      rw [hEq] at hQ; have hq := hQ m hm; clear hQ; sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne p).mp hsc
      have hEq : H.decSharedAt p = H := by
        unfold LkHeapMap.decSharedAt
        cases hp : H p with
        | none => rfl
        | some o =>
          obtain ⟨w, _⟩ := lkDecodeZone_unpack hm
          have h1 := (w.objWf p o (Or.inl hp)).2.1; rw [hsc] at h1; cases h1
      rw [hEq] at hQ
      by_cases hp0 : p = 0#64
      · subst hp0; exact absurd rfl hand
      · have hq := hQ m hm; clear hQ; sym => fsteps
    · obtain ⟨w, _⟩ := lkDecodeZone_unpack hm
      have hwf_p := w.objWf p eo (Or.inl hHp)
      have hp_ne0 := hwf_p.1; have hand0 := (isTaggedScalar_false_iff_and1_eq p).mp hwf_p.2.1
      have hrc_ne0 := hwf_p.2.2.2.1; have hlow := leanObjHdr_toWord_low32 eo.hdr
      have hrc_tn : (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat = eo.hdr.rc.toNat := by
        rw [hlow, FC.bv32_setWidth64_toNat]
      have hrc64_ne0 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0#64 := fun hz => by
        rw [hlow] at hz; exact hrc_ne0 ((bv32_setWidth64_eq_zero_iff eo.hdr.rc).mp hz)
      have ⟨hne1, hneM1⟩ : eo.hdr.rc ≠ 1#32 ∧ eo.hdr.rc ≠ 0xFFFFFFFF#32 := by
        unfold lkRcIsLastRef lkRcLastMt at hnl
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnl; exact hnl
      have hne1_64 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 1#64 := fun h =>
        hne1 (BitVec.eq_of_toNat_eq (by have := congrArg BitVec.toNat h; rwa [hrc_tn] at this))
      have hneM1_64 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0xFFFFFFFF#64 := fun h =>
        hneM1 (BitVec.eq_of_toNat_eq (by have := congrArg BitVec.toNat h; rwa [hrc_tn] at this))
      by_cases hst : eo.hdr.rc.toNat < 2 ^ 31
      · have hgt1 : 1 < eo.hdr.rc.toNat := by
          have h0 : eo.hdr.rc.toNat ≠ 0 := fun h => hrc_ne0 (BitVec.eq_of_toNat_eq h)
          have h1 : eo.hdr.rc.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq h)
          omega
        have hst' :
            (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ (0x7FFFFFFF#64 : BitVec 64).toNat := by
          rw [hrc_tn]; change _ ≤ 0x7FFFFFFF; omega
        have ⟨hstep_hdr, hrc'_ne0, hsub⟩ := lkDecRc1_shared_eq eo.hdr hgt1 hst
        obtain ⟨G, hmG, hRe⟩ := lkDecodeZone_update_hdr hHp hrc'_ne0
          (by rw [hstep_hdr]) (by rw [hstep_hdr]) (by rw [hstep_hdr]) hm
        change (cell64 p eo.hdr.toWord ⋆ G) m at hmG
        sym => fsteps; tactic =>
          rename_i m' hm'
          have hm1' : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 eo.hdr) ⋆ G) m' := by
            change (cell64 p (lkDecRc1 eo.hdr).toWord ⋆ G) m'
            rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hsub]; framecalc using hm'
          rw [show LkHeapMap.decSharedAt H p =
            LkHeapMap.insert H p { eo with hdr := lkDecRc1 eo.hdr } by
              simp [LkHeapMap.decSharedAt, hHp]]
          exact hRe m' hm1'
      · have hnotst' : ¬ (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤
            (0x7FFFFFFF#64 : BitVec 64).toNat := by rw [hrc_tn]; change ¬ _ ≤ 0x7FFFFFFF; omega
        have hsd : lkRcStickyDrop.toNat = 0xA0000000 := rfl
        by_cases hmt : lkRcStickyDrop.toNat < eo.hdr.rc.toNat
        · have hltM1 : eo.hdr.rc.toNat < 0xFFFFFFFF := by
            have := eo.hdr.rc.isLt
            have hne : eo.hdr.rc.toNat ≠ 0xFFFFFFFF := fun h => hneM1 (BitVec.eq_of_toNat_eq h)
            omega
          have hmt' : (0xA0000000#64 : BitVec 64).toNat <
              (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat := by rw [hrc_tn]; exact hmt
          have ⟨hstep_hdr, hrc'_ne0, hadd⟩ := lkDecRc1_activeMt_eq eo.hdr hmt hltM1
          obtain ⟨G, hmG, hRe⟩ := lkDecodeZone_update_hdr hHp hrc'_ne0
            (by rw [hstep_hdr]) (by rw [hstep_hdr]) (by rw [hstep_hdr]) hm
          change (cell64 p eo.hdr.toWord ⋆ G) m at hmG
          sym => fsteps; tactic =>
            rename_i m' hm'
            have hm1' : (LeanObjHdr.bytesRep.atPtr p (lkDecRc1 eo.hdr) ⋆ G) m' := by
              change (cell64 p (lkDecRc1 eo.hdr).toWord ⋆ G) m'
              rw [hstep_hdr, ← leanObjHdr_withRc_toWord, ← hadd]; framecalc using hm'
            rw [show LkHeapMap.decSharedAt H p =
              LkHeapMap.insert H p { eo with hdr := lkDecRc1 eo.hdr } by
                simp [LkHeapMap.decSharedAt, hHp]]
            exact hRe m' hm1'
        · have hnmt' : ¬ (0xA0000000#64 : BitVec 64).toNat <
              (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat := by rw [hrc_tn]; exact hmt
          have hnoop : lkDecRc1 eo.hdr = eo.hdr := by
            unfold lkDecRc1; simp [show ¬ (1 < eo.hdr.rc.toNat ∧ eo.hdr.rc.toNat < 2 ^ 31) by omega,
              show ¬ (lkRcStickyDrop.toNat < eo.hdr.rc.toNat ∧ eo.hdr.rc.toNat < 0xFFFFFFFF) by
                omega]
          obtain ⟨G, hmG, _⟩ := lkDecodeZone_update_hdr hHp hrc_ne0 rfl rfl rfl hm
          change (cell64 p eo.hdr.toWord ⋆ G) m at hmG
          have hEq : H.decSharedAt p = H := by
            funext q; by_cases hqp : q = p
            · subst hqp; simp [LkHeapMap.decSharedAt, hHp, hnoop, LkHeapMap.insert]
            · simp [LkHeapMap.decSharedAt, hHp, LkHeapMap.insert, hqp]
          rw [hEq] at hQ; have hq := hQ m hm; clear hQ; sym => fsteps
  · -- Freeing worklist drop path (`lkRcIsLastRef eo.hdr.rc = true`)
    obtain ⟨w, hmW⟩ := lkDecodeZone_unpack hm
    have hp_mem := (w.domH p).mp ⟨eo, hHp⟩; have hwf_p := w.objWf p eo (Or.inl hHp)
    have hand0 := (isTaggedScalar_false_iff_and1_eq p).mp hwf_p.2.1; have hp_ne0 := hwf_p.1
    have hlow := leanObjHdr_toWord_low32 eo.hdr
    have hrc_tn : (eo.hdr.toWord &&& 0xFFFFFFFF#64).toNat = eo.hdr.rc.toNat := by
      rw [hlow, FC.bv32_setWidth64_toNat]
    have hrc_ne0 : eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0#64 := fun hz => by
      rw [hlow] at hz; exact hwf_p.2.2.2.1 ((bv32_setWidth64_eq_zero_iff eo.hdr.rc).mp hz)
    have hlen_er : (w.addrs.erase p).length + 1 = w.addrs.length := by
      rw [List.length_erase_of_mem hp_mem]; have := List.length_pos_of_mem hp_mem; omega
    have hcongr0 := lkHeapObjsMem_congr (w.addrs.erase p) fun q hq =>
      (lkHeapMap_erase_ne H (ne_of_mem_erase_nodup w.nd hq)).symm
    let w0 : LkDecodeZoneData rt (H.erase p) LkHeapMap.empty [] raw 1 (lkExtraLiveOfObj p eo) :=
      { w with
        addrs := w.addrs.erase p, nd := List.Nodup.erase p w.nd, disjHQ := fun _ => Or.inr rfl,
        domH := fun q => by
          by_cases hqp : q = p
          · subst hqp
            exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h,
              fun h => absurd h (List.Nodup.not_mem_erase w.nd)⟩
          · simp only [lkHeapMap_erase_ne _ hqp, List.mem_erase_of_ne hqp]; exact w.domH q,
        liveObjs := by have := w.liveObjs; simp at this ⊢; omega,
        popInLive := fun q c hqc => lkExtraLiveOfObj_live hwf_p.2.2.2.2.1
          (fun d l h => (hwf_p.2.2.2.2.2.2.2 d l h).2.2) hqc,
        rawDisj := fun q c hqc => by
          have ⟨h1, h2, h3, h4⟩ := w.rawDisj q c hqc
          have hqp : q ≠ p := fun heq => by subst heq; rw [hHp] at h1; cases h1
          refine ⟨by rw [lkHeapMap_erase_ne _ hqp]; exact h1, h2, h3, fun r obj lc hro hmb => ?_⟩
          rcases hro with hH | hQ
          · by_cases hrp : r = p
            · subst hrp; simp [LkHeapMap.erase] at hH
            · rw [lkHeapMap_erase_ne _ hrp] at hH; exact h4 r obj lc (Or.inl hH) hmb
          · exact h4 r obj lc (Or.inr hQ) hmb,
        rawDisjPop := fun q c hqc => by
          have ⟨h1, _, _, h4⟩ := w.rawDisj q c hqc
          have hqp : q ≠ p := fun heq => by subst heq; rw [hHp] at h1; cases h1
          cases he : lkExtraLiveOfObj p eo q with
          | none => rfl
          | some d =>
            rcases (lkExtraLiveOfObj_iff p eo q).mp ⟨d, he⟩ with rfl | ⟨lc, hmb⟩
            · exact absurd rfl hqp
            · exact False.elim (h4 p eo lc (Or.inl hHp) hmb),
        objWf := fun q o hqo => by
          rcases hqo with h1 | h2
          · by_cases hqp : q = p; · subst hqp; simp [LkHeapMap.erase] at h1
            · rw [lkHeapMap_erase_ne _ hqp] at h1; exact w.objWf q o (Or.inl h1)
          · exact w.objWf q o (Or.inr h2),
        mpzWf := fun q o ma ms md ls lc hqo => by
          rcases hqo with h1 | h2
          · by_cases hqp : q = p; · subst hqp; simp [LkHeapMap.erase] at h1
            · rw [lkHeapMap_erase_ne _ hqp] at h1; exact w.mpzWf q o ma ms md ls lc (Or.inl h1)
          · exact w.mpzWf q o ma ms md ls lc (Or.inr h2),
        liveDom := fun q => by
          rw [w.liveDom q]; simp only [AllocMap.empty, reduceCtorEq, exists_false]
          have hpop := lkZone_pop_live_iff (A := w.addrs) (A' := w.addrs.erase p) (B := [])
            (HA := H) (HB := LkHeapMap.empty) (x := p) (q := q) (ox := eo)
            (P_ds := (0 < w.rm.delCap ∧ q = w.rm.delStack) ∨ ∃ c, raw q = some c)
            (fun r => by
              by_cases hrp : r = p; · subst hrp; simp [hp_mem]
              · simp [List.mem_erase_of_ne hrp, hrp]) hHp
          simpa only [false_or, or_false, or_assoc] using hpop }
    have hm_loop0 : ((LkDecodeZoneCoreInv rt (H.erase p) LkHeapMap.empty [] raw 1
        (lkExtraLiveOfObj p eo) ⋆ eo.atPtr p) ⋆ F) m := by
      have hmW' : (w0.mem ⋆ (eo.atPtr p ⋆ F)) m := by
        dsimp only [LkDecodeZoneData.mem, w0] at hmW ⊢
        rw [lkHeapObjsMem_split_mem H w.nd hp_mem hHp, hcongr0] at hmW; framecalc using hmW
      have h0 := lkDecodeZone_pack w0 hmW'
      framecalc using h0
    have hm_c0 : (cell64 p eo.hdr.toWord ⋆ (eo.pay.atPtr p eo.cap ⋆
        LkDecodeZoneCoreInv rt (H.erase p) LkHeapMap.empty [] raw 1 (lkExtraLiveOfObj p eo) ⋆
          F)) m := by
      change ((LkDecodeZoneCoreInv rt _ _ [] raw 1 _ ⋆
        (cell64 p eo.hdr.toWord ⋆ eo.pay.atPtr p eo.cap)) ⋆ F) m at hm_loop0
      framecalc using hm_loop0
    clear hmW w0; unfold Func.wp lk_dec_body
    have hrc_cases : eo.hdr.toWord &&& 0xFFFFFFFF#64 = 1#64 ∨
        (eo.hdr.toWord &&& 0xFFFFFFFF#64 ≠ 1#64 ∧
         eo.hdr.toWord &&& 0xFFFFFFFF#64 = 0xFFFFFFFF#64) := by
      unfold lkRcIsLastRef lkRcLastMt at hlast
      simp only [Bool.or_eq_true, beq_iff_eq] at hlast
      rcases hlast with h1 | hM1
      · left; rw [hlow, h1]; rfl
      · right; refine ⟨fun h => by
          have htn := congrArg BitVec.toNat h; rw [hrc_tn, hM1] at htn
          exact absurd htn (by decide), by rw [hlow, hM1]; rfl⟩
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun _ m' => m' = m) ?_ ?_
      · intro _J _ m' rfl
        refine wp_while_record (ts := [i64])
          (α := Nat × BitVec 64 × LkHeapObj × LkHeapMap × List (BitVec 64) × LkHeapMap)
          (fun s => (s.2.1, ())) (fun s => s.1)
          (fun s => s.2.1 ≠ 0#64 ∧ isTaggedScalar s.2.1 = false ∧
            s.2.2.1.pay.Wf s.2.2.1.hdr s.2.2.1.cap ∧
            (∀ mpD lc, s.2.2.1.pay.mpzBuf? = some (mpD, lc) → mpD ≠ 0#64 ∧ mpD ≠ s.2.1) ∧
            LkWorklistDropOomSafe LkPersistMap.empty PostH s.1 s.2.1 s.2.2.1
              s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2)
          (fun s => LkDecodeZoneCoreInv rt s.2.2.2.1 s.2.2.2.2.2 s.2.2.2.2.1 raw 1
            (lkExtraLiveOfObj s.2.1 s.2.2.1) ⋆ s.2.2.1.atPtr s.2.1)
          F
          (fun _L hL => hL (steps0, p, eo, LkHeapMap.erase H p, [], LkHeapMap.empty) m'
            ⟨hp_ne0, hwf_p.2.1, hwf_p.2.2.2.2.2.1,
             fun d l hdl => ⟨(hwf_p.2.2.2.2.2.2.2 d l hdl).1, (hwf_p.2.2.2.2.2.2.2 d l hdl).2.1⟩,
             hdrop⟩ hm_loop0)
          fun _L ⟨steps, cur, o_cur, Hc, Qc, Hqc⟩ m1
            ⟨hcur_ne, hcur_sc, hcur_wf, hcur_mpz, hdrop_c⟩ hm1 ih => ?_
        dsimp only [Blocks.get] at hcur_ne hcur_sc hcur_wf hcur_mpz hdrop_c hm1 ⊢
        have hcur_cap_ge : 8 ≤ o_cur.cap ∧ o_cur.cap ≤ 2 ^ 64 := by
          cases hp : o_cur.pay <;> rw [hp] at hcur_wf <;>
            unfold LkObjPayload.Wf at hcur_wf <;> omega
        let Pnext : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop := fun H1 Q1 Hq1 =>
          (Q1 = [] ∧ Hq1 = LkHeapMap.empty ∧ PostH H1) ∨
          (∃ k Q1' nxt o_nxt, steps = k + 1 ∧ Q1 = Q1' ++ [nxt] ∧ Hq1 nxt = some o_nxt ∧
            LkWorklistDropOomSafe LkPersistMap.empty PostH k nxt o_nxt H1 Q1' (Hq1.erase nxt))
        have hPnext :
            LkDecChildrenOomPost LkPersistMap.empty Hc Qc Hqc o_cur.pay.children Pnext := by
          cases steps with
          | zero => exact lkDecChildrenOomPost_mono hdrop_c fun _ _ _ hdone => Or.inl hdone
          | succ k =>
              exact lkDecChildrenOomPost_mono hdrop_c fun _ _ _ hbr => hbr.elim Or.inl
                (fun ⟨Q1', nxt, o_nxt, hq, hnq, hn⟩ =>
                  Or.inr ⟨k, Q1', nxt, o_nxt, rfl, hq, hnq, hn⟩)
        refine FC.Head.head_wp_cmp_ne rfl rfl ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
        apply wp_call_of_spec; apply hDropChildren
        dsimp only [vals, Arg.val, lkDropChildrenDisjSpec]
        refine ⟨o_cur, Hc, Hqc, Qc, raw, F, Pnext, hcur_wf, hcur_mpz, hPnext,
          by framecalc using hm1, fun H1 Q1 Hq1 m2 hbranch hm2 => ?_⟩
        obtain ⟨w2, hmW2⟩ := lkDecodeZone_unpack (by framecalc using hm2 :
          (LkDecodeZoneCoreInv rt H1 Hq1 Q1 raw 1 _ ⋆ _) m2)
        have hlive_cur : w2.live cur = some o_cur.cap :=
          w2.popInLive cur o_cur.cap (AllocMap.insert_self _ _ _)
        have hm2_c : (cell64 cur o_cur.hdr.toWord ⋆ (region (cur + 8#64) (o_cur.cap - 8) ⋆
            w2.mem ⋆ F)) m2 := by
          have hhdr : LeanObjHdr.bytesRep.atPtr cur o_cur.hdr = cell64 cur o_cur.hdr.toWord := rfl
          rw [hhdr] at hmW2; framecalc using hmW2
        have ⟨hok_st, hm3⟩ := store_cell64 0#64 hm2_c; refine ⟨hok_st, ?_⟩
        have hm3_reg : (region cur o_cur.cap ⋆ w2.mem ⋆ F) (storeMem m2 i64 cur 0#64) := by
          have h2a := sep_mono (P' := region cur 8) (fun _ => cell64_to_region8) hm3
          have h2 : ((region cur 8 ⋆ region (cur + 8#64) (o_cur.cap - 8)) ⋆ (w2.mem ⋆ F))
              (storeMem m2 i64 cur 0#64) := by
            framecalc using h2a
          rw [region_merge_off (n := o_cur.cap) rfl
            (by have := hcur_cap_ge.1; omega) hcur_cap_ge.2] at h2
          framecalc using h2
        have hdisj_cur := lkDecodeZone_disjoint_of_region (p := cur) (cap := o_cur.cap)
          (F := F) w2 (by have := hcur_cap_ge.1; omega) hm3_reg
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
        refine ⟨w2.regs, w2.live, lkRtMetaMem rt w2.rm ⋆
          lkDelStackMem w2.rm Q1 w2.dsRest w2.dsCapBytes ⋆
          lkHeapObjsMem H1 w2.addrs ⋆ lkHeapObjsMem Hq1 Q1 ⋆ F, ?_⟩
        rw [ite_eq_right hcur_ne]
        refine ⟨o_cur.cap, hlive_cur,
          by dsimp only [LkDecodeZoneData.mem] at hm3_reg; framecalc using hm3_reg,
          fun regs3 m4 _ hm4 => ?_⟩
        rcases hbranch with ⟨rfl, rfl, hPostH1⟩ | ⟨k, Q1', nxt, o_nxt, rfl, rfl, hHq1_nxt, hnext⟩
        · unfold lkRtMetaMem at hm4
          have hdel0 : BitVec.ofNat 64 w2.rm.delLen = 0#64 := by rw [w2.delLen]; rfl
          rw [hdel0] at hm4
          have hlo_sub : BitVec.ofNat 64 w2.rm.liveObjs - 1#64 =
              BitVec.ofNat 64 (w2.addrs.length + 0) := by
            rw [w2.liveObjs, List.length_nil, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ 1#64
          sym => fsteps; tactic =>
            rename_i m5 hm5; let rm3 := { w2.rm with liveObjs := w2.addrs.length + 0 }
            have hm5_pack : (MultiHeapInv rt regs3 (AllocMap.erase w2.live cur) ⋆
                lkRtMetaMem rt rm3 ⋆ lkDelStackMem rm3 [] w2.dsRest w2.dsCapBytes ⋆
                lkHeapObjsMem H1 w2.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F) m5 := by
              have hdsEq : lkDelStackMem rm3 [] w2.dsRest w2.dsCapBytes =
                  lkDelStackMem w2.rm [] w2.dsRest w2.dsCapBytes := rfl
              unfold lkRtMetaMem; dsimp only [rm3]; rw [← hlo_sub, hdel0, hdsEq]
              framecalc using hm5
            have hcore5 := lkDecodeZone_erase_pop (rm' := rm3) w2 w2.delLen w2.delLe rfl
              ⟨rfl, rfl⟩ (fun _ _ h => by simp [AllocMap.empty] at h) hdisj_cur hm5_pack
            exact hQ H1 m5 hPostH1 hcore5
        · have hcap_pos : 0 < w2.rm.delCap := by
            have := w2.delLen; have := w2.delLe; simp at *; omega
          have ⟨hds_ne, hds_live, hds_le, hds_fit, hds_sum⟩ := w2.capPos hcap_pos
          have hrem_ne0 : BitVec.ofNat 64 w2.rm.delLen ≠ 0#64 := fun hz => by
            have h1 := congrArg BitVec.toNat hz
            rw [w2.delLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hds_sum ⊢; omega)] at h1
            simp at h1
          have hrem_sub : BitVec.ofNat 64 w2.rm.delLen - 1#64 = BitVec.ofNat 64 Q1'.length := by
            rw [w2.delLen, List.length_append, List.length_singleton, BitVec.ofNat_add]
            exact BitVec.add_sub_cancel _ 1#64
          have hq1_idx : Q1'.length < ((Q1' ++ [nxt]) ++ w2.dsRest).length := by simp
          have hq1_get : ((Q1' ++ [nxt]) ++ w2.dsRest)[Q1'.length]'hq1_idx = nxt := by
            rw [List.getElem_append_left (by simp : Q1'.length < (Q1' ++ [nxt]).length),
              List.getElem_append_right (Nat.le_refl _)]; simp
          have hmul_q1 : (BitVec.ofNat 64 Q1'.length * 8#64).toNat / 8 = Q1'.length := by
            rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
              Nat.mod_eq_of_lt (by simp at hds_sum; omega),
              Nat.mod_eq_of_lt (by simp at hds_sum; omega),
              Nat.mul_div_cancel _ (by decide)]
          have hlo_sub : BitVec.ofNat 64 w2.rm.liveObjs - 1#64 =
              BitVec.ofNat 64 (w2.addrs.length + Q1'.length + 1) := by
            rw [w2.liveObjs, List.length_append, List.length_singleton,
              show w2.addrs.length + (Q1'.length + 1) + 1 =
                (w2.addrs.length + Q1'.length + 1) + 1 by omega,
              BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ 1#64
          unfold lkRtMetaMem lkDelStackMem at hm4
          rw [ite_eq_right (by omega : w2.rm.delCap ≠ 0)] at hm4
          sym => fsteps_nogrp; tactic =>
            rename_i m5 hm5; rcases hdisj_cur with ⟨hcur_notA, hcur_notQ, hcur_neDS, hcur_notMpz⟩
            have hcur_notRaw : raw cur = none := by
              cases hr : raw cur with
              | none => rfl
              | some d =>
                have := w2.rawDisjPop cur d hr; rw [AllocMap.insert_self] at this; cases this
            have hwf_nxt := w2.objWf nxt o_nxt (Or.inr hHq1_nxt)
            have hnxt_ne_cur : nxt ≠ cur :=
              fun heq => hcur_notQ (heq ▸ List.mem_append_right Q1' List.mem_cons_self)
            have hq1_nd : Q1'.Nodup ∧ nxt ∉ Q1' := by
              have hqnd := w2.qnd; rw [List.nodup_append] at hqnd
              exact ⟨hqnd.1, fun hm => hqnd.2.2 nxt hm nxt List.mem_cons_self rfl⟩
            have hcongrQ := lkHeapObjsMem_congr Q1' fun q hq =>
              (lkHeapMap_erase_ne Hq1 (p := nxt) (q := q)
                (fun heq => by subst heq; exact hq1_nd.2 hq)).symm
            let rm3 :=
              { w2.rm with delLen := Q1'.length, liveObjs := w2.addrs.length + Q1'.length + 1 }
            let w3 : LkDecodeZoneData rt H1 (LkHeapMap.erase Hq1 nxt) Q1' raw 1
                (lkExtraLiveOfObj nxt o_nxt) :=
              { w2 with
                regs := regs3, live := AllocMap.erase w2.live cur,
                rm := rm3, dsRest := nxt :: w2.dsRest, qnd := hq1_nd.1,
                disjHQ := fun q => by
                  by_cases hqn : q = nxt
                  · subst hqn; exact Or.inr (lkHeapMap_erase_self _ _)
                  · rw [lkHeapMap_erase_ne _ hqn]; exact w2.disjHQ q,
                domQ := fun q => by
                  by_cases hqn : q = nxt
                  · subst hqn
                    exact ⟨fun ⟨_, h⟩ => by simp [LkHeapMap.erase] at h, fun h => absurd h hq1_nd.2⟩
                  · have h0 := w2.domQ q
                    simp only [lkHeapMap_erase_ne _ hqn, List.mem_append, List.mem_singleton,
                      hqn, or_false] at h0 ⊢; exact h0,
                delLen := rfl,
                delLe := by have := w2.delLen; have := w2.delLe; dsimp only [rm3]; simp at *; omega,
                liveObjs := rfl, cap0 := fun h0 => by dsimp only [rm3] at h0; omega,
                capPos := fun hpos => ⟨hds_ne,
                  (by rw [AllocMap.erase_ne _ (Ne.symm (hcur_neDS hpos))]; exact hds_live),
                  hds_le, hds_fit, (by dsimp only [rm3]; simp at hds_sum ⊢; omega)⟩,
                rawInLive := fun q c hqc => by
                  have hqc' : q ≠ cur := fun heq => by subst heq; rw [hcur_notRaw] at hqc; cases hqc
                  rw [AllocMap.erase_ne _ hqc']; exact w2.rawInLive q c hqc,
                popInLive := fun q c hqc => lkExtraLiveOfObj_live
                  (by rw [AllocMap.erase_ne _ hnxt_ne_cur]; exact hwf_nxt.2.2.2.2.1)
                  (fun d l hmb => by
                    have hd_ne : d ≠ cur := fun heq =>
                      hcur_notMpz nxt o_nxt l (Or.inr hHq1_nxt) (heq ▸ hmb)
                    rw [AllocMap.erase_ne _ hd_ne]; exact (hwf_nxt.2.2.2.2.2.2.2 d l hmb).2.2) hqc,
                rawDisj := fun q c hqc => by
                  have ⟨h1, h2, h3, h4⟩ := w2.rawDisj q c hqc
                  have hqn : q ≠ nxt := fun heq => by subst heq; rw [hHq1_nxt] at h2; cases h2
                  refine ⟨h1, by rw [lkHeapMap_erase_ne _ hqn]; exact h2, h3,
                    fun r obj lc hro hmb => ?_⟩
                  rcases hro with hH | hQ
                  · exact h4 r obj lc (Or.inl hH) hmb
                  · by_cases hrn : r = nxt
                    · subst hrn; simp [LkHeapMap.erase] at hQ
                    · rw [lkHeapMap_erase_ne _ hrn] at hQ; exact h4 r obj lc (Or.inr hQ) hmb,
                rawDisjPop := fun q c hqc => by
                  have ⟨_, h2, _, h4⟩ := w2.rawDisj q c hqc
                  have hqn : q ≠ nxt := fun heq => by subst heq; rw [hHq1_nxt] at h2; cases h2
                  cases he : lkExtraLiveOfObj nxt o_nxt q with
                  | none => rfl
                  | some d =>
                    rcases (lkExtraLiveOfObj_iff nxt o_nxt q).mp ⟨d, he⟩ with rfl | ⟨lc, hmb⟩
                    · exact absurd rfl hqn
                    · exact False.elim (h4 nxt o_nxt lc (Or.inr hHq1_nxt) hmb),
                objWf := fun q o hqo => by
                  have hqo' : H1 q = some o ∨ Hq1 q = some o := by
                    rcases hqo with h1 | h2; exact Or.inl h1
                    by_cases hqn : q = nxt; · subst hqn; simp [LkHeapMap.erase] at h2
                    · rw [lkHeapMap_erase_ne _ hqn] at h2; exact Or.inr h2
                  have hwf_q := w2.objWf q o hqo'
                  have hq_ne : q ≠ cur := fun heq => by
                    subst heq; rcases hqo' with h1 | h2
                    · exact hcur_notA ((w2.domH q).mp ⟨o, h1⟩)
                    · exact hcur_notQ ((w2.domQ q).mp ⟨o, h2⟩)
                  refine ⟨hwf_q.1, hwf_q.2.1, hwf_q.2.2.1, hwf_q.2.2.2.1,
                    by rw [AllocMap.erase_ne _ hq_ne]; exact hwf_q.2.2.2.2.1, hwf_q.2.2.2.2.2.1,
                    hwf_q.2.2.2.2.2.2.1, fun d l hdl => ?_⟩
                  have hd_ne : d ≠ cur := fun heq => hcur_notMpz q o l hqo' (heq ▸ hdl)
                  have ⟨a, b, hl⟩ := hwf_q.2.2.2.2.2.2.2 d l hdl
                  exact ⟨a, b, by rw [AllocMap.erase_ne _ hd_ne]; exact hl⟩,
                mpzWf := fun q o ma ms md ls lc hqo => by
                  have hqo' : H1 q = some o ∨ Hq1 q = some o := by
                    rcases hqo with h1 | h2; exact Or.inl h1
                    by_cases hqn : q = nxt; · subst hqn; simp [LkHeapMap.erase] at h2
                    · rw [lkHeapMap_erase_ne _ hqn] at h2; exact Or.inr h2
                  exact w2.mpzWf q o ma ms md ls lc hqo',
                liveDom := fun q => by
                  by_cases hqc : q = cur
                  · subst hqc; refine ⟨fun ⟨_, h⟩ => by simp [AllocMap.erase] at h, ?_⟩
                    rintro (h1 | h2 | ⟨hpos, h3⟩ | ⟨_, h4⟩ | h5 | ⟨r, o, lc, hro, hmb⟩)
                    · exact absurd h1 hcur_notA
                    · exact absurd (List.mem_append_left [nxt] h2) hcur_notQ
                    · exact absurd h3 (hcur_neDS hpos)
                    · rw [hcur_notRaw] at h4; cases h4
                    · rcases (lkExtraLiveOfObj_iff _ _ _).mp h5 with rfl | ⟨lc, hmb⟩
                      · exact False.elim (hnxt_ne_cur rfl)
                      · exact False.elim (hcur_notMpz nxt o_nxt lc (Or.inr hHq1_nxt) hmb)
                    · rcases hro with h1 | h2
                      · exact False.elim (hcur_notMpz r o lc (Or.inl h1) hmb)
                      · by_cases hrn : r = nxt; · subst hrn; simp [LkHeapMap.erase] at h2
                        · rw [lkHeapMap_erase_ne _ hrn] at h2
                          exact False.elim (hcur_notMpz r o lc (Or.inr h2) hmb)
                  · rw [AllocMap.erase_ne _ hqc, w2.liveDom q]
                    simp only [AllocMap.insert_ne _ hqc, AllocMap.empty, reduceCtorEq, exists_false]
                    dsimp only [rm3]
                    have hpop := lkZone_pop_live_iff (A := Q1' ++ [nxt]) (A' := Q1') (B := w2.addrs)
                      (HA := Hq1) (HB := H1) (x := nxt) (q := q) (ox := o_nxt)
                      (P_ds := (0 < w2.rm.delCap ∧ q = w2.rm.delStack) ∨ ∃ c, raw q = some c)
                      (fun r => by simp [or_comm]) hHq1_nxt
                    simpa only [false_or, or_false, or_left_comm, or_comm, or_assoc] using hpop }
            have hm_next : ((LkDecodeZoneCoreInv rt H1 (LkHeapMap.erase Hq1 nxt) Q1' raw 1
                (lkExtraLiveOfObj nxt o_nxt) ⋆ o_nxt.atPtr nxt) ⋆ F) m5 := by
              have hm5_pack : (w3.mem ⋆ (o_nxt.atPtr nxt ⋆ F)) m5 := by
                dsimp only [LkDecodeZoneData.mem, w3]; unfold lkRtMetaMem lkDelStackMem
                dsimp only [rm3]
                rw [ite_eq_right (by omega : w2.rm.delCap ≠ 0), ← hlo_sub, ← hrem_sub,
                  show Q1' ++ nxt :: w2.dsRest = (Q1' ++ [nxt]) ++ w2.dsRest by simp]
                rw [lkHeapObjsMem_append_singleton Hq1 Q1' nxt hHq1_nxt, hcongrQ] at hm5
                framecalc using hm5
              have h0 := lkDecodeZone_pack w3 hm5_pack
              framecalc using h0
            have hih := ih (k, nxt, o_nxt, H1, Q1', LkHeapMap.erase Hq1 nxt) m5
              (by dsimp only; omega)
              ⟨hwf_nxt.1, hwf_nxt.2.1, hwf_nxt.2.2.2.2.2.1,
               fun d l hdl =>
                 ⟨(hwf_nxt.2.2.2.2.2.2.2 d l hdl).1, (hwf_nxt.2.2.2.2.2.2.2 d l hdl).2.1⟩,
               hnext⟩ hm_next
            have hidx_eq :
                ((BitVec.ofNat 64 w2.rm.delLen - 1#64) * 8#64).toNat / 8 = Q1'.length := by
              rw [hrem_sub, hmul_q1]
            have hget' : ((Q1' ++ [nxt]) ++ w2.dsRest)[
                ((BitVec.ofNat 64 w2.rm.delLen - 1#64) * 8#64).toNat / 8]'(by
                rw [hidx_eq]; exact hq1_idx) = nxt := by simp only [hidx_eq]; exact hq1_get
            rw [hget']; exact hih
      · intro J hJ; rcases hrc_cases with hrc1 | ⟨hrc_ne1, hrcM1⟩
        · have hne1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 != 1#64) = false := by simp [hrc1]
          exact FC.Head.head_wp_cmp_ne rfl rfl
            ⟨fun ht => absurd (ht.symm.trans hne1) (by decide), fun _ => hJ () m rfl⟩
        · have hne1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 != 1#64) = true := by simp [hrc_ne1]
          have hneM1 : (eo.hdr.toWord &&& 0xFFFFFFFF#64 != 0xFFFFFFFF#64) = false := by simp [hrcM1]
          exact FC.Head.head_wp_cmp_ne rfl rfl
            ⟨fun _ => FC.Head.head_wp_cmp_ne rfl rfl
              ⟨fun ht => absurd (ht.symm.trans hneM1) (by decide), fun _ => hJ () m rfl⟩,
             fun hf => absurd (hne1.symm.trans hf) (by decide)⟩


end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkDelPushFreshSpec
#assert_std3 lkDelPushFreshSpec_xfree
#assert_std3 lk_del_push_fresh_wp
#assert_std3 lkDecChildDisjSpec
#assert_std3 lkDecChildDisjSpec_xfree
#assert_std3 lk_dec_child_disj_wp
#assert_std3 lkDropChildrenDisjSpec
#assert_std3 lkDropChildrenDisjSpec_xfree
#assert_std3 lk_drop_children_disj_wp
#assert_std3 lkDecDisjSpec
#assert_std3 lkDecDisjSpec_xfree
#assert_std3 lk_dec_disj_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpDec
