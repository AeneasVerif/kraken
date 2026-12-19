/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 `LkTwoZoneExtInv` `pow` & View-Preserving `shl` / `shr` MPZ WPs
(`SingleFile/UnivAlgNatRecWpMpzPow`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) shard proving:
1. **`lk_nat_pow_twoZoneExt_wp`**: real compiled C0 WP for `lk_nat_pow.body` directly over
   `LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F` (using `lkAllocMpzLimbsSpec`, `lkNatMulSpec`,
   and `lkDecExtCoreSpec` — ZERO mocks, ZERO leaks on OOM or exponent `> 2^32 - 1`!), returning
   `LkFreshMpzStep H H' p (aVal ^ bVal)`!
2. **`lk_nat_shl_view_wp` & `lkAlg_natShl_twoZoneExt`**: real compiled C0 WP for `lk_nat_shl.body`
   over `lkNatPairViewMem` exporting BOTH exact heap preservation AND `p ≠ 0#64 →
   limbLenNat (aVal <<< bVal) ≤ lkMaxMpzLimbs`!
3. **`lk_nat_shr_view_wp` & `lkAlg_natShr_twoZoneExt`**: real compiled C0 WP for `lk_nat_shr.body`
   over `lkNatPairViewMem` preserving strict `limbLenNat (aVal >>> bVal) < lkMaxMpzLimbs`
   unconditionally!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzPow

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.C0Grind
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Std.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Ref LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge3
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgNatRecWpMpzPow leaked arch imports: {arch.toList}"

/-! ## 1. Private Helpers for `lk_nat_pow` over `LkTwoZoneExtInv` -/

private theorem wp_call_spec_mp {Γ : Env} {fn : String} {as bs rs : List Ty}
    {S : Spec as bs} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hhas : Γ.Has fn S)
    (hpre : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call (as := as) (bs := bs) fn args k) m :=
  wp_call_of_spec args k (hhas _ m _ X hpre)

private theorem sep_or_l_mp {P1 P2 Q : Mem 64 → Prop} {m : Mem 64} :
    ((fun m0 => P1 m0 ∨ P2 m0) ⋆ Q) m → (P1 ⋆ Q) m ∨ (P2 ⋆ Q) m := by
  intro h; rcases sep_iff.mp h with ⟨m1, m2, hu, hd, h1 | h2, hq⟩
  · exact Or.inl (sep_iff.mpr ⟨m1, m2, hu, hd, h1, hq⟩)
  · exact Or.inr (sep_iff.mpr ⟨m1, m2, hu, hd, h2, hq⟩)

private theorem slabStride_le_2048_mp (sc : Nat) : slabStride sc ≤ 2048 := by
  unfold slabStride; repeat (split <;> try omega)

private theorem heapState_liveAt_cap_le_mp {st : HeapState} {p : BitVec 64} {c : Nat}
    (hlive : st.liveAt p = some c) : c ≤ 2 ^ 64 := by
  unfold HeapState.liveAt at hlive; split at hlive
  · cases hpm : st.pages[(p.toNat - st.dataBase.toNat) >>> pageShift]? with
    | none => simp [hpm] at hlive
    | some pm =>
      simp only [hpm] at hlive; split at hlive
      · simp only [Option.some.injEq] at hlive; subst hlive
        have := pm.run_pages.isLt; unfold pageSize; omega
      · split at hlive
        · split at hlive
          · simp only [Option.some.injEq] at hlive; subst hlive
            have := slabStride_le_2048_mp pm.sc_or_ord.toNat; omega
          · simp at hlive
        · simp at hlive
  · simp at hlive

private theorem multiHeapInv_live_cap_le_mp {mh : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {m : Mem 64} {p : BitVec 64} {c : Nat}
    (hm : MultiHeapInv mh regs live m) (hlive : live p = some c) : c ≤ 2 ^ 64 := by
  obtain ⟨st, _, rfl, hliveEq, hmM⟩ := hm; rw [← hliveEq] at hlive; unfold mheapMem at hmM
  rcases sep_iff.mp hmM with ⟨_, mr, _, _, _, hmr⟩
  have hgo : ∀ rs mr, multiLive rs p = some c → regionsMem rs mr → c ≤ 2 ^ 64 := by
    intro rs; induction rs with
    | nil => intro _ h _; simp [multiLive, AllocMap.empty] at h
    | cons r rs ih =>
      intro mr h hrm; simp only [multiLive] at h
      rcases sep_iff.mp hrm with ⟨_, m2, _, _, hAlloc, hRest⟩
      cases hrl : r.live p with
      | some c' =>
        rw [hrl, Option.some.injEq] at h; subst h
        obtain ⟨_, _, hliveAt, _⟩ := hAlloc
        exact heapState_liveAt_cap_le_mp (hliveAt.symm ▸ hrl)
      | none => rw [hrl] at h; exact ih m2 h hRest
  exact hgo st.regs mr hlive hmr

private def LkLocalOptExt (H0 : LkHeapMap) (p : BitVec 64) (val : Nat)
    (o : Option LkHeapObj) : Prop :=
  if val ≤ lkMaxSmallNat then p = lkBox (BitVec.ofNat 64 val) ∧ o = none
  else ∃ eo : LkHeapObj, o = some eo ∧ p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    H0 p = none ∧ eo.hdr = lkMkMpzHdr ∧
    ∃ (ma ms : BitVec 32) (md : BitVec 64) (ls : List (BitVec 64)) (lc : Nat),
      eo.pay = .mpz ma ms md ls lc ∧ md ≠ 0#64 ∧ ms.toNat = ls.length ∧
      ls.length = limbLenNat val ∧ ls.length ≤ lkMaxMpzLimbs ∧
      0 < ls.length ∧ ls[ls.length - 1]! ≠ 0#64 ∧ limbsVal ls = val

private def lkOptInsExt (H : LkHeapMap) (p : BitVec 64) : Option LkHeapObj → LkHeapMap
  | none => H | some eo => H.insert p eo

private theorem lkOptInsExt_comm {H : LkHeapMap} {p q : BitVec 64} {op oq : Option LkHeapObj}
    (hne : op.isSome → oq.isSome → p ≠ q) :
    lkOptInsExt (lkOptInsExt H p op) q oq = lkOptInsExt (lkOptInsExt H q oq) p op := by
  cases op <;> cases oq <;> try rfl
  funext r; by_cases hrq : r = q
  · subst hrq; simp [lkOptInsExt, LkHeapMap.insert, Ne.symm (hne rfl rfl)]
  · by_cases hrp : r = p
    · subst hrp; simp [lkOptInsExt, LkHeapMap.insert, hne rfl rfl]
    · simp [lkOptInsExt, LkHeapMap.insert, hrq, hrp]

private theorem lkOptInsExt_rot3 {H : LkHeapMap} {p q r : BitVec 64}
    {op oq or_ : Option LkHeapObj}
    (hpq : op.isSome → oq.isSome → p ≠ q) (hpr : op.isSome → or_.isSome → p ≠ r)
    (hqr : oq.isSome → or_.isSome → q ≠ r) :
    lkOptInsExt (lkOptInsExt (lkOptInsExt H p op) q oq) r or_ =
    lkOptInsExt (lkOptInsExt (lkOptInsExt H r or_) q oq) p op :=
  (lkOptInsExt_comm hqr).trans ((congrArg (fun h => lkOptInsExt h q oq)
    (lkOptInsExt_comm hpr)).trans (lkOptInsExt_comm hpq))

private theorem lkOptInsExt_ne_none {H : LkHeapMap} {p q : BitVec 64} {o : Option LkHeapObj}
    (hne : o.isSome → p ≠ q) : lkOptInsExt H q o p = none ↔ H p = none := by
  cases o with
  | none => rfl
  | some _ => dsimp only [lkOptInsExt]; rw [lkHeapMap_insert_ne _ (hne rfl)]

private theorem lkOptInsExt_ne_of_fresh {H : LkHeapMap} {p q : BitVec 64}
    {op oq : Option LkHeapObj}
    (h : oq.isSome → lkOptInsExt H p op q = none) : op.isSome → oq.isSome → p ≠ q :=
  fun h1 h2 heq => by
    subst heq; have hfn := h h2
    cases op with | none => simp at h1 | some _ => simp [lkOptInsExt, lkHeapMap_insert_self] at hfn

private theorem lkLocalOptExt_fresh {H0 : LkHeapMap} {p : BitVec 64} {val : Nat}
    {o : Option LkHeapObj} (h : LkLocalOptExt H0 p val o) : o.isSome → H0 p = none := by
  unfold LkLocalOptExt at h; split at h
  · intro hs; rw [h.2] at hs; simp at hs
  · intro _; obtain ⟨_, _, _, _, hnone, _⟩ := h; exact hnone

private theorem lkLocalOptExt_mono {H0 H1 : LkHeapMap} {p : BitVec 64} {val : Nat}
    {o : Option LkHeapObj} (h : LkLocalOptExt H0 p val o)
    (hf : o.isSome → H0 p = none → H1 p = none) :
    LkLocalOptExt H1 p val o := by
  unfold LkLocalOptExt at h ⊢; by_cases hs : val ≤ lkMaxSmallNat
  · simp only [hs, ↓reduceIte] at h ⊢; exact h
  · simp only [hs, ↓reduceIte] at h ⊢
    obtain ⟨eo, rfl, h1, h2, h3, h4, h5⟩ := h
    exact ⟨eo, rfl, h1, h2, hf rfl h3, h4, h5⟩

private theorem lkLocalOptExt_denotes {H0 H : LkHeapMap} {p : BitVec 64} {val : Nat}
    {o : Option LkHeapObj} (h : LkLocalOptExt H0 p val o)
    (hmem : ∀ eo, o = some eo → H p = some eo) : LkNatDenotes H p val := by
  unfold LkLocalOptExt at h; by_cases hs : val ≤ lkMaxSmallNat
  · simp only [hs, ↓reduceIte] at h; exact Or.inl ⟨hs, h.1⟩
  · simp only [hs, ↓reduceIte] at h
    obtain ⟨eo, ho, _, _, _, hhdr, ma, ms, md, ls, lc, hpay, hmd, hsz, _, _, hpos, htop, hval⟩ := h
    exact Or.inr ⟨by omega, eo, ma, ms, md, ls, lc, hmem eo ho, by rw [hhdr]; rfl, hpay, hmd, hsz,
      hpos, htop, hval⟩

private theorem lkLocalOptExt_to_freshStep {H0 : LkHeapMap} {p : BitVec 64} {val : Nat}
    {o : Option LkHeapObj} (h : LkLocalOptExt H0 p val o) :
    LkFreshMpzStep H0 (lkOptInsExt H0 p o) p val := by
  unfold LkLocalOptExt at h; by_cases hs : val ≤ lkMaxSmallNat
  · simp only [hs, ↓reduceIte] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Or.inl rfl, fun _ => ⟨Or.inl (Or.inl ⟨hs, rfl⟩), Or.inr (isTaggedScalar_lkBox _)⟩⟩
  · simp only [hs, ↓reduceIte] at h
    obtain ⟨eo, rfl, hpNe, hpSc, hpNone, hhdr, ma, ms, md, ls, lc, hpay, hmd, hsz, hlimEq,
      hlimLe, hpos, htop, hval⟩ := h
    refine ⟨Or.inr ⟨hpNe, hpSc, eo, hpNone, rfl, hhdr, by rw [hpay]; rfl,
      (fun _ _ hc => by rw [hpay] at hc; cases hc),
      fun a' s' d' ls' c' hp' => by
        rw [hpay] at hp'; injection hp' with _ _ _ hls' _; subst hls'; exact ⟨hlimEq, hlimLe⟩⟩,
      fun _ => ⟨Or.inl (Or.inr ⟨by omega, eo, ma, ms, md, ls, lc, lkHeapMap_insert_self _ _ _,
        by rw [hhdr]; rfl, hpay, hmd, hsz, hpos, htop, hval⟩), Or.inl hpNone⟩⟩

private theorem lkDen_box_iff_mp {H : LkHeapMap} {o : BitVec 64} {n k : Nat}
    (hSc : ∀ p e, H p = some e → isTaggedScalar p = false) (hk : k ≤ lkMaxSmallNat)
    (hd : LkNatDenotes H o n) : o = lkBox (BitVec.ofNat 64 k) ↔ n = k := by
  rcases hd with ⟨hle, rfl⟩ | ⟨hgt, e, _, _, _, _, _, hH, _⟩
  · refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have hu := congrArg (fun x => (lkUnbox x).toNat) h
    have h1 : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
    have h2 : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hk; omega)]
    rw [lkBox_unbox_small _ (by rw [h1]; exact hle), lkBox_unbox_small _ (by rw [h2]; exact hk),
      h1, h2] at hu; exact hu
  · exact ⟨fun h => by rw [h] at hH
                       exact absurd ((isTaggedScalar_lkBox _).symm.trans (hSc _ e hH)) (by decide),
      fun h => by omega⟩

private theorem lkNatOut_to_twoZoneExt {rt p : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {resVal : Nat} {F : Mem 64 → Prop} {m' : Mem 64}
    (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0)
    (hout : LkNatOut rt w.regs w.live w.rm resVal p
      (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) m')
    (hlenMax : p ≠ 0#64 → limbLenNat resVal ≤ lkMaxMpzLimbs) :
    (p = 0#64 ∧ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m') ∨
    (∃ o : Option LkHeapObj, p ≠ 0#64 ∧ LkLocalOptExt H p resVal o ∧
      (LkTwoZoneExtInv rt (lkOptInsExt H p o) LkPersistMap.empty ext ⋆ F) m') := by
  have hPackSame : ∀ (regs' : List RegionEntry) (m1 : Mem 64),
      (MultiHeapInv rt regs' w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) m1 →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m1 := fun regs' m1 hm1 => by
    let w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0 := { w with regs := regs' }
    have hcore := lkZoneCore_pack w' (F := LkPersistMem LkPersistMap.empty ⋆ F)
      (by dsimp only [LkZoneCoreData.mem, w']; fperm hm1)
    exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore⟩
  unfold LkNatOut at hout
  by_cases hs : resVal ≤ lkMaxSmallNat
  · simp only [hs, ↓reduceIte] at hout; obtain ⟨hp, regs', _, hm'⟩ := hout
    have hpNe : p ≠ 0#64 := by
      rw [hp]; intro hz; have hsc := isTaggedScalar_lkBox (BitVec.ofNat 64 resVal)
      rw [hz] at hsc; exact absurd hsc (by decide)
    exact Or.inr ⟨none, hpNe, by unfold LkLocalOptExt; simp [hs, hp],
      hPackSame regs' m' (by fperm hm')⟩
  · simp only [hs, ↓reduceIte] at hout
    rcases hout with ⟨rfl, regs', _, hm'⟩ |
      ⟨regs', lp, limbs, lcap, zcap, _, hpNe, hpSc, hpMod, hlpNe, hlpNeP, _, hlen, hpos, htop,
       hval, hlc, hzc, hlpNone, hpNone, hm'⟩
    · exact Or.inl ⟨rfl, hPackSame regs' m' (by fperm hm')⟩
    · have hlenLeMax : limbs.length ≤ lkMaxMpzLimbs := hlen ▸ hlenMax hpNe
      let live' := AllocMap.insert (AllocMap.insert w.live lp lcap) p zcap
      obtain ⟨_, _, _, _, hMh1, _⟩ := sep_iff.mp (by fperm hm' :
        (MultiHeapInv rt regs' live' ⋆ _) m')
      have hzcapLe := multiHeapInv_live_cap_le_mp hMh1
        (by dsimp only [live']; exact AllocMap.insert_self _ p zcap)
      have hlcapLe := multiHeapInv_live_cap_le_mp hMh1
        (by dsimp only [live']; rw [AllocMap.insert_ne _ hlpNeP, AllocMap.insert_self])
      have hpNotAddrs : p ∉ w.addrs := fun hmem => by
        have ⟨_, hc⟩ := (w.liveDom p).mpr (Or.inl hmem); rw [hpNone] at hc; nomatch hc
      have hpHnone : H p = none := by
        cases hHp : H p with
        | none => rfl | some o => exact absurd ((w.domH p).mp ⟨o, hHp⟩) hpNotAddrs
      let eo := LkHeapObj.mk lkMkMpzHdr zcap
        (.mpz (BitVec.ofNat 32 limbs.length) (BitVec.ofNat 32 limbs.length) lp limbs lcap)
      let rm' : LkRtMeta :=
        { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat,
                    liveMpzLimbs := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat }
      have hmsToNat : (BitVec.ofNat 32 limbs.length).toNat = limbs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenLeMax; omega)]
      have heoWf : eo.pay.Wf eo.hdr eo.cap := by
        refine ⟨rfl, hzc, hzcapLe, fun h => absurd h hlpNe,
          fun _ => ⟨?_, by rw [hmsToNat]; exact Nat.le_refl _, hlc, hlcapLe⟩⟩
        rw [BitVec.toInt_eq_toNat_cond, hmsToNat]
        simp only [show 2 * limbs.length < 2 ^ 32 by unfold lkMaxMpzLimbs at hlenLeMax; omega,
          ↓reduceIte]; rfl
      have haddrsLt : w.addrs.length + 1 < 2 ^ 64 := by
        have hndA : (p :: lp :: w.addrs).Nodup := by
          refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, w.nd⟩⟩
          · rcases List.mem_cons.mp hm with h | h
            · exact hlpNeP h.symm
            · exact hpNotAddrs h
          · have ⟨_, hc⟩ := (w.liveDom lp).mpr (Or.inl hm); rw [hlpNone] at hc; cases hc
        have hlt2 := nodup_bv64_nonzero_len_lt hndA fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact hpNe
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact hlpNe
            · obtain ⟨ox, hox⟩ := (w.domH x).mpr hx2; exact (w.objWf x ox (Or.inl hox)).1
        simp only [List.length_cons] at hlt2; omega
      have hrmLive : (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat =
          (p :: w.addrs).length + 0 + 0 := by
        have hlo := w.liveObjs; simp at hlo
        rw [hlo, BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp
      let H' := H.insert p eo
      have hcongr := lkHeapObjsMem_congr w.addrs fun q hq =>
        (lkHeapMap_insert_ne H (fun heq : q = p => hpNotAddrs (heq ▸ hq)) eo).symm
      let w' : LkZoneCoreData rt H' [] LkHeapMap.empty 0 ext 0 :=
        { w with
          regs := regs', live := live', rm := rm', addrs := p :: w.addrs,
          nd := List.nodup_cons.mpr ⟨hpNotAddrs, w.nd⟩, disjHQ := fun _ => Or.inr rfl,
          liveObjs := hrmLive,
          extra := fun q c hqc => by
            have hl := w.extra q c hqc
            have hneP : q ≠ p := fun h => by rw [h, hpNone] at hl; cases hl
            have hneL : q ≠ lp := fun h => by rw [h, hlpNone] at hl; cases hl
            dsimp only [live']; rw [AllocMap.insert_ne _ hneP, AllocMap.insert_ne _ hneL]; exact hl,
          domH := fun q => by
            by_cases hqp : q = p
            · subst hqp; simp [H', lkHeapMap_insert_self]
            · simp [H', lkHeapMap_insert_ne _ hqp, w.domH q, hqp],
          capPos := fun hpos => by
            obtain ⟨h1, h2, h3, h4, h5⟩ := w.capPos hpos
            have hneP : w.rm.delStack ≠ p := fun e => by rw [e, hpNone] at h2; nomatch h2
            have hneL : w.rm.delStack ≠ lp := fun e => by rw [e, hlpNone] at h2; nomatch h2
            exact ⟨h1, by dsimp only [live']; rw [AllocMap.insert_ne _ hneP,
              AllocMap.insert_ne _ hneL]; exact h2, h3, h4, h5⟩,
          objWf := fun q o hqo => by
            rcases hqo with h1 | h2
            · by_cases hqp : q = p
              · subst hqp; dsimp only [H'] at h1
                rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
                refine ⟨hpNe, hpSc, hpMod, by dsimp only [eo]; decide, AllocMap.insert_self _ _ _,
                  heoWf, fun d l hdl => ?_⟩
                simp only [eo, LkObjPayload.mpzBuf?, hlpNe, ↓reduceIte, Option.some.injEq,
                  Prod.mk.injEq] at hdl
                rcases hdl with ⟨rfl, rfl⟩
                exact ⟨hlpNe, hlpNeP, by dsimp only [live']; rw [AllocMap.insert_ne _ hlpNeP,
                  AllocMap.insert_self]⟩
              · dsimp only [H'] at h1; rw [lkHeapMap_insert_ne _ hqp] at h1
                have hw := w.objWf q o (Or.inl h1)
                have hqNeL : q ≠ lp := fun e => by
                  rw [e, hlpNone] at hw; exact absurd hw.2.2.2.2.1 (by simp)
                refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
                  by dsimp only [live']; rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hqNeL]
                     exact hw.2.2.2.2.1, hw.2.2.2.2.2.1, fun d l hdl => ?_⟩
                have ⟨a1, a2, hl⟩ := hw.2.2.2.2.2.2 d l hdl
                exact ⟨a1, a2, by dsimp only [live']; rw [AllocMap.insert_ne _ (fun e => by
                  rw [e, hpNone] at hl; nomatch hl), AllocMap.insert_ne _ (fun e => by
                  rw [e, hlpNone] at hl; nomatch hl)]; exact hl⟩
            · simp [LkHeapMap.empty] at h2,
          liveDom := fun q => by
            dsimp only [live']; by_cases hqp : q = p
            · subst hqp; simp [AllocMap.insert_self]
            · by_cases hql : q = lp
              · subst hql; rw [AllocMap.insert_ne _ hlpNeP, AllocMap.insert_self]
                exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr ⟨p, eo, lcap,
                  Or.inl (lkHeapMap_insert_self _ _ _),
                  by simp [eo, LkObjPayload.mpzBuf?, hlpNe]⟩))), fun _ => ⟨lcap, rfl⟩⟩
              · rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hql, w.liveDom q]
                simp only [List.mem_cons, hqp, false_or, rm']
                have heqM : (∃ q0 o0 lc, (H q0 = some o0 ∨ LkHeapMap.empty q0 = some o0) ∧
                      o0.pay.mpzBuf? = some (q, lc)) ↔
                    (∃ q0 o0 lc, (H' q0 = some o0 ∨ LkHeapMap.empty q0 = some o0) ∧
                      o0.pay.mpzBuf? = some (q, lc)) := by
                  constructor <;> rintro ⟨q0, o0, lc, h1 | h2, hmb⟩
                  · refine ⟨q0, o0, lc, Or.inl ?_, hmb⟩
                    dsimp only [H']
                    rw [lkHeapMap_insert_ne _ (fun e => by subst e; rw [hpHnone] at h1; nomatch h1)]
                    exact h1
                  · exact ⟨q0, o0, lc, Or.inr h2, hmb⟩
                  · by_cases h0p : q0 = p
                    · subst h0p; dsimp only [H'] at h1
                      rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
                      simp [eo, LkObjPayload.mpzBuf?, hlpNe] at hmb; exact absurd hmb.1.symm hql
                    · dsimp only [H'] at h1; rw [lkHeapMap_insert_ne _ h0p] at h1
                      exact ⟨q0, o0, lc, Or.inl h1, hmb⟩
                  · exact ⟨q0, o0, lc, Or.inr h2, hmb⟩
                simp only [heqM] }
      have hcore := lkZoneCore_pack w' (F := LkPersistMem LkPersistMap.empty ⋆ F) (by
        dsimp only [LkZoneCoreData.mem, w', H', lkHeapObjsMem]
        rw [lkHeapMap_insert_self, ← hcongr, show lkDelStackMem rm' [] w.dsRest w.dsCapBytes =
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes from rfl]
        dsimp only [eo, rm', live', lkHeapObjsMem] at hm' ⊢; fperm hm')
      refine Or.inr ⟨some eo, hpNe, ?_, sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore⟩⟩
      unfold LkLocalOptExt; simp only [hs, ↓reduceIte]
      exact ⟨eo, rfl, hpNe, hpSc, hpHnone, rfl, BitVec.ofNat 32 limbs.length,
        BitVec.ofNat 32 limbs.length, lp, limbs, lcap, rfl, hlpNe, hmsToNat, hlen, hlenLeMax,
        hpos, htop, hval⟩

private theorem lkDec_twoZoneExt_local_wp {Γ : Env} (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    {rt p : BitVec 64} {H0 H : LkHeapMap} {ext : AllocMap} {val : Nat} {o : Option LkHeapObj}
    {F : Mem 64 → Prop} {m : Mem 64} {rs : List Ty}
    {k : Tup Val [i32] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hExtFr : LkExtFramed ext F)
    (hloc : LkLocalOptExt H0 p val o) (hfresh : o.isSome → H p = none)
    (hm : (LkTwoZoneExtInv rt (lkOptInsExt H p o) LkPersistMap.empty ext ⋆ F) m)
    (hk : ∀ r m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var p, ()) k) m := by
  refine wp_call_spec_mp hDec ?_; dsimp only [vals, Arg.val]
  unfold LkLocalOptExt at hloc; by_cases hs : val ≤ lkMaxSmallNat
  · simp only [hs, ↓reduceIte] at hloc; obtain ⟨rfl, rfl⟩ := hloc
    have hwf := lkTwoZoneExt_heapWf hm
    have hHnone : H (lkBox (BitVec.ofNat 64 val)) = none := by
      cases hHp : H (lkBox (BitVec.ofNat 64 val)) with
      | none => rfl
      | some eo =>
        have hsc := (hwf _ eo hHp).2; rw [isTaggedScalar_lkBox] at hsc; cases hsc
    refine lkTwoZoneExt_dec_nonfree_step hExtFr hm (Or.inr (Or.inl (isTaggedScalar_lkBox _)))
      fun m' hm' => ?_
    dsimp only [lkOptInsExt, LkHeapMap.decSharedAt] at hm'; rw [hHnone] at hm'
    exact hk (0#32, ()) m' hm'
  · simp only [hs, ↓reduceIte] at hloc
    obtain ⟨eo, rfl, _, _, _, hhdr, ma, ms, md, ls, lc, hpay, _⟩ := hloc
    have herase : (lkOptInsExt H p (some eo)).erase p = H := funext fun q => by
      by_cases hqp : q = p
      · subst hqp; simp [LkHeapMap.erase, hfresh rfl]
      · simp [lkOptInsExt, LkHeapMap.erase, LkHeapMap.insert, hqp]
    have hdrop : LkWorklistDropOomSafe LkPersistMap.empty (fun H' => H' = H) 0 p eo
        ((lkOptInsExt H p (some eo)).erase p) [] LkHeapMap.empty := by
      rw [herase]; dsimp only [LkWorklistDropOomSafe]; rw [hpay]
      exact ⟨rfl, rfl, rfl⟩
    exact lkTwoZoneExt_dec_free_step hExtFr hm (lkHeapMap_insert_self _ _ _)
      (by rw [hhdr]; decide) hdrop fun H' m' hEq hm' => by subst hEq; exact hk (1#32, ()) m' hm'

private theorem lkAllocMpzLimbs_twoZoneExt_wp {Γ : Env}
    (hAlloc : Γ.Has "lk_alloc_mpz_limbs" lkAllocMpzLimbsSpec)
    {rt a : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {aVal : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} {rs : List Ty}
    {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (haGt : lkMaxSmallNat < aVal) (hden : LkNatDenotes H a aVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hk : ∀ p m',
      ((p = 0#64 ∧ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m') ∨
       (∃ o : Option LkHeapObj, p ≠ 0#64 ∧ LkLocalOptExt H p aVal o ∧
        (LkTwoZoneExtInv rt (lkOptInsExt H p o) LkPersistMap.empty ext ⋆ F) m')) →
      wp Γ Q X (k (p, ())) m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.imm 16#64, ())) (fun p1 =>
      .load i64 (Arg.var p1.1) (fun d =>
        .let_ (Op.mk (.add i64) (Arg.var a, Arg.imm 12#64, ())) (fun p2 =>
          .load i32 (Arg.var p2.1) (fun sz =>
            .let_ (Op.mk (.zext 32 64) (Arg.var sz, ())) (fun sz64 =>
              .call (as := [i64, i64, i64]) (bs := [i64]) "lk_alloc_mpz_limbs"
                (Arg.var rt, Arg.var d, Arg.var sz64.1, ()) k)))))) m := by
  rcases hden with ⟨hle, _⟩ | ⟨_, e, ma, ms, md, ls, lc, hHa, _, hpay, hmd, hsz, hpos, htop, hval⟩
  · omega
  · rcases sep_pure_l.mp hm with ⟨_, hm1⟩
    obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
      (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
    have hsplit := lkHeapObjsMem_split_mem H w.nd ((w.domH a).mp ⟨e, hHa⟩) hHa
    have hms64 : (ms.setWidth 64).toNat = ls.length := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := ms.isLt; omega), hsz]
    dsimp only [LkZoneCoreData.mem] at hmW; rw [hsplit] at hmW
    unfold LkHeapObj.atPtr at hmW; rw [hpay] at hmW
    unfold LkObjPayload.atPtr at hmW; simp only [hmd, ↓reduceIte] at hmW
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_spec_mp hAlloc ?_; dsimp only [vals, Arg.val, lkAllocMpzLimbsSpec]
      by_cases hgtMax : lkMaxMpzLimbs < (ms.setWidth 64).toNat
      · simp only [hgtMax, ↓reduceIte]; exact hk 0#64 m (Or.inl ⟨rfl, hm⟩)
      · simp only [hgtMax, ↓reduceIte]
        refine ⟨w.regs, w.live, w.rm, ls,
          LeanObjHdr.bytesRep.atPtr a e.hdr ⋆ cell (t := i32) (a + 8#64) ma ⋆
          cell (t := i32) (a + 12#64) ms ⋆ cell64 (a + 16#64) md ⋆
          region (a + 24#64) (e.cap - 24) ⋆
          region (md + BitVec.ofNat 64 (ls.length * 8)) (lc - ls.length * 8) ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H (w.addrs.erase a) ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F,
          by rw [hms64]; exact Nat.le_refl _, by fperm hmW, fun p m' hout => ?_⟩
        rw [hms64, List.take_length, hval] at hout
        have hll : limbLenNat aVal ≤ lkMaxMpzLimbs := by
          have h1 := limbLenNat_eq_of_nonzero_last hpos htop; rw [hval] at h1; omega
        have hout' : LkNatOut rt w.regs w.live w.rm aVal p
            (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
             lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) m' := by
          unfold LkNatOut at hout ⊢
          simp only [show ¬ aVal ≤ lkMaxSmallNat by omega, ↓reduceIte] at hout ⊢
          have hBack : ∀ m0, (array64 md ls ⋆ (LeanObjHdr.bytesRep.atPtr a e.hdr ⋆
              cell (t := i32) (a + 8#64) ma ⋆ cell (t := i32) (a + 12#64) ms ⋆
              cell64 (a + 16#64) md ⋆ region (a + 24#64) (e.cap - 24) ⋆
              region (md + BitVec.ofNat 64 (ls.length * 8)) (lc - ls.length * 8) ⋆
              lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H (w.addrs.erase a) ⋆
              lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F)) m0 →
              (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
               lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) m0 :=
            fun m0 h0 => by
              rw [hsplit]; unfold LkHeapObj.atPtr; rw [hpay]; unfold LkObjPayload.atPtr
              simp only [hmd, ↓reduceIte]; fperm h0
          rcases hout with ⟨rfl, regs', hg', hm'⟩ |
            ⟨regs', lp, ls', lc', zc', hg', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
             h13, h14, hm'⟩
          · exact Or.inl ⟨rfl, regs', hg', by
              have h1 := sep_mono hBack (by fperm hm' : ((array64 md ls ⋆ _) ⋆ _) m'); fperm h1⟩
          · exact Or.inr ⟨regs', lp, ls', lc', zc', hg', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
              h11, h12, h13, h14, by
                have h1 := sep_mono hBack (by fperm hm' : ((array64 md ls ⋆ _) ⋆ _) m'); fperm h1⟩
        exact hk p m' (lkNatOut_to_twoZoneExt w hout' (fun _ => hll))

private theorem lkNatMul_twoZoneExt_wp {Γ : Env} (hMul : Γ.Has "lk_nat_mul" lkNatMulSpec)
    {rt pool x y : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {xVal yVal : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} {rs : List Ty}
    {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hx : LkNatDenotes H x xVal) (hy : LkNatDenotes H y yVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hk : ∀ p m',
      ((p = 0#64 ∧ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m') ∨
       (∃ o : Option LkHeapObj, p ≠ 0#64 ∧ LkLocalOptExt H p (xVal * yVal) o ∧
        (LkTwoZoneExtInv rt (lkOptInsExt H p o) LkPersistMap.empty ext ⋆ F) m')) →
      wp Γ Q X (k (p, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "lk_nat_mul"
      (Arg.var rt, Arg.var pool, Arg.var x, Arg.var y, ()) k) m := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  have hHeapSc : ∀ p e, H p = some e → isTaggedScalar p = false :=
    fun p e h => (w.objWf p e (Or.inl h)).2.1
  let Frame0 := lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ F
  rcases sep_iff.mp (by dsimp only [LkZoneCoreData.mem] at hmW; dsimp only [Frame0]; fperm hmW :
      ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm) ⋆
       (lkHeapObjsMem H w.addrs ⋆ Frame0)) m) with ⟨mA, mB, hmuAB, hdiAB, hmA, hmB⟩
  have hOne : ∀ (o : BitVec 64) (n : Nat) (ps : List (BitVec 64)) (G : Mem 64 → Prop) (m0 : Mem 64),
      ps.Nodup → (∀ e, H o = some e → o ∈ ps) → LkNatDenotes H o n → (lkHeapObjsMem H ps ⋆ G) m0 →
      ∃ (vo : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (ps' : List (BitVec 64))
        (R1 : Mem 64 → Prop),
        ps'.Nodup ∧ (∀ q, q ≠ o → q ∈ ps → q ∈ ps') ∧
        lkNatViewWf o n vo ∧ (lkNatViewMem o vo ⋆ lkHeapObjsMem H ps' ⋆ R1 ⋆ G) m0 ∧
        (∀ m1, (lkNatViewMem o vo ⋆ lkHeapObjsMem H ps' ⋆ R1 ⋆ G) m1 →
          (lkHeapObjsMem H ps ⋆ G) m1) := by
    intro o n ps G m0 hndP hdomP hden hm0
    rcases hden with ⟨hle, rfl⟩ | ⟨hgt, e, ma, ms, md, ls, lc, hHo, _, hpay, hmd, hsz, hpos, htop,
      hval⟩
    · exact ⟨none, ps, emp, hndP, fun _ _ h => h, ⟨hle, rfl⟩,
        by dsimp only [lkNatViewMem]; rw [emp_sep, sep_emp]; exact hm0,
        fun _ h => by dsimp only [lkNatViewMem] at h; rwa [emp_sep, sep_emp] at h⟩
    · have hsp := lkHeapObjsMem_split_mem H hndP (hdomP e hHo) hHo
      rw [hsp] at hm0; unfold LkHeapObj.atPtr at hm0; rw [hpay] at hm0
      unfold LkObjPayload.atPtr at hm0; simp only [hmd, ↓reduceIte] at hm0
      refine ⟨some (ms, md, ls), ps.erase o, LeanObjHdr.bytesRep.atPtr o e.hdr ⋆
        cell (t := i32) (o + 8#64) ma ⋆ region (o + 24#64) (e.cap - 24) ⋆
        region (md + BitVec.ofNat 64 (ls.length * 8)) (lc - ls.length * 8),
        List.Nodup.erase o hndP, fun q hne h => (List.mem_erase_of_ne hne).mpr h,
        ⟨hgt, hHeapSc o e hHo, hmd, hsz, hpos, htop, hval⟩,
        by dsimp only [lkNatViewMem]; fperm hm0, fun m1 hm1 => ?_⟩
      rw [hsp]; unfold LkHeapObj.atPtr; rw [hpay]; unfold LkObjPayload.atPtr
      simp only [hmd, ↓reduceIte]; dsimp only [lkNatViewMem] at hm1; fperm hm1
  have hExtract : ∃ (vx vy : Option (BitVec 32 × BitVec 64 × List (BitVec 64)))
      (Rrest : Mem 64 → Prop),
      lkNatViewWf x xVal vx ∧ lkNatViewWf y yVal vy ∧ (lkNatPairViewMem x y vx vy ⋆ Rrest) mB ∧
      (∀ m0, (lkNatPairViewMem x y vx vy ⋆ Rrest) m0 →
        (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) m0) := by
    obtain ⟨vx, ps1, R1, hnd1, hdom1, hwfX, hm1, hback1⟩ :=
      hOne x xVal w.addrs Frame0 mB w.nd (fun e h => (w.domH x).mp ⟨e, h⟩) hx hmB
    by_cases hxy : x = y
    · subst hxy
      have hveq := lkNatDenotes_functional hHeapSc hx hy; subst hveq
      refine ⟨vx, vx, lkHeapObjsMem H ps1 ⋆ R1 ⋆ Frame0, hwfX, hwfX,
        sep_mono (P := lkNatViewMem x vx) (P' := lkNatPairViewMem x x vx vx)
          (fun _ h => Or.inl ⟨rfl, rfl, h⟩) (by fperm hm1), fun m0 hm0 => ?_⟩
      rcases sep_or_l_mp hm0 with hAl | hDj
      · rw [sep_pure_l, sep_pure_l] at hAl
        have h2 := hback1 m0 (by fperm hAl.2.2); dsimp only [Frame0] at h2; fperm h2
      · cases vx with
        | none =>
          dsimp only [lkNatViewMem] at hDj; rw [emp_sep, emp_sep] at hDj
          have h2 := hback1 m0 (by dsimp only [lkNatViewMem]; rw [emp_sep]; fperm hDj)
          dsimp only [Frame0] at h2; fperm h2
        | some t =>
          exfalso; dsimp only [lkNatViewMem] at hDj
          exact sep_disjoint_mem_ne (by fperm hDj :
            (cell64 (x + 16#64) t.2.1 ⋆ (cell64 (x + 16#64) t.2.1 ⋆
              (cell (t := i32) (x + 12#64) t.1 ⋆ cell (t := i32) (x + 12#64) t.1 ⋆
               array64 t.2.1 t.2.2 ⋆ array64 t.2.1 t.2.2 ⋆
               lkHeapObjsMem H ps1 ⋆ R1 ⋆ Frame0))) m0)
            (fun _ => cell64_mem_base)
            (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base)) rfl
    · obtain ⟨vy, ps2, R2, _, _, hwfY, hm2, hback2⟩ := hOne y yVal ps1
        (lkNatViewMem x vx ⋆ R1 ⋆ Frame0) mB hnd1
        (fun e h => hdom1 y (Ne.symm hxy) ((w.domH y).mp ⟨e, h⟩)) hy (by fperm hm1)
      refine ⟨vx, vy, lkHeapObjsMem H ps2 ⋆ R2 ⋆ R1 ⋆ Frame0, hwfX, hwfY,
        sep_mono (P := lkNatViewMem x vx ⋆ lkNatViewMem y vy) (P' := lkNatPairViewMem x y vx vy)
          (fun _ h => Or.inr h) (by fperm hm2), fun m0 hm0 => ?_⟩
      rcases sep_or_l_mp hm0 with hAl | hDj
      · rw [sep_pure_l] at hAl; exact absurd hAl.1 hxy
      · have h2 := hback1 m0 (by have h := hback2 m0 (by fperm hDj); fperm h)
        dsimp only [Frame0] at h2; fperm h2
  obtain ⟨vx, vy, Rrest, hwfX, hwfY, hmPair, hBack⟩ := hExtract
  have hmCall : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkNatPairViewMem x y vx vy ⋆ Rrest) m := by
    have h0 := sep_iff.mpr ⟨mA, mB, hmuAB, hdiAB, hmA, hmPair⟩; fperm h0
  refine wp_call_spec_mp hMul ?_; dsimp only [vals, Arg.val, lkNatMulSpec]
  refine ⟨w.regs, w.live, w.rm, xVal, yVal, vx, vy, Rrest, hwfX, hwfY, hmCall,
    fun p m' hout hlenMax => ?_⟩
  have hout' : LkNatOut rt w.regs w.live w.rm (xVal * yVal) p
      (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) m' := by
    unfold LkNatOut at hout ⊢
    by_cases hsm : xVal * yVal ≤ lkMaxSmallNat
    · simp only [hsm, ↓reduceIte] at hout ⊢; rcases hout with ⟨hp, regs', hg', hm'⟩
      exact ⟨hp, regs', hg', by
        have h1 := sep_mono hBack (by fperm hm' : ((lkNatPairViewMem x y vx vy ⋆ Rrest) ⋆ _) m')
        fperm h1⟩
    · simp only [hsm, ↓reduceIte] at hout ⊢
      rcases hout with ⟨hp, regs', hg', hm'⟩ |
        ⟨regs', lp, ls, lc, zc, hg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
         hm'⟩
      · exact Or.inl ⟨hp, regs', hg', by
          have h1 := sep_mono hBack (by fperm hm' : ((lkNatPairViewMem x y vx vy ⋆ Rrest) ⋆ _) m')
          fperm h1⟩
      · exact Or.inr ⟨regs', lp, ls, lc, zc, hg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
          h13, h14, by
            have h1 := sep_mono hBack (by fperm hm' : ((lkNatPairViewMem x y vx vy ⋆ Rrest) ⋆ _) m')
            fperm h1⟩
  exact hk p m' (lkNatOut_to_twoZoneExt w hout' hlenMax)

public section

/-! ## 2. Real Compiled `lk_nat_pow` over `LkTwoZoneExtInv` -/

/-- Exact `LkTwoZoneExtInv` specification for `lk_nat_pow(rt, pool, a, b)`. -/
@[expose] def lkNatPowTwoZoneExtSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (aVal bVal : Nat) (F : Mem 64 → Prop),
      LkExtFramed ext F ∧ LiveNatIn H a aVal ∧ LiveNatIn H b bVal ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ p H' m', LkFreshMpzStep H H' p (aVal ^ bVal) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (p, ()) m'

theorem lkNatPowTwoZoneExtSpec_xfree : lkNatPowTwoZoneExtSpec.XFree := by xfree

/-- Real compiled C0 WP for `lk_nat_pow.body` directly over `LkTwoZoneExtInv` + `lkDecExtCoreSpec`!
-/
theorem lk_nat_pow_twoZoneExt_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_mpz_limbs" lkAllocMpzLimbsSpec)
    (hMul : Γ.Has "lk_nat_mul" lkNatMulSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) :
    ∀ xs m Q X, lkNatPowTwoZoneExtSpec xs m Q X → Func.wp Γ lk_nat_pow.body xs m Q X := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q X ⟨H0, ext, aVal, bVal, F, hExtFr, haLive, hbLive, hm, hQ⟩
  have haDen : LkNatDenotes H0 a aVal := haLive.elim id fun ⟨_, _, _, _, hp, _⟩ => by cases hp
  have hbDen : LkNatDenotes H0 b bVal := hbLive.elim id fun ⟨_, _, _, _, hp, _⟩ => by cases hp
  dsimp only [Func.wp, lk_nat_pow, lk_nat_pow_body]
  have hwf0 := lkTwoZoneExt_heapWf hm
  have hSc0 : ∀ p e, H0 p = some e → isTaggedScalar p = false := fun p e h => (hwf0 p e h).2
  have hDen1 : ∀ o n, LkNatDenotes H0 o n → (o = 1#64 ↔ n = 0) := fun o n hd => by
    rw [show (1#64 : BitVec 64) = lkBox (BitVec.ofNat 64 0) by decide]
    exact lkDen_box_iff_mp hSc0 (k := 0) (by unfold lkMaxSmallNat; omega) hd
  have hDen3 : a = 3#64 ↔ aVal = 1 := by
    rw [show (3#64 : BitVec 64) = lkBox (BitVec.ofNat 64 1) by decide]
    exact lkDen_box_iff_mp hSc0 (k := 1) (by unfold lkMaxSmallNat; omega) haDen
  have hOom : ∀ m', (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext ⋆ F) m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 H0 m' ⟨Or.inl rfl, fun h => absurd rfl h⟩ hm'
  by_cases hb0 : bVal = 0
  · have hbEq1 : b = 1#64 := (hDen1 b bVal hbDen).mpr hb0
    sym => fsteps; ftactic =>
      exact hQ 3#64 H0 m ⟨Or.inl rfl, fun _ =>
        ⟨Or.inl (Or.inl ⟨by rw [hb0, Nat.pow_zero]; unfold lkMaxSmallNat; omega,
          by rw [hb0, Nat.pow_zero]; decide⟩),
         Or.inr (by decide)⟩⟩ hm
  · have hbNe1 : b ≠ 1#64 := fun h => hb0 ((hDen1 b bVal hbDen).mp h)
    by_cases ha0 : aVal = 0
    · have haEq1 : a = 1#64 := (hDen1 a aVal haDen).mpr ha0
      sym => fsteps; ftactic =>
        exact hQ 1#64 H0 m ⟨Or.inl rfl, fun _ =>
          ⟨Or.inl (Or.inl ⟨by rw [ha0, Nat.zero_pow (Nat.pos_of_ne_zero hb0)];
                              unfold lkMaxSmallNat; omega,
            by rw [ha0, Nat.zero_pow (Nat.pos_of_ne_zero hb0)]; decide⟩),
           Or.inr (by decide)⟩⟩ hm
    · have haNe1 : a ≠ 1#64 := fun h => ha0 ((hDen1 a aVal haDen).mp h)
      by_cases ha1 : aVal = 1
      · have haEq3 : a = 3#64 := hDen3.mpr ha1
        sym => fsteps; ftactic =>
          exact hQ 3#64 H0 m ⟨Or.inl rfl, fun _ =>
            ⟨Or.inl (Or.inl ⟨by rw [ha1, Nat.one_pow]; unfold lkMaxSmallNat; omega,
              by rw [ha1, Nat.one_pow]; decide⟩), Or.inr (by decide)⟩⟩ hm
      · have haNe3 : a ≠ 3#64 := fun h => ha1 (hDen3.mp h)
        rcases hbDen with ⟨hbLe, rfl⟩ | ⟨_, eB, _, _, _, _, _, hHb, _⟩
        · have hbSc := isTaggedScalar_lkBox (BitVec.ofNat 64 bVal)
          have hbOdd : (lkBox (BitVec.ofNat 64 bVal) &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
          have hbBv : (BitVec.ofNat 64 bVal).toNat = bVal := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hbLe; omega)]
          have heToNat : (lkBox (BitVec.ofNat 64 bVal) >>> (1 : BitVec 64)).toNat = bVal := by
            change (lkUnbox (lkBox (BitVec.ofNat 64 bVal))).toNat = bVal
            rw [lkBox_unbox_small _ (by rw [hbBv]; exact hbLe), hbBv]
          by_cases heBig : 0xFFFFFFFF < bVal
          · have hgtBv : (0xFFFFFFFF#64 : BitVec 64).ult
                (lkBox (BitVec.ofNat 64 bVal) >>> (1 : BitVec 64)) = true := by
              unfold BitVec.ult; rw [heToNat]; simp [heBig]
            sym => fsteps; ftactic => exact hOom m hm
          · have hleBv : (0xFFFFFFFF#64 : BitVec 64).ult
                (lkBox (BitVec.ofNat 64 bVal) >>> (1 : BitVec 64)) = false := by
              unfold BitVec.ult; rw [heToNat]; simp [heBig]
            have hPostAcc : ∀ (acc : BitVec 64) (oAcc : Option LkHeapObj) (m' : Mem 64),
                LkLocalOptExt H0 acc (aVal ^ bVal) oAcc →
                (LkTwoZoneExtInv rt (lkOptInsExt H0 acc oAcc) LkPersistMap.empty ext ⋆ F) m' →
                Q (acc, ()) m' := fun acc oAcc m' hloc hm' =>
              hQ acc (lkOptInsExt H0 acc oAcc) m' (lkLocalOptExt_to_freshStep hloc) hm'
            sym => fsteps_nogrp; ftactic =>
              refine wp_join_group
                (fun p m1 => ∃ oBase : Option LkHeapObj, LkLocalOptExt H0 p.1 aVal oBase ∧
                  (LkTwoZoneExtInv rt (lkOptInsExt H0 p.1 oBase) LkPersistMap.empty ext ⋆ F) m1)
                (fun _ ⟨base0, ⟨⟩⟩ m1 ⟨oBase0, hlocB0, hm1⟩ => ?_) (fun Jb hJb => ?_)
              · dsimp only at hlocB0 hm1
                sym => fsteps_nogrp; ftactic =>
                  refine wp_while_record (ts := [i64, i64, i64])
                    (α := BitVec 64 × BitVec 64 × BitVec 64 × Nat × Nat ×
                      Option LkHeapObj × Option LkHeapObj)
                    (fun st => (st.1, st.2.1, st.2.2.1, ())) (fun st => st.1.toNat)
                    (fun st =>
                      st.2.2.2.1 * st.2.2.2.2.1 ^ st.1.toNat = aVal ^ bVal ∧
                      LkLocalOptExt H0 st.2.1 st.2.2.2.1 st.2.2.2.2.2.1 ∧
                      LkLocalOptExt (lkOptInsExt H0 st.2.1 st.2.2.2.2.2.1)
                        st.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.2)
                    (fun st => LkTwoZoneExtInv rt
                      (lkOptInsExt (lkOptInsExt H0 st.2.1 st.2.2.2.2.2.1)
                        st.2.2.1 st.2.2.2.2.2.2) LkPersistMap.empty ext) F
                    (fun _L hL => by
                      dsimp only [wp, vals, Arg.val]
                      exact hL (lkBox (BitVec.ofNat 64 bVal) >>> 1, 3#64, base0, 1, aVal,
                          none, oBase0) m1
                        ⟨by rw [show (lkBox (BitVec.ofNat 64 bVal) >>> 1).toNat = bVal from
                              heToNat, Nat.one_mul],
                         by unfold LkLocalOptExt; simp [show 1 ≤ lkMaxSmallNat by
                              unfold lkMaxSmallNat; omega]; decide, hlocB0⟩ hm1)
                    fun _L ⟨eL, accL, baseL, accV, baseV, oAcc, oBase⟩ mL hInv hmL ih => ?_
                  obtain ⟨hpowEq, hlocA, hlocB⟩ := hInv
                  dsimp only at hpowEq hlocA hlocB hmL; dsimp only [Blocks.get]
                  have hfreshB := lkLocalOptExt_fresh hlocB
                  have hfreshA := lkLocalOptExt_fresh hlocA
                  have hABne := lkOptInsExt_ne_of_fresh hfreshB
                  have hfreshA_B : oAcc.isSome → (lkOptInsExt H0 baseL oBase) accL = none :=
                    fun h1 => (lkOptInsExt_ne_none (hABne h1)).mpr (hfreshA h1)
                  by_cases hePos : 0 < eL.toNat
                  · have hugt : (0#64 : BitVec 64).ult eL = true := by
                      unfold BitVec.ult; simp [hePos]
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_join_group
                        (fun p m2 => ∃ (accV1 : Nat) (oAcc1 : Option LkHeapObj),
                          accV1 * baseV ^ (2 * (eL.toNat / 2)) = aVal ^ bVal ∧
                          LkLocalOptExt H0 p.1 accV1 oAcc1 ∧
                          LkLocalOptExt (lkOptInsExt H0 p.1 oAcc1) baseL baseV oBase ∧
                          (LkTwoZoneExtInv rt (lkOptInsExt (lkOptInsExt H0 p.1 oAcc1) baseL oBase)
                            LkPersistMap.empty ext ⋆ F) m2)
                        (fun _ ⟨acc1, ⟨⟩⟩ m2 ⟨accV1, oAcc1, hpow1, hlocA1, hlocB1, hm2⟩ => ?_)
                        (fun Jm hJm => ?_)
                      · dsimp only at hlocA1 hlocB1 hm2
                        have hfreshB1 := lkLocalOptExt_fresh hlocB1
                        have hfreshA1 := lkLocalOptExt_fresh hlocA1
                        have he1ToNat : (eL >>> (1 : BitVec 64)).toNat = eL.toNat / 2 := by
                          rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
                            show (1 : BitVec 64).toNat = 1 from rfl,
                            Nat.shiftRight_eq_div_pow, Nat.pow_one]
                        by_cases he1Zero : eL.toNat / 2 = 0
                        · have he1Eq0 : (eL >>> (1 : BitVec 64)) = 0#64 :=
                            BitVec.eq_of_toNat_eq (by rw [he1ToNat, he1Zero]; rfl)
                          have hpowEnd : accV1 = aVal ^ bVal := by simpa [he1Zero] using hpow1
                          sym => fsteps_nogrp; ftactic =>
                            refine lkDec_twoZoneExt_local_wp hDec hExtFr hlocB1 hfreshB1 hm2
                              fun _ m3 hm3 => by
                                dsimp only [wp]; exact hPostAcc acc1 oAcc1 m3 (hpowEnd ▸ hlocA1) hm3
                        · have he1Ne0 : (eL >>> (1 : BitVec 64)) ≠ 0#64 := fun hz =>
                            he1Zero (by rw [← he1ToNat, hz]; rfl)
                          have hdenB1 : LkNatDenotes
                              (lkOptInsExt (lkOptInsExt H0 acc1 oAcc1) baseL oBase) baseL baseV :=
                            lkLocalOptExt_denotes hlocB1 fun eo heq => by
                              rw [heq]; exact lkHeapMap_insert_self _ _ _
                          sym => fsteps_nogrp; ftactic =>
                            refine lkNatMul_twoZoneExt_wp hMul hdenB1 hdenB1 hm2
                              fun nextB m3 hresB => ?_
                            rcases hresB with ⟨rfl, hm3⟩ | ⟨oNextB, hnbNe0, hlocNB, hm3⟩
                            · refine lkDec_twoZoneExt_local_wp hDec hExtFr hlocB1 hfreshB1 hm3
                                fun _ m4 hm4 => ?_
                              sym => fsteps_nogrp; ftactic =>
                                refine lkDec_twoZoneExt_local_wp hDec hExtFr hlocA1 hfreshA1 hm4
                                  fun _ m5 hm5 => by dsimp only [wp]; exact hOom m5 hm5
                            · have hBneNB := lkOptInsExt_ne_of_fresh (lkLocalOptExt_fresh hlocNB)
                              have hm3c : (LkTwoZoneExtInv rt
                                  (lkOptInsExt
                                    (lkOptInsExt (lkOptInsExt H0 acc1 oAcc1) nextB oNextB)
                                    baseL oBase) LkPersistMap.empty ext ⋆ F) m3 := by
                                rwa [lkOptInsExt_comm (fun h1 h2 => Ne.symm (hBneNB h2 h1))]
                              refine lkDec_twoZoneExt_local_wp hDec hExtFr hlocB1
                                (fun h1 => (lkOptInsExt_ne_none (hBneNB h1)).mpr (hfreshB1 h1))
                                hm3c fun _ m4 hm4 => ?_
                              sym => fsteps_nogrp; ftactic =>
                                exact ih (eL >>> 1, acc1, nextB, accV1, baseV * baseV,
                                    oAcc1, oNextB) m4
                                  (by show (eL >>> 1).toNat < eL.toNat
                                      rw [show (eL >>> 1).toNat = eL.toNat / 2 from he1ToNat]
                                      omega)
                                  ⟨by show accV1 * (baseV * baseV) ^ (eL >>> 1).toNat = aVal ^ bVal
                                      rw [show (eL >>> 1).toNat = eL.toNat / 2 from he1ToNat,
                                        ← Nat.pow_two, ← Nat.pow_mul]; exact hpow1, hlocA1,
                                   lkLocalOptExt_mono hlocNB fun h1 h4 =>
                                     (lkOptInsExt_ne_none fun h2 => Ne.symm (hBneNB h2 h1)).mp h4⟩
                                  hm4
                      · by_cases hodd : (eL &&& 1#64) = 0#64
                        · have hev : eL.toNat % 2 = 0 := by
                            have h1 := congrArg BitVec.toNat hodd
                            rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
                              Nat.and_one_is_mod] at h1; exact h1
                          sym => fsteps; ftactic => exact ⟨accV, oAcc,
                            by rw [show 2 * (eL.toNat / 2) = eL.toNat by omega]; exact hpowEq,
                            hlocA, hlocB, hmL⟩
                        · have hoddNat : eL.toNat % 2 = 1 := by
                            have hne : (eL &&& 1#64).toNat ≠ 0 :=
                              fun h => hodd (BitVec.eq_of_toNat_eq h)
                            rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
                              Nat.and_one_is_mod] at hne; omega
                          have hpowMul : (accV * baseV) * baseV ^ (2 * (eL.toNat / 2)) =
                              aVal ^ bVal := by
                            rw [show eL.toNat = 2 * (eL.toNat / 2) + 1 by omega,
                              Nat.pow_succ] at hpowEq; rw [← hpowEq]; ac_rfl
                          have hdenA : LkNatDenotes
                              (lkOptInsExt (lkOptInsExt H0 accL oAcc) baseL oBase) accL accV :=
                            lkLocalOptExt_denotes hlocA fun eo heq => by
                              rw [lkOptInsExt_comm hABne, heq]; exact lkHeapMap_insert_self _ _ _
                          have hdenB : LkNatDenotes
                              (lkOptInsExt (lkOptInsExt H0 accL oAcc) baseL oBase) baseL baseV :=
                            lkLocalOptExt_denotes hlocB fun eo heq => by
                              rw [heq]; exact lkHeapMap_insert_self _ _ _
                          sym => fsteps_nogrp; ftactic =>
                            refine lkNatMul_twoZoneExt_wp hMul hdenA hdenB hmL
                              fun nextA m2 hresA => ?_
                            rcases hresA with ⟨rfl, hm2⟩ | ⟨oNextA, hnaNe0, hlocNA, hm2⟩
                            · have hm2c : (LkTwoZoneExtInv rt
                                  (lkOptInsExt (lkOptInsExt H0 baseL oBase) accL oAcc)
                                  LkPersistMap.empty ext ⋆ F) m2 := by
                                rwa [lkOptInsExt_comm (fun h1 h2 => Ne.symm (hABne h2 h1))]
                              refine lkDec_twoZoneExt_local_wp hDec hExtFr hlocA hfreshA_B hm2c
                                fun _ m3 hm3 => ?_
                              sym => fsteps_nogrp; ftactic =>
                                refine lkDec_twoZoneExt_local_wp hDec hExtFr hlocB
                                  (fun hs => (lkOptInsExt_ne_none fun h1 =>
                                    Ne.symm (hABne h1 hs)).mp (hfreshB hs)) hm3
                                  fun _ m4 hm4 => by dsimp only [wp]; exact hOom m4 hm4
                            · have hfreshNA := lkLocalOptExt_fresh hlocNA
                              have hBneNA := lkOptInsExt_ne_of_fresh hfreshNA
                              have hAneNA := lkOptInsExt_ne_of_fresh (fun h2 => by
                                have h := hfreshNA h2; rwa [lkOptInsExt_comm hABne] at h)
                              have hm2c : (LkTwoZoneExtInv rt
                                  (lkOptInsExt (lkOptInsExt (lkOptInsExt H0 nextA oNextA)
                                    baseL oBase) accL oAcc) LkPersistMap.empty ext ⋆ F) m2 := by
                                rwa [← lkOptInsExt_rot3 hABne hAneNA hBneNA]
                              refine lkDec_twoZoneExt_local_wp hDec hExtFr hlocA (fun h1 =>
                                  (lkOptInsExt_ne_none (hABne h1)).mpr
                                    ((lkOptInsExt_ne_none (hAneNA h1)).mpr (hfreshA h1)))
                                hm2c fun _ m3 hm3 => ?_
                              sym => fsteps; ftactic =>
                                exact ⟨accV * baseV, oNextA, hpowMul,
                                  lkLocalOptExt_mono hlocNA (fun h1 h4 =>
                                    (lkOptInsExt_ne_none fun h2 => Ne.symm (hAneNA h2 h1)).mp
                                      ((lkOptInsExt_ne_none fun h2 =>
                                        Ne.symm (hBneNA h2 h1)).mp h4)),
                                  lkLocalOptExt_mono hlocB (fun h1 h4 =>
                                    (lkOptInsExt_ne_none (hBneNA h1)).mpr
                                      ((lkOptInsExt_ne_none fun h2 =>
                                        Ne.symm (hABne h2 h1)).mp h4)), hm3⟩
                  · have hugt : (0#64 : BitVec 64).ult eL = false := by
                      unfold BitVec.ult; simp [hePos]
                    have hpowEnd : accV = aVal ^ bVal := by
                      simpa [show eL.toNat = 0 by omega] using hpowEq
                    sym => fsteps_nogrp; ftactic =>
                      refine lkDec_twoZoneExt_local_wp hDec hExtFr hlocB hfreshB hmL
                        fun _ m2 hm2 => by
                          dsimp only [wp]; exact hPostAcc accL oAcc m2 (hpowEnd ▸ hlocA) hm2
              · have haDen0 := haDen
                rcases haDen with ⟨haLe, rfl⟩ | ⟨haGt, eA, _, _, _, _, _, hHa, _⟩
                · have haOdd : (lkBox (BitVec.ofNat 64 aVal) &&& 1#64) ≠ 0#64 :=
                    bne_iff_ne.mp (isTaggedScalar_lkBox _)
                  sym => fsteps; ftactic => exact ⟨none, by unfold LkLocalOptExt; simp [haLe], hm⟩
                · have haEv := (isTaggedScalar_false_iff_and1_eq a).mp (hSc0 a eA hHa)
                  sym => fsteps_nogrp; ftactic =>
                    refine lkAllocMpzLimbs_twoZoneExt_wp hAlloc haGt haDen0 hm
                      fun base0 m1 hres => ?_
                    rcases hres with ⟨rfl, hm1⟩ | ⟨oBase0, hbNe, hlocB, hm1⟩
                    · sym => fsteps_nogrp; ftactic => exact hOom m1 hm1
                    · sym => fsteps; ftactic => exact ⟨oBase0, hlocB, hm1⟩
        · have hbEv := (isTaggedScalar_false_iff_and1_eq b).mp (hSc0 b eB hHb)
          sym => fsteps; ftactic => exact hOom m hm

end

/-! ## 3. Private Shift Helpers & View-Preserving `lk_nat_shl` / `lk_nat_shr` WPs -/

private theorem lkNatView_scalar_props_mp {o : BitVec 64} {n : Nat} (hwf : lkNatViewWf o n none) :
    n ≤ lkMaxSmallNat ∧ o = lkBox (BitVec.ofNat 64 n) ∧ isTaggedScalar o = true ∧
    (lkUnbox o).toNat = n := by
  obtain ⟨hle, rfl⟩ := hwf
  have hbv : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
  exact ⟨hle, rfl, isTaggedScalar_lkBox _,
    by rw [lkBox_unbox_small _ (by rw [hbv]; exact hle), hbv]⟩

private theorem and_one_eq_one_of_scalar_mp {o : BitVec 64} (h : isTaggedScalar o = true) :
    (o &&& 1#64) = 1#64 := by
  unfold isTaggedScalar at h; apply BitVec.eq_of_toNat_eq
  have h1 : (o &&& 1#64).toNat ≠ 0 := fun hz => by
    have : (o &&& 1#64) = 0#64 := BitVec.eq_of_toNat_eq hz; simp [this] at h
  have h2 : (o &&& 1#64).toNat = o.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have h3 : (1#64 : BitVec 64).toNat = 1 := rfl; omega

private theorem bv64_div64_toNat_mp (x : BitVec 64) :
    (x >>> (6 : BitVec 64)).toNat = x.toNat / 64 := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, show (6 : BitVec 64).toNat = 6 from rfl,
    Nat.shiftRight_eq_div_pow]

private theorem bv64_mod64_toNat_mp (x : BitVec 64) : (x &&& 63#64).toNat = x.toNat % 64 := by
  rw [BitVec.toNat_and, show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem list_replicate_set_two_mp {xs : List (BitVec 64)} {w : Nat}
    (lo hi : BitVec 64) (hlen : xs.length = w + 2) :
    ((List.replicate w 0#64 ++ xs.drop w).set w lo).set (w + 1) hi =
      List.replicate w 0#64 ++ [lo, hi] := by
  have hd : (xs.drop w).length = 2 := by rw [List.length_drop, hlen]; omega
  rcases hdrop : xs.drop w with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> rw [hdrop] at hd <;> simp at hd
  clear hdrop hd hlen
  induction w with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, List.set_cons_succ, ih]

private theorem limbsVal_shl_u64_mp (ua : BitVec 64) (ws bs : Nat) (hbs : bs < 64) :
    let lo : BitVec 64 := ua <<< bs
    let hi : BitVec 64 := if bs = 0 then 0#64 else ua >>> (64 - bs)
    limbsVal (List.replicate ws 0#64 ++ [lo, hi]) = ua.toNat <<< (64 * ws + bs) := by
  intro lo hi
  rw [limbsVal_append, limbsVal_replicate_zero, Nat.zero_add, List.length_replicate,
    limbsVal_cons, limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
  have hpair : lo.toNat + 2 ^ 64 * hi.toNat = ua.toNat * 2 ^ bs := by
    by_cases hbs0 : bs = 0
    · subst hbs0; simp [lo, hi]
    · have hlo : lo.toNat = (ua.toNat * 2 ^ bs) % 2 ^ 64 := by
        dsimp only [lo]; rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hhi : hi.toNat = ua.toNat / 2 ^ (64 - bs) := by
        dsimp only [hi]; simp only [hbs0, ↓reduceIte, BitVec.toNat_ushiftRight,
          Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ 64 = 2 ^ (64 - bs) * 2 ^ bs := by
        rw [← Nat.pow_add, show 64 - bs + bs = 64 by omega]
      have hdiv : (ua.toNat * 2 ^ bs) / 2 ^ 64 = ua.toNat / 2 ^ (64 - bs) := by
        rw [hpow, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos bs)]
      rw [hlo, hhi, ← hdiv, Nat.add_comm]; exact Nat.div_add_mod (ua.toNat * 2 ^ bs) (2 ^ 64)
  rw [hpair, Nat.shiftLeft_eq, Nat.pow_add, ← Nat.mul_assoc,
    Nat.mul_comm (2 ^ (64 * ws)) ua.toNat, Nat.mul_assoc]

private theorem shl_gt_small_of_ge63_mp {a b : Nat} (ha : 0 < a) (hb : 63 ≤ b) :
    lkMaxSmallNat < a <<< b := by
  rw [Nat.shiftLeft_eq]
  have h1 : 2 ^ 63 ≤ 2 ^ b := Nat.pow_le_pow_right Nat.two_pos hb
  have h2 : 2 ^ b ≤ a * 2 ^ b := Nat.le_mul_of_pos_left _ ha
  unfold lkMaxSmallNat; omega

private theorem shl_gt_small_of_a_gt_mp {a b : Nat} (ha : lkMaxSmallNat < a) :
    lkMaxSmallNat < a <<< b := by
  rw [Nat.shiftLeft_eq]
  exact Nat.lt_of_lt_of_le ha (Nat.le_mul_of_pos_right a (Nat.two_pow_pos b))

private theorem log2_mono_mp {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha0 : a = 0
  · subst ha0; exact Nat.zero_le _
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le ha0) h)

private theorem limbLenNat_mono_mp {a b : Nat} (h : a ≤ b) : limbLenNat a ≤ limbLenNat b := by
  unfold limbLenNat; by_cases ha0 : a = 0
  · simp [ha0]
  · have hb0 : b ≠ 0 := by omega
    simp only [ha0, hb0, ↓reduceIte]; have := log2_mono_mp h; omega

private theorem limbLenNat_of_liveNat_le_mp {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (hmpz : LkHeapMpzBoundLe H) (hn : LiveNatIn H p n) : limbLenNat n ≤ lkMaxMpzLimbs := by
  rcases hn with (⟨hle, _⟩ | ⟨_, e, ma, ms, md, ls, lc, ho, _, hpay, _, _, hpos, htop, hval⟩) |
      ⟨_, _, _, _, hp, _⟩
  · have h1 : limbLenNat n ≤ 1 := by
      unfold limbLenNat; by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        have hlt : n.log2 < 64 := (Nat.log2_lt hn0).mpr (by unfold lkMaxSmallNat at hle; omega)
        omega
    unfold lkMaxMpzLimbs; omega
  · have hlen := limbLenNat_eq_of_nonzero_last hpos htop
    rw [hval] at hlen; rw [← hlen]; exact hmpz p e ma ms md ls lc ho hpay
  · cases hp

private theorem limbLenNat_of_liveNat_mp {H : LkHeapMap} {p : BitVec 64} {n : Nat}
    (hmpz : LkHeapMpzBoundWf H) (hn : LiveNatIn H p n) : limbLenNat n < lkMaxMpzLimbs := by
  rcases hn with (⟨hle, _⟩ | ⟨_, e, ma, ms, md, ls, lc, ho, _, hpay, _, _, hpos, htop, hval⟩) |
      ⟨_, _, _, _, hp, _⟩
  · have h1 : limbLenNat n ≤ 1 := by
      unfold limbLenNat; by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        have hlt : n.log2 < 64 := (Nat.log2_lt hn0).mpr (by unfold lkMaxSmallNat at hle; omega)
        omega
    unfold lkMaxMpzLimbs; omega
  · have hlen := limbLenNat_eq_of_nonzero_last hpos htop
    rw [hval] at hlen; rw [← hlen]; exact hmpz p e ma ms md ls lc ho hpay
  · cases hp

private theorem lkNatPairView_mpz_scalar_disj_mp {a b : BitVec 64} {msA : BitVec 32}
    {mdA : BitVec 64} {lsA : List (BitVec 64)} {G : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ G) m) :
    (lkNatViewMem a (some (msA, mdA, lsA)) ⋆ G) m := by
  rcases sep_or_l_mp hm with hAl | hDj
  · rw [sep_pure_l, sep_pure_l] at hAl; cases hAl.2.1
  · dsimp only [lkNatViewMem] at hDj ⊢; rw [sep_emp] at hDj; exact hDj

public section

/-- View-preserving specification for `lk_nat_shl(rt, pool, a, b)` ALSO exporting
`p ≠ 0#64 → limbLenNat (aVal <<< bVal) ≤ lkMaxMpzLimbs`! -/
@[expose] def lkNatShlViewSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
      (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      lkNatViewBoundLe a aVal va ∧ lkNatViewBoundLe b bVal vb ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R) m ∧
      ∀ p m',
        LkNatOut rt regs live rm (aVal <<< bVal) p (lkNatPairViewMem a b va vb ⋆ R) m' →
        (p ≠ 0#64 → limbLenNat (aVal <<< bVal) ≤ lkMaxMpzLimbs) →
        Q (p, ()) m'

/-- View-preserving specification for `lk_nat_shr(rt, pool, a, b)` over `lkNatViewBoundLe`. -/
@[expose] def lkNatShrViewSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal bVal : Nat)
      (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (R : Mem 64 → Prop),
      lkNatViewBoundLe a aVal va ∧ lkNatViewBoundLe b bVal vb ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R) m ∧
      ∀ p m',
        LkNatOutOom rt regs live rm (aVal >>> bVal) p (lkNatPairViewMem a b va vb ⋆ R) m' →
        Q (p, ()) m'

theorem lkNatShlViewSpec_xfree : lkNatShlViewSpec.XFree := by xfree
theorem lkNatShrViewSpec_xfree : lkNatShrViewSpec.XFree := by xfree

theorem lk_nat_shl_view_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hZero : Γ.Has "bn_zero" bnZeroSpec)
    (hShl : Γ.Has "bn_shl" bnShlSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkNatShlViewSpec xs m Q X → Func.wp Γ lk_nat_shl.body xs m Q X := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, va, vb, R, hwfA, hwfB, hm, hQ0⟩
  have hQ : ∀ p m',
      (LkNatOut rt regs live rm (aVal <<< bVal) p (lkNatPairViewMem a b va vb ⋆ R) m' ∧
       (p ≠ 0#64 → limbLenNat (aVal <<< bVal) ≤ lkMaxMpzLimbs)) → Q (p, ()) m' :=
    fun p m' ⟨h1, h2⟩ => hQ0 p m' h1 h2
  clear hQ0
  dsimp only [Func.wp, lk_nat_shl, lk_nat_shl_body]
  by_cases ha0 : aVal = 0
  · subst ha0
    have ha1 : a = 1#64 := by
      cases va with
      | none => rw [hwfA.1.2]; decide
      | some _ => have := hwfA.1.1; omega
    sym => fsteps; ftactic =>
      refine ⟨?_, fun _ => by simp [limbLenNat]⟩
      unfold LkNatOut; simp only [Nat.zero_shiftLeft,
        show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; decide, ↓reduceIte]
      exact ⟨by decide, regs, sameRegionsGeom_refl regs, by fperm hm⟩
  · have haPos : 0 < aVal := Nat.pos_of_ne_zero ha0
    have haNe1 : a ≠ 1#64 := fun h1 => ha0 (by
      cases va with
      | none =>
        have hu := (lkNatView_scalar_props_mp hwfA.1).2.2.2; rw [h1] at hu
        exact (by simpa [lkUnbox] using hu : 0 = aVal).symm
      | some _ => have hsc := hwfA.1.2.1; rw [h1] at hsc; cases hsc)
    cases vb with
    | some tB =>
      have hsb : (b &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq b).mp hwfB.1.2.1
      have hgtRes : lkMaxSmallNat < aVal <<< bVal :=
        shl_gt_small_of_ge63_mp haPos (by have := hwfB.1.1; unfold lkMaxSmallNat at this; omega)
      sym => fsteps; ftactic =>
        refine ⟨?_, fun h => absurd rfl h⟩
        unfold LkNatOut; simp only [show ¬ aVal <<< bVal ≤ lkMaxSmallNat by omega, ↓reduceIte]
        exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm hm⟩
    | none =>
      obtain ⟨hbLe, _, hbSc, hbU⟩ := lkNatView_scalar_props_mp hwfB.1
      have hsb : (b &&& 1#64) = 1#64 := and_one_eq_one_of_scalar_mp hbSc
      have hshToNat : (b >>> OfNat.ofNat 1).toNat = bVal := hbU
      by_cases hbU32 : bVal ≤ 0xFFFFFFFF
      · have hshNotGt : ¬ (0xFFFFFFFF : Nat) < (b >>> OfNat.ofNat 1).toNat := by omega
        let sh : BitVec 64 := b >>> OfNat.ofNat 1
        let ws : BitVec 64 := sh >>> OfNat.ofNat 6
        let bs : BitVec 64 := sh &&& 63#64
        have hshEq : sh.toNat = bVal := hshToNat
        have hwsToNat : ws.toNat = bVal / 64 := by
          dsimp only [ws]; rw [BitVec.toNat_ushiftRight, hshEq, Nat.shiftRight_eq_div_pow]
        have hbsToNat : bs.toNat = bVal % 64 := by
          dsimp only [bs, sh]; rw [bv64_mod64_toNat_mp, hshToNat]
        have hbsLt64 : bs.toNat < 64 := by omega
        have hdivMod : 64 * ws.toNat + bs.toNat = bVal := by omega
        cases va with
        | none =>
          obtain ⟨haLe, _, haSc, haU⟩ := lkNatView_scalar_props_mp hwfA.1
          have hsa : (a &&& 1#64) = 1#64 := and_one_eq_one_of_scalar_mp haSc
          have huaToNat : (a >>> OfNat.ofNat 1).toNat = aVal := haU
          let ua : BitVec 64 := a >>> OfNat.ofNat 1
          have hlimLeMax : limbLenNat (aVal <<< bVal) ≤ lkMaxMpzLimbs := by
            have h1 : aVal <<< bVal < 2 ^ (64 * (ws.toNat + 2)) := by
              rw [Nat.shiftLeft_eq]
              have haLt : aVal < 2 ^ 64 := by unfold lkMaxSmallNat at haLe; omega
              have hmul : aVal * 2 ^ bVal < 2 ^ 64 * 2 ^ bVal :=
                Nat.mul_lt_mul_of_pos_right haLt (Nat.two_pow_pos bVal)
              rw [← Nat.pow_add] at hmul
              exact Nat.lt_of_lt_of_le hmul (Nat.pow_le_pow_right Nat.two_pos (by omega))
            unfold limbLenNat; by_cases hz : aVal <<< bVal = 0
            · simp [hz]
            · simp only [hz, ↓reduceIte]
              have hlog := (Nat.log2_lt hz).mpr h1
              unfold lkMaxMpzLimbs; omega
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (fun _ mJ => mJ = m ∧ lkMaxSmallNat < aVal <<< bVal)
              (fun _ _ mJ ⟨hmJ, hgtSmall⟩ => ?_) (fun J hJ => ?_)
            · subst mJ
              have hwsNotGt : ¬ (0x0FFFFFFD : Nat) < ws.toNat := by omega
              have hcapToNat : (ws + 2#64).toNat = ws.toNat + 2 := by
                rw [BitVec.toNat_add, hwsToNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hshl3 : ((ws + 2#64) <<< (3 : BitVec 64)).toNat = (ws.toNat + 2) * 8 := by
                rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hcapToNat,
                  show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
                  show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
              sym => fsteps; ftactic =>
                refine wp_call_spec_mp hMalloc ?_; dsimp only [vals, Arg.val]
                refine ⟨regs, live, lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b none none ⋆ R,
                  by fperm hm, ?_⟩
                rintro lp0 m1 (⟨rfl, _, hm1⟩ |
                  ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
                · sym => fsteps; ftactic =>
                    refine ⟨?_, fun h => absurd rfl h⟩
                    unfold LkNatOut; simp only [show ¬ aVal <<< bVal ≤ lkMaxSmallNat by omega,
                      ↓reduceIte]
                    exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm hm1⟩
                · change ((ws + 2#64) <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
                  rw [hshl3] at hlcapGe; have hlcapLe : lcap ≤ 2 ^ 64 := by omega
                  obtain ⟨dstXs, hdstLen, hm1a⟩ :=
                    region_split_array64 (p := lp0) (n := ws.toNat + 2) (cap := lcap)
                      (R := MultiHeapInv rt regs1 (AllocMap.insert live lp0 lcap) ⋆
                        lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b none none ⋆ R) (m := m1)
                      hlcapGe hlcapLe (by fperm hm1)
                  clear hm1
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_spec_mp hZero ?_; dsimp only [vals, Arg.val]
                    refine ⟨dstXs,
                      region (lp0 + BitVec.ofNat 64 ((ws.toNat + 2) * 8))
                        (lcap - (ws.toNat + 2) * 8) ⋆
                      MultiHeapInv rt regs1 (AllocMap.insert live lp0 lcap) ⋆
                      lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b none none ⋆ R,
                      by change ws.toNat ≤ dstXs.length; omega, by fperm hm1a, ?_⟩
                    intro m2 hm2
                    let dstXs1 := List.replicate ws.toNat 0#64 ++ dstXs.drop ws.toNat
                    have hdst1Len : dstXs1.length = ws.toNat + 2 := by
                      dsimp [dstXs1]; simp [hdstLen]
                    have hwsIdx : (ws * 8#64).toNat / 8 = ws.toNat := by
                      rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                        Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                    have hwsLt1 : (ws * 8#64).toNat / 8 < dstXs1.length := by omega
                    sym => fsteps_nogrp; ftactic =>
                      rename_i m3 pk3 hpk3 hpk3Len hm3
                      let hiRef : BitVec 64 :=
                        if bs.toNat = 0 then 0#64 else ua >>> (64 - bs.toNat)
                      refine wp_join_group (fun (p : Tup Val [i64]) mJ => p.1 = hiRef ∧ mJ = m3)
                        (fun _ ⟨hiBv, ⟨⟩⟩ mJ ⟨hhiEq, hmJ⟩ => ?_) (fun J2 hJ2 => ?_)
                      · dsimp only at hhiEq; subst hhiEq; subst mJ
                        have hws1ToNat : (ws + 1#64).toNat = ws.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        have hws1Idx : ((ws + 1#64) * 8#64).toNat / 8 = ws.toNat + 1 := by
                          rw [BitVec.toNat_mul, hws1ToNat,
                            show (8#64 : BitVec 64).toNat = 8 from rfl,
                            Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                        have hws1Lt : ((ws + 1#64) * 8#64).toNat / 8 < pk3.length := by
                          rw [hpk3Len, hdst1Len]; omega
                        sym => fsteps; ftactic =>
                          rename_i m4 pk4 hpk4 hpk4Len hm4
                          have hpk4Eq : pk4 = List.replicate ws.toNat 0#64 ++
                              [ua <<< bs.toNat, hiRef] := by
                            have hbsMod : bs.toNat % 64 = bs.toNat := Nat.mod_eq_of_lt hbsLt64
                            have hbDiv : b.toNat / 2 / 64 = ws.toNat := by
                              rw [hwsToNat, ← hshToNat]
                              change b.toNat / 2 / 64 = (b >>> (1 : BitVec 64)).toNat / 64
                              rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
                                show ((1 : BitVec 64)).toNat = 1 from rfl,
                                Nat.shiftRight_eq_div_pow, Nat.pow_one]
                            rw [hpk4, hpk3, hbDiv]
                            change ((List.replicate ws.toNat 0#64 ++ dstXs.drop ws.toNat).set
                              ws.toNat (ua <<< (bs.toNat % 64))).set (ws.toNat + 1) hiRef = _
                            rw [hbsMod]
                            exact list_replicate_set_two_mp (ua <<< bs.toNat) hiRef hdstLen
                          have hpk4Val : limbsVal pk4 = aVal <<< bVal := by
                            rw [hpk4Eq, ← huaToNat, ← hdivMod]
                            exact limbsVal_shl_u64_mp ua ws.toNat bs.toNat hbsLt64
                          have hlen4 : pk4.length = ws.toNat + 2 :=
                            hpk4Len.trans (hpk3Len.trans hdst1Len)
                          refine wp_call_spec_mp hFinish ?_; dsimp only [vals, Arg.val]
                          refine ⟨regs, regs1, live, rm, pk4, lcap, aVal <<< bVal,
                            lkNatPairViewMem a b none none ⋆ R, hgeom1, hlpNe, hlpMod, hlpNone,
                            by rw [hlen4]; exact hcapToNat,
                            by rw [hlen4]; unfold lkMaxMpzLimbs; omega,
                            by rw [hlen4]; exact hlcapGe, hlcapLe, hpk4Val,
                            by rw [hlen4]; fperm hm4,
                            fun p m' hout => by
                              dsimp only [wp]; exact hQ p m' ⟨hout, fun _ => hlimLeMax⟩⟩
                      · sym =>
                          fsteps
                          · ftactic =>
                              have hbs0 : bs.toNat = 0 := by
                                have h0 : bs = 0#64 := by assumption
                                rw [h0]; rfl
                              exact ⟨by simp [hiRef, hbs0], rfl⟩
                          · ftactic =>
                              have hbsNe : bs.toNat ≠ 0 := fun hz => by
                                have hne : bs ≠ 0#64 := by assumption
                                exact hne (BitVec.eq_of_toNat_eq hz)
                              have hsub64 : (64#64 - bs).toNat % 64 = 64 - bs.toNat := by
                                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                                      (by change bs.toNat ≤ 64; omega)),
                                  show (64#64 : BitVec 64).toNat = 64 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              refine ⟨?_, rfl⟩
                              dsimp only [hiRef]; simp only [hbsNe, ↓reduceIte]
                              change ua >>> ((64#64 - bs).toNat % 64) = ua >>> (64 - bs.toNat)
                              rw [hsub64]
            · sym =>
                fsteps
                · ftactic =>
                    have hlt63 : bVal < 63 := by
                      have h1 : sh.toNat < 63 := by dsimp [sh]; c0_grind
                      omega
                    have hdivEq : (0x7FFFFFFFFFFFFFFF#64 >>> (sh.toNat % 64)).toNat =
                        lkMaxSmallNat / 2 ^ bVal := by
                      rw [Nat.mod_eq_of_lt (by omega : sh.toNat < 64), BitVec.toNat_ushiftRight,
                        hshToNat, Nat.shiftRight_eq_div_pow]; rfl
                    have huaLeDiv : aVal ≤ lkMaxSmallNat / 2 ^ bVal := by
                      have h1 : ua.toNat ≤ (0x7FFFFFFFFFFFFFFF#64 >>> (sh.toNat % 64)).toNat := by
                        dsimp [ua, sh]; c0_grind
                      rw [huaToNat, hdivEq] at h1; exact h1
                    have hshlLe : aVal <<< bVal ≤ lkMaxSmallNat := by
                      rw [Nat.shiftLeft_eq]
                      exact Nat.le_trans (Nat.mul_le_mul_right _ huaLeDiv)
                        (Nat.div_mul_le_self _ _)
                    have hbvEq : ua <<< (sh.toNat % 64) = BitVec.ofNat 64 (aVal <<< bVal) := by
                      apply BitVec.eq_of_toNat_eq
                      rw [Nat.mod_eq_of_lt (by omega : sh.toNat < 64), BitVec.toNat_shiftLeft,
                        huaToNat, hshToNat, BitVec.toNat_ofNat]
                    refine ⟨?_, fun _ => hlimLeMax⟩
                    unfold LkNatOut; simp only [hshlLe, ↓reduceIte]
                    refine ⟨by change ((ua <<< (sh.toNat % 64)) <<< (1 : BitVec 64)) ||| 1#64 = _
                               rw [hbvEq]; rfl,
                      regs, sameRegionsGeom_refl regs, by fperm hm⟩
                · ftactic =>
                    have hlt63 : bVal < 63 := by
                      have h1 : sh.toNat < 63 := by dsimp [sh]; c0_grind
                      omega
                    have hdivEq : (0x7FFFFFFFFFFFFFFF#64 >>> (sh.toNat % 64)).toNat =
                        lkMaxSmallNat / 2 ^ bVal := by
                      rw [Nat.mod_eq_of_lt (by omega : sh.toNat < 64), BitVec.toNat_ushiftRight,
                        hshToNat, Nat.shiftRight_eq_div_pow]; rfl
                    have huaGtDiv : lkMaxSmallNat / 2 ^ bVal < aVal := by
                      have h1 : (0x7FFFFFFFFFFFFFFF#64 >>> (sh.toNat % 64)).toNat < ua.toNat := by
                        dsimp [ua, sh]; c0_grind
                      rw [huaToNat, hdivEq] at h1; exact h1
                    have hgtSmall : lkMaxSmallNat < aVal <<< bVal := by
                      rw [Nat.shiftLeft_eq]
                      have hdm := Nat.div_add_mod lkMaxSmallNat (2 ^ bVal)
                      have hml := Nat.mod_lt lkMaxSmallNat (Nat.two_pow_pos bVal)
                      have hmul : (lkMaxSmallNat / 2 ^ bVal + 1) * 2 ^ bVal ≤ aVal * 2 ^ bVal :=
                        Nat.mul_le_mul_right _ huaGtDiv
                      rw [Nat.add_mul, Nat.one_mul,
                        Nat.mul_comm (lkMaxSmallNat / 2 ^ bVal)] at hmul; omega
                    exact ⟨rfl, hgtSmall⟩
                · ftactic =>
                    have hge63 : 63 ≤ bVal := by
                      have h1 : 63 ≤ sh.toNat := by dsimp [sh]; c0_grind
                      omega
                    exact ⟨rfl, shl_gt_small_of_ge63_mp haPos hge63⟩
        | some tA =>
          rcases tA with ⟨msA, mdA, lsA⟩
          obtain ⟨⟨hgtA, haSc, _, hszA, hposA, _, hvalA⟩, hlenMaxA⟩ := hwfA
          have hgtRes : lkMaxSmallNat < aVal <<< bVal := shl_gt_small_of_a_gt_mp hgtA
          have hsa : (a &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq a).mp haSc
          have hna64 : (msA.setWidth 64).toNat = lsA.length := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA]
          have hnaNe0 : msA.setWidth 64 ≠ 0#64 := fun hz => by
            have := congrArg BitVec.toNat hz; rw [hna64] at this
            change lsA.length = 0 at this; omega
          have hwsNotGt : ¬ (0x0FFFFFFF : Nat) < ws.toNat := by omega
          have hnaNotGt : ¬ (0x0FFFFFFF : Nat) < (msA.setWidth 64).toNat := by
            rw [hna64]; unfold lkMaxMpzLimbs at hlenMaxA; omega
          have hcapToNat : (ws + msA.setWidth 64 + 1#64).toNat = ws.toNat + lsA.length + 1 := by
            rw [BitVec.toNat_add, BitVec.toNat_add, hna64,
              show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega),
              Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
          have hmA := lkNatPairView_mpz_scalar_disj_mp (by fperm hm :
            (lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ _) m)
          have closePair : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
              (cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ G) m' →
              (lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ G) m' := fun {G m'} hm' =>
            sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)))
              (P' := lkNatPairViewMem a b (some (msA, mdA, lsA)) none)
              (fun _ h => Or.inr (by dsimp only [lkNatViewMem]; rw [sep_emp]; exact h))
              (by dsimp only [lkNatViewMem]; fperm hm')
          dsimp only [lkNatViewMem] at hmA
          sym =>
            fsteps
            · ftactic =>
                refine ⟨?_, fun h => absurd rfl h⟩
                unfold LkNatOut
                simp only [show ¬ aVal <<< bVal ≤ lkMaxSmallNat by omega, ↓reduceIte]
                exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm hm⟩
            · ftactic =>
                have hcapMax : ws.toNat + lsA.length + 1 ≤ lkMaxMpzLimbs := by
                  have h1 : (ws + msA.setWidth 64 + 1#64).toNat ≤ 0x0FFFFFFF := by
                    dsimp [ws, sh]; c0_grind
                  rw [hcapToNat] at h1; exact h1
                have hshl3 : ((ws + msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat =
                    (ws.toNat + lsA.length + 1) * 8 := by
                  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hcapToNat,
                    show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
                    show (2 : Nat) ^ 3 = 8 from rfl,
                    Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hcapMax; omega)]
                refine wp_call_spec_mp hMalloc ?_; dsimp only [vals, Arg.val]
                refine ⟨regs, live, lkRtMetaMem rt rm ⋆ cell (t := i32) (a + 12#64) msA ⋆
                  cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ R, by fperm hmA, ?_⟩
                rintro lp m1 (⟨rfl, _, hm1⟩ |
                  ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
                · sym => fsteps; ftactic =>
                    refine ⟨?_, fun h => absurd rfl h⟩
                    unfold LkNatOut; simp only [show ¬ aVal <<< bVal ≤ lkMaxSmallNat by omega,
                      ↓reduceIte]
                    have h1 := closePair (m' := m1)
                      (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) (by fperm hm1)
                    exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm h1⟩
                · change ((ws + msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat ≤ lcap
                    at hlcapGe
                  rw [hshl3] at hlcapGe; have hlcapLe : lcap ≤ 2 ^ 64 := by omega
                  obtain ⟨Rest, hRestEq⟩ : ∃ Rest : Mem 64 → Prop, Rest =
                      (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
                       cell (t := i32) (a + 12#64) msA ⋆ R) := ⟨_, rfl⟩
                  have hm1r : (region lp lcap ⋆
                      (cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest)) m1 := by
                    rw [hRestEq]; fperm hm1
                  clear hm1 hmA
                  obtain ⟨dstXs, hdstLen, hm1a⟩ :=
                    region_split_array64 (p := lp) (n := ws.toNat + lsA.length + 1) (cap := lcap)
                      (R := cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest) hlcapGe hlcapLe hm1r
                  clear hm1r
                  sym => fsteps; ftactic =>
                    refine wp_call_spec_mp hShl ?_; dsimp only [vals, Arg.val]
                    refine ⟨lsA, dstXs,
                      region (lp + BitVec.ofNat 64 ((ws.toNat + lsA.length + 1) * 8))
                        (lcap - (ws.toNat + lsA.length + 1) * 8) ⋆
                      cell64 (a + 16#64) mdA ⋆ Rest,
                      by rw [hna64]; exact Nat.le_refl _, hbsLt64,
                      Or.inr (by rw [hna64, hdstLen]; exact Nat.le_refl _),
                      by change ws.toNat + (msA.setWidth 64).toNat + 1 < 2 ^ 64
                         rw [hna64]; unfold lkMaxMpzLimbs at hcapMax; omega,
                      by fperm hm1a, ?_⟩
                    intro outXs' m2 houtLen' htnLe hvalOut hm2
                    have hresEq : limbsVal (lsA.take (msA.setWidth 64).toNat) <<<
                        (64 * (b >>> OfNat.ofNat 1 >>> OfNat.ofNat 6).toNat +
                          (b >>> OfNat.ofNat 1 &&& 63).toNat) = aVal <<< bVal := by
                      change limbsVal (lsA.take (msA.setWidth 64).toNat) <<<
                        (64 * ws.toNat + bs.toNat) = aVal <<< bVal
                      rw [hna64, List.take_length, hvalA, hdivMod]
                    rw [hresEq] at htnLe hvalOut ⊢
                    let tn := limbLenNat (aVal <<< bVal)
                    have houtN : outXs'.length = ws.toNat + lsA.length + 1 := houtLen'.trans hdstLen
                    have htnLeCap : tn ≤ ws.toNat + lsA.length + 1 := by
                      rw [hdstLen] at htnLe; exact htnLe
                    have htnLeMax : tn ≤ lkMaxMpzLimbs := Nat.le_trans htnLeCap hcapMax
                    have htnLt64 : tn < 2 ^ 64 := by unfold lkMaxMpzLimbs at hcapMax; omega
                    have hm2Shr := array64_shrink_prefix (p := lp) (xs := outXs') (k := tn)
                      (cap := lcap) (R := array64 mdA lsA ⋆ cell64 (a + 16#64) mdA ⋆ Rest) (m := m2)
                      (by omega) (by rw [houtN]; exact hlcapGe) hlcapLe (by rw [houtN]; fperm hm2)
                    rw [hRestEq] at hm2Shr
                    have htkLen : (outXs'.take tn).length = tn := List.length_take_of_le (by omega)
                    have hm2Closed : (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                        lkRtMetaMem rt rm ⋆ array64 lp (outXs'.take tn) ⋆
                        region (lp + BitVec.ofNat 64 ((outXs'.take tn).length * 8))
                          (lcap - (outXs'.take tn).length * 8) ⋆
                        (lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ R)) m2 := by
                      have h1 := closePair (m' := m2)
                        (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                          lkRtMetaMem rt rm ⋆ array64 lp (outXs'.take tn) ⋆
                          region (lp + BitVec.ofNat 64 (tn * 8)) (lcap - tn * 8) ⋆ R)
                        (by fperm hm2Shr)
                      rw [htkLen]; fperm h1
                    refine wp_call_spec_mp hFinish ?_; dsimp only [vals, Arg.val]
                    refine ⟨regs, regs1, live, rm, outXs'.take tn, lcap, aVal <<< bVal,
                      lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ R, hgeom1, hlpNe, hlpMod,
                      hlpNone, by rw [htkLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64],
                      by rw [htkLen]; exact htnLeMax, by rw [htkLen]; omega, hlcapLe, hvalOut,
                      hm2Closed, fun p m' hout => by
                        dsimp only [wp]; exact hQ p m' ⟨hout, fun _ => htnLeMax⟩⟩
      · have hgtSh : (0xFFFFFFFF : Nat) < (b >>> OfNat.ofNat 1).toNat := by omega
        have hgtRes : lkMaxSmallNat < aVal <<< bVal := shl_gt_small_of_ge63_mp haPos (by omega)
        sym => fsteps; ftactic =>
          refine ⟨?_, fun h => absurd rfl h⟩
          unfold LkNatOut; simp only [show ¬ aVal <<< bVal ≤ lkMaxSmallNat by omega, ↓reduceIte]
          exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm hm⟩

theorem lk_nat_shr_view_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hShr : Γ.Has "bn_shr" bnShrSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkNatShrViewSpec xs m Q X → Func.wp Γ lk_nat_shr.body xs m Q X := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, va, vb, R, hwfA, hwfB, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_shr, lk_nat_shr_body]
  by_cases ha0 : aVal = 0
  · subst ha0
    have ha1 : a = 1#64 := by
      cases va with | none => rw [hwfA.1.2]; decide | some _ => have := hwfA.1.1; omega
    sym => fsteps; ftactic =>
      refine Or.inr ?_; unfold LkNatOut; simp only [Nat.zero_shiftRight,
        show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; decide, ↓reduceIte]
      exact ⟨by decide, regs, sameRegionsGeom_refl regs, by fperm hm⟩
  · have haPos : 0 < aVal := Nat.pos_of_ne_zero ha0
    have haNe1 : a ≠ 1#64 := fun h1 => ha0 (by
      cases va with
      | none =>
        have hu := (lkNatView_scalar_props_mp hwfA.1).2.2.2; rw [h1] at hu
        exact (by simpa [lkUnbox] using hu : 0 = aVal).symm
      | some _ => have hsc := hwfA.1.2.1; rw [h1] at hsc; cases hsc)
    cases vb with
    | some tB =>
      have hsb : (b &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq b).mp hwfB.1.2.1
      have hltPow : aVal < 2 ^ bVal := by
        cases va with
        | none =>
          have haLe := hwfA.1.1; have hbGt := hwfB.1.1
          have h1 : aVal < 2 ^ 63 := by unfold lkMaxSmallNat at haLe; omega
          exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right Nat.two_pos
            (by unfold lkMaxSmallNat at hbGt; omega))
        | some tA =>
          rcases tA with ⟨msA, mdA, lsA⟩
          have h1 : aVal < 2 ^ (64 * lsA.length) := hwfA.1.2.2.2.2.2.2 ▸ limbsVal_lt_pow lsA
          have hlenA : lsA.length ≤ lkMaxMpzLimbs := hwfA.2
          have hbGt := hwfB.1.1
          exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right Nat.two_pos
            (by unfold lkMaxMpzLimbs at hlenA; unfold lkMaxSmallNat at hbGt; omega))
      have hshr0 : aVal >>> bVal = 0 := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hltPow
      sym => fsteps; ftactic =>
        refine Or.inr ?_; unfold LkNatOut; rw [hshr0]
        simp only [show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; decide, ↓reduceIte]
        exact ⟨by decide, regs, sameRegionsGeom_refl regs, by fperm hm⟩
    | none =>
      obtain ⟨hbLe, _, hbSc, hbU⟩ := lkNatView_scalar_props_mp hwfB.1
      have hsb : (b &&& 1#64) = 1#64 := and_one_eq_one_of_scalar_mp hbSc
      have hshToNat : (b >>> (1 : BitVec 64)).toNat = bVal := hbU
      cases va with
      | none =>
        obtain ⟨haLe, _, haSc, haU⟩ := lkNatView_scalar_props_mp hwfA.1
        have hsa : (a &&& 1#64) = 1#64 := and_one_eq_one_of_scalar_mp haSc
        have huaToNat : (a >>> (1 : BitVec 64)).toNat = aVal := haU
        sym =>
          fsteps
          · ftactic =>
              have hge64 : 64 ≤ bVal := by
                have h1 : 64 ≤ (b >>> (1 : BitVec 64)).toNat := by c0_grind
                omega
              have hltPow : aVal < 2 ^ bVal :=
                Nat.lt_of_lt_of_le (by unfold lkMaxSmallNat at haLe; omega : aVal < 2 ^ 63)
                  (Nat.pow_le_pow_right Nat.two_pos (by omega))
              have hshr0 : aVal >>> bVal = 0 := by
                rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hltPow
              refine Or.inr ?_; unfold LkNatOut; rw [hshr0]
              simp only [show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; decide, ↓reduceIte]
              exact ⟨by decide, regs, sameRegionsGeom_refl regs, by fperm hm⟩
          · ftactic =>
              have hlt64 : bVal < 64 := by
                have h1 : (b >>> (1 : BitVec 64)).toNat < 64 := by c0_grind
                omega
              have hshrLe : aVal >>> bVal ≤ lkMaxSmallNat :=
                Nat.le_trans (Nat.shiftRight_le aVal bVal) haLe
              have hbvEq : (a >>> (1 : BitVec 64)) >>> ((b >>> (1 : BitVec 64)).toNat % 64) =
                  BitVec.ofNat 64 (aVal >>> bVal) := by
                apply BitVec.eq_of_toNat_eq
                rw [Nat.mod_eq_of_lt (by omega : (b >>> (1 : BitVec 64)).toNat < 64),
                  BitVec.toNat_ushiftRight, huaToNat, hshToNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hshrLe; omega)]
              refine Or.inr ?_; unfold LkNatOut; simp only [hshrLe, ↓reduceIte]
              refine ⟨by change (((a >>> (1 : BitVec 64)) >>>
                           ((b >>> (1 : BitVec 64)).toNat % 64)) <<< (1 : BitVec 64)) ||| 1#64 = _
                         rw [hbvEq]; rfl,
                regs, sameRegionsGeom_refl regs, by fperm hm⟩
      | some tA =>
        rcases tA with ⟨msA, mdA, lsA⟩
        obtain ⟨⟨hgtA, haSc, _, hszA, _, _, hvalA⟩, hlenMaxA⟩ := hwfA
        have hsa : (a &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq a).mp haSc
        let sh : BitVec 64 := b >>> (1 : BitVec 64)
        let ws : BitVec 64 := sh >>> (6 : BitVec 64)
        let bs : BitVec 64 := sh &&& 63#64
        have hwsToNat : ws.toNat = bVal / 64 := by
          dsimp only [ws, sh]; rw [bv64_div64_toNat_mp, hshToNat]
        have hbsToNat : bs.toNat = bVal % 64 := by
          dsimp only [bs, sh]; rw [bv64_mod64_toNat_mp, hshToNat]
        have hbsLt64 : bs.toNat < 64 := by omega
        have hdivMod : 64 * ws.toNat + bs.toNat = bVal := by omega
        have hna64 : (msA.setWidth 64).toNat = lsA.length := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA]
        have hmA := lkNatPairView_mpz_scalar_disj_mp (by fperm hm :
          (lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ _) m)
        have closePair : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
            (cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ G) m' →
            (lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ G) m' := fun {G m'} hm' =>
          sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)))
            (P' := lkNatPairViewMem a b (some (msA, mdA, lsA)) none)
            (fun _ h => Or.inr (by dsimp only [lkNatViewMem]; rw [sep_emp]; exact h))
            (by dsimp only [lkNatViewMem]; fperm hm')
        dsimp only [lkNatViewMem] at hmA
        sym =>
          fsteps
          · ftactic =>
              have hwsGe : lsA.length ≤ ws.toNat := by
                have h1 : (msA.setWidth 64).toNat ≤ ws.toNat := by dsimp [ws, sh]; c0_grind
                rwa [hna64] at h1
              have hltPow : aVal < 2 ^ bVal := by
                have h1 : aVal < 2 ^ (64 * lsA.length) := hvalA ▸ limbsVal_lt_pow lsA
                exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right Nat.two_pos (by omega))
              have hshr0 : aVal >>> bVal = 0 := by
                rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hltPow
              refine Or.inr ?_; unfold LkNatOut; rw [hshr0]
              simp only [show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; decide, ↓reduceIte]
              exact ⟨by decide, regs, sameRegionsGeom_refl regs, by fperm hm⟩
          · ftactic =>
              exfalso
              have hwsLt : ws.toNat < lsA.length := by
                have h1 : ws.toNat < (msA.setWidth 64).toNat := by dsimp [ws, sh]; c0_grind
                rwa [hna64] at h1
              have hsub : (msA.setWidth 64 - ws).toNat = lsA.length - ws.toNat := by
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hna64]; omega)), hna64]
              have hgt : 0x0FFFFFFF < (msA.setWidth 64 - ws).toNat := by dsimp [ws, sh]; c0_grind
              rw [hsub] at hgt; unfold lkMaxMpzLimbs at hlenMaxA; omega
          · ftactic =>
              have hwsLt : ws.toNat < lsA.length := by
                have h1 : ws.toNat < (msA.setWidth 64).toNat := by dsimp [ws, sh]; c0_grind
                rwa [hna64] at h1
              let outN := lsA.length - ws.toNat
              have houtSub : (msA.setWidth 64 - ws).toNat = outN := by
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hna64]; omega)), hna64]
              have houtMax : outN ≤ lkMaxMpzLimbs := by unfold lkMaxMpzLimbs at hlenMaxA ⊢; omega
              have hshl3 : ((msA.setWidth 64 - ws) <<< (3 : BitVec 64)).toNat = outN * 8 := by
                rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, houtSub,
                  show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
                  show (2 : Nat) ^ 3 = 8 from rfl,
                  Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at houtMax; omega)]
              refine wp_call_spec_mp hMalloc ?_; dsimp only [vals, Arg.val]
              refine ⟨regs, live, lkRtMetaMem rt rm ⋆ cell (t := i32) (a + 12#64) msA ⋆
                cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ R, by fperm hmA, ?_⟩
              rintro lp m1 (⟨rfl, _, hm1⟩ |
                ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
              · sym => fsteps; ftactic =>
                  have h1 := closePair (m' := m1)
                    (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) (by fperm hm1)
                  exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, by fperm h1⟩
              · change ((msA.setWidth 64 - ws) <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
                rw [hshl3] at hlcapGe; have hlcapLe : lcap ≤ 2 ^ 64 := by omega
                obtain ⟨Rest, hRestEq⟩ : ∃ Rest : Mem 64 → Prop, Rest =
                    (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
                     cell (t := i32) (a + 12#64) msA ⋆ R) := ⟨_, rfl⟩
                have hm1r : (region lp lcap ⋆
                    (cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest)) m1 := by
                  rw [hRestEq]; fperm hm1
                clear hm1 hmA
                obtain ⟨dstXs, hdstLen, hm1a⟩ :=
                  region_split_array64 (p := lp) (n := outN) (cap := lcap)
                    (R := cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest) hlcapGe hlcapLe hm1r
                clear hm1r
                sym => fsteps; ftactic =>
                  refine wp_call_spec_mp hShr ?_; dsimp only [vals, Arg.val]
                  refine ⟨lsA, dstXs,
                    region (lp + BitVec.ofNat 64 (outN * 8)) (lcap - outN * 8) ⋆
                    cell64 (a + 16#64) mdA ⋆ Rest,
                    by rw [hna64]; exact Nat.le_refl _, hbsLt64,
                    Or.inr (by rw [hna64, hdstLen]; exact Nat.le_refl _), by fperm hm1a, ?_⟩
                  intro outXs' m2 houtLen' htnLe hvalOut hm2
                  have hresEq : limbsVal (lsA.take (msA.setWidth 64).toNat) >>>
                      (64 * (b >>> OfNat.ofNat 1 >>> OfNat.ofNat 6).toNat +
                        (b >>> OfNat.ofNat 1 &&& 63).toNat) = aVal >>> bVal := by
                    change limbsVal (lsA.take (msA.setWidth 64).toNat) >>>
                      (64 * ws.toNat + bs.toNat) = aVal >>> bVal
                    rw [hna64, List.take_length, hvalA, hdivMod]
                  rw [hresEq] at htnLe hvalOut ⊢
                  let tn := limbLenNat (aVal >>> bVal)
                  have houtN : outXs'.length = outN := houtLen'.trans hdstLen
                  have htnLeOut : tn ≤ outN := by rw [hdstLen] at htnLe; exact htnLe
                  have htnLt64 : tn < 2 ^ 64 := by unfold lkMaxMpzLimbs at houtMax; omega
                  have hm2Shr := array64_shrink_prefix (p := lp) (xs := outXs') (k := tn)
                    (cap := lcap) (R := array64 mdA lsA ⋆ cell64 (a + 16#64) mdA ⋆ Rest) (m := m2)
                    (by omega) (by rw [houtN]; exact hlcapGe) hlcapLe (by rw [houtN]; fperm hm2)
                  rw [hRestEq] at hm2Shr
                  have htkLen : (outXs'.take tn).length = tn := List.length_take_of_le (by omega)
                  have hm2Closed : (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                      lkRtMetaMem rt rm ⋆ array64 lp (outXs'.take tn) ⋆
                      region (lp + BitVec.ofNat 64 ((outXs'.take tn).length * 8))
                        (lcap - (outXs'.take tn).length * 8) ⋆
                      (lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ R)) m2 := by
                    have h1 := closePair (m' := m2)
                      (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                        lkRtMetaMem rt rm ⋆ array64 lp (outXs'.take tn) ⋆
                        region (lp + BitVec.ofNat 64 (tn * 8)) (lcap - tn * 8) ⋆ R)
                      (by fperm hm2Shr)
                    rw [htkLen]; fperm h1
                  refine wp_call_spec_mp hFinish ?_; dsimp only [vals, Arg.val]
                  refine ⟨regs, regs1, live, rm, outXs'.take tn, lcap, aVal >>> bVal,
                    lkNatPairViewMem a b (some (msA, mdA, lsA)) none ⋆ R, hgeom1, hlpNe, hlpMod,
                    hlpNone, by rw [htkLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64],
                    by rw [htkLen]; omega, by rw [htkLen]; omega, hlcapLe, hvalOut, hm2Closed,
                    fun p m' hout => by dsimp only [wp]; exact hQ p m' (Or.inr hout)⟩

/-! ## 4. Direct `LkTwoZoneExtInv` Lifts (`shl`, `shr`) over `LkHeapMpzBoundLe` -/

/-- Lift `lkNatShlViewSpec` onto `LkTwoZoneExtInv` + `LkFreshMpzStep` over inclusive
`LkHeapMpzBoundLe H`! -/
theorem lkAlg_natShl_twoZoneExt {rt pool a b : BitVec 64} {aVal bVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmpz : LkHeapMpzBoundLe H) (ha : LiveNatIn H a aVal) (hb : LiveNatIn H b bVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m', LkFreshMpzStep H H' p (aVal <<< bVal) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (p, ()) m') :
    lkNatShlViewSpec (rt, pool, a, b, ()) m Q X := by
  obtain ⟨regs, live, rm, va, vb, Rm, hwfA, hwfB, hmU, hPack⟩ :=
    lkTwoZoneExt_liveNatPairView_unpack_le hmpz ha hb hm
  refine ⟨regs, live, rm, aVal, bVal, va, vb, Rm, hwfA, hwfB, hmU, fun p m' hout hLenLe => ?_⟩
  obtain ⟨H', hStep, hm'⟩ := hPack (aVal <<< bVal) p m' hLenLe (Or.inr hout)
  exact hQ p H' m' hStep hm'

/-- Lift `lkNatShrViewSpec` onto `LkTwoZoneExtInv` + `LkFreshMpzStep` over inclusive
`LkHeapMpzBoundLe H` (and strict `limbLenNat (aVal >>> bVal) < lkMaxMpzLimbs` whenever
`LkHeapMpzBoundWf H` holds!). -/
theorem lkAlg_natShr_twoZoneExt {rt pool a b : BitVec 64} {aVal bVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hmpz : LkHeapMpzBoundLe H) (ha : LiveNatIn H a aVal) (hb : LiveNatIn H b bVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m', LkFreshMpzStep H H' p (aVal >>> bVal) →
      (LkHeapMpzBoundWf H → limbLenNat (aVal >>> bVal) < lkMaxMpzLimbs) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (p, ()) m') :
    lkNatShrViewSpec (rt, pool, a, b, ()) m Q X := by
  obtain ⟨regs, live, rm, va, vb, Rm, hwfA, hwfB, hmU, hPack⟩ :=
    lkTwoZoneExt_liveNatPairView_unpack_le hmpz ha hb hm
  have hLimA := limbLenNat_of_liveNat_le_mp hmpz ha
  have hResLe : limbLenNat (aVal >>> bVal) ≤ lkMaxMpzLimbs :=
    Nat.le_trans (limbLenNat_mono_mp (Nat.shiftRight_le aVal bVal)) hLimA
  refine ⟨regs, live, rm, aVal, bVal, va, vb, Rm, hwfA, hwfB, hmU, fun p m' hout => ?_⟩
  obtain ⟨H', hStep, hm'⟩ := hPack (aVal >>> bVal) p m' (fun _ => hResLe) hout
  exact hQ p H' m' hStep
    (fun hSt => Nat.lt_of_le_of_lt (limbLenNat_mono_mp (Nat.shiftRight_le aVal bVal))
      (limbLenNat_of_liveNat_mp hSt ha)) hm'

end

/-! ## 5. Direct `#assert_std3` Audit Guards (100% of Public Declarations) -/

#assert_std3 lkNatPowTwoZoneExtSpec
#assert_std3 lkNatPowTwoZoneExtSpec_xfree
#assert_std3 lk_nat_pow_twoZoneExt_wp
#assert_std3 lkNatShlViewSpec
#assert_std3 lkNatShrViewSpec
#assert_std3 lkNatShlViewSpec_xfree
#assert_std3 lkNatShrViewSpec_xfree
#assert_std3 lk_nat_shl_view_wp
#assert_std3 lk_nat_shr_view_wp
#assert_std3 lkAlg_natShl_twoZoneExt
#assert_std3 lkAlg_natShr_twoZoneExt

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzPow
