/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFresh
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `CtxWfCastB` Strict Bridge: `lk_lctx_mk_cdecl_fresh` from `TcCastMeta`
(`SingleFile/UnivTcCtxWfStrictLctx`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) `CtxWfCastB`-guarded discharge
of real compiled `lk_lctx_mk_cdecl_fresh` directly on `SfStrictCtxWfLctxInvH` inside
`sfFullCompiledTcEnv Ψ` from **`TcCastMeta`** (**ZERO** `SfUnifiedCicMeta`, **ZERO** unguarded
`nat_succ_arg_ty` — works natively on `budNat7` and `envW5` from `SfMetaIndWfMetaBundle` AND
`SfMetaIndState7`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfStrictLctx

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  hiding LkLiveObjAtH LkHeapNoDanglingH LkHeapMpzWf LiveFootprint
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
  hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase (LkLctxPushBagSafeH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
  hiding u64VecMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFresh
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCtxWfStrictLctx leaked arch imports: {arch.toList}"

private theorem liveExprIn_liveObjAt_cl {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : LkLiveObjAtH H p := by
  have hc : ∀ {t os sc}, LkTwoZoneCtor H LkPersistMap.empty p t os sc → LkLiveObjAtH H p := by
    intro t os sc ⟨_, _, h⟩
    rcases h with ⟨o, ho, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, h, _⟩; exact hc h
  | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, h, _⟩; exact hc h
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, h, _⟩; exact hc h
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, h, _⟩; exact hc h

private theorem liveExprIn_ne_zero_cl {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : p ≠ 0#64 := (liveExpr_ptr_props he).1

private theorem bv64_off0_cl (p : BitVec 64) :
    p + 8#64 + (0#32 : BitVec 32).setWidth 64 <<< 3 = p + 8#64 := by
  rw [show (0#32 : BitVec 32).setWidth 64 <<< 3 = 0#64 from rfl, BitVec.add_zero]
private theorem bv64_off1_cl (p : BitVec 64) :
    p + 8#64 + (1#32 : BitVec 32).setWidth 64 <<< 3 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
private theorem bv64_sc16_cl (p : BitVec 64) :
    p + 8#64 + (16#32 : BitVec 32).setWidth 64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl

private theorem lkCtorRegion_split8_cl {p : BitVec 64} {off cap : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hle : off + 8 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (region (p + BitVec.ofNat 64 off) (cap - off) ⋆ F) m) :
    ∃ w : BitVec 64,
      (cell64 (p + BitVec.ofNat 64 off) w ⋆
       region (p + BitVec.ofNat 64 (off + 8)) (cap - (off + 8)) ⋆ F) m := by
  have hsp : region (p + BitVec.ofNat 64 off) (cap - off) =
      (region (p + BitVec.ofNat 64 off) 8 ⋆
       region (p + BitVec.ofNat 64 (off + 8)) (cap - (off + 8))) := by
    rw [region_split_at (a := 8) (by omega) (by omega), addr_off_add]
    have hsub : cap - off - 8 = cap - (off + 8) := by omega
    rw [hsub]
  rw [hsp] at hm
  obtain ⟨w, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (by fperm hm : (region (p + BitVec.ofNat 64 off) 8 ⋆
      (region (p + BitVec.ofNat 64 (off + 8)) (cap - (off + 8)) ⋆ F)) m))
  have hm1' : (cell64 (p + BitVec.ofNat 64 off) w ⋆
      (region (p + BitVec.ofNat 64 (off + 8)) (cap - (off + 8)) ⋆ F)) m := hm1
  exact ⟨w, by fperm hm1'⟩

private theorem rc_inc_1_eq_2_cl {h : LeanObjHdr} (h1 : h.rc = 1#32) :
    (lkIncRcN h 1).rc = 2#32 := by
  unfold lkIncRcN; rw [h1, ite_eq_right (by decide), ite_eq_left (by decide),
    ite_eq_left (by decide)]; rfl

private theorem rc_inc_2_eq_3_cl {h : LeanObjHdr} (h2 : h.rc = 2#32) :
    (lkIncRcN h 1).rc = 3#32 := by
  unfold lkIncRcN; rw [h2, ite_eq_right (by decide), ite_eq_left (by decide),
    ite_eq_left (by decide)]; rfl

private theorem rc_dec_2_eq_1_cl {h : LeanObjHdr} (h2 : h.rc = 2#32) :
    (lkDecRc1 h).rc = 1#32 := by
  unfold lkDecRc1; rw [h2, ite_eq_left (by decide)]; rfl

private theorem rc_dec_3_eq_2_cl {h : LeanObjHdr} (h3 : h.rc = 3#32) :
    (lkDecRc1 h).rc = 2#32 := by
  unfold lkDecRc1; rw [h3, ite_eq_left (by decide)]; rfl

private theorem list_count_cons_eq_cl (q x : BitVec 64) (xs : List (BitVec 64)) :
    (x :: xs).count q = (if q = x then 1 else 0) + xs.count q := by
  by_cases h : q = x
  · subst h; simp [Nat.add_comm]
  · simp [h, Ne.symm h]

private theorem lkTwoZoneCtor_of_heapLe_cl {H1 H2 : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} (hle : H1 ⊆_heap H2)
    (h : LkTwoZoneCtor H1 LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H2 LkPersistMap.empty p tag objs sc := by
  rcases h with ⟨hp0, hpns, ⟨o, ho, ht, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨o', ho', hp', ht', ho2, _⟩ := hle p o trivial ho
    exact ⟨hp0, hpns, Or.inl ⟨o', ho', ht'.symm ▸ ht, ho2.symm ▸ hoth, hp'.symm ▸ hpay⟩⟩
  · cases hp

private theorem ctor_other_pay_of_some_cl {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {eo : LkHeapObj}
    (ho : H p = some eo) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    eo.hdr.other.toNat = objs.length ∧ eo.pay = .ctor objs sc := by
  rcases hc with ⟨_, _, ⟨o', ho', _, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · rw [ho] at ho'; cases ho'; exact ⟨hoth, hpay⟩
  · cases hp

private theorem liveName_ctor2_of_children_cl {H : LkHeapMap} {p a b : BitVec 64} {nm : LkName}
    {eo : LkHeapObj} (hwf : LkHeapWf H) (ho : H p = some eo) (hnm : LiveNameIn H p nm)
    (hch : eo.pay.children = [a, b]) :
    ∃ sc, eo.hdr.other.toNat = 2 ∧ eo.pay = .ctor [a, b] sc := by
  cases nm with
  | anonymous =>
    dsimp only [LiveNameIn, LkName.Realizes] at hnm
    have hns := (hwf p eo ho).2; rw [hnm] at hns; exact absurd hns (by decide)
  | str _ _ | num _ _ =>
    rcases hnm with ⟨c0, c1, hc, _, _⟩
    obtain ⟨hoth, hpay⟩ := ctor_other_pay_of_some_cl ho hc
    rw [hpay] at hch; dsimp only [LkObjPayload.children] at hch
    injection hch with h0 h1; injection h1 with h2 _; subst h0; subst h2
    exact ⟨_, hoth, hpay⟩

private theorem sfaSt_stuck_incAtN_cl {H : LkHeapMap} {o : BitVec 64}
    {q : BitVec 64} {eo : LkHeapObj} (hq : H q = some eo) (hsk : eo.hdr.rc = lkRcStuckSt) :
    (H.incAtN o 1) q = some eo := by
  unfold LkHeapMap.incAtN; cases ho : H o with
  | none => exact hq
  | some _ =>
    by_cases hqo : q = o
    · subst hqo; rw [ho] at hq; cases hq; simp [LkHeapMap.insert, lkIncRcN_stuck_f eo.hdr 1 hsk]
    · simp [LkHeapMap.insert, hqo, hq]

private theorem sfaSt_stuck_decSharedAt_cl {H : LkHeapMap} {o : BitVec 64}
    {q : BitVec 64} {eo : LkHeapObj} (hq : H q = some eo) (hsk : eo.hdr.rc = lkRcStuckSt) :
    (H.decSharedAt o) q = some eo := by
  unfold LkHeapMap.decSharedAt; cases ho : H o with
  | none => exact hq
  | some _ =>
    by_cases hqo : q = o
    · subst hqo; rw [ho] at hq; cases hq; simp [LkHeapMap.insert, lkDecRc1_stuck_f eo.hdr hsk]
    · simp [LkHeapMap.insert, hqo, hq]

private theorem sfaSt_decSharedAt_ne_cl {H : LkHeapMap} {o q : BitVec 64} (hne : q ≠ o) :
    (H.decSharedAt o) q = H q := by
  unfold LkHeapMap.decSharedAt; cases H o with
  | none => rfl
  | some _ => simp [LkHeapMap.insert, hne]

private theorem sfaSt_incAtN_ne_cl {H : LkHeapMap} {o q : BitVec 64} (hne : q ≠ o) :
    (H.incAtN o 1) q = H q := by
  unfold LkHeapMap.incAtN; cases H o with
  | none => rfl
  | some _ => simp [LkHeapMap.insert, hne]

private theorem sfaSt_hle_reach_trans_cl {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {H0 H1 H2 : LkHeapMap} {R R1 : BitVec 64 → Nat}
    (hnd0 : LkHeapNoDanglingH H0)
    (hR0 : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H0 q)
    (hsub : ∀ q, rcSupp (rcFull cfg.R_env R) q → rcSupp (rcFull cfg.R_env R1) q)
    (h01 : LkHeapLeOn (sfRcReach cfg H0 R) H0 H1)
    (h12 : LkHeapLeOn (sfRcReach cfg H1 R1) H1 H2) :
    LkHeapLeOn (sfRcReach cfg H0 R) H0 H2 :=
  LkHeapLeOn.trans h01 (LkHeapLeOn.anti (fun q hq =>
    heapReach_mono_root hsub q
      (heapReach_of_heapLeOn (liveFootprint_reach hnd0 hR0) h01 (fun _ h => TwoZoneReach.root h)
        q hq)) h12)

private theorem lkTwoZoneExt_update_ctor2_u64_cl {rt p a0 a1 k0 : BitVec 64} {hdr : LeanObjHdr}
    {cap : Nat} {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hHp : H p = some { hdr := hdr, cap := cap, pay := .ctor [a0, a1] (scalarToBytes i64 k0) })
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ G : Mem 64 → Prop,
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆ cell64 (p + 24#64) k0 ⋆ G ⋆ F) m ∧
      ∀ (b0 b1 k1 : BitVec 64) (F' : Mem 64 → Prop) (m' : Mem 64),
        (cell64 (p + 8#64) b0 ⋆ cell64 (p + 16#64) b1 ⋆ cell64 (p + 24#64) k1 ⋆ G ⋆ F') m' →
        (LkTwoZoneExtInv rt
          (H.insert p { hdr := hdr, cap := cap, pay := .ctor [b0, b1] (scalarToBytes i64 k1) })
          LkPersistMap.empty ext ⋆ F') m' := by
  let eo : LkHeapObj := { hdr := hdr, cap := cap, pay := .ctor [a0, a1] (scalarToBytes i64 k0) }
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  have hp_mem : p ∈ w.addrs := (w.domH p).mp ⟨eo, hHp⟩
  have hwf_p := w.objWf p eo (Or.inl hHp)
  have hsplit := lkHeapObjsMem_split_mem H w.nd hp_mem hHp
  dsimp only [LkZoneCoreData.mem] at hmW; rw [hsplit] at hmW
  unfold LkHeapObj.atPtr at hmW; dsimp only at hmW; rw [ctor_pay_atPtr_2_u64] at hmW
  let G : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr p hdr ⋆ region (p + 32#64) (cap - 32) ⋆
    MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
    lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H (w.addrs.erase p) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty
  refine ⟨G, by dsimp only [G]; fperm hmW, fun b0 b1 k1 F' m' hm' => ?_⟩
  let eo' : LkHeapObj := { hdr := hdr, cap := cap, pay := .ctor [b0, b1] (scalarToBytes i64 k1) }
  let H' := H.insert p eo'
  have hHp' : H' p = some eo' := by simp [H', LkHeapMap.insert]
  have hsplit' := lkHeapObjsMem_split_mem H' w.nd hp_mem hHp'
  have herase := lkHeapObjsMem_congr (w.addrs.erase p) fun q hq =>
    (lkHeapMap_insert_ne H (ne_of_mem_erase_nodup w.nd hq) eo').symm
  have hwf_p' : eo'.pay.Wf eo'.hdr eo'.cap := by
    have hwf0 := hwf_p.2.2.2.2.2.1
    dsimp only [eo, eo', LkObjPayload.Wf] at hwf0 ⊢
    rw [scalarToBytes_length] at hwf0 ⊢; exact hwf0
  let w' : LkZoneCoreData rt H' [] LkHeapMap.empty 0 ext 0 :=
    { w with
      disjHQ := fun _ => Or.inr rfl,
      domH := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp [H', lkHeapMap_insert_self, hp_mem]
        · simp [H', lkHeapMap_insert_ne _ hqp, w.domH q],
      objWf := fun q oq hoq => by
        rcases hoq with h1 | h2
        · by_cases hqp : q = p
          · subst hqp; dsimp only [H'] at h1; rw [lkHeapMap_insert_self, Option.some.injEq] at h1
            subst h1
            exact ⟨hwf_p.1, hwf_p.2.1, hwf_p.2.2.1, hwf_p.2.2.2.1, hwf_p.2.2.2.2.1, hwf_p',
              fun _ _ h => by simp [eo', LkObjPayload.mpzBuf?] at h⟩
          · dsimp only [H'] at h1; rw [lkHeapMap_insert_ne _ hqp] at h1
            exact w.objWf q oq (Or.inl h1)
        · exact w.objWf q oq (Or.inr h2),
      liveDom := fun q => by
        rw [w.liveDom q]
        have hmpz : (∃ q0 o0 lc, (H q0 = some o0 ∨ LkHeapMap.empty q0 = some o0) ∧
            o0.pay.mpzBuf? = some (q, lc)) ↔
            (∃ q0 o0 lc, (H' q0 = some o0 ∨ LkHeapMap.empty q0 = some o0) ∧
            o0.pay.mpzBuf? = some (q, lc)) := by
          constructor <;> rintro ⟨q0, o0, lc, h1 | h2, hmb⟩
          · by_cases hqp : q0 = p
            · subst hqp; rw [hHp, Option.some.injEq] at h1; subst h1
              simp [LkObjPayload.mpzBuf?] at hmb
            · exact ⟨q0, o0, lc,
                Or.inl (by dsimp only [H']; rw [lkHeapMap_insert_ne _ hqp]; exact h1), hmb⟩
          · exact ⟨q0, o0, lc, Or.inr h2, hmb⟩
          · by_cases hqp : q0 = p
            · subst hqp; dsimp only [H'] at h1; rw [lkHeapMap_insert_self, Option.some.injEq] at h1
              subst h1; simp [eo', LkObjPayload.mpzBuf?] at hmb
            · dsimp only [H'] at h1; rw [lkHeapMap_insert_ne _ hqp] at h1
              exact ⟨q0, o0, lc, Or.inl h1, hmb⟩
          · exact ⟨q0, o0, lc, Or.inr h2, hmb⟩
        simp only [hmpz] }
  have hmCore : (w'.mem ⋆ (LkPersistMem LkPersistMap.empty ⋆ F')) m' := by
    dsimp only [LkZoneCoreData.mem, w']
    rw [hsplit', ← herase]; unfold LkHeapObj.atPtr; dsimp only [eo']
    rw [ctor_pay_atPtr_2_u64]; dsimp only [G] at hm'; fperm hm'
  exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by
    have hc := lkZoneCore_pack w' hmCore; fperm hc⟩

private theorem sfcw_lctx_push_cons_step {InBound bud env oc lkenv v okV cfg Ψ fvSt fvSt' ng dyn
    cs R_pin ngPfx ngIdx H R A F Δ Δ' lps k m} {fidp decl : BitVec 64} {fid : LkName}
    {Q : Post [i64]}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H (rcAdd1 R decl) A F Δ lps k m)
    (hfid : LiveNameIn H fidp fid) (hdeclNe : decl ≠ 0#64)
    (hdeclO : ∃ eoD, H decl = some eoD ∧ eoD.hdr.rc = 1#32)
    (hleSt : SfFVarStore.Le fvSt fvSt')
    (hcompat' : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt' Δ')
    (hpref' : SfFVarStorePrefCoh InBound bud env oc lkenv lps v fvSt' Δ')
    (hndV' : VLCtx.FVarsNodup Δ'.entries)
    (hvlFr' : LkVLCtxFreshForGen ng Δ') (hstFr' : LkFVarStoreFreshForGen ng fvSt')
    (hchPush : ∀ node (eoN : LkHeapObj), H node = none → node ≠ 0#64 →
      isTaggedScalar node = false → eoN.hdr.tag.toNat = 0 → eoN.hdr.other.toNat = 2 →
      eoN.pay = .ctor [decl, dyn.head] (scalarToBytes i64 fid.hash) →
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v (H.incAtN decl 1) dyn.head Δ.entries →
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v ((H.incAtN decl 1).insert node eoN)
        node Δ'.entries)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (res = 0#64 →
        (∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H' q = some o) ∧
        SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H' R A F Δ lps k m') →
      (res ≠ 0#64 → ∃ node, res = decl ∧ H node = none ∧ node ≠ decl ∧
        LkHeapExt H H' ∧
        LkTwoZoneCtor H' LkPersistMap.empty node 0 [decl, dyn.head] (scalarToBytes i64 fid.hash) ∧
        SfAlgLctxStateAt cfg Ψ fvSt' ng { dyn with head := node, numIdx := dyn.numIdx + 1#64 }
          cs R_pin ngPfx ngIdx H' (rcAdd1 R decl) A F Δ' lps k m' ∧
        (∃ eoN, H' node = some eoN ∧ eoN.hdr.rc = 1#32 ∧ eoN.pay.children = [decl, dyn.head]) ∧
        (∃ eoD2, H' decl = some eoD2 ∧ eoD2.hdr.rc = 2#32) ∧
        (∀ q, q ≠ node → q ≠ decl → H' q = H q) ∧
        (∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H' q = some o)) →
      Q (res, ()) m') :
    lkAllocCtorRegionSpec (cfg.base.rt, 0#32, 2#32, 8#32, ()) m
      (fun (node, ()) m5 =>
        if node = 0#64 then
          lkDecExtCoreSpec (cfg.base.rt, decl, ()) m5
            (fun _ m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False)
        else
          lkNameHashSpec (fidp, ()) m5
            (fun (h, ()) m6 =>
              lkIncSpec (decl, ()) m6
                (fun () m7 =>
                  lkCtorSetSpec (node, 0#32, decl, ()) m7
                    (fun () m8 =>
                      ∃ (head8 : BitVec 64) (R8 : Mem 64 → Prop),
                        (cell64 (cfg.base.tc + 8#64) head8 ⋆ R8) m8 ∧
                        lkCtorSetSpec (node, 1#32, head8, ()) m8
                          (fun () m9 =>
                            lkCtorSetU64Spec (node, 16#32, h, ()) m9
                              (fun () m10 =>
                                ∃ (h10 i10 p10 : BitVec 64) (R10 : Mem 64 → Prop),
                                  (lkLocalCtxMem (cfg.base.tc + 8#64) h10 i10 p10 ⋆ R10) m10 ∧
                                  ∀ m11,
                                    (lkLocalCtxMem (cfg.base.tc + 8#64) node
                                      (dyn.numIdx + 1#64) p10 ⋆ R10) m11 →
                                    Q (decl, ()) m11)
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  dsimp only [lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  let Frest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ F
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ :=
    lkTwoZoneExt_unpack_mh (by dsimp only [Frest]; fperm hmem :
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest) m)
  refine ⟨regs, live, rm, R0, hmU, fun node m5 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm5⟩ |
      ⟨regs', cap, hgeom, hn0, hal, hns, h32, _, _, _, hpCap, hliveNone, hm5⟩
  · rw [ite_eq_left rfl]
    have hm5Ext := hKeep regs m5 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm5
    have hm5St : SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H (rcAdd1 R decl) A F
        Δ lps k m5 :=
      ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat, hpref, hndV,
        hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr,
        by dsimp only [Frest] at hm5Ext; fperm hm5Ext⟩
    exact sfaSt_dec_stuck_spec hm5St fun _ H6 m6 hle56 hSt56 hm6St =>
      hQ 0#64 H6 m6 hle56 (fun _ => ⟨hSt56, hm6St⟩) fun h => absurd rfl h
  · rw [ite_eq_right hn0]
    have h32' : 32 ≤ cap := by
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32
    have hcapLt : cap ≤ 2 ^ 64 := by omega
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl,
      show (2#32 : BitVec 32).toNat = 2 from rfl, show (8#32 : BitVec 32).toNat = 8 from rfl,
      List.replicate, array64_cons, array64_nil, sep_emp,
      show node + 8#64 + 8 = node + 16#64 by rw [BitVec.add_assoc]; rfl,
      show 8 + 2 * 8 = 24 from rfl] at hm5
    have hsp0 : (region (node + BitVec.ofNat 64 24) (cap - 24) ⋆
        (MultiHeapInv cfg.base.rt regs' (live.insert node cap) ⋆
         lkRtMetaMem cfg.base.rt
           { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
         LeanObjHdr.bytesRep.atPtr node (lkMkCtorHdr 0 2 8) ⋆
         cell64 (node + 8#64) 1#64 ⋆ cell64 (node + 16#64) 1#64 ⋆ R0)) m5 := by fperm hm5
    obtain ⟨w2, hsp3⟩ := lkCtorRegion_split8_cl (off := 24) (by omega) hcapLt hsp0
    let eoTmp : LkHeapObj :=
      { hdr := lkMkCtorHdr 0 2 8, cap := cap, pay := .ctor [1#64, 1#64] (scalarToBytes i64 w2) }
    obtain ⟨heoTmpWf, heoTmpCs, heoTmpRc, _, _⟩ :=
      lkCtorObj_wf_cs_lctx 0 [1#64, 1#64] (scalarToBytes i64 w2) cap
        (by decide) (by simp [lkMaxCtorNumObjs]) (by rw [scalarToBytes_length]; decide)
        (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl];
            simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32')
        hcapLt
        (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl];
            simp [lkCtorAlignedSize, lkCtorRawSize, lkAlign8])
    have hm5Pay : (MultiHeapInv cfg.base.rt regs' (live.insert node cap) ⋆
        lkRtMetaMem cfg.base.rt
          { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆ eoTmp.pay.atPtr node cap ⋆ R0) m5 := by
      dsimp only [eoTmp]; rw [ctor_pay_atPtr_2_u64]; fperm hsp3
    obtain ⟨hfresh, hm5Ext⟩ := hIns node cap regs' m5 eoTmp.hdr eoTmp.pay hgeom hn0 hal hns heoTmpRc
      hliveNone heoTmpWf rfl hm5Pay
    have hleTmp := lkHeapLe_of_alloc (obj := eoTmp) hfresh
    have hinv5 : LkLiveHeapInv cfg.base.rt (H.insert node eoTmp) m5 :=
      lkTwoZoneExt_to_liveHeapInv hm5Ext (lkObjCsSzWf_insert_fresh_lctx hcs0 heoTmpCs)
    have hfidAt5 : lkNameHashAt fidp fid.hash m5 :=
      liveNameIn_hashAt_f hinv5 (liveNameIn_mono hleTmp hfid)
    have hHashStep : ∀ Q6, Q6 (fid.hash, ()) m5 →
        lkNameHashSpec (fidp, ()) m5 Q6 (fun _ _ _ _ => False) := fun Q6 hQ6 => by
      dsimp only [lkNameHashSpec]; dsimp only [lkNameHashAt] at hfidAt5
      by_cases hsc : isTaggedScalar fidp = true
      · rw [ite_eq_left hsc] at hfidAt5 ⊢; rw [← hfidAt5]; exact hQ6
      · rw [ite_eq_right hsc] at hfidAt5 ⊢
        obtain ⟨Rf, hRf⟩ := hfidAt5; exact ⟨fid.hash, Rf, hRf, hQ6⟩
    refine hHashStep _ ?_
    obtain ⟨eoD, hHdecl, hDrc1⟩ := hdeclO
    have hnodeNeDecl : node ≠ decl := fun heq => by subst heq; rw [hfresh] at hHdecl; cases hHdecl
    have hdeclLive5 : LkLiveObjAtH (H.insert node eoTmp) decl :=
      Or.inr (Or.inr ⟨eoD, by simp [LkHeapMap.insert, Ne.symm hnodeNeDecl, hHdecl]⟩)
    refine lkTwoZoneExt_inc_step hm5Ext hdeclLive5 fun m7 hm7Ext => ?_
    have hHeapComm : (H.insert node eoTmp).incAtN decl 1 = (H.incAtN decl 1).insert node eoTmp := by
      funext q; unfold LkHeapMap.incAtN
      simp only [LkHeapMap.insert, Ne.symm hnodeNeDecl, ↓reduceIte, hHdecl]
      by_cases hqn : q = node
      · subst hqn; simp [hnodeNeDecl]
      · simp [hqn]
    rw [hHeapComm] at hm7Ext
    have hH7node : ((H.incAtN decl 1).insert node eoTmp) node = some eoTmp := by
      simp [LkHeapMap.insert]
    obtain ⟨G, hm7G, hRepackNode⟩ := lkTwoZoneExt_update_ctor2_u64_cl hH7node hm7Ext
    refine ⟨1#64, cell64 (node + 16#64) 1#64 ⋆ cell64 (node + 24#64) w2 ⋆ G ⋆ Frest,
      by rw [bv64_off0_cl]; fperm hm7G, fun m8 hm8 => ?_⟩
    rw [bv64_off0_cl] at hm8
    let FrestNoLctx : Mem 64 → Prop :=
      cell64 cfg.base.tc cfg.base.st ⋆
      cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
      cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆
      cell64 (cfg.base.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.base.tc + 48#64) dyn.recD ⋆
      cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.base.tc + 64#64) dyn.fl ⋆
      lkKernelDiagMem (cfg.base.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
      cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
      cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F
    have hm8Tc : (cell64 (cfg.base.tc + 8#64) dyn.head ⋆
        (cell64 (node + 8#64) decl ⋆ cell64 (node + 16#64) 1#64 ⋆ cell64 (node + 24#64) w2 ⋆ G ⋆
         cell64 (cfg.base.tc + 8#64 + 8#64) dyn.numIdx ⋆
         cell64 (cfg.base.tc + 8#64 + 16#64) cfg.base.pool ⋆ FrestNoLctx)) m8 := by
      dsimp only [Frest, FrestNoLctx] at hm8 ⊢
      unfold lkTypeCheckerMem lkLocalCtxMem at hm8; fperm hm8
    refine ⟨dyn.head, _, hm8Tc, 1#64, cell64 (node + 8#64) decl ⋆ cell64 (node + 24#64) w2 ⋆ G ⋆
        Frest, by rw [bv64_off1_cl]; fperm hm8, fun m9 hm9 =>
      ⟨w2, cell64 (node + 8#64) decl ⋆ cell64 (node + 16#64) dyn.head ⋆ G ⋆ Frest,
        by rw [bv64_off1_cl] at hm9; rw [bv64_sc16_cl]; fperm hm9, fun m10 hm10 => ?_⟩⟩
    rw [bv64_sc16_cl] at hm10
    refine ⟨dyn.head, dyn.numIdx, cfg.base.pool,
      cell64 (node + 8#64) decl ⋆ cell64 (node + 16#64) dyn.head ⋆
      cell64 (node + 24#64) fid.hash ⋆ G ⋆ FrestNoLctx,
      by dsimp only [Frest, FrestNoLctx] at hm10 ⊢; unfold lkTypeCheckerMem at hm10; fperm hm10,
      fun m11 hm11 => ?_⟩
    let eoN : LkHeapObj :=
      { hdr := lkMkCtorHdr 0 2 8, cap := cap,
        pay := .ctor [decl, dyn.head] (scalarToBytes i64 fid.hash) }
    let H1 := H.incAtN decl 1
    let H' := H1.insert node eoN
    have hInsEq : (H1.insert node eoTmp).insert node eoN = H' := by
      funext q; by_cases hqn : q = node <;> simp [H', LkHeapMap.insert, hqn]
    let Frest' : Mem 64 → Prop :=
      lkTypeCheckerMem cfg.base.tc cfg.base.st node (dyn.numIdx + 1#64) cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F
    have hm11Ext : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
        (allocMapUnion cs.bufLive A) ⋆ Frest') m11 := by
      rw [← hInsEq]
      exact hRepackNode decl dyn.head fid.hash Frest' m11 (by
        dsimp only [Frest', FrestNoLctx] at hm11 ⊢; unfold lkTypeCheckerMem; fperm hm11)
    obtain ⟨_, heoNCs, _, heoNTag, heoNOth⟩ :=
      lkCtorObj_wf_cs_lctx 0 [decl, dyn.head] (scalarToBytes i64 fid.hash) cap
        (by decide) (by simp [lkMaxCtorNumObjs]) (by rw [scalarToBytes_length]; decide)
        (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl];
            simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32')
        hcapLt
        (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl];
            simp [lkCtorAlignedSize, lkCtorRawSize, lkAlign8])
    have hext1 : LkHeapExt H H1 := by
      refine ⟨lkHeapLe_of_incAtN H decl 1, fun q o o' n hq hq' hgt => ?_⟩
      unfold H1 LkHeapMap.incAtN at hq'; rw [hHdecl] at hq'
      by_cases hqd : q = decl
      · subst hqd; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq'; subst hq'
        rw [hHdecl] at hq; cases hq
        exact (lkIncRcN_gt_step_f hgt).imp (fun ⟨hlt, hub⟩ => ⟨by dsimp only; omega, hub⟩) id
      · simp only [LkHeapMap.insert, hqd, ↓reduceIte] at hq'; rw [hq] at hq'; cases hq'; exact hgt
    have hfresh1 : H1 node = none := by
      unfold H1 LkHeapMap.incAtN; rw [hHdecl]; simp [LkHeapMap.insert, hnodeNeDecl, hfresh]
    have hext2 : LkHeapExt H1 H' := lkHeapExt_of_alloc (obj := eoN) hfresh1
    have hext0 : LkHeapExt H H' := LkHeapExt.trans hext1 hext2
    have hleB1 : H1 ⊆_heap H := fun q oq _ hq => by
      unfold H1 LkHeapMap.incAtN at hq; rw [hHdecl] at hq
      by_cases hqd : q = decl
      · subst hqd; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact ⟨eoD, hHdecl, rfl, (lkIncRcN_fields_f eoD.hdr 1).1.symm,
          (lkIncRcN_fields_f eoD.hdr 1).2.1.symm, (lkIncRcN_fields_f eoD.hdr 1).2.2.symm⟩
      · simp only [LkHeapMap.insert, hqd, ↓reduceIte] at hq; exact ⟨oq, hq, rfl, rfl, rfl, rfl⟩
    have hwf1 : LkHeapWf H1 := fun q oq hq =>
      let ⟨o0, ho0, _⟩ := hleB1 q oq trivial hq; hwfH q o0 ho0
    have hup1 : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH H1 q := fun q hq =>
      hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
        let ⟨oq', hoq', _⟩ := hext1.1 q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
    have hnd1 : LkHeapNoDanglingH H1 := fun q oq hq c hc =>
      let ⟨o0, ho0, hpay, _⟩ := hleB1 q oq trivial hq; hup1 c (hndH q o0 ho0 c (hpay ▸ hc))
    have hmpz1 : LkHeapMpzWf H1 := fun q oq a s d ls c hq hpay =>
      let ⟨o0, ho0, hp0, _⟩ := hleB1 q oq trivial hq; hmpz q o0 a s d ls c ho0 (hp0 ▸ hpay)
    have hmpzB1 : LkHeapMpzBoundWf H1 := fun q oq a s d ls c hq hpay =>
      let ⟨o0, ho0, hp0, _⟩ := hleB1 q oq trivial hq; hmpzB q o0 a s d ls c ho0 (hp0 ▸ hpay)
    have hheadLive : LkLiveObjAtH H dyn.head := hRlive dyn.head (by
      simp only [rcSupp, rcUnit, ↓reduceIte]; omega)
    have hdeclLive : LkLiveObjAtH H decl := Or.inr (Or.inr ⟨eoD, hHdecl⟩)
    let R_base : BitVec 64 → Nat :=
      fun q => (rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env (rcAdd1 R decl) q
    have hRbaseLive1 : ∀ q, rcSupp R_base q → LkLiveObjAtH H1 q := fun q hq =>
      hup1 q (hRlive q (by simp only [rcSupp, rcFull, rcAdd1, R_base] at hq ⊢; omega))
    have hrc1 : LkRcInv H1 (rcAdd1 (fun q => (rcUnit dyn.head q + rcUnit ngPfx q +
        sfTcCachesMapRc cs q + R_pin q) + rcFull cfg.R_env (rcAdd1 R decl) q) decl) :=
      lkRcInv_inc hrc decl
    obtain ⟨addrs1, hacc1⟩ := hrc1
    have haccP : LkRcAcc H1 addrs1 (rcAddList R_base [decl, dyn.head]) := by
      refine ⟨hacc1.1, hacc1.2.1, fun q oq hq => ?_⟩
      have hcnt : [decl, dyn.head].count q =
          (if q = decl then 1 else 0) + (if q = dyn.head then 1 else 0) := by
        rw [list_count_cons_eq_cl, list_count_cons_eq_cl, List.count_nil, Nat.add_zero]
      have hEq : rcAddList R_base [decl, dyn.head] q =
          rcAdd1 (fun p => (rcUnit dyn.head p + rcUnit ngPfx p + sfTcCachesMapRc cs p + R_pin p) +
            rcFull cfg.R_env (rcAdd1 R decl) p) decl q := by
        simp only [rcAddList, R_base, rcUnit, rcFull, rcAdd1, hcnt]; omega
      rw [hEq]; exact hacc1.2.2 q oq hq
    have hrc' : LkRcInv H' (rcAdd1 R_base node) :=
      ⟨node :: addrs1, lkRcAcc_alloc_steal_list haccP hnd1 hRbaseLive1 hn0 hns hfresh1 rfl rfl
        fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact Ne.symm hnodeNeDecl
          · exact lkLiveObjAt_ne_of_fresh hfresh1 hn0 hns (hup1 dyn.head hheadLive)⟩
    have hsum' : (fun q => (rcUnit node q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env (rcAdd1 R decl) q) = rcAdd1 R_base node := by
      funext q; simp only [R_base, rcUnit, rcFull, rcAdd1]; omega
    have hup2 : ∀ q, LkLiveObjAtH H1 q → LkLiveObjAtH H' q := fun q hq =>
      hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
        let ⟨oq', hoq', _⟩ := hext2.1 q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
    have hRlive' : ∀ q, rcSupp (fun r => (rcUnit node r + rcUnit ngPfx r + sfTcCachesMapRc cs r +
        R_pin r) + rcFull cfg.R_env (rcAdd1 R decl) r) q → LkLiveObjAtH H' q := by
      intro q hq; rw [hsum'] at hq; unfold rcSupp rcAdd1 at hq
      by_cases hqn : q = node
      · subst hqn; exact Or.inr (Or.inr ⟨eoN, by simp [H', LkHeapMap.insert]⟩)
      · rw [ite_eq_right hqn, Nat.add_zero] at hq; exact hup2 q (hRbaseLive1 q hq)
    have hnotE : ∀ eE : LkExpr, ¬ LiveExprIn H' node eE :=
      not_liveExprIn_of_other_ne (by simp [H', LkHeapMap.insert] : H' node = some eoN)
        fun eE ht => by
          change (lkMkCtorHdr 0 2 8).tag.toNat = (Core.ProofsCoreAlgCommon.lkExprTag eE).toNat at ht
          cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag, lkMkCtorHdr] at ht
          change (lkMkCtorHdr 0 2 8).other.toNat ≠ lkExprNumObjFields (.bvar _)
          simp [lkMkCtorHdr, lkExprNumObjFields]
    have hfpPE : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
      liveFootprint_reach hndH fun q hq =>
        hRlive q (by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)
    have hmEnv' := sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
      (fun q hq => hRlive q (by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega))
      hext0.1.to_on hx) (by dsimp only [Frest'] at hm11Ext; fperm hm11Ext :
        (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ _) m11)
    have hch1 := liveVLCtxChainWfCastB_mono_on hext1.1 (heapClosed_true H) trivial hch
    have hch' := hchPush node eoN hfresh hn0 hns heoNTag heoNOth rfl hch1
    have hSt' : SfAlgLctxStateAt cfg Ψ fvSt' ng
        { dyn with head := node, numIdx := dyn.numIdx + 1#64 }
        cs R_pin ngPfx ngIdx H' (rcAdd1 R decl) A F Δ' lps k m11 :=
      ⟨hFr, hdisj, lkHeapWf_insert_fresh_lctx hwf1 hn0 hns,
        lkHeapNoDanglingH_insert_fresh_lctx hnd1 hfresh1 (fun c hc => by
          dsimp only [eoN, LkObjPayload.children] at hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with hEq | hEq
          · rw [hEq]; exact hup1 decl hdeclLive
          · rw [hEq]; exact hup1 dyn.head hheadLive),
        lkHeapTcWf_insert_nonExpr_lctx (lkHeapTcWf_incAtN htc decl 1) hfresh1 hn0 hns
          (fun _ _ _ _ _ hc => by cases hc)
          (fun c hc => by
            dsimp only [eoN, LkObjPayload.children] at hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with hEq | hEq
            · rw [hEq]; exact hup1 decl hdeclLive
            · rw [hEq]; exact hup1 dyn.head hheadLive)
          hnotE,
        lkHeapMpzWf_insert_nonMpz_lctx hmpz1 (fun _ _ _ _ _ hc => by cases hc),
        lkHeapMpzBoundWf_insert_nonMpz_lctx hmpzB1 (fun _ _ _ _ _ hc => by cases hc),
        lkObjCsSzWf_insert_fresh_lctx (lkObjCsSzWf_incAtN hcs0 decl 1) heoNCs,
        hsum'.symm ▸ hrc', hRlive',
        sfUnifiedCachesWf_storeLe hleSt
          (sfUnifiedCachesWf_mono_on hndH
            (fun q hq => hRlive q (by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega))
            hext0.1.to_on hcs),
        hfl, hcompat', hpref', hndV', hch',
        liveLpsIn_mono hext0.1 hlp,
        hrlp.imp id (fun hhr => heapReach_of_heapLeOn hfpPE hext0.1.to_on
          (fun _ h => TwoZoneReach.root h) dyn.lpP hhr),
        liveNameIn_mono hext0.1 hngPfx, hngIdx, hngLe,
        lkHeapFVarsFreshForGen_of_sub
          (lkHeapFVarsFreshForGen_of_sub hfvFr fun _ _ he => liveExprIn_mono hleB1 he)
          (fun _ _ he => (liveExprIn_insert_fresh_nonExpr hnd1 hfresh1 hn0 hns hnotE he).2),
        hvlFr', hstFr', by fperm hmEnv'⟩
    have hDrc2 : (lkIncRcN eoD.hdr 1).rc = 2#32 := rc_inc_1_eq_2_cl hDrc1
    have hH'decl : H' decl = some { eoD with hdr := lkIncRcN eoD.hdr 1 } := by
      simp [H', H1, LkHeapMap.insert, Ne.symm hnodeNeDecl, LkHeapMap.incAtN, hHdecl]
    have hCtorN : LkTwoZoneCtor H' LkPersistMap.empty node 0 [decl, dyn.head]
        (scalarToBytes i64 fid.hash) :=
      ⟨hn0, hns, Or.inl ⟨eoN, by simp [H', LkHeapMap.insert], heoNTag, heoNOth, rfl⟩⟩
    exact hQ decl H' m11 hext0.1.to_on (fun h => absurd h hdeclNe) fun _ =>
      ⟨node, rfl, hfresh, hnodeNeDecl, hext0, hCtorN, hSt',
        ⟨eoN, by simp [H', LkHeapMap.insert], rfl, rfl⟩,
        ⟨{ eoD with hdr := lkIncRcN eoD.hdr 1 }, hH'decl, hDrc2⟩,
        (fun q hqn hqd => by
          simp only [H', LkHeapMap.insert, hqn, ↓reduceIte]; exact sfaSt_incAtN_ne_cl hqd),
        (fun q o hq hsk => by
          have hqn : q ≠ node := fun heq => by subst heq; rw [hfresh] at hq; cases hq
          simp only [H', LkHeapMap.insert, hqn, ↓reduceIte]; exact sfaSt_stuck_incAtN_cl hq hsk)⟩

private theorem sfcw_lctxMkCdecl_stuck_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs
    R_pin ngPfx ngIdx H R A F Δ lps k m} {fidp bnP dP : BitVec 64} {biW : BitVec 32}
    {fid nm : LkName} {dE : LkExpr} {bi : LkBinderInfo} {A' : VExpr} {uA : VLevel}
    {Q : Post [i64]} {X : XPost}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H R A F Δ lps k m)
    (hfid : LiveNameIn H fidp fid) (hbn : LiveNameIn H bnP nm) (hd : LiveExprIn H dP dE)
    (hfidNeBn : fidp ≠ bnP) (hfidNeD : fidp ≠ dP)
    (hbi : biW = bi.toU8.setWidth 32)
    (hfidFr : LkNameFreshForGen ng fid) (hFresh : vLCtxFreshFVar Δ fid) (hNone : fvSt fid = none)
    (hlc : UnivTcFullCicBase.lkExprLC dE)
    (hcoh : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ dE)
    (htr : TrExprS env lkenv lps Δ dE A')
    (hBu : InBound (uA.eval v))
    (hAT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx A' (.sort uA))
    (hQ : ∀ decl H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (decl = 0#64 →
        (∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H' q = some o) ∧
        SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H' R A F Δ lps k m') →
      (decl ≠ 0#64 → ∃ head',
        let fvSt' := fun id => if id = fid then some (.cdecl dE) else fvSt id
        H head' = none ∧ H decl = none ∧ head' ≠ decl ∧
        LkHeapExt H H' ∧
        LkTwoZoneCtor H' LkPersistMap.empty head' 0 [decl, dyn.head] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H' LkPersistMap.empty decl 0
          [lkBox dyn.numIdx, fidp, bnP, dP] [bi.toU8.toNat.toUInt8] ∧
        LiveNatIn H' (lkBox dyn.numIdx) dyn.numIdx.toNat ∧
        SfAlgLctxStateAt cfg Ψ fvSt' ng { dyn with head := head', numIdx := dyn.numIdx + 1#64 }
          cs R_pin ngPfx ngIdx H' (rcAdd1 R decl) A F (Δ.pushLam (some fid) A') lps k m' ∧
        (∃ eoN, H' head' = some eoN ∧ eoN.hdr.rc = 1#32 ∧ eoN.pay.children = [decl, dyn.head]) ∧
        (∃ eoD, H' decl = some eoD ∧ eoD.hdr.rc = 2#32 ∧
          eoD.pay.children = [lkBox dyn.numIdx, fidp, bnP, dP]) ∧
        (∀ oF, H fidp = some oF → H' fidp = some { oF with hdr := lkIncRcN oF.hdr 1 }) ∧
        (∀ q, q ≠ head' → q ≠ decl → q ≠ fidp → q ≠ bnP → q ≠ dP → H' q = H q) ∧
        (∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H' q = some o)) →
      Q (decl, ()) m') :
    lkLctxMkCdeclExtSpec (cfg.base.rt, cfg.base.tc + 8#64, fidp, bnP, dP, biW, ()) m Q X := by
  have hmSave := hm
  rcases hm with ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  dsimp only [lkLctxMkCdeclExtSpec]
  have hnotBad : ¬ (cfg.base.tc + 8#64 = 0#64 ∨ fidp = 0#64 ∨ bnP = 0#64 ∨ dP = 0#64) := by
    intro h; rcases h with h0 | h1 | h2 | h3
    · exact cfg.base.tc8Ne h0
    · exact liveNameIn_ne_zero_f hfid h1
    · exact liveNameIn_ne_zero_f hbn h2
    · exact liveExprIn_ne_zero_cl hd h3
  rw [ite_eq_right hnotBad]
  have hnumCell : ∃ R0, (cell64 (cfg.base.tc + 8#64 + 8#64) dyn.numIdx ⋆ R0) m := by
    unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hR0⟩ := hnumCell
  refine ⟨dyn.numIdx, R0, hR0, ?_⟩
  by_cases hov : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult dyn.numIdx = true
  · rw [ite_eq_left hov]
    exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (fun _ => ⟨fun _ _ hq _ => hq, hmSave⟩)
      fun h => absurd rfl h
  · rw [ite_eq_right hov]
    have hnumSmall : dyn.numIdx.toNat ≤ lkMaxSmallNat := by
      have hF : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult dyn.numIdx = false :=
        Bool.eq_false_iff.mpr hov
      rw [BitVec.ult_eq_decide] at hF; simp only [decide_eq_false_iff_not, Nat.not_lt] at hF
      exact hF
    refine sfaSt_inc_spec hmSave (liveNameIn_liveObjAt_f hfid) fun m1 hext1 hm1 => ?_
    refine sfaSt_inc_spec hm1 (liveNameIn_liveObjAt_f (liveNameIn_mono hext1.1 hbn))
      fun m2 hext2 hm2 => ?_
    have hext02 : LkHeapExt H ((H.incAtN fidp 1).incAtN bnP 1) := LkHeapExt.trans hext1 hext2
    refine sfaSt_inc_spec hm2 (liveExprIn_liveObjAt_cl (liveExprIn_mono hext02.1 hd))
      fun m3 hext3 hm3 => ?_
    have hext03 : LkHeapExt H (((H.incAtN fidp 1).incAtN bnP 1).incAtN dP 1) :=
      LkHeapExt.trans hext02 hext3
    have hfid3 := liveNameIn_mono hext03.1 hfid
    have hbn3 := liveNameIn_mono hext03.1 hbn
    have hd3 := liveExprIn_mono hext03.1 hd
    refine sfaSt_ldeclMkCdecl_stuck_spec hm3 hfid3 hbn3 hd3 hbi
      fun decl H4 m4 hle34 hSt34 hm4 hdeclOk => ?_
    have hSt04 : ∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H4 q = some o := fun q o hq hsk =>
      hSt34 q o (sfaSt_stuck_incAtN_cl (sfaSt_stuck_incAtN_cl
        (sfaSt_stuck_incAtN_cl hq hsk) hsk) hsk) hsk
    have hR0live : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := fun q hq =>
      hRlive q (by simp only [rcSupp, rcFull] at hq ⊢; omega)
    have hle04 : LkHeapLeOn (sfRcReach cfg H R) H H4 :=
      sfaSt_hle_reach_trans_cl hndH hR0live (fun _ h => h) hext03.1.to_on hle34
    by_cases hd0 : decl = 0#64
    · rw [ite_eq_left hd0]; rw [ite_eq_left hd0] at hm4
      exact hQ 0#64 H4 m4 hle04 (fun _ => ⟨hSt04, hm4⟩) fun h => absurd rfl h
    · rw [ite_eq_right hd0]; rw [ite_eq_right hd0] at hm4
      obtain ⟨hdeclFr3, hext34, hdeclCtor, eoD, hH4decl, hDrc1, hDch, hH4oth⟩ := hdeclOk hd0
      have hext04 : LkHeapExt H H4 := LkHeapExt.trans hext03 hext34
      have hdeclFr0 : H decl = none := by
        cases h0 : H decl with
        | none => rfl
        | some o0 =>
          obtain ⟨o3, ho3, _⟩ := hext03.1 decl o0 trivial h0; rw [hdeclFr3] at ho3; cases ho3
      let fvSt' : SfFVarStore := fun id => if id = fid then some (.cdecl dE) else fvSt id
      have hndV' : VLCtx.FVarsNodup (Δ.pushLam (some fid) A').entries := ⟨hFresh, hndV⟩
      have hcompat' := sfCtxCompatCastB_pushLam_fresh hmE.metaCast.closed hmE.curIdx_lt
        hcompat hndV' hNone
        (fun id d hst hne => hpref id d hst hne [(some fid, .vlam A')] hndV')
        hlc (hcoh [(some fid, .vlam A')] hndV') htr hBu hAT
      have hpref' := sfFVarStorePrefCoh_pushLam (fid := fid) (A' := A') hpref hcoh
      have hvlFr' : LkVLCtxFreshForGen ng (Δ.pushLam (some fid) A') :=
        fun entry hmem id hid => by
          simp only [VLCtx.pushLam, List.mem_cons] at hmem
          rcases hmem with rfl | hrest
          · cases hid; exact hfidFr
          · exact hvlFr entry hrest id hid
      have hstFr' : LkFVarStoreFreshForGen ng fvSt' := fun id d hd' => by
        dsimp only [fvSt'] at hd'; by_cases hid : id = fid
        · subst hid; exact hfidFr
        · rw [ite_eq_right hid] at hd'; exact hstFr id d hd'
      refine sfcw_lctx_push_cons_step hm4 (liveNameIn_mono hext34.1 hfid3) hd0
        ⟨eoD, hH4decl, hDrc1⟩ (sfFVarStore_le_update_fresh hNone) hcompat' hpref' hndV'
        hvlFr' hstFr'
        (fun node eoN hfr4 hn0 hnNs hNtag hNoth hNpay hch4 => by
          have hle4a := lkHeapLe_of_incAtN H4 decl 1
          have hfr4a : (H4.incAtN decl 1) node = none := by
            unfold LkHeapMap.incAtN; rw [hH4decl]
            have hne : node ≠ decl := fun heq => by subst heq; rw [hfr4] at hH4decl; cases hH4decl
            simp [LkHeapMap.insert, hne, hfr4]
          have hle4b := lkHeapLe_of_alloc (obj := eoN) hfr4a
          have hle4ab := LkHeapLe.trans hle4a hle4b
          exact ⟨decl, dyn.head, lkBox dyn.numIdx, fidp, bnP, dP, dyn.numIdx.toNat, fid, nm, dE,
            bi, uA,
            ⟨hn0, hnNs, Or.inl ⟨eoN, by simp [LkHeapMap.insert], hNtag, hNoth, hNpay⟩⟩,
            lkTwoZoneCtor_of_heapLe_cl hle4ab hdeclCtor,
            lkBox_liveNat_f _ hnumSmall,
            liveNameIn_mono hle4ab (liveNameIn_mono hext34.1 hfid3),
            liveNameIn_mono hle4ab (liveNameIn_mono hext34.1 hbn3),
            liveExprIn_mono hle4ab (liveExprIn_mono hext34.1 hd3),
            rfl, hlc, hcoh, htr, hBu, hAT,
            liveVLCtxChainWfCastB_mono_on hle4b (heapClosed_true _) trivial hch4⟩)
        fun res H5 m5 hle45 hOom5 hOk5 => ?_
      have hle05 : LkHeapLeOn (sfRcReach cfg H R) H H5 :=
        sfaSt_hle_reach_trans_cl hndH hR0live (fun _ h => h) hext04.1.to_on hle45
      by_cases hr0 : res = 0#64
      · subst hr0
        exact hQ 0#64 H5 m5 hle05
          (fun _ => ⟨fun q o hq hsk => (hOom5 rfl).1 q o (hSt04 q o hq hsk) hsk, (hOom5 rfl).2⟩)
          fun h => absurd rfl h
      · obtain ⟨node, hresEq, hnodeFr4, hnodeNeDecl, hext45, hCtorN, hSt5,
          ⟨eoN, hH5node, hNrc1, hNch⟩, ⟨eoD2, hH5decl, hDrc2⟩, hH5oth, hStuck45⟩ := hOk5 hr0
        rw [hresEq]
        have hext05 : LkHeapExt H H5 := LkHeapExt.trans hext04 hext45
        have hnodeFr0 : H node = none := by
          cases h0 : H node with
          | none => rfl
          | some o0 =>
            obtain ⟨o4, ho4, _⟩ := hext04.1 node o0 trivial h0; rw [hnodeFr4] at ho4; cases ho4
        have hDch2 : eoD2.pay.children = [lkBox dyn.numIdx, fidp, bnP, dP] := by
          obtain ⟨o5, ho5, hpay5, _⟩ := hext45.1 decl eoD trivial hH4decl
          rw [hH5decl] at ho5; cases ho5; rw [hpay5, hDch]
        have hfid5 : ∀ oF, H fidp = some oF → H5 fidp = some { oF with hdr := lkIncRcN oF.hdr 1 } :=
          fun oF hoF => by
            have hfidNeDecl : fidp ≠ decl := fun heq => by
              subst heq; rw [hdeclFr0] at hoF; cases hoF
            have hfidNeNode : fidp ≠ node := fun heq => by
              subst heq; rw [hnodeFr0] at hoF; cases hoF
            refine (hH5oth fidp hfidNeNode hfidNeDecl).trans ?_
            refine (hH4oth fidp hfidNeDecl).trans ?_
            rw [sfaSt_incAtN_ne_cl hfidNeD, sfaSt_incAtN_ne_cl hfidNeBn]
            simp [LkHeapMap.incAtN, hoF, LkHeapMap.insert]
        exact hQ decl H5 m5 hle05 (fun h => absurd h hd0) fun _ =>
          ⟨node, hnodeFr0, hdeclFr0, hnodeNeDecl, hext05, hCtorN,
            lkTwoZoneCtor_of_heapLe_cl hext45.1 hdeclCtor, lkBox_liveNat_f H5 hnumSmall, hSt5,
            ⟨eoN, hH5node, hNrc1, hNch⟩, ⟨eoD2, hH5decl, hDrc2, hDch2⟩, hfid5,
            (fun q hqn hqd hqf hqb hqdp =>
              (hH5oth q hqn hqd).trans ((hH4oth q hqd).trans
                (by rw [sfaSt_incAtN_ne_cl hqdp, sfaSt_incAtN_ne_cl hqb, sfaSt_incAtN_ne_cl hqf]))),
            fun q o hq hsk =>
              have h3 : (((H.incAtN fidp 1).incAtN bnP 1).incAtN dP 1) q = some o :=
                sfaSt_stuck_incAtN_cl (sfaSt_stuck_incAtN_cl
                  (sfaSt_stuck_incAtN_cl hq hsk) hsk) hsk
              have hqd : q ≠ decl := fun heq => by subst heq; rw [hdeclFr0] at hq; cases hq
              have h4 : H4 q = some o := (hH4oth q hqd).trans h3
              hStuck45 q o h4 hsk⟩

private theorem sfcw_mkCdeclFresh_alg_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng H R A F Δ lps k m}
    {bnP dP : BitVec 64} {biW : BitVec 32} {nm : LkName} {dE : LkExpr} {bi : LkBinderInfo}
    {A' : VExpr} {uA : VLevel} {Q : Post [i64]} {X : XPost}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hst24 : cfg.base.st + 24#64 ≠ 0#64)
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, A, F) Δ lps k m)
    (hbn : LiveNameIn H bnP nm) (hd : LiveExprIn H dP dE) (hbi : biW = bi.toU8.setWidth 32)
    (hlc : UnivTcFullCicBase.lkExprLC dE)
    (hcoh : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ dE)
    (htr : TrExprS env lkenv lps Δ dE A')
    (hBu : InBound (uA.eval v))
    (hAT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx A' (.sort uA))
    (hQ : ∀ fv H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (fv = 0#64 →
        (∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H' q = some o) ∧
        ∃ ng', (ng' = ng ∨ ng' = (lkNgenNextPure ng).2) ∧
          SfAlgLctxInvAt cfg Ψ fvSt ng' H' (R, A, F) Δ lps k m') →
      (fv ≠ 0#64 → ∃ head head' dp idxp fidp ngPfx idx,
        let fid := (lkNgenNextPure ng).1
        let fvSt' := fun id => if id = fid then some (.cdecl dE) else fvSt id
        SfFVarStore.Le fvSt fvSt' ∧
        (∃ R0, (cell64 (cfg.base.tc + 8#64) head ⋆ R0) m) ∧
        (∃ R', (cell64 (cfg.base.tc + 8#64) head' ⋆ R') m') ∧
        LkLctxPushGeom H H' head head' dp fv fidp ngPfx ∧
        LiveNameIn H ngPfx ng.pfx ∧
        SfAlgLctxInvAt cfg Ψ fvSt' (lkNgenNextPure ng).2 H' (rcAdd1 R fv, A, F)
          (Δ.pushLam (some fid) A') lps k m' ∧
        LkTwoZoneCtor H' LkPersistMap.empty head' 0 [dp, head] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H' LkPersistMap.empty dp 0 [idxp, fidp, bnP, dP] [bi.toU8.toNat.toUInt8] ∧
        LiveNatIn H' idxp idx ∧ LiveNameIn H' fidp fid ∧ LiveNameIn H' bnP nm ∧
        LiveExprIn H' dP dE ∧ LiveExprIn H' fv (.fvar fid) ∧
        vLCtxFreshFVar Δ fid ∧
        (∀ avoidP avoid, LiveExprIn H avoidP avoid → lkExprNoFVar fid avoid) ∧
        (∀ sh bs, LiveLamBindersIn LiveExprIn H sh bs head →
          LiveLamBindersIn LiveExprIn H' sh ((fid, nm, dE, bi) :: bs) head')) →
      Q (fv, ()) m') :
    lkLctxMkCdeclFreshExtSpec (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64,
      bnP, dP, biW, ()) m Q X := by
  obtain ⟨dyn, cs, R_pin, ngPfx, ngIdx, hSt0⟩ := SfAlgLctxInvAt.unpack hm
  have hwf0 := hSt0.2.2.1; have hnd0 := hSt0.2.2.2.1
  have hRlive0 := hSt0.2.2.2.2.2.2.2.2.2.1
  have hngPfx0 := hSt0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hngLe0 := hSt0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfvFr0 := hSt0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvlFr0 := hSt0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hstFr0 := hSt0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR0live : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := fun q hq =>
    hRlive0 q (by simp only [rcSupp, rcFull] at hq ⊢; omega)
  dsimp only [lkLctxMkCdeclFreshExtSpec]
  rw [ite_eq_right (fun h => h.elim cfg.base.tc8Ne hst24)]
  refine sfaSt_ngenNext_stuck_spec hSt0 fun fidp H1 m1 hle01 hOom1 hOk1 => ?_
  by_cases hf0 : fidp = 0#64
  · rw [ite_eq_left hf0]
    exact hQ 0#64 H1 m1 hle01 (fun _ => ⟨(hOom1 hf0).1, ng, Or.inl rfl, (hOom1 hf0).2.pack⟩)
      fun h => absurd rfl h
  · rw [ite_eq_right hf0]
    obtain ⟨ngPfx1, ngIdx1, hfidFr0, hext01, hfidNm1, hSt1, eoF, boxK, hH1fid, hFrc1, hFch, hBoxK,
      hNgPfx1Rel, hStuck01⟩ := hOk1 hf0
    have hfidNeBn : fidp ≠ bnP := lkLiveObjAt_ne_of_fresh hfidFr0 (liveNameIn_ne_zero_f hfidNm1)
      (hSt1.2.2.1 fidp eoF hH1fid).2 (liveNameIn_liveObjAt_f hbn) |>.symm
    have hfidNeD : fidp ≠ dP := lkLiveObjAt_ne_of_fresh hfidFr0 (liveNameIn_ne_zero_f hfidNm1)
      (hSt1.2.2.1 fidp eoF hH1fid).2 (liveExprIn_liveObjAt_cl hd) |>.symm
    refine sfaSt_inc_spec hSt1 (liveNameIn_liveObjAt_f hfidNm1) fun m2 hext12 hSt2 => ?_
    have hext02 := LkHeapExt.trans hext01 hext12
    have hH2fid : (H1.incAtN fidp 1) fidp = some { eoF with hdr := lkIncRcN eoF.hdr 1 } := by
      simp [LkHeapMap.incAtN, hH1fid, LkHeapMap.insert]
    have hFrc2 : (lkIncRcN eoF.hdr 1).rc = 2#32 := rc_inc_1_eq_2_cl hFrc1
    refine sfaSt_exprMkFVar_stuck_spec hSt2 (liveNameIn_mono hext12.1 hfidNm1)
      (lkNameFreshForGen_self hngLe0) fun fv H3 m3 hle23 hSt23 hSt3 hfvOk => ?_
    have hSt03 : ∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H3 q = some o := fun q o hq hsk =>
      hSt23 q o (sfaSt_stuck_incAtN_cl (hStuck01 q o hq hsk) hsk) hsk
    have hle03 : LkHeapLeOn (sfRcReach cfg H R) H H3 :=
      sfaSt_hle_reach_trans_cl hnd0 hR0live
        (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hext02.1.to_on hle23
    by_cases hfv0 : fv = 0#64
    · rw [ite_eq_left hfv0]; rw [ite_eq_left hfv0] at hSt3
      refine sfaSt_dec_stuck_spec hSt3 fun _ H4 m4 hle34 hSt34 hSt4 => ?_
      have hle04 := sfaSt_hle_reach_trans_cl hnd0 hR0live (fun _ h => h) hle03 hle34
      exact hQ 0#64 H4 m4 hle04
        (fun _ => ⟨fun q o hq hsk => hSt34 q o (hSt03 q o hq hsk) hsk,
          (lkNgenNextPure ng).2, Or.inr rfl, hSt4.pack⟩)
        fun h => absurd rfl h
    · rw [ite_eq_right hfv0]; rw [ite_eq_right hfv0] at hSt3
      obtain ⟨hfvFr2, hext23, hfvLive3, eoFv, hH3fv, hFvRc1, hFvCh, hH3oth⟩ := hfvOk hfv0
      have hext03 := LkHeapExt.trans hext02 hext23
      have hfvFresh0 : H fv = none := by
        cases h0 : H fv with
        | none => rfl
        | some o0 => obtain ⟨o2, ho2, _⟩ := hext02.1 fv o0 trivial h0; rw [hfvFr2] at ho2; cases ho2
      have hfvNeFid : fv ≠ fidp := fun heq => by
        subst heq; rw [hfvFr2] at hH2fid; cases hH2fid
      have hH3fid : H3 fidp = some { eoF with hdr := lkIncRcN eoF.hdr 1 } :=
        (hH3oth fidp (Ne.symm hfvNeFid)).trans hH2fid
      have hFreshDelta : vLCtxFreshFVar Δ (lkNgenNextPure ng).1 :=
        lkVLCtxFreshForGen_to_fresh hvlFr0
      have hNoneSt : fvSt (lkNgenNextPure ng).1 = none := lkFVarStoreFreshForGen_none_next hstFr0
      refine sfcw_lctxMkCdecl_stuck_spec hmE hSt3
        (liveNameIn_mono hext23.1 (liveNameIn_mono hext12.1 hfidNm1))
        (liveNameIn_mono hext03.1 hbn) (liveExprIn_mono hext03.1 hd)
        hfidNeBn hfidNeD hbi (lkNameFreshForGen_self hngLe0) hFreshDelta hNoneSt hlc hcoh htr hBu
        hAT fun decl H4 m4 hle34 hOom4 hOk4 => ?_
      have hle04 : LkHeapLeOn (sfRcReach cfg H R) H H4 :=
        sfaSt_hle_reach_trans_cl hnd0 hR0live
          (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hext03.1.to_on hle34
      by_cases hd0 : decl = 0#64
      · rw [ite_eq_left hd0]
        obtain ⟨hSt34, hSt4Oom⟩ := hOom4 hd0
        refine sfaSt_dec_stuck_spec hSt4Oom fun _ H5 m5 hle45 hSt45 hSt5 => ?_
        have hle05 := sfaSt_hle_reach_trans_cl hnd0 hR0live
          (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hle04 hle45
        refine sfaSt_dec_stuck_spec hSt5 fun _ H6 m6 hle56 hSt56 hSt6 => ?_
        have hle06 := sfaSt_hle_reach_trans_cl hnd0 hR0live (fun _ h => h) hle05 hle56
        exact hQ 0#64 H6 m6 hle06
          (fun _ => ⟨fun q o hq hsk =>
            hSt56 q o (hSt45 q o (hSt34 q o (hSt03 q o hq hsk) hsk) hsk) hsk,
            (lkNgenNextPure ng).2, Or.inr rfl, hSt6.pack⟩)
          fun h => absurd rfl h
      · rw [ite_eq_right hd0]
        obtain ⟨head', hheadFr3, hdeclFr3, hheadNeDecl, hext34, hCtorHead4, hCtorDecl4, hIdx4,
          hSt4, ⟨eoN, hH4head, hNrc1, hNch⟩, ⟨eoD, hH4decl, hDrc2, hDch⟩, hH4fidFn, hH4oth3,
          hStuck34⟩ := hOk4 hd0
        have hext04 := LkHeapExt.trans hext03 hext34
        have hH4fid := hH4fidFn _ hH3fid
        have hFrc3 : (lkIncRcN (lkIncRcN eoF.hdr 1) 1).rc = 3#32 := rc_inc_2_eq_3_cl hFrc2
        have hDnl : LkDecNonFreeAt H4 decl :=
          Or.inr (Or.inr ⟨eoD, hH4decl, by rw [hDrc2]; decide⟩)
        refine sfaSt_dec_nonfree_spec hSt4 hDnl fun m5 hSt5 => ?_
        let H5 := H4.decSharedAt decl
        have hle45 := lkHeapLe_of_decSharedAt H4 decl
        have hdeclNeFid : decl ≠ fidp := fun heq => by
          subst heq; rw [hdeclFr3] at hH3fid; cases hH3fid
        have hH5fid : H5 fidp = some { eoF with hdr := lkIncRcN (lkIncRcN eoF.hdr 1) 1 } :=
          (sfaSt_decSharedAt_ne_cl (Ne.symm hdeclNeFid)).trans hH4fid
        have hFnl : LkDecNonFreeAt H5 fidp :=
          Or.inr (Or.inr ⟨_, hH5fid, by rw [hFrc3]; decide⟩)
        have hSt5Comm : SfAlgLctxStateAt cfg Ψ
            (fun id => if id = (lkNgenNextPure ng).1 then some (.cdecl dE) else fvSt id)
            (lkNgenNextPure ng).2 { dyn with head := head', numIdx := dyn.numIdx + 1#64 }
            cs R_pin ngPfx1 ngIdx1 H5 (rcAdd1 (rcAdd1 R fv) fidp) A F
            (Δ.pushLam (some (lkNgenNextPure ng).1) A') lps k m5 := by
          have hEq : rcAdd1 (rcAdd1 R fidp) fv = rcAdd1 (rcAdd1 R fv) fidp := rcAdd1_comm R fidp fv
          rwa [hEq] at hSt5
        refine sfaSt_dec_nonfree_spec hSt5Comm hFnl fun m6 hSt6 => ?_
        let H6 := H5.decSharedAt fidp
        have hle56 := lkHeapLe_of_decSharedAt H5 fidp
        have hle46 := LkHeapLe.trans hle45 hle56
        have hheadFr0 : H head' = none := by
          cases h0 : H head' with
          | none => rfl
          | some o0 =>
            obtain ⟨o3, ho3, _⟩ := hext03.1 head' o0 trivial h0; rw [hheadFr3] at ho3; cases ho3
        have hdeclFr0 : H decl = none := by
          cases h0 : H decl with
          | none => rfl
          | some o0 =>
            obtain ⟨o3, ho3, _⟩ := hext03.1 decl o0 trivial h0; rw [hdeclFr3] at ho3; cases ho3
        have hext06 : LkHeapExt H H6 := by
          refine ⟨LkHeapLe.trans hext04.1 hle46, fun q o o' n hq hq' hgt => ?_⟩
          have hqd : q ≠ decl := fun heq => by subst heq; rw [hdeclFr0] at hq; cases hq
          have hqf : q ≠ fidp := fun heq => by subst heq; rw [hfidFr0] at hq; cases hq
          have hEq46 : H6 q = H4 q :=
            (sfaSt_decSharedAt_ne_cl hqf).trans (sfaSt_decSharedAt_ne_cl hqd)
          rw [hEq46] at hq'; exact hext04.2 q o o' n hq hq' hgt
        have hheadNeFv : head' ≠ fv := fun heq => by subst heq; rw [hheadFr3] at hH3fv; cases hH3fv
        have hheadNeFid : head' ≠ fidp := fun heq => by
          subst heq; rw [hheadFr3] at hH3fid; cases hH3fid
        have hdeclNeFv : decl ≠ fv := fun heq => by subst heq; rw [hdeclFr3] at hH3fv; cases hH3fv
        have hH6head : H6 head' = some eoN :=
          (sfaSt_decSharedAt_ne_cl hheadNeFid).trans
            ((sfaSt_decSharedAt_ne_cl hheadNeDecl).trans hH4head)
        have hH6decl : H6 decl = some { eoD with hdr := lkDecRc1 eoD.hdr } :=
          (sfaSt_decSharedAt_ne_cl hdeclNeFid).trans (by
            unfold H5 LkHeapMap.decSharedAt; rw [hH4decl]; simp [LkHeapMap.insert])
        have hDrc1' : (lkDecRc1 eoD.hdr).rc = 1#32 := rc_dec_2_eq_1_cl hDrc2
        have hH6fid : H6 fidp =
            some { eoF with hdr := lkDecRc1 (lkIncRcN (lkIncRcN eoF.hdr 1) 1) } := by
          unfold H6 LkHeapMap.decSharedAt; rw [hH5fid]; simp [LkHeapMap.insert]
        have hFrc2' : (lkDecRc1 (lkIncRcN (lkIncRcN eoF.hdr 1) 1)).rc = 2#32 :=
          rc_dec_3_eq_2_cl hFrc3
        have hCtorHead6 := lkTwoZoneCtor_of_heapLe_cl hle46 hCtorHead4
        have hCtorDecl6 := lkTwoZoneCtor_of_heapLe_cl hle46 hCtorDecl4
        have hIdx6 := liveNatIn_mono hle46 hIdx4
        have hFid6 := liveNameIn_mono (LkHeapLe.trans (LkHeapExt.trans hext12
          (LkHeapExt.trans hext23 hext34)).1 hle46) hfidNm1
        have hBn6 := liveNameIn_mono hext06.1 hbn
        have hD6 := liveExprIn_mono hext06.1 hd
        have hFv6 := liveExprIn_mono (LkHeapLe.trans hext34.1 hle46) hfvLive3
        have hH6fv : ∃ eoFv' scFv, H6 fv = some eoFv' ∧ eoFv'.hdr.rc = 1#32 ∧
            eoFv'.hdr.other.toNat = 1 ∧ eoFv'.pay = .ctor [fidp] scFv := by
          have hfvNeBn : fv ≠ bnP :=
            (lkLiveObjAt_ne_of_fresh hfvFresh0 hfv0 (hSt3.2.2.1 fv eoFv hH3fv).2
              (liveNameIn_liveObjAt_f hbn)).symm
          have hfvNeD : fv ≠ dP :=
            (lkLiveObjAt_ne_of_fresh hfvFresh0 hfv0 (hSt3.2.2.1 fv eoFv hH3fv).2
              (liveExprIn_liveObjAt_cl hd)).symm
          have hH4fv : H4 fv = some eoFv :=
            (hH4oth3 fv (Ne.symm hheadNeFv) (Ne.symm hdeclNeFv) hfvNeFid hfvNeBn hfvNeD).trans hH3fv
          have hH6fvEq : H6 fv = some eoFv := (sfaSt_decSharedAt_ne_cl hfvNeFid).trans
            ((sfaSt_decSharedAt_ne_cl (Ne.symm hdeclNeFv)).trans hH4fv)
          rcases hFv6 with ⟨fp', hcFv, _⟩
          obtain ⟨hothFv, hpayFv⟩ := ctor_other_pay_of_some_cl hH6fvEq hcFv
          have hfpEq : fp' = fidp := by
            rw [hpayFv] at hFvCh; dsimp only [LkObjPayload.children] at hFvCh
            injection hFvCh
          subst hfpEq
          exact ⟨eoFv, _, hH6fvEq, hFvRc1, hothFv, hpayFv⟩
        have hStuck06 : ∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H6 q = some o :=
          fun q o hq hsk =>
            have h1 := hStuck01 q o hq hsk
            have h2 := sfaSt_stuck_incAtN_cl h1 hsk
            have hqf : q ≠ fv := fun heq => by subst heq; rw [hfvFresh0] at hq; cases hq
            have h3 := (hH3oth q hqf).trans h2
            have h4 := hStuck34 q o h3 hsk
            sfaSt_stuck_decSharedAt_cl (sfaSt_stuck_decSharedAt_cl h4 hsk) hsk
        obtain ⟨hothH6, hpayH6⟩ := ctor_other_pay_of_some_cl hH6head hCtorHead6
        obtain ⟨hothD6, hpayD6⟩ := ctor_other_pay_of_some_cl hH6decl hCtorDecl6
        obtain ⟨scF6, hothF6, hpayF6⟩ := liveName_ctor2_of_children_cl hSt6.2.2.1 hH6fid hFid6 hFch
        have hGeom : LkLctxPushGeom H H6 dyn.head head' decl fv fidp ngPfx :=
          { ext := hext06, headFresh := hheadFr0, dpFresh := hdeclFr0, fvFresh := hfvFresh0,
            fidFresh := hfidFr0, headNeDp := hheadNeDecl, headNeFv := hheadNeFv,
            headNeFid := hheadNeFid, dpNeFv := hdeclNeFv, dpNeFid := hdeclNeFid,
            fvNeFid := hfvNeFid,
            headObj := ⟨eoN, _, hH6head, hNrc1, hothH6, hpayH6⟩,
            dpObj := ⟨{ eoD with hdr := lkDecRc1 eoD.hdr }, lkBox dyn.numIdx, [bnP, dP], _,
              hH6decl, hDrc1', hothD6, hpayD6, lkBox_isTaggedScalar_f dyn.numIdx, fun c hc => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl
                · rcases liveNameIn_liveObjAt_f hbn with h0 | hsc | ⟨oc, hoc⟩
                  · exact False.elim (liveNameIn_ne_zero_f hbn h0)
                  · exact Or.inl hsc
                  · exact Or.inr ⟨oc, hoc⟩
                · rcases liveExprIn_liveObjAt_cl hd with h0 | hsc | ⟨oc, hoc⟩
                  · exact False.elim (liveExprIn_ne_zero_cl hd h0)
                  · exact Or.inl hsc
                  · exact Or.inr ⟨oc, hoc⟩⟩,
            fvObj := hH6fv,
            fidObj := ⟨{ eoF with hdr := lkDecRc1 (lkIncRcN (lkIncRcN eoF.hdr 1) 1) },
              ngPfx1, boxK, scF6, hH6fid, hFrc2', hothF6, hpayF6, hBoxK,
              hNgPfx1Rel.imp id fun ⟨hnpFr0, hnpNeF, onp, boxM, hH1np, _, hnpCh, hBoxM⟩ => by
                have hnpNeFv : ngPfx1 ≠ fv := fun heq => by
                  subst heq; obtain ⟨o2, ho2, _⟩ := hext12.1 ngPfx1 onp trivial hH1np
                  rw [hfvFr2] at ho2; cases ho2
                have hnpNeDecl : ngPfx1 ≠ decl := fun heq => by
                  subst heq; obtain ⟨o3, ho3, _⟩ := (LkHeapExt.trans hext12 hext23).1 ngPfx1 onp
                    trivial hH1np; rw [hdeclFr3] at ho3; cases ho3
                have hnpNeHead : ngPfx1 ≠ head' := fun heq => by
                  subst heq; obtain ⟨o3, ho3, _⟩ := (LkHeapExt.trans hext12 hext23).1 ngPfx1 onp
                    trivial hH1np; rw [hheadFr3] at ho3; cases ho3
                obtain ⟨onp6, hH6np, hpay6, _⟩ :=
                  (LkHeapLe.trans (LkHeapExt.trans hext12 (LkHeapExt.trans hext23 hext34)).1
                    hle46) ngPfx1 onp trivial hH1np
                have hNpNm6 := hSt6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                obtain ⟨scM, hothM, hpayM⟩ := liveName_ctor2_of_children_cl hSt6.2.2.1 hH6np hNpNm6
                  (hpay6 ▸ hnpCh)
                exact ⟨hnpFr0, hnpNeHead, hnpNeDecl, hnpNeFv, hnpNeF,
                  onp6, boxM, scM, hH6np, hothM, hpayM, hBoxM⟩⟩,
            oldStuck := hStuck06 }
        exact hQ fv H6 m6 hext06.1.to_on (fun h => absurd h hfv0) fun _ =>
          ⟨dyn.head, head', decl, lkBox dyn.numIdx, fidp, ngPfx, dyn.numIdx.toNat,
            sfFVarStore_le_update_fresh hNoneSt,
            (by have hm0 := hSt0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                unfold lkTypeCheckerMem lkLocalCtxMem at hm0; exact ⟨_, by fperm hm0⟩),
            (by have hm6 := hSt6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                unfold lkTypeCheckerMem lkLocalCtxMem at hm6; exact ⟨_, by fperm hm6⟩),
            hGeom, hngPfx0, hSt6.pack,
            hCtorHead6, hCtorDecl6, hIdx6, hFid6, hBn6, hD6, hFv6, hFreshDelta,
            (fun avoidP avoid hav => hfvFr0 avoidP avoid hav 0),
            (fun sh bs hbs => ⟨decl, dyn.head, lkBox dyn.numIdx, fidp, bnP, dP, dyn.numIdx.toNat,
              hCtorHead6, hCtorDecl6, hIdx6, hFid6, hBn6, hD6,
              liveLamBindersIn_mono_on (S := fun _ => True) hext06.1.to_on (heapClosed_true H)
                (fun _ _ _ he => liveExprIn_mono hext06.1 he) trivial hbs⟩)⟩

public section

/-! ## 1. Self-Closed `sfCtxWf_mkCdeclFresh_ok` from `TcCastMeta` (`0` `SfUnifiedCicMeta`!) -/

/-- **Struct 8/15 (`sfCtxWf_mkCdeclFresh_ok`, `0` `SfUnifiedCicMeta`!):**
Real compiled `lk_lctx_mk_cdecl_fresh` directly on **`SfStrictCtxWfLctxInvH`** inside
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`) from **`TcCastMeta`** alone — automatically updating
`CtxWfCastB` on `(Δ.pushLam (some fid) d').toVCtx = d' :: Δ.toVCtx` via `.cons hBu hAT`! -/
theorem sfCtxWf_mkCdeclFresh_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt ng H R Fr S Δ lps k cur bn nmN bd bi dE d' u m} {biE : LkBinderInfo} {Q : Post [i64]}
    (hmE : TcCastMeta InBound bud env oc lkenv) (hst24 : cfg.base.st + 24#64 ≠ 0#64)
    (hm : SfStrictCtxWfLctxInvH cfg Ψ fvSt ng H R Fr Δ lps k m)
    (hcur : ∃ Rcur, (cell64 (cfg.base.tc + 8#64) cur ⋆ Rcur) m)
    (hStuck : LkAllStuck H) (hfpS : UnivTcDefEqDeltaWpBase.LiveFootprint H S) (hScur : S cur)
    (hbn : LiveNameIn H bn nmN) (hd : LiveExprIn H bd dE) (hbi : bi = biE.toU8.setWidth 32)
    (hlc : UnivTcFullCicBase.lkExprLC dE)
    (hcoh : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ dE)
    (htr : TrExprS env lkenv lps Δ dE d') (hBu : InBound (u.eval v))
    (hAT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx d' (.sort u))
    (hQ : ∀ fv H' m', BorrowStepH S H H' →
      ((fv = 0#64 ∧ ∃ ng', (ng' = ng ∨ ng' = (lkNgenNextPure ng).2) ∧
          SfStrictCtxWfLctxInvH cfg Ψ fvSt ng' H' R ⟨Fr.tcFr, none⟩ Δ lps k m') ∨
       (fv ≠ 0#64 ∧ FreshOwnedH H H' S fv ∧
         ∃ cur' R' fid, (cell64 (cfg.base.tc + 8#64) cur' ⋆ R') m' ∧ LkLiveObjAtH H' cur' ∧
           HeapReach H' (fun p => p = cur') cur ∧
           (cur' = cur ∨ ¬ HeapReach H' (fun p => S p ∨ p = fv) cur') ∧
           LkLctxPushBagSafeH H' S cur cur' fv ∧
           vLCtxFreshFVar Δ fid ∧ LiveExprIn H' fv (.fvar fid) ∧
           SfStrictCtxWfLctxInvH cfg Ψ
             (fun id => if id = fid then some (.cdecl dE) else fvSt id)
             (lkNgenNextPure ng).2 H' (rcAdd1 R fv)
             ⟨Fr.tcFr, none⟩ (Δ.pushLam (some fid) d') lps k m')) → Q (fv, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64, bn, bd, bi, ()) m Q
      (fun _ _ _ _ => False) := by
  have hndH := hm.1.1.to_noDangling
  have hShead : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → S h := by
    intro h ⟨R0, h0⟩
    obtain ⟨Rcur, hc⟩ := hcur
    have heq : h = cur := Option.some.inj ((loadVal_cell64 h0).symm.trans (loadVal_cell64 hc))
    exact heq ▸ hScur
  apply (sfFullCompiledTcEnv_algLctx Ψ).1
  refine sfcw_mkCdeclFresh_alg_ok hmE hst24 hm.1.1 hbn hd hbi hlc hcoh htr hBu hAT
    fun fv H' m' _ hOom hOk => ?_
  by_cases hfv0 : fv = 0#64
  · obtain ⟨hStPres, ng', hng', hInv'⟩ := hOom hfv0
    have hext : LkHeapExt H H' :=
      ⟨fun q o _ hq => ⟨o, hStPres q o hq (hStuck q o trivial hq), rfl, rfl, rfl, rfl⟩,
       fun q o o' _ hq hq' hgt => by
         rw [hStPres q o hq (hStuck q o trivial hq)] at hq'; cases hq'; exact hgt⟩
    exact hQ fv H' m' (borrowStepH_of_heapExt hext)
      (Or.inl ⟨hfv0, ng', hng', .of_strict ⟨hInv', fun _ h => by cases h⟩⟩)
  · obtain ⟨head, head', dp, idxp, fidp, ngPfx, idx, _, hmHead, hmHead', hG, hNgPfx, hInv',
      _, _, _, _, _, _, hFv', hFr, _, _⟩ := hOk hfv0
    obtain ⟨R0, h0⟩ := hmHead; obtain ⟨R', h'⟩ := hmHead'
    obtain ⟨Rcur, hc⟩ := hcur
    have heq : head = cur := Option.some.inj ((loadVal_cell64 h0).symm.trans (loadVal_cell64 hc))
    subst heq
    obtain ⟨hBor, _, _, hFrFv, _⟩ := lkLctxPushGeom_to_scopeExtPosH_S hndH hInv'.to_heapWf
      hStuck hfpS hScur hG (liveNameIn_liveObjAt_f hNgPfx)
    obtain ⟨hBagSafe, hReachHead, hNotReachHead'⟩ := lkLctxPushGeom_to_pushBagSafeH hndH
      hInv'.to_heapWf hStuck hfpS hScur hG (liveNameIn_liveObjAt_f hNgPfx)
    have hLiveHead' : LkLiveObjAtH H' head' :=
      let ⟨eoH, _, hH'h, _⟩ := hG.headObj; Or.inr (Or.inr ⟨eoH, hH'h⟩)
    exact hQ fv H' m' hBor
      (Or.inr ⟨hfv0, hFrFv, head', R', (lkNgenNextPure ng).1, h', hLiveHead', hReachHead,
        Or.inr hNotReachHead', hBagSafe, hFr, hFv',
        .of_strict ⟨hInv', fun _ h => by cases h⟩⟩)

end

/-! ## 2. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfCtxWf_mkCdeclFresh_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfStrictLctx
