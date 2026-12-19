/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Real-C0 `lk_lctx_mk_{c,l}decl_fresh` on `LkTwoZoneExtInv` + `LkRcInv`
(`SingleFile/UnivAlgLctxWpFresh`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) discharge of Wave-E3 Targets **1 & 2**
directly against their REAL compiled C0 bodies in `lkSfRtLiveMod` / `lkSfFullMod` (ZERO mocks, ZERO
`Env.override` shadowing!):

1. **`SfAlgLctxStateAt` Transitions (`sfaSt_exprMkFVar_spec`, `sfaSt_ldeclMk{C,L}decl_spec`,
   `sfaSt_lctxMk{C,L}decl_spec`):** Exact `LkRcInv` + `LkTwoZoneExtInv` + `LiveVLCtxChainWfCastB` +
   `SfCtxCompatCastB` + `SfFVarStorePrefCoh` + `LkHeapFVarsFreshForGen` transitions with OOM safety.
2. **Target 1 (`sfa_mkCdeclFresh_ok`, `sfa_mkCdeclFresh_wp`):** REAL compiled
   `lk_lctx_mk_cdecl_fresh.body` returning exact `LkLctxPushGeom`, `SfFVarStore.Le`,
   `LiveVLCtxChainWfCastB` extension (`Δ.pushLam`), `LiveLamBindersIn` extension, `vLCtxFreshFVar`,
   and `∀ avoidP avoid, LiveExprIn H avoidP avoid → lkExprNoFVar fid avoid`!
3. **Target 2 (`sfa_mkLdeclFresh_ok`, `sfa_mkLdeclFresh_wp`):** REAL compiled
   `lk_lctx_mk_ldecl_fresh.body` with the same exact guarantees for `Δ.pushLet`/`LiveLetBindersIn`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFresh

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
  hiding u64VecMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgLctxWpFresh leaked arch imports: {arch.toList}"

private theorem liveExprIn_liveObjAt_fr {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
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

private theorem liveExprIn_ne_zero_fr {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : p ≠ 0#64 := (liveExpr_ptr_props he).1

private theorem bv64_off0_u (p : BitVec 64) :
    p + 8#64 + (0#32 : BitVec 32).setWidth 64 <<< 3 = p + 8#64 := by
  rw [show (0#32 : BitVec 32).setWidth 64 <<< 3 = 0#64 from rfl, BitVec.add_zero]
private theorem bv64_off1_u (p : BitVec 64) :
    p + 8#64 + (1#32 : BitVec 32).setWidth 64 <<< 3 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
private theorem bv64_off2_u (p : BitVec 64) :
    p + 8#64 + (2#32 : BitVec 32).setWidth 64 <<< 3 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
private theorem bv64_off3_u (p : BitVec 64) :
    p + 8#64 + (3#32 : BitVec 32).setWidth 64 <<< 3 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
private theorem bv64_off4_u (p : BitVec 64) :
    p + 8#64 + (4#32 : BitVec 32).setWidth 64 <<< 3 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
private theorem bv64_sc16_u (p : BitVec 64) :
    p + 8#64 + (16#32 : BitVec 32).setWidth 64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
private theorem bv64_sc32_u (p : BitVec 64) :
    p + 8#64 + (32#32 : BitVec 32).setWidth 64 = p + 40#64 := by rw [BitVec.add_assoc]; rfl

private theorem lkCtorRegion_split8_fr {p : BitVec 64} {off cap : Nat} {F : Mem 64 → Prop}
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

private theorem rc_inc_1_eq_2 {h : LeanObjHdr} (h1 : h.rc = 1#32) :
    (lkIncRcN h 1).rc = 2#32 := by
  unfold lkIncRcN; rw [h1, ite_eq_right (by decide), ite_eq_left (by decide),
    ite_eq_left (by decide)]; rfl

private theorem rc_inc_2_eq_3 {h : LeanObjHdr} (h2 : h.rc = 2#32) :
    (lkIncRcN h 1).rc = 3#32 := by
  unfold lkIncRcN; rw [h2, ite_eq_right (by decide), ite_eq_left (by decide),
    ite_eq_left (by decide)]; rfl

private theorem rc_dec_2_eq_1 {h : LeanObjHdr} (h2 : h.rc = 2#32) :
    (lkDecRc1 h).rc = 1#32 := by
  unfold lkDecRc1; rw [h2, ite_eq_left (by decide)]; rfl

private theorem rc_dec_3_eq_2 {h : LeanObjHdr} (h3 : h.rc = 3#32) :
    (lkDecRc1 h).rc = 2#32 := by
  unfold lkDecRc1; rw [h3, ite_eq_left (by decide)]; rfl

private theorem list_count_cons_eq (q x : BitVec 64) (xs : List (BitVec 64)) :
    (x :: xs).count q = (if q = x then 1 else 0) + xs.count q := by
  by_cases h : q = x
  · subst h; simp [Nat.add_comm]
  · simp [h, Ne.symm h]

private theorem lkTwoZoneCtor_of_heapLe {H1 H2 : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} (hle : H1 ⊆_heap H2)
    (h : LkTwoZoneCtor H1 LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H2 LkPersistMap.empty p tag objs sc := by
  rcases h with ⟨hp0, hpns, ⟨o, ho, ht, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨o', ho', hp', ht', ho2, _⟩ := hle p o trivial ho
    exact ⟨hp0, hpns, Or.inl ⟨o', ho', ht'.symm ▸ ht, ho2.symm ▸ hoth, hp'.symm ▸ hpay⟩⟩
  · cases hp

private theorem ctor_other_pay_of_some {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {eo : LkHeapObj}
    (ho : H p = some eo) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    eo.hdr.other.toNat = objs.length ∧ eo.pay = .ctor objs sc := by
  rcases hc with ⟨_, _, ⟨o', ho', _, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · rw [ho] at ho'; cases ho'; exact ⟨hoth, hpay⟩
  · cases hp

private theorem liveName_ctor2_of_children {H : LkHeapMap} {p a b : BitVec 64} {nm : LkName}
    {eo : LkHeapObj} (hwf : LkHeapWf H) (ho : H p = some eo) (hnm : LiveNameIn H p nm)
    (hch : eo.pay.children = [a, b]) :
    ∃ sc, eo.hdr.other.toNat = 2 ∧ eo.pay = .ctor [a, b] sc := by
  cases nm with
  | anonymous =>
    dsimp only [LiveNameIn, LkName.Realizes] at hnm
    have hns := (hwf p eo ho).2; rw [hnm] at hns; exact absurd hns (by decide)
  | str _ _ =>
    rcases hnm with ⟨c0, c1, hc, _, _⟩
    obtain ⟨hoth, hpay⟩ := ctor_other_pay_of_some ho hc
    rw [hpay] at hch; dsimp only [LkObjPayload.children] at hch
    injection hch with h0 h1; injection h1 with h2 _; subst h0; subst h2
    exact ⟨_, hoth, hpay⟩
  | num _ _ =>
    rcases hnm with ⟨c0, c1, hc, _, _⟩
    obtain ⟨hoth, hpay⟩ := ctor_other_pay_of_some ho hc
    rw [hpay] at hch; dsimp only [LkObjPayload.children] at hch
    injection hch with h0 h1; injection h1 with h2 _; subst h0; subst h2
    exact ⟨_, hoth, hpay⟩

private theorem sfaSt_stuck_incAtN {H : LkHeapMap} {o : BitVec 64}
    {q : BitVec 64} {eo : LkHeapObj} (hq : H q = some eo) (hsk : eo.hdr.rc = lkRcStuckSt) :
    (H.incAtN o 1) q = some eo := by
  unfold LkHeapMap.incAtN; cases ho : H o with
  | none => exact hq
  | some oo =>
    by_cases hqo : q = o
    · subst hqo; rw [ho] at hq; cases hq; simp [LkHeapMap.insert, lkIncRcN_stuck_f eo.hdr 1 hsk]
    · simp [LkHeapMap.insert, hqo, hq]

private theorem sfaSt_stuck_decSharedAt {H : LkHeapMap} {o : BitVec 64}
    {q : BitVec 64} {eo : LkHeapObj} (hq : H q = some eo) (hsk : eo.hdr.rc = lkRcStuckSt) :
    (H.decSharedAt o) q = some eo := by
  unfold LkHeapMap.decSharedAt; cases ho : H o with
  | none => exact hq
  | some oo =>
    by_cases hqo : q = o
    · subst hqo; rw [ho] at hq; cases hq; simp [LkHeapMap.insert, lkDecRc1_stuck_f eo.hdr hsk]
    · simp [LkHeapMap.insert, hqo, hq]

private theorem sfaSt_decSharedAt_ne {H : LkHeapMap} {o q : BitVec 64} (hne : q ≠ o) :
    (H.decSharedAt o) q = H q := by
  unfold LkHeapMap.decSharedAt; cases H o with
  | none => rfl
  | some _ => simp [LkHeapMap.insert, hne]

private theorem sfaSt_incAtN_ne {H : LkHeapMap} {o q : BitVec 64} (hne : q ≠ o) :
    (H.incAtN o 1) q = H q := by
  unfold LkHeapMap.incAtN; cases H o with
  | none => rfl
  | some _ => simp [LkHeapMap.insert, hne]

private theorem sfaSt_hle_reach_trans {InBound bud env oc lkenv v okV}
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

/-- Frame-polymorphic in-place update of a `(num_objs = 2, scalar_sz = 8)` ctor payload inside
`LkTwoZoneExtInv` (for initializing `node` after `lk_inc(decl)` in `lk_lctx_mk_{c,l}decl`). -/
private theorem lkTwoZoneExt_update_ctor2_u64_fr {rt p a0 a1 k0 : BitVec 64} {hdr : LeanObjHdr}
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
  dsimp only [LkZoneCoreData.mem] at hmW
  rw [hsplit] at hmW
  unfold LkHeapObj.atPtr at hmW; dsimp only at hmW
  rw [ctor_pay_atPtr_2_u64] at hmW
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

public section

/-! ## 1. `SfAlgLctxStateAt` Transitions (`expr_mk_fvar`, `ldecl_mk_*`, `lctx_mk_*`) -/

/-- Exact `lk_expr_mk_fvar(rt, fidp)` transition also exposing exact stuck-object preservation! -/
theorem sfaSt_exprMkFVar_stuck_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin
    ngPfx ngIdx H R A F Δ lps k m} {fidp : BitVec 64} {fid : LkName} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H (rcAdd1 R fidp) A F Δ lps k m)
    (hfid : LiveNameIn H fidp fid) (hfidFr : LkNameFreshForGen ng fid)
    (hQ : ∀ fv H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H' q = some o) →
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H'
        (if fv = 0#64 then R else rcAdd1 R fv) A F Δ lps k m' →
      (fv ≠ 0#64 → H fv = none ∧ LkHeapExt H H' ∧ LiveExprIn H' fv (.fvar fid) ∧
        ∃ eo, H' fv = some eo ∧ eo.hdr.rc = 1#32 ∧ eo.pay.children = [fidp] ∧
          ∀ q, q ≠ fv → H' q = H q) →
      Q (fv, ()) m') :
    lkExprMkFVarExtSpec (cfg.base.rt, fidp, ()) m Q X := by
  have hinv := hm.pack.to_liveHeapInv
  have hfidAt := liveNameIn_hashAt_f hinv hfid
  rcases hm with ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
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
  refine ⟨fid.hash, regs, live, rm, R0, hfidAt, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    have hm1St : SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H (rcAdd1 R fidp) A F
        Δ lps k m1 :=
      ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat, hpref, hndV,
        hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr,
        by dsimp only [Frest] at hm1Ext; fperm hm1Ext⟩
    exact sfaSt_dec_stuck_spec hm1St fun _ H1 m2 hle1 hSt1 hm2St =>
      hQ 0#64 H1 m2 hle1 hSt1 (by rw [ite_eq_left rfl]; exact hm2St) fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hns, h24, hcapEq, hliveNone, hm'⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    have hDataEq : lkExprFVarData fid.hash = (LkExpr.fvar fid).data := lkExprFVarData_eq_data fid
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 1 1 8, cap := cap,
        pay := .ctor [fidp] (scalarToBytes i64 (LkExpr.fvar fid).data) }
    obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
      lkCtorObj_wf_cs_lctx 1 [fidp] (scalarToBytes i64 (LkExpr.fvar fid).data) cap
        (by decide) (by simp [lkMaxCtorNumObjs]) (by rw [scalarToBytes_length]; decide)
        (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl];
            simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h24)
        hcapLt
        (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl];
            simp [lkCtorAlignedSize, lkCtorRawSize, lkAlign8])
    have hm'Pay : (MultiHeapInv cfg.base.rt regs' (live.insert p cap) ⋆
        lkRtMetaMem cfg.base.rt
          { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [ctor_pay_atPtr_1_u64, ← hDataEq]; fperm hm'
    obtain ⟨hfresh, hm'Ext⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hns heoRc
      hliveNone heoWf rfl hm'Pay
    let R_tot : BitVec 64 → Nat :=
      fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env R q
    have hRtotLive : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
      hRlive q (by simp only [rcSupp, rcFull, rcAdd1, R_tot] at hq ⊢; omega)
    have hfidLive : LkLiveObjAtH H fidp := liveNameIn_liveObjAt_f hfid
    have hfidNe : fidp ≠ p := lkLiveObjAt_ne_of_fresh hfresh hp0 hns hfidLive
    obtain ⟨addrs, hacc⟩ := hrc
    have haccP : LkRcAcc H addrs (rcAddList R_tot [fidp]) := by
      refine ⟨hacc.1, hacc.2.1, fun q o hq => ?_⟩
      have hcnt : [fidp].count q = (if q = fidp then 1 else 0) := by
        by_cases hqf : q = fidp
        · subst hqf; simp
        · simp [hqf, Ne.symm hqf]
      have hEq : rcAddList R_tot [fidp] q =
          (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
          rcFull cfg.R_env (rcAdd1 R fidp) q := by
        simp only [rcAddList, R_tot, rcFull, rcAdd1, hcnt]; omega
      rw [hEq]; exact hacc.2.2 q o hq
    have hrcP : LkRcInv (H.insert p eo) (rcAdd1 R_tot p) :=
      ⟨p :: addrs, lkRcAcc_alloc_steal_list haccP hndH hRtotLive hp0 hns hfresh rfl rfl
        fun c hc => by simp at hc; subst hc; exact hfidNe⟩
    have hsumP : (fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env (rcAdd1 R p) q) = rcAdd1 R_tot p := by
      funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
    have hle := lkHeapLe_of_alloc (obj := eo) hfresh
    have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
      hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
        let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
    have hRlive' : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + rcUnit ngPfx r +
        sfTcCachesMapRc cs r + R_pin r) + rcFull cfg.R_env (rcAdd1 R p) r) q →
        LkLiveObjAtH (H.insert p eo) q := by
      intro q hq; rw [hsumP] at hq; unfold rcSupp rcAdd1 at hq
      by_cases hqp : q = p
      · subst hqp; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
      · rw [ite_eq_right hqp, Nat.add_zero] at hq; exact hup q (hRtotLive q hq)
    have hFv : LiveExprIn (H.insert p eo) p (.fvar fid) :=
      ⟨fidp, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveNameIn_mono hle hfid⟩
    obtain ⟨hext, hSt'⟩ := sfaSt_repack_insert_expr hFr hdisj hwfH hndH htc hmpz hmpzB hcs0
      hfresh hp0 hns (fun _ _ _ _ _ hc => by cases hc)
      (fun c hc => by simp only [LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc; subst hc; exact hfidLive)
      heoCs hFv (by simp [lkMDataDepth]) trivial
      (fun j => fun heq => hfidFr j heq)
      (hsumP.symm ▸ hrcP) hRlive'
      (fun q hq => hRtotLive q (by simp only [rcSupp, rcFull, R_tot] at hq ⊢; omega))
      hcs hfl hcompat hpref hndV hch hlp hrlp hngPfx hngIdx hngLe hfvFr hvlFr hstFr
      (by dsimp only [Frest] at hm'Ext; fperm hm'Ext)
    exact hQ p (H.insert p eo) m' hle.to_on
      (fun q o0 hq _ => by
        have hqp : q ≠ p := fun heq => by subst heq; rw [hfresh] at hq; cases hq
        simp [LkHeapMap.insert, hqp, hq])
      (by rw [ite_eq_right hp0]; exact hSt') fun _ =>
      ⟨hfresh, hext, hFv, eo, by simp [LkHeapMap.insert], rfl, rfl, fun q hq => by
        simp [LkHeapMap.insert, hq]⟩

theorem sfaSt_exprMkFVar_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin ngPfx
    ngIdx H R A F Δ lps k m} {fidp : BitVec 64} {fid : LkName} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H (rcAdd1 R fidp) A F Δ lps k m)
    (hfid : LiveNameIn H fidp fid) (hfidFr : LkNameFreshForGen ng fid)
    (hQ : ∀ fv H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H'
        (if fv = 0#64 then R else rcAdd1 R fv) A F Δ lps k m' →
      (fv ≠ 0#64 → H fv = none ∧ LkHeapExt H H' ∧ LiveExprIn H' fv (.fvar fid) ∧
        ∃ eo, H' fv = some eo ∧ eo.hdr.rc = 1#32 ∧ eo.pay.children = [fidp] ∧
          ∀ q, q ≠ fv → H' q = H q) →
      Q (fv, ()) m') :
    lkExprMkFVarExtSpec (cfg.base.rt, fidp, ()) m Q X :=
  sfaSt_exprMkFVar_stuck_spec hm hfid hfidFr fun fv H' m' hle _ hm' hok => hQ fv H' m' hle hm' hok

/-- Exact `lk_ldecl_mk_cdecl(rt, lkBox idx, fidp, uname, ty, bi)` transition also exposing exact
stuck-object preservation! -/
theorem sfaSt_ldeclMkCdecl_stuck_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin
    ngPfx ngIdx H R A F Δ lps k m} {idxBv fidp uname ty : BitVec 64} {biW : BitVec 32}
    {fid un : LkName} {tyE : LkExpr} {bi : LkBinderInfo} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H (rcAdd1 (rcAdd1 (rcAdd1 R fidp) uname) ty) A F Δ lps k m)
    (hfid : LiveNameIn H fidp fid) (hun : LiveNameIn H uname un) (hty : LiveExprIn H ty tyE)
    (hbi : biW = bi.toU8.setWidth 32)
    (hQ : ∀ d H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H' q = some o) →
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H'
        (if d = 0#64 then R else rcAdd1 R d) A F Δ lps k m' →
      (d ≠ 0#64 → H d = none ∧ LkHeapExt H H' ∧
        LkTwoZoneCtor H' LkPersistMap.empty d 0 [lkBox idxBv, fidp, uname, ty]
          [bi.toU8.toNat.toUInt8] ∧
        ∃ eo, H' d = some eo ∧ eo.hdr.rc = 1#32 ∧
          eo.pay.children = [lkBox idxBv, fidp, uname, ty] ∧
          ∀ q, q ≠ d → H' q = H q) →
      Q (d, ()) m') :
    lkLdeclMkCdeclExtSpec (cfg.base.rt, lkBox idxBv, fidp, uname, ty, biW, ()) m Q X := by
  rcases hm with ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  dsimp only [lkLdeclMkCdeclExtSpec, lkAllocCtorRegionSpec]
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
  refine ⟨regs, live, rm, R0, hmU, fun o m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, hgeom, ho0, hal, hns, h48, _, _, _, hpCap, hliveNone, hm1⟩
  · rw [ite_eq_left rfl]
    have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    have hm1St : SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H
        (rcAdd1 (rcAdd1 (rcAdd1 R fidp) uname) ty) A F Δ lps k m1 :=
      ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat, hpref, hndV,
        hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr,
        by dsimp only [Frest] at hm1Ext; fperm hm1Ext⟩
    refine dec_ext_scalar_f (lkBox_isTaggedScalar_f idxBv) m1 _ _ ?_
    have hcomm1 : rcAdd1 (rcAdd1 (rcAdd1 R fidp) uname) ty =
        rcAdd1 (rcAdd1 (rcAdd1 R ty) uname) fidp := by funext q; simp only [rcAdd1]; omega
    refine sfaSt_dec_stuck_spec (hcomm1 ▸ hm1St) fun _ H2 m2 hle12 hSt12 hm2St => ?_
    refine sfaSt_dec_stuck_spec hm2St fun _ H3 m3 hle23 hSt23 hm3St => ?_
    refine sfaSt_dec_stuck_spec hm3St fun _ H4 m4 hle34 hSt34 hm4St => ?_
    have hR0live : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := fun q hq =>
      hRlive q (by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)
    have hle02 : LkHeapLeOn (sfRcReach cfg H R) H H2 :=
      LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hle12
    have hle03 : LkHeapLeOn (sfRcReach cfg H R) H H3 :=
      sfaSt_hle_reach_trans hndH hR0live
        (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hle02 hle23
    have hle04 : LkHeapLeOn (sfRcReach cfg H R) H H4 :=
      sfaSt_hle_reach_trans hndH hR0live (fun _ h => h) hle03 hle34
    exact hQ 0#64 H4 m4 hle04
      (fun q o hq hsk => hSt34 q o (hSt23 q o (hSt12 q o hq hsk) hsk) hsk)
      (by rw [ite_eq_left rfl]; exact hm4St) fun h => absurd rfl h
  · rw [ite_eq_right ho0]
    have h48' : 48 ≤ cap := by
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h48
    have hcapLt : cap ≤ 2 ^ 64 := by omega
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl,
      show (4#32 : BitVec 32).toNat = 4 from rfl, show (1#32 : BitVec 32).toNat = 1 from rfl,
      List.replicate, array64_cons, array64_nil, sep_emp,
      show o + 8#64 + 8 = o + 16#64 by rw [BitVec.add_assoc]; rfl,
      show o + 16#64 + 8 = o + 24#64 by rw [BitVec.add_assoc]; rfl,
      show o + 24#64 + 8 = o + 32#64 by rw [BitVec.add_assoc]; rfl,
      show 8 + 4 * 8 = 40 from rfl] at hm1
    have hsp0 : (region (o + BitVec.ofNat 64 40) (cap - 40) ⋆
        (MultiHeapInv cfg.base.rt regs' (live.insert o cap) ⋆
         lkRtMetaMem cfg.base.rt
           { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
         LeanObjHdr.bytesRep.atPtr o (lkMkCtorHdr 0 4 1) ⋆
         cell64 (o + 8#64) 1#64 ⋆ cell64 (o + 16#64) 1#64 ⋆
         cell64 (o + 24#64) 1#64 ⋆ cell64 (o + 32#64) 1#64 ⋆ R0)) m1 := by fperm hm1
    obtain ⟨wb, hsp5⟩ := lkCtorRegion_split1_f (off := 40) (by omega) hcapLt hsp0
    let MBase := MultiHeapInv cfg.base.rt regs' (live.insert o cap) ⋆
      lkRtMetaMem cfg.base.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr o (lkMkCtorHdr 0 4 1) ⋆
      region (o + 41#64) (cap - 41) ⋆ R0
    refine ⟨1#64, cell64 (o + 16#64) 1#64 ⋆ cell64 (o + 24#64) 1#64 ⋆
        cell64 (o + 32#64) 1#64 ⋆ cell (t := i8) (o + 40#64) wb ⋆ MBase,
      by rw [bv64_off0_u]; dsimp only [MBase]; fperm hsp5, fun m2 hm2 =>
      ⟨1#64, cell64 (o + 8#64) (lkBox idxBv) ⋆ cell64 (o + 24#64) 1#64 ⋆
        cell64 (o + 32#64) 1#64 ⋆ cell (t := i8) (o + 40#64) wb ⋆ MBase,
        by rw [bv64_off0_u] at hm2; rw [bv64_off1_u]; fperm hm2, fun m3 hm3 =>
        ⟨1#64, cell64 (o + 8#64) (lkBox idxBv) ⋆ cell64 (o + 16#64) fidp ⋆
          cell64 (o + 32#64) 1#64 ⋆ cell (t := i8) (o + 40#64) wb ⋆ MBase,
          by rw [bv64_off1_u] at hm3; rw [bv64_off2_u]; fperm hm3, fun m4 hm4 =>
          ⟨1#64, cell64 (o + 8#64) (lkBox idxBv) ⋆ cell64 (o + 16#64) fidp ⋆
            cell64 (o + 24#64) uname ⋆ cell (t := i8) (o + 40#64) wb ⋆ MBase,
            by rw [bv64_off2_u] at hm4; rw [bv64_off3_u]; fperm hm4, fun m5 hm5 =>
            ⟨wb, cell64 (o + 8#64) (lkBox idxBv) ⋆ cell64 (o + 16#64) fidp ⋆
              cell64 (o + 24#64) uname ⋆ cell64 (o + 32#64) ty ⋆ MBase,
              by rw [bv64_off3_u] at hm5; rw [bv64_sc32_u]; fperm hm5, fun m6 hm6 => ?_⟩⟩⟩⟩⟩
    rw [bv64_sc32_u] at hm6
    have hbiEq : (biW &&& 3#32).setWidth 8 = bi.toU8 := by rw [hbi]; exact lkBinderInfo_mask_eq bi
    rw [hbiEq] at hm6
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 0 4 1, cap := cap,
        pay := .ctor [lkBox idxBv, fidp, uname, ty] [bi.toU8.toNat.toUInt8] }
    obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
      lkCtorObj_wf_cs_lctx 0 [lkBox idxBv, fidp, uname, ty] [bi.toU8.toNat.toUInt8] cap
        (by decide) (by simp [lkMaxCtorNumObjs]) (by simp [lkMaxCtorScalarsSize])
        (by simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h48') hcapLt
        (by simp [lkCtorAlignedSize, lkCtorRawSize, lkAlign8])
    have hm6Pay : (MultiHeapInv cfg.base.rt regs' (live.insert o cap) ⋆
        lkRtMetaMem cfg.base.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr o eo.hdr ⋆ eo.pay.atPtr o cap ⋆ R0) m6 := by
      dsimp only [eo, MBase] at hm6 ⊢; rw [ctor_pay_atPtr_4_u8]; fperm hm6
    obtain ⟨hfresh, hm6Ext⟩ := hIns o cap regs' m6 eo.hdr eo.pay hgeom ho0 hal hns heoRc
      hliveNone heoWf rfl hm6Pay
    let R_tot : BitVec 64 → Nat :=
      fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env R q
    have hRtotLive : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
      hRlive q (by simp only [rcSupp, rcFull, rcAdd1, R_tot] at hq ⊢; omega)
    have hbxLive : LkLiveObjAtH H (lkBox idxBv) := Or.inr (Or.inl (lkBox_isTaggedScalar_f idxBv))
    have hfidLive : LkLiveObjAtH H fidp := liveNameIn_liveObjAt_f hfid
    have hunLive : LkLiveObjAtH H uname := liveNameIn_liveObjAt_f hun
    have htyLive : LkLiveObjAtH H ty := liveExprIn_liveObjAt_fr hty
    obtain ⟨addrs, hacc⟩ := hrc
    have haccP : LkRcAcc H addrs (rcAddList R_tot [lkBox idxBv, fidp, uname, ty]) := by
      refine ⟨hacc.1, hacc.2.1, fun q oq hq => ?_⟩
      have hqNeBx : q ≠ lkBox idxBv := fun heq => by
        subst heq; have := (hwfH _ oq hq).2; rw [lkBox_isTaggedScalar_f] at this; cases this
      have hcnt : [lkBox idxBv, fidp, uname, ty].count q =
          (if q = fidp then 1 else 0) + (if q = uname then 1 else 0) +
          (if q = ty then 1 else 0) := by
        rw [list_count_cons_eq, list_count_cons_eq, list_count_cons_eq, list_count_cons_eq,
          List.count_nil, ite_eq_right hqNeBx]; omega
      have hEq : rcAddList R_tot [lkBox idxBv, fidp, uname, ty] q =
          (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
          rcFull cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 R fidp) uname) ty) q := by
        simp only [rcAddList, R_tot, rcFull, rcAdd1, hcnt]; omega
      rw [hEq]; exact hacc.2.2 q oq hq
    have hrcP : LkRcInv (H.insert o eo) (rcAdd1 R_tot o) :=
      ⟨o :: addrs, lkRcAcc_alloc_steal_list haccP hndH hRtotLive ho0 hns hfresh rfl rfl
        fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl <;>
            exact lkLiveObjAt_ne_of_fresh hfresh ho0 hns (by assumption)⟩
    have hsumP : (fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env (rcAdd1 R o) q) = rcAdd1 R_tot o := by
      funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
    have hle := lkHeapLe_of_alloc (obj := eo) hfresh
    have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert o eo) q := fun q hq =>
      hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
        let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
    have hRlive' : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + rcUnit ngPfx r +
        sfTcCachesMapRc cs r + R_pin r) + rcFull cfg.R_env (rcAdd1 R o) r) q →
        LkLiveObjAtH (H.insert o eo) q := by
      intro q hq; rw [hsumP] at hq; unfold rcSupp rcAdd1 at hq
      by_cases hqo : q = o
      · subst hqo; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
      · rw [ite_eq_right hqo, Nat.add_zero] at hq; exact hup q (hRtotLive q hq)
    have hnotE : ∀ eE : LkExpr, ¬ LiveExprIn (H.insert o eo) o eE :=
      not_liveExprIn_of_other_ne (by simp [LkHeapMap.insert] : (H.insert o eo) o = some eo)
        fun eE ht => by
          change (lkMkCtorHdr 0 4 1).tag.toNat = (Core.ProofsCoreAlgCommon.lkExprTag eE).toNat at ht
          cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag, lkMkCtorHdr] at ht
          change (lkMkCtorHdr 0 4 1).other.toNat ≠ lkExprNumObjFields (.bvar _)
          simp [lkMkCtorHdr, lkExprNumObjFields]
    obtain ⟨hext, hSt'⟩ := sfaSt_repack_insert_nonExpr hFr hdisj hwfH hndH htc hmpz hmpzB hcs0
      hfresh ho0 hns (fun _ _ _ _ _ hc => by cases hc)
      (fun c hc => by
        simp only [LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> assumption)
      heoCs hnotE (hsumP.symm ▸ hrcP) hRlive'
      (fun q hq => hRtotLive q (by simp only [rcSupp, rcFull, R_tot] at hq ⊢; omega))
      hcs hfl hcompat hpref hndV hch hlp hrlp hngPfx hngIdx hngLe hfvFr hvlFr hstFr
      (by dsimp only [Frest] at hm6Ext; fperm hm6Ext)
    have hCtor : LkTwoZoneCtor (H.insert o eo) LkPersistMap.empty o 0
        [lkBox idxBv, fidp, uname, ty] [bi.toU8.toNat.toUInt8] :=
      ⟨ho0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩
    exact hQ o (H.insert o eo) m6 hle.to_on
      (fun q o0 hq _ => by
        have hqo : q ≠ o := fun heq => by subst heq; rw [hfresh] at hq; cases hq
        simp [LkHeapMap.insert, hqo, hq])
      (by rw [ite_eq_right ho0]; exact hSt') fun _ =>
      ⟨hfresh, hext, hCtor, eo, by simp [LkHeapMap.insert], rfl, rfl, fun q hq => by
        simp [LkHeapMap.insert, hq]⟩

theorem sfaSt_ldeclMkCdecl_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin ngPfx
    ngIdx H R A F Δ lps k m} {idxBv fidp uname ty : BitVec 64} {biW : BitVec 32}
    {fid un : LkName} {tyE : LkExpr} {bi : LkBinderInfo} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H (rcAdd1 (rcAdd1 (rcAdd1 R fidp) uname) ty) A F Δ lps k m)
    (hfid : LiveNameIn H fidp fid) (hun : LiveNameIn H uname un) (hty : LiveExprIn H ty tyE)
    (hbi : biW = bi.toU8.setWidth 32)
    (hQ : ∀ d H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H'
        (if d = 0#64 then R else rcAdd1 R d) A F Δ lps k m' →
      (d ≠ 0#64 → H d = none ∧ LkHeapExt H H' ∧
        LkTwoZoneCtor H' LkPersistMap.empty d 0 [lkBox idxBv, fidp, uname, ty]
          [bi.toU8.toNat.toUInt8] ∧
        ∃ eo, H' d = some eo ∧ eo.hdr.rc = 1#32 ∧
          eo.pay.children = [lkBox idxBv, fidp, uname, ty] ∧
          ∀ q, q ≠ d → H' q = H q) →
      Q (d, ()) m') :
    lkLdeclMkCdeclExtSpec (cfg.base.rt, lkBox idxBv, fidp, uname, ty, biW, ()) m Q X :=
  sfaSt_ldeclMkCdecl_stuck_spec hm hfid hun hty hbi fun d H' m' hle _ hm' hok =>
    hQ d H' m' hle hm' hok

/-- Exact `lk_ldecl_mk_ldecl(rt, lkBox idx, fidp, uname, ty, val)` transition on `SfAlgLctxStateAt`
(stealing `fidp, uname, ty, val` with scalar `lkBox idx`, preserving `LkRcInv`!). -/
theorem sfaSt_ldeclMkLdecl_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin ngPfx
    ngIdx H R A F Δ lps k m} {idxBv fidp uname ty val : BitVec 64}
    {fid un : LkName} {tyE valE : LkExpr} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R fidp) uname) ty) val) A F Δ lps k m)
    (hfid : LiveNameIn H fidp fid) (hun : LiveNameIn H uname un)
    (hty : LiveExprIn H ty tyE) (hval : LiveExprIn H val valE)
    (hQ : ∀ d H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H'
        (if d = 0#64 then R else rcAdd1 R d) A F Δ lps k m' →
      (d ≠ 0#64 → H d = none ∧ LkHeapExt H H' ∧
        LkTwoZoneCtor H' LkPersistMap.empty d 1 [lkBox idxBv, fidp, uname, ty, val] [] ∧
        ∃ eo, H' d = some eo ∧ eo.hdr.rc = 1#32 ∧
          eo.pay.children = [lkBox idxBv, fidp, uname, ty, val] ∧
          ∀ q, q ≠ d → H' q = H q) →
      Q (d, ()) m') :
    lkLdeclMkLdeclExtSpec (cfg.base.rt, lkBox idxBv, fidp, uname, ty, val, ()) m Q X := by
  rcases hm with ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  dsimp only [lkLdeclMkLdeclExtSpec, lkAllocCtorRegionSpec]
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
  refine ⟨regs, live, rm, R0, hmU, fun o m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', cap, hgeom, ho0, hal, hns, h48, _, _, _, hpCap, hliveNone, hm1⟩
  · rw [ite_eq_left rfl]
    have hm1Ext := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    have hm1St : SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H
        (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R fidp) uname) ty) val) A F Δ lps k m1 :=
      ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat, hpref, hndV,
        hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr,
        by dsimp only [Frest] at hm1Ext; fperm hm1Ext⟩
    refine dec_ext_scalar_f (lkBox_isTaggedScalar_f idxBv) m1 _ _ ?_
    have hcomm1 : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R fidp) uname) ty) val =
        rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R val) ty) uname) fidp := by
      funext q; simp only [rcAdd1]; omega
    refine sfaSt_dec_spec (hcomm1 ▸ hm1St) fun _ H2 m2 hle12 hm2St => ?_
    refine sfaSt_dec_spec hm2St fun _ H3 m3 hle23 hm3St => ?_
    refine sfaSt_dec_spec hm3St fun _ H4 m4 hle34 hm4St => ?_
    refine sfaSt_dec_spec hm4St fun _ H5 m5 hle45 hm5St => ?_
    have hR0live : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := fun q hq =>
      hRlive q (by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)
    have hle02 : LkHeapLeOn (sfRcReach cfg H R) H H2 :=
      LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hle12
    have hle03 : LkHeapLeOn (sfRcReach cfg H R) H H3 :=
      sfaSt_hle_reach_trans hndH hR0live
        (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hle02 hle23
    have hle04 : LkHeapLeOn (sfRcReach cfg H R) H H4 :=
      sfaSt_hle_reach_trans hndH hR0live
        (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hle03 hle34
    have hle05 : LkHeapLeOn (sfRcReach cfg H R) H H5 :=
      sfaSt_hle_reach_trans hndH hR0live (fun _ h => h) hle04 hle45
    exact hQ 0#64 H5 m5 hle05 (by rw [ite_eq_left rfl]; exact hm5St) fun h => absurd rfl h
  · rw [ite_eq_right ho0]
    have h48' : 48 ≤ cap := by
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h48
    have hcapLt : cap ≤ 2 ^ 64 := by omega
    simp only [show (1#32 : BitVec 32).toNat = 1 from rfl,
      show (5#32 : BitVec 32).toNat = 5 from rfl, show (0#32 : BitVec 32).toNat = 0 from rfl,
      List.replicate, array64_cons, array64_nil, sep_emp,
      show o + 8#64 + 8 = o + 16#64 by rw [BitVec.add_assoc]; rfl,
      show o + 16#64 + 8 = o + 24#64 by rw [BitVec.add_assoc]; rfl,
      show o + 24#64 + 8 = o + 32#64 by rw [BitVec.add_assoc]; rfl,
      show o + 32#64 + 8 = o + 40#64 by rw [BitVec.add_assoc]; rfl,
      show 8 + 5 * 8 = 48 from rfl] at hm1
    let MBase := MultiHeapInv cfg.base.rt regs' (live.insert o cap) ⋆
      lkRtMetaMem cfg.base.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr o (lkMkCtorHdr 1 5 0) ⋆
      region (o + 48#64) (cap - 48) ⋆ R0
    refine ⟨1#64, cell64 (o + 16#64) 1#64 ⋆ cell64 (o + 24#64) 1#64 ⋆
        cell64 (o + 32#64) 1#64 ⋆ cell64 (o + 40#64) 1#64 ⋆ MBase,
      by rw [bv64_off0_u]; dsimp only [MBase]; fperm hm1, fun m2 hm2 =>
      ⟨1#64, cell64 (o + 8#64) (lkBox idxBv) ⋆ cell64 (o + 24#64) 1#64 ⋆
        cell64 (o + 32#64) 1#64 ⋆ cell64 (o + 40#64) 1#64 ⋆ MBase,
        by rw [bv64_off0_u] at hm2; rw [bv64_off1_u]; fperm hm2, fun m3 hm3 =>
        ⟨1#64, cell64 (o + 8#64) (lkBox idxBv) ⋆ cell64 (o + 16#64) fidp ⋆
          cell64 (o + 32#64) 1#64 ⋆ cell64 (o + 40#64) 1#64 ⋆ MBase,
          by rw [bv64_off1_u] at hm3; rw [bv64_off2_u]; fperm hm3, fun m4 hm4 =>
          ⟨1#64, cell64 (o + 8#64) (lkBox idxBv) ⋆ cell64 (o + 16#64) fidp ⋆
            cell64 (o + 24#64) uname ⋆ cell64 (o + 40#64) 1#64 ⋆ MBase,
            by rw [bv64_off2_u] at hm4; rw [bv64_off3_u]; fperm hm4, fun m5 hm5 =>
            ⟨1#64, cell64 (o + 8#64) (lkBox idxBv) ⋆ cell64 (o + 16#64) fidp ⋆
              cell64 (o + 24#64) uname ⋆ cell64 (o + 32#64) ty ⋆ MBase,
              by rw [bv64_off3_u] at hm5; rw [bv64_off4_u]; fperm hm5, fun m6 hm6 => ?_⟩⟩⟩⟩⟩
    rw [bv64_off4_u] at hm6
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 1 5 0, cap := cap,
        pay := .ctor [lkBox idxBv, fidp, uname, ty, val] [] }
    obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
      lkCtorObj_wf_cs_lctx 1 [lkBox idxBv, fidp, uname, ty, val] [] cap
        (by decide) (by simp [lkMaxCtorNumObjs]) (by simp [lkMaxCtorScalarsSize])
        (by simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h48') hcapLt
        (by simp [lkCtorAlignedSize, lkCtorRawSize, lkAlign8])
    have hm6Pay : (MultiHeapInv cfg.base.rt regs' (live.insert o cap) ⋆
        lkRtMetaMem cfg.base.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr o eo.hdr ⋆ eo.pay.atPtr o cap ⋆ R0) m6 := by
      dsimp only [eo, MBase] at hm6 ⊢; rw [ctor_pay_atPtr_5_0]; fperm hm6
    obtain ⟨hfresh, hm6Ext⟩ := hIns o cap regs' m6 eo.hdr eo.pay hgeom ho0 hal hns heoRc
      hliveNone heoWf rfl hm6Pay
    let R_tot : BitVec 64 → Nat :=
      fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env R q
    have hRtotLive : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
      hRlive q (by simp only [rcSupp, rcFull, rcAdd1, R_tot] at hq ⊢; omega)
    have hbxLive : LkLiveObjAtH H (lkBox idxBv) := Or.inr (Or.inl (lkBox_isTaggedScalar_f idxBv))
    have hfidLive : LkLiveObjAtH H fidp := liveNameIn_liveObjAt_f hfid
    have hunLive : LkLiveObjAtH H uname := liveNameIn_liveObjAt_f hun
    have htyLive : LkLiveObjAtH H ty := liveExprIn_liveObjAt_fr hty
    have hvalLive : LkLiveObjAtH H val := liveExprIn_liveObjAt_fr hval
    obtain ⟨addrs, hacc⟩ := hrc
    have haccP : LkRcAcc H addrs (rcAddList R_tot [lkBox idxBv, fidp, uname, ty, val]) := by
      refine ⟨hacc.1, hacc.2.1, fun q oq hq => ?_⟩
      have hqNeBx : q ≠ lkBox idxBv := fun heq => by
        subst heq; have := (hwfH _ oq hq).2; rw [lkBox_isTaggedScalar_f] at this; cases this
      have hcnt : [lkBox idxBv, fidp, uname, ty, val].count q =
          (if q = fidp then 1 else 0) + (if q = uname then 1 else 0) +
          (if q = ty then 1 else 0) + (if q = val then 1 else 0) := by
        rw [list_count_cons_eq, list_count_cons_eq, list_count_cons_eq, list_count_cons_eq,
          list_count_cons_eq, List.count_nil, ite_eq_right hqNeBx]; omega
      have hEq : rcAddList R_tot [lkBox idxBv, fidp, uname, ty, val] q =
          (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
          rcFull cfg.R_env (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R fidp) uname) ty) val) q := by
        simp only [rcAddList, R_tot, rcFull, rcAdd1, hcnt]; omega
      rw [hEq]; exact hacc.2.2 q oq hq
    have hrcP : LkRcInv (H.insert o eo) (rcAdd1 R_tot o) :=
      ⟨o :: addrs, lkRcAcc_alloc_steal_list haccP hndH hRtotLive ho0 hns hfresh rfl rfl
        fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl <;>
            exact lkLiveObjAt_ne_of_fresh hfresh ho0 hns (by assumption)⟩
    have hsumP : (fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env (rcAdd1 R o) q) = rcAdd1 R_tot o := by
      funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
    have hle := lkHeapLe_of_alloc (obj := eo) hfresh
    have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert o eo) q := fun q hq =>
      hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
        let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
    have hRlive' : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + rcUnit ngPfx r +
        sfTcCachesMapRc cs r + R_pin r) + rcFull cfg.R_env (rcAdd1 R o) r) q →
        LkLiveObjAtH (H.insert o eo) q := by
      intro q hq; rw [hsumP] at hq; unfold rcSupp rcAdd1 at hq
      by_cases hqo : q = o
      · subst hqo; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
      · rw [ite_eq_right hqo, Nat.add_zero] at hq; exact hup q (hRtotLive q hq)
    have hnotE : ∀ eE : LkExpr, ¬ LiveExprIn (H.insert o eo) o eE :=
      not_liveExprIn_of_other_ne (by simp [LkHeapMap.insert] : (H.insert o eo) o = some eo)
        fun eE ht => by
          change (lkMkCtorHdr 1 5 0).tag.toNat = (Core.ProofsCoreAlgCommon.lkExprTag eE).toNat at ht
          cases eE <;> simp [Core.ProofsCoreAlgCommon.lkExprTag, lkMkCtorHdr] at ht
          change (lkMkCtorHdr 1 5 0).other.toNat ≠ lkExprNumObjFields (.fvar _)
          simp [lkMkCtorHdr, lkExprNumObjFields]
    obtain ⟨hext, hSt'⟩ := sfaSt_repack_insert_nonExpr hFr hdisj hwfH hndH htc hmpz hmpzB hcs0
      hfresh ho0 hns (fun _ _ _ _ _ hc => by cases hc)
      (fun c hc => by
        simp only [LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> assumption)
      heoCs hnotE (hsumP.symm ▸ hrcP) hRlive'
      (fun q hq => hRtotLive q (by simp only [rcSupp, rcFull, R_tot] at hq ⊢; omega))
      hcs hfl hcompat hpref hndV hch hlp hrlp hngPfx hngIdx hngLe hfvFr hvlFr hstFr
      (by dsimp only [Frest] at hm6Ext; fperm hm6Ext)
    have hCtor : LkTwoZoneCtor (H.insert o eo) LkPersistMap.empty o 1
        [lkBox idxBv, fidp, uname, ty, val] [] :=
      ⟨ho0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩
    exact hQ o (H.insert o eo) m6 hle.to_on (by rw [ite_eq_right ho0]; exact hSt') fun _ =>
      ⟨hfresh, hext, hCtor, eo, by simp [LkHeapMap.insert], rfl, rfl, fun q hq => by
        simp [LkHeapMap.insert, hq]⟩

/-- Shared cons-node allocation step for `lk_lctx_mk_{c,l}decl`: allocates `(tag=0, objs=2, sc=8)`,
hashes `fidp`, increments `decl` (`1 → 2`), initializes `node[0]=decl`, `node[1]=head`,
`node.u64[16]=fid.hash`, updates `lkLocalCtxMem (tc+8) node (numIdx+1) pool`, and transfers
`rcUnit dyn.head` + one `decl` handle into `rcUnit node`! -/
private theorem sfaSt_lctx_push_cons_step {InBound bud env oc lkenv v okV cfg Ψ fvSt fvSt' ng dyn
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
    obtain ⟨w2, hsp3⟩ := lkCtorRegion_split8_fr (off := 24) (by omega) hcapLt hsp0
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
    -- Step 1: `lk_name_hash(fidp)` -> `fid.hash` (read-only!)
    have hHashStep : ∀ Q6, Q6 (fid.hash, ()) m5 →
        lkNameHashSpec (fidp, ()) m5 Q6 (fun _ _ _ _ => False) := fun Q6 hQ6 => by
      dsimp only [lkNameHashSpec]; dsimp only [lkNameHashAt] at hfidAt5
      by_cases hsc : isTaggedScalar fidp = true
      · rw [ite_eq_left hsc] at hfidAt5 ⊢; rw [← hfidAt5]; exact hQ6
      · rw [ite_eq_right hsc] at hfidAt5 ⊢
        obtain ⟨Rf, hRf⟩ := hfidAt5; exact ⟨fid.hash, Rf, hRf, hQ6⟩
    refine hHashStep _ ?_
    -- Step 2: `lk_inc(decl)` on `H.insert node eoTmp`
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
    -- Step 3: focus `node`'s payload & run 3 `ctor_set`s + update `lkLocalCtxMem (tc+8)`
    have hH7node : ((H.incAtN decl 1).insert node eoTmp) node = some eoTmp := by
      simp [LkHeapMap.insert]
    obtain ⟨G, hm7G, hRepackNode⟩ := lkTwoZoneExt_update_ctor2_u64_fr hH7node hm7Ext
    refine ⟨1#64, cell64 (node + 16#64) 1#64 ⋆ cell64 (node + 24#64) w2 ⋆ G ⋆ Frest,
      by rw [bv64_off0_u]; fperm hm7G, fun m8 hm8 => ?_⟩
    rw [bv64_off0_u] at hm8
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
        Frest, by rw [bv64_off1_u]; fperm hm8, fun m9 hm9 =>
      ⟨w2, cell64 (node + 8#64) decl ⋆ cell64 (node + 16#64) dyn.head ⋆ G ⋆ Frest,
        by rw [bv64_off1_u] at hm9; rw [bv64_sc16_u]; fperm hm9, fun m10 hm10 => ?_⟩⟩
    rw [bv64_sc16_u] at hm10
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
    -- Now verify all heap + RC invariants on `H' = (H.incAtN decl 1).insert node eoN`!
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
        rw [list_count_cons_eq, list_count_cons_eq, List.count_nil, Nat.add_zero]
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
    have hDrc2 : (lkIncRcN eoD.hdr 1).rc = 2#32 := rc_inc_1_eq_2 hDrc1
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
          simp only [H', LkHeapMap.insert, hqn, ↓reduceIte]; exact sfaSt_incAtN_ne hqd),
        (fun q o hq hsk => by
          have hqn : q ≠ node := fun heq => by subst heq; rw [hfresh] at hq; cases hq
          simp only [H', LkHeapMap.insert, hqn, ↓reduceIte]; exact sfaSt_stuck_incAtN hq hsk)⟩

/-- Exact `lk_lctx_mk_cdecl(rt, tc + 8, fidp, bnP, dP, biW)` transition also exposing exact
stuck-object preservation on OOM (`decl = 0#64`)! -/
theorem sfaSt_lctxMkCdecl_stuck_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin
    ngPfx ngIdx H R A F Δ lps k m} {fidp bnP dP : BitVec 64} {biW : BitVec 32}
    {fid nm : LkName} {dE : LkExpr} {bi : LkBinderInfo} {A' : VExpr} {uA : VLevel}
    {Q : Post [i64]} {X : XPost}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H R A F Δ lps k m)
    (hfid : LiveNameIn H fidp fid) (hbn : LiveNameIn H bnP nm) (hd : LiveExprIn H dP dE)
    (hfidNeBn : fidp ≠ bnP) (hfidNeD : fidp ≠ dP)
    (hbi : biW = bi.toU8.setWidth 32)
    (hfidFr : LkNameFreshForGen ng fid) (hFresh : vLCtxFreshFVar Δ fid) (hNone : fvSt fid = none)
    (hlc : lkExprLC dE)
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
    · exact liveExprIn_ne_zero_fr hd h3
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
    refine sfaSt_inc_spec hm2 (liveExprIn_liveObjAt_fr (liveExprIn_mono hext02.1 hd))
      fun m3 hext3 hm3 => ?_
    have hext03 : LkHeapExt H (((H.incAtN fidp 1).incAtN bnP 1).incAtN dP 1) :=
      LkHeapExt.trans hext02 hext3
    have hfid3 := liveNameIn_mono hext03.1 hfid
    have hbn3 := liveNameIn_mono hext03.1 hbn
    have hd3 := liveExprIn_mono hext03.1 hd
    refine sfaSt_ldeclMkCdecl_stuck_spec hm3 hfid3 hbn3 hd3 hbi
      fun decl H4 m4 hle34 hSt34 hm4 hdeclOk => ?_
    have hSt04 : ∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H4 q = some o := fun q o hq hsk =>
      hSt34 q o (sfaSt_stuck_incAtN (sfaSt_stuck_incAtN (sfaSt_stuck_incAtN hq hsk) hsk) hsk) hsk
    have hR0live : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := fun q hq =>
      hRlive q (by simp only [rcSupp, rcFull] at hq ⊢; omega)
    have hle04 : LkHeapLeOn (sfRcReach cfg H R) H H4 :=
      sfaSt_hle_reach_trans hndH hR0live (fun _ h => h) hext03.1.to_on hle34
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
      have hcompat' := sfCtxCompatCastB_pushLam_fresh hMeta.castMeta.metaCast.closed
        hMeta.castMeta.curIdx_lt hcompat hndV' hNone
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
      refine sfaSt_lctx_push_cons_step hm4 (liveNameIn_mono hext34.1 hfid3) hd0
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
            lkTwoZoneCtor_of_heapLe hle4ab hdeclCtor,
            lkBox_liveNat_f _ hnumSmall,
            liveNameIn_mono hle4ab (liveNameIn_mono hext34.1 hfid3),
            liveNameIn_mono hle4ab (liveNameIn_mono hext34.1 hbn3),
            liveExprIn_mono hle4ab (liveExprIn_mono hext34.1 hd3),
            rfl, hlc, hcoh, htr, hBu, hAT,
            liveVLCtxChainWfCastB_mono_on hle4b (heapClosed_true _) trivial hch4⟩)
        fun res H5 m5 hle45 hOom5 hOk5 => ?_
      have hle05 : LkHeapLeOn (sfRcReach cfg H R) H H5 :=
        sfaSt_hle_reach_trans hndH hR0live (fun _ h => h) hext04.1.to_on hle45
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
            rw [sfaSt_incAtN_ne hfidNeD, sfaSt_incAtN_ne hfidNeBn]
            simp [LkHeapMap.incAtN, hoF, LkHeapMap.insert]
        exact hQ decl H5 m5 hle05 (fun h => absurd h hd0) fun _ =>
          ⟨node, hnodeFr0, hdeclFr0, hnodeNeDecl, hext05, hCtorN,
            lkTwoZoneCtor_of_heapLe hext45.1 hdeclCtor, lkBox_liveNat_f H5 hnumSmall, hSt5,
            ⟨eoN, hH5node, hNrc1, hNch⟩, ⟨eoD2, hH5decl, hDrc2, hDch2⟩, hfid5,
            (fun q hqn hqd hqf hqb hqdp =>
              (hH5oth q hqn hqd).trans ((hH4oth q hqd).trans
                (by rw [sfaSt_incAtN_ne hqdp, sfaSt_incAtN_ne hqb, sfaSt_incAtN_ne hqf]))),
            fun q o hq hsk =>
              have h3 : (((H.incAtN fidp 1).incAtN bnP 1).incAtN dP 1) q = some o :=
                sfaSt_stuck_incAtN (sfaSt_stuck_incAtN (sfaSt_stuck_incAtN hq hsk) hsk) hsk
              have hqd : q ≠ decl := fun heq => by subst heq; rw [hdeclFr0] at hq; cases hq
              have h4 : H4 q = some o := (hH4oth q hqd).trans h3
              hStuck45 q o h4 hsk⟩

theorem sfaSt_lctxMkCdecl_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin ngPfx
    ngIdx H R A F Δ lps k m} {fidp bnP dP : BitVec 64} {biW : BitVec 32}
    {fid nm : LkName} {dE : LkExpr} {bi : LkBinderInfo} {A' : VExpr} {uA : VLevel}
    {Q : Post [i64]} {X : XPost}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H R A F Δ lps k m)
    (hfid : LiveNameIn H fidp fid) (hbn : LiveNameIn H bnP nm) (hd : LiveExprIn H dP dE)
    (hfidNeBn : fidp ≠ bnP) (hfidNeD : fidp ≠ dP) (hbi : biW = bi.toU8.setWidth 32)
    (hfidFr : LkNameFreshForGen ng fid) (hFresh : vLCtxFreshFVar Δ fid) (hNone : fvSt fid = none)
    (hlc : lkExprLC dE)
    (hcoh : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ dE)
    (htr : TrExprS env lkenv lps Δ dE A') (hBu : InBound (uA.eval v))
    (hAT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx A' (.sort uA))
    (hQ : ∀ decl H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (decl = 0#64 → SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H' R A F Δ lps k m') →
      (decl ≠ 0#64 → ∃ head',
        let fvSt' := fun id => if id = fid then some (.cdecl dE) else fvSt id
        H head' = none ∧ H decl = none ∧ head' ≠ decl ∧ LkHeapExt H H' ∧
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
    lkLctxMkCdeclExtSpec (cfg.base.rt, cfg.base.tc + 8#64, fidp, bnP, dP, biW, ()) m Q X :=
  sfaSt_lctxMkCdecl_stuck_spec hMeta hm hfid hbn hd hfidNeBn hfidNeD hbi hfidFr hFresh hNone hlc
    hcoh htr hBu hAT fun d H' m' hle hOom hOk => hQ d H' m' hle (fun h0 => (hOom h0).2) hOk

/-- Exact `lk_lctx_mk_ldecl(rt, tc + 8, fidp, lnP, tyP, valP)` transition on `SfAlgLctxStateAt`! -/
theorem sfaSt_lctxMkLdecl_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin ngPfx
    ngIdx H R A F Δ lps k m} {fidp lnP tyP valP : BitVec 64}
    {fid nm : LkName} {tyE valE : LkExpr} {ty' val' : VExpr} {uTy : VLevel}
    {Q : Post [i64]} {X : XPost}
    (_hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H R A F Δ lps k m)
    (hfid : LiveNameIn H fidp fid) (hln : LiveNameIn H lnP nm)
    (hty : LiveExprIn H tyP tyE) (hval : LiveExprIn H valP valE)
    (hfidNeLn : fidp ≠ lnP) (hfidNeTy : fidp ≠ tyP) (hfidNeVal : fidp ≠ valP)
    (hfidFr : LkNameFreshForGen ng fid) (hFresh : vLCtxFreshFVar Δ fid) (hNone : fvSt fid = none)
    (hlcT : lkExprLC tyE) (hlcV : lkExprLC valE)
    (hcohT : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ tyE)
    (hcohV : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ valE)
    (htrT : TrExprS env lkenv lps Δ tyE ty') (htrV : TrExprS env lkenv lps Δ valE val')
    (hBu : InBound (uTy.eval v))
    (hTyS : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort uTy))
    (hValT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx val' ty')
    (hQ : ∀ decl H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (decl = 0#64 → SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H' R A F Δ lps k m') →
      (decl ≠ 0#64 → ∃ head',
        let fvSt' := fun id => if id = fid then some (.ldecl tyE valE) else fvSt id
        H head' = none ∧ H decl = none ∧ head' ≠ decl ∧
        LkHeapExt H H' ∧
        LkTwoZoneCtor H' LkPersistMap.empty head' 0 [decl, dyn.head] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H' LkPersistMap.empty decl 1 [lkBox dyn.numIdx, fidp, lnP, tyP, valP] [] ∧
        LiveNatIn H' (lkBox dyn.numIdx) dyn.numIdx.toNat ∧
        SfAlgLctxStateAt cfg Ψ fvSt' ng { dyn with head := head', numIdx := dyn.numIdx + 1#64 }
          cs R_pin ngPfx ngIdx H' (rcAdd1 R decl) A F (Δ.pushLet (some fid) ty' val') lps k m' ∧
        (∃ eoN, H' head' = some eoN ∧ eoN.hdr.rc = 1#32 ∧ eoN.pay.children = [decl, dyn.head]) ∧
        (∃ eoD, H' decl = some eoD ∧ eoD.hdr.rc = 2#32 ∧
          eoD.pay.children = [lkBox dyn.numIdx, fidp, lnP, tyP, valP]) ∧
        (∀ oF, H fidp = some oF → H' fidp = some { oF with hdr := lkIncRcN oF.hdr 1 }) ∧
        (∀ q, q ≠ head' → q ≠ decl → q ≠ fidp → q ≠ lnP → q ≠ tyP → q ≠ valP → H' q = H q) ∧
        (∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H' q = some o)) →
      Q (decl, ()) m') :
    lkLctxMkLdeclExtSpec (cfg.base.rt, cfg.base.tc + 8#64, fidp, lnP, tyP, valP, ()) m Q X := by
  have hmSave := hm
  rcases hm with ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  dsimp only [lkLctxMkLdeclExtSpec]
  have hnotBad : ¬ (cfg.base.tc + 8#64 = 0#64 ∨ fidp = 0#64 ∨ lnP = 0#64 ∨ tyP = 0#64 ∨
      valP = 0#64) := by
    intro h; rcases h with h0 | h1 | h2 | h3 | h4
    · exact cfg.base.tc8Ne h0
    · exact liveNameIn_ne_zero_f hfid h1
    · exact liveNameIn_ne_zero_f hln h2
    · exact liveExprIn_ne_zero_fr hty h3
    · exact liveExprIn_ne_zero_fr hval h4
  rw [ite_eq_right hnotBad]
  have hnumCell : ∃ R0, (cell64 (cfg.base.tc + 8#64 + 8#64) dyn.numIdx ⋆ R0) m := by
    unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hR0⟩ := hnumCell
  refine ⟨dyn.numIdx, R0, hR0, ?_⟩
  by_cases hov : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult dyn.numIdx = true
  · rw [ite_eq_left hov]
    exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (fun _ => hmSave) fun h => absurd rfl h
  · rw [ite_eq_right hov]
    have hnumSmall : dyn.numIdx.toNat ≤ lkMaxSmallNat := by
      have hF : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult dyn.numIdx = false :=
        Bool.eq_false_iff.mpr hov
      rw [BitVec.ult_eq_decide] at hF; simp only [decide_eq_false_iff_not, Nat.not_lt] at hF
      exact hF
    refine sfaSt_inc_spec hmSave (liveNameIn_liveObjAt_f hfid) fun m1 hext1 hm1 => ?_
    refine sfaSt_inc_spec hm1 (liveNameIn_liveObjAt_f (liveNameIn_mono hext1.1 hln))
      fun m2 hext2 hm2 => ?_
    have hext02 := LkHeapExt.trans hext1 hext2
    refine sfaSt_inc_spec hm2 (liveExprIn_liveObjAt_fr (liveExprIn_mono hext02.1 hty))
      fun m3 hext3 hm3 => ?_
    have hext03 := LkHeapExt.trans hext02 hext3
    refine sfaSt_inc_spec hm3 (liveExprIn_liveObjAt_fr (liveExprIn_mono hext03.1 hval))
      fun m4 hext4 hm4 => ?_
    have hext04 := LkHeapExt.trans hext03 hext4
    have hfid4 := liveNameIn_mono hext04.1 hfid
    have hln4 := liveNameIn_mono hext04.1 hln
    have hty4 := liveExprIn_mono hext04.1 hty
    have hval4 := liveExprIn_mono hext04.1 hval
    refine sfaSt_ldeclMkLdecl_spec hm4 hfid4 hln4 hty4 hval4 fun decl H5 m5 hle45 hm5 hdeclOk => ?_
    have hR0live : ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := fun q hq =>
      hRlive q (by simp only [rcSupp, rcFull] at hq ⊢; omega)
    have hle05 : LkHeapLeOn (sfRcReach cfg H R) H H5 :=
      sfaSt_hle_reach_trans hndH hR0live (fun _ h => h) hext04.1.to_on hle45
    by_cases hd0 : decl = 0#64
    · rw [ite_eq_left hd0]; rw [ite_eq_left hd0] at hm5
      exact hQ 0#64 H5 m5 hle05 (fun _ => hm5) fun h => absurd rfl h
    · rw [ite_eq_right hd0]; rw [ite_eq_right hd0] at hm5
      obtain ⟨hdeclFr4, hext45, hdeclCtor, eoD, hH5decl, hDrc1, hDch, hH5oth⟩ := hdeclOk hd0
      have hext05 : LkHeapExt H H5 := LkHeapExt.trans hext04 hext45
      have hdeclFr0 : H decl = none := by
        cases h0 : H decl with
        | none => rfl
        | some o0 =>
          obtain ⟨o4, ho4, _⟩ := hext04.1 decl o0 trivial h0; rw [hdeclFr4] at ho4; cases ho4
      let fvSt' : SfFVarStore := fun id => if id = fid then some (.ldecl tyE valE) else fvSt id
      have hndV' : VLCtx.FVarsNodup (Δ.pushLet (some fid) ty' val').entries := ⟨hFresh, hndV⟩
      have hcompat' := sfCtxCompatCastB_pushLet_fresh hcompat hndV' hNone
        (fun id d hst hne => hpref id d hst hne [(some fid, .vlet ty' val')] hndV')
        hlcT hlcV (hcohT [(some fid, .vlet ty' val')] hndV')
        (hcohV [(some fid, .vlet ty' val')] hndV') htrT htrV hBu hTyS hValT
      have hpref' := sfFVarStorePrefCoh_pushLet (fid := fid) (ty' := ty') (val' := val')
        hpref hcohT hcohV
      have hvlFr' : LkVLCtxFreshForGen ng (Δ.pushLet (some fid) ty' val') :=
        fun entry hmem id hid => by
          simp only [VLCtx.pushLet, List.mem_cons] at hmem
          rcases hmem with rfl | hrest
          · cases hid; exact hfidFr
          · exact hvlFr entry hrest id hid
      have hstFr' : LkFVarStoreFreshForGen ng fvSt' := fun id d hd' => by
        dsimp only [fvSt'] at hd'; by_cases hid : id = fid
        · subst hid; exact hfidFr
        · rw [ite_eq_right hid] at hd'; exact hstFr id d hd'
      refine sfaSt_lctx_push_cons_step hm5 (liveNameIn_mono hext45.1 hfid4) hd0
        ⟨eoD, hH5decl, hDrc1⟩ (sfFVarStore_le_update_fresh hNone) hcompat' hpref' hndV'
        hvlFr' hstFr'
        (fun node eoN hfr5 hn0 hnNs hNtag hNoth hNpay hch5 => by
          have hle5a := lkHeapLe_of_incAtN H5 decl 1
          have hfr5a : (H5.incAtN decl 1) node = none := by
            unfold LkHeapMap.incAtN; rw [hH5decl]
            have hne : node ≠ decl := fun heq => by subst heq; rw [hfr5] at hH5decl; cases hH5decl
            simp [LkHeapMap.insert, hne, hfr5]
          have hle5b := lkHeapLe_of_alloc (obj := eoN) hfr5a
          have hle5ab := LkHeapLe.trans hle5a hle5b
          exact ⟨decl, dyn.head, lkBox dyn.numIdx, fidp, lnP, tyP, valP, dyn.numIdx.toNat, fid, nm,
            tyE, valE, uTy,
            ⟨hn0, hnNs, Or.inl ⟨eoN, by simp [LkHeapMap.insert], hNtag, hNoth, hNpay⟩⟩,
            lkTwoZoneCtor_of_heapLe hle5ab hdeclCtor,
            lkBox_liveNat_f _ hnumSmall,
            liveNameIn_mono hle5ab (liveNameIn_mono hext45.1 hfid4),
            liveNameIn_mono hle5ab (liveNameIn_mono hext45.1 hln4),
            liveExprIn_mono hle5ab (liveExprIn_mono hext45.1 hty4),
            liveExprIn_mono hle5ab (liveExprIn_mono hext45.1 hval4),
            rfl, hlcT, hlcV, hcohT, hcohV, htrT, htrV, hBu, hTyS, hValT,
            liveVLCtxChainWfCastB_mono_on hle5b (heapClosed_true _) trivial hch5⟩)
        fun res H6 m6 hle56 hOom6 hOk6 => ?_
      have hle06 : LkHeapLeOn (sfRcReach cfg H R) H H6 :=
        sfaSt_hle_reach_trans hndH hR0live (fun _ h => h) hext05.1.to_on hle56
      by_cases hr0 : res = 0#64
      · subst hr0; exact hQ 0#64 H6 m6 hle06 (fun _ => (hOom6 rfl).2) fun h => absurd rfl h
      · obtain ⟨node, hresEq, hnodeFr5, hnodeNeDecl, hext56, hCtorN, hSt6,
          ⟨eoN, hH6node, hNrc1, hNch⟩, ⟨eoD2, hH6decl, hDrc2⟩, hH6oth, hStuck56⟩ := hOk6 hr0
        rw [hresEq]
        have hext06 : LkHeapExt H H6 := LkHeapExt.trans hext05 hext56
        have hnodeFr0 : H node = none := by
          cases h0 : H node with
          | none => rfl
          | some o0 =>
            obtain ⟨o5, ho5, _⟩ := hext05.1 node o0 trivial h0; rw [hnodeFr5] at ho5; cases ho5
        have hDch2 : eoD2.pay.children = [lkBox dyn.numIdx, fidp, lnP, tyP, valP] := by
          obtain ⟨o6, ho6, hpay6, _⟩ := hext56.1 decl eoD trivial hH5decl
          rw [hH6decl] at ho6; cases ho6; rw [hpay6, hDch]
        have hfid6 : ∀ oF, H fidp = some oF → H6 fidp = some { oF with hdr := lkIncRcN oF.hdr 1 } :=
          fun oF hoF => by
            have hfidNeDecl : fidp ≠ decl := fun heq => by
              subst heq; rw [hdeclFr0] at hoF; cases hoF
            have hfidNeNode : fidp ≠ node := fun heq => by
              subst heq; rw [hnodeFr0] at hoF; cases hoF
            refine (hH6oth fidp hfidNeNode hfidNeDecl).trans ?_
            refine (hH5oth fidp hfidNeDecl).trans ?_
            rw [sfaSt_incAtN_ne hfidNeVal, sfaSt_incAtN_ne hfidNeTy, sfaSt_incAtN_ne hfidNeLn]
            simp [LkHeapMap.incAtN, hoF, LkHeapMap.insert]
        exact hQ decl H6 m6 hle06 (fun h => absurd h hd0) fun _ =>
          ⟨node, hnodeFr0, hdeclFr0, hnodeNeDecl, hext06, hCtorN,
            lkTwoZoneCtor_of_heapLe hext56.1 hdeclCtor, lkBox_liveNat_f H6 hnumSmall, hSt6,
            ⟨eoN, hH6node, hNrc1, hNch⟩, ⟨eoD2, hH6decl, hDrc2, hDch2⟩, hfid6,
            (fun q hqn hqd hqf hql hqt hqv =>
              (hH6oth q hqn hqd).trans ((hH5oth q hqd).trans
                (by rw [sfaSt_incAtN_ne hqv, sfaSt_incAtN_ne hqt, sfaSt_incAtN_ne hql,
                  sfaSt_incAtN_ne hqf]))),
            fun q o hq hsk =>
              have h4 : ((((H.incAtN fidp 1).incAtN lnP 1).incAtN tyP 1).incAtN valP 1) q =
                  some o :=
                sfaSt_stuck_incAtN (sfaSt_stuck_incAtN (sfaSt_stuck_incAtN
                  (sfaSt_stuck_incAtN hq hsk) hsk) hsk) hsk
              have hqd : q ≠ decl := fun heq => by subst heq; rw [hdeclFr0] at hq; cases hq
              have h5 : H5 q = some o := (hH5oth q hqd).trans h4
              hStuck56 q o h5 hsk⟩

/-! ## 2. Exact Targets 1 & 2 (`lk_lctx_mk_cdecl_fresh` & `lk_lctx_mk_ldecl_fresh`) -/

/-- Exact post-heap geometric & refcount certificate produced by `lk_lctx_mk_{c,l}decl_fresh`:
every fresh node (`head', dp, fv, fidp`, and optional `UINT_MAX`-rotated `np`) is disjoint from `H`
with exact refcounts (`head'.rc = 1`, `dp.rc = 1`, `fv.rc = 1`, `fidp.rc = 2`), acyclic edges back
into `H ∪ {scalar}`, and exact preservation of every `lkRcStuckSt` object in `H`! -/
structure LkLctxPushGeom (H H' : LkHeapMap) (head head' dp fv fidp ngPfx : BitVec 64) : Prop where
  ext : LkHeapExt H H'
  headFresh : H head' = none
  dpFresh : H dp = none
  fvFresh : H fv = none
  fidFresh : H fidp = none
  headNeDp : head' ≠ dp
  headNeFv : head' ≠ fv
  headNeFid : head' ≠ fidp
  dpNeFv : dp ≠ fv
  dpNeFid : dp ≠ fidp
  fvNeFid : fv ≠ fidp
  headObj : ∃ eo sc, H' head' = some eo ∧ eo.hdr.rc = 1#32 ∧ eo.hdr.other.toNat = 2 ∧
    eo.pay = .ctor [dp, head] sc
  dpObj : ∃ eo idxp rest sc, H' dp = some eo ∧ eo.hdr.rc = 1#32 ∧
    eo.hdr.other.toNat = (idxp :: fidp :: rest).length ∧
    eo.pay = .ctor (idxp :: fidp :: rest) sc ∧
    isTaggedScalar idxp = true ∧
    ∀ c ∈ rest, isTaggedScalar c = true ∨ ∃ oc, H c = some oc
  fvObj : ∃ eo sc, H' fv = some eo ∧ eo.hdr.rc = 1#32 ∧ eo.hdr.other.toNat = 1 ∧
    eo.pay = .ctor [fidp] sc
  fidObj : ∃ eo ngPfx' boxK sc, H' fidp = some eo ∧ eo.hdr.rc = 2#32 ∧ eo.hdr.other.toNat = 2 ∧
    eo.pay = .ctor [ngPfx', boxK] sc ∧ isTaggedScalar boxK = true ∧
    (ngPfx' = ngPfx ∨
      (H ngPfx' = none ∧ ngPfx' ≠ head' ∧ ngPfx' ≠ dp ∧ ngPfx' ≠ fv ∧ ngPfx' ≠ fidp ∧
       ∃ onp boxM scM, H' ngPfx' = some onp ∧ onp.hdr.other.toNat = 2 ∧
        onp.pay = .ctor [ngPfx, boxM] scM ∧ isTaggedScalar boxM = true))
  oldStuck : ∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H' q = some o

/-- **Target 1 (`sfa_mkCdeclFresh_ok`):** Full `lk_lctx_mk_cdecl_fresh` spec discharge on
`SfAlgLctxInvAt` (`LkTwoZoneExtInv` + `LkRcInv` + `LiveVLCtxChainWfCastB` + `lkNameGenMem` at
`st + 24#64`) with full `UINT_MAX` prefix rotation, OOM rollback, `LkLctxPushGeom`,
`LiveLamBindersIn` extension, `vLCtxFreshFVar`, and `∀ avoidP avoid, LiveExprIn H avoidP avoid →
lkExprNoFVar fid avoid`! -/
theorem sfa_mkCdeclFresh_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng H R A F Δ lps k m}
    {bnP dP : BitVec 64} {biW : BitVec 32} {nm : LkName} {dE : LkExpr} {bi : LkBinderInfo}
    {A' : VExpr} {uA : VLevel} {Q : Post [i64]} {X : XPost}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hst24 : cfg.base.st + 24#64 ≠ 0#64)
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, A, F) Δ lps k m)
    (hbn : LiveNameIn H bnP nm) (hd : LiveExprIn H dP dE) (hbi : biW = bi.toU8.setWidth 32)
    (hlc : lkExprLC dE)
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
      (hSt1.2.2.1 fidp eoF hH1fid).2 (liveExprIn_liveObjAt_fr hd) |>.symm
    refine sfaSt_inc_spec hSt1 (liveNameIn_liveObjAt_f hfidNm1) fun m2 hext12 hSt2 => ?_
    have hext02 := LkHeapExt.trans hext01 hext12
    have hH2fid : (H1.incAtN fidp 1) fidp = some { eoF with hdr := lkIncRcN eoF.hdr 1 } := by
      simp [LkHeapMap.incAtN, hH1fid, LkHeapMap.insert]
    have hFrc2 : (lkIncRcN eoF.hdr 1).rc = 2#32 := rc_inc_1_eq_2 hFrc1
    refine sfaSt_exprMkFVar_stuck_spec hSt2 (liveNameIn_mono hext12.1 hfidNm1)
      (lkNameFreshForGen_self hngLe0) fun fv H3 m3 hle23 hSt23 hSt3 hfvOk => ?_
    have hSt03 : ∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H3 q = some o := fun q o hq hsk =>
      hSt23 q o (sfaSt_stuck_incAtN (hStuck01 q o hq hsk) hsk) hsk
    have hle03 : LkHeapLeOn (sfRcReach cfg H R) H H3 :=
      sfaSt_hle_reach_trans hnd0 hR0live
        (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hext02.1.to_on hle23
    by_cases hfv0 : fv = 0#64
    · rw [ite_eq_left hfv0]; rw [ite_eq_left hfv0] at hSt3
      refine sfaSt_dec_stuck_spec hSt3 fun _ H4 m4 hle34 hSt34 hSt4 => ?_
      have hle04 := sfaSt_hle_reach_trans hnd0 hR0live (fun _ h => h) hle03 hle34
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
      refine sfaSt_lctxMkCdecl_stuck_spec hMeta hSt3
        (liveNameIn_mono hext23.1 (liveNameIn_mono hext12.1 hfidNm1))
        (liveNameIn_mono hext03.1 hbn) (liveExprIn_mono hext03.1 hd)
        hfidNeBn hfidNeD hbi (lkNameFreshForGen_self hngLe0) hFreshDelta hNoneSt hlc hcoh htr hBu
        hAT fun decl H4 m4 hle34 hOom4 hOk4 => ?_
      have hle04 : LkHeapLeOn (sfRcReach cfg H R) H H4 :=
        sfaSt_hle_reach_trans hnd0 hR0live
          (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hext03.1.to_on hle34
      by_cases hd0 : decl = 0#64
      · rw [ite_eq_left hd0]
        obtain ⟨hSt34, hSt4Oom⟩ := hOom4 hd0
        refine sfaSt_dec_stuck_spec hSt4Oom fun _ H5 m5 hle45 hSt45 hSt5 => ?_
        have hle05 := sfaSt_hle_reach_trans hnd0 hR0live
          (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hle04 hle45
        refine sfaSt_dec_stuck_spec hSt5 fun _ H6 m6 hle56 hSt56 hSt6 => ?_
        have hle06 := sfaSt_hle_reach_trans hnd0 hR0live (fun _ h => h) hle05 hle56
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
        have hFrc3 : (lkIncRcN (lkIncRcN eoF.hdr 1) 1).rc = 3#32 := rc_inc_2_eq_3 hFrc2
        have hDnl : LkDecNonFreeAt H4 decl :=
          Or.inr (Or.inr ⟨eoD, hH4decl, by rw [hDrc2]; decide⟩)
        refine sfaSt_dec_nonfree_spec hSt4 hDnl fun m5 hSt5 => ?_
        let H5 := H4.decSharedAt decl
        have hle45 := lkHeapLe_of_decSharedAt H4 decl
        have hdeclNeFid : decl ≠ fidp := fun heq => by
          subst heq; rw [hdeclFr3] at hH3fid; cases hH3fid
        have hH5fid : H5 fidp = some { eoF with hdr := lkIncRcN (lkIncRcN eoF.hdr 1) 1 } :=
          (sfaSt_decSharedAt_ne (Ne.symm hdeclNeFid)).trans hH4fid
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
        -- Prove exact `LkHeapExt H H6` (since `decl` and `fidp` are BOTH fresh in `H`!)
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
          have hEq46 : H6 q = H4 q := (sfaSt_decSharedAt_ne hqf).trans (sfaSt_decSharedAt_ne hqd)
          rw [hEq46] at hq'; exact hext04.2 q o o' n hq hq' hgt
        -- Disjointness of all 4 fresh nodes (`head', decl, fv, fidp`)
        have hheadNeFv : head' ≠ fv := fun heq => by subst heq; rw [hheadFr3] at hH3fv; cases hH3fv
        have hheadNeFid : head' ≠ fidp := fun heq => by
          subst heq; rw [hheadFr3] at hH3fid; cases hH3fid
        have hdeclNeFv : decl ≠ fv := fun heq => by subst heq; rw [hdeclFr3] at hH3fv; cases hH3fv
        -- Exact post-heap objects on `head', decl, fv, fidp`
        have hH6head : H6 head' = some eoN :=
          (sfaSt_decSharedAt_ne hheadNeFid).trans
            ((sfaSt_decSharedAt_ne hheadNeDecl).trans hH4head)
        have hH6decl : H6 decl = some { eoD with hdr := lkDecRc1 eoD.hdr } :=
          (sfaSt_decSharedAt_ne hdeclNeFid).trans (by
            unfold H5 LkHeapMap.decSharedAt; rw [hH4decl]; simp [LkHeapMap.insert])
        have hDrc1' : (lkDecRc1 eoD.hdr).rc = 1#32 := rc_dec_2_eq_1 hDrc2
        have hH6fid : H6 fidp =
            some { eoF with hdr := lkDecRc1 (lkIncRcN (lkIncRcN eoF.hdr 1) 1) } := by
          unfold H6 LkHeapMap.decSharedAt; rw [hH5fid]; simp [LkHeapMap.insert]
        have hFrc2' : (lkDecRc1 (lkIncRcN (lkIncRcN eoF.hdr 1) 1)).rc = 2#32 :=
          rc_dec_3_eq_2 hFrc3
        have hCtorHead6 := lkTwoZoneCtor_of_heapLe hle46 hCtorHead4
        have hCtorDecl6 := lkTwoZoneCtor_of_heapLe hle46 hCtorDecl4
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
              (liveExprIn_liveObjAt_fr hd)).symm
          have hH4fv : H4 fv = some eoFv :=
            (hH4oth3 fv (Ne.symm hheadNeFv) (Ne.symm hdeclNeFv) hfvNeFid hfvNeBn hfvNeD).trans hH3fv
          have hH6fvEq : H6 fv = some eoFv := (sfaSt_decSharedAt_ne hfvNeFid).trans
            ((sfaSt_decSharedAt_ne (Ne.symm hdeclNeFv)).trans hH4fv)
          rcases hFv6 with ⟨fp', hcFv, _⟩
          obtain ⟨hothFv, hpayFv⟩ := ctor_other_pay_of_some hH6fvEq hcFv
          have hfpEq : fp' = fidp := by
            rw [hpayFv] at hFvCh; dsimp only [LkObjPayload.children] at hFvCh
            injection hFvCh
          subst hfpEq
          exact ⟨eoFv, _, hH6fvEq, hFvRc1, hothFv, hpayFv⟩
        have hStuck06 : ∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H6 q = some o :=
          fun q o hq hsk =>
            have h1 := hStuck01 q o hq hsk
            have h2 := sfaSt_stuck_incAtN h1 hsk
            have hqf : q ≠ fv := fun heq => by subst heq; rw [hfvFresh0] at hq; cases hq
            have h3 := (hH3oth q hqf).trans h2
            have h4 := hStuck34 q o h3 hsk
            sfaSt_stuck_decSharedAt (sfaSt_stuck_decSharedAt h4 hsk) hsk
        obtain ⟨hothH6, hpayH6⟩ := ctor_other_pay_of_some hH6head hCtorHead6
        obtain ⟨hothD6, hpayD6⟩ := ctor_other_pay_of_some hH6decl hCtorDecl6
        obtain ⟨scF6, hothF6, hpayF6⟩ := liveName_ctor2_of_children hSt6.2.2.1 hH6fid hFid6 hFch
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
                · rcases liveExprIn_liveObjAt_fr hd with h0 | hsc | ⟨oc, hoc⟩
                  · exact False.elim (liveExprIn_ne_zero_fr hd h0)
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
                obtain ⟨scM, hothM, hpayM⟩ := liveName_ctor2_of_children hSt6.2.2.1 hH6np hNpNm6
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

/-- Direct real-C0 `Func.wp` corollary of **Target 1** (`lk_lctx_mk_cdecl_fresh.body`)! -/
theorem sfa_mkCdeclFresh_wp {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng H R A F Δ lps k m}
    {bnP dP : BitVec 64} {biW : BitVec 32} {nm : LkName} {dE : LkExpr} {bi : LkBinderInfo}
    {A' : VExpr} {uA : VLevel} {Q : Post [i64]} {X : XPost} {Γ : Env}
    (hNext : Γ.Has "lk_ngen_next" lkNgenNextExtSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hFVar : Γ.Has "lk_expr_mk_fvar" lkExprMkFVarExtSpec)
    (hMkC : Γ.Has "lk_lctx_mk_cdecl" lkLctxMkCdeclExtSpec)
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hst24 : cfg.base.st + 24#64 ≠ 0#64)
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, A, F) Δ lps k m)
    (hbn : LiveNameIn H bnP nm) (hd : LiveExprIn H dP dE) (hbi : biW = bi.toU8.setWidth 32)
    (hlc : lkExprLC dE)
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
    Func.wp Γ lk_lctx_mk_cdecl_fresh.body
      (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64, bnP, dP, biW, ()) m Q X :=
  lk_lctx_mk_cdecl_fresh_ext_wp Γ hNext hInc hDec hFVar hMkC _ m Q X
    (sfa_mkCdeclFresh_ok hMeta hst24 hm hbn hd hbi hlc hcoh htr hBu hAT hQ)

/-- **Target 2 (`sfa_mkLdeclFresh_ok`):** Full `lk_lctx_mk_ldecl_fresh` spec discharge on
`SfAlgLctxInvAt` (`LkTwoZoneExtInv` + `LkRcInv` + `LiveVLCtxChainWfCastB` + `lkNameGenMem` at
`st + 24#64`) with full `UINT_MAX` prefix rotation, OOM rollback, `LkLctxPushGeom`,
`LiveLetBindersIn` extension, `vLCtxFreshFVar`, and `∀ avoidP avoid, LiveExprIn H avoidP avoid →
lkExprNoFVar fid avoid`! -/
theorem sfa_mkLdeclFresh_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng H R A F Δ lps k m}
    {lnP tyP valP : BitVec 64} {nm : LkName} {tyE valE : LkExpr}
    {ty' val' : VExpr} {uTy : VLevel} {Q : Post [i64]} {X : XPost}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hst24 : cfg.base.st + 24#64 ≠ 0#64)
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, A, F) Δ lps k m)
    (hln : LiveNameIn H lnP nm) (hty : LiveExprIn H tyP tyE) (hval : LiveExprIn H valP valE)
    (hlcT : lkExprLC tyE) (hlcV : lkExprLC valE)
    (hcohT : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ tyE)
    (hcohV : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ valE)
    (htrT : TrExprS env lkenv lps Δ tyE ty') (htrV : TrExprS env lkenv lps Δ valE val')
    (hBu : InBound (uTy.eval v))
    (hTyS : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort uTy))
    (hValT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx val' ty')
    (hQ : ∀ fv H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (fv = 0#64 → ∃ ng', (ng' = ng ∨ ng' = (lkNgenNextPure ng).2) ∧
        SfAlgLctxInvAt cfg Ψ fvSt ng' H' (R, A, F) Δ lps k m') →
      (fv ≠ 0#64 → ∃ head head' dp idxp fidp ngPfx idx,
        let fid := (lkNgenNextPure ng).1
        let fvSt' := fun id => if id = fid then some (.ldecl tyE valE) else fvSt id
        SfFVarStore.Le fvSt fvSt' ∧
        (∃ R0, (cell64 (cfg.base.tc + 8#64) head ⋆ R0) m) ∧
        (∃ R', (cell64 (cfg.base.tc + 8#64) head' ⋆ R') m') ∧
        LkLctxPushGeom H H' head head' dp fv fidp ngPfx ∧
        LiveNameIn H ngPfx ng.pfx ∧
        SfAlgLctxInvAt cfg Ψ fvSt' (lkNgenNextPure ng).2 H' (rcAdd1 R fv, A, F)
          (Δ.pushLet (some fid) ty' val') lps k m' ∧
        LkTwoZoneCtor H' LkPersistMap.empty head' 0 [dp, head] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H' LkPersistMap.empty dp 1 [idxp, fidp, lnP, tyP, valP] [] ∧
        LiveNatIn H' idxp idx ∧ LiveNameIn H' fidp fid ∧ LiveNameIn H' lnP nm ∧
        LiveExprIn H' tyP tyE ∧ LiveExprIn H' valP valE ∧ LiveExprIn H' fv (.fvar fid) ∧
        vLCtxFreshFVar Δ fid ∧
        (∀ avoidP avoid, LiveExprIn H avoidP avoid → lkExprNoFVar fid avoid) ∧
        (∀ sh bs, LiveLetBindersIn LiveExprIn H sh bs head →
          LiveLetBindersIn LiveExprIn H' sh ((fid, nm, tyE, valE) :: bs) head')) →
      Q (fv, ()) m') :
    lkLctxMkLdeclFreshExtSpec (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64,
      lnP, tyP, valP, ()) m Q X := by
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
  dsimp only [lkLctxMkLdeclFreshExtSpec]
  rw [ite_eq_right (fun h => h.elim cfg.base.tc8Ne hst24)]
  refine sfaSt_ngenNext_spec hSt0 fun fidp H1 m1 hle01 hOom1 hOk1 => ?_
  by_cases hf0 : fidp = 0#64
  · rw [ite_eq_left hf0]
    exact hQ 0#64 H1 m1 hle01 (fun _ => ⟨ng, Or.inl rfl, (hOom1 hf0).pack⟩) fun h => absurd rfl h
  · rw [ite_eq_right hf0]
    obtain ⟨ngPfx1, ngIdx1, hfidFr0, hext01, hfidNm1, hSt1, eoF, boxK, hH1fid, hFrc1, hFch, hBoxK,
      hNgPfx1Rel, hStuck01⟩ := hOk1 hf0
    have hfidNeLn : fidp ≠ lnP := (lkLiveObjAt_ne_of_fresh hfidFr0 (liveNameIn_ne_zero_f hfidNm1)
      (hSt1.2.2.1 fidp eoF hH1fid).2 (liveNameIn_liveObjAt_f hln)).symm
    have hfidNeTy : fidp ≠ tyP := (lkLiveObjAt_ne_of_fresh hfidFr0 (liveNameIn_ne_zero_f hfidNm1)
      (hSt1.2.2.1 fidp eoF hH1fid).2 (liveExprIn_liveObjAt_fr hty)).symm
    have hfidNeVal : fidp ≠ valP := (lkLiveObjAt_ne_of_fresh hfidFr0 (liveNameIn_ne_zero_f hfidNm1)
      (hSt1.2.2.1 fidp eoF hH1fid).2 (liveExprIn_liveObjAt_fr hval)).symm
    refine sfaSt_inc_spec hSt1 (liveNameIn_liveObjAt_f hfidNm1) fun m2 hext12 hSt2 => ?_
    have hext02 := LkHeapExt.trans hext01 hext12
    have hH2fid : (H1.incAtN fidp 1) fidp = some { eoF with hdr := lkIncRcN eoF.hdr 1 } := by
      simp [LkHeapMap.incAtN, hH1fid, LkHeapMap.insert]
    have hFrc2 : (lkIncRcN eoF.hdr 1).rc = 2#32 := rc_inc_1_eq_2 hFrc1
    refine sfaSt_exprMkFVar_spec hSt2 (liveNameIn_mono hext12.1 hfidNm1)
      (lkNameFreshForGen_self hngLe0) fun fv H3 m3 hle23 hSt3 hfvOk => ?_
    have hle03 : LkHeapLeOn (sfRcReach cfg H R) H H3 :=
      sfaSt_hle_reach_trans hnd0 hR0live
        (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hext02.1.to_on hle23
    by_cases hfv0 : fv = 0#64
    · rw [ite_eq_left hfv0]; rw [ite_eq_left hfv0] at hSt3
      refine sfaSt_dec_spec hSt3 fun _ H4 m4 hle34 hSt4 => ?_
      have hle04 := sfaSt_hle_reach_trans hnd0 hR0live (fun _ h => h) hle03 hle34
      exact hQ 0#64 H4 m4 hle04 (fun _ => ⟨(lkNgenNextPure ng).2, Or.inr rfl, hSt4.pack⟩)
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
      refine sfaSt_lctxMkLdecl_spec hMeta hSt3
        (liveNameIn_mono hext23.1 (liveNameIn_mono hext12.1 hfidNm1))
        (liveNameIn_mono hext03.1 hln) (liveExprIn_mono hext03.1 hty)
        (liveExprIn_mono hext03.1 hval) hfidNeLn hfidNeTy hfidNeVal
        (lkNameFreshForGen_self hngLe0) hFreshDelta hNoneSt hlcT hlcV hcohT hcohV htrT htrV
        hBu hTyS hValT fun decl H4 m4 hle34 hOom4 hOk4 => ?_
      have hle04 : LkHeapLeOn (sfRcReach cfg H R) H H4 :=
        sfaSt_hle_reach_trans hnd0 hR0live
          (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hext03.1.to_on hle34
      by_cases hd0 : decl = 0#64
      · rw [ite_eq_left hd0]
        have hSt4Oom := hOom4 hd0
        refine sfaSt_dec_spec hSt4Oom fun _ H5 m5 hle45 hSt5 => ?_
        have hle05 := sfaSt_hle_reach_trans hnd0 hR0live
          (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega) hle04 hle45
        refine sfaSt_dec_spec hSt5 fun _ H6 m6 hle56 hSt6 => ?_
        have hle06 := sfaSt_hle_reach_trans hnd0 hR0live (fun _ h => h) hle05 hle56
        exact hQ 0#64 H6 m6 hle06 (fun _ => ⟨(lkNgenNextPure ng).2, Or.inr rfl, hSt6.pack⟩)
          fun h => absurd rfl h
      · rw [ite_eq_right hd0]
        obtain ⟨head', hheadFr3, hdeclFr3, hheadNeDecl, hext34, hCtorHead4, hCtorDecl4, hIdx4,
          hSt4, ⟨eoN, hH4head, hNrc1, hNch⟩, ⟨eoD, hH4decl, hDrc2, hDch⟩, hH4fidFn, hH4oth3,
          hStuck34⟩ := hOk4 hd0
        have hext04 := LkHeapExt.trans hext03 hext34
        have hH4fid := hH4fidFn _ hH3fid
        have hFrc3 : (lkIncRcN (lkIncRcN eoF.hdr 1) 1).rc = 3#32 := rc_inc_2_eq_3 hFrc2
        have hDnl : LkDecNonFreeAt H4 decl :=
          Or.inr (Or.inr ⟨eoD, hH4decl, by rw [hDrc2]; decide⟩)
        refine sfaSt_dec_nonfree_spec hSt4 hDnl fun m5 hSt5 => ?_
        let H5 := H4.decSharedAt decl
        have hle45 := lkHeapLe_of_decSharedAt H4 decl
        have hdeclNeFid : decl ≠ fidp := fun heq => by
          subst heq; rw [hdeclFr3] at hH3fid; cases hH3fid
        have hH5fid : H5 fidp = some { eoF with hdr := lkIncRcN (lkIncRcN eoF.hdr 1) 1 } :=
          (sfaSt_decSharedAt_ne (Ne.symm hdeclNeFid)).trans hH4fid
        have hFnl : LkDecNonFreeAt H5 fidp :=
          Or.inr (Or.inr ⟨_, hH5fid, by rw [hFrc3]; decide⟩)
        have hSt5Comm : SfAlgLctxStateAt cfg Ψ
            (fun id => if id = (lkNgenNextPure ng).1 then some (.ldecl tyE valE) else fvSt id)
            (lkNgenNextPure ng).2 { dyn with head := head', numIdx := dyn.numIdx + 1#64 }
            cs R_pin ngPfx1 ngIdx1 H5 (rcAdd1 (rcAdd1 R fv) fidp) A F
            (Δ.pushLet (some (lkNgenNextPure ng).1) ty' val') lps k m5 := by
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
          have hEq46 : H6 q = H4 q := (sfaSt_decSharedAt_ne hqf).trans (sfaSt_decSharedAt_ne hqd)
          rw [hEq46] at hq'; exact hext04.2 q o o' n hq hq' hgt
        have hheadNeFv : head' ≠ fv := fun heq => by subst heq; rw [hheadFr3] at hH3fv; cases hH3fv
        have hheadNeFid : head' ≠ fidp := fun heq => by
          subst heq; rw [hheadFr3] at hH3fid; cases hH3fid
        have hdeclNeFv : decl ≠ fv := fun heq => by subst heq; rw [hdeclFr3] at hH3fv; cases hH3fv
        have hH6head : H6 head' = some eoN :=
          (sfaSt_decSharedAt_ne hheadNeFid).trans
            ((sfaSt_decSharedAt_ne hheadNeDecl).trans hH4head)
        have hH6decl : H6 decl = some { eoD with hdr := lkDecRc1 eoD.hdr } :=
          (sfaSt_decSharedAt_ne hdeclNeFid).trans (by
            unfold H5 LkHeapMap.decSharedAt; rw [hH4decl]; simp [LkHeapMap.insert])
        have hDrc1' : (lkDecRc1 eoD.hdr).rc = 1#32 := rc_dec_2_eq_1 hDrc2
        have hH6fid : H6 fidp =
            some { eoF with hdr := lkDecRc1 (lkIncRcN (lkIncRcN eoF.hdr 1) 1) } := by
          unfold H6 LkHeapMap.decSharedAt; rw [hH5fid]; simp [LkHeapMap.insert]
        have hFrc2' : (lkDecRc1 (lkIncRcN (lkIncRcN eoF.hdr 1) 1)).rc = 2#32 :=
          rc_dec_3_eq_2 hFrc3
        have hCtorHead6 := lkTwoZoneCtor_of_heapLe hle46 hCtorHead4
        have hCtorDecl6 := lkTwoZoneCtor_of_heapLe hle46 hCtorDecl4
        have hIdx6 := liveNatIn_mono hle46 hIdx4
        have hFid6 := liveNameIn_mono (LkHeapLe.trans (LkHeapExt.trans hext12
          (LkHeapExt.trans hext23 hext34)).1 hle46) hfidNm1
        have hLn6 := liveNameIn_mono hext06.1 hln
        have hTy6 := liveExprIn_mono hext06.1 hty
        have hVal6 := liveExprIn_mono hext06.1 hval
        have hFv6 := liveExprIn_mono (LkHeapLe.trans hext34.1 hle46) hfvLive3
        have hH6fv : ∃ eoFv' scFv, H6 fv = some eoFv' ∧ eoFv'.hdr.rc = 1#32 ∧
            eoFv'.hdr.other.toNat = 1 ∧ eoFv'.pay = .ctor [fidp] scFv := by
          have hfvNeLn : fv ≠ lnP :=
            (lkLiveObjAt_ne_of_fresh hfvFresh0 hfv0 (hSt3.2.2.1 fv eoFv hH3fv).2
              (liveNameIn_liveObjAt_f hln)).symm
          have hfvNeTy : fv ≠ tyP :=
            (lkLiveObjAt_ne_of_fresh hfvFresh0 hfv0 (hSt3.2.2.1 fv eoFv hH3fv).2
              (liveExprIn_liveObjAt_fr hty)).symm
          have hfvNeVal : fv ≠ valP :=
            (lkLiveObjAt_ne_of_fresh hfvFresh0 hfv0 (hSt3.2.2.1 fv eoFv hH3fv).2
              (liveExprIn_liveObjAt_fr hval)).symm
          have hH4fv : H4 fv = some eoFv :=
            (hH4oth3 fv (Ne.symm hheadNeFv) (Ne.symm hdeclNeFv) hfvNeFid hfvNeLn hfvNeTy
              hfvNeVal).trans hH3fv
          have hH6fvEq : H6 fv = some eoFv := (sfaSt_decSharedAt_ne hfvNeFid).trans
            ((sfaSt_decSharedAt_ne (Ne.symm hdeclNeFv)).trans hH4fv)
          rcases hFv6 with ⟨fp', hcFv, _⟩
          obtain ⟨hothFv, hpayFv⟩ := ctor_other_pay_of_some hH6fvEq hcFv
          have hfpEq : fp' = fidp := by
            rw [hpayFv] at hFvCh; dsimp only [LkObjPayload.children] at hFvCh
            injection hFvCh
          subst hfpEq
          exact ⟨eoFv, _, hH6fvEq, hFvRc1, hothFv, hpayFv⟩
        have hStuck06 : ∀ q o, H q = some o → o.hdr.rc = lkRcStuckSt → H6 q = some o :=
          fun q o hq hsk =>
            have h1 := hStuck01 q o hq hsk
            have h2 := sfaSt_stuck_incAtN h1 hsk
            have hqf : q ≠ fv := fun heq => by subst heq; rw [hfvFresh0] at hq; cases hq
            have h3 := (hH3oth q hqf).trans h2
            have h4 := hStuck34 q o h3 hsk
            sfaSt_stuck_decSharedAt (sfaSt_stuck_decSharedAt h4 hsk) hsk
        obtain ⟨hothH6, hpayH6⟩ := ctor_other_pay_of_some hH6head hCtorHead6
        obtain ⟨hothD6, hpayD6⟩ := ctor_other_pay_of_some hH6decl hCtorDecl6
        obtain ⟨scF6, hothF6, hpayF6⟩ := liveName_ctor2_of_children hSt6.2.2.1 hH6fid hFid6 hFch
        have hGeom : LkLctxPushGeom H H6 dyn.head head' decl fv fidp ngPfx :=
          { ext := hext06, headFresh := hheadFr0, dpFresh := hdeclFr0, fvFresh := hfvFresh0,
            fidFresh := hfidFr0, headNeDp := hheadNeDecl, headNeFv := hheadNeFv,
            headNeFid := hheadNeFid, dpNeFv := hdeclNeFv, dpNeFid := hdeclNeFid,
            fvNeFid := hfvNeFid,
            headObj := ⟨eoN, _, hH6head, hNrc1, hothH6, hpayH6⟩,
            dpObj := ⟨{ eoD with hdr := lkDecRc1 eoD.hdr }, lkBox dyn.numIdx, [lnP, tyP, valP], _,
              hH6decl, hDrc1', hothD6, hpayD6, lkBox_isTaggedScalar_f dyn.numIdx,
              fun c hc => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl | rfl
                · rcases liveNameIn_liveObjAt_f hln with h0 | hsc | ⟨oc, hoc⟩
                  · exact False.elim (liveNameIn_ne_zero_f hln h0)
                  · exact Or.inl hsc
                  · exact Or.inr ⟨oc, hoc⟩
                · rcases liveExprIn_liveObjAt_fr hty with h0 | hsc | ⟨oc, hoc⟩
                  · exact False.elim (liveExprIn_ne_zero_fr hty h0)
                  · exact Or.inl hsc
                  · exact Or.inr ⟨oc, hoc⟩
                · rcases liveExprIn_liveObjAt_fr hval with h0 | hsc | ⟨oc, hoc⟩
                  · exact False.elim (liveExprIn_ne_zero_fr hval h0)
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
                obtain ⟨scM, hothM, hpayM⟩ := liveName_ctor2_of_children hSt6.2.2.1 hH6np hNpNm6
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
            hCtorHead6, hCtorDecl6, hIdx6, hFid6, hLn6, hTy6, hVal6, hFv6, hFreshDelta,
            (fun avoidP avoid hav => hfvFr0 avoidP avoid hav 0),
            (fun sh bs hbs => ⟨decl, dyn.head, lkBox dyn.numIdx, fidp, lnP, tyP, valP,
              dyn.numIdx.toNat, hCtorHead6, hCtorDecl6, hIdx6, hFid6, hLn6, hTy6, hVal6,
              liveLetBindersIn_mono_on (S := fun _ => True) hext06.1.to_on (heapClosed_true H)
                (fun _ _ _ he => liveExprIn_mono hext06.1 he) trivial hbs⟩)⟩

/-- Direct real-C0 `Func.wp` corollary of **Target 2** (`lk_lctx_mk_ldecl_fresh.body`)! -/
theorem sfa_mkLdeclFresh_wp {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng H R A F Δ lps k m}
    {lnP tyP valP : BitVec 64} {nm : LkName} {tyE valE : LkExpr}
    {ty' val' : VExpr} {uTy : VLevel} {Q : Post [i64]} {X : XPost} {Γ : Env}
    (hNext : Γ.Has "lk_ngen_next" lkNgenNextExtSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hFVar : Γ.Has "lk_expr_mk_fvar" lkExprMkFVarExtSpec)
    (hMkL : Γ.Has "lk_lctx_mk_ldecl" lkLctxMkLdeclExtSpec)
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hst24 : cfg.base.st + 24#64 ≠ 0#64)
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, A, F) Δ lps k m)
    (hln : LiveNameIn H lnP nm) (hty : LiveExprIn H tyP tyE) (hval : LiveExprIn H valP valE)
    (hlcT : lkExprLC tyE) (hlcV : lkExprLC valE)
    (hcohT : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ tyE)
    (hcohV : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ valE)
    (htrT : TrExprS env lkenv lps Δ tyE ty') (htrV : TrExprS env lkenv lps Δ valE val')
    (hBu : InBound (uTy.eval v))
    (hTyS : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort uTy))
    (hValT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx val' ty')
    (hQ : ∀ fv H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      (fv = 0#64 → ∃ ng', (ng' = ng ∨ ng' = (lkNgenNextPure ng).2) ∧
        SfAlgLctxInvAt cfg Ψ fvSt ng' H' (R, A, F) Δ lps k m') →
      (fv ≠ 0#64 → ∃ head head' dp idxp fidp ngPfx idx,
        let fid := (lkNgenNextPure ng).1
        let fvSt' := fun id => if id = fid then some (.ldecl tyE valE) else fvSt id
        SfFVarStore.Le fvSt fvSt' ∧
        (∃ R0, (cell64 (cfg.base.tc + 8#64) head ⋆ R0) m) ∧
        (∃ R', (cell64 (cfg.base.tc + 8#64) head' ⋆ R') m') ∧
        LkLctxPushGeom H H' head head' dp fv fidp ngPfx ∧
        LiveNameIn H ngPfx ng.pfx ∧
        SfAlgLctxInvAt cfg Ψ fvSt' (lkNgenNextPure ng).2 H' (rcAdd1 R fv, A, F)
          (Δ.pushLet (some fid) ty' val') lps k m' ∧
        LkTwoZoneCtor H' LkPersistMap.empty head' 0 [dp, head] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H' LkPersistMap.empty dp 1 [idxp, fidp, lnP, tyP, valP] [] ∧
        LiveNatIn H' idxp idx ∧ LiveNameIn H' fidp fid ∧ LiveNameIn H' lnP nm ∧
        LiveExprIn H' tyP tyE ∧ LiveExprIn H' valP valE ∧ LiveExprIn H' fv (.fvar fid) ∧
        vLCtxFreshFVar Δ fid ∧
        (∀ avoidP avoid, LiveExprIn H avoidP avoid → lkExprNoFVar fid avoid) ∧
        (∀ sh bs, LiveLetBindersIn LiveExprIn H sh bs head →
          LiveLetBindersIn LiveExprIn H' sh ((fid, nm, tyE, valE) :: bs) head')) →
      Q (fv, ()) m') :
    Func.wp Γ lk_lctx_mk_ldecl_fresh.body
      (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64, lnP, tyP, valP, ()) m Q X :=
  lk_lctx_mk_ldecl_fresh_ext_wp Γ hNext hInc hDec hFVar hMkL _ m Q X
    (sfa_mkLdeclFresh_ok hMeta hst24 hm hln hty hval hlcT hlcV hcohT hcohV htrT htrV hBu hTyS
      hValT hQ)


end

#assert_std3 sfaSt_exprMkFVar_stuck_spec
#assert_std3 sfaSt_exprMkFVar_spec
#assert_std3 sfaSt_ldeclMkCdecl_stuck_spec
#assert_std3 sfaSt_ldeclMkCdecl_spec
#assert_std3 sfaSt_ldeclMkLdecl_spec
#assert_std3 sfaSt_lctxMkCdecl_stuck_spec
#assert_std3 sfaSt_lctxMkCdecl_spec
#assert_std3 sfaSt_lctxMkLdecl_spec
#assert_std3 LkLctxPushGeom
#assert_std3 sfa_mkCdeclFresh_ok
#assert_std3 sfa_mkCdeclFresh_wp
#assert_std3 sfa_mkLdeclFresh_ok
#assert_std3 sfa_mkLdeclFresh_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFresh
