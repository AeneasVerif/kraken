/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpAll
import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E Unified `15/15` `TcLowerDefEqInvH` Assembly (`SF-D5a` + `SF-D5b` → `SF-C2`)
(`SingleFile/UnivTcFullAssemblyWpDefEq`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-E assembly snapping BOTH:
- **`SF-D5a`** (`9/9` structural/binding/app/args/unit-like/eta WPs directly on 19-rule
  `IsDefEqCastB` + `sfAssemblyFrameOps` + `SfAssemblyInvH`!), AND
- **`SF-D5b`** (`6/6` delta/post-delta + `try_unfold_proj_app{,_sort}` WPs directly on 19-rule
  `IsDefEqCastB` + `SfAssemblyInvH`, unconditional across `Sort 0..8`!)

directly into `SF-C2`'s `UnivTcFullCicCic3.TcLowerDefEqInvH` on ONE common `SfAssemblyInvH` +
`sfAssemblyExtEnv Ψ Γalg` — eliminating `Sf2cStructHToSfC2Bridge`, `Sf2dToSfC2Bridge`, and
`SfDefEqWaveBEdgeGaps`!

1. **Direct Compiled-C0 `lk_env_find_rt` (`sfAssembly_envFindRt_ok`)**:
   - Discharges `lkSfEnvFindRtLocalSpec` directly from `lkEnvLiveMemVerCov` via
     `lkEnvLiveMem_to_sfEnvFindLocal` (`H' = H`, `m' = m`, `0` extra assumptions!), proving both
     `lkenv.find? nm = some ci` AND `ci.name = nm`!
2. **Direct `SF-D5b` (`TcLowerDefEqDeltaPartCastH`, `13/15` Compiled C0!)**:
   - Discharges `13/15` fields of `TcLiveDeltaExternsCastH` directly from `sfAssemblyExtEnv Ψ Γalg`
     (`11` compiled C0 specs + `sfu_setErr_ext_spec` + `sfAssembly_envFindRt_local_ok`), isolating
     ONLY the `2` genuinely non-immortal/cache externs (`levEqv_ok`, `psetContains_fail_ok`) in
     `SfAssemblyDeltaAlgExt`!
   - Plugs straight into `tcLowerDefEqDeltaPartCastH_of_cicInvH` via
     `sfAssemblyInvH_to_liveHeapBackedCastH`!
3. **Direct `SF-D5a` (`TcLowerDefEqStructCastBPartH`, `40/56` Compiled C0 + `hcic`!)**:
   - Discharges `40/56` fields of `TcDefEqStructCastBLowerH` directly from real compiled C0 +
     `hcic` + `SfAssemblyInvH` (`inv_*`, `inc`/`dec`/`setErr`/`exprEqv`/`hasLooseBvars`,
     `tag`/`ctorGet`/`binderInfo`/`box`/`getApp*`/`vecNextCap`/`u64VecAlloc_fresh`/`u64VecFillFwd`/
     `u64VecFree`/`envFind`/all `14` `cinfo`/`induct`/`ctor`/`listHead`/`natToU64Sat`/`recVal`
     accessors!), isolating ONLY the `16` uncompiled/growable-vec/builder/lctx-push externs in
     `SfAssemblyStructAlgExt`!
4. **Master `UnivTcFullCicCic3.TcLowerDefEqInvH` Assembly**:
   - `sfAssembly_tcLowerDefEqInvH_top_noEta_of_compiled`: **100% bit-for-bit verbatim `14/14`**
     `TcLowerDefEqInvH` at `InBound := fun _ => True` + `hnoEta`!
   - `sfAssembly_tcLowerDefEqInvH_noEta_of_compiled`: general `InBound` (including **`Sort 0..8`**!)
     discharging `13/14` fields verbatim from `SF-D5a` + `SF-D5b` with ONLY `try_eta_exp_realizes`
     isolated to match `SF-D5a`'s formal `obstruct_tryEtaExp_castB_topSort_no_hEtaSort`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec (lkZoneCore_unpack LkZoneCoreData)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt (LkTwoZoneExtInv)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge (isTaggedScalar_lkBox)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData (lkExpr_data_invariant)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
  (lkExprAppNumArgs lkAppSpineMem lkExprGetAppFnSpec lkExprGetAppNumArgsSpec)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3 (lkExprLevelsReduced)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel (lkLevelSize)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6 (lkLevelIsEquivalentSpec)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp (lkTcStateLiveCertMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
  (lkSfEnvFindRtLocalSpec lkEnvLiveMem_to_sfEnvFindLocal)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (lkEnvLiveMemVer)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
  hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpInst
  hiding LkLiveObjAtH lkLiveObjAtH_one lkLiveObjAtH_of_expr lkLiveObjAtH_of_name
    lkLiveObjAtH_mono_on lkLiveObjAtH_mono SameAppHeadH
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion lkLiveHeapInv_ctor_hdr_field)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInst (tcConcreteInvH_box)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpLower
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpUnit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullAssemblyWpDefEq leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)
local notation "t5" => ([i64, i64, i64, i64, i64] : List Ty)

local macro "mem_spec_q" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem q_mem_l {e : SpecEntry} {s1 s2 : List SpecEntry} (h : e ∈ s1) : e ∈ s1 ++ s2 :=
  List.mem_append_left s2 h

private theorem q_mem_r {e : SpecEntry} {s1 s2 : List SpecEntry} (h : e ∈ s2) : e ∈ s1 ++ s2 :=
  List.mem_append_right s1 h

private theorem has_st_q {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : ⟨nm, as, bs, S, false⟩ ∈ lkTcStateClosedSpecs) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  lkTcStateFullCert_lift_ext (q_mem_r h)

private theorem has_coreBr_q {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : ⟨nm, as, bs, S, false⟩ ∈ lkTcCoreBridgeSpecs) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  lkTcStateFullCert_lift_ext (q_mem_l (q_mem_l (q_mem_l (q_mem_r h))))

private theorem has_envRt_q {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  lkTcStateFullCert_lift_ext
    (q_mem_l (q_mem_l (q_mem_l (q_mem_l (q_mem_l (q_mem_l (q_mem_l (q_mem_l (q_mem_r h)))))))))

private theorem has_decl_q {Ψ : CodeSpecEnv} {Γalg : Env} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (h : ⟨nm, as, bs, S, false⟩ ∈ lkEnvDeclFullSpecs) :
    (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
  lkTcStateFullCert_lift_ext
    (q_mem_l (q_mem_l (q_mem_l (q_mem_l (q_mem_l (q_mem_l (q_mem_l (q_mem_r h))))))))

private theorem not_in_liveCert_q (nm : Sym)
    (hfalse : (lkTcStateLiveCertMod.fns.any fun f => f.name == nm) = false) :
    nm ∉ lkTcStateLiveCertMod.fns.map Fn.name := by
  intro hm; obtain ⟨f, hf, hfeq⟩ := List.mem_map.mp hm
  have ht : (lkTcStateLiveCertMod.fns.any fun f => f.name == nm) = true :=
    List.any_eq_true.mpr ⟨f, hf, beq_iff_eq.mpr hfeq⟩
  rw [hfalse] at ht; cases ht

private theorem lkNatSatValAt_of_liveNat_any_q {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {n : Nat} (hLH : LkLiveHeapInv rt H m) (hn : LiveNatIn H p n) :
    lkNatSatValAt p (lkNatToU64Sat n) m := by
  intro Q X hQ; dsimp only [lkNatToU64SatSpec]
  rcases hn with (⟨hle, rfl⟩ |
      ⟨_, e, mpAlloc, mpSize, mpD, limbs, limbCap, hHp, _, hpay, hmpD0, hms, hlen0,
        htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
  · have hlt : n < 2 ^ 63 := by unfold lkMaxSmallNat at hle; omega
    have hsat : lkNatToU64Sat n = BitVec.ofNat 64 n := by
      unfold lkNatToU64Sat; rw [ite_eq_left (by omega)]
    rw [ite_eq_left (isTaggedScalar_lkBox _)]
    have hEq : lkUnbox (lkBox (BitVec.ofNat 64 n)) = lkNatToU64Sat n := by
      rw [hsat]; apply BitVec.eq_of_toNat_eq; unfold lkUnbox lkBox
      have hsh : ((BitVec.ofNat 64 n <<< 1) ||| 1#64).toNat = n * 2 + 1 := by
        have h1 : BitVec.ofNat 64 n <<< 1 = BitVec.ofNat 64 (n * 2) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
            Nat.pow_one, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        rw [h1, BitVec.toNat_or, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
        apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
        cases i with
        | zero => simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (n * 2) / 2 = n by omega, show (1 : Nat) / 2 = 0 from rfl,
            show (n * 2 + 1) / 2 = n by omega, Nat.zero_testBit, Bool.or_false]
      rw [BitVec.toNat_ushiftRight, hsh, Nat.shiftRight_eq_div_pow, Nat.pow_one,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hEq]; exact hQ
  · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hLH hHp
    have hwfO : isTaggedScalar p = false ∧ e.pay.Wf e.hdr e.cap := by
      rcases hLH with ⟨_, hsep⟩
      obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
      have w := hwf p e hHp; exact ⟨w.2.1, w.2.2.2.2.2.1⟩
    rw [ite_eq_right (by rw [hwfO.1]; decide)]
    exact ⟨e, mpAlloc, mpSize, mpD, limbs, limbCap, R0, hpay, hwfO.2, hmpD0, hms, hlen0,
      htop, hobj, by rw [hval]; exact hQ⟩
  · cases hp

private theorem lkBinderPeelAt_any_q {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hLH : LkLiveHeapInv rt H m) : ∀ (k : Nat) (p : BitVec 64) (e : LkExpr),
      LiveExprIn H p e → ∃ out : Option (BitVec 64), lkBinderPeelAt k p out m ∧
        (∀ ep, out = some ep → ∃ eE, LiveExprIn H ep eE)
  | 0, p, e, he => ⟨some p, rfl, fun _ h => by cases h; exact ⟨e, he⟩⟩
  | k + 1, p, e, he => by
    cases e with
    | forallE _ _ body _ =>
      rcases he with ⟨np, dp, bp, hc, _, _, hb⟩
      obtain ⟨h0, hns, ⟨hdr, Rh, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
      obtain ⟨Rb, hcb⟩ := hfld 2 (by simp)
      have h24 : p + 8#64 + BitVec.ofNat 64 (8 * 2) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
      obtain ⟨out, hpeel, hsome⟩ := lkBinderPeelAt_any_q hLH k bp body hb
      refine ⟨out, ?_, hsome⟩
      dsimp only [lkBinderPeelAt]
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, Rh, hhdr, ?_⟩
      rw [ite_eq_left (Or.inl (BitVec.eq_of_toNat_eq htag))]
      exact ⟨bp, Rb, by simpa [h24] using hcb, hpeel⟩
    | lam _ _ body _ =>
      rcases he with ⟨np, dp, bp, hc, _, _, hb⟩
      obtain ⟨h0, hns, ⟨hdr, Rh, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
      obtain ⟨Rb, hcb⟩ := hfld 2 (by simp)
      have h24 : p + 8#64 + BitVec.ofNat 64 (8 * 2) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
      obtain ⟨out, hpeel, hsome⟩ := lkBinderPeelAt_any_q hLH k bp body hb
      refine ⟨out, ?_, hsome⟩
      dsimp only [lkBinderPeelAt]
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, Rh, hhdr, ?_⟩
      rw [ite_eq_left (Or.inr (BitVec.eq_of_toNat_eq htag))]
      exact ⟨bp, Rb, by simpa [h24] using hcb, hpeel⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | letE _ _ _ _ _ | lit _
    | mdata _ _ | proj _ _ _ =>
      have hct : ∃ tag objs sc,
          tag ≠ 7 ∧ tag ≠ 6 ∧ LkTwoZoneCtor H LkPersistMap.empty p tag objs sc := by
        first
        | (rcases he with ⟨_, hc, _⟩; exact ⟨_, _, _, by decide, by decide, hc⟩)
        | (rcases he with ⟨_, _, hc, _⟩; exact ⟨_, _, _, by decide, by decide, hc⟩)
        | (rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, _, by decide, by decide, hc⟩)
        | (rcases he with ⟨_, _, _, _, hc, _⟩; exact ⟨_, _, _, by decide, by decide, hc⟩)
      obtain ⟨tag, objs, sc, h7, h6, hc⟩ := hct
      obtain ⟨h0, hns, ⟨hdr, Rh, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
      refine ⟨none, ?_, fun _ h => by cases h⟩
      dsimp only [lkBinderPeelAt]
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, Rh, hhdr, ?_⟩
      rw [ite_eq_right (fun h => h.elim (fun h' => h7 (by rw [← htag, h']; rfl))
        (fun h' => h6 (by rw [← htag, h']; rfl)))]

private theorem lkAppHeadConstAt_any_q {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (hLH : LkLiveHeapInv rt H m) : ∀ (p : BitVec 64) (e : LkExpr),
      LiveExprIn H p e → ∃ (k : Nat) (out : BitVec 64), lkAppHeadConstAt k p out m ∧
        ∃ nm, LiveNameIn H out nm := by
  have go : ∀ {dom : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty dom tag objs sc → tag ≠ 5 → tag ≠ 4 →
      ∃ (k : Nat) (out : BitVec 64), lkAppHeadConstAt k dom out m ∧
        ∃ nm, LiveNameIn H out nm := by
    intro dom tag objs sc hc h5 h4
    obtain ⟨h0, hns, ⟨hdr, R0, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
    refine ⟨0, 1#64, ?_, .anonymous, rfl⟩
    dsimp only [lkAppHeadConstAt]
    rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
    refine ⟨hdr, R0, hhdr, fun ha => h5 (by rw [← htag, ha]; rfl), ?_⟩
    rw [ite_eq_right (fun ha => h4 (by rw [← htag, ha]; rfl))]
  intro p e; induction e generalizing p with
  | app fE _ ihf _ =>
    rintro ⟨fp, ap, hc, hf, _⟩
    obtain ⟨h0, hns, ⟨hdr, Rh, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
    obtain ⟨Rf, hcf⟩ := hfld 0 (by simp)
    obtain ⟨k, out, hat, hnm⟩ := ihf fp hf
    exact ⟨k + 1, out, ⟨h0, hns, hdr, fp, Rh, Rf, BitVec.eq_of_toNat_eq htag, hhdr,
      by simpa using hcf, hat⟩, hnm⟩
  | const nm _ =>
    rintro ⟨np, _, hc, hnp, _, _⟩
    obtain ⟨h0, hns, ⟨hdr, Rh, hhdr, htag⟩, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
    obtain ⟨Rn, hcn⟩ := hfld 0 (by simp)
    have htag4 : hdr.tag = 4#8 := BitVec.eq_of_toNat_eq htag
    refine ⟨0, np, ?_, nm, hnp⟩
    dsimp only [lkAppHeadConstAt]
    rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
    refine ⟨hdr, Rh, hhdr, by rw [htag4]; decide, ?_⟩
    rw [ite_eq_left htag4]; exact ⟨np, Rn, by simpa using hcn, rfl⟩
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rintro ⟨_, hc, _⟩; exact go hc (by decide) (by decide)
  | mdata _ _ =>
    rintro ⟨_, _, hc, _⟩; exact go hc (by decide) (by decide)
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rintro ⟨_, _, _, hc, _⟩; exact go hc (by decide) (by decide)
  | letE _ _ _ _ _ =>
    rintro ⟨_, _, _, _, hc, _⟩; exact go hc (by decide) (by decide)

public section

/-! ## 1. Direct Compiled-C0 `lk_env_find_rt` (`lkSfEnvFindRtLocalSpec`, `0` Assumptions!) -/

/-- Direct compiled-C0 `lk_env_find_rt` (`lkSfEnvFindRtLocalSpec`) on `SfAssemblyInvH`: pure
read-only same-heap (`H' = H`, `m' = m`) lookup directly from `lkEnvLiveMemVerCov` via
`lkEnvLiveMem_to_sfEnvFindLocal`, establishing BOTH `lkenv.find? nm = some ci` AND
`ci.name = nm` with **ZERO** extra assumptions! -/
theorem sfAssembly_envFindRt_local_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k envP nmP nm m}
    {Q : Post t1} {X : XPost}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (henvP : ∃ R4, (cell64 (cfg.base.st + 16#64) envP ⋆ R4) m)
    (hnm : LiveNameIn H nmP nm)
    (hQ : ∀ ci, (ci ≠ 0#64 → ∃ ciV, LiveCInfoIn H ci ciV ∧ ciV.name = nm ∧
      lkenv.find? nm = some ciV) → Q (ci, ()) m) :
    lkSfEnvFindRtLocalSpec (cfg.base.rt, cfg.base.pool, envP, nmP, ()) m Q X := by
  have hLH := sfAssemblyInvH_to_liveHeapInv hm
  have hwf := sfAssemblyInvH_to_heapWf hm
  rcases hm with ⟨_, _, ⟨dyn, cs, _, _, _, _, htc, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _, _⟩
  have hEnvEq : envP = cfg.base.envP := by
    obtain ⟨R4, hR4⟩ := henvP
    exact Option.some.inj ((loadVal_cell64 hR4).symm.trans (loadVal_cell64 (by fperm hmem)))
  subst hEnvEq
  let RenvRest : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
  have hFenvVer : (lkEnvLiveMemVer H cfg.base.envP cfg.base.envVer lkenv ⋆ RenvRest) m := by
    have h0 :
        (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ RenvRest) m := by
      dsimp only [RenvRest]; fperm hmem
    obtain ⟨m1, m2, hu, hd, hev, hr⟩ := sep_iff.mp h0
    exact sep_iff.mpr ⟨m1, m2, hu, hd, lkEnvLiveMemVerCov_to_ver hev, hr⟩
  have hFenv : (lkEnvLiveMem H cfg.base.envP lkenv ⋆ RenvRest) m := by
    obtain ⟨m1, m2, hu, hd, hev, hr⟩ := sep_iff.mp hFenvVer
    exact sep_iff.mpr ⟨m1, m2, hu, hd, hev.1, hr⟩
  have hEnvPow : ∀ cap Rc, (cell64 (cfg.base.envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
    intro cap Rc hcap hne0
    obtain ⟨mE, mF, huE, hdE, ⟨hE0, _, hPowE⟩, _⟩ := sep_iff.mp hFenvVer
    obtain ⟨_, _, cE, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE⟩ := hE0
    have hcapEq : cap = cE := by
      unfold lkEnvStructMem at hmE
      obtain ⟨Fe1, hE1⟩ : ∃ Fe1, (cell64 (cfg.base.envP + 8#64) cE ⋆ Fe1) mE := ⟨_, by fperm hmE⟩
      have h1 : (cell64 (cfg.base.envP + 8#64) cE ⋆ (Fe1 ⋆ Eq mF)) m := by
        have h0 := sep_iff.mpr ⟨mE, mF, huE, hdE, hE1, rfl⟩; fperm h0
      exact Option.some.inj ((loadVal_cell64 hcap).symm.trans (loadVal_cell64 h1))
    subst hcapEq; exact hPowE cap _ (by unfold lkEnvStructMem at hmE; fperm hmE) hne0
  have hKeyEq : ∀ ciV, lkenv.find? nm = some ciV → ciV.name = nm := by
    intro ciV hfind
    obtain ⟨mE, _, _, _, hE0, _⟩ := sep_iff.mp hFenv
    obtain ⟨_, _, _, _, _, _, _, _, _, slots, _, _, _, _, hsnd, hcomp, _⟩ := hE0
    obtain ⟨ent, hmemE, hst, hnmE, _, _⟩ := hcomp nm ciV hfind
    obtain ⟨nm', ci', hnm', _, _, hciNm, hfind'⟩ := hsnd ent hmemE hst
    have hEqNm : nm' = nm := liveNameIn_func hwf hnm' hnmE
    rw [hEqNm, hfind] at hfind'; cases hfind'; exact hciNm.trans hEqNm
  dsimp only [lkSfEnvFindRtLocalSpec]
  exact lkEnvLiveMem_to_sfEnvFindLocal hLH htc.1 hnm hFenv hEnvPow fun ci hci =>
    hQ ci fun hne =>
      let ⟨ciV, hlive, hfind⟩ := hci hne
      ⟨ciV, hlive, hKeyEq ciV hfind, hfind⟩

/-! ## 2. Direct `SF-D5b` (`TcLowerDefEqDeltaPartCastH`, `13/15` Compiled C0!) -/

/-- Minimal **2-field** `SF-D5b` delta extern boundary on `SfAssemblyInvH` +
`sfAssemblyExtEnv Ψ Γalg` (`13/15` fields of `TcLiveDeltaExternsCastH` — all `11` compiled C0 specs
+ `setErr_cps_spec` + `envFind_ok`! — are discharged directly from real compiled C0!). -/
structure SfAssemblyDeltaAlgExt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env) : Prop
    where
  levEqv_ok : ∀ H Fr Δ lps k q1 q2 u1 u2 m (Q' : Post [i32]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    (∃ R, (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
      cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ R) m) →
    LiveLevelIn H q1 u1 → LiveLevelIn H q2 u2 →
    lkLevelSize u1 < 2 ^ 60 → lkLevelSize u2 < 2 ^ 60 →
    (∀ r H' m', LkHeapExt H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ v1 v2,
        lkLevelToVLevel lps u1 = some v1 → lkLevelToVLevel lps u2 = some v2 → v1.Equiv v2) →
      Q' (r, ()) m') →
    lkCps lkLevelIsEquivalentSpec (cfg.base.rt, cfg.base.pool, q1, q2, ()) Q' m
  psetContains_fail_ok : ∀ H Fr Δ lps k a b aE bE m (Q : Post [i32]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    (∃ R, (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
      cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ R) m) →
    LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r H' m', LkHeapExt H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_pset_contains" t5 [i32]
      (cfg.base.rt, cfg.base.pool, cfg.base.st + 184#64, a, b, ()) m Q (fun _ _ _ _ => False)

/-- Direct `15/15` `TcLiveDeltaExternsCastH` on `SfAssemblyInvH` + `sfAssemblyExtEnv Ψ Γalg`
(`13/15` fields discharged directly from real compiled C0!). -/
theorem sfAssembly_liveDeltaExterns_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env)
    (hD : SfAssemblyDeltaAlgExt cfg Ψ Γalg) :
    TcLiveDeltaExternsCastH SfAssemblyFrame cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc
      (SfAssemblyInvH cfg Ψ) lkLevelIsEquivalentSpec lkSfEnvFindRtLocalSpec
      (sfAssemblyExtEnv Ψ Γalg) := by
  have hEx := sfAssemblyCore_extraCompiledSpecs Ψ
  have hLift : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (lkTcStateLiveCertMod.fns.any fun f => f.name == nm) = false →
      (sfAssemblyCoreCompiledEnv Ψ).Has nm S → (sfAssemblyExtEnv Ψ Γalg).Has nm S :=
    fun hN hHas => sfAssemblyCore_lift_ext (not_in_liveCert_q _ hN) hHas
  exact
    { ctorGet_spec := has_envRt_q (by mem_spec_q lkEnvRuntimeSpecs)
      tag_spec := has_envRt_q (by mem_spec_q lkEnvRuntimeSpecs)
      nameEq_spec := has_envRt_q (by mem_spec_q lkEnvRuntimeSpecs)
      natBeq_spec := has_envRt_q (by mem_spec_q lkEnvRuntimeSpecs)
      getAppFn_spec := has_coreBr_q (by mem_spec_q lkTcCoreBridgeSpecs)
      cinfoName_spec := has_decl_q (by mem_spec_q lkEnvDeclFullSpecs)
      cinfoHints_spec := has_decl_q (by mem_spec_q lkEnvDeclFullSpecs)
      rhCompare_spec := has_decl_q (by mem_spec_q lkEnvDeclFullSpecs)
      rhIsRegular_spec := has_decl_q (by mem_spec_q lkEnvDeclFullSpecs)
      levelListEquiv_spec := hLift (by t_kernel_rfl) hEx.has_levelListEquiv
      isDelta_spec := hLift (by t_kernel_rfl) hEx.has_isDelta
      levEqv_ok := hD.levEqv_ok
      setErr_cps_spec := fun H Fr Δ lps k m Q' ⟨fvSt, R, hb, hw, hp⟩ hQ =>
        sfu_setErr_ext_spec hb hw (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          fun H' m' he' hw' hb' hhd =>
            hQ H' m' he' ⟨fvSt, R, hb', hw', fun h hh => hhd h (hp h hh)⟩
      envFind_ok := fun H Fr Δ lps k envP nmP nm m Q' hm hptrs _ hnm hQ => by
        obtain ⟨R0, hR0⟩ := hptrs
        exact sfAssembly_envFindRt_local_ok hm ⟨_, by fperm hR0⟩ hnm fun ci hci =>
          hQ ci H m (LkHeapExt.refl H) hm fun hne =>
            let ⟨ciV, hlive, hnmEq, _⟩ := hci hne; ⟨ciV, hlive, hnmEq⟩
      psetContains_fail_ok := hD.psetContains_fail_ok }

/-- Direct **`SF-D5b`** `TcLowerDefEqDeltaPartCastH` (`5/5` second-half `DefEq` +
`try_unfold_proj_app{,_sort}`, unconditional across `Sort 0..8`!) on `SfAssemblyInvH` +
`sfAssemblyExtEnv Ψ Γalg`! -/
theorem sfAssembly_tcLowerDefEqDeltaPart_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env)
    (hdm : TcDeltaCastMeta InBound bud env oc lkenv)
    (hcic : TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfAssemblyExtEnv Ψ Γalg))
    (hD : SfAssemblyDeltaAlgExt cfg Ψ Γalg) :
    TcLowerDefEqDeltaPartCastH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.tc (SfAssemblyInvH cfg Ψ) (sfAssemblyExtEnv Ψ Γalg) :=
  tcLowerDefEqDeltaPartCastH_of_cicInvH hdm hcic (sfAssemblyInvH_to_liveHeapBackedCastH cfg Ψ)
    (sfAssembly_liveDeltaExterns_of_compiled cfg Ψ Γalg hD)

/-! ## 3. Direct `SF-D5a` (`TcLowerDefEqStructCastBPartH`, `40/56` Compiled C0 + `hcic`!) -/

/-- Minimal `16`-field `SF-D5a` uncompiled/builder/growable-vec/LCtx-push boundary on
`SfAssemblyInvH` + `sfAssemblyFrameOps` + `sfAssemblyExtEnv Ψ Γalg` (`40/56` fields of
`TcDefEqStructCastBLowerH` are discharged directly from real compiled C0 + `hcic`!). -/
structure SfAssemblyStructAlgExt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env) : Prop
    where
  inv_lctx_ext_of_push : ∀ {H_outer H_save H' S_outer S_save Fr Δ Δ' lps k' fids doms sh cur R' m'}
      (rest : List (BitVec 64)),
    LiveFootprint H_outer S_outer → LiveFootprint H_save S_save →
    S_save sh → (∀ p, S_outer p → S_save p) → LkHeapLeOn S_save H_save H' →
    FreshOwnedBagH H_outer H' S_outer (sh :: rest) →
    (∀ y ∈ rest, ∃ eE, LiveExprIn H' y eE) →
    VLCtxPushFVars Δ fids doms Δ' → SfAssemblyInvH cfg Ψ H' Fr Δ' lps k' m' →
    (cell64 (cfg.base.tc + 8#64) cur ⋆ R') m' →
    (∀ H1 S1 k1 m1, LiveFootprint H_save S1 → S1 sh → LkHeapLeOn S1 H_save H1 →
      SfAssemblyInvH cfg Ψ H1 Fr Δ lps k1 m1 →
      ∃ cur1 oldN1 R1,
        (cell64 (cfg.base.tc + 8#64) cur1 ⋆ cell64 (cfg.base.tc + 16#64) oldN1 ⋆ R1) m1 ∧
        LkLctxScopeExtH H1 S1 sh cur1) →
    LkLctxScopeExtH H' S_save sh cur ∧
    LkLctxScopeExtH H' (HeapReach H' (fun p => S_outer p ∨ ∃ y ∈ rest, p = y)) sh cur
  mkBvar_ok : ∀ H S Fr Δ lps k bx n m (Q : Post t1), SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → LiveNatIn H bx n → isTaggedScalar bx = true →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ LiveExprIn H' r (.bvar n)) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_mk_bvar" t2 t1 (cfg.base.rt, bx, ()) m Q (fun _ _ _ _ => False)
  mkApp_ok : ∀ H S Fr Δ lps k f a fE aE m (Q : Post t1), SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H f fE → LiveExprIn H a aE → LkHandlesSafe H S [f, a] →
    (∀ r H' m', ConsumingStepListH S H H' [f, a] r → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_mk_app" t3 t1 (cfg.base.rt, f, a, ()) m Q
      (fun _ _ _ _ => False)
  mkLam_ok : ∀ H S Fr Δ lps k bn bd body bi nm dE bE biE m (Q : Post t1),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveNameIn H bn nm →
    LiveExprIn H bd dE → LiveExprIn H body bE → bi = biE.toU8.setWidth 32 →
    LkHandlesSafe H S [bn, bd, body] →
    (∀ r H' m', ConsumingStepListH S H H' [bn, bd, body] r → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.lam nm dE bE biE)) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_mk_lam" [i64, i64, i64, i64, i32] t1
      (cfg.base.rt, bn, bd, body, bi, ()) m Q (fun _ _ _ _ => False)
  mkProj_ok : ∀ H S Fr Δ lps k sn bx e snN idx eE m (Q : Post t1),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveNameIn H sn snN →
    LiveNatIn H bx idx → isTaggedScalar bx = true → LiveExprIn H e eE →
    LkHandlesSafe H S [sn, e] →
    (∀ r H' m', ConsumingStepListH S H H' [sn, e] r → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.proj snN idx eE)) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_mk_proj" t4 t1 (cfg.base.rt, sn, bx, e, ()) m Q
      (fun _ _ _ _ => False)
  mkDontCare_ok : ∀ H S Fr Δ lps k m (Q : Post t1), SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ ∃ dcE, LiveExprIn H' r dcE ∧
        UnivTcFullCicBase.lkExprLC dcE) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_tc_mk_dont_care" t1 t1 (cfg.base.rt, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_grow_ok : ∀ H FrBase Fr Δ lps k data cap ncap xs m (Q : Post t1),
    objVecFrameF sfAssemblyFrameOps FrBase data cap xs Fr →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → ncap ≠ 0#64 → xs.length ≤ ncap.toNat →
    8 * ncap.toNat < 2 ^ 64 →
    (∀ raw m',
      ((raw = 0#64 ∧ SfAssemblyInvH cfg Ψ H Fr Δ lps k m') ∨
       (raw ≠ 0#64 ∧ ∃ Fr', objVecFrameF sfAssemblyFrameOps FrBase raw ncap xs Fr' ∧
         SfAssemblyInvH cfg Ψ H Fr' Δ lps k m')) → Q (raw, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_tc_u64_vec_alloc" t3 t1 (cfg.base.rt, data, ncap, ()) m Q
      (fun _ _ _ _ => False)
  objVecFree_ok : ∀ H (S : BitVec 64 → Prop) FrBase Fr Δ lps k data cap sz (xs : List (BitVec 64))
      m (Q : Post []),
    objVecFrameF sfAssemblyFrameOps FrBase data cap xs Fr → sz.toNat = xs.length →
    LiveFootprint H S → (∀ (j : Nat) (hj : j < xs.length), LkLiveObjAtH H xs[j]) →
    LkHandlesSafe H S xs → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    (∀ H' m', ConsumingStepListH S H H' xs 0#64 → SfAssemblyInvH cfg Ψ H' FrBase Δ lps k m' →
      Q () m') →
    sfAssemblyExtEnv Ψ Γalg "lk_tc_obj_vec_free" t3 [] (cfg.base.rt, data, sz, ()) m Q
      (fun _ _ _ _ => False)
  mkCdeclFresh_ok : ∀ H S Fr Δ lps k bn nmN bd bi dE d' u m (Q : Post t1),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveNameIn H bn nmN →
    LiveExprIn H bd dE → UnivTcFullCicBase.lkExprLC dE → TrExprS env lkenv lps Δ dE d' →
    InBound (u.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx d' (.sort u) →
    (∀ fv H' m', BorrowStepH S H H' →
      ((fv = 0#64 ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m') ∨
       (fv ≠ 0#64 ∧ FreshOwnedH H H' S fv ∧ ∃ fid, vLCtxFreshFVar Δ fid ∧
         LiveExprIn H' fv (.fvar fid) ∧
         SfAssemblyInvH cfg Ψ H' Fr (Δ.pushLam (some fid) d') lps k m')) → Q (fv, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1
      (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64, bn, bd, bi, ()) m Q
      (fun _ _ _ _ => False)
  inst1_ok : ∀ H S Fr Δ lps k e a eE aE m (Q : Post t1), SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → LiveExprIn H e eE → LiveExprIn H a aE →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiatePure 0 [aE] false)) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_instantiate1" t3 t1 (cfg.base.rt, e, a, ()) m Q
      (fun _ _ _ _ => False)
  instRev_objVec_ok : ∀ H S FrBase Fr Δ lps k e eE sz data cap (ptrs : List (BitVec 64))
      (substEs : List LkExpr) m (Q : Post t1),
    objVecFrameF sfAssemblyFrameOps FrBase data cap ptrs Fr →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE →
    sz.toNat = ptrs.length → ∀ (hlen : ptrs.length = substEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (substEs[i]'(by omega))) →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_instantiate_rev" t4 t1 (cfg.base.rt, e, sz, data, ()) m Q
      (fun _ _ _ _ => False)
  instRev_u64Vec_ok : ∀ H S FrBase Fr Δ lps k e eE sz data (ptrs : List (BitVec 64))
      (substEs : List LkExpr) m (Q : Post t1),
    u64VecFrameF sfAssemblyFrameOps FrBase data ptrs Fr →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE →
    sz.toNat = ptrs.length → ∀ (hlen : ptrs.length = substEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (substEs[i]'(by omega))) →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        LiveExprIn H' r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_instantiate_rev" t4 t1 (cfg.base.rt, e, sz, data, ()) m Q
      (fun _ _ _ _ => False)
  mkAppSlice_ok : ∀ H S FrBase Fr Δ lps k fn fnE data cap sz (ptrs : List (BitVec 64))
      (argEs : List LkExpr) m (Q : Post t1),
    objVecFrameF sfAssemblyFrameOps FrBase data cap ptrs Fr →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H fn fnE →
    sz.toNat = ptrs.length → ∀ (hlen : ptrs.length = argEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (argEs[i]'(by omega))) →
    LkHandlesSafe H S [fn] →
    (∀ r H' m', ConsumingStepListH S H H' [fn] r → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (argEs.foldl .app fnE)) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_tc_mk_app_slice" t5 t1 (cfg.base.rt, fn, data, 0#64, sz, ()) m Q
      (fun _ _ _ _ => False)
  lctxMkLambda_ok : ∀ H S FrBase Fr Δ Δn lps k num fvars cap (ptrs : List (BitVec 64))
      (fids : List LkName) (doms : List VExpr) r rE r' m (Q : Post t1),
    objVecFrameF sfAssemblyFrameOps FrBase fvars cap ptrs Fr →
    SfAssemblyInvH cfg Ψ H Fr Δn lps k m → LiveFootprint H S → num.toNat = ptrs.length →
    ∀ (hlen : ptrs.length = fids.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (.fvar (fids[i]'(by omega)))) →
    VLCtxPushFVars Δ fids doms Δn → LiveExprIn H r rE → UnivTcFullCicBase.lkExprLC rE →
    TrExprCohSub InBound bud env oc lkenv lps v Δn rE → TrExprS env lkenv lps Δn rE r' →
    (∀ lam H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δn lps k m' →
      (lam ≠ 0#64 → FreshOwnedH H H' S lam ∧
        denVOfHC InBound bud env oc lkenv lps v H' Δ lam (VExpr.lams doms r')) → Q (lam, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] t1
      (cfg.base.rt, cfg.base.tc + 8#64, num, fvars, r, 0#32, ()) m Q (fun _ _ _ _ => False)
  lctxValidateFvars_ok : ∀ H FrBase Fr Δ lps k num fvars cap (ptrs : List (BitVec 64)) m
      (Q : Post [i32]),
    objVecFrameF sfAssemblyFrameOps FrBase fvars cap ptrs Fr → num.toNat = ptrs.length →
    (∀ (i : Nat) (hi : i < ptrs.length), ∃ fid, LiveExprIn H ptrs[i] (.fvar fid)) →
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
    (∀ ok m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' → Q (ok, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_lctx_validate_fvars" t3 [i32]
      (cfg.base.tc + 8#64, num, fvars, ()) m Q (fun _ _ _ _ => False)
  instLparams_ok : ∀ H S Fr Δ lps k cTy0 cTyE cLps lpsN hLvls ls m (Q : Post t1),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H cTy0 cTyE →
    lkExprLevelsReduced cTyE → LiveLpsIn H cLps lpsN → LiveLevelListIn H hLvls ls →
    (∀ u ∈ ls, u.DepthBounded) → lpsN.length < 2 ^ 64 → ls.length < 2 ^ 64 →
    (∀ ct H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (ct ≠ 0#64 → FreshOwnedH H H' S ct ∧
        LiveExprIn H' ct (cTyE.instantiateLParamsPure lpsN ls)) → Q (ct, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_instantiate_lparams" t5 t1
      (cfg.base.rt, cfg.base.pool, cTy0, cLps, hLvls, ()) m Q (fun _ _ _ _ => False)
  exprEqv_eqv_ok : ∀ H S Fr Δ lps k a b aE bE m (Q : Post [i32]),
    SfAssemblyInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → aE.eqv bE = true) → Q (r, ()) m') →
    sfAssemblyExtEnv Ψ Γalg "lk_expr_eqv" t4 [i32] (cfg.base.rt, cfg.base.pool, a, b, ()) m Q
      (fun _ _ _ _ => False)

end

/-! ### Private Compiled-C0 Discharges for `TcDefEqStructCastBLowerH` -/

private theorem sfAssembly_deq_tag_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H Fr Δ lps k e eE m}
    {Q : Post [i32]} (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' → Q (lkExprCtorTag eE, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  have go : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty e tag objs sc →
      BitVec.ofNat 32 tag = lkExprCtorTag eE →
      sfAssemblyExtEnv Ψ Γalg "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
    intro tag objs sc hc hteq
    apply has_envRt_q (by mem_spec_q lkEnvRuntimeSpecs); dsimp only [lkObjTagSpec]
    obtain ⟨_, hns, ⟨hdr, R0, hhdr, htag⟩, _⟩ :=
      lkLiveHeapInv_ctor_hdr_field (sfAssemblyInvH_to_liveHeapInv hm) hc
    rw [ite_eq_right (by rw [hns]; decide)]
    have hsw : hdr.tag.setWidth 32 = lkExprCtorTag eE := by
      rw [← hteq]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ← htag]
    exact ⟨hdr, R0, hhdr, hsw ▸ hQ m hm⟩
  cases eE with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact go hc rfl
  | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact go hc rfl
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases he with ⟨_, _, _, hc, _⟩; exact go hc rfl
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact go hc rfl

private theorem sfAssembly_deq_ctorGet_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H Fr Δ lps k o eE idx m}
    {Q : Post t1} (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (he : LiveExprIn H o eE)
    (hidx : CtorGetValid eE idx)
    (hQ : ∀ val m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' →
      (∀ (S : BitVec 64 → Prop), HeapClosed H S → S o → S val) →
      (idx = 0#32 → ∀ f a, eE = .app f a → LiveExprIn H val f) →
      (idx = 1#32 → ∀ f a, eE = .app f a → LiveExprIn H val a) →
      (idx = 0#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveNameIn H val nm) →
      (idx = 1#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveExprIn H val d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveExprIn H val b) →
      (idx = 0#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveNameIn H val nm) →
      (idx = 1#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H val d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H val b) →
      (idx = 0#32 → ∀ nm us, eE = .const nm us → LiveNameIn H val nm) →
      (idx = 1#32 → ∀ nm us, eE = .const nm us →
        LiveLevelListIn H val us ∧ ∀ u ∈ us, u.DepthBounded) → Q (val, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q
      (fun _ _ _ _ => False) := by
  have hctor : ∃ tag objs sc, LkTwoZoneCtor H LkPersistMap.empty o tag objs sc ∧
      idx.toNat < objs.length := by
    cases eE with
    | app _ _ =>
      rcases he with ⟨_, _, hc, _⟩; rcases hidx with rfl | rfl <;> exact ⟨_, _, _, hc, by simp⟩
    | lam _ _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩
      rcases hidx with rfl | rfl | rfl <;> exact ⟨_, _, _, hc, by simp⟩
    | forallE _ _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩
      rcases hidx with rfl | rfl | rfl <;> exact ⟨_, _, _, hc, by simp⟩
    | const _ _ =>
      rcases he with ⟨_, _, hc, _⟩; rcases hidx with rfl | rfl <;> exact ⟨_, _, _, hc, by simp⟩
    | bvar _ | fvar _ | mvar _ | sort _ | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      exact hidx.elim
  obtain ⟨tag, objs, sc, hc, hi⟩ := hctor
  rcases hc with ⟨h0, hns, ⟨obj, hobj, htag, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨R0, hR0⟩ := UnivTcCicRuntimeWpBase.lkLiveHeapInv_extract_ctor_field
      (sfAssemblyInvH_to_liveHeapInv hm) hobj hpay hi
    have hclVal : ∀ S, HeapClosed H S → S o → S (objs[idx.toNat]'hi) := fun S hcl hSo =>
      hcl o _ hSo (Or.inl ⟨tag, objs, sc, ⟨h0, hns, Or.inl ⟨obj, hobj, htag, hoth, hpay⟩⟩,
        List.getElem_mem hi⟩)
    have hgetDet : ∀ {t' objs' sc'}, LkTwoZoneCtor H LkPersistMap.empty o t' objs' sc' →
        objs' = objs := fun hc' => by
      rcases hc' with ⟨_, _, ⟨obj', hobj', _, _, hpay'⟩ | ⟨_, hp', _⟩⟩
      · rw [hobj] at hobj'; injection hobj' with hEq; subst hEq
        rw [hpay] at hpay'; injection hpay' with hO _; exact hO.symm
      · cases hp'
    apply has_envRt_q (by mem_spec_q lkEnvRuntimeSpecs); dsimp only [lkCtorGetSpec]
    refine ⟨objs[idx.toNat]'hi, R0, hR0, hQ _ m hm hclVal
      (fun hi0 _ _ hE => by
        subst hE; rcases he with ⟨_, _, hc', h1, _⟩; have hEq := hgetDet hc'; subst hEq; subst hi0
        exact h1)
      (fun hi1 _ _ hE => by
        subst hE; rcases he with ⟨_, _, hc', _, h1⟩; have hEq := hgetDet hc'; subst hEq; subst hi1
        exact h1)
      (fun hi0 _ _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, hc', h1, _⟩; have hEq := hgetDet hc'; subst hEq
        subst hi0; exact h1)
      (fun hi1 _ _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, hc', _, h1, _⟩; have hEq := hgetDet hc'; subst hEq
        subst hi1; exact h1)
      (fun hi2 _ _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, hc', _, _, h1⟩; have hEq := hgetDet hc'; subst hEq
        subst hi2; exact h1)
      (fun hi0 _ _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, hc', h1, _⟩; have hEq := hgetDet hc'; subst hEq
        subst hi0; exact h1)
      (fun hi1 _ _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, hc', _, h1, _⟩; have hEq := hgetDet hc'; subst hEq
        subst hi1; exact h1)
      (fun hi2 _ _ _ _ hE => by
        subst hE; rcases he with ⟨_, _, _, hc', _, _, h1⟩; have hEq := hgetDet hc'; subst hEq
        subst hi2; exact h1)
      (fun hi0 _ _ hE => by
        subst hE; rcases he with ⟨_, _, hc', h1, _⟩; have hEq := hgetDet hc'; subst hEq; subst hi0
        exact h1)
      (fun hi1 _ _ hE => by
        subst hE; rcases he with ⟨_, _, hc', _, h1, hdb⟩; have hEq := hgetDet hc'; subst hEq
        subst hi1; exact ⟨h1, hdb⟩)⟩
  · cases hp

private theorem sfAssembly_deq_binderInfo_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H Fr Δ lps k e eE m}
    {Q : Post [i32]} (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hbi : IsBinderExpr eE)
    (hQ : ∀ bi m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' →
      (∀ nm d b biE, eE = .forallE nm d b biE → bi = biE.toU8.setWidth 32) →
      (∀ nm d b biE, eE = .lam nm d b biE → bi = biE.toU8.setWidth 32) → Q (bi, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_expr_binder_info" t1 [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply has_coreBr_q (by mem_spec_q lkTcCoreBridgeSpecs); dsimp only [lkExprBinderInfoSpec]
  have hLH := sfAssemblyInvH_to_liveHeapInv hm
  cases eE with
  | lam nm d b bi =>
    rcases he with ⟨np, dp, bp, hc, _, _, _⟩
    rcases hc with ⟨_, hns, ⟨o, ho, htag', _, hpay⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hLH ho
      have ht6 : o.hdr.tag = 6#8 := BitVec.eq_of_toNat_eq htag'
      dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
      dsimp only [LkObjPayload.atPtr] at hobj
      have hbiC : ∃ R1, (LeanObjHdr.bytesRep.atPtr e o.hdr ⋆
          cell (t := i8) (e + 40#64) bi.toU8 ⋆ R1) m := by
        have hsp := bytes_append_split (e + 32#64) (scalarToBytes i64 (LkExpr.lam nm d b bi).data)
          [bi.toU8.toNat.toUInt8] 8 (by simp [scalarToBytes_length]; rfl)
          (by simp [scalarToBytes_length]; decide)
        have h32 : e + BitVec.ofNat 64 (8 + [np, dp, bp].length * 8) = e + 32#64 := by rfl
        have h40 : e + 32#64 + BitVec.ofNat 64 8 = e + 40#64 := by rw [BitVec.add_assoc]; rfl
        rw [h32, hsp, h40] at hobj
        have hc1 : bytes (e + 40#64) [bi.toU8.toNat.toUInt8] =
            cell (t := i8) (e + 40#64) bi.toU8 := by funext m'; cases bi <;> rfl
        rw [hc1] at hobj; exact ⟨_, by fperm hobj⟩
      obtain ⟨R1, hbiC⟩ := hbiC
      refine ⟨hns, o.hdr, R1, ?_⟩
      rw [ite_eq_left (Or.inl ht6)]
      exact ⟨bi.toU8, hbiC, hQ _ m hm (fun _ _ _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h; rfl)⟩
    · cases hp
  | forallE nm d b bi =>
    rcases he with ⟨np, dp, bp, hc, _, _, _⟩
    rcases hc with ⟨_, hns, ⟨o, ho, htag', _, hpay⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hLH ho
      have ht7 : o.hdr.tag = 7#8 := BitVec.eq_of_toNat_eq htag'
      dsimp only [LkHeapObj.atPtr] at hobj; rw [hpay] at hobj
      dsimp only [LkObjPayload.atPtr] at hobj
      have hbiC : ∃ R1, (LeanObjHdr.bytesRep.atPtr e o.hdr ⋆
          cell (t := i8) (e + 40#64) bi.toU8 ⋆ R1) m := by
        have hsp := bytes_append_split (e + 32#64)
          (scalarToBytes i64 (LkExpr.forallE nm d b bi).data) [bi.toU8.toNat.toUInt8] 8
          (by simp [scalarToBytes_length]; rfl) (by simp [scalarToBytes_length]; decide)
        have h32 : e + BitVec.ofNat 64 (8 + [np, dp, bp].length * 8) = e + 32#64 := by rfl
        have h40 : e + 32#64 + BitVec.ofNat 64 8 = e + 40#64 := by rw [BitVec.add_assoc]; rfl
        rw [h32, hsp, h40] at hobj
        have hc1 : bytes (e + 40#64) [bi.toU8.toNat.toUInt8] =
            cell (t := i8) (e + 40#64) bi.toU8 := by funext m'; cases bi <;> rfl
        rw [hc1] at hobj; exact ⟨_, by fperm hobj⟩
      obtain ⟨R1, hbiC⟩ := hbiC
      refine ⟨hns, o.hdr, R1, ?_⟩
      rw [ite_eq_left (Or.inr ht7)]
      exact ⟨bi.toU8, hbiC, hQ _ m hm (fun _ _ _ _ h => by cases h; rfl)
        (fun _ _ _ _ h => by cases h)⟩
    · cases hp
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | letE _ _ _ _ _ | lit _
  | mdata _ _ | proj _ _ _ => exact hbi.elim

private theorem sfAssembly_deq_vecNextCap_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H Fr Δ lps k cap want m}
    {Q : Post t1} (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (hQ : ∀ ncap m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' →
      (ncap ≠ 0#64 → want.toNat ≤ ncap.toNat ∧ 8 * ncap.toNat < 2 ^ 64) → Q (ncap, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_tc_vec_next_cap" t2 t1 (cap, want, ()) m Q
      (fun _ _ _ _ => False) := by
  apply has_st_q (by mem_spec_q lkTcStateClosedSpecs); dsimp only [lkTcVecNextCapSpec]
  refine hQ (lkTcVecNextCap cap want) m hm fun hne => ?_
  unfold lkTcVecNextCap at hne ⊢
  by_cases hgt : (0x01000000#64 : BitVec 64).ult want = true
  · rw [ite_eq_left hgt] at hne; exact absurd rfl hne
  · rw [ite_eq_right hgt]; dsimp only
    have hwle : want.toNat ≤ 0x01000000 := by
      simp only [BitVec.ult, decide_eq_true_eq] at hgt
      have h1 : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
      omega
    have h8 : 8 * 0x01000000 < 2 ^ 64 := by decide
    let ncap0 := if cap = 0#64 then 8#64 else cap <<< (1 : Nat)
    let ncap1 := if ncap0.ult want then want else ncap0
    change want.toNat ≤ (if (0x01000000#64 : BitVec 64).ult ncap1 then want else ncap1).toNat ∧
      8 * (if (0x01000000#64 : BitVec 64).ult ncap1 then want else ncap1).toNat < 2 ^ 64
    by_cases hbig : (0x01000000#64 : BitVec 64).ult ncap1 = true
    · rw [ite_eq_left hbig]; exact ⟨Nat.le_refl _, by omega⟩
    · rw [ite_eq_right hbig]
      have hnle : ncap1.toNat ≤ 0x01000000 := by
        simp only [BitVec.ult, decide_eq_true_eq] at hbig
        have h1 : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
        omega
      refine ⟨?_, by omega⟩
      dsimp only [ncap1]
      by_cases hlt : ncap0.ult want = true
      · rw [ite_eq_left hlt]; exact Nat.le_refl _
      · rw [ite_eq_right hlt]; simp only [BitVec.ult, decide_eq_true_eq] at hlt; omega

private theorem sfAssembly_deq_u64VecAllocFresh_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H Fr Δ lps k n m} {Q : Post t1}
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (hQ : ∀ raw m',
      ((raw = 0#64 ∧ SfAssemblyInvH cfg Ψ H Fr Δ lps k m') ∨
       (raw ≠ 0#64 ∧ (sfAssemblyFrameOps.getTc Fr).allocs raw = none ∧
         ∃ capB old, 8 * n.toNat ≤ capB ∧ capB < 2 ^ 64 ∧ old.length = n.toNat ∧
         SfAssemblyInvH cfg Ψ H (sfAssemblyFrameOps.pushAlloc Fr raw capB (u64VecMem raw capB old))
           Δ lps k m')) → Q (raw, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_tc_u64_vec_alloc" t3 t1 (cfg.base.rt, 0#64, n, ()) m Q
      (fun _ _ _ _ => False) := by
  apply has_st_q (by mem_spec_q lkTcStateClosedSpecs)
  refine sfAssembly_u64VecAlloc_raw_d hm fun raw m' h0 h1 => ?_
  by_cases hr0 : raw = 0#64
  · exact hQ raw m' (Or.inl ⟨hr0, h0 hr0⟩)
  · obtain ⟨_, hANone, capB, _, _, _, h8le, _, hfit, hm'⟩ := h1 hr0
    obtain ⟨Core, hCore, hRe⟩ := sfAssemblyInvH_frame_sep hm'
    have hsp := region_split (a := raw) (n1 := 8 * n.toNat) (n2 := capB - 8 * n.toNat) (by omega)
    rw [show 8 * n.toNat + (capB - 8 * n.toNat) = capB by omega] at hsp
    have hCore1 : (region raw (8 * n.toNat) ⋆
        (region (raw + BitVec.ofNat 64 (8 * n.toNat)) (capB - 8 * n.toNat) ⋆
         Core ⋆ Fr.tcFr.mem)) m' := by rw [hsp] at hCore; fperm hCore
    obtain ⟨mArr, mRest, huA, hdA, hArr, hRest⟩ := sep_iff.mp hCore1
    obtain ⟨old, holdLen, hArr64⟩ := region_to_array64 n.toNat (by omega) hArr
    have hCore2 : (Core ⋆ (u64VecMem raw capB old ⋆ Fr.tcFr.mem)) m' := by
      have hJ : (array64 raw old ⋆ (region (raw + BitVec.ofNat 64 (8 * n.toNat))
          (capB - 8 * n.toNat) ⋆ Core ⋆ Fr.tcFr.mem)) m' :=
        sep_iff.mpr ⟨mArr, mRest, huA, hdA, hArr64, hRest⟩
      unfold u64VecMem; rw [holdLen]; fperm hJ
    exact hQ raw m' (Or.inr ⟨hr0, hANone, capB, old, h8le, by omega, holdLen, hRe _ m' hCore2⟩)

private theorem sfAssembly_deq_u64VecFillFwd_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ Γalg H FrBase Δ lps k e eE fnE} {args : List LkExpr} {raw capB old n m} {Q : Post t1}
    (_hnone : (sfAssemblyFrameOps.getTc FrBase).allocs raw = none)
    (hm : SfAssemblyInvH cfg Ψ H
      (sfAssemblyFrameOps.pushAlloc FrBase raw capB (u64VecMem raw capB old)) Δ lps k m)
    (he : LiveExprIn H e eE) (heEq : eE = args.foldl .app fnE) (hnoApp : ∀ f a, fnE ≠ .app f a)
    (hnLen : n.toNat = args.length) (holdLen : old.length = n.toNat)
    (_hcapLe : 8 * n.toNat ≤ capB) (_hcapLt : capB < 2 ^ 64) (_hraw0 : raw ≠ 0#64)
    (hQ : ∀ hd (argPtrs : List (BitVec 64)) m',
      hd ≠ 0#64 → LiveExprIn H hd fnE → ∀ (hlen : argPtrs.length = args.length),
      (∀ (i : Nat) (hi : i < args.length), LiveExprIn H (argPtrs[i]'(by omega)) args[i]) →
      (∀ (S : BitVec 64 → Prop), HeapClosed H S → S e →
        S hd ∧ ∀ (i : Nat) (hi : i < args.length), S (argPtrs[i]'(by omega))) →
      SfAssemblyInvH cfg Ψ H
        (sfAssemblyFrameOps.pushAlloc FrBase raw capB (u64VecMem raw capB argPtrs)) Δ lps k m' →
      Q (hd, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_tc_u64_vec_fill_fwd" t3 t1 (e, raw, n, ()) m Q
      (fun _ _ _ _ => False) := by
  apply has_st_q (by mem_spec_q lkTcStateClosedSpecs); dsimp only [lkTcU64VecFillFwdSpec]
  have hna := (sfAssemblyInvH_to_heapAssmWf hm).2.1 e eE he
  obtain ⟨_, _, args', _, _, heq', hna', _, _, _, _, hnaE, _⟩ :=
    lkAppSpineMem_of_liveExpr_d (sfAssemblyInvH_to_liveHeapInv hm) e eE he
  have hEqA := (UnivTcWhnfDeepWpBase.lkMkAppSpine_inj hna' hnoApp
    (heq'.symm.trans (heEq.trans (lkMkAppSpine_eq_lkApps_d fnE args).symm))).2
  have hnlt : n.toNat < 2 ^ 61 := by rw [hnLen, ← hEqA, ← hnaE]; exact hna
  obtain ⟨fvSt, R, ⟨dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, hcs0, h7, h8, h9, hfl, h11, h12,
    h13, h14, h15, hmem⟩, hw, hp⟩ := hm
  dsimp only [TcFrameOps.pushAlloc, sfAssemblyFrameOps, TcFrame.pushAlloc] at h1 hmem hp
  unfold u64VecMem at hmem
  let Rest : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive (FrBase.tcFr.allocs.insert raw capB)) ⋆
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆
    region (raw + BitVec.ofNat 64 (8 * old.length)) (capB - 8 * old.length) ⋆ FrBase.tcFr.mem
  obtain ⟨mArr, mSp, huS, hdS, hArr, hmSp⟩ := sep_iff.mp (by dsimp only [Rest]; fperm hmem :
    (array64 raw old ⋆ Rest) m)
  have hinvSp : LkLiveHeapInv cfg.base.rt H mSp :=
    lkTwoZoneExt_to_liveHeapInv (by dsimp only [Rest] at hmSp; fperm hmSp) hcs0
  obtain ⟨hd, hdE0, argEs, revP, hrevL, heq0, hna0, hhd, hrHd, _, hrev, _, hrevE⟩ :=
    lkAppSpineMem_of_liveExpr_d hinvSp e eE he
  have ⟨hHdEq, hArgsEq⟩ := UnivTcWhnfDeepWpBase.lkMkAppSpine_inj hna0 hnoApp
    (heq0.symm.trans (heEq.trans (lkMkAppSpine_eq_lkApps_d fnE args).symm))
  subst hHdEq; subst hArgsEq
  have hHeadEq : ∀ h, FrBase.headPin = some h → h = dyn.head := fun h hh => by
    obtain ⟨R0, hR0⟩ := hp h hh
    exact Option.some.inj ((loadVal_cell64 hR0).symm.trans
      (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
  have hhd0 : hd ≠ 0#64 := by
    have hc : ∀ {t os sc}, LkTwoZoneCtor H LkPersistMap.empty hd t os sc → hd ≠ 0#64 :=
      fun ⟨h0, _, _⟩ => h0
    cases hdE0 with
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases hhd with ⟨_, h, _⟩; exact hc h
    | const _ _ | app _ _ | mdata _ _ => rcases hhd with ⟨_, _, h, _⟩; exact hc h
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases hhd with ⟨_, _, _, h, _⟩; exact hc h
    | letE _ _ _ _ _ => rcases hhd with ⟨_, _, _, _, h, _⟩; exact hc h
  refine ⟨hd, revP, old, mSp, Rest, hrevL.trans hnLen.symm, holdLen, hnlt, hrev, hmSp,
    sep_iff.mpr ⟨mArr, mSp, huS, hdS, hArr, rfl⟩, fun m' hm' => ?_⟩
  have hm1' := sep_mono_r (fun _ hx => by subst hx; exact hmSp) hm'
  have hLenRev : revP.reverse.length = argEs.length := by simp [hrevL]
  have hLenOld : revP.reverse.length = old.length := by rw [hLenRev, holdLen, hnLen]
  have hmem2 : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
        (allocMapUnion cs.bufLive (FrBase.tcFr.allocs.insert raw capB)) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆
      (u64VecMem raw capB revP.reverse ⋆ FrBase.tcFr.mem)) m' := by
    unfold u64VecMem; rw [hLenOld]; dsimp only [Rest] at hm1'; fperm hm1'
  have hcl : ∀ (S : BitVec 64 → Prop), HeapClosed H S → S e →
      S hd ∧ ∀ (i : Nat) (hi : i < argEs.length), S (revP.reverse[i]'(by omega)) := by
    intro S hScl hSe
    have hR : ∀ q, HeapReach H (fun p => p = e) q → S q := fun q hq => by
      induction hq with
      | root h => exact h ▸ hSe
      | step _ hed ih => exact hScl _ _ ih hed
    exact ⟨hR hd hrHd, fun i hi => hR _ (by
      have hidx : revP.reverse[i]'(by omega) = revP[argEs.length - 1 - i]'(by omega) := by
        simp only [List.getElem_reverse, hrevL]
      rw [hidx]; exact (hrevE i hi).2)⟩
  refine hQ hd revP.reverse m' hhd0 hhd hLenRev
    (fun i hi => by
      have hidx : revP.reverse[i]'(by omega) = revP[argEs.length - 1 - i]'(by omega) := by
        simp only [List.getElem_reverse, hrevL]
      rw [hidx]; exact (hrevE i hi).1)
    hcl ⟨fvSt, R, ⟨dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, hcs0, h7, h8, h9, hfl, h11, h12,
      h13, h14, h15,
      by dsimp only [TcFrameOps.pushAlloc, sfAssemblyFrameOps, TcFrame.pushAlloc]; exact hmem2⟩,
      hw, fun h hh => ?_⟩
  dsimp only [TcFrameOps.pushAlloc, sfAssemblyFrameOps] at hh
  rw [hHeadEq h hh]; unfold lkTypeCheckerMem lkLocalCtxMem at hmem2; exact ⟨_, by fperm hmem2⟩

private theorem sfAssembly_deq_u64VecFree_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ Γalg H FrBase Fr Δ lps k data xs m} {Q : Post []}
    (hvf : u64VecFrameF sfAssemblyFrameOps FrBase data xs Fr)
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (hQ : ∀ m', SfAssemblyInvH cfg Ψ H FrBase Δ lps k m' → Q () m') :
    sfAssemblyExtEnv Ψ Γalg "lk_tc_u64_vec_free" t2 [] (cfg.base.rt, data, ()) m Q
      (fun _ _ _ _ => False) := by
  apply has_st_q (by mem_spec_q lkTcStateClosedSpecs)
  obtain ⟨hvf0, hFrEq⟩ := hvf
  dsimp only [u64VecFrame, sfAssemblyFrameOps] at hvf0
  by_cases hd0 : data = 0#64
  · rw [ite_eq_left hd0] at hvf0; dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_left hd0]
    have hEq : Fr = FrBase := by
      cases Fr with | mk tcF hp =>
      cases FrBase with | mk tcF0 hp0 =>
      dsimp only [sfAssemblyFrameOps] at hFrEq hvf0; rw [hvf0.2] at hFrEq ⊢; exact hFrEq
    exact hQ m (hEq ▸ hm)
  · rw [ite_eq_right hd0] at hvf0
    obtain ⟨hnone, capB, h8le, hlt64, htcEq⟩ := hvf0
    have hcapPos : 0 < capB := by
      rcases hm with
        ⟨_, _, ⟨dyn, cs, _, hdisj, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _, _⟩
      have hcbNone : cs.bufLive data = none := by
        rcases hdisj data with h | h
        · exact h
        · rw [htcEq] at h; dsimp only [TcFrame.pushAlloc] at h; rw [AllocMap.insert_self] at h
          cases h
      have hExtD : allocMapUnion cs.bufLive Fr.tcFr.allocs data = some capB := by
        unfold allocMapUnion; rw [hcbNone, htcEq]; dsimp only [TcFrame.pushAlloc]
        rw [AllocMap.insert_self]
      let Rz : Mem 64 → Prop :=
        lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
          cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
          dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
        cs.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
        SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
      obtain ⟨_, _, _, _, ⟨_, hzc⟩, _⟩ := sep_iff.mp (by dsimp only [Rz]; fperm hmem :
        (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
          (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆ Rz) m)
      obtain ⟨w, hmW⟩ := lkZoneCore_unpack hzc
      have hlive := w.extra data capB hExtD
      obtain ⟨_, _, _, _, hmMH, _⟩ :=
        sep_iff.mp (by dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW :
        (MultiHeapInv cfg.base.rt w.regs w.live ⋆
          (lkRtMetaMem cfg.base.rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
           lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
           LkPersistMem LkPersistMap.empty)) _)
      have hge16 := multiHeapInv_live_ge16 hmMH hlive
      omega
    have hmReg : SfAssemblyInvH cfg Ψ H
        { FrBase with
          tcFr := ⟨FrBase.tcFr.allocs.insert data capB, region data capB ⋆ FrBase.tcFr.mem⟩ }
        Δ lps k m := by
      obtain ⟨Core, hCore, hRe⟩ := sfAssemblyInvH_frame_sep hm
      rw [htcEq] at hCore; dsimp only [TcFrame.pushAlloc] at hCore; unfold u64VecMem at hCore
      have hArrR : (region data capB ⋆ (Core ⋆ FrBase.tcFr.mem)) m := by
        have h0 : (array64 data xs ⋆
            (region (data + BitVec.ofNat 64 (8 * xs.length)) (capB - 8 * xs.length) ⋆
             Core ⋆ FrBase.tcFr.mem)) m := by fperm hCore
        have h1 : (region data (8 * xs.length) ⋆
            (region (data + BitVec.ofNat 64 (8 * xs.length)) (capB - 8 * xs.length) ⋆
             Core ⋆ FrBase.tcFr.mem)) m := by
          obtain ⟨m1, m2, hu, hd, hA, hB⟩ := sep_iff.mp h0
          exact sep_iff.mpr ⟨m1, m2, hu, hd, array64_to_region (by omega) hA, hB⟩
        have hsp := region_split (a := data) (n1 := 8 * xs.length) (n2 := capB - 8 * xs.length)
          (by omega)
        rw [show 8 * xs.length + (capB - 8 * xs.length) = capB by omega] at hsp
        rw [hsp]; fperm h1
      have hF1' : { Fr with tcFr := ⟨Fr.tcFr.allocs, region data capB ⋆ FrBase.tcFr.mem⟩ } =
          { FrBase with
          tcFr := ⟨FrBase.tcFr.allocs.insert data capB, region data capB ⋆ FrBase.tcFr.mem⟩ } := by
        cases Fr with | mk tcF hp =>
        cases FrBase with | mk tcF0 hp0 =>
        dsimp only [sfAssemblyFrameOps] at hFrEq htcEq ⊢
        rw [htcEq] at hFrEq ⊢; injection hFrEq with _ hhp; subst hhp; rfl
      rw [← hF1']; exact hRe _ m (by fperm hArrR)
    exact sfAssembly_u64VecFree_raw_d hd0 hcapPos hnone hmReg hQ

private theorem sfAssembly_deq_natToU64Sat_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H Fr Δ lps k nRaw n m}
    {Q : Post t1} (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (hn : LiveNatIn H nRaw n)
    (hQ : ∀ v m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' → v.toNat = min n (2 ^ 64 - 1) →
      Q (v, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_nat_to_u64_sat" t1 t1 (nRaw, ()) m Q (fun _ _ _ _ => False) := by
  apply has_envRt_q (by mem_spec_q lkEnvRuntimeSpecs); dsimp only [lkNatToU64SatSpec]
  have hLH := sfAssemblyInvH_to_liveHeapInv hm
  rcases hn with (⟨hle, rfl⟩ |
      ⟨_, e, mpAlloc, mpSize, mpD, limbs, limbCap, hHp, _, hpay, hmpD0, hms, hlen0,
        htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
  · rw [ite_eq_left (isTaggedScalar_lkBox _)]
    have htn : (lkUnbox (lkBox (BitVec.ofNat 64 n))).toNat = min n (2 ^ 64 - 1) := by
      unfold lkMaxSmallNat at hle; unfold lkUnbox lkBox
      have hsh : ((BitVec.ofNat 64 n <<< 1) ||| 1#64).toNat = n * 2 + 1 := by
        have h1 : BitVec.ofNat 64 n <<< 1 = BitVec.ofNat 64 (n * 2) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
            Nat.pow_one, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        rw [h1, BitVec.toNat_or, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
        apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
        cases i with
        | zero => simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (n * 2) / 2 = n by omega, show (1 : Nat) / 2 = 0 from rfl,
            show (n * 2 + 1) / 2 = n by omega, Nat.zero_testBit, Bool.or_false]
      rw [BitVec.toNat_ushiftRight, hsh, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
    exact hQ _ m hm htn
  · obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep hLH hHp
    have hwfO : isTaggedScalar nRaw = false ∧ e.pay.Wf e.hdr e.cap := by
      rcases hLH with ⟨_, hsep⟩
      obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hwf, _⟩, _⟩ := sep_iff.mp hsep
      have w := hwf nRaw e hHp; exact ⟨w.2.1, w.2.2.2.2.2.1⟩
    rw [ite_eq_right (by rw [hwfO.1]; decide)]
    refine ⟨e, mpAlloc, mpSize, mpD, limbs, limbCap, R0, hpay, hwfO.2, hmpD0, hms, hlen0,
      htop, hobj, ?_⟩
    rw [hval]; refine hQ (lkNatToU64Sat n) m hm ?_
    unfold lkNatToU64Sat
    by_cases h64 : n < 2 ^ 64
    · rw [ite_eq_left h64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]; omega
    · rw [ite_eq_right h64]
      have hff : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
      rw [hff]; omega
  · cases hp

private theorem sfAssembly_deq_recMajIdx_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H Fr Δ lps k rv rvV m}
    {Q : Post t1} (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (hrv : LiveRecValIn H rv rvV)
    (hQ : ∀ v m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' → Q (v, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_rec_val_get_major_idx" t1 t1 (rv, ()) m Q
      (fun _ _ _ _ => False) := by
  apply has_decl_q (by mem_spec_q lkEnvDeclFullSpecs)
  have hLH := sfAssemblyInvH_to_liveHeapInv hm
  rcases hrv with ⟨_, _, npp, nip, nmp, nminp, _, hc, _, _, hnpp, hnip, hnmp, hnminp, _⟩
  obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
  obtain ⟨R1, h1⟩ := hfld 2 (by simp); obtain ⟨R2, h2⟩ := hfld 4 (by simp)
  obtain ⟨R3, h3⟩ := hfld 5 (by simp); obtain ⟨R4, h4⟩ := hfld 3 (by simp)
  have o24 : rv + 8#64 + BitVec.ofNat 64 (8 * 2) = rv + 24#64 := by rw [BitVec.add_assoc]; rfl
  have o32 : rv + 8#64 + BitVec.ofNat 64 (8 * 3) = rv + 32#64 := by rw [BitVec.add_assoc]; rfl
  have o40 : rv + 8#64 + BitVec.ofNat 64 (8 * 4) = rv + 40#64 := by rw [BitVec.add_assoc]; rfl
  have o48 : rv + 8#64 + BitVec.ofNat 64 (8 * 5) = rv + 48#64 := by rw [BitVec.add_assoc]; rfl
  exact ⟨npp, nmp, nminp, nip, lkNatToU64Sat rvV.numParams, lkNatToU64Sat rvV.numMotives,
    lkNatToU64Sat rvV.numMinors, lkNatToU64Sat rvV.numIndices, R1, R2, R3, R4,
    by simpa [o24] using h1, by simpa [o40] using h2, by simpa [o48] using h3,
    by simpa [o32] using h4, lkNatSatValAt_of_liveNat_any_q hLH hnpp,
    lkNatSatValAt_of_liveNat_any_q hLH hnmp, lkNatSatValAt_of_liveNat_any_q hLH hnminp,
    lkNatSatValAt_of_liveNat_any_q hLH hnip, hQ _ m hm⟩

private theorem sfAssembly_deq_recMajInd_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ Γalg H Fr Δ lps k rv rvV m}
    {Q : Post t1} (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) (hrv : LiveRecValIn H rv rvV)
    (hQ : ∀ indNm m', SfAssemblyInvH cfg Ψ H Fr Δ lps k m' →
      (∃ nmN, LiveNameIn H indNm nmN) → Q (indNm, ()) m') :
    sfAssemblyExtEnv Ψ Γalg "lk_rec_val_get_major_induct" t1 t1 (rv, ()) m Q
      (fun _ _ _ _ => False) := by
  apply has_decl_q (by mem_spec_q lkEnvDeclFullSpecs)
  have hLH := sfAssemblyInvH_to_liveHeapInv hm
  rcases hrv with ⟨cvp, _, npp, nip, nmp, nminp, _, hc, ⟨_, _, tyP, hcCv, _, _, hty⟩,
    _, hnpp, hnip, hnmp, hnminp, _⟩
  obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
  obtain ⟨_, _, _, hfldCv⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCv
  obtain ⟨Rc, hRc⟩ := hfld 0 (by simp); obtain ⟨R1, h1⟩ := hfld 2 (by simp)
  obtain ⟨R4, h4⟩ := hfld 3 (by simp); obtain ⟨R2, h2⟩ := hfld 4 (by simp)
  obtain ⟨R3, h3⟩ := hfld 5 (by simp); obtain ⟨Rt, hRt⟩ := hfldCv 2 (by simp)
  have o24 : rv + 8#64 + BitVec.ofNat 64 (8 * 2) = rv + 24#64 := by rw [BitVec.add_assoc]; rfl
  have o32 : rv + 8#64 + BitVec.ofNat 64 (8 * 3) = rv + 32#64 := by rw [BitVec.add_assoc]; rfl
  have o40 : rv + 8#64 + BitVec.ofNat 64 (8 * 4) = rv + 40#64 := by rw [BitVec.add_assoc]; rfl
  have o48 : rv + 8#64 + BitVec.ofNat 64 (8 * 5) = rv + 48#64 := by rw [BitVec.add_assoc]; rfl
  have oCv24 : cvp + 8#64 + BitVec.ofNat 64 (8 * 2) = cvp + 24#64 := by rw [BitVec.add_assoc]; rfl
  let u1 := lkNatToU64Sat rvV.numParams; let u2 := lkNatToU64Sat rvV.numMotives
  let u3 := lkNatToU64Sat rvV.numMinors; let u4 := lkNatToU64Sat rvV.numIndices
  obtain ⟨peeled, hpeel, hsome⟩ :=
    lkBinderPeelAt_any_q hLH (u1 + u2 + u3 + u4).toNat tyP rvV.toConstantVal.type hty
  refine ⟨npp, nmp, nminp, nip, u1, u2, u3, u4, cvp, tyP, R1, R2, R3, R4, Rc, Rt,
    by simpa [o24] using h1, by simpa [o40] using h2, by simpa [o48] using h3,
    by simpa [o32] using h4, lkNatSatValAt_of_liveNat_any_q hLH hnpp,
    lkNatSatValAt_of_liveNat_any_q hLH hnmp, lkNatSatValAt_of_liveNat_any_q hLH hnminp,
    lkNatSatValAt_of_liveNat_any_q hLH hnip, by simpa using hRc, by simpa [oCv24] using hRt,
    peeled, hpeel, ?_⟩
  cases peeled with
  | none => exact hQ 1#64 m hm ⟨.anonymous, rfl⟩
  | some ep =>
    dsimp only; obtain ⟨eE, hep⟩ := hsome ep rfl
    have hnonBind : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty ep tag objs sc →
        tag ≠ 7 → tag ≠ 6 →
        if ep = 0#64 ∨ isTaggedScalar ep = true then Q (1#64, ()) m
        else ∃ (hdr : LeanObjHdr) (Re : Mem 64 → Prop), (LeanObjHdr.bytesRep.atPtr ep hdr ⋆ Re) m ∧
          if hdr.tag = 7#8 ∨ hdr.tag = 6#8 then
            ∃ (dom out : BitVec 64) (k : Nat) (Rd : Mem 64 → Prop),
              (cell64 (ep + 16#64) dom ⋆ Rd) m ∧ lkAppHeadConstAt k dom out m ∧ Q (out, ()) m
          else Q (1#64, ()) m := by
      intro tag objs sc hce h7 h6
      obtain ⟨h0, hns, ⟨hdr, Re, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hLH hce
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, Re, hhdr, ?_⟩
      rw [ite_eq_right (fun h => h.elim (fun h' => h7 (by rw [← htag, h']; rfl))
        (fun h' => h6 (by rw [← htag, h']; rfl)))]
      exact hQ 1#64 m hm ⟨.anonymous, rfl⟩
    cases eE with
    | forallE _ dom _ _ =>
      rcases hep with ⟨_, dp, _, hce, _, hdp, _⟩
      obtain ⟨h0, hns, ⟨hdr, Re, hhdr, htag⟩, hfE⟩ := lkLiveHeapInv_ctor_hdr_field hLH hce
      obtain ⟨Rd, hRd⟩ := hfE 1 (by simp)
      obtain ⟨kH, out, hat, hnmOut⟩ := lkAppHeadConstAt_any_q hLH dp dom hdp
      have h16 : ep + 8#64 + 8#64 = ep + 16#64 := by rw [BitVec.add_assoc]; rfl
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, Re, hhdr, ?_⟩; rw [ite_eq_left (Or.inl (BitVec.eq_of_toNat_eq htag))]
      exact ⟨dp, out, kH, Rd, by simpa [h16] using hRd, hat, hQ out m hm hnmOut⟩
    | lam _ dom _ _ =>
      rcases hep with ⟨_, dp, _, hce, _, hdp, _⟩
      obtain ⟨h0, hns, ⟨hdr, Re, hhdr, htag⟩, hfE⟩ := lkLiveHeapInv_ctor_hdr_field hLH hce
      obtain ⟨Rd, hRd⟩ := hfE 1 (by simp)
      obtain ⟨kH, out, hat, hnmOut⟩ := lkAppHeadConstAt_any_q hLH dp dom hdp
      have h16 : ep + 8#64 + 8#64 = ep + 16#64 := by rw [BitVec.add_assoc]; rfl
      rw [ite_eq_right (fun h => h.elim h0 (by rw [hns]; decide))]
      refine ⟨hdr, Re, hhdr, ?_⟩; rw [ite_eq_left (Or.inr (BitVec.eq_of_toNat_eq htag))]
      exact ⟨dp, out, kH, Rd, by simpa [h16] using hRd, hat, hQ out m hm hnmOut⟩
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
      rcases hep with ⟨_, hce, _⟩; exact hnonBind hce (by decide) (by decide)
    | const _ _ | app _ _ | mdata _ _ =>
      rcases hep with ⟨_, _, hce, _⟩; exact hnonBind hce (by decide) (by decide)
    | proj _ _ _ =>
      rcases hep with ⟨_, _, _, hce, _⟩; exact hnonBind hce (by decide) (by decide)
    | letE _ _ _ _ _ =>
      rcases hep with ⟨_, _, _, _, hce, _⟩; exact hnonBind hce (by decide) (by decide)

private theorem liveHeap_cinfoIsKind_iff_q {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {ci : BitVec 64} {ciV : LkConstInfo} {k : BitVec 32} {Q : Post [i32]} {X : XPost}
    (hLH : LkLiveHeapInv rt H m) (hci : LiveCInfoIn H ci ciV)
    (hQ : ∀ r,
      (k = 5#32 → (r ≠ 0#32 ↔ ∃ iv, ciV = .inductInfo iv)) →
      (k = 6#32 → (r ≠ 0#32 ↔ ∃ cv, ciV = .ctorInfo cv)) →
      (k = 7#32 → (r ≠ 0#32 ↔ ∃ rv, ciV = .recInfo rv)) → Q (r, ()) m) :
    lkCinfoIsKindSpec k (ci, ()) m Q X := by
  dsimp only [lkCinfoIsKindSpec, lkRhIsTagSpec, lkCps, lkObjTagSpec]
  obtain ⟨tag, vp, hc, hmatch⟩ := liveCInfoIn_tag_d hci
  obtain ⟨_, hns, ⟨hdr, R0, hhdr, htag⟩, _⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
  rw [ite_eq_right (by rw [hns]; decide)]
  have hsw : ∀ n : Nat, n < 256 → (hdr.tag.setWidth 32 = BitVec.ofNat 32 n ↔ tag = n) :=
    fun n hn => by
    constructor
    · intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), htag] at ht; exact ht
    · intro h; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := hdr.tag.isLt; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), htag, h]
  refine ⟨hdr, R0, hhdr, hQ _ (fun hk => ?_) (fun hk => ?_) (fun hk => ?_)⟩
  · subst hk; cases ciV <;>
    · first | rw [hmatch] at hsw | rw [hmatch.1] at hsw
      first
      | (rw [ite_eq_left (beq_iff_eq.mpr ((hsw 5 (by decide)).mpr rfl))]
         exact ⟨fun _ => ⟨_, rfl⟩, fun _ => by decide⟩)
      | (rw [ite_eq_right (fun h => by have := (hsw 5 (by decide)).mp (beq_iff_eq.mp h); omega)]
         exact ⟨fun h => absurd rfl h, fun ⟨_, hc'⟩ => by cases hc'⟩)
  · subst hk; cases ciV <;>
    · first | rw [hmatch] at hsw | rw [hmatch.1] at hsw
      first
      | (rw [ite_eq_left (beq_iff_eq.mpr ((hsw 6 (by decide)).mpr rfl))]
         exact ⟨fun _ => ⟨_, rfl⟩, fun _ => by decide⟩)
      | (rw [ite_eq_right (fun h => by have := (hsw 6 (by decide)).mp (beq_iff_eq.mp h); omega)]
         exact ⟨fun h => absurd rfl h, fun ⟨_, hc'⟩ => by cases hc'⟩)
  · subst hk; cases ciV <;>
    · first | rw [hmatch] at hsw | rw [hmatch.1] at hsw
      first
      | (rw [ite_eq_left (beq_iff_eq.mpr ((hsw 7 (by decide)).mpr rfl))]
         exact ⟨fun _ => ⟨_, rfl⟩, fun _ => by decide⟩)
      | (rw [ite_eq_right (fun h => by have := (hsw 7 (by decide)).mp (beq_iff_eq.mp h); omega)]
         exact ⟨fun h => absurd rfl h, fun ⟨_, hc'⟩ => by cases hc'⟩)

public section

/-- Direct construction of `SF-D5a`'s `TcDefEqStructCastBLowerH` on `SfAssemblyInvH` +
`sfAssemblyFrameOps` + `sfAssemblyExtEnv Ψ Γalg` (`40/56` fields discharged directly from real
compiled C0 + `hcic` + `SfAssemblyInvH`!). -/
theorem sfAssembly_defEqStructLowerH_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env)
    (hcic : TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfAssemblyExtEnv Ψ Γalg))
    (ha : SfAssemblyStructAlgExt cfg Ψ Γalg) :
    TcDefEqStructCastBLowerH SfAssemblyFrame InBound bud env oc lkenv v
      cfg.base.tc cfg.base.rt cfg.base.st cfg.base.pool cfg.base.envP
      (SfAssemblyInvH cfg Ψ) sfAssemblyFrameOps (sfAssemblyExtEnv Ψ Γalg) where
  inv_wf := sfAssemblyInvH_to_heapWf
  inv_noDangling := sfAssemblyInvH_to_noDangling
  inv_mono := fun hle hm => hcic.inv_mono hle hm
  inv_frame_sep := fun hm => sfAssemblyInvH_frame_sep hm
  inv_ptrs := fun _ _ _ _ _ _ ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hmem⟩, _, _⟩ => by
    unfold lkTypeCheckerMem at hmem
    exact ⟨⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩⟩
  inv_err := fun H Fr Δ lps k m hm => hcic.inv_err H Fr Δ lps k m hm
  inv_lctx_save := fun H Fr Δ lps k m hm => hcic.inv_lctx_save H Fr Δ lps k m hm
  inv_lctx_ext_of_push := fun rest => ha.inv_lctx_ext_of_push rest
  inc_ok := hcic.inc_ok
  dec_scalar_ok := hcic.dec_scalar_ok
  dec_drop_ok := hcic.dec_drop_ok
  setErr_ok := hcic.setErr_ok
  tag_expr_ok := fun _ _ _ _ _ _ _ _ _ hm he hQ => sfAssembly_deq_tag_ok hm he hQ
  ctorGet_ok := fun _ _ _ _ _ _ _ _ _ _ hm he hidx hQ => sfAssembly_deq_ctorGet_ok hm he hidx hQ
  binderInfo_ok := fun _ _ _ _ _ _ _ _ _ hm he hbi hQ => sfAssembly_deq_binderInfo_ok hm he hbi hQ
  hasLooseBvars_ok := fun H Fr Δ lps k e eE m Q hm he hQ =>
    hcic.hasLooseBvars_ok H Fr Δ lps k e eE m Q hm he fun r m' hm' h0 =>
      hQ r m' hm' fun hr0 =>
        (lkExpr_data_invariant eE (liveExprIn_bvarBounded he)).1.symm.trans (h0 hr0)
  exprEqv_ok := ha.exprEqv_eqv_ok
  box_ok := fun H Fr Δ lps k n m Q hm hlt hQ =>
    has_envRt_q (by mem_spec_q lkEnvRuntimeSpecs) _ _ _ _
      (tcConcreteInvH_box hlt fun bx hbx hsc => hQ bx m hm hbx hsc)
  mkBvar_ok := ha.mkBvar_ok
  mkApp_ok := ha.mkApp_ok
  mkLam_ok := ha.mkLam_ok
  mkProj_ok := ha.mkProj_ok
  mkDontCare_ok := ha.mkDontCare_ok
  getAppFn_ok := fun H Fr Δ lps k e eE m Q hm he hQ => by
    apply has_coreBr_q (by mem_spec_q lkTcCoreBridgeSpecs); dsimp only [lkExprGetAppFnSpec]
    obtain ⟨hd, hdE, args, _, _, heq, hna, hhd, _, hsp, _⟩ :=
      lkAppSpineMem_of_liveExpr_d (sfAssemblyInvH_to_liveHeapInv hm) e eE he
    exact ⟨hd, args.length, hsp,
      hQ hd m hm ⟨hdE, args, heq.trans (lkMkAppSpine_eq_lkApps_d hdE args), hna, hhd⟩⟩
  getAppNumArgs_ok := fun H Fr Δ lps k e eE m Q hm he hQ => by
    apply has_coreBr_q (by mem_spec_q lkTcCoreBridgeSpecs); dsimp only [lkExprGetAppNumArgsSpec]
    obtain ⟨hd, hdE, args, _, _, heq, hna, _, _, hsp, _, hnaE, _⟩ :=
      lkAppSpineMem_of_liveExpr_d (sfAssemblyInvH_to_liveHeapInv hm) e eE he
    have hlt61 : args.length < 2 ^ 61 := hnaE ▸ (sfAssemblyInvH_to_heapAssmWf hm).2.1 e eE he
    refine ⟨hd, args.length, hsp, hQ (BitVec.ofNat 64 args.length) m hm
      ⟨hdE, args, heq.trans (lkMkAppSpine_eq_lkApps_d hdE args), hna, ?_, by omega⟩⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  vecNextCap_ok := fun _ _ _ _ _ _ _ _ _ hm hQ => sfAssembly_deq_vecNextCap_ok hm hQ
  u64VecAlloc_fresh_ok := fun _ _ _ _ _ _ _ _ hm _ hQ => sfAssembly_deq_u64VecAllocFresh_ok hm hQ
  u64VecAlloc_grow_ok := ha.u64VecAlloc_grow_ok
  u64VecFillFwd_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnone hm he heEq hnoApp hnLen holdLen
      hcapLe hcapLt hraw0 hQ =>
    sfAssembly_deq_u64VecFillFwd_ok hnone hm he heEq hnoApp hnLen holdLen hcapLe hcapLt hraw0 hQ
  u64VecFree_ok := fun _ _ _ _ _ _ _ _ _ _ hvf hm hQ => sfAssembly_deq_u64VecFree_ok hvf hm hQ
  objVecFree_ok := ha.objVecFree_ok
  mkCdeclFresh_ok := ha.mkCdeclFresh_ok
  inst1_ok := ha.inst1_ok
  instRev_objVec_ok := ha.instRev_objVec_ok
  instRev_u64Vec_ok := ha.instRev_u64Vec_ok
  mkAppSlice_ok := ha.mkAppSlice_ok
  lctxMkLambda_ok := ha.lctxMkLambda_ok
  lctxValidateFvars_ok := ha.lctxValidateFvars_ok
  envFind_ok := fun H S Fr Δ lps k nm nmN m Q hm _ hnm hQ => by
    have hHas := (sfAssemblyCore_extraCompiledSpecs Ψ).has_envFindRt
    apply sfAssemblyCore_lift_ext (not_in_liveCert_q _ (by t_kernel_rfl)) hHas
    have henvP : ∃ R4, (cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ R4) m := by
      rcases hm with ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _, _⟩
      exact ⟨_, by fperm hmem⟩
    exact sfAssembly_envFindRt_local_ok hm henvP hnm fun ci hci =>
      hQ ci H m (borrowStepH_refl S H) hm fun hne =>
        let ⟨ciV, hlive, _, hfind⟩ := hci hne; ⟨ciV, hfind, hlive⟩
  cinfoIsInduct_ok := fun H Fr Δ lps k ci cval m Q hm hci hQ =>
    has_decl_q (by mem_spec_q lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_cinfoIsKind_iff_q (sfAssemblyInvH_to_liveHeapInv hm) hci fun r h5 _ _ =>
        hQ r m hm (h5 rfl))
  cinfoIsCtor_ok := fun H Fr Δ lps k ci cval m Q hm hci hQ =>
    has_decl_q (by mem_spec_q lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_cinfoIsKind_iff_q (sfAssemblyInvH_to_liveHeapInv hm) hci fun r _ h6 _ =>
        hQ r m hm (h6 rfl))
  cinfoIsRec_ok := fun H Fr Δ lps k ci cval m Q hm hci hQ =>
    has_decl_q (by mem_spec_q lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_cinfoIsKind_iff_q (sfAssemblyInvH_to_liveHeapInv hm) hci fun r _ _ h7 =>
        hQ r m hm (h7 rfl))
  cinfoVal_ok := fun H Fr Δ lps k ci cval m Q hm hci hQ => by
    apply has_decl_q (by mem_spec_q lkEnvDeclFullSpecs)
    obtain ⟨_, vp, hc, hmatch⟩ := liveCInfoIn_tag_d hci
    obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field (sfAssemblyInvH_to_liveHeapInv hm) hc
    obtain ⟨R0, h0⟩ := hfld 0 (by simp)
    exact ⟨vp, R0, by simpa using h0, hQ vp m hm
      (fun _ h => by subst h; exact hmatch.2) (fun _ h => by subst h; exact hmatch.2)
      (fun _ h => by subst h; exact hmatch.2)⟩
  cinfoType_ok := fun H Fr Δ lps k ci cval m Q hm hci hQ => by
    apply has_decl_q (by mem_spec_q lkEnvDeclFullSpecs)
    have hLH := sfAssemblyInvH_to_liveHeapInv hm
    obtain ⟨_, vp, cv, _, _, hcCi, hcVp, ⟨_, _, tp, hcCv, _, _, htp⟩⟩ := liveCInfoIn_cval_d hci
    obtain ⟨_, _, _, hfCi⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCi
    obtain ⟨_, _, _, hfVp⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcVp
    obtain ⟨_, _, _, hfCv⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCv
    obtain ⟨R1, h1⟩ := hfCi 0 (by simp); obtain ⟨R2, h2⟩ := hfVp 0 (by simp)
    obtain ⟨R3, h3⟩ := hfCv 2 (by simp)
    have h24 : cv + 8#64 + BitVec.ofNat 64 (8 * 2) = cv + 24#64 := by rw [BitVec.add_assoc]; rfl
    exact ⟨vp, cv, tp, R1, R2, R3, by simpa using h1, by simpa using h2, by simpa [h24] using h3,
      hQ tp m hm htp⟩
  cinfoLparams_ok := fun H Fr Δ lps k ci cval m Q hm hci hQ => by
    apply has_decl_q (by mem_spec_q lkEnvDeclFullSpecs)
    have hLH := sfAssemblyInvH_to_liveHeapInv hm
    obtain ⟨_, vp, cv, _, _, hcCi, hcVp, ⟨_, lp, _, hcCv, _, hlp, _⟩⟩ := liveCInfoIn_cval_d hci
    obtain ⟨_, _, _, hfCi⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCi
    obtain ⟨_, _, _, hfVp⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcVp
    obtain ⟨_, _, _, hfCv⟩ := lkLiveHeapInv_ctor_hdr_field hLH hcCv
    obtain ⟨R1, h1⟩ := hfCi 0 (by simp); obtain ⟨R2, h2⟩ := hfVp 0 (by simp)
    obtain ⟨R3, h3⟩ := hfCv 1 (by simp)
    have h16 : cv + 8#64 + 8#64 = cv + 16#64 := by rw [BitVec.add_assoc]; rfl
    exact ⟨vp, cv, lp, R1, R2, R3, by simpa using h1, by simpa using h2, by simpa [h16] using h3,
      hQ lp m hm hlp⟩
  inductHasEta_ok := fun H Fr Δ lps k iv ivV m Q hm ⟨_, _, _, _, _, _, _, hc, _⟩ hQ => by
    apply has_decl_q (by mem_spec_q lkEnvDeclFullSpecs)
    obtain ⟨Rs, hs⟩ := liveHeap_ctor_sc_u8_d (sfAssemblyInvH_to_liveHeapInv hm) hc (k := 5)
      (by simp) (by simp)
    refine ⟨_, Rs, by simpa using hs, hQ _ m hm ?_⟩
    cases ivV.hasEta <;> simp
  inductCtors_ok := fun H Fr Δ lps k iv ivV m Q hm
      ⟨_, _, _, _, _, cp, _, hc, _, _, _, _, hcp, _⟩ hQ => by
    apply has_decl_q (by mem_spec_q lkEnvDeclFullSpecs)
    refine liveHeap_field_d (idx := 4) (sfAssemblyInvH_to_liveHeapInv hm) hc (by simp) (by decide)
      (hQ cp m hm hcp fun _ hlo hnil => ?_)
    rw [hnil] at hcp; dsimp only [LiveLpsIn, LkListRealizes] at hcp
    rw [hcp] at hlo; exact absurd hlo (by decide)
  listHead_ctor_ok := fun H Fr Δ lps k ctors nms m Q hm hxs hne hQ => by
    apply has_coreBr_q (by mem_spec_q lkTcCoreBridgeSpecs)
    cases nms with
    | nil => exact absurd rfl hne
    | cons c0 rest =>
      rcases hxs with ⟨hd, tl, hc, hhd, _⟩
      obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInv_ctor_hdr_field (sfAssemblyInvH_to_liveHeapInv hm) hc
      obtain ⟨R0, h0⟩ := hfld 0 (by simp)
      exact ⟨hd, R0, by simpa using h0, hQ hd m hm ⟨c0, rfl, hhd⟩⟩
  ctorInduct_ok := fun H Fr Δ lps k cv cvV m Q hm ⟨_, ip, _, _, _, hc, _, hip, _, _, _⟩ hQ =>
    has_decl_q (by mem_spec_q lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_field_d (idx := 1) (sfAssemblyInvH_to_liveHeapInv hm) hc (by simp) (by decide)
        (hQ ip m hm hip))
  ctorNparams_ok := fun H Fr Δ lps k cv cvV m Q hm ⟨_, _, _, npp, _, hc, _, _, _, hnpp, _⟩ hQ =>
    has_decl_q (by mem_spec_q lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_field_d (idx := 3) (sfAssemblyInvH_to_liveHeapInv hm) hc (by simp) (by decide)
        (hQ npp m hm hnpp))
  ctorNfields_ok := fun H Fr Δ lps k cv cvV m Q hm ⟨_, _, _, _, nfp, hc, _, _, _, _, hnfp⟩ hQ =>
    has_decl_q (by mem_spec_q lkEnvDeclFullSpecs) _ _ _ _
      (liveHeap_field_d (idx := 4) (sfAssemblyInvH_to_liveHeapInv hm) hc (by simp) (by decide)
        (hQ nfp m hm hnfp))
  natToU64Sat_ok := fun _ _ _ _ _ _ _ _ _ hm hn hQ => sfAssembly_deq_natToU64Sat_ok hm hn hQ
  recMajIdx_ok := fun _ _ _ _ _ _ _ _ _ hm hrv hQ => sfAssembly_deq_recMajIdx_ok hm hrv hQ
  recIsK_ok := fun H Fr Δ lps k rv rvV m Q hm ⟨_, _, _, _, _, _, _, hc, _⟩ hQ => by
    apply has_decl_q (by mem_spec_q lkEnvDeclFullSpecs)
    obtain ⟨Rs, hs⟩ := liveHeap_ctor_sc_u8_d (sfAssemblyInvH_to_liveHeapInv hm) hc (k := 0)
      (by simp) (by simp)
    exact ⟨_, Rs, by simpa using hs, hQ _ m hm⟩
  recMajInd_ok := fun _ _ _ _ _ _ _ _ _ hm hrv hQ => sfAssembly_deq_recMajInd_ok hm hrv hQ
  instLparams_ok := ha.instLparams_ok

/-- Direct **`SF-D5a`** `TcLowerDefEqStructCastBPartH` (`9/9` + `eta_expand_iota_sort_realizes`,
valid for ALL `InBound` including `Sort 0..8`!) on `SfAssemblyInvH` + `sfAssemblyExtEnv Ψ Γalg`! -/
theorem sfAssembly_tcLowerDefEqStructPart_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env)
    (hm : TcDefEqStructCastBMeta InBound bud env oc lkenv v)
    (hcic : TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfAssemblyExtEnv Ψ Γalg))
    (ha : SfAssemblyStructAlgExt cfg Ψ Γalg) :
    TcLowerDefEqStructCastBPartH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) :=
  mkTcLowerDefEqStructCastBPartH hm (sfAssembly_defEqStructLowerH_of_compiled cfg Ψ Γalg hcic ha)
    cfg.envPNe

/-! ## 4. Master `UnivTcFullCicCic3.TcLowerDefEqInvH` Assembly (`SF-D5a` + `SF-D5b` → `SF-C2`) -/

/-- **100% Bit-for-Bit Verbatim `14/14`** `UnivTcFullCicCic3.TcLowerDefEqInvH` on ONE common
`SfAssemblyInvH` + `sfAssemblyExtEnv Ψ Γalg` at `InBound := fun _ => True` + `hnoEta`, snapping
`SF-D5a` AND `SF-D5b` directly into `SF-C2` (ZERO `Sf2cStructHToSfC2Bridge`, ZERO
`Sf2dToSfC2Bridge`, ZERO `SfDefEqWaveBEdgeGaps`!). -/
theorem sfAssembly_tcLowerDefEqInvH_top_noEta_of_compiled {bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg (fun _ => True) bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env)
    (hm : TcDefEqStructCastBMeta (fun _ => True) bud env oc lkenv v)
    (hdm : TcDeltaCastMeta (fun _ => True) bud env oc lkenv)
    (hcic : TcLowerCicInvH SfAssemblyFrame (fun _ => True) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfAssemblyExtEnv Ψ Γalg))
    (haS : SfAssemblyStructAlgExt cfg Ψ Γalg)
    (haD : SfAssemblyDeltaAlgExt cfg Ψ Γalg)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false) :
    TcLowerDefEqInvH SfAssemblyFrame (fun _ => True) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) := by
  have hd := sfAssembly_tcLowerDefEqDeltaPart_of_compiled cfg Ψ Γalg hdm hcic haD
  exact mkTcLowerDefEqInvH_firstHalf_verbatim_top_noEta hm
    (sfAssembly_defEqStructLowerH_of_compiled cfg Ψ Γalg hcic haS) cfg.envPNe hnoEta
    hd.lazy_delta_step_realizes_with_sort hd.lazy_delta_proj_realizes
    hd.const_after_delta_ok hd.fvar_after_delta_ok hd.proj_match_after_delta_ok

/-- General-`InBound` (including **`Sort 0..8`**!) `UnivTcFullCicCic3.TcLowerDefEqInvH` assembly
on ONE common `SfAssemblyInvH` + `sfAssemblyExtEnv Ψ Γalg` under `hnoEta`: discharges ALL
**`13/14`** fields verbatim directly from `SF-D5a` + `SF-D5b`, isolating ONLY `try_eta_exp_realizes`
to match `SF-D5a`'s formal `obstruct_tryEtaExp_castB_topSort_no_hEtaSort`! -/
theorem sfAssembly_tcLowerDefEqInvH_noEta_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env)
    (hm : TcDefEqStructCastBMeta InBound bud env oc lkenv v)
    (hdm : TcDeltaCastMeta InBound bud env oc lkenv)
    (hcic : TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ) cfg.base.M
      (sfAssemblyExtEnv Ψ Γalg))
    (haS : SfAssemblyStructAlgExt cfg Ψ Γalg)
    (haD : SfAssemblyDeltaAlgExt cfg Ψ Γalg)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    (hEtaExp : ∀ {Γc : Env}, ExtSub (sfAssemblyExtEnv Ψ Γalg) Γc →
      ∀ {H S Fr k Δ lps t s tE sE t' s' A m Q}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
      UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
      TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
      TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
      TcCalleeLkInferH SfAssemblyFrame InBound bud env oc lkenv cfg.base.tc (SfAssemblyInvH cfg Ψ)
        Γc k Δ lps v →
      TcCalleeLkInferSortH SfAssemblyFrame lps cfg.base.tc (SfAssemblyInvH cfg Ψ) Γc k Δ →
      TcCalleeLkWhnfH SfAssemblyFrame InBound bud env oc lkenv cfg.base.tc (SfAssemblyInvH cfg Ψ)
        Γc k Δ lps v →
      TcCalleeLkWhnfSortH SfAssemblyFrame lps cfg.base.tc (SfAssemblyInvH cfg Ψ) Γc k Δ →
      TcCalleeDefEqH SfAssemblyFrame InBound bud env oc lkenv cfg.base.rt cfg.base.tc
        (SfAssemblyInvH cfg Ψ) Γc k lps v →
      (∀ {H0 S0 Fr0 x x' T m' Q'}, SfAssemblyInvH cfg Ψ H0 Fr0 Δ lps k m' →
        LiveFootprint H0 S0 → S0 x → denVOfHC InBound bud env oc lkenv lps v H0 Δ x x' →
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' T →
        (∀ ok hv r err H1 m'', BorrowStepH S0 H0 H1 → SfAssemblyInvH cfg Ψ H1 Fr0 Δ lps k m'' →
          (ok = true → hv = true → FreshOwnedH H0 H1 S0 r ∧
            ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx x' r' T) →
          Q' (ok, hv, r, err, ()) m'') →
        Γc "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE
          (cfg.base.rt, cfg.base.tc, x, ()) m' Q' (fun _ _ _ _ => False)) →
      (∀ ok eq err H' m', BorrowStepH S H H' → SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' →
        (ok = true → eq = true →
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A) →
        Q (ok, eq, err, ()) m') →
      leanTcTryEtaExpansionCoreSpec Γc (cfg.base.rt, cfg.base.tc, t, s, ()) m Q
        (fun _ _ _ _ => False)) :
    TcLowerDefEqInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvH cfg Ψ)
      (sfAssemblyExtEnv Ψ Γalg) := by
  have hl := sfAssembly_defEqStructLowerH_of_compiled cfg Ψ Γalg hcic haS
  have hp := sfAssembly_tcLowerDefEqStructPart_of_compiled cfg Ψ Γalg hm hcic haS
  have hd := sfAssembly_tcLowerDefEqDeltaPart_of_compiled cfg Ψ Γalg hdm hcic haD
  exact
    { getAppNumArgs_sort_ok := hp.getAppNumArgs_sort_ok
      is_unit_like_loop_realizes := by
        intro Γc hext H0 H1 H2 S Fr k Δ lps t sh sn ind0 ty' ind' w m Q _ hfp0
        exact isUnitLikeLoop_castB_verbatim_noEta hm hl hext cfg.envPNe hnoEta hfp0
      is_unit_like_sort_loop_realizes := hp.is_unit_like_sort_loop_realizes
      is_def_eq_binding_realizes := hp.is_def_eq_binding_realizes
      is_def_eq_app_realizes := hp.is_def_eq_app_realizes
      is_def_eq_args_realizes := hp.is_def_eq_args_realizes
      eta_expand_iota_realizes := hp.eta_expand_iota_realizes
      try_eta_exp_realizes := hEtaExp
      try_eta_struct_realizes := by
        intro Γc hext H S Fr k Δ lps t s tE sE t' s' A m Q _ hinv hS hSt hSs hdT hdS hlcT hlcS
          _ _ htrT htrS hpair
        exact tryEtaStruct_castB_verbatim_noEta hm.toTcDefEqStructCastBMetaCore hl hext cfg.envPNe
          hnoEta hinv hS hSt hSs hdT hdS hlcT hlcS htrT htrS hpair
      lazy_delta_step_realizes := hd.lazy_delta_step_realizes_with_sort
      lazy_delta_proj_realizes := hd.lazy_delta_proj_realizes
      const_after_delta_ok := hd.const_after_delta_ok
      fvar_after_delta_ok := hd.fvar_after_delta_ok
      proj_match_after_delta_ok := hd.proj_match_after_delta_ok }

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfAssembly_envFindRt_local_ok
#assert_std3 SfAssemblyDeltaAlgExt
#assert_std3 sfAssembly_liveDeltaExterns_of_compiled
#assert_std3 sfAssembly_tcLowerDefEqDeltaPart_of_compiled
#assert_std3 SfAssemblyStructAlgExt
#assert_std3 sfAssembly_defEqStructLowerH_of_compiled
#assert_std3 sfAssembly_tcLowerDefEqStructPart_of_compiled
#assert_std3 sfAssembly_tcLowerDefEqInvH_top_noEta_of_compiled
#assert_std3 sfAssembly_tcLowerDefEqInvH_noEta_of_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
