/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullSound
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWitness
public import LeanQbe.T.Examples.LeanKernel.Spec.Cert
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Concrete Finite-`Mem 64` Non-Vacuity Witnesses for Parts 1, 2, & 3 (`EngineWpFullWitness`)

Architecture-free (`0` ISA imports, `XPost := False` / polymorphic `X`, `<= std3`) concrete
finite-`Mem 64` non-vacuity witnesses directly instantiating `lkTcFullWithLive_wpRoInd_ok`,
`lkTcFullRecMod_sound_rec`, AND Part 2's top-level CIC soundness theorems
(`lkTcFull_whnf_sound_isDefEq`, `lkTcFull_isDefEq_sound`, `lkTcFull_check_sound`) on explicit byte
images `(...).At ...` (zero abstract `Mem 64` hypotheses, zero mock single-function environments):

1. **`nv_full_defeq_whnf_live_accel`** (Part 1 + `LiveAccelWp` `438`-fn witness): unified `438`-fn
   `lkTcFullWithLiveEnv nvLivePsiHit nvFullDefEqRemΓ` on explicit `(w1MemBytes.At 0#64)`
   (`tc->hooks = nvLiveHooks ≠ 0#64`), exercising `lk_tc_is_def_eq` -> `lean__tc_is_def_eq_core` ->
   `lk_tc_whnf` -> **LIVE `lk_tc_accel_dispatch`** returning `Bool.true` -> `1#32`!
2. **`nv_full_infer_lambda_cyclic`** (Part 1 cyclic `Core -> InferRem -> Core`):
   `lkTcFullRecMod_sound_rec` on explicit `(nvFullMemBytes 0 0 0 5 0 0).At nvFullTc`!
3. **`nv_full_check_app_defeq_cyclic`** (Part 1 12-fn cyclic `Core -> InferRem -> DefEqExt`):
   `lkTcFullRecMod_sound_rec` on explicit `(nvFullMemBytes 0 nvFullLpOld 0 5 0 0).At nvFullTc`!
4. **Part 2 Concrete Non-Vacuity Witnesses (`nv_part2_whnf_sound_envEq`,
   `nv_part2_isDefEq_sound_envEq`, `nv_part2_check_sound_envEq`, ZERO hypotheses, `0` sorry,
   `<= std3`)**:
   - Constructively inhabits `(TcEnvMeta, TcLowerCicInv, TcLowerDeepInv, TcLowerDefEqInv)` on
     concrete `WFStd3` `Spec.Cert.envEq` (`nv_eq_wfStd3`) and concrete 168-byte finite heap image
     `m0 := (nvFullMemBytes 0#32 nvFullLpOld 0#64 5#64 0#64 0#64).At nvFullTc` satisfying
     `nvP2Inv .empty [] 5 m0`, with genuine disjoint cache addresses (`st + 40/64` infer caches vs
     `st + 88/112` whnf caches vs `st + 160` defeq cache) and genuinely inhabited
     `den.{expr,level,lit,lps,name,nat}`!
   - Directly instantiates `lkTcFull_whnf_sound_isDefEq`, `lkTcFull_isDefEq_sound`, and
     `lkTcFull_check_sound` on that concrete inhabitant and concrete finite `m0 : Mem 64`, proving
     mathematically that the entire Part 2 hypothesis bundle is jointly satisfiable (`¬ False`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWitness
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullSound
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.EngineWpFullWitness leaked arch imports: {arch.toList}"

/-! ## 1. Shared Byte-Image, Membership, & `lkTcFullRecMod` Dispatch Helpers -/

private theorem at_step {a a' : BitVec 64} {b1 b2 : List UInt8} {n : Nat} {P Q : Mem 64 → Prop}
    (hlen : b1.length = n) (ha : a + BitVec.ofNat 64 n = a') (hfit : n + b2.length ≤ 2 ^ 64)
    (h1 : P (b1.At a)) (h2 : Q (b2.At a')) : (P ⋆ Q) ((b1 ++ b2).At a) := by
  subst hlen; subst ha
  have hm : (Eq (b1.At a) ⋆ Eq (b2.At (a + BitVec.ofNat 64 b1.length))) ((b1 ++ b2).At a) :=
    (eq_append_At a b1 b2 hfit) ▸ rfl
  rcases sep_iff.mp hm with ⟨_, _, hu, hd, rfl, rfl⟩; exact sep_iff.mpr ⟨_, _, hu, hd, h1, h2⟩

private theorem at_c64 (a v : BitVec 64) : cell64 a v ((Int.toBytes 8 v.toInt).At a) := rfl
private theorem at_c32 (a : BitVec 64) (v : BitVec 32) :
    cell (t := i32) a v ((Int.toBytes 4 v.toInt).At a) := rfl
private theorem at_c8 (a : BitVec 64) (b : UInt8) : cell (t := i8) a b.toBitVec ([b].At a) := by
  have h := EngineWpState.cell_i8_eq_bytes a b.toBitVec
  have hbu : b.toBitVec.toNat.toUInt8 = b := by
    cases b with | ofBitVec bv => exact congrArg UInt8.ofBitVec (BitVec.eq_of_toNat_eq (by simp))
  rw [h, hbu]; rfl
private theorem at_z (a : BitVec 64) (n : Nat) :
    bytes a (List.replicate n 0) ((List.replicate n 0).At a) := rfl
private theorem at_reg (a : BitVec 64) (n : Nat) :
    region a n ((List.replicate n 0).At a) := ⟨_, List.length_replicate, rfl⟩

private theorem step64 {a a' : BitVec 64} {b2 : List UInt8} {Q : Mem 64 → Prop} (v : BitVec 64)
    (ha : a + 8#64 = a') (hfit : 8 + b2.length ≤ 2 ^ 64) (h2 : Q (b2.At a')) :
    (cell64 a v ⋆ Q) ((Int.toBytes 8 v.toInt ++ b2).At a) :=
  at_step (Int.toBytes_length 8 _) ha hfit (at_c64 a v) h2

private theorem step32 {a a' : BitVec 64} {b2 : List UInt8} {Q : Mem 64 → Prop} (v : BitVec 32)
    (ha : a + 4#64 = a') (hfit : 4 + b2.length ≤ 2 ^ 64) (h2 : Q (b2.At a')) :
    (cell (t := i32) a v ⋆ Q) ((Int.toBytes 4 v.toInt ++ b2).At a) :=
  at_step (Int.toBytes_length 4 _) ha hfit (at_c32 a v) h2

private theorem step8 {a a' : BitVec 64} {b2 : List UInt8} {Q : Mem 64 → Prop} (b : UInt8)
    (ha : a + 1#64 = a') (hfit : 1 + b2.length ≤ 2 ^ 64) (h2 : Q (b2.At a')) :
    (cell (t := i8) a b.toBitVec ⋆ Q) (([b] ++ b2).At a) :=
  at_step rfl ha hfit (at_c8 a b) h2

private theorem stepZ {a a' : BitVec 64} {b2 : List UInt8} {Q : Mem 64 → Prop} (n : Nat)
    (ha : a + BitVec.ofNat 64 n = a') (hfit : n + b2.length ≤ 2 ^ 64) (h2 : Q (b2.At a')) :
    (bytes a (List.replicate n 0) ⋆ Q) ((List.replicate n 0 ++ b2).At a) :=
  at_step List.length_replicate ha hfit (at_z a n) h2

private theorem region_to_mheapSlot (mh : BitVec 64) {m : Mem 64}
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
  rw [h1, h2, show mh + 8#64 + 8#64 = mh + 16#64 by bv_omega,
    h3, show mh + 16#64 + 512#64 = mh + 528#64 by bv_omega,
    h4, show mh + 528#64 + 512#64 = mh + 1040#64 by bv_omega] at hm
  rcases sep_iff.mp hm with ⟨m1, m2345, hu1, hd1, hm1, hm2345⟩
  rcases sep_iff.mp hm2345 with ⟨m2, m345, hu2, hd2, hm2, hm345⟩
  rcases sep_iff.mp hm345 with ⟨m3, m45, hu3, hd3, hm3, hm45⟩
  rcases sep_iff.mp hm45 with ⟨m4, m5, hu4, hd4, hm4, hm5⟩
  obtain ⟨nr, hnr⟩ := region_to_cell_bits (b := 8) hm1
  obtain ⟨act, hact⟩ := region_to_cell_bits (b := 8) hm2
  obtain ⟨hs, hhs, hmh⟩ := LeanQbe.T.region_to_array64 64 (by decide) hm3
  obtain ⟨bs, hbs, hmb⟩ := LeanQbe.T.region_to_array64 64 (by decide) hm4
  obtain ⟨es, hes, hme⟩ := LeanQbe.T.region_to_array64 64 (by decide) hm5
  refine ⟨nr, act, hs, bs, es, hhs, hbs, hes, ?_⟩
  have hall : (cell64 mh nr ⋆ (cell64 (mh + 8#64) act ⋆
      (array64 (mh + 16#64) hs ⋆ (array64 (mh + 528#64) bs ⋆ array64 (mh + 1040#64) es)))) m :=
    sep_iff.mpr ⟨m1, m2345, hu1, hd1, hnr, sep_iff.mpr ⟨m2, m345, hu2, hd2, hact,
      sep_iff.mpr ⟨m3, m45, hu3, hd3, hmh, sep_iff.mpr ⟨m4, m5, hu4, hd4, hmb, hme⟩⟩⟩⟩
  fperm hall

private theorem multiHeap_head_empty {mh : BitVec 64} {regs : List RegionEntry}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hne : 0 < regs.length) (hm : (MultiHeapInv mh regs AllocMap.empty ⋆ R) m) :
    ∃ r0 ∈ regs, r0.live = AllocMap.empty := by
  rcases sep_iff.mp hm with ⟨_, _, _, _, ⟨_, _, _, hlive, _⟩, _⟩
  cases regs with
  | nil => simp at hne
  | cons r0 rs =>
    refine ⟨r0, List.mem_cons_self, ?_⟩
    funext p; have hp := congrFun hlive p; dsimp only [multiLive, AllocMap.empty] at hp ⊢
    cases hrp : r0.live p with | none => rfl | some c => rw [hrp] at hp; cases hp

private theorem lkDecRc1_persistent {hdr : LeanObjHdr} (hrc : hdr.rc = 0#32) :
    lkDecRc1 hdr = hdr := by
  unfold lkDecRc1
  have h0 : hdr.rc.toNat = 0 := by rw [hrc]; rfl
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem lkDataHasFVar_of_isGround {d : BitVec 64} (hg : lkDataIsGround d = true) :
    lkDataHasFVar d = false := by
  unfold lkDataIsGround lkNonGroundMask at hg
  have hzero : (d &&& 0xFFFFFF0000000000#64) = 0#64 := by simpa using hg
  have hbit : d.getLsbD 40 = false := by
    have h40 := congrArg (fun x : BitVec 64 => x.getLsbD 40) hzero
    simpa [BitVec.getLsbD_and] using h40
  unfold lkDataHasFVar
  have h1 : ((d >>> 40) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero => simpa using hbit
    | succ j =>
      have hj : (1#64 : BitVec 64).getLsbD (j + 1) = false := by simp [BitVec.getLsbD_one]
      simp [BitVec.getLsbD_and, hj]
  rw [h1]; rfl

local macro "exmem" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns];
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
local macro "fnmem" lst:ident : tactic =>
  `(tactic| (dsimp only [$lst:ident];
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem call_core {Γext : Env} {k j : Nat} (hj : j + 1 ≤ k) {fn : Fn}
    (hfn : fn ∈ lkTcCoreRecFns) (S : Spec fn.as fn.rs) {xs : Tup Val fn.as} {m : Mem 64}
    {cont : Post fn.rs}
    (heq : lkTcCoreStepEnv (lkTcFullStepPrev Γext j) fn.name fn.as fn.rs xs m cont
      (fun _ _ _ _ => False) = S xs m cont (fun _ _ _ _ => False))
    (h : S xs m cont (fun _ _ _ _ => False)) :
    cCall (lkTcFullStepPrev Γext k) fn.name fn.as fn.rs xs cont m :=
  cCall_fullRec_fn hj (lkTcFullRecMod_mem_core hfn) (lkTcFullRecEnv_core_intro hfn (heq ▸ h))

private theorem call_inferRem {Γext : Env} {k j : Nat} (hj : j + 1 ≤ k) {fn : Fn}
    (hfn : fn ∈ lkTcInferRemFns) (S : Spec fn.as fn.rs) {xs : Tup Val fn.as} {m : Mem 64}
    {cont : Post fn.rs}
    (heq : lkTcInferRemStepEnv (lkTcFullStepPrev Γext j) fn.name fn.as fn.rs xs m cont
      (fun _ _ _ _ => False) = S xs m cont (fun _ _ _ _ => False))
    (h : S xs m cont (fun _ _ _ _ => False)) :
    cCall (lkTcFullStepPrev Γext k) fn.name fn.as fn.rs xs cont m :=
  cCall_fullRec_fn hj (lkTcFullRecMod_mem_inferRem hfn)
    (lkTcFullRecEnv_inferRem_intro hfn (heq ▸ h))

private theorem call_defEqExt {Γext : Env} {k j : Nat} (hj : j + 1 ≤ k) {fn : Fn}
    (hfn : fn ∈ lkTcDefEqExtFns) (S : Spec fn.as fn.rs) {xs : Tup Val fn.as} {m : Mem 64}
    {cont : Post fn.rs}
    (heq : lkTcDefEqExtStepEnv (lkTcFullStepPrev Γext j) fn.name fn.as fn.rs xs m cont
      (fun _ _ _ _ => False) = S xs m cont (fun _ _ _ _ => False))
    (h : S xs m cont (fun _ _ _ _ => False)) :
    cCall (lkTcFullStepPrev Γext k) fn.name fn.as fn.rs xs cont m :=
  cCall_fullRec_fn hj (lkTcFullRecMod_mem_defEqExt hfn)
    (lkTcFullRecEnv_defEqExt_intro hfn (heq ▸ h))

private theorem top_core {Γext : Env} {k : Nat} {fn : Fn} (hfn : fn ∈ lkTcCoreRecFns)
    (S : Spec fn.as fn.rs) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (heq : lkTcCoreStepEnv (lkTcFullStepPrev Γext k) fn.name fn.as fn.rs xs m Q X = S xs m Q X)
    (h : S xs m Q X) :
    Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext fn.name fn.as fn.rs xs m Q X :=
  lkTcFullRec_ofModuleRec_fn (k := k + 1) (lkTcFullRecMod_mem_core hfn)
    (lkTcFullRecEnv_core_intro hfn (heq ▸ h))

private theorem ext_step {Γ : Env} {k : Nat} {f : Sym} {as bs : List Ty}
    (hex : Extern.mk f as bs ∈ lkTcFullRecMod.externs)
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs} (r : Tup Val bs)
    (heq : Γ f as bs xs m cont (fun _ _ _ _ => False) = cont r m) (h : cont r m) :
    cCall (lkTcFullStepPrev Γ k) f as bs xs cont m :=
  cCall_fullRec_ext (ex := Extern.mk f as bs) hex (heq ▸ h)

private theorem ext_step_eq {Γ : Env} {k : Nat} {f : Sym} {as bs : List Ty}
    (hex : Extern.mk f as bs ∈ lkTcFullRecMod.externs)
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs} {r1 r2 : Tup Val bs}
    (heq : Γ f as bs xs m cont (fun _ _ _ _ => False) = cont r1 m) (hr : r1 = r2)
    (h : cont r2 m) : cCall (lkTcFullStepPrev Γ k) f as bs xs cont m :=
  ext_step hex r2 (heq.trans (hr ▸ rfl)) h

local macro "ex64" v:term : tactic =>
  `(tactic| (apply ext_step (by exmem) ($v, ()) rfl; try dsimp only))
local macro "ex32" v:term : tactic =>
  `(tactic| (apply ext_step (by exmem) ($v, ()) rfl; try dsimp only))
local macro "exu" : tactic =>
  `(tactic| (apply ext_step (by exmem) () rfl; try dsimp only))
local macro "exd" : tactic =>
  `(tactic| (apply ext_step (by exmem) (0#32, ()) rfl; try dsimp only))

/-! ## 2. Witness 1 (`nv_full_defeq_whnf_live_accel`): Unified `438`-Fn `DefEq -> Whnf -> LIVE` -/

public section

/-- Contiguous concrete addresses for Witness 1 (`w1St..w1StrTrue` packed at `0x1300..0x1458`). -/
@[expose] def w1St         : BitVec 64 := 0x1300#64
@[expose] def w1NmBoolTrue : BitVec 64 := 0x13D8#64
@[expose] def w1NmBool     : BitVec 64 := 0x13F0#64
@[expose] def w1StrBool    : BitVec 64 := 0x1408#64
@[expose] def w1StrTrue    : BitVec 64 := 0x1430#64

/-- Persistent header (`rc = 0#32`, `tag = 1#8` = `Name.str`, `other = 2#8`) for `Name.str`. -/
@[expose] def w1HdrNameStr : LeanObjHdr :=
  { rc := 0#32, csSz := 24#16, other := 2#8, tag := 1#8 }

/-- Ground `Bool.true` constant expression and β-redex `(fun b : Bool => b) Bool.true`. -/
@[expose] def w1BoolTrueE : LkExpr := .const (lkStrName2 "Bool" "true") []
@[expose] def w1BoolBetaE : LkExpr :=
  .app (.lam (lkStrName1 "b") (.const (lkStrName1 "Bool") []) (.bvar 0) .default) w1BoolTrueE

/-- Concrete 4-byte ASCII `LkString` layout (`size = 5`, bytes `b0..b3` at `+32..+35`). -/
abbrev w1Str4Mem (p : BitVec 64) (b0 b1 b2 b3 : BitVec 8) : Mem 64 → Prop :=
  bytes p (List.replicate 8 0) ⋆ cell64 (p + 8#64) 5#64 ⋆
  bytes (p + 16#64) (List.replicate 16 0) ⋆
  cell (t := i8) (p + 32#64) b0 ⋆ cell (t := i8) (p + 33#64) b1 ⋆
  cell (t := i8) (p + 34#64) b2 ⋆ cell (t := i8) (p + 35#64) b3 ⋆
  bytes (p + 36#64) (List.replicate 4 0)

/-- Concrete `Bool.true` `Expr.Const` + `Name.str` + ASCII `String` (`"Bool"`, `"true"`) slab at
`0x1200..0x1458`, exercising compiled `lk_tc_is_bool_true` + LIVE `lk_tc_accel_dispatch`! -/
abbrev w1ObjMem : Mem 64 → Prop :=
  (LeanObjHdr.bytesRep.atPtr nvLiveProof nvHdrConst ⋆ cell64 (nvLiveProof + 8#64) 1#64 ⋆
    cell64 (nvLiveProof + 16#64) 1#64 ⋆ cell64 (nvLiveProof + 24#64) w1BoolTrueE.data) ⋆
  (LeanObjHdr.bytesRep.atPtr nvLiveApp nvHdrApp0 ⋆ cell64 (nvLiveApp + 8#64) 1#64 ⋆
    cell64 (nvLiveApp + 16#64) nvLiveProof ⋆ cell64 (nvLiveApp + 24#64) w1BoolBetaE.data) ⋆
  (LeanObjHdr.bytesRep.atPtr nvLiveRes nvHdrConst ⋆ cell64 (nvLiveRes + 8#64) w1NmBoolTrue ⋆
    cell64 (nvLiveRes + 16#64) 1#64 ⋆ cell64 (nvLiveRes + 24#64) w1BoolTrueE.data) ⋆
  (LeanObjHdr.bytesRep.atPtr w1NmBoolTrue w1HdrNameStr ⋆ cell64 (w1NmBoolTrue + 8#64) w1NmBool ⋆
    cell64 (w1NmBoolTrue + 16#64) w1StrTrue) ⋆
  (LeanObjHdr.bytesRep.atPtr w1NmBool w1HdrNameStr ⋆ cell64 (w1NmBool + 8#64) 1#64 ⋆
    cell64 (w1NmBool + 16#64) w1StrBool) ⋆
  w1Str4Mem w1StrBool 0x42#8 0x6F#8 0x6F#8 0x6C#8 ⋆
  w1Str4Mem w1StrTrue 0x74#8 0x72#8 0x75#8 0x65#8

@[expose] def w1TcBytes : List UInt8 :=
  Int.toBytes 8 w1St.toInt ++ (List.replicate 40 0 ++ (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
  (Int.toBytes 8 (100#64 : BitVec 64).toInt ++ (Int.toBytes 8 (5#64 : BitVec 64).toInt ++
  (Int.toBytes 4 (0#32 : BitVec 32).toInt ++ (Int.toBytes 4 (0#32 : BitVec 32).toInt ++
  (Int.toBytes 8 (0#64 : BitVec 64).toInt ++ (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
  (Int.toBytes 8 (0#64 : BitVec 64).toInt ++ (Int.toBytes 8 nvLiveHooks.toInt ++
   List.replicate 8 0))))))))))

@[expose] def w1HooksBytes : List UInt8 :=
  Int.toBytes 8 nvLiveCb.toInt ++ (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
  (Int.toBytes 4 (0#32 : BitVec 32).toInt ++ (Int.toBytes 4 (1#32 : BitVec 32).toInt ++
  (Int.toBytes 8 (0#64 : BitVec 64).toInt ++ (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
   Int.toBytes 8 (0#64 : BitVec 64).toInt)))))

@[expose] def w1QuadBytes (v0 v1 v2 v3 : BitVec 64) : List UInt8 :=
  Int.toBytes 8 v0.toInt ++ (Int.toBytes 8 v1.toInt ++
  (Int.toBytes 8 v2.toInt ++ Int.toBytes 8 v3.toInt))

@[expose] def w1TripleBytes (v0 v1 v2 : BitVec 64) : List UInt8 :=
  Int.toBytes 8 v0.toInt ++ (Int.toBytes 8 v1.toInt ++ Int.toBytes 8 v2.toInt)

@[expose] def w1Str4Bytes (b0 b1 b2 b3 : UInt8) : List UInt8 :=
  List.replicate 8 0 ++ (Int.toBytes 8 (5#64 : BitVec 64).toInt ++ (List.replicate 16 0 ++
  ([b0] ++ ([b1] ++ ([b2] ++ ([b3] ++ List.replicate 4 0))))))

/-- Explicit `0x20000`-byte concrete heap image for Witness 1 (zero abstract `Mem 64`
hypotheses!): contains `mheapSlot nvLiveRt`, `LkTypeChecker` (`hooks = nvLiveHooks ≠ 0`,
`rec_depth = 0`, `max_rec_depth = 100`, `fuel = 5`), live `AccelHooks`, `w1ObjMem` (`Bool.true` +
`w1BoolBetaE`), `LkTcState` (`rt`, `pool`, `env = 0`, `env_ver = 0`), and `nvLiveReg`. -/
@[expose] def w1MemBytes : List UInt8 :=
  let z (n : Nat) := List.replicate n (0 : UInt8)
  z 0x0800 ++ (z 1552 ++ (z 0x01F0 ++ (w1TcBytes ++ (z 0x88 ++ (w1HooksBytes ++ (z 0xD0 ++
  (w1QuadBytes nvHdrConst.toWord 1#64 1#64 w1BoolTrueE.data ++ (z 32 ++
  (w1QuadBytes nvHdrApp0.toWord 1#64 nvLiveProof w1BoolBetaE.data ++ (z 32 ++
  (w1QuadBytes nvHdrConst.toWord w1NmBoolTrue 1#64 w1BoolTrueE.data ++ (z 0x60 ++
  (w1TripleBytes nvLiveRt nvLivePool 0#64 ++ (z 184 ++ (Int.toBytes 8 (0#64 : BitVec 64).toInt ++
  (w1TripleBytes w1HdrNameStr.toWord w1NmBool w1StrTrue ++
  (w1TripleBytes w1HdrNameStr.toWord 1#64 w1StrBool ++
  (w1Str4Bytes 0x42 0x6F 0x6F 0x6C ++ (w1Str4Bytes 0x74 0x72 0x75 0x65 ++
  (z 0xEBA8 ++ (z 33500 ++ z 32036)))))))))))))))))))))

/-- Concrete `Γrem` environment supplying ONLY the `5` hash-map/eqv externs outside
`lkTcStateLiveCertMod` (`336` certified fns); every other extern (`lk_tc_accel_dispatch`,
`lk_tc_is_bool_true`, `lk_tc_sync_env`, `lk_expr_has_fvar`, `lk_obj_tag`, `lk_dec`) is routed
automatically to compiled `lkTcStateLiveCertEnv nvLivePsiHit`! -/
@[expose] def nvFullDefEqRemΓ : Env := fun f as bs _ m Q _ =>
  match f, as, bs with
  | "lk_expr_eqv", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_expr_pset_contains", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (0#32, ()) m
  | "lk_expr_pset_insert", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (0#32, ()) m
  | "lk_expr_map_find", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_expr_map_insert", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (0#32, ()) m
  | _, _, _ => False

end

private theorem w1BoolTrue_data_ground : lkDataIsGround w1BoolTrueE.data = true := by
  have hbv : w1BoolTrueE.BVarRangeBounded := fun _ h => nomatch h
  exact (lkExpr_data_isGround_iff _ hbv).mpr (lkExprIsGround_const_nil _)

private theorem w1BoolBeta_data_ground : lkDataIsGround w1BoolBetaE.data = true := by
  have hbv : w1BoolBetaE.BVarRangeBounded := by
    simp [w1BoolBetaE, w1BoolTrueE, LkExpr.BVarRangeBounded, lkExprMaxBvr]
  exact (lkExpr_data_isGround_iff _ hbv).mpr (by decide)

private theorem w1TcBytes_len : w1TcBytes.length = 120 := by
  simp only [w1TcBytes, List.length_append, List.length_replicate, Int.toBytes_length]
private theorem w1HooksBytes_len : w1HooksBytes.length = 48 := by
  simp only [w1HooksBytes, List.length_append, Int.toBytes_length]
private theorem w1QuadBytes_len (a b c d) : (w1QuadBytes a b c d).length = 32 := by
  simp only [w1QuadBytes, List.length_append, Int.toBytes_length]
private theorem w1TripleBytes_len (a b c) : (w1TripleBytes a b c).length = 24 := by
  simp only [w1TripleBytes, List.length_append, Int.toBytes_length]
private theorem w1Str4Bytes_len (a b c d) : (w1Str4Bytes a b c d).length = 40 := by
  simp only [w1Str4Bytes, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, Int.toBytes_length]

local macro "lfit" : tactic =>
  `(tactic| (simp only [List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, Int.toBytes_length, w1TcBytes_len, w1HooksBytes_len, w1QuadBytes_len,
    w1TripleBytes_len, w1Str4Bytes_len]; omega))

private theorem w1_at_quad (a v0 v1 v2 v3 : BitVec 64) :
    (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2 ⋆ cell64 (a + 24#64) v3)
      ((w1QuadBytes v0 v1 v2 v3).At a) := by
  have hm := step64 v0 rfl (by lfit) <| step64 v1 (by bv_omega : a + 8#64 + 8#64 = a + 16#64)
    (by lfit) <| step64 v2 (by bv_omega : a + 16#64 + 8#64 = a + 24#64) (by lfit) (at_c64 _ v3)
  unfold w1QuadBytes; fperm hm

private theorem w1_at_triple (a v0 v1 v2 : BitVec 64) :
    (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ cell64 (a + 16#64) v2)
      ((w1TripleBytes v0 v1 v2).At a) := by
  have hm := step64 v0 rfl (by lfit) <|
    step64 v1 (by bv_omega : a + 8#64 + 8#64 = a + 16#64) (by lfit) (at_c64 _ v2)
  unfold w1TripleBytes; fperm hm

private theorem w1_at_str4 (a : BitVec 64) (b0 b1 b2 b3 : UInt8) :
    w1Str4Mem a b0.toBitVec b1.toBitVec b2.toBitVec b3.toBitVec
      ((w1Str4Bytes b0 b1 b2 b3).At a) := by
  have hm := stepZ 8 rfl (by lfit) <| step64 5#64 (by bv_omega : a + 8#64 + 8#64 = a + 16#64)
    (by lfit) <| stepZ 16 (by bv_omega : a + 16#64 + 16#64 = a + 32#64) (by lfit) <|
    step8 b0 (by bv_omega : a + 32#64 + 1#64 = a + 33#64) (by lfit) <|
    step8 b1 (by bv_omega : a + 33#64 + 1#64 = a + 34#64) (by lfit) <|
    step8 b2 (by bv_omega : a + 34#64 + 1#64 = a + 35#64) (by lfit) <|
    step8 b3 (by bv_omega : a + 35#64 + 1#64 = a + 36#64) (by lfit) (at_z _ 4)
  unfold w1Str4Bytes w1Str4Mem; fperm hm

private theorem w1_at_tc :
    (cell64 nvLiveTc w1St ⋆ cell64 (nvLiveTc + 48#64) 0#64 ⋆ cell64 (nvLiveTc + 56#64) 100#64 ⋆
     cell64 (nvLiveTc + 64#64) 5#64 ⋆ lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
     cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad) (w1TcBytes.At nvLiveTc) := by
  have hm := step64 w1St rfl (by lfit) <|
    stepZ 40 (by decide : nvLiveTc + 8#64 + 40#64 = nvLiveTc + 48#64) (by lfit) <|
    step64 0#64 (by decide : nvLiveTc + 48#64 + 8#64 = nvLiveTc + 56#64) (by lfit) <|
    step64 100#64 (by decide : nvLiveTc + 56#64 + 8#64 = nvLiveTc + 64#64) (by lfit) <|
    step64 5#64 (by decide : nvLiveTc + 64#64 + 8#64 = nvLiveTc + 72#64) (by lfit) <|
    step32 0#32 (by decide : nvLiveTc + 72#64 + 4#64 = nvLiveTc + 76#64) (by lfit) <|
    step32 0#32 (by decide : nvLiveTc + 76#64 + 4#64 = nvLiveTc + 80#64) (by lfit) <|
    step64 0#64 (by decide : nvLiveTc + 80#64 + 8#64 = nvLiveTc + 88#64) (by lfit) <|
    step64 0#64 (by decide : nvLiveTc + 88#64 + 8#64 = nvLiveTc + 96#64) (by lfit) <|
    step64 0#64 (by decide : nvLiveTc + 96#64 + 8#64 = nvLiveTc + 104#64) (by lfit) <|
    step64 nvLiveHooks (by decide : nvLiveTc + 104#64 + 8#64 = nvLiveTc + 112#64) (by lfit)
      (at_z _ 8)
  unfold w1TcBytes lkKernelDiagMem nvLiveTcPad
  simp only [show nvLiveTc + 72#64 + 4#64 = nvLiveTc + 76#64 by decide,
    show nvLiveTc + 72#64 + 8#64 = nvLiveTc + 80#64 by decide,
    show nvLiveTc + 72#64 + 16#64 = nvLiveTc + 88#64 by decide,
    show nvLiveTc + 72#64 + 24#64 = nvLiveTc + 96#64 by decide]
  fperm hm

private theorem w1_at_hooks :
    lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 0#64 0#64 0#64
      (w1HooksBytes.At nvLiveHooks) := by
  have hm := step64 nvLiveCb rfl (by lfit) <|
    step64 0#64 (by decide : nvLiveHooks + 8#64 + 8#64 = nvLiveHooks + 16#64) (by lfit) <|
    step32 0#32 (by decide : nvLiveHooks + 16#64 + 4#64 = nvLiveHooks + 20#64) (by lfit) <|
    step32 1#32 (by decide : nvLiveHooks + 20#64 + 4#64 = nvLiveHooks + 24#64) (by lfit) <|
    step64 0#64 (by decide : nvLiveHooks + 24#64 + 8#64 = nvLiveHooks + 32#64) (by lfit) <|
    step64 0#64 (by decide : nvLiveHooks + 32#64 + 8#64 = nvLiveHooks + 40#64) (by lfit)
      (at_c64 _ 0#64)
  unfold w1HooksBytes lkAccelHooksMem; fperm hm

private theorem w1_mem_init_inv :
    ∃ (Rslack : Mem 64 → Prop),
      (mheapSlot nvLiveRt ⋆ region nvLiveReg 33500 ⋆
       cell64 nvLiveTc w1St ⋆ cell64 w1St nvLiveRt ⋆
       cell64 (w1St + 8#64) nvLivePool ⋆ cell64 (w1St + 16#64) 0#64 ⋆
       cell64 (w1St + 208#64) 0#64 ⋆ cell64 (nvLiveTc + 48#64) 0#64 ⋆
       cell64 (nvLiveTc + 56#64) 100#64 ⋆ cell64 (nvLiveTc + 64#64) 5#64 ⋆
       lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
       cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆
       lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 0#64 0#64 0#64 ⋆
       w1ObjMem ⋆ Rslack) (w1MemBytes.At 0#64) := by
  have hhdr : ∀ p h, LeanObjHdr.bytesRep.atPtr p h = cell64 p h.toWord := fun _ _ => rfl
  have hm :=
    stepZ 0x0800 (by decide : (0#64 : BitVec 64) + 0x0800#64 = nvLiveRt) (by lfit) <|
    at_step List.length_replicate rfl (by lfit)
      (region_to_mheapSlot nvLiveRt (at_reg nvLiveRt 1552)) <|
    stepZ 0x01F0 (by decide : nvLiveRt + 1552#64 + 0x01F0#64 = nvLiveTc) (by lfit) <|
    at_step w1TcBytes_len rfl (by lfit) w1_at_tc <|
    stepZ 0x88 (by decide : nvLiveTc + 120#64 + 0x88#64 = nvLiveHooks) (by lfit) <|
    at_step w1HooksBytes_len rfl (by lfit) w1_at_hooks <|
    stepZ 0xD0 (by decide : nvLiveHooks + 48#64 + 0xD0#64 = nvLiveProof) (by lfit) <|
    at_step (w1QuadBytes_len _ _ _ _) rfl (by lfit)
      (w1_at_quad nvLiveProof nvHdrConst.toWord 1#64 1#64 w1BoolTrueE.data) <|
    stepZ 32 (by decide : nvLiveProof + 32#64 + 32#64 = nvLiveApp) (by lfit) <|
    at_step (w1QuadBytes_len _ _ _ _) rfl (by lfit)
      (w1_at_quad nvLiveApp nvHdrApp0.toWord 1#64 nvLiveProof w1BoolBetaE.data) <|
    stepZ 32 (by decide : nvLiveApp + 32#64 + 32#64 = nvLiveRes) (by lfit) <|
    at_step (w1QuadBytes_len _ _ _ _) rfl (by lfit)
      (w1_at_quad nvLiveRes nvHdrConst.toWord w1NmBoolTrue 1#64 w1BoolTrueE.data) <|
    stepZ 0x60 (by decide : nvLiveRes + 32#64 + 0x60#64 = w1St) (by lfit) <|
    at_step (w1TripleBytes_len _ _ _) rfl (by lfit) (w1_at_triple w1St nvLiveRt nvLivePool 0#64) <|
    stepZ 184 (by decide : w1St + 24#64 + 184#64 = w1St + 208#64) (by lfit) <|
    step64 0#64 (by decide : w1St + 208#64 + 8#64 = w1NmBoolTrue) (by lfit) <|
    at_step (w1TripleBytes_len _ _ _) (by decide : w1NmBoolTrue + 24#64 = w1NmBool) (by lfit)
      (w1_at_triple w1NmBoolTrue w1HdrNameStr.toWord w1NmBool w1StrTrue) <|
    at_step (w1TripleBytes_len _ _ _) (by decide : w1NmBool + 24#64 = w1StrBool) (by lfit)
      (w1_at_triple w1NmBool w1HdrNameStr.toWord 1#64 w1StrBool) <|
    at_step (w1Str4Bytes_len _ _ _ _) (by decide : w1StrBool + 40#64 = w1StrTrue) (by lfit)
      (show w1Str4Mem w1StrBool 0x42#8 0x6F#8 0x6F#8 0x6C#8 _ from
        w1_at_str4 w1StrBool 0x42 0x6F 0x6F 0x6C) <|
    at_step (w1Str4Bytes_len _ _ _ _) rfl (by lfit)
      (show w1Str4Mem w1StrTrue 0x74#8 0x72#8 0x75#8 0x65#8 _ from
        w1_at_str4 w1StrTrue 0x74 0x72 0x75 0x65) <|
    stepZ 0xEBA8 (by decide : w1StrTrue + 40#64 + 0xEBA8#64 = nvLiveReg) (by lfit) <|
    at_step List.length_replicate rfl (by lfit) (at_reg nvLiveReg 33500) (at_z _ 32036)
  unfold w1MemBytes w1ObjMem; simp only [hhdr]; exact ⟨_, by fperm hm⟩

private theorem liveExt_has_of_mem (Ψ : CodeSpecEnv) (Γrem : Env)
    {as bs : List Ty} (nm : Sym) (S : Spec as bs)
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ lkTcStateLiveCertSpecs Ψ) :
    (lkTcFullLiveExtEnv Ψ Γrem).Has nm S := by
  have hnames : (lkTcStateLiveCertSpecs Ψ).map SpecEntry.name =
      lkTcStateLiveCertMod.fns.map Fn.name := by
    have hs := congrArg (List.map Prod.fst) (lkTcStateLiveCertSpecs_sigs Ψ)
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using hs
  exact (Env.Sat.has_of_noExit_false (lkTcStateLiveCertEnv_sat Ψ) hmem rfl).override_new
    (hnames ▸ List.mem_map_of_mem hmem)

private theorem liveMod_not_mem_rem5_bool :
    (["lk_expr_eqv", "lk_expr_pset_contains", "lk_expr_pset_insert",
      "lk_expr_map_find", "lk_expr_map_insert"].all fun f =>
      !(lkTcStateLiveCertMod.fns.map Fn.name).contains f) = true := by
  t_kernel_rfl

private theorem ext_rem5 {Ψ : CodeSpecEnv} {k : Nat} {f : Sym} {as bs : List Ty}
    (hex : Extern.mk f as bs ∈ lkTcFullRecMod.externs)
    (h5 : f ∈ ["lk_expr_eqv", "lk_expr_pset_contains", "lk_expr_pset_insert",
      "lk_expr_map_find", "lk_expr_map_insert"])
    {xs : Tup Val as} {m : Mem 64} {cont : Post bs} (r : Tup Val bs)
    (heq : nvFullDefEqRemΓ f as bs xs m cont (fun _ _ _ _ => False) = cont r m) (h : cont r m) :
    cCall (lkTcFullStepPrev (lkTcFullLiveExtEnv Ψ nvFullDefEqRemΓ) k) f as bs xs cont m := by
  have hall := List.all_eq_true.mp liveMod_not_mem_rem5_bool f h5
  simp only [Bool.not_eq_true'] at hall
  have hnot : f ∉ lkTcStateLiveCertMod.fns.map Fn.name := fun hm => by
    have hc := List.contains_iff_mem.mpr hm; rw [hall] at hc; cases hc
  exact cCall_fullRec_ext (ex := Extern.mk f as bs) hex ((Env.override_neg hnot).mpr (heq ▸ h))

private theorem w1_mheap_in_live {fn : Fn} (h : fn ∈ c0_mheap_fns) :
    fn ∈ lkTcStateLiveCertMod.fns := by
  simp only [lkTcStateLiveCertMod, lkTcStateFullCertMod, lkEnvCertMod, c0MultiHeapMod,
    List.mem_append]
  left; left; left; left; left; left; left; left; left; left; right; exact h

private theorem w1_sync_ok {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (cell64 nvLiveTc w1St ⋆ cell64 (w1St + 16#64) 0#64 ⋆
           cell64 (w1St + 208#64) 0#64 ⋆ R) m) (hQ : Q () m) :
    lkTcSyncEnvSpec (nvLiveTc, ()) m Q (fun _ _ _ _ => False) :=
  ⟨w1St, 0#64, 0#64, 0#64, R, by simp only [↓reduceIte]; exact ⟨trivial, hm⟩,
    by simp only [lkTcEnvVerTag, ↓reduceIte]; exact hQ⟩

private theorem w1_tag_ok {o : BitVec 64} {hdr : LeanObjHdr} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} (hns : isTaggedScalar o ≠ true)
    (hm : (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m) (hQ : Q (hdr.tag.setWidth 32, ()) m) :
    lkObjTagSpec (o, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkObjTagSpec]; rw [ite_eq_right hns]; exact ⟨hdr, R, hm, hQ⟩

private theorem w1_str4_ok {s w0 : BitVec 64} {b0 b1 b2 b3 : BitVec 8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hm : (w1Str4Mem s b0 b1 b2 b3 ⋆ R) m)
    (hb0 : b0.setWidth 32 = lkU64LeWant 0#64 w0 0#64)
    (hb1 : b1.setWidth 32 = lkU64LeWant 1#64 w0 0#64)
    (hb2 : b2.setWidth 32 = lkU64LeWant 2#64 w0 0#64)
    (hb3 : b3.setWidth 32 = lkU64LeWant 3#64 w0 0#64)
    (hQ : Q (1#32, ()) m) :
    lkStrEqU64LeSpec (s, 4#64, w0, 0#64, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkStrEqU64LeSpec, lkCps, lkStringSizeSpec]
  refine ⟨5#64, _, by dsimp only [w1Str4Mem] at hm; framecalc using hm, ?_⟩
  rw [ite_eq_right (by decide)]
  change lkStrEqU64LeLoop s 4#64 w0 0#64 0 4 Q m
  dsimp only [lkStrEqU64LeLoop, lkCps, lkStringByteAtSpec]
  refine ⟨b0, _, by rw [show s + 32#64 + 0#64 = s + 32#64 by bv_omega]
                    dsimp only [w1Str4Mem] at hm; framecalc using hm, ?_⟩
  rw [hb0, ite_eq_right (fun h => h rfl)]
  refine ⟨b1, _, by rw [show s + 32#64 + 1#64 = s + 33#64 by bv_omega]
                    dsimp only [w1Str4Mem] at hm; framecalc using hm, ?_⟩
  rw [hb1, ite_eq_right (fun h => h rfl)]
  refine ⟨b2, _, by rw [show s + 32#64 + 2#64 = s + 34#64 by bv_omega]
                    dsimp only [w1Str4Mem] at hm; framecalc using hm, ?_⟩
  rw [hb2, ite_eq_right (fun h => h rfl)]
  refine ⟨b3, _, by rw [show s + 32#64 + 3#64 = s + 35#64 by bv_omega]
                    dsimp only [w1Str4Mem] at hm; framecalc using hm, ?_⟩
  rw [hb3, ite_eq_right (fun h => h rfl)]; exact hQ

private theorem w1_isBoolTrue_ok {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hm : (w1ObjMem ⋆ R) m) (hQ : Q (1#32, ()) m) :
    lkTcIsBoolTrueSpec (nvLiveRes, ()) m Q (fun _ _ _ _ => False) := by
  have h0 : ∀ p : BitVec 64, p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 :=
    fun p => by bv_omega
  have h1 : ∀ p : BitVec 64, p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 :=
    fun p => by bv_omega
  dsimp only [lkTcIsBoolTrueSpec, lkCps, lkCtorGetSpec, lkNameIsStr1Spec]
  refine w1_tag_ok (by decide) (by dsimp only [w1ObjMem] at hm; framecalc using hm) ?_
  rw [ite_eq_right (by decide), h0]
  refine ⟨w1NmBoolTrue, _, by dsimp only [w1ObjMem] at hm; framecalc using hm, ?_⟩
  rw [ite_eq_right (by decide)]
  refine w1_tag_ok (by decide) (by dsimp only [w1ObjMem] at hm; framecalc using hm) ?_
  rw [ite_eq_right (by decide), h0]
  refine ⟨w1NmBool, _, by dsimp only [w1ObjMem] at hm; framecalc using hm, ?_⟩
  rw [ite_eq_right (by decide)]
  refine w1_tag_ok (by decide) (by dsimp only [w1ObjMem] at hm; framecalc using hm) ?_
  rw [ite_eq_right (by decide), h0]
  refine ⟨1#64, _, by dsimp only [w1ObjMem] at hm; framecalc using hm, ?_⟩
  rw [ite_eq_right (by decide), h1]
  refine ⟨w1StrBool, _, by dsimp only [w1ObjMem] at hm; framecalc using hm, ?_⟩
  refine w1_str4_ok (by dsimp only [w1ObjMem] at hm; fperm hm)
    (by decide) (by decide) (by decide) (by decide) ?_
  rw [ite_eq_right (by decide), h1]
  refine ⟨w1StrTrue, _, by dsimp only [w1ObjMem] at hm; framecalc using hm, ?_⟩
  exact w1_str4_ok (by dsimp only [w1ObjMem] at hm; fperm hm)
    (by decide) (by decide) (by decide) (by decide) hQ

private theorem w1_accel_hit {regs : List RegionEntry} {Rext : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} (hne : 0 < regs.length)
    (hm : (MultiHeapInv nvLiveRt regs AllocMap.empty ⋆
      cell64 nvLiveTc w1St ⋆ cell64 w1St nvLiveRt ⋆
      cell64 (w1St + 8#64) nvLivePool ⋆ cell64 (w1St + 16#64) 0#64 ⋆
      cell64 (w1St + 208#64) 0#64 ⋆ cell64 (nvLiveTc + 48#64) 1#64 ⋆
      cell64 (nvLiveTc + 56#64) 100#64 ⋆ cell64 (nvLiveTc + 64#64) 4#64 ⋆
      lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
      cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆
      lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 0#64 0#64 0#64 ⋆
      w1ObjMem ⋆ Rext) m)
    (hPost : ∀ regsF mEnd, SameRegionsGeom regs regsF →
      (MultiHeapInv nvLiveRt regsF AllocMap.empty ⋆
       lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 1#64 0#64 0#64 ⋆
       lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
       cell64 nvLiveTc w1St ⋆ cell64 w1St nvLiveRt ⋆
       cell64 (w1St + 8#64) nvLivePool ⋆ cell64 (w1St + 16#64) 0#64 ⋆
       cell64 (w1St + 208#64) 0#64 ⋆ cell64 (nvLiveTc + 48#64) 1#64 ⋆
       cell64 (nvLiveTc + 56#64) 100#64 ⋆ cell64 (nvLiveTc + 64#64) 4#64 ⋆
       cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆
       w1ObjMem ⋆ Rext) mEnd → Q (nvLiveRes, ()) mEnd) :
    lkTcAccelDispatchSpec nvLivePsiHit (nvLiveTc, nvLiveApp, ()) m Q (fun _ _ _ _ => False) := by
  have hOffA : nvLiveApp + 8#64 + (nvHdrApp0.other.setWidth 64 <<< 3) = nvLiveApp + 24#64 := by
    decide
  have hOffP : nvLiveProof + 8#64 + (nvHdrConst.other.setWidth 64 <<< 3) = nvLiveProof + 24#64 := by
    decide
  have hOffR : nvLiveRes + 8#64 + (nvHdrConst.other.setWidth 64 <<< 3) = nvLiveRes + 24#64 := by
    decide
  have hEmpty := multiHeap_head_empty hne (by fperm hm)
  refine ⟨nvLiveHooks, _, by fperm hm, ?_⟩; rw [ite_eq_right (by decide : nvLiveHooks ≠ 0#64)]
  refine ⟨nvLiveCb, 0#64, 0#32, 1#32, 0#64, 0#64, 0#64, _, by fperm hm, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine ⟨nvHdrApp0, _, by dsimp only [w1ObjMem] at hm; framecalc using hm, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨w1BoolBetaE.data, ⟨_, by dsimp only [w1ObjMem] at hm; rw [hOffA]; framecalc using hm⟩, ?_⟩
  rw [ite_eq_right (by simp [w1BoolBeta_data_ground])]
  refine ⟨w1St, nvLiveRt, _, by framecalc using hm, ?_⟩
  refine ⟨regs, AllocMap.empty, _, by fperm hm, fun raw m3 hmal => ?_⟩
  dsimp only
  rcases hmal with ⟨_, hoom, _⟩ |
      ⟨regs1, cap, hgeom1, hrawNe, _, h96le, _, _, _, hfitCap, hliveNone, hm3⟩
  · obtain ⟨r0, hr0M, hr0E⟩ := hEmpty
    have hmo := hoom r0 hr0M; rw [hr0E] at hmo
    exact False.elim (not_mayOom_small_empty (by decide) hmo)
  · rw [ite_eq_right hrawNe]
    have h96 : 96 ≤ cap := by have : (96#64 : BitVec 64).toNat = 96 := rfl; omega
    have hSplit : region raw cap = (region raw 96 ⋆ region (raw + 96#64) (cap - 96)) :=
      (region_merge_eq (by omega) (by omega)).symm
    rw [hSplit] at hm3
    let Rbase : Mem 64 → Prop :=
      cell64 w1St nvLiveRt ⋆ cell64 (w1St + 8#64) nvLivePool ⋆ cell64 (w1St + 208#64) 0#64 ⋆
      cell64 (nvLiveTc + 48#64) 1#64 ⋆ cell64 (nvLiveTc + 56#64) 100#64 ⋆
      lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
      cell64 (nvLiveTc + 104#64) nvLiveHooks ⋆ nvLiveTcPad ⋆ w1ObjMem ⋆ Rext
    refine ⟨0#64, 4#64, MultiHeapInv nvLiveRt regs1 (AllocMap.empty.insert raw cap) ⋆
      region (raw + 96#64) (cap - 96) ⋆
      lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ Rbase, ?_⟩
    simp only [↓reduceIte]; refine ⟨by dsimp only [Rbase]; fperm hm3, fun m4 hm4 => ?_⟩
    dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen]
    rw [ite_eq_right (by decide)]
    dsimp only [lkCpp0TryReduceAccelSpecGen]; rw [ite_eq_right (by decide : nvLiveHooks ≠ 0#64)]
    refine ⟨nvLiveCb, 0#64, 0#32, 1#32, 0#64, 0#64, 0#64, _, by fperm hm4, ?_⟩
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    refine ⟨nvHdrApp0, _, by dsimp only [Rbase, w1ObjMem] at hm4; framecalc using hm4, ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨w1BoolBetaE.data,
      ⟨_, by dsimp only [Rbase, w1ObjMem] at hm4; rw [hOffA]; framecalc using hm4⟩, ?_⟩
    rw [ite_eq_right (by simp [w1BoolBeta_data_ground])]
    refine ⟨nvLiveProof, _, by dsimp only [Rbase, w1ObjMem] at hm4; framecalc using hm4, ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨nvHdrConst, w1BoolTrueE.data,
      ⟨_, by dsimp only [Rbase, w1ObjMem] at hm4; rw [hOffP]; framecalc using hm4⟩, ?_⟩
    rw [ite_eq_right (by simp [w1BoolTrue_data_ground])]
    intro m5 hm5; refine ⟨⟨rfl, rfl, rfl⟩, rfl, ?_⟩
    refine ⟨nvLiveCb, 0#64, 1#32, 1#32, 0#64, 0#64, 0#64, _, by fperm hm5, ?_⟩
    rw [ite_eq_right (by decide : nvLiveRes ≠ 0#64),
      ite_eq_right (by decide : isTaggedScalar nvLiveRes ≠ true)]
    refine ⟨nvHdrConst, w1BoolTrueE.data,
      ⟨_, by dsimp only [Rbase, w1ObjMem] at hm5; rw [hOffR]; framecalc using hm5⟩, ?_⟩
    rw [ite_eq_right (by simp [w1BoolTrue_data_ground])]
    intro m6 hm6
    refine ⟨4#64, 4#64, 0#32, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
      0#32, 1#32, 1#32, _, by fperm hm6, fun m7 hm7 => ?_⟩
    refine ⟨regs1, AllocMap.empty.insert raw cap,
      cell64 (nvLiveTc + 64#64) 4#64 ⋆ cell64 nvLiveTc w1St ⋆ cell64 (w1St + 16#64) 0#64 ⋆
      lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 1#64 0#64 0#64 ⋆ Rbase, ?_⟩
    rw [ite_eq_right hrawNe]
    refine ⟨cap, AllocMap.insert_self AllocMap.empty raw cap, by rw [hSplit]; fperm hm7,
      fun regsF m8 hgeomF hm8 => ?_⟩
    rw [allocMap_erase_insert_none hliveNone] at hm8
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    exact hPost regsF m8 (sameRegionsGeom_trans hgeom1 hgeomF)
      (by dsimp only [Rbase] at hm8; fperm hm8)

private theorem liveExt_has_rt (Ψ : CodeSpecEnv) (Γrem : Env) {as bs : List Ty} (nm : Sym)
    (S : Spec as bs) (hm : ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs) :
    (lkTcFullLiveExtEnv Ψ Γrem).Has nm S :=
  liveExt_has_of_mem _ _ _ _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hm))))))))))

private theorem liveExt_has_st (Ψ : CodeSpecEnv) (Γrem : Env) {as bs : List Ty} (nm : Sym)
    (S : Spec as bs) (hm : ⟨nm, as, bs, S, false⟩ ∈ lkTcStateClosedSpecs) :
    (lkTcFullLiveExtEnv Ψ Γrem).Has nm S :=
  liveExt_has_of_mem _ _ _ _ (List.mem_append_left _ (List.mem_append_right _ hm))

public section

/-- **Concrete Non-Vacuity Witness 1 (`nv_full_defeq_whnf_live_accel`, unified `438`-fn
`lkTcFullWithLiveEnv`, `hooks ≠ 0#64`):**
On explicit `0x20000`-byte concrete image `(w1MemBytes.At 0#64)` (zero abstract `Mem 64`
hypotheses!), instantiates `lkTcFullWithLive_wpRoInd_ok` in the SINGLE shared `438`-function
environment `lkTcFullWithLiveEnv nvLivePsiHit nvFullDefEqRemΓ` to execute:
`c0_mheap_init.body` -> `c0_mheap_add_region.body` -> `lk_tc_is_def_eq.body` ->
`lean__tc_is_def_eq.body` -> `lean__tc_is_def_eq_core.body` (`DefEqExt`, `rec_depth: 0 -> 1`,
`fuel: 5 -> 4`) -> `lean__tc_quick_is_def_eq.body` (`Core2`, `2#32`) -> compiled
`lk_expr_has_fvar` -> compiled `lk_tc_is_bool_true` -> `lk_tc_whnf.body` -> `lean__tc_whnf.body`
-> **LIVE compiled `lk_tc_accel_dispatch.body`** (`hits: 0 -> 1`, `in_accel_hook: 0 -> 1 -> 0`,
`AllocMap.empty`, returning `nvLiveRes`) -> compiled `lk_tc_is_bool_true` -> compiled `lk_dec` ->
`rec_depth: 1 -> 0` -> `lk_expr_pset_insert` -> `1#32` (`LK_TC_TRUE`)! -/
theorem nv_full_defeq_whnf_live_accel (X : XPost) :
    let Γ := lkTcFullWithLiveEnv nvLivePsiHit nvFullDefEqRemΓ
    Func.wpRoInd RoState.empty Γ nvLivePsiHit c0_mheap_init.body (nvLiveRt, ())
      (w1MemBytes.At 0#64)
      (fun () mInit =>
        Func.wpRoInd RoState.empty Γ nvLivePsiHit c0_mheap_add_region.body
          (nvLiveRt, nvLiveReg, 33500#64, ()) mInit
          (fun (ok1, ()) m2 =>
            ok1 = 1#64 ∧
            Func.wpRoInd RoState.empty Γ nvLivePsiHit lk_tc_is_def_eq.body
              (nvLiveTc, nvLiveApp, nvLiveRes, ()) m2
              (fun (r, ()) mEnd =>
                r = 1#32 ∧
                ∃ regsF Rfin,
                  SameRegionsGeom nvLiveInitRegs regsF ∧
                  (MultiHeapInv nvLiveRt regsF AllocMap.empty ⋆
                   lkAccelHooksMem nvLiveHooks nvLiveCb 0#64 0#32 1#32 1#64 0#64 0#64 ⋆
                   cell64 (nvLiveTc + 48#64) 0#64 ⋆ cell64 (nvLiveTc + 64#64) 4#64 ⋆
                   lkKernelDiagMem (nvLiveTc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆ Rfin) mEnd)
              X)
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  obtain ⟨Rslack, hm0⟩ := w1_mem_init_inv
  have hOk := lkTcFullWithLive_wpRoInd_ok RoState.empty nvLivePsiHit nvFullDefEqRemΓ
  apply hOk.2 c0_mheap_init (w1_mheap_in_live (by simp [c0_mheap_fns]))
  apply lkTcStateLiveCertEnv_has_mheap_init nvLivePsiHit
  refine ⟨_, by fperm hm0, fun m1 hm1 => ?_⟩
  apply hOk.2 c0_mheap_add_region (w1_mheap_in_live (by simp [c0_mheap_fns]))
  apply lkTcStateLiveCertEnv_has_mheap_add_region nvLivePsiHit
  have hcap : (33500#64 : BitVec 64).toNat = 33500 := rfl
  refine ⟨[], AllocMap.empty, _, by rw [hcap]; fperm hm1, fun ok1 m2 hres => ?_⟩
  rcases hres with ⟨_, hbad, _⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
  · exfalso; have hpad : initPad nvLiveReg = 0 := by decide
    rcases hbad with h1 | h2 | h3 | h4 | ⟨_, hm, _⟩
    · unfold mheapMaxRegions at h1; simp at h1
    · exact absurd h2 (by decide)
    · rw [hcap] at h3; have : nvLiveReg.toNat = 65536 := rfl; omega
    · rw [hcap, hpad] at h4; unfold heapBytes pageStride at h4; omega
    · nomatch hm
  · rw [hcap] at hm2; dsimp only [List.nil_append] at hm2; refine ⟨rfl, ?_⟩
    have hasTag := liveExt_has_rt nvLivePsiHit nvFullDefEqRemΓ "lk_obj_tag" lkObjTagSpec
      (by fnmem lkEnvRuntimeSpecs)
    have hasDec := liveExt_has_rt nvLivePsiHit nvFullDefEqRemΓ "lk_dec" lkDecCoreSpec
      (by fnmem lkEnvRuntimeSpecs)
    have hasFvar := liveExt_has_of_mem nvLivePsiHit nvFullDefEqRemΓ "lk_expr_has_fvar"
      lkExprHasFVarSpec (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (by fnmem lkTcCoreBridgeSpecs))))))
    have hasSync := liveExt_has_st nvLivePsiHit nvFullDefEqRemΓ "lk_tc_sync_env" lkTcSyncEnvSpec
      (by fnmem lkTcStateClosedSpecs)
    have hasBoolT := liveExt_has_st nvLivePsiHit nvFullDefEqRemΓ "lk_tc_is_bool_true"
      lkTcIsBoolTrueSpec (by fnmem lkTcStateClosedSpecs)
    have hasAccel := lkTcFullLiveExtEnv_has_live_accel nvLivePsiHit nvFullDefEqRemΓ
    have hMemDefEq : lk_tc_is_def_eq ∈ lkTcCoreRecFns := by fnmem lkTcCoreRecFns
    apply hOk.1 lk_tc_is_def_eq (lkTcFullRecMod_mem_core hMemDefEq) _ m2 _ X
    refine top_core (k := 4) hMemDefEq (lkTcIsDefEqSpec _) rfl ?_
    dsimp only [lkTcIsDefEqSpec, cWrapExpB, mTcRt, mRd64]
    refine ⟨w1St, _, by framecalc using hm2, nvLiveRt, _, by framecalc using hm2, ?_⟩
    refine call_core (j := 3) (by decide) (fn := lean__tc_is_def_eq) (by fnmem lkTcCoreRecFns)
      (leanTcIsDefEqSpec _) rfl ?_
    dsimp only [leanTcIsDefEqSpec]
    refine call_defEqExt (j := 2) (by decide) (fn := lean__tc_is_def_eq_core)
      (by fnmem lkTcDefEqExtFns) (leanTcIsDefEqCoreSpec _) rfl ?_
    dsimp only [leanTcIsDefEqCoreSpec, scopedRecDepthEnter, mRd32]
    refine ⟨0#32, _, by unfold lkKernelDiagMem at hm2; framecalc using hm2, ?_⟩
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    refine ⟨0#64, 100#64, 5#64, _, by fperm hm2, ?_⟩
    rw [ite_eq_right (by decide : (0#64 : BitVec 64).ult 100#64 ≠ false),
      ite_eq_right (by decide : (5#64 : BitVec 64) ≠ 0#64)]
    intro m3 hm3
    refine cCall_fullRec_ext (ex := Extern.mk "lk_tc_sync_env" t1 []) (by exmem)
      (hasSync _ _ _ _ (w1_sync_ok (by fperm hm3) ?_))
    -- `lean__tc_quick_is_def_eq` (`k = 1`) -> `2#32` (`UNDEF`)
    refine call_core (j := 0) (by decide) (fn := lean__tc_quick_is_def_eq)
      (by fnmem lkTcCoreRecFns) (leanTcQuickIsDefEqSpec _) rfl ?_
    dsimp only [leanTcQuickIsDefEqSpec, mTcStPool, mRd64]
    rw [ite_eq_right (by decide : nvLiveApp ≠ nvLiveRes)]
    refine ⟨w1St, _, by framecalc using hm3, nvLivePool, _, by framecalc using hm3, ?_⟩
    apply ext_rem5 (by exmem) (by simp) (0#32, ()) rfl; dsimp only
    rw [ite_eq_right (by decide : (0#32 : BitVec 32) ≠ 2#32),
      ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    dsimp only [leanTcQuickAfterEqv, mTcStPool, mRd64]
    refine ⟨w1St, _, by framecalc using hm3, nvLivePool, _, by framecalc using hm3, ?_⟩
    apply ext_rem5 (by exmem) (by simp) (0#32, ()) rfl; dsimp only
    rw [ite_eq_right (by decide : (0#32 : BitVec 32) ≠ 2#32),
      ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    refine cCall_fullRec_ext (ex := Extern.mk "lk_obj_tag" t1 [i32]) (by exmem) (hasTag _ _ _ _
      (w1_tag_ok (by decide) (by dsimp only [w1ObjMem] at hm3; framecalc using hm3) ?_))
    refine cCall_fullRec_ext (ex := Extern.mk "lk_obj_tag" t1 [i32]) (by exmem) (hasTag _ _ _ _
      (w1_tag_ok (by decide) (by dsimp only [w1ObjMem] at hm3; framecalc using hm3) ?_))
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_right (by decide : (true : Bool) ≠ false),
      ite_eq_right (by decide : ¬ (2#32 : BitVec 32) ≠ 2#32)]
    -- `lk_expr_has_fvar(nvLiveApp) = 0`, `lk_tc_is_bool_true(nvLiveRes) = 1`
    refine cCall_fullRec_ext (ex := Extern.mk "lk_expr_has_fvar" t1 [i32]) (by exmem)
      (hasFvar _ _ _ _ ?_)
    dsimp only [lkExprHasFVarSpec, lkExprDataSpec]
    have hOffA : nvLiveApp + 8#64 + (nvHdrApp0.other.setWidth 64 <<< 3) = nvLiveApp + 24#64 := by
      decide
    refine ⟨nvHdrApp0, w1BoolBetaE.data, _,
      by dsimp only [w1ObjMem] at hm3; rw [hOffA]; framecalc using hm3, ?_⟩
    rw [lkDataHasFVar_of_isGround w1BoolBeta_data_ground, ite_eq_right (by decide)]
    refine cCall_fullRec_ext (ex := Extern.mk "lk_tc_is_bool_true" t1 [i32]) (by exmem)
      (hasBoolT _ _ _ _ (w1_isBoolTrue_ok (by fperm hm3) ?_))
    dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    -- `lk_tc_whnf` (`k = 2`) -> `lean__tc_whnf` (`k = 1`) -> LIVE `lk_tc_accel_dispatch`!
    refine call_core (j := 1) (by decide) (fn := lk_tc_whnf) (by fnmem lkTcCoreRecFns)
      (lkTcWhnfSpec _) rfl ?_
    dsimp only [lkTcWhnfSpec, cWrapExpE, mTcRt, mRd64]
    refine ⟨w1St, _, by framecalc using hm3, nvLiveRt, _, by framecalc using hm3, ?_⟩
    refine call_core (j := 0) (by decide) (fn := lean__tc_whnf) (by fnmem lkTcCoreRecFns)
      (leanTcWhnfSpec _) rfl ?_
    dsimp only [leanTcWhnfSpec, mRd32]
    refine ⟨0#32, _, by unfold lkKernelDiagMem at hm3; framecalc using hm3, ?_⟩
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    refine cCall_fullRec_ext (ex := Extern.mk "lk_obj_tag" t1 [i32]) (by exmem) (hasTag _ _ _ _
      (w1_tag_ok (by decide) (by dsimp only [w1ObjMem] at hm3; framecalc using hm3) ?_))
    dsimp only; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    dsimp only [leanTcWhnfAfterFvar, mTcStPool, mRd64]
    refine cCall_fullRec_ext (ex := Extern.mk "lk_tc_sync_env" t1 []) (by exmem)
      (hasSync _ _ _ _ (w1_sync_ok (by fperm hm3) ?_))
    refine ⟨w1St, _, by framecalc using hm3, nvLivePool, _, by framecalc using hm3, ?_⟩
    apply ext_rem5 (by exmem) (by simp) (0#64, ()) rfl; dsimp only
    rw [ite_eq_right (by decide : (0#64 : BitVec 64) ≠ 2#64),
      ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    refine ⟨nvLiveHooks, _, by framecalc using hm3, ?_⟩
    rw [ite_eq_left (by decide : nvLiveHooks ≠ 0#64)]
    refine cCall_fullRec_ext (ex := Extern.mk "lk_tc_accel_dispatch" t2 t1) (by exmem)
      (hasAccel _ _ _ _ (w1_accel_hit (by decide : 0 < nvLiveInitRegs.length) (by fperm hm3) ?_))
    intro regsF m4 hgeomF hm4; dsimp only [mAdoptTcOptRes, mRd32]
    refine ⟨0#32, _, by unfold lkKernelDiagMem at hm4; framecalc using hm4, ?_⟩
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
      ite_eq_right (by decide : nvLiveRes ≠ 0#64)]
    apply ext_rem5 (by exmem) (by simp) (0#32, ()) rfl; dsimp only
    rw [ite_eq_right (by decide : (0#32 : BitVec 32) ≠ 2#32),
      ite_eq_right (by decide : (true : Bool) ≠ false)]
    refine cCall_fullRec_ext (ex := Extern.mk "lk_dec" t2 [i32]) (by exmem) (hasDec _ _ _ _ ?_)
    right; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (by decide)]
    dsimp only [mAdoptTcRes, mRd32]
    refine ⟨0#32, _, by unfold lkKernelDiagMem at hm4; framecalc using hm4, ?_⟩
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
      ite_eq_right (by decide : nvLiveRes ≠ 0#64)]
    refine cCall_fullRec_ext (ex := Extern.mk "lk_tc_is_bool_true" t1 [i32]) (by exmem)
      (hasBoolT _ _ _ _ (w1_isBoolTrue_ok (by fperm hm4) ?_))
    dsimp only; rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    refine cCall_fullRec_ext (ex := Extern.mk "lk_dec" t2 [i32]) (by exmem) (hasDec _ _ _ _ ?_)
    right; dsimp only [lkDecNonFreeSpec]
    rw [ite_eq_right (by decide : ¬ (nvLiveRes = 0#64 ∨ isTaggedScalar nvLiveRes = true))]
    refine ⟨nvHdrConst, _, rfl,
      by dsimp only [w1ObjMem] at hm4; framecalc using hm4, fun m5 hm5 => ?_⟩
    rw [lkDecRc1_persistent rfl] at hm5; dsimp only [scopedRecDepthExit, mUpd64]
    refine ⟨1#64, _, by fperm hm5, fun m6 hm6 => ?_⟩
    rw [ite_eq_right (by decide : (true : Bool) ≠ false), ite_eq_left rfl]
    refine ⟨w1St, _, by framecalc using hm6, nvLivePool, _, by framecalc using hm6, ?_⟩
    apply ext_rem5 (by exmem) (by simp) (0#32, ()) rfl; dsimp only
    rw [ite_eq_right (by decide : (0#32 : BitVec 32) ≠ 2#32),
      ite_eq_right (by decide : (true : Bool) ≠ false)]
    exact ⟨rfl, regsF, _, hgeomF, by framecalc using hm6⟩

/-! ## 3. Shared Concrete 168-Byte Heap Image for Cyclic Witnesses 2 & 3 -/

@[expose] def nvFullTc     : BitVec 64 := 0x2000#64
@[expose] def nvFullSt     : BitVec 64 := 0x2080#64
@[expose] def nvFullBuf    : BitVec 64 := 0x2098#64
@[expose] def nvFullRt     : BitVec 64 := 0x2100#64
@[expose] def nvFullPool   : BitVec 64 := 0x2200#64
@[expose] def nvFullEnv    : BitVec 64 := 0x2300#64
@[expose] def nvFullLam2   : BitVec 64 := 0x3002#64
@[expose] def nvFullLam1   : BitVec 64 := 0x3001#64
@[expose] def nvFullBody   : BitVec 64 := 0x3000#64
@[expose] def nvFullDom    : BitVec 64 := 0x3010#64
@[expose] def nvFullFv0    : BitVec 64 := 0x3020#64
@[expose] def nvFullFv1    : BitVec 64 := 0x3021#64
@[expose] def nvFullLvlU   : BitVec 64 := 0x3030#64
@[expose] def nvFullLvlSu  : BitVec 64 := 0x3031#64
@[expose] def nvFullSortTy : BitVec 64 := 0x3032#64
@[expose] def nvFullResPi  : BitVec 64 := 0x5000#64
@[expose] def nvFullLpOld  : BitVec 64 := 0x4100#64
@[expose] def nvFullLpNew  : BitVec 64 := 0x4110#64
@[expose] def nvFullAppE   : BitVec 64 := 0x4200#64
@[expose] def nvFullAppFn  : BitVec 64 := 0x4210#64
@[expose] def nvFullAppArg : BitVec 64 := 0x4220#64
@[expose] def nvFullDeclFn : BitVec 64 := 0x4228#64
@[expose] def nvFullDeclA  : BitVec 64 := 0x422C#64
@[expose] def nvFullPiTy   : BitVec 64 := 0x4230#64
@[expose] def nvFullPiBody : BitVec 64 := 0x4238#64
@[expose] def nvFullArgTy  : BitVec 64 := 0x4240#64
@[expose] def nvFullResApp : BitVec 64 := 0x5100#64

/-- Explicit 168-byte heap image at `nvFullTc = 0x2000` (`LkTypeChecker` 128B + `LkTcState` 24B +
2-slot `u64` buffer 16B). -/
@[expose] def nvFullMemBytes (er : BitVec 32) (lp rd fl b0 b1 : BitVec 64) : List UInt8 :=
  w1TripleBytes nvFullSt 1#64 0#64 ++ (List.replicate 12 0 ++ (Int.toBytes 4 er.toInt ++
  (w1QuadBytes lp rd 100#64 fl ++ (Int.toBytes 4 (0#32 : BitVec 32).toInt ++
  (List.replicate 52 0 ++ (w1TripleBytes nvFullRt nvFullPool nvFullEnv ++
  (Int.toBytes 8 b0.toInt ++ Int.toBytes 8 b1.toInt)))))))

@[expose] def nvFullPad : Mem 64 → Prop :=
  bytes (nvFullTc + 24#64) (List.replicate 12 0) ⋆ bytes (nvFullTc + 76#64) (List.replicate 52 0)

@[expose] def nvFullMemInv (er : BitVec 32) (lp rd fl b0 b1 : BitVec 64) (m : Mem 64) : Prop :=
  (cell64 nvFullTc nvFullSt ⋆ cell64 (nvFullTc + 8#64) 1#64 ⋆
   cell64 (nvFullTc + 16#64) 0#64 ⋆ cell (t := i32) (nvFullTc + 36#64) er ⋆
   cell64 (nvFullTc + 40#64) lp ⋆ cell64 (nvFullTc + 48#64) rd ⋆
   cell64 (nvFullTc + 56#64) 100#64 ⋆ cell64 (nvFullTc + 64#64) fl ⋆
   cell (t := i32) (nvFullTc + 72#64) 0#32 ⋆ cell64 nvFullSt nvFullRt ⋆
   cell64 (nvFullSt + 8#64) nvFullPool ⋆ cell64 (nvFullSt + 16#64) nvFullEnv ⋆
   cell64 nvFullBuf b0 ⋆ cell64 (nvFullBuf + 8#64) b1 ⋆ nvFullPad) m

theorem nv_full_mem_inv (er : BitVec 32) (lp rd fl b0 b1 : BitVec 64) :
    nvFullMemInv er lp rd fl b0 b1 ((nvFullMemBytes er lp rd fl b0 b1).At nvFullTc) := by
  have hm :=
    at_step (w1TripleBytes_len _ _ _) rfl (by lfit) (w1_at_triple nvFullTc nvFullSt 1#64 0#64) <|
    stepZ 12 (by decide : nvFullTc + 24#64 + 12#64 = nvFullTc + 36#64) (by lfit) <|
    step32 er (by decide : nvFullTc + 36#64 + 4#64 = nvFullTc + 40#64) (by lfit) <|
    at_step (w1QuadBytes_len _ _ _ _) (by decide : nvFullTc + 40#64 + 32#64 = nvFullTc + 72#64)
      (by lfit) (w1_at_quad (nvFullTc + 40#64) lp rd 100#64 fl) <|
    step32 0#32 (by decide : nvFullTc + 72#64 + 4#64 = nvFullTc + 76#64) (by lfit) <|
    stepZ 52 (by decide : nvFullTc + 76#64 + 52#64 = nvFullSt) (by lfit) <|
    at_step (w1TripleBytes_len _ _ _) (by decide : nvFullSt + 24#64 = nvFullBuf) (by lfit)
      (w1_at_triple nvFullSt nvFullRt nvFullPool nvFullEnv) <|
    step64 b0 rfl (by lfit) (at_c64 _ b1)
  simp only [show nvFullTc + 40#64 + 8#64 = nvFullTc + 48#64 by decide,
    show nvFullTc + 40#64 + 16#64 = nvFullTc + 56#64 by decide,
    show nvFullTc + 40#64 + 24#64 = nvFullTc + 64#64 by decide] at hm
  unfold nvFullMemBytes nvFullMemInv nvFullPad; fperm hm

/-! ## 4. Witness 2 (`nv_full_infer_lambda_cyclic`): Cyclic `Core -> InferRem -> Core` -/

@[expose] def nvFullInfTag (e : BitVec 64) : BitVec 32 :=
  if e = nvFullLam2 ∨ e = nvFullLam1 then 6#32 else 3#32

@[expose] def nvFullInfGet (e : BitVec 64) (i : BitVec 32) : BitVec 64 :=
  if e = nvFullLam2 ∧ i = 2#32 then nvFullLam1
  else if e = nvFullLam1 ∧ i = 2#32 then nvFullBody
  else if e = nvFullLam2 ∧ i = 0#32 then 1#64
  else if e = nvFullLam1 ∧ i = 0#32 then 3#64
  else if e = nvFullBody ∧ i = 0#32 then nvFullLvlU
  else nvFullDom

/-- Concrete lower-layer external environment for Witness 2 (`lk_tc_infer` -> `lean__tc_infer` ->
`lean__tc_infer_type_core` -> `lean__tc_infer_lambda` -> back-edge `lean__tc_infer_type_core`). -/
@[expose] def nvFullInfΓ : Env := fun f as bs xs m Q _ =>
  match f, as, bs with
  | "lk_inc", [.bits 64], [] => Q () m
  | "lk_dec", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_sync_env", [.bits 64], [] => Q () m
  | "lk_expr_has_loose_bvars", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_expr_map_find", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_expr_map_insert", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (0#32, ()) m
  | "lk_obj_tag", [.bits 64], [.bits 32] => Q (nvFullInfTag xs.1, ()) m
  | "lk_ctor_get", [.bits 64, .bits 32], [.bits 64] => Q (nvFullInfGet xs.1 xs.2.1, ()) m
  | "lk_expr_binder_info", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_expr_instantiate_rev", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      Q (xs.2.1, ()) m
  | "lk_lctx_mk_cdecl_fresh",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 32], [.bits 64] =>
      Q (if xs.2.2.2.1 = 1#64 then nvFullFv0 else nvFullFv1, ()) m
  | "lk_tc_vec_next_cap", [.bits 64, .bits 64], [.bits 64] => Q (2#64, ()) m
  | "lk_tc_u64_vec_alloc", [.bits 64, .bits 64, .bits 64], [.bits 64] => Q (nvFullBuf, ()) m
  | "lk_tc_obj_vec_free", [.bits 64, .bits 64, .bits 64], [] => Q () m
  | "lk_level_mk_succ", [.bits 64, .bits 64], [.bits 64] => Q (nvFullLvlSu, ()) m
  | "lk_expr_mk_sort", [.bits 64, .bits 64], [.bits 64] => Q (nvFullSortTy, ()) m
  | "lk_expr_cheap_beta_reduce", [.bits 64, .bits 64], [.bits 64] => Q (xs.2.1, ()) m
  | "lk_lctx_mk_pi", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 32], [.bits 64] =>
      Q (if xs.2.2.1 = 2#64 ∧ xs.2.2.2.1 = nvFullBuf ∧ xs.2.2.2.2.1 = nvFullSortTy then nvFullResPi
         else 0#64, ()) m
  | _, _, _ => False

end

/-- Reusable entry lemma for `lean__tc_infer_type_core` on `nvFullMemInv`: steps through
`lk_expr_has_loose_bvars`, `scopedRecDepthEnter` (`rd -> rd+1`, `fl -> fl-1`), `lk_tc_sync_env`,
`mTcStPool`, and cache miss `lk_expr_map_find` = `0#64`. -/
private theorem nv_infer_core_enter {Γ : Env} {k j : Nat} (hj : j + 1 ≤ k) {e : BitVec 64}
    {io : Bool} {er : BitVec 32} {lp rd fl b0 b1 : BitVec 64} {m : Mem 64} {cont : Post tExpE}
    (hrd : rd.ult 100#64 ≠ false) (hfl : fl ≠ 0#64)
    (hm : nvFullMemInv er lp rd fl b0 b1 m)
    (hhlb : ∀ k', Γ "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m k' (fun _ _ _ _ => False) =
      k' (0#32, ()) m)
    (hsync : ∀ m1 k', Γ "lk_tc_sync_env" t1 [] (nvFullTc, ()) m1 k' (fun _ _ _ _ => False) =
      k' () m1)
    (hfind : ∀ m1 cache k', Γ "lk_expr_map_find" t4 t1 (nvFullRt, nvFullPool, cache, e, ()) m1 k'
      (fun _ _ _ _ => False) = k' (0#64, ()) m1)
    (hTag : ∀ m1, nvFullMemInv er lp (rd + 1#64) (fl - 1#64) b0 b1 m1 →
      cTag (lkTcFullStepPrev Γ j) e (fun tag m4 =>
        let cache := if io = true then nvFullSt + 64#64 else nvFullSt + 40#64
        let onErr (ec : BitVec 32) (m' : Mem 64) : Prop :=
          scopedRecDepthExit nvFullTc (fun m'' => cont (false, 0#64, ec, ()) m'') m'
        let onErrR (ec : BitVec 32) (m' : Mem 64) : Prop :=
          cDec (lkTcFullStepPrev Γ j) nvFullRt 1#64 (onErr ec) m'
        let afterR (r : BitVec 64) (m4 : Mem 64) : Prop :=
          cCall1 (lkTcFullStepPrev Γ j) "lk_expr_map_insert" t5 i32
            (nvFullRt, nvFullPool, cache, e, r, ()) (fun ins m5 =>
              if ins = 2#32 then
                mTcFailOom (lkTcFullStepPrev Γ j) nvFullTc (fun ec =>
                  cDec (lkTcFullStepPrev Γ j) nvFullRt r (onErr ec)) m5
              else scopedRecDepthExit nvFullTc (fun m'' => cont (true, r, 0#32, ()) m'') m5) m4
        let afterT (res : Tup Val tExpE) (m4 : Mem 64) : Prop :=
          let (ok, t, err, ()) := res
          if ok = false then onErrR err m4
          else cDec (lkTcFullStepPrev Γ j) nvFullRt 1#64 (afterR t) m4
        if tag = 9#32 then
          cCall (lkTcFullStepPrev Γ j) "lean__tc_infer_lit" t3 tExpE
            (nvFullRt, nvFullTc, e, ()) afterT m4
        else if tag = 10#32 then
          cGet (lkTcFullStepPrev Γ j) e 1#32 (fun ch =>
            cCall (lkTcFullStepPrev Γ j) "lean__tc_infer_type_core" t3b tExpE
              (nvFullRt, nvFullTc, ch, io, ()) afterT) m4
        else if tag = 11#32 then
          cCall (lkTcFullStepPrev Γ j) "lean__tc_infer_proj" t3b tExpE
            (nvFullRt, nvFullTc, e, io, ()) afterT m4
        else if tag = 1#32 then
          cCall (lkTcFullStepPrev Γ j) "lean__tc_infer_fvar" t3 tExpE
            (nvFullRt, nvFullTc, e, ()) afterT m4
        else if tag = 2#32 ∨ tag = 0#32 then
          mTcFail (lkTcFullStepPrev Γ j) nvFullTc 13#32 e 0#64 0#64 onErrR m4
        else if tag = 3#32 then
          cGet (lkTcFullStepPrev Γ j) e 0#32 (fun u m5 =>
            let mkSort (m6 : Mem 64) : Prop :=
              cInc (lkTcFullStepPrev Γ j) u (
              cCall1 (lkTcFullStepPrev Γ j) "lk_level_mk_succ" t2 i64 (nvFullRt, u, ()) (fun su =>
                mAdoptExpr (lkTcFullStepPrev Γ j) nvFullTc su onErrR (fun suOk =>
                  cCall1 (lkTcFullStepPrev Γ j) "lk_expr_mk_sort" t2 i64 (nvFullRt, suOk, ())
                    (fun tRaw => mAdoptExpr (lkTcFullStepPrev Γ j) nvFullTc tRaw
                      (fun ec => cDec (lkTcFullStepPrev Γ j) nvFullRt 1#64 (onErrR ec))
                      (fun tOk => cDec (lkTcFullStepPrev Γ j) nvFullRt 1#64
                        (cDec (lkTcFullStepPrev Γ j) nvFullRt 1#64 (afterR tOk))))))) m6
            if io = false then
              cCall1 (lkTcFullStepPrev Γ j) "lk_tc_check_level" t2 i32 (nvFullTc, u, ())
                (fun ok m6 =>
                  if ok = 0#32 then mTcErrCode (lkTcFullStepPrev Γ j) nvFullTc 13#32 onErrR m6
                  else mkSort m6) m5
            else mkSort m5) m4
        else if tag = 4#32 then
          cCall (lkTcFullStepPrev Γ j) "lean__tc_infer_constant" t3b tExpE
            (nvFullRt, nvFullTc, e, io, ()) afterT m4
        else if tag = 6#32 then
          cCall (lkTcFullStepPrev Γ j) "lean__tc_infer_lambda" t3b tExpE
            (nvFullRt, nvFullTc, e, io, ()) afterT m4
        else if tag = 7#32 then
          cCall (lkTcFullStepPrev Γ j) "lean__tc_infer_pi" t3b tExpE
            (nvFullRt, nvFullTc, e, io, ()) afterT m4
        else if tag = 5#32 then
          cCall (lkTcFullStepPrev Γ j) "lean__tc_infer_app" t3b tExpE
            (nvFullRt, nvFullTc, e, io, ()) afterT m4
        else if tag = 8#32 then
          cCall (lkTcFullStepPrev Γ j) "lean__tc_infer_let" t3b tExpE
            (nvFullRt, nvFullTc, e, io, ()) afterT m4
        else mTcFail (lkTcFullStepPrev Γ j) nvFullTc 13#32 e 0#64 0#64 onErrR m4) m1) :
    cCall (lkTcFullStepPrev Γ k) "lean__tc_infer_type_core" t3b tExpE
      (nvFullRt, nvFullTc, e, io, ()) cont m := by
  refine call_core (j := j) hj (fn := lean__tc_infer_type_core) (by fnmem lkTcCoreRecFns)
    (leanTcInferTypeCoreSpec _) rfl ?_
  dsimp only [leanTcInferTypeCoreSpec]
  apply ext_step (by exmem) (0#32, ()) (hhlb _); dsimp only
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  dsimp only [scopedRecDepthEnter, mRd32]
  refine ⟨0#32, _, by unfold nvFullMemInv at hm; fperm hm, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  refine ⟨rd, 100#64, fl, _, by unfold nvFullMemInv at hm; fperm hm, ?_⟩
  rw [ite_eq_right hrd, ite_eq_right hfl]; intro m1 hm1
  apply ext_step (by exmem) () (hsync _ _); dsimp only [mTcStPool, mRd64]
  refine ⟨nvFullSt, _, by fperm hm1, nvFullPool, _, by fperm hm1, ?_⟩
  dsimp only [leanTcInferCoreCache]
  apply ext_step (by exmem) (0#64, ()) (hfind _ _ _); dsimp only
  rw [ite_eq_right (by decide : (0#64 : BitVec 64) ≠ 2#64),
    ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  exact hTag m1 (by unfold nvFullMemInv; fperm hm1)

public section

/-- **Concrete Non-Vacuity Witness 2 (`nv_full_infer_lambda_cyclic`, `lkTcFullRecMod_sound_rec`):**
Directly instantiates `lkTcFullRecMod_sound_rec` on explicit 168-byte concrete image
`(nvFullMemBytes 0 0 0 5 0 0).At nvFullTc` (zero abstract `Mem 64` hypotheses!), executing the
cross-module **cyclic** chain: `lk_tc_infer` (`Core`) -> `lean__tc_infer` (`Core`) ->
`lean__tc_infer_type_core` (`Core`, `rec_depth: 0 -> 1`, `fuel: 5 -> 4`, `tag = 6#32`) ->
`lean__tc_infer_lambda` (`InferRem`, 2-iteration binder loop writing `nvFullBuf[0] := nvFullFv0`,
`nvFullBuf[1] := nvFullFv1`) -> **recursive back-edge to `lean__tc_infer_type_core`** (`Core`,
`rec_depth: 1 -> 2 -> 1`, `fuel: 4 -> 3`, `tag = 3#32` `Sort`) -> `lk_lctx_mk_pi` -> restores
`rec_depth: 1 -> 0` and `lctx`, returning concrete `nvFullResPi`! -/
theorem nv_full_infer_lambda_cyclic (X : XPost) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv nvFullInfΓ) nvFullInfΓ)
      lk_tc_infer.body (nvFullTc, nvFullLam2, ())
      ((nvFullMemBytes 0#32 0#64 0#64 5#64 0#64 0#64).At nvFullTc)
      (fun (r, ()) m' =>
        r = nvFullResPi ∧ nvFullMemInv 0#32 0#64 0#64 3#64 nvFullFv0 nvFullFv1 m') X := by
  have hm0 := nv_full_mem_inv 0#32 0#64 0#64 5#64 0#64 0#64
  generalize ((nvFullMemBytes 0#32 0#64 0#64 5#64 0#64 0#64).At nvFullTc) = m0 at hm0 ⊢
  have hMemInf : lk_tc_infer ∈ lkTcCoreRecFns := by fnmem lkTcCoreRecFns
  refine lkTcFullRecMod_sound_rec nvFullInfΓ lk_tc_infer (lkTcFullRecMod_mem_core hMemInf) _ m0 _ X
    (top_core (k := 4) hMemInf (lkTcInferSpec _) rfl ?_)
  dsimp only [lkTcInferSpec, cWrapExpE, mTcRt, mRd64]
  refine ⟨nvFullSt, _, by unfold nvFullMemInv at hm0; fperm hm0,
    nvFullRt, _, by unfold nvFullMemInv at hm0; fperm hm0, ?_⟩
  refine call_core (j := 3) (by decide) (fn := lean__tc_infer) (by fnmem lkTcCoreRecFns)
    (leanTcInferSpec _) rfl ?_
  dsimp only [leanTcInferSpec]
  refine nv_infer_core_enter (j := 2) (by decide) (by decide) (by decide) hm0
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun m1 hm1 => ?_
  ex32 6#32
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl]
  refine call_inferRem (j := 1) (by decide) (fn := lean__tc_infer_lambda)
    (by fnmem lkTcInferRemFns) (leanTcInferLambdaSpec _) rfl ?_
  dsimp only [leanTcInferLambdaSpec, inferLctxSave, mRd64]
  refine ⟨nvFullSt, _, by unfold nvFullMemInv at hm1; fperm hm1,
    1#64, _, by unfold nvFullMemInv at hm1; fperm hm1,
    0#64, _, by unfold nvFullMemInv at hm1; fperm hm1, ?_⟩
  exu; refine ⟨3, ?_⟩; dsimp only [leanTcInferLambdaLoop]
  -- Iteration 1 (`nvFullLam2`, cap `0 -> 2`, writes `nvFullFv0` at `nvFullBuf + 0`)
  ex32 6#32; rw [ite_eq_left rfl]; ex64 nvFullDom; ex64 nvFullDom; dsimp only [mAdoptExpr]
  rw [ite_eq_right (by decide : nvFullDom ≠ 0#64), ite_eq_right (by decide : (true : Bool) ≠ false)]
  ex64 1#64; ex32 0#32; ex64 nvFullFv0; dsimp only [mAdoptExpr]
  rw [ite_eq_right (by decide : nvFullFv0 ≠ 0#64)]
  dsimp only [inferObjVecPush]; rw [ite_eq_left rfl, ite_eq_right (by decide)]
  ex64 2#64; rw [ite_eq_right (by decide : (2#64 : BitVec 64) ≠ 0#64)]
  ex64 nvFullBuf; rw [ite_eq_right (by decide : nvFullBuf ≠ 0#64)]
  rw [show nvFullBuf + 0#64 * 8#64 = nvFullBuf by decide]
  refine ⟨0#64, _, by unfold nvFullMemInv at hm1; fperm hm1, fun m2 hm2 => ?_⟩
  exd; ex64 nvFullLam1; exd
  -- Iteration 2 (`nvFullLam1`, sz `1 ≠ 2`, writes `nvFullFv1` at `nvFullBuf + 8`)
  ex32 6#32; rw [ite_eq_left rfl]; ex64 nvFullDom; ex64 nvFullDom; dsimp only [mAdoptExpr]
  rw [ite_eq_right (by decide : nvFullDom ≠ 0#64), ite_eq_right (by decide : (true : Bool) ≠ false)]
  ex64 3#64; ex32 0#32; ex64 nvFullFv1; dsimp only [mAdoptExpr]
  rw [ite_eq_right (by decide : nvFullFv1 ≠ 0#64)]
  dsimp only [inferObjVecPush]; rw [ite_eq_right (by decide : (0#64 + 1#64 : BitVec 64) ≠ 2#64)]
  rw [show nvFullBuf + (0#64 + 1#64) * 8#64 = nvFullBuf + 8#64 by decide]
  refine ⟨0#64, _, by fperm hm2, fun m3 hm3 => ?_⟩; exd; ex64 nvFullBody; exd
  -- Loop exit (`nvFullBody`, `tag = 3#32`): recursive back-edge to `lean__tc_infer_type_core`!
  ex32 3#32; rw [ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 6#32)]
  ex64 nvFullBody; dsimp only [mAdoptExpr]; rw [ite_eq_right (by decide : nvFullBody ≠ 0#64)]
  refine nv_infer_core_enter (j := 0) (rd := 1#64) (fl := 4#64) (by decide) (by decide) (by decide)
    (by unfold nvFullMemInv; fperm hm3) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    fun m4 hm4 => ?_
  ex32 3#32
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  ex64 nvFullLvlU; rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
  exu; ex64 nvFullLvlSu; dsimp only [mAdoptExpr]; rw [ite_eq_right (by decide : nvFullLvlSu ≠ 0#64)]
  ex64 nvFullSortTy; dsimp only [mAdoptExpr]; rw [ite_eq_right (by decide : nvFullSortTy ≠ 0#64)]
  exd; exd; ex32 0#32; rw [ite_eq_right (by decide : (0#32 : BitVec 32) ≠ 2#32)]
  dsimp only [scopedRecDepthExit, mUpd64]
  refine ⟨2#64, _, by unfold nvFullMemInv at hm4; fperm hm4, fun m5 hm5 => ?_⟩
  rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
  ex64 nvFullSortTy; dsimp only [mAdoptExpr]; rw [ite_eq_right (by decide : nvFullSortTy ≠ 0#64)]
  dsimp only [inferLctxMkPi]; ex64 nvFullResPi; rw [ite_eq_right (by decide : nvFullResPi ≠ 0#64)]
  exd; exd; exd; exu; dsimp only [inferLctxRestore]
  refine ⟨1#64, 0#64, _, by fperm hm5, fun m6 hm6 => ?_⟩; exd
  rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
  exd; ex32 0#32; rw [ite_eq_right (by decide : (0#32 : BitVec 32) ≠ 2#32)]
  refine ⟨1#64, _, by fperm hm6, fun m7 hm7 => ?_⟩
  rw [ite_eq_right (by decide : (true : Bool) ≠ false)]; exd
  exact ⟨rfl, by unfold nvFullMemInv; fperm hm7⟩

/-! ## 5. Witness 3 (`nv_full_check_app_defeq_cyclic`): `Check -> App -> EnsurePi -> DefEq` -/

@[expose] def nvFullChkTag (e : BitVec 64) : BitVec 32 :=
  if e = nvFullAppE then 5#32
  else if e = nvFullAppFn ∨ e = nvFullAppArg then 1#32
  else if e = nvFullPiTy then 7#32
  else 3#32

@[expose] def nvFullChkGet (e : BitVec 64) (i : BitVec 32) : BitVec 64 :=
  if e = nvFullAppE ∧ i = 0#32 then nvFullAppFn
  else if e = nvFullAppE ∧ i = 1#32 then nvFullAppArg
  else if e = nvFullDeclFn ∧ i = 3#32 then nvFullPiTy
  else if e = nvFullDeclA ∧ i = 3#32 then nvFullArgTy
  else if e = nvFullPiTy ∧ i = 1#32 then nvFullDom
  else nvFullPiBody

/-- Concrete lower-layer external environment for Witness 3 (`lk_tc_check` -> `lean__tc_check` ->
`lean__tc_infer_type_core` -> `lean__tc_infer_app` -> `lean__tc_infer_fvar` + `lk_tc_ensure_pi_core`
+ `lk_tc_is_def_eq` -> `lean__tc_is_def_eq_core` -> `lean__tc_quick_is_def_eq`). -/
@[expose] def nvFullChkΓ : Env := fun f as bs xs m Q _ =>
  match f, as, bs with
  | "lk_inc", [.bits 64], [] => Q () m
  | "lk_dec", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_sync_env", [.bits 64], [] => Q () m
  | "lk_expr_has_loose_bvars", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_expr_map_find", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_expr_map_insert", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (0#32, ()) m
  | "lk_obj_tag", [.bits 64], [.bits 32] => Q (nvFullChkTag xs.1, ()) m
  | "lk_ctor_get", [.bits 64, .bits 32], [.bits 64] => Q (nvFullChkGet xs.1 xs.2.1, ()) m
  | "lk_lctx_find_decl_fvar", [.bits 64, .bits 64], [.bits 64] =>
      Q (if xs.2.1 = nvFullAppFn then nvFullDeclFn else nvFullDeclA, ()) m
  | "lk_tc_is_eager_reduce", [.bits 64], [.bits 32] =>
      Q (if xs.1 = nvFullAppArg then 1#32 else 0#32, ()) m
  | "lk_expr_eqv", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (if xs.2.2.1 = nvFullArgTy ∧ xs.2.2.2.1 = nvFullDom then 1#32 else 0#32, ()) m
  | "lk_expr_pset_insert", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (0#32, ()) m
  | "lk_expr_instantiate1", [.bits 64, .bits 64, .bits 64], [.bits 64] => Q (nvFullResApp, ()) m
  | _, _, _ => False

end

/-- Reusable `k = 2` cyclic `lean__tc_infer_type_core` -> `lean__tc_infer_fvar` helper for Witness 3
(invoked for both `nvFullAppFn` and `nvFullAppArg` inside `lean__tc_infer_app`). -/
private theorem nv_chk_fvar_step {k : Nat} (hk : 2 ≤ k) {e ty : BitVec 64}
    {er : BitVec 32} {lp fl : BitVec 64} {m : Mem 64} {cont : Post tExpE}
    (he : e = nvFullAppFn ∨ e = nvFullAppArg)
    (hty : ty = (if e = nvFullAppFn then nvFullPiTy else nvFullArgTy))
    (hfl : fl ≠ 0#64) (hm : nvFullMemInv er lp 1#64 fl 0#64 0#64 m)
    (hCont : ∀ m', nvFullMemInv er lp 1#64 (fl - 1#64) 0#64 0#64 m' →
      cont (true, ty, 0#32, ()) m') :
    cCall (lkTcFullStepPrev nvFullChkΓ k) "lean__tc_infer_type_core" t3b tExpE
      (nvFullRt, nvFullTc, e, false, ()) cont m := by
  refine nv_infer_core_enter (j := 1) hk (by decide) hfl hm
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun m1 hm1 => ?_
  have htag : nvFullChkTag e = 1#32 := by rcases he with rfl | rfl <;> decide
  apply ext_step_eq (by exmem) (r1 := (nvFullChkTag e, ())) (r2 := (1#32, ())) rfl
    (congrArg (·, ()) htag)
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  refine call_core (j := 0) (by decide) (fn := lean__tc_infer_fvar) (by fnmem lkTcCoreRecFns)
    (leanTcInferFvarSpec _) rfl ?_
  dsimp only [leanTcInferFvarSpec]
  let d := if e = nvFullAppFn then nvFullDeclFn else nvFullDeclA
  apply ext_step (by exmem) (d, ()) rfl; dsimp only
  have hdeclNe : d ≠ 0#64 := by dsimp only [d]; rcases he with rfl | rfl <;> decide
  rw [ite_eq_right hdeclNe]
  have hget : nvFullChkGet d 3#32 = ty := by
    subst hty; dsimp only [d]; rcases he with rfl | rfl <;> decide
  apply ext_step_eq (by exmem) (r1 := (nvFullChkGet d 3#32, ())) (r2 := (ty, ())) rfl
    (congrArg (·, ()) hget)
  dsimp only; exu; rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
  exd; ex32 0#32; rw [ite_eq_right (by decide : (0#32 : BitVec 32) ≠ 2#32)]
  dsimp only [scopedRecDepthExit, mUpd64]
  refine ⟨2#64, _, by unfold nvFullMemInv at hm1; fperm hm1,
    fun m2 hm2 => hCont m2 (by unfold nvFullMemInv; fperm hm2)⟩

public section

/-- **Concrete Non-Vacuity Witness 3 (`nv_full_check_app_defeq_cyclic`,
`lkTcFullRecMod_sound_rec`):**
Directly instantiates `lkTcFullRecMod_sound_rec` on explicit 168-byte concrete image
`(nvFullMemBytes 0 nvFullLpOld 0 5 0 0).At nvFullTc` (zero abstract `Mem 64` hypotheses!),
executing the 12-function cross-module cyclic chain across `Core`, `InferRem`, `DefEqExt`,
and `Core2`: `lk_tc_check` (`lparams: nvFullLpOld -> nvFullLpNew -> nvFullLpOld`) ->
`lean__tc_check` -> `lean__tc_infer_type_core(..., false)` -> `lean__tc_infer_app(..., false)`
(`ScopedEagerReduce: 0 -> 1 -> 0`) -> `lean__tc_infer_type_core` -> `lean__tc_infer_fvar` (`fn` &
`arg`) + `lk_tc_ensure_pi_core` -> `lean__tc_ensure_pi_core` + `lk_tc_is_def_eq` ->
`lean__tc_is_def_eq` -> `lean__tc_is_def_eq_core` (`DefEqExt`) -> `lean__tc_quick_is_def_eq`
(`Core2`, `1#32`) -> `lk_expr_instantiate1` -> `nvFullResApp` (`rec_depth: 0`, `fuel: 5 -> 1`)! -/
theorem nv_full_check_app_defeq_cyclic (X : XPost) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv nvFullChkΓ) nvFullChkΓ)
      lk_tc_check.body (nvFullTc, nvFullAppE, nvFullLpNew, ())
      ((nvFullMemBytes 0#32 nvFullLpOld 0#64 5#64 0#64 0#64).At nvFullTc)
      (fun (r, ()) m' =>
        r = nvFullResApp ∧ nvFullMemInv 0#32 nvFullLpOld 0#64 1#64 0#64 0#64 m') X := by
  have hm0 := nv_full_mem_inv 0#32 nvFullLpOld 0#64 5#64 0#64 0#64
  generalize ((nvFullMemBytes 0#32 nvFullLpOld 0#64 5#64 0#64 0#64).At nvFullTc) = m0 at hm0 ⊢
  have hMemChk : lk_tc_check ∈ lkTcCoreRecFns := by fnmem lkTcCoreRecFns
  refine lkTcFullRecMod_sound_rec nvFullChkΓ lk_tc_check (lkTcFullRecMod_mem_core hMemChk) _ m0 _ X
    (top_core (k := 7) hMemChk (lkTcCheckSpec _) rfl ?_)
  dsimp only [lkTcCheckSpec, cWrapExpE, mTcRt, mRd64]
  refine ⟨nvFullSt, _, by unfold nvFullMemInv at hm0; fperm hm0,
    nvFullRt, _, by unfold nvFullMemInv at hm0; fperm hm0, ?_⟩
  refine call_core (j := 6) (by decide) (fn := lean__tc_check) (by fnmem lkTcCoreRecFns)
    (leanTcCheckSpec _) rfl ?_
  dsimp only [leanTcCheckSpec, mUpd64]
  refine ⟨nvFullLpOld, _, by unfold nvFullMemInv at hm0; fperm hm0, fun m1 hm1 => ?_⟩
  refine nv_infer_core_enter (j := 5) (rd := 0#64) (fl := 5#64) (by decide) (by decide) (by decide)
    (by unfold nvFullMemInv; fperm hm1) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    fun m2 hm2 => ?_
  ex32 5#32
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  -- `lean__tc_infer_app(..., false)` (`k = 5`, `InferRem`)
  refine call_inferRem (j := 4) (by decide) (fn := lean__tc_infer_app) (by fnmem lkTcInferRemFns)
    (leanTcInferAppSpec _) rfl ?_
  dsimp only [leanTcInferAppSpec]; rw [ite_eq_left rfl]; ex64 nvFullAppFn
  refine nv_chk_fvar_step (ty := nvFullPiTy) (by decide) (Or.inl rfl) (by decide) (by decide) hm2
    fun m3 hm3 => ?_
  rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
  -- `lk_tc_ensure_pi_core` (`k = 2`) -> `lean__tc_ensure_pi_core` (`k = 1`, `Core`)
  dsimp only [inferEnsurePiCall]
  refine call_core (j := 1) (by decide) (fn := lk_tc_ensure_pi_core) (by fnmem lkTcCoreRecFns)
    (lkTcEnsurePiCoreSpec _) rfl ?_
  dsimp only [lkTcEnsurePiCoreSpec, cWrapExpE, mTcRt, mRd64]
  refine ⟨nvFullSt, _, by unfold nvFullMemInv at hm3; fperm hm3,
    nvFullRt, _, by unfold nvFullMemInv at hm3; fperm hm3, ?_⟩
  refine call_core (j := 0) (by decide) (fn := lean__tc_ensure_pi_core) (by fnmem lkTcCoreRecFns)
    (leanTcEnsurePiCoreSpec _) rfl ?_
  dsimp only [leanTcEnsurePiCoreSpec]; ex32 7#32; rw [ite_eq_left rfl]; exu
  rw [ite_eq_right (by decide : (true : Bool) ≠ false)]; exd
  dsimp only [mAdoptTcRes, mRd32]
  refine ⟨0#32, _, by unfold nvFullMemInv at hm3; fperm hm3, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
    ite_eq_right (by decide : nvFullPiTy ≠ 0#64)]
  -- Infer `arg` via `lean__tc_infer_type_core` (`k = 2`) -> `lean__tc_infer_fvar` (`k = 1`)
  ex64 nvFullAppArg
  refine nv_chk_fvar_step (ty := nvFullArgTy) (by decide) (Or.inr rfl) (by decide) (by decide) hm3
    fun m4 hm4 => ?_
  rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
  -- `ScopedEagerReduce`: `tc->eager_reduce: 0#32 -> 1#32`
  ex64 nvFullDom; ex32 1#32; rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  dsimp only [inferUpd32]
  refine ⟨0#32, _, by unfold nvFullMemInv at hm4; fperm hm4, fun m5 hm5 => ?_⟩
  -- `lk_tc_is_def_eq` -> `lean__tc_is_def_eq` -> `lean__tc_is_def_eq_core` -> `quick_is_def_eq`!
  dsimp only [inferIsDefEqCall]
  refine call_core (j := 3) (by decide) (fn := lk_tc_is_def_eq) (by fnmem lkTcCoreRecFns)
    (lkTcIsDefEqSpec _) rfl ?_
  dsimp only [lkTcIsDefEqSpec, cWrapExpB, mTcRt, mRd64]
  refine ⟨nvFullSt, _, by fperm hm5, nvFullRt, _, by fperm hm5, ?_⟩
  refine call_core (j := 2) (by decide) (fn := lean__tc_is_def_eq) (by fnmem lkTcCoreRecFns)
    (leanTcIsDefEqSpec _) rfl ?_
  dsimp only [leanTcIsDefEqSpec]
  refine call_defEqExt (j := 1) (by decide) (fn := lean__tc_is_def_eq_core)
    (by fnmem lkTcDefEqExtFns) (leanTcIsDefEqCoreSpec _) rfl ?_
  dsimp only [leanTcIsDefEqCoreSpec, scopedRecDepthEnter, mRd32]
  refine ⟨0#32, _, by fperm hm5, ?_⟩; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  refine ⟨1#64, 100#64, 2#64, _, by fperm hm5, ?_⟩
  rw [ite_eq_right (by decide : (1#64 : BitVec 64).ult 100#64 ≠ false),
    ite_eq_right (by decide : (2#64 : BitVec 64) ≠ 0#64)]
  intro m6 hm6; exu
  refine call_core (j := 0) (by decide) (fn := lean__tc_quick_is_def_eq)
    (by fnmem lkTcCoreRecFns) (leanTcQuickIsDefEqSpec _) rfl ?_
  dsimp only [leanTcQuickIsDefEqSpec, mTcStPool, mRd64]
  rw [ite_eq_right (by decide : nvFullArgTy ≠ nvFullDom)]
  refine ⟨nvFullSt, _, by fperm hm6, nvFullPool, _, by fperm hm6, ?_⟩
  ex32 1#32
  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 2#32),
    ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32),
    ite_eq_right (by decide : (true : Bool) ≠ false),
    ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 2#32)]
  dsimp only [scopedRecDepthExit, mUpd64]
  refine ⟨2#64, _, by fperm hm6, fun m7 hm7 => ?_⟩
  rw [ite_eq_right (by decide : (true : Bool) ≠ false),
    ite_eq_left (by decide : decide ((1#32 : BitVec 32) = 1#32) = true)]
  refine ⟨nvFullSt, _, by fperm hm7, nvFullPool, _, by fperm hm7, ?_⟩
  ex32 0#32; rw [ite_eq_right (by decide : (0#32 : BitVec 32) ≠ 2#32)]
  -- Back in `lean__tc_infer_app`: restores `eager_reduce: 1 -> 0`, instantiates body!
  rw [ite_eq_right (by decide : (true : Bool) ≠ false), ite_eq_left rfl,
    ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 2#32)]
  dsimp only [inferWr32]; refine ⟨1#32, _, by fperm hm7, fun m8 hm8 => ?_⟩
  rw [ite_eq_right (by decide : decide ((1#32 : BitVec 32) = 1#32) ≠ false)]
  ex64 nvFullPiBody; ex64 nvFullResApp; dsimp only [mAdoptExpr]
  rw [ite_eq_right (by decide : nvFullResApp ≠ 0#64)]
  exd; exd; exd
  -- Back in outer `lean__tc_infer_type_core` -> `lean__tc_check` (`lparams`) -> `lk_tc_check`
  rw [ite_eq_right (by decide : (true : Bool) ≠ false)]
  exd; ex32 0#32; rw [ite_eq_right (by decide : (0#32 : BitVec 32) ≠ 2#32)]
  refine ⟨1#64, _, by fperm hm8, fun m9 hm9 => ?_⟩
  dsimp only [mWr64]; refine ⟨nvFullLpNew, _, by fperm hm9, fun m10 hm10 => ?_⟩
  rw [ite_eq_right (by decide : (true : Bool) ≠ false)]; exd
  exact ⟨rfl, by unfold nvFullMemInv; fperm hm10⟩

end

/-! ## 6. Concrete Part 2 Non-Vacuity Witness (`envEq`, ZERO Hypotheses, `<= std3`) -/

public section

/-- Concrete empty `LkEnv` (`constants = []`, `quotInit = false`, `trustLevel = 0`) for Part 2. -/
@[expose] def nvP2LkEnv : LkEnv := {}

/-- Concrete non-zero heap addresses for Part 2's `envEq` witness (`Sort 0`, `Level.zero`,
`Level.succ .zero`, `NatLit 0`, `Name.anonymous`, `Nat 0`). -/
@[expose] def nvP2Sort0 : BitVec 64 := 0x6000#64
@[expose] def nvP2Lvl0  : BitVec 64 := 0x6010#64
@[expose] def nvP2Lvl1  : BitVec 64 := 0x6020#64
@[expose] def nvP2Lit0  : BitVec 64 := 0x6030#64
@[expose] def nvP2Nm0   : BitVec 64 := 0x6040#64
@[expose] def nvP2Nat0  : BitVec 64 := 0x6050#64

/-- Concrete `TcDen` genuinely inhabiting ALL `6` pointer-to-AST representation predicates
(`expr`, `level`, `lit`, `lps`, `name`, `nat`) on concrete addresses. -/
@[expose] def nvP2Den : TcDen where
  expr p eE := p = nvP2Sort0 ∧ eE = .sort .zero
  level p uE := (p = nvP2Lvl0 ∧ uE = .zero) ∨ (p = nvP2Lvl1 ∧ uE = .succ .zero)
  lit p l := p = nvP2Lit0 ∧ l = .natVal 0
  lps p xs := (p = nvFullLpOld ∧ xs = []) ∨ (p = nvFullLpNew ∧ xs = [])
  name p nm := p = nvP2Nm0 ∧ nm = .anonymous
  nat p n := p = nvP2Nat0 ∧ n = 0

/-- Padding around `tc + 104#64` (`hooks = 0#64`) inside `nvFullMemBytes`. -/
@[expose] def nvP2Pad : Mem 64 → Prop :=
  bytes (nvFullTc + 24#64) (List.replicate 12 0) ⋆
  bytes (nvFullTc + 76#64) (List.replicate 28 0) ⋆
  bytes (nvFullTc + 112#64) (List.replicate 16 0)

/-- Concrete 168-byte `TypeChecker` + `TcState` heap layout exposing `tc + 104#64` (`hooks = 0`). -/
@[expose] def nvP2MemInv (er : BitVec 32) (lp rd fl : BitVec 64) (m : Mem 64) : Prop :=
  (cell64 nvFullTc nvFullSt ⋆ cell64 (nvFullTc + 8#64) 1#64 ⋆
   cell64 (nvFullTc + 16#64) 0#64 ⋆ cell (t := i32) (nvFullTc + 36#64) er ⋆
   cell64 (nvFullTc + 40#64) lp ⋆ cell64 (nvFullTc + 48#64) rd ⋆
   cell64 (nvFullTc + 56#64) 100#64 ⋆ cell64 (nvFullTc + 64#64) fl ⋆
   cell (t := i32) (nvFullTc + 72#64) 0#32 ⋆ cell64 (nvFullTc + 104#64) 0#64 ⋆
   cell64 nvFullSt nvFullRt ⋆ cell64 (nvFullSt + 8#64) nvFullPool ⋆
   cell64 (nvFullSt + 16#64) nvFullEnv ⋆
   cell64 nvFullBuf 0#64 ⋆ cell64 (nvFullBuf + 8#64) 0#64 ⋆ nvP2Pad) m

/-- Concrete Part 2 state invariant `inv : VLCtx → List LkName → Nat → Mem 64 → Prop` tracking
`Δ = .empty`, `lps = []`, valid `lp ∈ {nvFullLpOld, nvFullLpNew}`, and `fl.toNat ≤ k`. -/
@[expose] def nvP2Inv (Δ : VLCtx) (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  Δ = .empty ∧ lps = [] ∧
  ∃ er lp rd fl, (lp = nvFullLpOld ∨ lp = nvFullLpNew) ∧ fl.toNat ≤ k ∧
    nvP2MemInv er lp rd fl m

/-- Concrete lower-layer external environment for Part 2 non-vacuity on `envEq`:
- **Disjoint caches**: `lk_expr_map_find` returns genuine WHNF cache hit `nvP2Sort0` on
  `nvFullSt + 88#64` / `nvFullSt + 112#64`, while returning cache miss `0#64` on Infer caches
  `nvFullSt + 40#64` / `nvFullSt + 64#64`; `lk_expr_pset_contains` returns positive hit `1#32` on
  `nvFullSt + 160#64` for `(nvP2Sort0, nvP2Sort0)` and `0#32` elsewhere!
- **Linked representation externs**: `lk_obj_tag` (`3#32`), `lk_ctor_get`
  (`nvP2Sort0.0 = nvP2Lvl0`), `lk_level_normalizes_to_zero`, `lk_level_is_equivalent`,
  `lk_tc_check_level`, `lk_level_mk_succ` (`nvP2Lvl0 ↦ nvP2Lvl1`), `lk_expr_mk_sort`
  (`nvP2Lvl0 ↦ nvP2Sort0`), `lk_lit_eq` (`nvP2Lit0`), `lk_tc_to_proj_idx` (`nvP2Nat0 ↦ 0#64`). -/
@[expose] def nvP2Γ : Env := fun f as bs xs m Q _ =>
  match f, as, bs with
  | "lk_inc", [.bits 64], [] => Q () m
  | "lk_dec", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_set_err", [.bits 64, .bits 32, .bits 64, .bits 64, .bits 64], [] => Q () m
  | "lk_tc_sync_env", [.bits 64], [] => Q () m
  | "lk_expr_has_loose_bvars", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_expr_has_fvar", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_expr_map_insert", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (0#32, ()) m
  | "lk_expr_pset_insert", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (0#32, ()) m
  | "lk_lctx_is_let_fvar", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_is_eager_reduce", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_env_is_quot_init", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_to_proj_idx", [.bits 64], [.bits 64] =>
      Q (if xs.1 = nvP2Nat0 then 0#64 else 0xFFFFFFFFFFFFFFFF#64, ()) m
  | "lk_nat_size_in_bytes", [.bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_tc_check_nat_size", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_is_str_oflist_app", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_expr_get_app_fn", [.bits 64], [.bits 64] => Q (xs.1, ()) m
  | "lk_expr_get_app_num_args", [.bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_tc_u64_vec_free", [.bits 64, .bits 64], [] => Q () m
  | "lk_tc_is_delta", [.bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_induct_val_has_eta", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_obj_tag", [.bits 64], [.bits 32] => Q (3#32, ()) m
  | "lk_ctor_get", [.bits 64, .bits 32], [.bits 64] =>
      Q (if xs.1 = nvP2Sort0 ∧ xs.2.1 = 0#32 then nvP2Lvl0 else 0#64, ()) m
  | "lk_level_normalizes_to_zero", [.bits 64, .bits 64], [.bits 32] =>
      Q (if xs.2.1 = nvP2Lvl0 then 1#32 else 0#32, ()) m
  | "lk_level_is_equivalent", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (if xs.2.2.1 = xs.2.2.2.1 then 1#32 else 0#32, ()) m
  | "lk_tc_check_level", [.bits 64, .bits 64], [.bits 32] => Q (1#32, ()) m
  | "lk_level_mk_succ", [.bits 64, .bits 64], [.bits 64] =>
      Q (if xs.2.1 = nvP2Lvl0 then nvP2Lvl1 else 0#64, ()) m
  | "lk_expr_mk_sort", [.bits 64, .bits 64], [.bits 64] =>
      Q (if xs.2.1 = nvP2Lvl0 then nvP2Sort0 else 0#64, ()) m
  | "lk_expr_eqv", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (if xs.2.2.1 = nvP2Sort0 ∧ xs.2.2.2.1 = nvP2Sort0 then 1#32 else 0#32, ()) m
  | "lk_lit_eq", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (if xs.2.1 = nvP2Lit0 ∧ xs.2.2.1 = nvP2Lit0 then 1#32 else 0#32, ()) m
  | "lk_lit_type", [.bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_lctx_find_decl_fvar", [.bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_lctx_whnf_fvar", [.bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_expr_map_find", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      Q (if (xs.2.2.1 = nvFullSt + 88#64 ∨ xs.2.2.1 = nvFullSt + 112#64) ∧
            xs.2.2.2.1 = nvP2Sort0
         then nvP2Sort0 else 0#64, ()) m
  | "lk_expr_pset_contains", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (if xs.2.2.1 = nvFullSt + 160#64 ∧ xs.2.2.2.1 = nvP2Sort0 ∧
            xs.2.2.2.2.1 = nvP2Sort0
         then 1#32 else 0#32, ()) m
  | "lk_tc_unfold_definition", [.bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_tc_accel_dispatch", [.bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_tc_is_bool_true", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_is_nat_zero", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_is_nat_succ", [.bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_str_lit_to_ctor", [.bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_expr_instantiate1", [.bits 64, .bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | _, _, _ => False

end

private theorem nvP2_mem_bytes (er : BitVec 32) (lp rd fl : BitVec 64) :
    nvP2MemInv er lp rd fl ((nvFullMemBytes er lp rd fl 0#64 0#64).At nvFullTc) := by
  have h52 : List.replicate 52 (0 : UInt8) =
      List.replicate 28 0 ++ (Int.toBytes 8 (0#64 : BitVec 64).toInt ++ List.replicate 16 0) := by
    decide
  have hm :=
    at_step (w1TripleBytes_len _ _ _) rfl (by lfit) (w1_at_triple nvFullTc nvFullSt 1#64 0#64) <|
    stepZ 12 (by decide : nvFullTc + 24#64 + 12#64 = nvFullTc + 36#64) (by lfit) <|
    step32 er (by decide : nvFullTc + 36#64 + 4#64 = nvFullTc + 40#64) (by lfit) <|
    at_step (w1QuadBytes_len _ _ _ _) (by decide : nvFullTc + 40#64 + 32#64 = nvFullTc + 72#64)
      (by lfit) (w1_at_quad (nvFullTc + 40#64) lp rd 100#64 fl) <|
    step32 0#32 (by decide : nvFullTc + 72#64 + 4#64 = nvFullTc + 76#64) (by lfit) <|
    stepZ 28 (by decide : nvFullTc + 76#64 + 28#64 = nvFullTc + 104#64) (by lfit) <|
    step64 0#64 (by decide : nvFullTc + 104#64 + 8#64 = nvFullTc + 112#64) (by lfit) <|
    stepZ 16 (by decide : nvFullTc + 112#64 + 16#64 = nvFullSt) (by lfit) <|
    at_step (w1TripleBytes_len _ _ _) (by decide : nvFullSt + 24#64 = nvFullBuf) (by lfit)
      (w1_at_triple nvFullSt nvFullRt nvFullPool nvFullEnv) <|
    step64 0#64 rfl (by lfit) (at_c64 _ 0#64)
  simp only [show nvFullTc + 40#64 + 8#64 = nvFullTc + 48#64 by decide,
    show nvFullTc + 40#64 + 16#64 = nvFullTc + 56#64 by decide,
    show nvFullTc + 40#64 + 24#64 = nvFullTc + 64#64 by decide] at hm
  unfold nvFullMemBytes; rw [h52]
  simp only [List.append_assoc] at hm ⊢
  unfold nvP2MemInv nvP2Pad; fperm hm

private theorem nvP2_st_eq {er : BitVec 32} {lp rd fl st : BitVec 64} {R1 : Mem 64 → Prop}
    {m : Mem 64} (hm : nvP2MemInv er lp rd fl m) (hst : (cell64 nvFullTc st ⋆ R1) m) :
    st = nvFullSt := by
  have h1 := loadVal_cell64 (a := nvFullTc) (v := nvFullSt)
    (R := cell64 (nvFullTc + 8#64) 1#64 ⋆ cell64 (nvFullTc + 16#64) 0#64 ⋆
      cell (t := i32) (nvFullTc + 36#64) er ⋆ cell64 (nvFullTc + 40#64) lp ⋆
      cell64 (nvFullTc + 48#64) rd ⋆ cell64 (nvFullTc + 56#64) 100#64 ⋆
      cell64 (nvFullTc + 64#64) fl ⋆ cell (t := i32) (nvFullTc + 72#64) 0#32 ⋆
      cell64 (nvFullTc + 104#64) 0#64 ⋆ cell64 nvFullSt nvFullRt ⋆
      cell64 (nvFullSt + 8#64) nvFullPool ⋆ cell64 (nvFullSt + 16#64) nvFullEnv ⋆
      cell64 nvFullBuf 0#64 ⋆ cell64 (nvFullBuf + 8#64) 0#64 ⋆ nvP2Pad)
    (by unfold nvP2MemInv at hm; fperm hm)
  have h2 := loadVal_cell64 hst
  rw [h1] at h2; exact (Option.some.inj h2).symm

private theorem nvP2_denV_sort0 {lps : List LkName} {Δ : VLCtx} {p : BitVec 64} {v : VExpr}
    (h : denVOf envEq nvP2LkEnv lps nvP2Den.expr Δ p v) :
    p = nvP2Sort0 ∧ v = .sort .zero := by
  rcases h with ⟨eE, ⟨rfl, rfl⟩, htr⟩
  cases htr with
  | sort hl => cases hl; exact ⟨rfl, rfl⟩

private theorem nvP2_bv_sub1_toNat {fl : BitVec 64} (hfl : fl ≠ 0#64) :
    (fl - 1#64).toNat = fl.toNat - 1 := by
  have hne : fl.toNat ≠ 0 := fun hz => hfl (BitVec.eq_of_toNat_eq hz)
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp only [BitVec.toNat_ofNat]; omega))]
  simp only [BitVec.toNat_ofNat]

private theorem p2_call {Γc : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {cont : Post bs} (h : Γc f as bs xs m cont (fun _ _ _ _ => False)) :
    cCall Γc f as bs xs cont m :=
  ⟨cont, h, fun _ _ hq => hq⟩

private theorem p2_ext {Γc : Env} (hext : ExtSub nvP2Γ Γc) {f : Sym} {as bs : List Ty}
    (hex : Extern.mk f as bs ∈ lkTcFullRecMod.externs) {xs : Tup Val as} {m : Mem 64}
    {cont : Post bs} {res : Tup Val bs}
    (heq : nvP2Γ f as bs xs m cont (fun _ _ _ _ => False) = cont res m)
    (h : cont res m) :
    cCall Γc f as bs xs cont m :=
  p2_call (hext (Extern.mk f as bs) hex xs m cont (fun _ _ _ _ => False) (heq.mpr h))

private theorem p2_ext0 {Γc : Env} (hext : ExtSub nvP2Γ Γc) {f : Sym} {as : List Ty}
    (hex : Extern.mk f as [] ∈ lkTcFullRecMod.externs) {xs : Tup Val as} {m : Mem 64}
    {cont : Post []}
    (heq : nvP2Γ f as [] xs m cont (fun _ _ _ _ => False) = cont () m)
    (h : cont () m) :
    cCall Γc f as [] xs cont m :=
  p2_ext hext (res := ()) hex heq h

private theorem p2_dec {Γc : Env} (hext : ExtSub nvP2Γ Γc) {rt e : BitVec 64} {m : Mem 64}
    {k : Mem 64 → Prop} (h : k m) :
    cDec Γc rt e k m :=
  p2_ext hext (res := (0#32, ())) (by exmem) rfl h

public section

/-- Concrete 168-byte initial memory satisfies `nvP2Inv .empty [] 5`. -/
theorem nvP2_mem_init :
    nvP2Inv .empty [] 5 ((nvFullMemBytes 0#32 nvFullLpOld 0#64 5#64 0#64 0#64).At nvFullTc) :=
  ⟨rfl, rfl, 0#32, nvFullLpOld, 0#64, 5#64, Or.inl rfl, by decide,
    nvP2_mem_bytes 0#32 nvFullLpOld 0#64 5#64⟩

/-- Constructive, zero-hypothesis inhabitant of `TcEnvMeta` on `Spec.Cert.envEq` (`nv_eq_wfStd3`).
-/
theorem nvP2_envMeta : TcEnvMeta envEq nvP2LkEnv nvP2Den.expr where
  closed := nv_eq_wf.closed
  defeq_cast := fun _ h1 h2 _ ht => by
    obtain ⟨_, rfl⟩ := nvP2_denV_sort0 h1
    obtain ⟨_, rfl⟩ := nvP2_denV_sort0 h2
    exact ht
  pi_inv := fun _ h _ => by
    obtain ⟨_, hc⟩ := nvP2_denV_sort0 h; cases hc
  tr_defeq := fun _ hd h1 h2 ht => by
    rcases hd with ⟨rfl, rfl⟩
    cases h1 with
    | sort hl1 =>
      cases h2 with
      | sort hl2 => cases hl1; cases hl2; exact ht

/-- Constructive, zero-hypothesis inhabitant of `TcLowerCicInv` on `envEq`, `nvP2Inv`, `nvP2Den`,
and `nvP2Γ` (with genuine disjoint WHNF/Infer/DefEq caches and genuine `den.{expr,level,lit,lps,
name,nat}`). -/
theorem nvP2_lowerCicInv :
    TcLowerCicInv envEq nvP2LkEnv nvFullTc nvP2Inv nvP2Den 0 nvP2Γ where
  inv_mono := fun hle ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hm⟩ =>
    ⟨hΔ, hl, er, lp, rd, fl, hlp, Nat.le_trans hfl hle, hm⟩
  inv_ctx_wf := fun _ _ _ _ ⟨hΔ, _, _⟩ => by subst hΔ; exact .nil
  inv_ptrs := fun _ _ _ _ ⟨_, _, er, lp, rd, fl, _, _, hm⟩ => by
    unfold nvP2MemInv at hm
    refine ⟨nvFullSt, _, by framecalc using hm,
      nvFullRt, _, by framecalc using hm,
      nvFullPool, _, by framecalc using hm,
      nvFullEnv, _, by framecalc using hm, trivial⟩
  inv_err := fun _ _ _ _ ⟨_, _, er, lp, rd, fl, _, _, hm⟩ => by
    unfold nvP2MemInv at hm; exact ⟨0#32, _, by framecalc using hm⟩
  inv_hooks := fun _ _ _ _ ⟨_, _, er, lp, rd, fl, _, _, hm⟩ => by
    unfold nvP2MemInv at hm; exact ⟨0#64, _, by framecalc using hm⟩
  inv_eager := fun _ _ _ _ ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hm⟩ => by
    unfold nvP2MemInv at hm
    refine ⟨er, _, by framecalc using hm, fun v m' hm' =>
      ⟨hΔ, hl, v, lp, rd, fl, hlp, hfl, by unfold nvP2MemInv; fperm hm'⟩⟩
  inv_lparams := fun _ _ lpsNew lp _ _ ⟨hΔ, hl, er, prevLp, rd, fl, hprev, hfl, hm⟩ hdlp => by
    have hlp : (lp = nvFullLpOld ∨ lp = nvFullLpNew) ∧ lpsNew = [] := by
      rcases hdlp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr rfl, rfl⟩
    unfold nvP2MemInv at hm
    refine ⟨prevLp, _, by framecalc using hm,
      fun m1 hm1 => ⟨hΔ, hlp.2, er, lp, rd, fl, hlp.1, hfl, by unfold nvP2MemInv; fperm hm1⟩,
      fun k' m2 ⟨hΔ2, _, er2, curLp, rd2, fl2, _, hfl2, hm2⟩ => by
        unfold nvP2MemInv at hm2
        exact ⟨curLp, _, by framecalc using hm2, fun m3 hm3 =>
          ⟨hΔ2, hl, er2, prevLp, rd2, fl2, hprev, hfl2, by unfold nvP2MemInv; fperm hm3⟩⟩⟩
  inv_fuel := fun _ _ _ _ ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hm⟩ => by
    unfold nvP2MemInv at hm
    refine ⟨fl, _, by framecalc using hm, hfl, fun hfl0 m' hm' =>
      ⟨hΔ, hl, er, lp, rd, fl - 1#64, hlp, by rw [nvP2_bv_sub1_toNat hfl0]; exact Nat.le_refl _,
        by unfold nvP2MemInv; fperm hm'⟩⟩
  inv_rec := fun _ _ _ _ ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hm⟩ => by
    unfold nvP2MemInv at hm
    refine ⟨rd, 100#64, fl, _, by framecalc using hm, hfl, fun _ hfl0 m1 hm1 =>
      ⟨hΔ, hl, er, lp, rd + 1#64, fl - 1#64, hlp,
        by rw [nvP2_bv_sub1_toNat hfl0]; exact Nat.le_refl _,
        by unfold nvP2MemInv; fperm hm1⟩⟩
  inv_rec_exit := fun _ _ _ _ ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hm⟩ => by
    unfold nvP2MemInv at hm
    refine ⟨rd, _, by framecalc using hm, fun m' hm' =>
      ⟨hΔ, hl, er, lp, rd - 1#64, fl, hlp, hfl, by unfold nvP2MemInv; fperm hm'⟩⟩
  inv_lctx_save := fun _ _ _ _ ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hm⟩ => by
    unfold nvP2MemInv at hm
    refine ⟨1#64, 0#64, _, by framecalc using hm,
      fun _ k' m' ⟨_, hl', er', lp', rd', fl', hlp', hfl', hm'⟩ => by
        unfold nvP2MemInv at hm'
        exact ⟨1#64, 0#64, _, by framecalc using hm', fun m'' hm'' =>
          ⟨hΔ, hl', er', lp', rd', fl', hlp', hfl', by unfold nvP2MemInv; fperm hm''⟩⟩⟩
  inc_ok := fun _ _ _ _ _ _ hm hQ => hQ _ hm
  dec_ok := fun _ _ _ _ _ _ _ hm hQ => hQ _ _ hm
  setErr_ok := fun _ _ _ _ _ _ _ _ _ hm hQ => hQ _ hm
  syncEnv_ok := fun _ _ _ _ _ hm hQ => hQ _ hm fun _ h => h
  hasLooseBvars_ok := fun _ _ _ _ _ _ hm hQ => hQ _ _ hm
  hasFvar_ok := fun _ _ _ _ _ _ hm hQ => hQ _ _ hm
  mapInsert_ok := fun _ _ _ _ _ _ _ _ _ _ hm hQ => hQ _ _ hm
  psetInsert_ok := fun _ _ _ _ _ _ _ _ _ _ hm hQ => hQ _ _ hm
  isLetFvar_ok := fun _ _ _ _ _ _ _ hm hQ => hQ _ _ hm
  isEagerReduce_ok := fun _ _ _ _ _ _ hm hQ => hQ _ _ hm
  isQuotInit_ok := fun _ _ _ _ _ _ hm hQ => hQ _ _ hm fun hc => (hc rfl).elim
  toProjIdx_ok := fun _ _ _ idxNat n _ _ hm hnat hQ => by
    rcases hnat with ⟨rfl, rfl⟩
    exact hQ _ _ hm fun _ => by simp
  natSizeInBytes_ok := fun _ _ _ _ _ _ hm hQ => hQ _ _ hm
  checkNatSize_ok := fun _ _ _ _ _ _ hm hQ => hQ _ _ hm
  isStrOfList_ok := fun _ _ _ _ _ _ hm hQ => hQ _ _ hm
  getAppFn_ok := fun _ _ _ _ _ _ hm hQ => hQ _ _ hm
  denE_mdata_le := fun _ _ ⟨_, h⟩ => by rw [h]; exact Nat.le_refl 0
  tag_ok := fun _ _ _ _ _ _ hm hQ =>
    hQ 3#32 _ hm (fun _ _ ⟨_, h⟩ => ⟨.zero, h⟩)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      (fun _ _ => Or.inl (Or.inr (Or.inl rfl)))
  ctorGet_ok := fun _ _ _ o idx _ _ hm hQ =>
    hQ _ _ hm
      (fun h0 _ ⟨ho, he⟩ => by subst h0; subst ho; cases he; exact Or.inl ⟨rfl, rfl⟩)
      (fun _ _ ⟨_, hc⟩ => by cases hc) (fun _ _ _ ⟨_, hc⟩ => by cases hc)
      (fun _ _ _ ⟨_, hc⟩ => by cases hc) (fun _ _ _ ⟨_, hc⟩ => by cases hc)
      (fun _ _ _ _ _ ⟨_, hc⟩ => by cases hc) (fun _ _ _ _ _ ⟨_, hc⟩ => by cases hc)
      (fun _ _ _ _ _ _ ⟨_, hc⟩ => by cases hc) (fun _ _ _ _ _ _ ⟨_, hc⟩ => by cases hc)
      (fun _ _ _ _ ⟨_, hc⟩ => by cases hc) (fun _ _ _ _ ⟨_, hc⟩ => by cases hc)
      (fun _ _ _ _ ⟨_, hc⟩ => by cases hc)
  normZero_ok := fun _ _ _ _ u _ _ hm hQ =>
    hQ _ _ hm fun _ hne u' ⟨uE, hdu, hl⟩ => by
      by_cases hu0 : u = nvP2Lvl0
      · subst hu0; rcases hdu with ⟨_, rfl⟩ | ⟨hc, _⟩
        · cases hl; exact fun _ => rfl
        · exact absurd hc (by decide)
      · rw [ite_eq_right hu0] at hne; exact (hne rfl).elim
  levelEquiv_ok := fun _ _ _ _ _ u1 u2 _ _ hm hQ =>
    hQ _ _ hm fun _ hne l1 l2 ⟨u1E, h1, hl1⟩ ⟨u2E, h2, hl2⟩ => by
      by_cases heq : u1 = u2
      · subst heq
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h', rfl⟩ | ⟨h', rfl⟩
        · cases hl1; cases hl2; exact VLevel.equiv_refl _
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · cases hl1; cases hl2; exact VLevel.equiv_refl _
      · rw [ite_eq_right heq] at hne; exact (hne rfl).elim
  checkLevel_ok := fun _ _ _ _ uE _ _ hm hdu hQ =>
    hQ 1#32 _ hm fun _ => by
      rcases hdu with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨.zero, rfl⟩
      · exact ⟨.succ .zero, rfl⟩
  levelMkSucc_ok := fun _ _ _ _ u uE _ _ hm hdu hQ => by
    dsimp only [nvP2Γ]
    exact hQ _ _ hm fun hne => by
      rcases hdu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · rw [ite_eq_right (by decide : nvP2Lvl1 ≠ nvP2Lvl0)] at hne; exact (hne rfl).elim
  exprMkSort_ok := fun _ _ _ _ u uE _ _ hm hdu hQ => by
    dsimp only [nvP2Γ]
    exact hQ _ _ hm fun hne => by
      rcases hdu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · rw [ite_eq_right (by decide : nvP2Lvl1 ≠ nvP2Lvl0)] at hne; exact (hne rfl).elim
  exprEqv_ok := fun _ _ _ _ _ a b _ _ hm hQ =>
    hQ _ _ hm fun _ _ a' b' A ha hb haT => by
      obtain ⟨_, rfl⟩ := nvP2_denV_sort0 ha
      obtain ⟨_, rfl⟩ := nvP2_denV_sort0 hb
      exact haT
  litEq_ok := fun _ _ _ _ l1 l2 v1 v2 _ _ hm h1 h2 hQ => by
    rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
    exact hQ 1#32 _ hm fun _ => rfl
  litType_ok := fun _ _ _ _ _ _ _ _ hm _ hQ => hQ 0#64 _ hm fun h0 => (h0 rfl).elim
  lctxFindDeclFvar_ok := fun _ _ _ _ _ _ hm hQ => hQ 0#64 _ hm fun h0 => (h0 rfl).elim
  lctxWhnfFvar_ok := fun _ _ _ _ _ _ hm hQ => hQ 0#64 _ hm fun h0 => (h0 rfl).elim
  mapFind_whnf_sound := fun _ _ _ _ _ st mp e e' A m Q hm ⟨_, hst⟩ hmp hd heT hQ => by
    rcases hm with ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hmem⟩
    have hsteq : st = nvFullSt := nvP2_st_eq hmem hst; subst hsteq
    obtain ⟨rfl, rfl⟩ := nvP2_denV_sort0 hd
    have hcond : (mp = nvFullSt + 88#64 ∨ mp = nvFullSt + 112#64) ∧ nvP2Sort0 = nvP2Sort0 :=
      ⟨hmp, rfl⟩
    change Q (if (mp = nvFullSt + 88#64 ∨ mp = nvFullSt + 112#64) ∧ nvP2Sort0 = nvP2Sort0
      then nvP2Sort0 else 0#64, ()) m
    rw [ite_eq_left hcond]
    exact hQ nvP2Sort0 m ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hmem⟩ fun _ _ => ⟨.sort .zero, hd, heT⟩
  mapFind_infer_sound := fun _ _ _ _ _ st io e _ m Q hm ⟨_, hst⟩ _ _ hQ => by
    rcases hm with ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hmem⟩
    have hsteq : st = nvFullSt := nvP2_st_eq hmem hst; subst hsteq
    cases io
    · change Q (if (nvFullSt + 40#64 = nvFullSt + 88#64 ∨ nvFullSt + 40#64 = nvFullSt + 112#64) ∧
          e = nvP2Sort0 then nvP2Sort0 else 0#64, ()) m
      rw [ite_eq_right (by intro hc; exact absurd hc.1 (by decide))]
      exact hQ 0#64 m ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hmem⟩ fun _ h0 => (h0 rfl).elim
    · change Q (if (nvFullSt + 64#64 = nvFullSt + 88#64 ∨ nvFullSt + 64#64 = nvFullSt + 112#64) ∧
          e = nvP2Sort0 then nvP2Sort0 else 0#64, ()) m
      rw [ite_eq_right (by intro hc; exact absurd hc.1 (by decide))]
      exact hQ 0#64 m ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hmem⟩ fun _ h0 => (h0 rfl).elim
  psetContains_defEq_sound := fun _ _ _ _ _ st a b a' b' A _ _ hm ⟨_, hst⟩ ha hb haT hQ => by
    rcases hm with ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hmem⟩
    have hsteq : st = nvFullSt := nvP2_st_eq hmem hst; subst hsteq
    obtain ⟨rfl, rfl⟩ := nvP2_denV_sort0 ha
    obtain ⟨rfl, rfl⟩ := nvP2_denV_sort0 hb
    exact hQ _ _ ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hmem⟩ fun _ _ => haT
  unfoldDef_sound := fun _ _ _ _ _ _ _ _ hm _ _ hQ => hQ 0#64 _ hm fun h0 => (h0 rfl).elim
  accel_sound := fun _ _ _ _ _ _ _ _ hm _ _ hQ => hQ 0#64 _ hm fun h0 => (h0 rfl).elim
  isBoolTrue_sound := fun _ _ _ _ _ _ hm hQ => hQ 0#32 _ hm fun h0 => (h0 rfl).elim
  isNatZero_sound := fun _ _ _ _ _ _ hm hQ => hQ 0#32 _ hm fun h0 => (h0 rfl).elim
  isNatSucc_sound := fun _ _ _ _ _ _ hm hQ => hQ 0#64 _ hm fun h0 => (h0 rfl).elim
  strLitToCtor_sound := fun _ _ _ _ _ _ _ hm hQ => hQ 0#64 _ hm fun h0 => (h0 rfl).elim

/-- Constructive, zero-hypothesis inhabitant of `TcLowerDeepInv` on `envEq`, `nvP2Inv`, `nvP2Den`,
and `nvP2Γ`, genuinely stepping through `leanTcReduceNatSpec`, `leanTcMkNullaryCnstrSpec`,
`leanTcExpandEtaStructSpec`, `leanTcToCnstrWhenKSpec`, `leanTcToCnstrWhenStructureSpec`, and
`leanTcInductiveReduceRecSpec`! -/
theorem nvP2_lowerDeepInv :
    TcLowerDeepInv envEq nvP2LkEnv nvFullTc nvP2Inv nvP2Den nvP2Γ where
  infer_const_realizes := fun _ => fun _ hd => by cases hd.2
  infer_lambda_realizes := fun _ => fun _ hd => by cases hd.2
  infer_pi_realizes := fun _ => fun _ hd => by cases hd.2
  infer_app_io_realizes := fun _ => fun _ hd => by cases hd.2
  infer_let_realizes := fun _ => fun _ hd => by cases hd.2
  infer_proj_realizes := fun _ => fun _ hd => by cases hd.2
  inst1_app_sound := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ _ _ _ _ _ _ hQ =>
    hQ 0#64 _ hm fun h0 => (h0 rfl).elim
  inst1_let_sound := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ _ _ hQ =>
    hQ 0#64 _ hm fun h0 => (h0 rfl).elim
  reduce_proj_core_realizes := fun _ => fun _ _ _ _ _ htrP => by
    rcases htrP with ⟨_, _, _, _, _, _, _, _, _, hfind, _⟩; cases hfind
  reduce_bin_nat_op_realizes := fun _ => fun _ hd => by cases hd.2
  reduce_pow_realizes := fun _ => fun _ hd => by cases hd.2
  reduce_shiftLeft_realizes := fun _ => fun _ hd => by cases hd.2
  reduce_bin_nat_pred_realizes := fun _ => fun _ hd => by cases hd.2
  reduce_nat_realizes := fun hext => fun hm _ _ _ _ _ _ _ hQ => by
    dsimp only [leanTcReduceNatSpec]
    refine p2_ext hext (by exmem) rfl ?_; dsimp only
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    exact hQ true false 0#64 0#32 _ hm fun _ hc => by cases hc
  whnf_core_app_realizes := fun _ => fun _ hd => by cases hd.2
  quot_rec_realizes := fun _ => fun _ _ _ hq => by cases hq
  mk_nullary_cnstr_realizes := fun hext => fun hm hd _ hQ => by
    obtain ⟨hty, _⟩ := nvP2_denV_sort0 hd
    dsimp only [leanTcMkNullaryCnstrSpec, collectAppArgsSpec]
    refine p2_ext hext (by exmem) rfl ?_; dsimp only
    rw [ite_eq_left rfl, hty, ite_eq_right (by decide : nvP2Sort0 ≠ 0#64)]
    refine p2_ext hext (by exmem) rfl ?_; dsimp only
    rw [ite_eq_left (by decide : (3#32 : BitVec 32) ≠ 4#32)]
    refine p2_ext0 hext (by exmem) rfl ?_
    exact hQ true false 0#64 0#32 _ hm fun _ hc => by cases hc
  expand_eta_struct_realizes := fun hext => fun hm hdTy hdE _ heT hQ => by
    obtain ⟨hty, _⟩ := nvP2_denV_sort0 hdTy
    dsimp only [leanTcExpandEtaStructSpec, collectAppArgsSpec, recEtaAfterCollect]
    refine p2_ext hext (by exmem) rfl ?_; dsimp only
    rw [ite_eq_left rfl, hty, ite_eq_right (by decide : nvP2Sort0 ≠ 0#64)]
    refine p2_ext hext (by exmem) rfl ?_; dsimp only
    rw [ite_eq_left (by decide : (3#32 : BitVec 32) ≠ 4#32)]
    refine p2_ext0 hext (by exmem) rfl ?_; refine p2_ext0 hext (by exmem) rfl ?_
    exact hQ true _ 0#32 _ hm fun _ => ⟨_, hdE, heT⟩
  to_cnstr_when_K_realizes := fun hext => fun {k Δ lps rt iv np e flags e' A m Q}
      hm hd heT _ hInf hWhnf hWhnfC _ hQ => by
    dsimp only [leanTcToCnstrWhenKSpec, recInferExt, mAdoptTcRes, mRd32]
    obtain ⟨eE, hdE, htrE⟩ := hd
    have hdV : denVOf envEq nvP2LkEnv lps nvP2Den.expr Δ e e' := ⟨eE, hdE, htrE⟩
    refine p2_call (hInf hm hdE (fun _ => ⟨_, _, htrE, heT⟩) fun rawTy m1 hm1 hty => ?_)
    rcases hm1 with ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hmem⟩
    have hm1' : nvP2Inv Δ lps k m1 := ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hmem⟩
    unfold nvP2MemInv at hmem
    refine ⟨0#32, _, by framecalc using hmem, ?_⟩; dsimp only
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    by_cases hr0 : rawTy = 0#64
    · rw [ite_eq_left hr0]; dsimp only [mTcFailOom, mTcFail, mRd32]
      refine p2_ext0 hext (by exmem) rfl ?_
      refine ⟨0#32, _, by framecalc using hmem, ?_⟩
      exact hQ false 0#64 _ m1 hm1' fun hc => by cases hc
    · rw [ite_eq_right hr0]
      obtain ⟨rE, _, r', u, hdrE, _, _, htrR, _, hrSort⟩ := hty hr0
      have hafterApp : ∀ appType m2, nvP2Inv Δ lps k m2 →
          recKAfterAppType _ rt nvFullTc iv np e rawTy appType Q m2 := fun appType m2 hm2 => by
        dsimp only [recKAfterAppType, recIsInductConst]
        refine p2_ext hext (by exmem) rfl ?_; refine p2_ext hext (by exmem) rfl ?_; dsimp only
        rw [ite_eq_left (by decide : (3#32 : BitVec 32) ≠ 4#32)]
        refine p2_ext0 hext (by exmem) rfl ?_; refine p2_dec hext ?_
        refine p2_dec hext ?_
        exact hQ true _ 0#32 m2 hm2 fun _ => ⟨_, hdV, heT⟩
      have hadoptW : ∀ rawW m2, nvP2Inv Δ lps k m2 →
          mAdoptTcRes _ rt nvFullTc rawW
            (fun ec => cDec _ rt rawTy (fun m' => Q (false, 0#64, ec, ()) m'))
            (fun appType => recKAfterAppType _ rt nvFullTc iv np e rawTy appType Q) m2 :=
        fun rawW m2 hm2 => by
          rcases hm2 with ⟨hΔ2, hl2, er2, lp2, rd2, fl2, hlp2, hfl2, hmem2⟩
          have hm2' : nvP2Inv Δ lps k m2 := ⟨hΔ2, hl2, er2, lp2, rd2, fl2, hlp2, hfl2, hmem2⟩
          unfold nvP2MemInv at hmem2
          dsimp only [mAdoptTcRes, mRd32]
          refine ⟨0#32, _, by framecalc using hmem2, ?_⟩
          rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
          by_cases hw0 : rawW = 0#64
          · rw [ite_eq_left hw0]; dsimp only [mTcFailOom, mTcFail, mRd32]
            refine p2_ext0 hext (by exmem) rfl ?_
            refine ⟨0#32, _, by framecalc using hmem2, ?_⟩
            refine p2_dec hext ?_
            exact hQ false 0#64 _ m2 hm2' fun hc => by cases hc
          · rw [ite_eq_right hw0]; exact hafterApp rawW m2 hm2'
      dsimp only [recWhnfMajor]
      by_cases hfl1 : (flags &&& 1#32) ≠ 0#32
      · rw [ite_eq_left hfl1]
        exact p2_call (hWhnfC hm1' ⟨rE, hdrE, htrR⟩ hrSort fun rawW m2 hm2 _ =>
          hadoptW rawW m2 hm2)
      · rw [ite_eq_right hfl1]
        exact p2_call (hWhnf hm1' ⟨rE, hdrE, htrR⟩ hrSort fun rawW m2 hm2 _ =>
          hadoptW rawW m2 hm2)
  to_cnstr_when_structure_realizes := fun hext => fun hm hd heT _ _ _ _ hQ => by
    dsimp only [leanTcToCnstrWhenStructureSpec]
    refine p2_ext hext (by exmem) rfl ?_; dsimp only
    rw [ite_eq_left rfl]; refine p2_ext0 hext (by exmem) rfl ?_
    exact hQ true _ 0#32 _ hm fun _ => ⟨_, hd, heT⟩
  induct_rec_realizes := fun hext => fun hm _ _ _ _ _ _ _ _ hQ => by
    dsimp only [leanTcInductiveReduceRecSpec]
    refine p2_ext hext (by exmem) rfl ?_; refine p2_ext hext (by exmem) rfl ?_; dsimp only
    rw [ite_eq_left (by decide : (3#32 : BitVec 32) ≠ 4#32)]
    exact hQ true false 0#64 0#32 _ hm fun _ hc => by cases hc

/-- Constructive, zero-hypothesis inhabitant of `TcLowerDefEqInv` on `envEq`, `nvP2Inv`, `nvP2Den`,
and `nvP2Γ`, genuinely stepping through `leanTcUnitPiLoop`, `leanTcIsDefEqAppSpec`,
`leanTcEtaExpandIotaReduceRecSpec`, `leanTcTryEtaExpansionCoreSpec`, `leanTcTryEtaStructCoreSpec`,
and `leanTcLazyDeltaReductionStepSpec`! -/
theorem nvP2_lowerDefEqInv :
    TcLowerDefEqInv envEq nvP2LkEnv nvFullTc nvP2Inv nvP2Den nvP2Γ where
  denE_func := fun _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ => h1.trans h2.symm
  is_unit_like_loop_realizes := fun hext => fun hm hd _ hrestL _ _ _ hQ => by
    obtain ⟨hind, _⟩ := nvP2_denV_sort0 hd
    refine ⟨1, ?_⟩
    dsimp only [leanTcUnitPiLoop, leanTcUnitAfterPi, collectAppArgsSpec, leanTcUnitClean,
      mScopedLctxExit, scopedRecDepthExit, mUpd64]
    refine p2_ext hext (by exmem) rfl ?_; dsimp only
    rw [ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 7#32)]
    refine p2_ext hext (by exmem) rfl ?_; dsimp only
    rw [ite_eq_left rfl, hind, ite_eq_right (by decide : nvP2Sort0 ≠ 0#64)]
    refine p2_ext hext (by exmem) rfl ?_; dsimp only
    rw [ite_eq_left (by decide : (3#32 : BitVec 32) ≠ 4#32)]
    refine p2_ext0 hext (by exmem) rfl ?_; refine p2_dec hext ?_
    obtain ⟨cur, oldN, R', hmr', hrest'⟩ := hrestL _ _ _ hm
    refine ⟨cur, oldN, R', hmr', fun m1 hm1 => ?_⟩
    have hm1' := hrest' m1 hm1
    refine p2_dec hext ?_
    rcases hm1' with ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hmem⟩
    unfold nvP2MemInv at hmem
    refine ⟨rd, _, by framecalc using hmem, fun m2 hm2 =>
      hQ true false 0#32 m2 ⟨hΔ, hl, er, lp, rd - 1#64, fl, hlp, hfl,
        by unfold nvP2MemInv; fperm hm2⟩ fun _ hc => by cases hc⟩
  is_def_eq_binding_realizes := fun _ => fun _ hdt _ htB => by
    rcases hdt with ⟨_, hsort⟩
    rcases htB with ⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, hc⟩ <;> rw [hsort] at hc <;> cases hc
  is_def_eq_app_realizes := fun hext => fun hm _ _ _ _ _ hQ => by
    dsimp only [leanTcIsDefEqAppSpec]
    refine p2_ext hext (by exmem) rfl ?_; dsimp only
    rw [ite_eq_left (by decide : (3#32 : BitVec 32) ≠ 5#32)]
    exact hQ true false 0#32 _ hm fun _ hc => by cases hc
  is_def_eq_args_realizes := fun _ => fun _ hsame => by
    rcases hsame with ⟨nm, ls1, _, args1, _, ⟨_, hfold⟩, _⟩
    cases args1 with
    | nil => cases hfold
    | cons a rest =>
      have hne : ∀ (h x : LkExpr) (xs : List LkExpr),
          xs.foldl LkExpr.app (LkExpr.app h x) ≠ LkExpr.sort .zero := by
        intro h x xs; induction xs generalizing h x with
        | nil => intro hc; cases hc
        | cons y xs' ih => exact ih (LkExpr.app h x) y
      exact (hne (.const nm ls1) a rest hfold).elim
  eta_expand_iota_realizes := fun hext => fun hm hd _ _ _ _ hQ => by
    obtain ⟨he, _⟩ := nvP2_denV_sort0 hd
    rcases hm with ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hmem⟩
    have hm' : nvP2Inv _ _ _ _ := ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hmem⟩
    unfold nvP2MemInv at hmem
    dsimp only [leanTcEtaExpandIotaReduceRecSpec, mRd64, collectAppArgsSpec]
    refine ⟨nvFullSt, _, by framecalc using hmem, ?_⟩
    refine p2_ext hext (by exmem) rfl ?_; dsimp only
    rw [ite_eq_left rfl, he, ite_eq_right (by decide : nvP2Sort0 ≠ 0#64)]
    refine p2_ext hext (by exmem) rfl ?_; dsimp only
    rw [ite_eq_left (by decide : (3#32 : BitVec 32) ≠ 4#32)]
    refine p2_ext0 hext (by exmem) rfl ?_
    exact hQ true false 0#64 0#32 _ hm' fun _ hc => by cases hc
  try_eta_exp_realizes := fun hext => fun hm hdt hds htT hsT _ _ hDefEq hEta hQ => by
    obtain ⟨_, htEq⟩ := nvP2_denV_sort0 hdt
    obtain ⟨_, hsEq⟩ := nvP2_denV_sort0 hds
    obtain ⟨Ts, hsTs⟩ := hsT
    dsimp only [leanTcTryEtaExpansionCoreSpec, leanTcTryEtaExpFallback]
    refine p2_ext hext (by exmem) rfl ?_; dsimp only
    rw [ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 6#32)]
    refine p2_call (hEta hm hds hsTs fun ok hv ns err m1 hm1 hns => ?_); dsimp only
    cases ok
    · simp only [↓reduceIte]; exact hQ false false err m1 hm1 fun hc => by cases hc
    · simp only [Bool.true_eq_false, ↓reduceIte]; cases hv
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hQ true false 0#32 m1 hm1 fun _ hc => by cases hc
      · simp only [↓reduceIte]
        obtain ⟨r', hdr', hdeqR⟩ := hns rfl rfl
        refine p2_call (hDefEq hm1 hdt hdr' htT ⟨_, hdeqR.refl_r⟩ fun okD eqD errD m2 hm2 _ => ?_)
        refine p2_dec hext ?_
        exact hQ okD eqD errD m2 hm2 fun _ _ => by rw [htEq, hsEq]; rw [htEq] at htT; exact htT
  try_eta_struct_realizes := fun hext => fun hm _ _ _ _ _ _ hQ => by
    dsimp only [leanTcTryEtaStructCoreSpec]
    refine p2_ext hext (by exmem) rfl ?_; refine p2_ext hext (by exmem) rfl ?_; dsimp only
    rw [ite_eq_left (by decide : (3#32 : BitVec 32) ≠ 4#32)]
    exact hQ true false 0#32 _ hm fun _ hc => by cases hc
  lazy_delta_step_realizes := fun hext => fun hm hda hdb haT hbT _ _ _ _ hQ => by
    rcases hm with ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hmem⟩
    have hm' : nvP2Inv _ _ _ _ := ⟨hΔ, hl, er, lp, rd, fl, hlp, hfl, hmem⟩
    unfold nvP2MemInv at hmem
    dsimp only [leanTcLazyDeltaReductionStepSpec, mTcStPool, mRd64, cDec1N]
    refine ⟨nvFullSt, _, by framecalc using hmem,
      nvFullPool, _, by framecalc using hmem, ?_⟩
    refine p2_ext hext (by exmem) rfl ?_; refine p2_ext hext (by exmem) rfl ?_; dsimp only
    rw [ite_eq_left ⟨rfl, rfl⟩]
    refine p2_dec hext ?_; refine p2_dec hext ?_
    refine p2_dec hext ?_; refine p2_dec hext ?_
    exact hQ _ _ 1#32 0#32 _ hm' fun _ =>
      ⟨fun hc => absurd hc (by decide), fun _ _ => ⟨_, _, hda, hdb, haT, hbT⟩⟩
  lazy_delta_proj_realizes := fun _ => fun _ _ _ _ _ htrT => by
    cases htrT with
    | proj _ _ htrP => rcases htrP with ⟨_, _, _, _, _, _, _, _, _, hfind, _⟩; cases hfind
  const_after_delta_ok := fun _ => fun _ hd => by cases hd.2
  fvar_after_delta_ok := fun _ => fun _ hd => by cases hd.2
  proj_match_after_delta_ok := fun _ => fun _ hd => by cases hd.2

/-- **Concrete Part 2 Non-Vacuity Witness 4A (`nv_part2_whnf_sound_envEq`, ZERO Hypotheses!):**
Directly instantiates `lkTcFull_whnf_sound_isDefEq` on concrete `WFStd3` `Spec.Cert.envEq`,
concrete `(nvP2_envMeta, nvP2_lowerCicInv, nvP2_lowerDeepInv, nvP2_lowerDefEqInv)` (with genuine
disjoint WHNF/Infer/DefEq caches and genuinely inhabited `den.{expr,level,lit,lps,name,nat}`), and
concrete 168-byte finite heap image `(nvFullMemBytes 0 nvFullLpOld 0 5 0 0).At nvFullTc`! -/
theorem nv_part2_whnf_sound_envEq (X : XPost) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv nvP2Γ) nvP2Γ)
      lk_tc_whnf.body (nvFullTc, nvP2Sort0, ())
      ((nvFullMemBytes 0#32 nvFullLpOld 0#64 5#64 0#64 0#64).At nvFullTc)
      (fun (r, ()) m' => nvP2Inv .empty [] 5 m' ∧
        (r ≠ 0#64 → ∃ r', denVOf envEq nvP2LkEnv [] nvP2Den.expr .empty r r' ∧
          envEq.IsDefEq 0 [] (.sort .zero) r' (.sort (.succ .zero)))) X :=
  lkTcFull_whnf_sound_isDefEq nvP2_envMeta nvP2_lowerCicInv nvP2_lowerDeepInv nvP2_lowerDefEqInv
    nvP2_mem_init ⟨.sort .zero, ⟨rfl, rfl⟩, .sort rfl⟩ (VEnv.HasType.sort trivial)

/-- **Concrete Part 2 Non-Vacuity Witness 4B (`nv_part2_isDefEq_sound_envEq`, ZERO Hypotheses!):**
Directly instantiates `lkTcFull_isDefEq_sound` on concrete `WFStd3` `Spec.Cert.envEq` and concrete
168-byte finite heap image `(nvFullMemBytes 0 nvFullLpOld 0 5 0 0).At nvFullTc`! -/
theorem nv_part2_isDefEq_sound_envEq (X : XPost) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv nvP2Γ) nvP2Γ)
      lk_tc_is_def_eq.body (nvFullTc, nvP2Sort0, nvP2Sort0, ())
      ((nvFullMemBytes 0#32 nvFullLpOld 0#64 5#64 0#64 0#64).At nvFullTc)
      (fun (res, ()) m' => nvP2Inv .empty [] 5 m' ∧
        (res = 1#32 → envEq.IsDefEq 0 [] (.sort .zero) (.sort .zero) (.sort (.succ .zero)))) X :=
  lkTcFull_isDefEq_sound nvP2_envMeta nvP2_lowerCicInv nvP2_lowerDeepInv nvP2_lowerDefEqInv
    nvP2_mem_init ⟨.sort .zero, ⟨rfl, rfl⟩, .sort rfl⟩ ⟨.sort .zero, ⟨rfl, rfl⟩, .sort rfl⟩
    (VEnv.HasType.sort trivial) ⟨_, VEnv.HasType.sort trivial⟩

/-- **Concrete Part 2 Non-Vacuity Witness 4C (`nv_part2_check_sound_envEq`, ZERO Hypotheses!):**
Directly instantiates `lkTcFull_check_sound` on concrete `WFStd3` `Spec.Cert.envEq`, concrete
168-byte finite heap image `(nvFullMemBytes 0 nvFullLpOld 0 5 0 0).At nvFullTc`, untrusted input
`nvP2Sort0`, and linked `nvFullLpNew` (`nvP2Den.lps nvFullLpNew []`)! -/
theorem nv_part2_check_sound_envEq (X : XPost) :
    Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv nvP2Γ) nvP2Γ)
      lk_tc_check.body (nvFullTc, nvP2Sort0, nvFullLpNew, ())
      ((nvFullMemBytes 0#32 nvFullLpOld 0#64 5#64 0#64 0#64).At nvFullTc)
      (fun (r, ()) m' => nvP2Inv .empty [] 5 m' ∧
        (r ≠ 0#64 → TcInferPost envEq nvP2LkEnv [] nvP2Den.expr .empty (.sort .zero) r)) X :=
  lkTcFull_check_sound nvP2_envMeta nvP2_lowerCicInv nvP2_lowerDeepInv nvP2_lowerDefEqInv
    nvP2_mem_init ⟨rfl, rfl⟩ (Or.inr ⟨rfl, rfl⟩)

end

/-! ## 7. `#assert_std3` Guard Bundle Covering All Concrete Part 1 & Part 2 Witnesses -/

private theorem lkTcFullWitness_std3_bundle : True := by
  let _ := @nv_full_defeq_whnf_live_accel
  let _ := @nv_full_infer_lambda_cyclic
  let _ := @nv_full_check_app_defeq_cyclic
  let _ := @nv_full_mem_inv
  let _ := @nvP2_mem_init
  let _ := @nvP2_envMeta
  let _ := @nvP2_lowerCicInv
  let _ := @nvP2_lowerDeepInv
  let _ := @nvP2_lowerDefEqInv
  let _ := @nv_part2_whnf_sound_envEq
  let _ := @nv_part2_isDefEq_sound_envEq
  let _ := @nv_part2_check_sound_envEq
  trivial

#assert_std3 lkTcFullWitness_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullWitness
