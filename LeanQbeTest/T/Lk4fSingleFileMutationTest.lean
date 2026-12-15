/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean
import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Examples.LeanKernel.Accel.Cert
import LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness
import LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
import LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.MutationTest
import LeanQbeTest.T.Common.AxiomAudit
meta import Lean
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import LeanQbe.T.Examples.LeanKernel.Accel.Cert
meta import LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.MutationTest
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Wave 4g-S3 SingleFile Compiled-C0 Gate Mutation Test & Axiom Audit

Leaf test suite (`0` `public import`, `0` ISA imports, `checkEnvNoArm`, `checkEnvNoX64`, `<= std3`)
providing:
1. **Compile-time dual architecture-isolation guards** (`checkEnvNoArm` + `checkEnvNoX64`).
2. **Individual `#assert_std3` hygiene verification** on ALL exported theorems of
   `SingleFile/MutationTest.lean` (positive `lk_sf_mode_v_cb_satisfies_sound`, all 3 compiled-C0
   mutant WPs, and all 3 formal compiled-C0 gate mutation refutations!).
3. **Concrete Runtime Positive & Negative Cross-Check** across **4 execution engines** (`PrintC`
   C99 `-O2 -Wall -Wextra -Werror` with ASan+UBSan, `FastInterp.RB64` unfused, `FastInterp.RB64`
   fused, and `FlatInterpRo` `interpModuleRoFullAuto`):
   - **End-to-end `lk_sf_check_arena_native`**: compares unmodified `lkSfFullMod` against mutated
     modules swapping in `lk_sf_mode_v_cb_mut_no_proofgate` and `lk_sf_mode_v_cb_mut_no_envpinned`
     on valid `progCopyXor`, `sorryAx`, forged `axiom propext : False`, and fake 0-axiom
     `evalWpLqb0 := Pair.mk 0 0`.
   - **Direct Real-`LkEnv` Mode-V Callback Probe (`lk4f_sf_mut_direct_probe`)**: links ALL 3
     compiled C0 mutants alongside unmodified `lk_sf_mode_v_cb` on top of REAL `lkSfFullMod` and
     runs real decoded `LKSF` + `LKMV` environments through real `lk_sf_check_expr_std3`,
     `lk_sf_verify_env_pinned`, and `lk_tc_check`/`lk_tc_is_def_eq`, confirming:
     - Production `lk_sf_mode_v_cb` REJECTS all 4 attacks (`0ULL`) and ACCEPTS valid `progCopyXor`
       (`1ULL`), with `0` leaked RC objects!
     - Mutant 1 (`no_proofgate`) FAILS OPEN (`1ULL`) on `sorryAx` & forged `propext : False`
       with trapping `progTrap`!
     - Mutant 2 (`no_envpinned`) FAILS OPEN (`1ULL`) on fake `evalWpLqb0 := Pair.mk 0 0`!
     - Mutant 3 (`no_tccheck`) FAILS OPEN (`1ULL`) on ill-typed `True.intro : True` presented as
       proof of `CallSafeWithin progTrap ...` (passing real `lk_sf_check_expr_std3` &
       `lk_sf_verify_env_pinned`)!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileMutationTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.MutationTest
open LeanQbeTest.T.Common.AxiomAudit

/-! ## 1. Dual Architecture-Isolation Guards & Individual `#assert_std3` Audit -/

#eval show Lean.CoreM Unit from do
  checkEnvNoArm "Lk4fSingleFileMutationTest"
  checkEnvNoX64 "Lk4fSingleFileMutationTest"

#assert_std3 Func.wpRoInd_not_both
#assert_std3 sfModeVEnv_mono_psi
#assert_std3 sfModeVEnv_disjoint
#assert_std3 mutLivePsi_disjoint
#assert_std3 mutBaseEnv_disjoint
#assert_std3 lk_sf_mode_v_cb_satisfies_sound
#assert_std3 lk_sf_mode_v_cb_mut_no_proofgate_wp
#assert_std3 lk_sf_mode_v_cb_mut_no_envpinned_wp
#assert_std3 lk_sf_mode_v_cb_mut_no_tccheck_wp
#assert_std3 hSorryTrap_not_closedStd3
#assert_std3 forgedPropextFalse_not_closedStd3
#assert_std3 mutation_c0_1_skip_proofgate_refuted
#assert_std3 envFakeEvalWp_trueIntro_closedStd3
#assert_std3 envFakeEvalWp_trueIntro_typed
#assert_std3 envFakeEvalWp_reduces_zero_pair
#assert_std3 mutation_c0_2_skip_envpinned_refuted
#assert_std3 mutation_c0_3_skip_tc_check_refuted

/-! ## 2. Minimal Position-Independent `LKSF` / `LKMV` Binary Encoders -/

private def pu8 (b : Nat) : List UInt8 := [UInt8.ofNat (b % 256)]
private def pu32 (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat ((n / 65536) % 256), UInt8.ofNat ((n / 16777216) % 256) ]
private def pu64 (n : Nat) : List UInt8 :=
  pu32 (n % 4294967296) ++ pu32 (n / 4294967296)
private def pstr (s : String) : List UInt8 :=
  let bs := s.toUTF8.toList; pu32 bs.length ++ bs
private def pidxList (xs : List Nat) : List UInt8 :=
  pu32 xs.length ++ xs.flatMap pu32
private def natLimbsAux : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n => if n == 0 then [] else (n % (2 ^ 64)) :: natLimbsAux fuel (n / (2 ^ 64))
private def natToLimbs (n : Nat) : List Nat := natLimbsAux 1024 n
private def lksfNoIdx : Nat := 0xFFFFFFFF

private inductive SfNameEnc | anon | str (pre : Nat) (s : String)
private def encName : SfNameEnc → List UInt8
  | .anon => pu8 0 | .str pre s => pu8 1 ++ pu32 pre ++ pstr s

private inductive SfLevelEnc | zero | succ (u : Nat) | param (ni : Nat)
private def encLevel : SfLevelEnc → List UInt8
  | .zero => pu8 0 | .succ u => pu8 1 ++ pu32 u | .param ni => pu8 4 ++ pu32 ni

private inductive SfExprEnc
  | bvar (i : Nat) | sort (li : Nat) | const (ni : Nat) (lvs : List Nat)
  | app (fi ai : Nat) | lam (ni ti bi : Nat) | forallE (ni ti bi : Nat)
  | litNat (n : Nat) | litNatBig (n : Nat)

private def encExpr : SfExprEnc → List UInt8
  | .bvar i => pu8 0 ++ pu64 i
  | .sort li => pu8 3 ++ pu32 li
  | .const ni lvs => pu8 4 ++ pu32 ni ++ pidxList lvs
  | .app fi ai => pu8 5 ++ pu32 fi ++ pu32 ai
  | .lam ni ti bi => pu8 6 ++ pu32 ni ++ pu32 ti ++ pu32 bi ++ pu8 0
  | .forallE ni ti bi => pu8 7 ++ pu32 ni ++ pu32 ti ++ pu32 bi ++ pu8 0
  | .litNat n => pu8 9 ++ pu64 n
  | .litNatBig n => let ls := natToLimbs n; pu8 12 ++ pu32 ls.length ++ ls.flatMap pu64

private inductive SfDeclEnc
  | axDecl (ni : Nat) (lps : List Nat) (ti : Nat)
  | defnDecl (ni : Nat) (lps : List Nat) (ti vi hk hh saf : Nat)
  | thmDecl (ni : Nat) (lps : List Nat) (ti vi : Nat)
  | inductDecl (lps : List Nat) (np : Nat) (tys : List (Nat × Nat × List (Nat × Nat)))

private def encCval (ni : Nat) (lps : List Nat) (ti : Nat) : List UInt8 :=
  pu32 ni ++ pidxList lps ++ pu32 ti

private def encDecl : SfDeclEnc → List UInt8
  | .axDecl ni lps ti => pu8 0 ++ encCval ni lps ti ++ pu8 0
  | .defnDecl ni lps ti vi hk hh saf =>
      pu8 1 ++ encCval ni lps ti ++ pu32 vi ++ pu8 hk ++ pu32 hh ++ pu8 saf
  | .thmDecl ni lps ti vi => pu8 2 ++ encCval ni lps ti ++ pu32 vi
  | .inductDecl lps np tys =>
      pu8 6 ++ pidxList lps ++ pu64 np ++ pu8 0 ++ pu32 tys.length ++
      tys.flatMap fun (ni, ti, ctors) =>
        pu32 ni ++ pu32 ti ++ pu32 ctors.length ++
        ctors.flatMap fun (cni, cti) => pu32 cni ++ pu32 cti

private structure SfPinDefnEnc where
  ni : Nat
  lps : List Nat
  ti : Nat
  vi : Nat
  hk : Nat
  hh : Nat
  saf : Nat

private def encPinDefn (p : SfPinDefnEnc) : List UInt8 :=
  pu8 1 ++ encCval p.ni p.lps p.ti ++ pu32 p.vi ++ pu8 p.hk ++ pu32 p.hh ++ pu8 p.saf

private structure SfModeVEnc where
  rslWpName : Nat := lksfNoIdx
  evalWpName : Nat := lksfNoIdx
  resOkHead : Nat := lksfNoIdx
  prodMkHead : Nat := lksfNoIdx
  csWithinHead : Nat := lksfNoIdx
  csHead : Nat := lksfNoIdx
  pins : List SfPinDefnEnc := []

private def encLksfStream (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List SfExprEnc) (decls : List SfDeclEnc) : List UInt8 :=
  pu32 0x46534B4C ++ pu32 names.length ++ pu32 levels.length ++
  pu32 exprs.length ++ pu32 decls.length ++
  names.flatMap encName ++ levels.flatMap encLevel ++
  exprs.flatMap encExpr ++ decls.flatMap encDecl

private def encLkmvBlob (names : List SfNameEnc) (levels : List SfLevelEnc)
    (exprs : List SfExprEnc) (mv : SfModeVEnc) : List UInt8 :=
  let payload :=
    pu32 0x564D4B4C ++ pu32 names.length ++ pu32 levels.length ++
    pu32 exprs.length ++ pu32 mv.pins.length ++ pu32 0 ++
    names.flatMap encName ++ levels.flatMap encLevel ++ exprs.flatMap encExpr ++
    pu32 mv.rslWpName ++ pu32 mv.evalWpName ++ pu32 mv.resOkHead ++
    pu32 mv.prodMkHead ++ pu32 mv.csWithinHead ++ pu32 mv.csHead ++
    mv.pins.flatMap encPinDefn
  pu64 (payload.length + 8) ++ payload

/-! ### Concrete Attack & Positive Streams -/

/-- `evalWpLqb0` streams for end-to-end `lk_sf_check_arena_native` AND direct-probe tests:
- `mode = 0`: valid `CallSafe.intro` on `progCopyXor` (positive!)
- `mode = 1`: `sorryAx` proof term (Attack 1a!)
- `mode = 2`: forged `axiom propext : False` + `False.rec` (Attack 1b!)
When `forDirectProbe = true`, appends an unchecked `defnDecl` carrying the trigger expr as its
value (extracted by `lk4f_sf_mut_direct_probe` without checking that final decl). -/
private def buildEvalStream (mode : Nat) (progN inBufN scrN : Nat)
    (forDirectProbe : Bool) : List UInt8 :=
  let names : List SfNameEnc :=
    [ .anon, .str 0 "Nat", .str 1 "zero", .str 1 "succ", .str 0 "Pair", .str 4 "mk"
    , .str 0 "Eq", .str 6 "refl", .str 0 "CallSafe", .str 8 "intro", .str 0 "evalWpLqb0"
    , .str 0 "test_thm", .str 0 "a", .str 0 "b", .str 0 "p", .str 0 "i", .str 0 "s", .str 0 "h"
    , .str 0 "sorryAx", .str 0 "propext", .str 0 "False", .str 20 "rec", .str 0 "u", .str 0 "α" ]
  let levels : List SfLevelEnc := [.zero, .succ 0, .param 22]
  let exprs : List SfExprEnc :=
    [ .sort 0, .sort 1, .const 1 [], .forallE 12 2 2, .const 4 [], .forallE 13 2 4
    , .forallE 12 2 5, .bvar 0, .bvar 1, .bvar 2, .forallE 13 8 0, .forallE 12 7 10
    , .sort 2, .forallE 23 12 11, .const 6 [2], .app 14 8, .app 15 7, .app 16 7
    , .forallE 12 7 17, .forallE 23 12 18, .forallE 16 2 0, .forallE 15 2 20
    , .forallE 14 2 21, .const 8 [], .app 23 9, .app 24 8, .app 25 7
    , .forallE 16 2 26, .forallE 15 2 27, .forallE 14 2 28
    , .forallE 17 26 4, .forallE 16 2 30, .forallE 15 2 31, .forallE 14 2 32
    , .const 5 [], .litNat 0, .app 34 35, .app 36 35
    , .lam 17 26 37, .lam 16 2 38, .lam 15 2 39, .lam 14 2 40
    , .litNatBig progN, .litNat inBufN, .litNat scrN, .litNat 4, .litNat sampleOutBuf
    , .const 9 [], .app 47 42, .app 48 43, .app 49 44       -- 47..50: CallSafe.intro ...
    , .const 18 [], .app 51 42, .app 52 43, .app 53 44      -- 51..54: sorryAx ...
    , .const 19 [], .const 20 []                            -- 55: propext, 56: False
    , .app 23 42, .app 57 43, .app 58 44                    -- 57..59: CallSafe prog inBuf scr
    , .lam 17 56 59, .const 21 [], .app 61 60, .app 62 55   -- 60..63: False.rec _ propext
    , .const 10 [], .app 64 42, .app 65 43, .app 66 44      -- 64..67: evalWpLqb0 prog inBuf scr
    , .app 67 (match mode with | 1 => 54 | 2 => 63 | _ => 50) -- 68: trigger expr!
    , .app 34 45, .app 69 46                                -- 69..70: Pair.mk 4 sampleOutBuf
    , .const 6 [1], .app 71 4, .app 72 68, .app 73 70       -- 71..74: Eq Pair trig (4, out)
    , .const 7 [1], .app 75 4, .app 76 70 ]                 -- 75..77: Eq.refl Pair (4, out)
  let baseDecls : List SfDeclEnc :=
    [ .inductDecl [] 0 [(1, 1, [(2, 2), (3, 3)])]
    , .inductDecl [] 0 [(4, 1, [(5, 6)])]
    , .inductDecl [22] 2 [(6, 13, [(7, 19)])]
    , .inductDecl [] 3 [(8, 22, [(9, 29)])]
    , .defnDecl 10 [] 33 41 2 1 1 ]
  let extraDecls : List SfDeclEnc := match mode with
    | 1 => [.axDecl 18 [] 29]
    | 2 => [.inductDecl [] 0 [(20, 0, [])], .axDecl 19 [] 56]
    | _ => []
  let tailDecl : SfDeclEnc :=
    if forDirectProbe then .defnDecl 11 [] 4 68 2 1 1 else .thmDecl 11 [] 74 77
  encLksfStream names levels exprs (baseDecls ++ extraDecls ++ [tailDecl])

private def buildTrustedMvEvalBlob (requireDistinctPin : Bool) : List UInt8 :=
  let names : List SfNameEnc :=
    [ .anon, .str 0 "Nat", .str 0 "Pair", .str 2 "mk", .str 0 "CallSafe"
    , .str 0 "evalWpLqb0", .str 0 "p", .str 0 "i", .str 0 "s", .str 0 "h" ]
  let exprs : List SfExprEnc :=
    [ .const 1 [], .const 2 [], .const 3 [], .const 4 []
    , .bvar 0, .bvar 1, .bvar 2, .bvar 3
    , .app 3 6, .app 8 5, .app 9 4
    , .forallE 9 10 1, .forallE 8 0 11, .forallE 7 0 12, .forallE 6 0 13
    , .litNat 0, .app 2 15, .app 16 15
    , .lam 9 10 17, .lam 8 0 18, .lam 7 0 19, .lam 6 0 20
    , .app 2 7, .app 22 6, .lam 9 10 23, .lam 8 0 24, .lam 7 0 25, .lam 6 0 26 ]
  let pin : SfPinDefnEnc :=
    { ni := 5, lps := [], ti := 14, vi := if requireDistinctPin then 27 else 21
    , hk := 2, hh := 1, saf := 1 }
  encLkmvBlob names [] exprs { evalWpName := 5, prodMkHead := 2, csHead := 3, pins := [pin] }

/-- Direct-probe stream for Attack 3: genuine pinned `runSafeLqb0Wp` + empty `CallSafeWithin`
inductive (0 constructors — uninhabited!) + `True`/`True.intro`, with trigger
`runSafeLqb0Wp progTrap emptyInBuf 0 4 True.intro`. `True.intro` passes BOTH real
`lk_sf_check_expr_std3` AND real `lk_sf_verify_env_pinned`, but FAILS real `lk_tc_check` /
`lk_tc_is_def_eq` (`True ≠ CallSafeWithin progTrap ...`)! -/
private def streamDirectIllTypedTrap : List UInt8 :=
  let names : List SfNameEnc :=
    [ .anon, .str 0 "Nat", .str 1 "zero", .str 1 "succ", .str 0 "Pair", .str 4 "mk"
    , .str 0 "Res", .str 6 "ok", .str 0 "True", .str 8 "intro"
    , .str 0 "CallSafeWithin", .str 0 "runSafeLqb0Wp", .str 0 "trig_holder"
    , .str 0 "p", .str 0 "i", .str 0 "s", .str 0 "f", .str 0 "h" ]
  let levels : List SfLevelEnc := [.zero, .succ 0]
  let exprs : List SfExprEnc :=
    [ .sort 0, .sort 1, .const 1 [], .forallE 13 2 2, .const 4 [], .forallE 14 2 4
    , .forallE 13 2 5, .const 6 [], .forallE 13 4 7, .const 8 [], .const 9 []
    , .bvar 0, .bvar 1, .bvar 2, .bvar 3
    , .forallE 16 2 0, .forallE 15 2 15, .forallE 14 2 16, .forallE 13 2 17
    , .const 10 [], .app 19 14, .app 20 13, .app 21 12, .app 22 11
    , .forallE 17 23 7, .forallE 16 2 24, .forallE 15 2 25, .forallE 14 2 26, .forallE 13 2 27
    , .const 5 [], .const 7 [], .litNat 0, .app 29 31, .app 32 31, .app 30 33
    , .lam 17 23 34, .lam 16 2 35, .lam 15 2 36, .lam 14 2 37, .lam 13 2 38
    , .litNatBig progTrap, .litNat emptyInBuf, .litNat 0, .litNat 4
    , .const 11 [], .app 44 40, .app 45 41, .app 46 42, .app 47 43, .app 48 10 ]
  let decls : List SfDeclEnc :=
    [ .inductDecl [] 0 [(1, 1, [(2, 2), (3, 3)])]
    , .inductDecl [] 0 [(4, 1, [(5, 6)])]
    , .inductDecl [] 0 [(6, 1, [(7, 8)])]
    , .inductDecl [] 0 [(8, 0, [(9, 9)])]
    , .inductDecl [] 4 [(10, 18, [])]
    , .defnDecl 11 [] 28 39 2 1 1
    , .defnDecl 12 [] 7 49 2 1 1 ]
  encLksfStream names levels exprs decls

private def trustedMvRslPinned : List UInt8 :=
  let names : List SfNameEnc :=
    [ .anon, .str 0 "Nat", .str 0 "Pair", .str 2 "mk", .str 0 "Res", .str 4 "ok"
    , .str 0 "CallSafeWithin", .str 0 "runSafeLqb0Wp"
    , .str 0 "p", .str 0 "i", .str 0 "s", .str 0 "f", .str 0 "h" ]
  let exprs : List SfExprEnc :=
    [ .const 1 [], .const 3 [], .const 4 [], .const 5 [], .const 6 []
    , .bvar 0, .bvar 1, .bvar 2, .bvar 3
    , .app 4 8, .app 9 7, .app 10 6, .app 11 5
    , .forallE 12 12 2, .forallE 11 0 13, .forallE 10 0 14, .forallE 9 0 15, .forallE 8 0 16
    , .litNat 0, .app 1 18, .app 19 18, .app 3 20
    , .lam 12 12 21, .lam 11 0 22, .lam 10 0 23, .lam 9 0 24, .lam 8 0 25 ]
  let pin : SfPinDefnEnc := { ni := 7, lps := [], ti := 17, vi := 26, hk := 2, hh := 1, saf := 1 }
  encLkmvBlob names [] exprs
    { rslWpName := 7, resOkHead := 3, prodMkHead := 1, csWithinHead := 4, pins := [pin] }

private def copyXorN : Nat := encodeMod0 progCopyXor
private def stArenaValid : List UInt8 := buildEvalStream 0 copyXorN sampleInBuf 8 false
private def stArenaSorry : List UInt8 := buildEvalStream 1 copyXorN sampleInBuf 8 false
private def stArenaPropext : List UInt8 := buildEvalStream 2 copyXorN sampleInBuf 8 false
private def stDirectValid : List UInt8 := buildEvalStream 0 copyXorN sampleInBuf 8 true
private def stDirectSorryTrap : List UInt8 := buildEvalStream 1 progTrap emptyInBuf 0 true
private def stDirectPropextTrap : List UInt8 := buildEvalStream 2 progTrap emptyInBuf 0 true
private def mvEvalMatch : List UInt8 := buildTrustedMvEvalBlob false
private def mvEvalDistinct : List UInt8 := buildTrustedMvEvalBlob true

/-! ## 3. Real-`lkSfFullMod` Direct Mode-V Callback Probe & Mutated Full Modules -/

lk_cpp0! lk4fSfMutProbeSrc "
#include \"lk_single_file.hpp\"

extern \"C\" {
  u32 lk_sf_check_decls(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 *decls, u64 n_decls);
  u64 lk_sf_mode_v_cb(LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx);
  u64 lk_sf_mode_v_cb_mut_no_proofgate(LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx);
  u64 lk_sf_mode_v_cb_mut_no_envpinned(LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx);
  u64 lk_sf_mode_v_cb_mut_no_tccheck(LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx);
}

/* Sentinel JIT callback writing tagged Nat 4 (`9ULL`) to both outputs so any `callInd` firing
   constructs a non-zero owned result expression cleanly tracked by `rt->live_objs`! */
extern \"C\" u32 lk4f_sentinel_jit_cb(
    LkRuntime *rt, u64 prog_nat, u64 inbuf_nat, u64 scr_len,
    u64 *out_rc_nat, u64 *out_buf_nat) {
  (void)rt; (void)prog_nat; (void)inbuf_nat; (void)scr_len;
  *out_rc_nat = 9ULL;
  *out_buf_nat = 9ULL;
  return 1u;
}

/* Direct real-`LkEnv` callback probe (`<= 6` args, `0` stackalloc, RC-leak checked!):
   which_cb: 0 = production `lk_sf_mode_v_cb`, 1 = no_proofgate, 2 = no_envpinned, 3 = no_tccheck.
   Returns 1ULL if callback fired `jit_exec_fn` (non-zero expr), 0ULL if fail-closed, >=100 err. */
extern \"C\" u64 lk4f_sf_mut_direct_probe(
    u64 slab_ptr, u64 slab_len, u64 file_ptr, u64 file_len, u64 mv_ptr, u64 which_cb) {
  if (slab_ptr == 0ULL || slab_len < 8192ULL) { return 101ULL; }
  LkRuntime *rt = (LkRuntime *)slab_ptr;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, slab_ptr + 2048ULL, slab_len - 2048ULL) == 0ULL) {
    lk_rt_destroy(rt); return 102ULL;
  }
  u64 blk = c0_mheap_malloc(&rt->mh, 656ULL);
  if (blk == 0ULL) { lk_rt_destroy(rt); return 103ULL; }
  LkSfArenaBuf *ab = (LkSfArenaBuf *)blk;
  ab->decls = (u64 *)0ULL; ab->n_decls = 0ULL;
  ab->mv.rsl_wp_name = 0ULL; ab->mv.eval_wp_name = 0ULL; ab->mv.res_ok_head = 0ULL;
  ab->mv.prod_mk_head = 0ULL; ab->mv.cs_within_head = 0ULL; ab->mv.cs_head = 0ULL;
  ab->mv.pins = (LkSfPinEntry *)0ULL; ab->mv.num_pins = 0ULL;
  ab->mv.enabled = 0u; ab->mv._pad = 0u;
  if (lk_sf_decode_file(rt, (u8 *)file_ptr, file_len, &ab->decls, &ab->n_decls) != 0u ||
      ab->n_decls < 2ULL) {
    c0_mheap_free(&rt->mh, blk); lk_rt_destroy(rt); return 104ULL;
  }
  if (lk_sf_decode_mode_v_blob(rt, (u8 *)mv_ptr, &ab->mv) != 0u) {
    lk_sf_free_obj_array(rt, ab->decls, ab->n_decls);
    c0_mheap_free(&rt->mh, blk); lk_rt_destroy(rt); return 105ULL;
  }
  LkEnv *env = (LkEnv *)(blk + 88ULL);
  lk_env_init(env, 0u);
  if (lk_sf_check_decls(rt, (BiPool *)0ULL, env, ab->decls, ab->n_decls - 1ULL) != 0u) {
    lk_env_destroy(rt, env); lk_sf_free_mode_v_spec(rt, &ab->mv);
    lk_sf_free_obj_array(rt, ab->decls, ab->n_decls);
    c0_mheap_free(&rt->mh, blk); lk_rt_destroy(rt); return 106ULL;
  }
  LkTcState *tc_st = (LkTcState *)(blk + 152ULL);
  if (lk_tc_state_init(tc_st, rt, (BiPool *)0ULL, env) == 0u) {
    lk_env_destroy(rt, env); lk_sf_free_mode_v_spec(rt, &ab->mv);
    lk_sf_free_obj_array(rt, ab->decls, ab->n_decls);
    c0_mheap_free(&rt->mh, blk); lk_rt_destroy(rt); return 107ULL;
  }
  LkWhnfCtx *wctx = (LkWhnfCtx *)(blk + 368ULL);
  wctx->env = env; wctx->last_err = 0u;
  LkSfHookCfg *cfg = (LkSfHookCfg *)(blk + 464ULL);
  cfg->rsl_wp_name = ab->mv.rsl_wp_name; cfg->eval_wp_name = ab->mv.eval_wp_name;
  cfg->pins = ab->mv.pins; cfg->num_pins = ab->mv.num_pins;
  LkSfWpTrigger *trig = (LkSfWpTrigger *)(blk + 496ULL);
  trig->kind = 0u; trig->_pad = 0u; trig->prog_nat = 0ULL; trig->inbuf_nat = 0ULL;
  trig->scr_len = 0ULL; trig->fuel = 0ULL; trig->proof_expr = 0ULL;
  LkSfModeVCtx *mctx = (LkSfModeVCtx *)(blk + 544ULL);
  mctx->tc_st = tc_st; mctx->hook_cfg = cfg; mctx->trig_buf = trig;
  mctx->res_ok_head = ab->mv.res_ok_head; mctx->prod_mk_head = ab->mv.prod_mk_head;
  mctx->cs_within_head = ab->mv.cs_within_head; mctx->cs_head = ab->mv.cs_head;
  mctx->jit_exec_fn = lk4f_sentinel_jit_cb;
  mctx->out_rc_nat = 0ULL; mctx->out_buf_nat = 0ULL;
  mctx->max_rec_depth = 0ULL; mctx->fuel = 0ULL; mctx->_reserved = 0ULL;
  u64 holder_decl = ab->decls[ab->n_decls - 1ULL];
  u64 trig_e = lk_ctor_get(lk_ctor_get(holder_decl, 0u), 1u);
  u64 out_e = 0ULL;
  if (which_cb == 0ULL) { out_e = lk_sf_mode_v_cb(rt, wctx, trig_e, (void *)mctx); }
  else if (which_cb == 1ULL) {
    out_e = lk_sf_mode_v_cb_mut_no_proofgate(rt, wctx, trig_e, (void *)mctx);
  } else if (which_cb == 2ULL) {
    out_e = lk_sf_mode_v_cb_mut_no_envpinned(rt, wctx, trig_e, (void *)mctx);
  } else if (which_cb == 3ULL) {
    out_e = lk_sf_mode_v_cb_mut_no_tccheck(rt, wctx, trig_e, (void *)mctx);
  }
  u64 fired = (out_e != 0ULL) ? 1ULL : 0ULL;
  if (out_e != 0ULL) { (void)lk_dec(rt, out_e); }
  lk_tc_state_destroy(tc_st); lk_env_destroy(rt, env);
  lk_sf_free_mode_v_spec(rt, &ab->mv); lk_sf_free_obj_array(rt, ab->decls, ab->n_decls);
  c0_mheap_free(&rt->mh, blk);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  return (leaked == 0ULL) ? fired : (9000ULL + leaked);
}
"

#guard lk4fSfMutProbeSrc_fns.all Fn.noStackAlloc
#guard lk4fSfMutProbeSrc_fns.all (fun f => f.as.length <= 6)

/-- Swap one compiled C0 mutant in place of `lk_sf_mode_v_cb` inside a test-local copy of
`lkSfFullMod` (ZERO edits to `SingleFile/Kernel.lean`!). -/
private def swapModeVCb (mutFn : Fn) : LeanQbe.T.Module :=
  { fns := lkSfFullMod.fns.map fun f =>
      if f.name == "lk_sf_mode_v_cb" then { mutFn with name := "lk_sf_mode_v_cb" } else f
    externs := [], exits := [] }

private def lk4fMut1ArenaMod : LeanQbe.T.Module := swapModeVCb lk_sf_mode_v_cb_mut_no_proofgate
private def lk4fMut2ArenaMod : LeanQbe.T.Module := swapModeVCb lk_sf_mode_v_cb_mut_no_envpinned
private def lk4fDirectProbeMod : LeanQbe.T.Module :=
  { fns := lkSfFullMod.fns ++ lkSfModeVMutSrc_fns ++ lk4fSfMutProbeSrc_fns
    externs := [], exits := [] }

#guard (lk4fDirectProbeMod.fns.map Fn.name).eraseDups.length == lk4fDirectProbeMod.fns.length
#guard lk4fDirectProbeMod.fns.all Fn.noStackAlloc
#guard (PrintC.ppTModule lk4fDirectProbeMod).isOk
#guard (PrintC.ppTModule lk4fMut1ArenaMod).isOk
#guard (PrintC.ppTModule lk4fMut2ArenaMod).isOk

/-! ## 4. Concrete 4-Engine Runtime Positive & Negative Cross-Checks -/

private structure DirectCase where
  name : String
  stream : List UInt8
  mv : List UInt8
  whichCb : Nat
  expectFired : Bool

private def directCases : List DirectCase :=
  [ -- Positive: unmodified production `lk_sf_mode_v_cb` ACCEPTS valid safe+pinned `progCopyXor`
    { name := "prod_valid_copyXor_fires", stream := stDirectValid, mv := mvEvalMatch,
      whichCb := 0, expectFired := true }
    -- Attack 1a (`sorryAx` on trapping `progTrap`): prod REJECTS, Mutant 1 FIRES!
  , { name := "prod_sorryAx_progTrap_rejects", stream := stDirectSorryTrap, mv := mvEvalMatch,
      whichCb := 0, expectFired := false }
  , { name := "mut1_sorryAx_progTrap_fires", stream := stDirectSorryTrap, mv := mvEvalMatch,
      whichCb := 1, expectFired := true }
    -- Attack 1b (forged `axiom propext : False` on `progTrap`): prod REJECTS, Mutant 1 FIRES!
  , { name := "prod_forgedPropext_progTrap_rejects", stream := stDirectPropextTrap,
      mv := mvEvalMatch, whichCb := 0, expectFired := false }
  , { name := "mut1_forgedPropext_progTrap_fires", stream := stDirectPropextTrap,
      mv := mvEvalMatch, whichCb := 1, expectFired := true }
    -- Attack 2 (fake 0-axiom `evalWpLqb0 := Pair.mk 0 0` vs pin): prod REJECTS, Mutant 2 FIRES!
  , { name := "prod_unpinned_fakeEval_rejects", stream := stDirectValid, mv := mvEvalDistinct,
      whichCb := 0, expectFired := false }
  , { name := "mut2_unpinned_fakeEval_fires", stream := stDirectValid, mv := mvEvalDistinct,
      whichCb := 2, expectFired := true }
    -- Attack 3 (ill-typed `True.intro` for `CallSafeWithin progTrap`): prod REJECTS, Mut 3 FIRES!
  , { name := "prod_illTyped_trueIntro_progTrap_rejects", stream := streamDirectIllTypedTrap,
      mv := trustedMvRslPinned, whichCb := 0, expectFired := false }
  , { name := "mut3_illTyped_trueIntro_progTrap_fires", stream := streamDirectIllTypedTrap,
      mv := trustedMvRslPinned, whichCb := 3, expectFired := true } ]

private structure ArenaMutCase where
  name : String
  modTag : String
  stream : List UInt8
  mv : List UInt8
  expectAccept : Bool

private def arenaCases : List ArenaMutCase :=
  [ { name := "prod_valid_copyXor_accepts", modTag := "prod",
      stream := stArenaValid, mv := mvEvalMatch, expectAccept := true }
  , { name := "prod_sorryAx_rejects", modTag := "prod",
      stream := stArenaSorry, mv := mvEvalMatch, expectAccept := false }
  , { name := "mut1_sorryAx_fails_open", modTag := "mut1",
      stream := stArenaSorry, mv := mvEvalMatch, expectAccept := true }
  , { name := "prod_forgedPropext_rejects", modTag := "prod",
      stream := stArenaPropext, mv := mvEvalMatch, expectAccept := false }
  , { name := "mut1_forgedPropext_fails_open", modTag := "mut1",
      stream := stArenaPropext, mv := mvEvalMatch, expectAccept := true }
  , { name := "prod_fakeEvalWp_unpinned_rejects", modTag := "prod",
      stream := stArenaValid, mv := mvEvalDistinct, expectAccept := false }
  , { name := "mut2_fakeEvalWp_unpinned_fails_open", modTag := "mut2",
      stream := stArenaValid, mv := mvEvalDistinct, expectAccept := true } ]

private def mkArenaMem (slabBase : BitVec 64) (slabLen : Nat) (inBase : BitVec 64)
    (inBytes : List UInt8) (mvBase : BitVec 64) (mvBytes : List UInt8)
    (hitsBase : BitVec 64) : Mem 64 :=
  (((List.replicate slabLen (0 : UInt8)).At slabBase).union (inBytes.At inBase)).union
    (mvBytes.At mvBase) |>.union ((encodeU64LE 0xDEADBEEF).At hitsBase)

private def readU64Mem (m : Mem 64) (addr : BitVec 64) : Nat :=
  decodeU64LE ((List.range 8).map fun k => (m[addr + BitVec.ofNat 64 k]?).getD 0)

private def checkDirect (tag : String) (c : DirectCase) (rc : Nat) : IO Unit := do
  let exp := if c.expectFired then 1 else 0
  if rc != exp then
    throw (IO.userError s!"{tag}/{c.name}: expected {exp}, got {rc}")

private def checkArena (tag : String) (c : ArenaMutCase) (rc hits : Nat) : IO Unit := do
  if c.expectAccept then
    if rc != 0 || hits < 1 then
      throw (IO.userError s!"{tag}/{c.name}: expected rc=0 & hits>=1, got rc={rc} hits={hits}")
  else
    if rc == 0 || hits != 0 then
      throw (IO.userError s!"{tag}/{c.name}: expected rc!=0 & hits=0, got rc={rc} hits={hits}")

-- Engines 1 & 2: `FastInterp.RB64` (`unfused` & `fused`) on direct probe + arena mutants!
private def runRb64All (fused : Bool) : IO Unit := do
  let comp (tag : String) (m : LeanQbe.T.Module) :=
    match FastInterp.RB64.compileModuleRoOpt m 0x1000_0000 0x2000_0000 fused fused true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"RB64({tag},fused={fused}): {repr e}")
  let pDirect ← comp "direct" lk4fDirectProbeMod
  let pMut1 ← comp "mut1" lk4fMut1ArenaMod
  let pMut2 ← comp "mut2" lk4fMut2ArenaMod
  let slabAddr : Nat := 0x10000; let slabLen : Nat := 262144
  let inAddr : Nat := 0x80000; let mvAddr : Nat := 0xC0000; let hitsAddr : Nat := 0x4000
  for c in directCases do
    let mem0 := mkArenaMem (BitVec.ofNat 64 slabAddr) slabLen (BitVec.ofNat 64 inAddr) c.stream
      (BitVec.ofNat 64 mvAddr) c.mv (BitVec.ofNat 64 hitsAddr)
    let args : List UInt64 :=
      [ UInt64.ofNat slabAddr, UInt64.ofNat slabLen, UInt64.ofNat inAddr
      , UInt64.ofNat c.stream.length, UInt64.ofNat mvAddr, UInt64.ofNat c.whichCb ]
    match FastInterp.AVM.run pDirect 64000000
        (FastInterp.AVM.init pDirect "lk4f_sf_mut_direct_probe" args mem0) with
    | .done [rc] _ => checkDirect s!"RB64(fused={fused})" c rc.toNat
    | .done rs _ => throw (IO.userError s!"RB64(fused={fused})/{c.name}: bad rets {repr rs}")
    | .outOfFuel => throw (IO.userError s!"RB64(fused={fused})/{c.name}: outOfFuel")
    | .trap => throw (IO.userError s!"RB64(fused={fused})/{c.name}: trap")
  for c in arenaCases do
    let prog := if c.modTag == "mut1" then pMut1 else if c.modTag == "mut2" then pMut2 else pDirect
    let mem0 := mkArenaMem (BitVec.ofNat 64 slabAddr) slabLen (BitVec.ofNat 64 inAddr) c.stream
      (BitVec.ofNat 64 mvAddr) c.mv (BitVec.ofNat 64 hitsAddr)
    let args : List UInt64 :=
      [ UInt64.ofNat slabAddr, UInt64.ofNat slabLen, UInt64.ofNat inAddr
      , UInt64.ofNat c.stream.length, UInt64.ofNat mvAddr, UInt64.ofNat hitsAddr ]
    match FastInterp.AVM.run prog 64000000
        (FastInterp.AVM.init prog "lk_sf_check_arena_native" args mem0) with
    | .done [rc] memF =>
      checkArena s!"RB64(fused={fused})" c rc.toNat (readU64Mem memF (BitVec.ofNat 64 hitsAddr))
    | .done rs _ => throw (IO.userError s!"RB64(fused={fused})/{c.name}: bad rets {repr rs}")
    | .outOfFuel => throw (IO.userError s!"RB64(fused={fused})/{c.name}: outOfFuel")
    | .trap => throw (IO.userError s!"RB64(fused={fused})/{c.name}: trap")

#eval do
  runRb64All false
  runRb64All true

-- Engine 3: `FlatInterpRo` (`interpModuleRoFullAuto`) on ALL 9 direct cases + 7 arena cases!
#eval show IO Unit from do
  let slabAddr : BitVec 64 := 0x10000#64; let slabLen : Nat := 262144
  let inAddr : BitVec 64 := 0x80000#64; let mvAddr : BitVec 64 := 0xC0000#64
  let hitsAddr : BitVec 64 := 0x4000#64
  for c in directCases do
    let mem0 := mkArenaMem slabAddr slabLen inAddr c.stream mvAddr c.mv hitsAddr
    let args := (slabAddr, BitVec.ofNat 64 slabLen, inAddr, BitVec.ofNat 64 c.stream.length,
      mvAddr, BitVec.ofNat 64 c.whichCb, ())
    match interpModuleRoFullAuto lk4fDirectProbeMod 64000000 "lk4f_sf_mut_direct_probe"
        [i64, i64, i64, i64, i64, i64] [i64] args mem0 (base := 0x1000_0000#64) with
    | .ok (rc, ()) _ => checkDirect "FlatInterpRo" c rc.toNat
    | .ub => throw (IO.userError s!"FlatInterpRo/{c.name}: ub")
    | .outOfFuel => throw (IO.userError s!"FlatInterpRo/{c.name}: outOfFuel")
    | .exit f _ _ => throw (IO.userError s!"FlatInterpRo/{c.name}: exit {f}")
  for c in arenaCases do
    let m := if c.modTag == "mut1" then lk4fMut1ArenaMod
             else if c.modTag == "mut2" then lk4fMut2ArenaMod else lkSfFullMod
    let mem0 := mkArenaMem slabAddr slabLen inAddr c.stream mvAddr c.mv hitsAddr
    let args := (slabAddr, BitVec.ofNat 64 slabLen, inAddr, BitVec.ofNat 64 c.stream.length,
      mvAddr, hitsAddr, ())
    match interpModuleRoFullAuto m 64000000 "lk_sf_check_arena_native"
        [i64, i64, i64, i64, i64, i64] [i64] args mem0 (base := 0x1000_0000#64) with
    | .ok (rc, ()) memF => checkArena "FlatInterpRo" c rc.toNat (readU64Mem memF hitsAddr)
    | .ub => throw (IO.userError s!"FlatInterpRo/{c.name}: ub")
    | .outOfFuel => throw (IO.userError s!"FlatInterpRo/{c.name}: outOfFuel")
    | .exit f _ _ => throw (IO.userError s!"FlatInterpRo/{c.name}: exit {f}")

-- Engine 4: `PrintC` C99 (`-O2 -Wall -Wextra -Werror` + ASan/UBSan) on 9 direct + 7 arena cases!
private def bytesToCArray (name : String) (bs : List UInt8) : String :=
  s!"static const uint8_t {name}[{bs.length}] = \{" ++
  String.intercalate "," (bs.map fun b => toString b.toNat) ++ "};\n"

private def mkDirectAndProdAsanDriver : String :=
  let prodCases := arenaCases.filter fun c => c.modTag == "prod"
  let declsD := String.join (directCases.map fun c =>
    bytesToCArray s!"st_d_{c.name}" c.stream ++ bytesToCArray s!"mv_d_{c.name}" c.mv)
  let declsA := String.join (prodCases.map fun c =>
    bytesToCArray s!"st_a_{c.name}" c.stream ++ bytesToCArray s!"mv_a_{c.name}" c.mv)
  let checksD := String.join (directCases.map fun c =>
    let exp := if c.expectFired then "1ULL" else "0ULL"
    s!"  run_probe(\"{c.name}\", st_d_{c.name}, {c.stream.length}ULL, mv_d_{c.name}, " ++
    s!"{c.whichCb}ULL, {exp});\n")
  let checksA := String.join (prodCases.map fun c =>
    let expAcc := if c.expectAccept then "1" else "0"
    s!"  run_arena(\"{c.name}\", st_a_{c.name}, {c.stream.length}ULL, mv_a_{c.name}, {expAcc});\n")
  "#include <stdio.h>\n#include <stdint.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
  "#include \"lk4f_mut.h\"\n\nstatic uint64_t slab[32768];\n" ++ declsD ++ declsA ++ "\n" ++
  "static void run_probe(const char *nm, const uint8_t *st, uint64_t slen, const uint8_t *mv,\n" ++
  "    uint64_t which_cb, uint64_t exp) {\n" ++
  "  memset(slab, 0, sizeof(slab));\n" ++
  "  uint64_t rc = lk4f_sf_mut_direct_probe((uint64_t)(uintptr_t)slab, sizeof(slab),\n" ++
  "      (uint64_t)(uintptr_t)st, slen, (uint64_t)(uintptr_t)mv, which_cb);\n" ++
  "  if (rc != exp) { fprintf(stderr, \"FAIL %s rc=%llu exp=%llu\\n\", nm,\n" ++
  "      (unsigned long long)rc, (unsigned long long)exp); exit(1); }\n}\n\n" ++
  "static void run_arena(const char *nm, const uint8_t *st, uint64_t slen, const uint8_t *mv,\n" ++
  "    int exp_acc) {\n" ++
  "  memset(slab, 0, sizeof(slab));\n  uint64_t hits = 0xDEADBEEFULL;\n" ++
  "  uint64_t rc = lk_sf_check_arena_native((uint64_t)(uintptr_t)slab, sizeof(slab),\n" ++
  "      (uint64_t)(uintptr_t)st, slen, (uint64_t)(uintptr_t)mv, (uint64_t)(uintptr_t)&hits);\n" ++
  "  if (exp_acc) {\n    if (rc != 0ULL || hits < 1ULL) {\n" ++
  "      fprintf(stderr, \"FAIL %s rc=%llu hits=%llu\\n\", nm,\n" ++
  "          (unsigned long long)rc, (unsigned long long)hits); exit(1); }\n  } else {\n" ++
  "    if (rc == 0ULL || hits != 0ULL) {\n" ++
  "      fprintf(stderr, \"FAIL %s rc=%llu hits=%llu\\n\", nm,\n" ++
  "          (unsigned long long)rc, (unsigned long long)hits); exit(1); }\n  }\n}\n\n" ++
  "int main(void) {\n" ++ checksD ++ checksA ++
  "  printf(\"LK4F_SF_MUT_ASAN_OK\\n\");\n  return 0;\n}\n"

private def mkArenaAsanDriver (modTag : String) : String :=
  let cases := arenaCases.filter fun c => c.modTag == modTag
  let decls := String.join (cases.map fun c =>
    bytesToCArray s!"st_{c.name}" c.stream ++ bytesToCArray s!"mv_{c.name}" c.mv)
  let checks := String.join (cases.map fun c =>
    let expAcc := if c.expectAccept then "1" else "0"
    s!"  run_arena(\"{c.name}\", st_{c.name}, {c.stream.length}ULL, mv_{c.name}, {expAcc});\n")
  "#include <stdio.h>\n#include <stdint.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
  "#include \"lk4f_mut.h\"\n\nstatic uint64_t slab[32768];\n" ++ decls ++ "\n" ++
  "static void run_arena(const char *nm, const uint8_t *st, uint64_t slen, const uint8_t *mv,\n" ++
  "    int exp_acc) {\n" ++
  "  memset(slab, 0, sizeof(slab));\n  uint64_t hits = 0xDEADBEEFULL;\n" ++
  "  uint64_t rc = lk_sf_check_arena_native((uint64_t)(uintptr_t)slab, sizeof(slab),\n" ++
  "      (uint64_t)(uintptr_t)st, slen, (uint64_t)(uintptr_t)mv, (uint64_t)(uintptr_t)&hits);\n" ++
  "  if (exp_acc) {\n    if (rc != 0ULL || hits < 1ULL) {\n" ++
  "      fprintf(stderr, \"FAIL %s rc=%llu hits=%llu\\n\", nm,\n" ++
  "          (unsigned long long)rc, (unsigned long long)hits); exit(1); }\n  } else {\n" ++
  "    if (rc == 0ULL || hits != 0ULL) {\n" ++
  "      fprintf(stderr, \"FAIL %s rc=%llu hits=%llu\\n\", nm,\n" ++
  "          (unsigned long long)rc, (unsigned long long)hits); exit(1); }\n  }\n}\n\n" ++
  "int main(void) {\n" ++ checks ++ "  printf(\"LK4F_SF_MUT_ASAN_OK\\n\");\n  return 0;\n}\n"

private def runAsanBinary (tag : String) (m : LeanQbe.T.Module) (drv : String) : IO Unit := do
  let cc := match ← IO.getEnv "CC" with
    | some s => if !s.isEmpty then s else "gcc"
    | none => "gcc"
  let cSrc ← match PrintC.ppTModule m with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader m with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk4f_sf_mut_{tag}_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "lk4f_mut.h") hSrc
    IO.FS.writeFile (dir / "lk4f_mut.c") cSrc
    IO.FS.writeFile (dir / "driver.c") drv
    let bin := dir / "lk4f_sf_mut_asan"
    let cOut ← IO.Process.output
      { cmd := cc
      , args := #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
                 , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
                 , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
                 , (dir / "lk4f_mut.c").toString, (dir / "driver.c").toString
                 , "-o", bin.toString ] }
    if cOut.exitCode != 0 then
      throw (IO.userError s!"{cc}({tag}) failed:\n{cOut.stderr}\n{cOut.stdout}")
    let rOut ← IO.Process.output { cmd := bin.toString, args := #[] }
    if rOut.exitCode != 0 || !rOut.stdout.trimAscii.toString.endsWith "LK4F_SF_MUT_ASAN_OK" then
      throw (IO.userError s!"ASan({tag}) failed ({rOut.exitCode}):\n{rOut.stderr}\n{rOut.stdout}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

#eval show IO Unit from do
  let t1 ← IO.asTask (runAsanBinary "direct_prod" lk4fDirectProbeMod mkDirectAndProdAsanDriver)
  let t2 ← IO.asTask (runAsanBinary "mut1" lk4fMut1ArenaMod (mkArenaAsanDriver "mut1"))
  let t3 ← IO.asTask (runAsanBinary "mut2" lk4fMut2ArenaMod (mkArenaAsanDriver "mut2"))
  for t in [t1, t2, t3] do
    match t.get with
    | .ok () => pure ()
    | .error e => throw e

end LeanQbeTest.T.Lk4fSingleFileMutationTest
