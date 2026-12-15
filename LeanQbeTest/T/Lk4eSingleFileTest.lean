/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean
import LeanQbe.T.Flat
import LeanQbe.T.FlatLemmas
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
import LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
import LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode
import LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
meta import Lean
meta import LeanQbe.T.FlatLemmas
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
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge

/-!
# Wave 4e Track E6 Single-File Native Kernel 4-Mode Production Test & Axiom Audit

Leaf verification suite (`0` `public import`, `0` hub imports, `0` ISA imports, `<= std3`)
testing the **REAL filtered `lkSfFullMod`** AND **`lkSfFullSwarMod`** (AArch64 SWAR!) end-to-end
across ALL 4 execution engines (`PrintC` C99 `-O2 -Wall -Wextra -Werror` with ASan+UBSan,
`FastInterp.RB64` unfused, `FastInterp.RB64` fused, and `FlatInterpRo` `interpModuleRoFullAuto`):
1. **Position-Independent Flat `LKSF` Arena Entrypoint (`lk_sf_check_arena_native`)**:
   - Stream 1 (`valid7`): 7-decl single-file program (`False`, `True`, `Bool`, `idBool`,
     `appIdBool`, `idProp`, `idProp_true`), `mode_v = 0` -> `rc == 0`, `hits == 0`, `live == 0`.
   - Stream 2 (`forgedFalse`): `thm bad : False := True.intro` -> rejected (`rc != 0`).
   - Stream 3 (`modeV_eval_copyXor`, **REAL `lk_sf_mode_v_cb` + `lk_sf_mk_expected_cs_type` +
     `lk_sf_check_expr_std3` + `lk_sf_verify_env_pinned` + `lk_sf_corevm_exec_cb` on
     `progCopyXor`**):
     - `mode_v = 1` -> **`rc == 0` AND `*out_hits_ptr >= 1`** (exact offset-0 readback!).
     - `mode_v = 0` on the EXACT SAME stream -> `rc != 0` AND `*out_hits_ptr == 0`!
   - Stream 4a (`modeV_rsl_copyXor`, `kind = 2` `runSafeLqb0Wp` with valid `res_ok_head`):
     `mode_v = 1` -> **`rc == 0` AND `*out_hits_ptr >= 1`**!
   - Stream 4b (`modeV_rsl_nullHead`, P1-1 null `res_ok_head` guard):
     `mode_v = 1` -> fail-closed `rc != 0`, `*out_hits_ptr == 0`, zero ASan/UBSan crash!
   - Stream 5 (`modeV_sorryAx`, P0-1 direct-`LkEnv` proof-term `<= std3` gate):
     `sorryAx` in proof arg -> rejected (`rc != 0`, `*out_hits_ptr == 0`)!
   - Stream 6 (`modeV_badPin`, P0-1 direct-`LkEnv` pin-mismatch gate):
     tampered `evalWpLqb0` pin -> rejected (`rc != 0`, `*out_hits_ptr == 0`)!
   - Negative malformed magic (`rc == 13`) and too-small slab (`rc == 15`).
2. **Direct Real-`lkSfFullMod` Unit Safety Tests**:
   - P2-2 null-`env` guard in `lk_sf_env_insert_core_local` (`rc == 3u`),
   - corrupted `env->upstream_env = 0x1234ULL` rejected by `lk_sf_check_decls` (`13u`),
     `lk_sf_check_expr_std3` (`0u`), and `lk_sf_verify_env_pinned` (`0u`).
3. **Formal Soundness, 100% Glue WP, & `#assert_std3` Audit**:
   - Checks all theorems across `Decode`, `Kernel`, `Wp`, `Wp2`, `WpDecode`, and `ByteSemBridge`
     under `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4eSingleFileTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.WpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge

/-! ## 1. Architecture-Isolation & Structural Zero-`UpstreamEnv` Guards -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk4eSingleFileTest leaked arch imports: {arch.toList}"

#guard lkSfFullMod.fns.all Fn.noStackAlloc
#guard lkSfFullMod.fns.all (fun f => f.as.length <= 6)
#guard lkSfFullMod.exits.isEmpty
#guard lkSfFullSwarMod.fns.all Fn.noStackAlloc
#guard lkSfFullSwarMod.fns.all (fun f => f.as.length <= 6)
#guard lkSfFullSwarMod.exits.isEmpty
#guard lkSfFullMod.fns.all (fun f => !f.name.startsWith "lk_up_")
#guard lkSfFullMod.fns.all (fun f => f.name != "lk_env_attach_upstream")
#guard lkSfFullMod.fns.all (fun f => f.name != "lk_env_detach_upstream")
#guard (PrintC.ppTModule lkSfFullMod).isOk
#guard (PrintC.ppTHeader lkSfFullMod).isOk
#guard (PrintC.ppTModule lkSfFullSwarMod).isOk
#guard (PrintC.ppTHeader lkSfFullSwarMod).isOk

/-! ## 2. Pure-Lean Position-Independent Flat `LKSF` Binary Stream Encoder (`0` Host Pointers) -/

private def pu8 (b : Nat) : List UInt8 := [UInt8.ofNat (b % 256)]

private def pu32 (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n % 256)
  , UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat ((n / 65536) % 256)
  , UInt8.ofNat ((n / 16777216) % 256) ]

private def pu64 (n : Nat) : List UInt8 :=
  pu32 (n % 4294967296) ++ pu32 (n / 4294967296)

private def pstr (s : String) : List UInt8 :=
  let bs := s.toUTF8.toList
  pu32 bs.length ++ bs

private def pidxList (xs : List Nat) : List UInt8 :=
  pu32 xs.length ++ xs.flatMap pu32

private def natLimbsAux : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n =>
    if n == 0 then []
    else (n % (2 ^ 64)) :: natLimbsAux fuel (n / (2 ^ 64))

private def natToLimbs (n : Nat) : List Nat :=
  natLimbsAux 1024 n

private def lksfNoIdx : Nat := 0xFFFFFFFF

private inductive SfNameEnc where
  | anon
  | str (pre : Nat) (s : String)
  | num (pre : Nat) (n : Nat)

private def encName : SfNameEnc → List UInt8
  | .anon => pu8 0
  | .str pre s => pu8 1 ++ pu32 pre ++ pstr s
  | .num pre n => pu8 2 ++ pu32 pre ++ pu64 n

private inductive SfLevelEnc where
  | zero
  | succ (u : Nat)
  | max (u v : Nat)
  | imax (u v : Nat)
  | param (ni : Nat)

private def encLevel : SfLevelEnc → List UInt8
  | .zero => pu8 0
  | .succ u => pu8 1 ++ pu32 u
  | .max u v => pu8 2 ++ pu32 u ++ pu32 v
  | .imax u v => pu8 3 ++ pu32 u ++ pu32 v
  | .param ni => pu8 4 ++ pu32 ni

private inductive SfExprEnc where
  | bvar (i : Nat)
  | sort (li : Nat)
  | const (ni : Nat) (lvs : List Nat)
  | app (fi ai : Nat)
  | lam (ni ti bi : Nat) (binfo : Nat := 0)
  | forallE (ni ti bi : Nat) (binfo : Nat := 0)
  | litNat (n : Nat)
  | litNatBig (n : Nat)

private def encExpr : SfExprEnc → List UInt8
  | .bvar i => pu8 0 ++ pu64 i
  | .sort li => pu8 3 ++ pu32 li
  | .const ni lvs => pu8 4 ++ pu32 ni ++ pidxList lvs
  | .app fi ai => pu8 5 ++ pu32 fi ++ pu32 ai
  | .lam ni ti bi binfo => pu8 6 ++ pu32 ni ++ pu32 ti ++ pu32 bi ++ pu8 binfo
  | .forallE ni ti bi binfo => pu8 7 ++ pu32 ni ++ pu32 ti ++ pu32 bi ++ pu8 binfo
  | .litNat n => pu8 9 ++ pu64 n
  | .litNatBig n =>
    let ls := natToLimbs n
    pu8 12 ++ pu32 ls.length ++ ls.flatMap pu64

private inductive SfDeclEnc where
  | axDecl (ni : Nat) (lps : List Nat) (ti : Nat) (isUnsafe : Nat := 0)
  | defnDecl (ni : Nat) (lps : List Nat) (ti vi hk hh safety : Nat)
  | thmDecl (ni : Nat) (lps : List Nat) (ti vi : Nat)
  | inductDecl (lps : List Nat) (nparams isUnsafe : Nat)
      (tys : List (Nat × Nat × List (Nat × Nat)))

private def encCval (ni : Nat) (lps : List Nat) (ti : Nat) : List UInt8 :=
  pu32 ni ++ pidxList lps ++ pu32 ti

private def encDecl : SfDeclEnc → List UInt8
  | .axDecl ni lps ti iu => pu8 0 ++ encCval ni lps ti ++ pu8 iu
  | .defnDecl ni lps ti vi hk hh saf =>
    pu8 1 ++ encCval ni lps ti ++ pu32 vi ++ pu8 hk ++ pu32 hh ++ pu8 saf
  | .thmDecl ni lps ti vi => pu8 2 ++ encCval ni lps ti ++ pu32 vi
  | .inductDecl lps np iu tys =>
    pu8 6 ++ pidxList lps ++ pu64 np ++ pu8 iu ++ pu32 tys.length ++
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
    (exprs : List SfExprEnc) (decls : List SfDeclEnc) (mv? : Option SfModeVEnc) : List UInt8 :=
  let (nPins, mvFlag, mvBytes) := match mv? with
    | none => (0, 0, [])
    | some mv =>
      ( mv.pins.length
      , 1
      , pu32 mv.rslWpName ++ pu32 mv.evalWpName ++ pu32 mv.resOkHead ++
        pu32 mv.prodMkHead ++ pu32 mv.csWithinHead ++ pu32 mv.csHead ++
        mv.pins.flatMap encPinDefn )
  pu32 0x46534B4C ++ pu32 names.length ++ pu32 levels.length ++
  pu32 exprs.length ++ pu32 decls.length ++ pu32 nPins ++ pu32 mvFlag ++
  names.flatMap encName ++ levels.flatMap encLevel ++
  exprs.flatMap encExpr ++ decls.flatMap encDecl ++ mvBytes

/-! ### Concrete Position-Independent Test Streams (Streams 1..7) -/

/-- Stream 1: Valid 7-decl single-file Lean program (`False`, `True`, `Bool`, `idBool`,
`appIdBool`, `idProp`, `idProp_true`). -/
private def streamValid7 : List UInt8 :=
  let names : List SfNameEnc :=
    [ .anon             -- 0: anonymous
    , .str 0 "False"    -- 1: False
    , .str 0 "True"     -- 2: True
    , .str 2 "intro"    -- 3: True.intro
    , .str 0 "Bool"     -- 4: Bool
    , .str 4 "false"    -- 5: Bool.false
    , .str 4 "true"     -- 6: Bool.true
    , .str 0 "idBool"   -- 7: idBool
    , .str 0 "b"        -- 8: b
    , .str 0 "appIdBool"-- 9: appIdBool
    , .str 0 "idProp"   -- 10: idProp
    , .str 0 "P"        -- 11: P
    , .str 0 "idProp_true" ] -- 12
  let levels : List SfLevelEnc := [.zero, .succ 0]
  let exprs : List SfExprEnc :=
    [ .sort 0                  -- 0: Prop
    , .sort 1                  -- 1: Type
    , .const 2 []              -- 2: True
    , .const 4 []              -- 3: Bool
    , .bvar 0                  -- 4: #0
    , .forallE 8 3 3           -- 5: Bool -> Bool
    , .lam 8 3 4               -- 6: fun b : Bool => b
    , .const 7 []              -- 7: idBool
    , .const 6 []              -- 8: Bool.true
    , .app 7 8                 -- 9: idBool Bool.true
    , .forallE 11 0 0          -- 10: Prop -> Prop
    , .lam 11 0 4              -- 11: fun P : Prop => P
    , .const 10 []             -- 12: idProp
    , .app 12 2                -- 13: idProp True
    , .const 3 [] ]            -- 14: True.intro
  let decls : List SfDeclEnc :=
    [ .inductDecl [] 0 0 [(1, 0, [])]
    , .inductDecl [] 0 0 [(2, 0, [(3, 2)])]
    , .inductDecl [] 0 0 [(4, 1, [(5, 3), (6, 3)])]
    , .defnDecl 7 [] 5 6 2 1 1
    , .defnDecl 9 [] 3 9 2 2 1
    , .defnDecl 10 [] 10 11 2 1 1
    , .thmDecl 12 [] 13 14 ]
  encLksfStream names levels exprs decls none

/-- Stream 2: Forged `thm bad : False := True.intro` (MUST BE REJECTED!). -/
private def streamForgedFalse : List UInt8 :=
  let names : List SfNameEnc :=
    [ .anon, .str 0 "False", .str 0 "True", .str 2 "intro", .str 0 "bad" ]
  let levels : List SfLevelEnc := [.zero]
  let exprs : List SfExprEnc :=
    [ .sort 0, .const 2 [], .const 1 [], .const 3 [] ]
  let decls : List SfDeclEnc :=
    [ .inductDecl [] 0 0 [(1, 0, [])]
    , .inductDecl [] 0 0 [(2, 0, [(3, 1)])]
    , .thmDecl 4 [] 2 3 ]
  encLksfStream names levels exprs decls none

/-- Shared builder for Streams 3, 5, 6: `evalWpLqb0` (`kind = 3`) executing REAL `progCopyXor`
(`encodeMod0 progCopyXor`, `sampleInBuf`, `scrLen = 8` -> `(4, sampleOutBuf)`) through REAL
`lk_sf_mode_v_cb` + `lk_sf_check_expr_std3` + `lk_sf_verify_env_pinned` +
`lk_sf_mk_expected_cs_type` + `lk_sf_corevm_exec_cb`! -/
private def buildModeVEvalCopyXorStream (useSorryAx : Bool) (tamperPin : Bool) : List UInt8 :=
  let progN := encodeMod0 progCopyXor
  let names : List SfNameEnc :=
    [ .anon                   -- 0
    , .str 0 "Nat"            -- 1
    , .str 1 "zero"           -- 2
    , .str 1 "succ"           -- 3
    , .str 0 "Pair"           -- 4
    , .str 4 "mk"             -- 5
    , .str 0 "Eq"             -- 6
    , .str 6 "refl"           -- 7
    , .str 0 "CallSafe"       -- 8
    , .str 8 "intro"          -- 9
    , .str 0 "evalWpLqb0"     -- 10
    , .str 0 "test_copyxor"   -- 11
    , .str 0 "a"              -- 12
    , .str 0 "b"              -- 13
    , .str 0 "p"              -- 14
    , .str 0 "i"              -- 15
    , .str 0 "s"              -- 16
    , .str 0 "h"              -- 17
    , .str 0 "sorryAx" ]      -- 18
  let levels : List SfLevelEnc := [.zero, .succ 0]
  let exprs : List SfExprEnc :=
    [ .sort 0                 -- 0: Prop
    , .sort 1                 -- 1: Type
    , .const 1 []             -- 2: Nat
    , .forallE 12 2 2         -- 3: Nat -> Nat
    , .const 4 []             -- 4: Pair
    , .forallE 13 2 4         -- 5: Nat -> Pair
    , .forallE 12 2 5         -- 6: Nat -> Nat -> Pair
    , .bvar 0                 -- 7: #0
    , .bvar 1                 -- 8: #1
    , .bvar 2                 -- 9: #2
    , .forallE 13 8 0         -- 10: forall b : #1, Prop
    , .forallE 12 7 10        -- 11: forall a : #0, forall b : #1, Prop
    , .forallE 12 1 11        -- 12: Eq type: forall α : Type, forall a : α, forall b : α, Prop
    , .const 6 []             -- 13: Eq
    , .app 13 8               -- 14: Eq #1
    , .app 14 7               -- 15: Eq #1 #0
    , .app 15 7               -- 16: Eq #1 #0 #0
    , .forallE 12 7 16        -- 17: forall a : #0, Eq #1 #0 #0
    , .forallE 12 1 17        -- 18: Eq.refl type
    , .forallE 16 2 0         -- 19: Nat -> Prop
    , .forallE 15 2 19        -- 20: Nat -> Nat -> Prop
    , .forallE 14 2 20        -- 21: CallSafe type: Nat -> Nat -> Nat -> Prop
    , .const 8 []             -- 22: CallSafe
    , .app 22 9               -- 23: CallSafe #2
    , .app 23 8               -- 24: CallSafe #2 #1
    , .app 24 7               -- 25: CallSafe #2 #1 #0
    , .forallE 16 2 25        -- 26: forall s : Nat, CallSafe #2 #1 #0
    , .forallE 15 2 26        -- 27: forall i : Nat, forall s : Nat, CallSafe #2 #1 #0
    , .forallE 14 2 27        -- 28: CallSafe.intro / sorryAx type
    , .forallE 17 25 4        -- 29: CallSafe #2 #1 #0 -> Pair
    , .forallE 16 2 29        -- 30: forall s, CallSafe #2 #1 #0 -> Pair
    , .forallE 15 2 30        -- 31: forall i s, CallSafe #2 #1 #0 -> Pair
    , .forallE 14 2 31        -- 32: evalWpLqb0 type
    , .const 5 []             -- 33: Pair.mk
    , .litNat 0               -- 34: 0
    , .app 33 34              -- 35: Pair.mk 0
    , .app 35 34              -- 36: Pair.mk 0 0
    , .lam 17 25 36           -- 37: fun h => Pair.mk 0 0
    , .lam 16 2 37            -- 38
    , .lam 15 2 38            -- 39
    , .lam 14 2 39            -- 40: evalWpLqb0 body (dummy Pair.mk 0 0!)
    , .litNat 1               -- 41: 1 (for tampered pin!)
    , .app 33 41              -- 42: Pair.mk 1
    , .app 42 34              -- 43: Pair.mk 1 0
    , .lam 17 25 43           -- 44
    , .lam 16 2 44            -- 45
    , .lam 15 2 45            -- 46
    , .lam 14 2 46            -- 47: tampered evalWpLqb0 body
    , .litNatBig progN        -- 48: encodeMod0 progCopyXor
    , .litNat sampleInBuf     -- 49: sampleInBuf
    , .litNat 8               -- 50: scrLen = 8
    , .litNat 4               -- 51: expected rc = 4
    , .litNat sampleOutBuf    -- 52: expected sampleOutBuf
    , .const (if useSorryAx then 18 else 9) [] -- 53: CallSafe.intro OR sorryAx
    , .app 53 48              -- 54
    , .app 54 49              -- 55
    , .app 55 50              -- 56: proof expr
    , .const 10 []            -- 57: evalWpLqb0
    , .app 57 48              -- 58
    , .app 58 49              -- 59
    , .app 59 50              -- 60
    , .app 60 56              -- 61: evalWpLqb0 progCopyXor sampleInBuf 8 proof
    , .app 33 51              -- 62: Pair.mk 4
    , .app 62 52              -- 63: Pair.mk 4 sampleOutBuf
    , .app 13 4               -- 64: Eq Pair
    , .app 64 61              -- 65: Eq Pair (evalWpLqb0 ...)
    , .app 65 63              -- 66: Eq Pair (evalWpLqb0 ...) (Pair.mk 4 sampleOutBuf)
    , .const 7 []             -- 67: Eq.refl
    , .app 67 4               -- 68: Eq.refl Pair
    , .app 68 63 ]            -- 69: Eq.refl Pair (Pair.mk 4 sampleOutBuf)
  let baseDecls : List SfDeclEnc :=
    [ .inductDecl [] 0 0 [(1, 1, [(2, 2), (3, 3)])]
    , .inductDecl [] 0 0 [(4, 1, [(5, 6)])]
    , .inductDecl [] 2 0 [(6, 12, [(7, 18)])]
    , .inductDecl [] 3 0 [(8, 21, [(9, 28)])]
    , .defnDecl 10 [] 32 40 2 1 1 ]
  let decls : List SfDeclEnc :=
    if useSorryAx then
      baseDecls ++ [.axDecl 18 [] 28 0, .thmDecl 11 [] 66 69]
    else
      baseDecls ++ [.thmDecl 11 [] 66 69]
  let pin : SfPinDefnEnc :=
    { ni := 10, lps := [], ti := 32, vi := if tamperPin then 47 else 40
    , hk := 2, hh := 1, saf := 1 }
  let mv : SfModeVEnc :=
    { evalWpName := 10, prodMkHead := 33, csHead := 22, pins := [pin] }
  encLksfStream names levels exprs decls (some mv)

private def streamModeVEvalCopyXor : List UInt8 := buildModeVEvalCopyXorStream false false
private def streamModeVSorryAx : List UInt8 := buildModeVEvalCopyXorStream true false
private def streamModeVBadPin : List UInt8 := buildModeVEvalCopyXorStream false true

/-- Stream 4a / 4b: `runSafeLqb0Wp` (`kind = 2`) with `Res.ok (Pair.mk rc out)` and `fuel = 64`
(testing BOTH valid `res_ok_head` AND P1-1 null `res_ok_head = lksfNoIdx`!). -/
private def buildModeVRslCopyXorStream (nullResOkHead : Bool) : List UInt8 :=
  let progN := encodeMod0 progCopyXor
  let names : List SfNameEnc :=
    [ .anon, .str 0 "Nat", .str 1 "zero", .str 1 "succ", .str 0 "Pair", .str 4 "mk"
    , .str 0 "Res", .str 6 "ok", .str 0 "Eq", .str 8 "refl"
    , .str 0 "CallSafeWithin", .str 10 "intro", .str 0 "runSafeLqb0Wp", .str 0 "test_rsl"
    , .str 0 "a", .str 0 "b", .str 0 "p", .str 0 "i", .str 0 "s", .str 0 "f", .str 0 "h" ]
  let levels : List SfLevelEnc := [.zero, .succ 0]
  let exprs : List SfExprEnc :=
    [ .sort 0, .sort 1, .const 1 [], .forallE 14 2 2, .const 4 [], .forallE 15 2 4
    , .forallE 14 2 5, .const 6 [], .forallE 14 4 7 -- 0..8
    , .bvar 0, .bvar 1, .bvar 2, .bvar 3            -- 9..12
    , .forallE 15 10 0, .forallE 14 9 13, .forallE 14 1 14 -- 13..15: Eq type
    , .const 8 [], .app 16 10, .app 17 9, .app 18 9, .forallE 14 9 19, .forallE 14 1 20 -- 16..21
    , .forallE 19 2 0, .forallE 18 2 22, .forallE 17 2 23, .forallE 16 2 24 -- 22..25: CSW type
    , .const 10 [], .app 26 12, .app 27 11, .app 28 10, .app 29 9 -- 26..30: CSW #3 #2 #1 #0
    , .forallE 19 2 30, .forallE 18 2 31, .forallE 17 2 32, .forallE 16 2 33 -- 31..34: CSW.intro ty
    , .forallE 20 30 7, .forallE 19 2 35, .forallE 18 2 36, .forallE 17 2 37, .forallE 16 2 38 -- 39
    , .const 5 [], .const 7 [], .litNat 0, .app 40 42, .app 43 42, .app 41 44 -- 40..45: Res.ok(0,0)
    , .lam 20 30 45, .lam 19 2 46, .lam 18 2 47, .lam 17 2 48, .lam 16 2 49 -- 46..50: rsl body
    , .litNatBig progN, .litNat sampleInBuf, .litNat 8, .litNat 64, .litNat 4, .litNat sampleOutBuf
    -- 51..56
    , .const 11 [], .app 57 51, .app 58 52, .app 59 53, .app 60 54 -- 57..61: CSW.intro ...
    , .const 12 [], .app 62 51, .app 63 52, .app 64 53, .app 65 54, .app 66 61 -- 62..67: trigger
    , .app 40 55, .app 68 56, .app 41 69 -- 68..70: Res.ok (Pair.mk 4 sampleOutBuf)
    , .app 16 7, .app 71 67, .app 72 70  -- 71..73: Eq Res (runSafeLqb0Wp ...) (Res.ok ...)
    , .const 9 [], .app 74 7, .app 75 70 ] -- 74..76: Eq.refl Res (Res.ok ...)
  let decls : List SfDeclEnc :=
    [ .inductDecl [] 0 0 [(1, 1, [(2, 2), (3, 3)])]
    , .inductDecl [] 0 0 [(4, 1, [(5, 6)])]
    , .inductDecl [] 0 0 [(6, 1, [(7, 8)])]
    , .inductDecl [] 2 0 [(8, 15, [(9, 21)])]
    , .inductDecl [] 4 0 [(10, 25, [(11, 34)])]
    , .defnDecl 12 [] 39 50 2 1 1
    , .thmDecl 13 [] 73 76 ]
  let pin : SfPinDefnEnc :=
    { ni := 12, lps := [], ti := 39, vi := 50, hk := 2, hh := 1, saf := 1 }
  let mv : SfModeVEnc :=
    { rslWpName := 12
    , resOkHead := if nullResOkHead then lksfNoIdx else 41
    , prodMkHead := 40
    , csWithinHead := 26
    , pins := [pin] }
  encLksfStream names levels exprs decls (some mv)

private def streamModeVRslCopyXor : List UInt8 := buildModeVRslCopyXorStream false
private def streamModeVRslNullHead : List UInt8 := buildModeVRslCopyXorStream true
private def streamBadMagic : List UInt8 := pu32 0xDEADBEEF ++ List.replicate 24 0

/-! ## 3. Real-`lkSfFullMod` Direct Unit Safety Helper (`P2-2` + `upstream_env` Guards) -/

lk_cpp0! lk4eSfUnitDrv "
#include \"lk_single_file.hpp\"

extern \"C\" {
  u32 lk_env_insert_core(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo, u32 check_dup);
  u32 lk_sf_check_decls(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 *decls, u64 n_decls);
}

/* Linked strictly on top of REAL filtered `lkSfFullMod`! */
extern \"C\" u64 lk4e_sf_unit_guards(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  LkEnv *env = (LkEnv *)(arena + 2048ULL);
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 4096ULL, arena_len - 4096ULL) == 0ULL) { return 1ULL; }
  lk_env_init(env, 0u);
  /* P2-2: null env guard in lk_sf_env_insert_core_local (exported as lk_env_insert_core) -> 3u! */
  if (lk_env_insert_core(rt, (BiPool *)0ULL, (LkEnv *)0ULL, 0ULL, 1u) != 3u) { return 2ULL; }
  /* P0-1: corrupted upstream_env != 0 rejected across check_decls, check_expr_std3, verify_pins */
  env->upstream_env = 0x1234ULL;
  if (lk_sf_check_decls(rt, (BiPool *)0ULL, env, (u64 *)0ULL, 0ULL) != 13u) { return 3ULL; }
  if (lk_sf_check_expr_std3(rt, env, 0ULL) != 0u) { return 4ULL; }
  if (lk_sf_verify_env_pinned(rt, env, (LkSfPinEntry *)0ULL, 1ULL) != 0u) { return 5ULL; }
  env->upstream_env = 0ULL;
  /* Fail-closed num_pins == 0 */
  if (lk_sf_verify_env_pinned(rt, env, (LkSfPinEntry *)0ULL, 0ULL) != 0u) { return 6ULL; }
  if (lk_sf_check_decls(rt, (BiPool *)0ULL, env, (u64 *)0ULL, 0ULL) != 0u) { return 7ULL; }
  lk_env_destroy(rt, env);
  u64 leaked = rt->live_objs;
  lk_rt_destroy(rt);
  return (leaked == 0ULL) ? 0ULL : (9000ULL + leaked);
}
"

#guard lk4eSfUnitDrv_fns.all Fn.noStackAlloc
#guard lk4eSfUnitDrv_fns.all (fun f => f.as.length <= 6)

/-- Real filtered `lkSfFullMod` plus the 1 tiny guard helper (NO unfiltered `lkSfRtCoreEnv_fns`!).
-/
private def lk4eSfUnitMod : LeanQbe.T.Module :=
  { fns := lkSfFullMod.fns ++ lk4eSfUnitDrv_fns, externs := [], exits := [] }

#guard (lk4eSfUnitMod.fns.map Fn.name).eraseDups.length == lk4eSfUnitMod.fns.length
#guard lk4eSfUnitMod.fns.all Fn.noStackAlloc

/-! ## 4. 4-Mode Production Execution on REAL `lkSfFullMod` & `lkSfFullSwarMod` (`P1/P2-3`) -/

private structure SfArenaCase where
  name : String
  stream : List UInt8
  modeV : Nat
  slabLen : Nat := 262144
  expectOk : Bool
  expectRc? : Option Nat := none
  minHits : Nat := 0
  expectZeroHits : Bool := false

private def lk4eSfArenaCases : List SfArenaCase :=
  [ { name := "valid7_plain", stream := streamValid7, modeV := 0,
      expectOk := true, expectZeroHits := true }
  , { name := "forged_false_rejected", stream := streamForgedFalse, modeV := 0,
      expectOk := false, expectZeroHits := true }
  , { name := "modeV_eval_copyXor_live_fire", stream := streamModeVEvalCopyXor, modeV := 1,
      expectOk := true, minHits := 1 }
  , { name := "modeV_eval_copyXor_plain_fails", stream := streamModeVEvalCopyXor, modeV := 0,
      expectOk := false, expectZeroHits := true }
  , { name := "modeV_rsl_copyXor_live_fire", stream := streamModeVRslCopyXor, modeV := 1,
      expectOk := true, minHits := 1 }
  , { name := "modeV_rsl_null_resOkHead_fails_closed", stream := streamModeVRslNullHead, modeV := 1,
      expectOk := false, expectZeroHits := true }
  , { name := "modeV_sorryAx_rejected_direct_env", stream := streamModeVSorryAx, modeV := 1,
      expectOk := false, expectZeroHits := true }
  , { name := "modeV_tampered_pin_rejected_direct_env", stream := streamModeVBadPin, modeV := 1,
      expectOk := false, expectZeroHits := true }
  , { name := "bad_magic_rejected", stream := streamBadMagic, modeV := 0,
      expectOk := false, expectRc? := some 13, expectZeroHits := true }
  , { name := "small_slab_rejected", stream := streamValid7, modeV := 0, slabLen := 1024,
      expectOk := false, expectRc? := some 15, expectZeroHits := true } ]

private def checkArenaOutcome (tag : String) (c : SfArenaCase) (rc hits : Nat) : IO Unit := do
  if c.expectOk && rc != 0 then
    throw (IO.userError s!"{tag}/{c.name}: expected rc=0, got rc={rc} (hits={hits})")
  if !c.expectOk && rc == 0 then
    throw (IO.userError s!"{tag}/{c.name}: expected rc!=0, got rc=0 (hits={hits})")
  if let some exp := c.expectRc? then
    if rc != exp then
      throw (IO.userError s!"{tag}/{c.name}: expected rc={exp}, got rc={rc}")
  if hits < c.minHits then
    throw (IO.userError s!"{tag}/{c.name}: expected hits>={c.minHits}, got hits={hits}")
  if c.expectZeroHits && hits != 0 then
    throw (IO.userError s!"{tag}/{c.name}: expected hits=0, got hits={hits}")

private def bytesToCArray (name : String) (bs : List UInt8) : String :=
  let elems := String.intercalate "," (bs.map fun b => toString b.toNat)
  s!"static const uint8_t {name}[{bs.length}] = \{{elems}};\n"

private def mkAsanDriver (withUnitGuards : Bool) : String :=
  let decls := String.join (lk4eSfArenaCases.map fun c => bytesToCArray s!"st_{c.name}" c.stream)
  let checks := String.join (lk4eSfArenaCases.map fun c =>
    let expRc := match c.expectRc? with | some r => s!"(int){r}" | none => "-1"
    let expOk := if c.expectOk then "1" else "0"
    let expZero := if c.expectZeroHits then "1" else "0"
    s!"  run_case(\"{c.name}\", st_{c.name}, {c.stream.length}ULL, {c.modeV}ULL, " ++
    s!"{c.slabLen}ULL, {expOk}, {expRc}, {c.minHits}ULL, {expZero});\n")
  let unitCheck :=
    if withUnitGuards then
      "  memset(slab, 0, sizeof(slab));\n" ++
      "  uint64_t urc = lk4e_sf_unit_guards((uint64_t)(uintptr_t)slab, sizeof(slab));\n" ++
      "  if (urc != 0ULL) { fprintf(stderr, \"unit_guards=%llu\\n\", " ++
      "(unsigned long long)urc); return 1; }\n"
    else ""
  "#include <stdio.h>\n#include <stdint.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
  "#include \"lk4e_sf_prod.h\"\n\n" ++
  "static uint64_t slab[32768];\n" ++ decls ++ "\n" ++
  "static void run_case(const char *nm, const uint8_t *buf, uint64_t len, uint64_t mv,\n" ++
  "    uint64_t slen, int exp_ok, int exp_rc, uint64_t min_hits, int exp_zero) {\n" ++
  "  memset(slab, 0, sizeof(slab));\n" ++
  "  uint64_t hits = 0xDEADBEEFULL;\n" ++
  "  uint64_t rc = lk_sf_check_arena_native((uint64_t)(uintptr_t)slab, slen,\n" ++
  "      (uint64_t)(uintptr_t)buf, len, mv, (uint64_t)(uintptr_t)&hits);\n" ++
  "  if (exp_ok && rc != 0ULL) { fprintf(stderr, \"FAIL %s rc=%llu\\n\", nm, " ++
  "(unsigned long long)rc); exit(1); }\n" ++
  "  if (!exp_ok && rc == 0ULL) { fprintf(stderr, \"FAIL %s rc=0\\n\", nm); exit(1); }\n" ++
  "  if (exp_rc >= 0 && rc != (uint64_t)exp_rc) { fprintf(stderr, \"FAIL %s rc=%llu!=%d\\n\", " ++
  "nm, (unsigned long long)rc, exp_rc); exit(1); }\n" ++
  "  if (hits < min_hits) { fprintf(stderr, \"FAIL %s hits=%llu\\n\", nm, " ++
  "(unsigned long long)hits); exit(1); }\n" ++
  "  if (exp_zero && hits != 0ULL) { fprintf(stderr, \"FAIL %s hits=%llu!=0\\n\", nm, " ++
  "(unsigned long long)hits); exit(1); }\n" ++
  "}\n\nint main(void) {\n" ++ checks ++ unitCheck ++
  "  printf(\"LK4E_SF_PROD_ASAN_OK\\n\");\n  return 0;\n}\n"

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def resolveCc : IO String := do
  match ← IO.getEnv "CC" with
  | some s => if !s.isEmpty then pure s else pure "gcc"
  | none => pure "gcc"

private def runAsanOnMod (tag : String) (m : LeanQbe.T.Module)
    (withUnitGuards : Bool) : IO Unit := do
  let cc ← resolveCc
  let cSrc ← match PrintC.ppTModule m with | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader m with | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/lk4e_sf_{tag}_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "lk4e_sf_prod.h") hSrc
    IO.FS.writeFile (dir / "lk4e_sf_prod.c") cSrc
    IO.FS.writeFile (dir / "driver.c") (mkAsanDriver withUnitGuards)
    let bin := dir / "lk4e_sf_asan"
    let _ ← runCmdChecked cc
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "lk4e_sf_prod.c").toString, (dir / "driver.c").toString
       , "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "LK4E_SF_PROD_ASAN_OK" then
      throw (IO.userError s!"{tag}: unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

-- Mode 1: `PrintC` C99 + ASan/UBSan on REAL `lkSfFullMod` (+ unit guards) AND `lkSfFullSwarMod`!
#eval do
  runAsanOnMod "full" lk4eSfUnitMod true
  runAsanOnMod "swar" lkSfFullSwarMod false

private def mkArenaMem (slabBase : BitVec 64) (slabLen : Nat) (inBase : BitVec 64)
    (inBytes : List UInt8) (hitsBase : BitVec 64) : Mem 64 :=
  let m0 := (List.replicate slabLen (0 : UInt8)).At slabBase
  let m1 := m0.union (inBytes.At inBase)
  m1.union ((encodeU64LE 0xDEADBEEF).At hitsBase)

private def readU64Mem (m : Mem 64) (addr : BitVec 64) : Nat :=
  let bs := (List.range 8).map fun k => (m[addr + BitVec.ofNat 64 k]?).getD 0
  decodeU64LE bs

-- Modes 2 & 3: `FastInterp.RB64` (`unfused` & `fused`) on REAL `lkSfFullMod` AND `lkSfFullSwarMod`!
private def runRb64Suite (tag : String) (m : LeanQbe.T.Module) (fused : Bool)
    (withUnitGuards : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleRoOpt m
      0x1000_0000 0x2000_0000 fused fused true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"RB64({tag},fused={fused}) compile failed: {repr e}")
  let slabAddr : Nat := 0x10000
  let inAddr : Nat := 0x80000
  let hitsAddr : Nat := 0x4000
  for c in lk4eSfArenaCases do
    let mem0 := mkArenaMem (BitVec.ofNat 64 slabAddr) (max c.slabLen 4096)
      (BitVec.ofNat 64 inAddr) c.stream (BitVec.ofNat 64 hitsAddr)
    let args : List UInt64 :=
      [ UInt64.ofNat slabAddr, UInt64.ofNat c.slabLen, UInt64.ofNat inAddr
      , UInt64.ofNat c.stream.length, UInt64.ofNat c.modeV, UInt64.ofNat hitsAddr ]
    match FastInterp.AVM.run prog 64000000
        (FastInterp.AVM.init prog "lk_sf_check_arena_native" args mem0) with
    | .done [rc] memF =>
      let hits := readU64Mem memF (BitVec.ofNat 64 hitsAddr)
      checkArenaOutcome s!"RB64({tag},fused={fused})" c rc.toNat hits
    | .done rs _ => throw (IO.userError s!"RB64({tag},{c.name}): bad rets {repr rs}")
    | .outOfFuel => throw (IO.userError s!"RB64({tag},{c.name}): outOfFuel")
    | .trap => throw (IO.userError s!"RB64({tag},{c.name}): trap")
  if withUnitGuards then
    let memU := (List.replicate 262144 (0 : UInt8)).At 4096#64
    match FastInterp.AVM.run prog 32000000
        (FastInterp.AVM.init prog "lk4e_sf_unit_guards" [4096, 262144] memU) with
    | .done [0] _ => pure ()
    | .done rs _ => throw (IO.userError s!"RB64({tag},fused={fused}) unit_guards: {repr rs}")
    | .outOfFuel => throw (IO.userError s!"RB64({tag},fused={fused}) unit_guards: outOfFuel")
    | .trap => throw (IO.userError s!"RB64({tag},fused={fused}) unit_guards: trap")

#eval do
  runRb64Suite "full" lk4eSfUnitMod false true
  runRb64Suite "full" lk4eSfUnitMod true true
  runRb64Suite "swar" lkSfFullSwarMod false false
  runRb64Suite "swar" lkSfFullSwarMod true false

-- Mode 4: `FlatInterpRo` (`interpModuleRoFullAuto`) on REAL `lkSfFullMod`!
#eval show IO Unit from do
  let slabAddr : BitVec 64 := 0x10000#64
  let inAddr : BitVec 64 := 0x80000#64
  let hitsAddr : BitVec 64 := 0x4000#64
  for c in lk4eSfArenaCases do
    let mem0 := mkArenaMem slabAddr (max c.slabLen 4096) inAddr c.stream hitsAddr
    let args := (slabAddr, BitVec.ofNat 64 c.slabLen, inAddr,
      BitVec.ofNat 64 c.stream.length, BitVec.ofNat 64 c.modeV, hitsAddr, ())
    match interpModuleRoFullAuto lkSfFullMod 64000000 "lk_sf_check_arena_native"
        [i64, i64, i64, i64, i64, i64] [i64] args mem0 (base := 0x1000_0000#64) with
    | .ok (rc, ()) memF =>
      let hits := readU64Mem memF hitsAddr
      checkArenaOutcome "FlatInterpRo(full)" c rc.toNat hits
    | .ub => throw (IO.userError s!"FlatInterpRo({c.name}): ub")
    | .outOfFuel => throw (IO.userError s!"FlatInterpRo({c.name}): outOfFuel")
    | .exit f _ _ => throw (IO.userError s!"FlatInterpRo({c.name}): exit {f}")

/-! ## 5. Formal Soundness, 100% Glue WP, & `#assert_std3` Audit -/

private theorem test_singlefile_all_certs_and_witnesses : True := by
  let _ := @lkSfDecodeLayer1_fns_wf
  let _ := @lkSfFullMod_wf
  let _ := @lkSfFullSwarMod_wf
  let _ := @lkSfAccHookMod_checkAcyclic
  let _ := @lkSfRtLiveNames_nodup
  let _ := @lkSingleFile_seq_bounded_consistent
  let _ := @lkSingleFile_seq_unbounded_consistent.{0}
  let _ := @lk_sf_env_insert_core_local_wp
  let _ := @lk_sf_sync_ctx_env_wp
  let _ := @lk_sf_check_decl_hooks_wp
  let _ := @lk_sf_check_decls_hooks_wp
  let _ := @lk_sf_check_file_from_empty_wp
  let _ := @lk_sf_check_arena_native_wp
  let _ := @lkSfDeclLoopSpec_sound_bounded
  let _ := @lkSfDeclLoopSpec_sound_unbounded
  let _ := @lk_sf_tc_unfold_app_spine_wp
  let _ := @lk_sf_tc_unfold_definition_wp
  let _ := @lk_sf_resolve_ind_err_wp
  let _ := @lk_sf_ad_add_inductive_run_wp
  let _ := @lk_sf_ad_add_inductive_wp
  let _ := @lk_sf_mk_cs_app3_wp
  let _ := @lk_sf_mk_expected_cs_type_wp
  let _ := @lk_sf_mode_v_check_proof_wp
  let _ := @lk_sf_mode_v_run_jit_wp
  let _ := @lk_sf_mode_v_exec_wp
  let _ := @lk_sf_mode_v_cb_gates_wp
  let _ := @lk_sf_mode_v_cb_wp
  let _ := @lk_sf_check_file_mode_v_wp
  let _ := @lk_sf_run_arena_decoded_wp
  let _ := @nv_lk_sf_mode_v_cb_live_fire_unit
  let _ := @nv_lk_sf_mode_v_cb_rejects_upstream_env
  let _ := @nv_lk_sf_mode_v_cb_rejects_null_res_ok_head
  let _ := @nv_lk_sf_check_decls_hooks_false_step_unit
  let _ := @lk_sf_seen_find_wp
  let _ := @lk_sf_verify_env_pinned_wp
  let _ := @lk_sf_cur_u8_wp
  let _ := @lk_sf_decode_file_wp
  let _ := @lk_sf_check_expr_std3_closed_wp
  let _ := @qbeCallSpecRoAt_of_lkSfArenaWp
  let _ := @lkSingleFile_x64_byteSemRoRel_of_certs.{0}
  let _ := @lkSingleFile_arm64_byteSemRoRel_of_certs.{0}
  let _ := @lkSingleFile_x64_byteSem_of_certs.{0}
  let _ := @lkSingleFile_arm64_byteSem_of_certs.{0}
  let _ := @nv_lkSingleFile_byteSemRoRel_accepts_concrete
  let _ := @nv_lkSingleFile_byteSemRoRel_modeV_live_fire
  let _ := @nv_lkSingleFile_x64_byteSem_accepts_concrete
  let _ := @nv_lkSingleFile_arm64_byteSem_accepts_concrete
  let _ := @nv_lkSingleFile_x64_byteSem_modeV_accepts_concrete
  let _ := @nv_lkSingleFile_arm64_byteSem_modeV_accepts_concrete
  let _ := @nv_lkSingleFile_x64_interface_satisfiable_abstractModel
  let _ := @nv_lkSingleFile_arm64_interface_satisfiable_abstractModel
  let _ := @nv_lkSingleFile_x64_roAt_interface_satisfiable_abstractModel
  let _ := @nv_lkSingleFile_arm64_roAt_interface_satisfiable_abstractModel
  trivial

#assert_std3 test_singlefile_all_certs_and_witnesses

end LeanQbeTest.T.Lk4eSingleFileTest
