/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.ExprMap
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
public import LeanQbe.T.Examples.LeanKernel.Env.CertSegs
public import LeanQbe.T.Examples.LeanKernel.Env.Cert
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineCert
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Complete `TypeChecker/State` Query/Delta WPs & Closed `333`-Function `ModuleOk`

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`)
completion of `TypeChecker/EngineWpState.lean`:
1. `6` `Env/WhnfLit` string/name/const/spine helpers (`lk_str_eq_u64_le`, `lk_name_is_str1`,
   `lk_name_is_nat_op`, `lk_mk_ascii_str_u64`, `lk_mk_const_str1`, `lk_apply_rev_args`).
2. All remaining `15` `TypeChecker/State.lean` constant/name/literal/level/delta/structure
   functions (`100%` = `35/35` zero-`callInd` `State.lean` functions with `EngineProofs` +
   `EngineWpState`).
3. Closed `333`-function acyclic `ModuleOk` (`lkTcStateFullCertMod_moduleOk`,
   `lkTcStateFullCertUnit`), master `LkTcStateFullWpCert`, concrete non-vacuity witnesses, and
   `#assert_std3` axiom audit.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Env.Decl LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
open LeanQbe.T.Examples.LeanKernel.Env.Environment LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineCert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.EngineWpState2 leaked arch imports: {arch.toList}"

private theorem dec_scalar_one (rt : BitVec 64) (m0 : Mem 64) (P : Post [i32])
    (hp : P (0#32, ()) m0) : lkCps lkDecCoreSpec (rt, 1#64, ()) P m0 := by
  right; dsimp only [lkDecNonFreeSpec]
  rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]; exact hp

private theorem region_split_byte1 {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hpos : 1 ≤ n) (hfit : n ≤ 2 ^ 64) (hm : (region p n ⋆ F) m) :
    ∃ old : BitVec 8, (cell (t := i8) p old ⋆ region (p + 1#64) (n - 1) ⋆ F) m := by
  have h1 := region_split_r (n1 := 1) (n2 := n - 1) (n := n) (by omega) hfit hm
  obtain ⟨old, h2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx) h1)
  exact ⟨old, by fperm h2⟩

private theorem bytes_snoc1 {p : BitVec 64} {bs : List UInt8} {b : BitVec 8}
    (hfit : bs.length + 1 ≤ 2 ^ 64) :
    (bytes p bs ⋆ cell (t := i8) (p + BitVec.ofNat 64 bs.length) b) =
      bytes p (bs ++ [b.toNat.toUInt8]) := by
  rw [EngineWpState.cell_i8_eq_bytes]; unfold bytes
  exact (eq_append_At p bs [b.toNat.toUInt8] (by simpa using hfit)).symm

/-! ## 1. `Env/WhnfLit` String, Name, Constant, & Rev-Args Helpers (`6` fns) -/

public section

/-- Expected byte `i` of a little-endian `(w0, w1)` 16-byte string pattern. -/
@[expose] def lkU64LeWant (i w0 w1 : BitVec 64) : BitVec 32 :=
  if i.ult 8#64 then ((w0 >>> ((i <<< 3#64).toNat % 64)) &&& 255#64).setWidth 32
  else ((w1 >>> (((i - 8#64) <<< 3#64).toNat % 64)) &&& 255#64).setWidth 32

@[expose] def lkStrEqU64LeLoop (s len w0 w1 : BitVec 64) (i : Nat) :
    Nat → Post [i32] → Mem 64 → Prop
  | 0, Q, m => Q (1#32, ()) m
  | rem + 1, Q, m =>
    let iv := BitVec.ofNat 64 i
    lkCps lkStringByteAtSpec (s, iv, ()) (fun (b, ()) m1 =>
      if b ≠ lkU64LeWant iv w0 w1 then Q (0#32, ()) m1
      else lkStrEqU64LeLoop s len w0 w1 (i + 1) rem Q m1) m

@[expose] def lkStrEqU64LeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (s, len, w0, w1, ()) m Q _ =>
    lkCps lkStringSizeSpec (s, ()) (fun (sz, ()) m1 =>
      if sz ≠ len + 1#64 then Q (0#32, ()) m1
      else lkStrEqU64LeLoop s len w0 w1 0 len.toNat Q m1) m

@[expose] def lkNameIsStr1Spec : Spec [i64, i64, i64] [i32] :=
  fun (nm, len, w0, ()) m Q _ =>
    if (nm &&& 1#64) ≠ 0#64 then Q (0#32, ()) m
    else lkCps lkObjTagSpec (nm, ()) (fun (t, ()) m1 =>
      if t ≠ 1#32 then Q (0#32, ()) m1
      else lkCps lkCtorGetSpec (nm, 0#32, ()) (fun (pre, ()) m2 =>
        if (pre &&& 1#64) = 0#64 then Q (0#32, ()) m2
        else lkCps lkCtorGetSpec (nm, 1#32, ()) (fun (s, ()) =>
          lkCps lkStrEqU64LeSpec (s, len, w0, 0#64, ()) Q) m2) m1) m

/-- Exact dispatch table of all `16` `Nat.*` names recognized by `lk_name_is_nat_op`. -/
@[expose] def lkNatOpTable : List (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32) :=
  [ (4#64, 0x0000000063637573#64, 0#64, 1#32)
  , (3#64, 0x0000000000646461#64, 0#64, 2#32)
  , (3#64, 0x0000000000627573#64, 0#64, 3#32)
  , (3#64, 0x00000000006C756D#64, 0#64, 4#32)
  , (3#64, 0x0000000000766964#64, 0#64, 5#32)
  , (3#64, 0x0000000000646F6D#64, 0#64, 6#32)
  , (3#64, 0x0000000000646367#64, 0#64, 7#32)
  , (3#64, 0x0000000000776F70#64, 0#64, 8#32)
  , (3#64, 0x0000000000716562#64, 0#64, 9#32)
  , (3#64, 0x0000000000656C62#64, 0#64, 10#32)
  , (4#64, 0x00000000646E616C#64, 0#64, 11#32)
  , (3#64, 0x0000000000726F6C#64, 0#64, 12#32)
  , (3#64, 0x0000000000726F78#64, 0#64, 13#32)
  , (9#64, 0x66654C7466696873#64, 0x74#64, 14#32)
  , (10#64, 0x6769527466696873#64, 0x7468#64, 15#32)
  , (4#64, 0x000000006F72657A#64, 0#64, 16#32) ]

/-- Chained string-pattern match returning the first matching code or `0#32`. -/
@[expose] def lkStrMatchChain (s : BitVec 64) :
    List (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32) → Post [i32] → Mem 64 → Prop
  | [], Q, m => Q (0#32, ()) m
  | (len, w0, w1, code) :: rest, Q, m =>
    lkCps lkStrEqU64LeSpec (s, len, w0, w1, ()) (fun (r, ()) m1 =>
      if r ≠ 0#32 then Q (code, ()) m1 else lkStrMatchChain s rest Q m1) m

@[expose] def lkNameIsNatOpSpec : Spec [i64] [i32] :=
  fun (nm, ()) m Q _ =>
    if (nm &&& 1#64) ≠ 0#64 then Q (0#32, ()) m
    else lkCps lkObjTagSpec (nm, ()) (fun (t, ()) m1 =>
      if t ≠ 1#32 then Q (0#32, ()) m1
      else lkCps lkCtorGetSpec (nm, 0#32, ()) (fun (pre, ()) =>
        lkCps lkNameIsStr1Spec (pre, 3#64, 0x000000000074614E#64, ()) (fun (isN, ()) m3 =>
          if isN = 0#32 then Q (0#32, ()) m3
          else lkCps lkCtorGetSpec (nm, 1#32, ()) (fun (s, ()) =>
            lkStrMatchChain s lkNatOpTable Q) m3)) m1) m

/-- Pure byte unpacking for `lk_mk_ascii_str_u64` (`len ≤ 8`). -/
@[expose] def lkAsciiPackedBytes (len : Nat) (w : BitVec 64) : List UInt8 :=
  (List.range len).map fun i => ((w >>> (i * 8)) &&& 255#64).toNat.toUInt8

@[expose] def lkMkAsciiStrU64Spec : Spec [i64, i64, i64] [i64] :=
  fun (rt, len, w, ()) m Q _ =>
    len.toNat ≤ 8 ∧
    let sz := len + 1#64
    let total := 32 + sz.toNat
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs total →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 → Q (0#64, ()) m1) ∧
      (∀ p m1,
        (∃ (regs1 : List RegionEntry) (cap1 : Nat),
          SameRegionsGeom regs regs1 ∧ p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧
          isTaggedScalar p = false ∧ total ≤ cap1 ∧ cap1 = allocCap total ∧ live p = none ∧
          (MultiHeapInv rt regs1 (live.insert p cap1) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p lkStrHdr ⋆
           cell64 (p + 8#64) sz ⋆ cell64 (p + 16#64) sz ⋆ cell64 (p + 24#64) len ⋆
           bytes (p + 32#64) (lkAsciiPackedBytes len.toNat w ++ [0]) ⋆
           region (p + BitVec.ofNat 64 total) (cap1 - total) ⋆ R) m1) →
        Q (p, ()) m1)

@[expose] def lkMkConstStr1Spec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, len, w, us, ()) m Q _ =>
    lkCps lkMkAsciiStrU64Spec (rt, len, w, ()) (fun (s, ()) m1 =>
      if s = 0#64 then lkCps lkDecCoreSpec (rt, us, ()) (fun _ m2 => Q (0#64, ()) m2) m1
      else lkCps lkNameMkStrSpec (rt, 1#64, s, ()) (fun (nm, ()) m2 =>
        if nm = 0#64 then lkCps lkDecCoreSpec (rt, us, ()) (fun _ m3 => Q (0#64, ()) m3) m2
        else lkCps lkExprMkConstSpec (rt, nm, us, ()) Q m2) m1) m

@[expose] def lkApplyRevArgsLoop (rt revArgs : BitVec 64) :
    Nat → BitVec 64 → Post [i64] → Mem 64 → Prop
  | 0, cur, Q, m => Q (cur, ()) m
  | rem + 1, cur, Q, m =>
    ∃ (arg : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (revArgs + BitVec.ofNat 64 (rem * 8)) arg ⋆ R) m ∧
      lkCps lkIncSpec (arg, ()) (fun () =>
      lkCps lkExprMkAppSpec (rt, cur, arg, ()) (fun (nxt, ()) m2 =>
        if nxt = 0#64 then Q (0#64, ()) m2
        else lkApplyRevArgsLoop rt revArgs rem nxt Q m2)) m

@[expose] def lkApplyRevArgsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, fnOwned, revArgs, k, ()) m Q _ =>
    k.toNat < 2 ^ 61 ∧ lkApplyRevArgsLoop rt revArgs k.toNat fnOwned Q m

end

private theorem lkStrEqU64LeLoop_mono {s len w0 w1 : BitVec 64} {Q1 Q2 : Post [i32]}
    (himp : ∀ r m, Q1 r m → Q2 r m) :
    ∀ {i rem : Nat} {m : Mem 64},
      lkStrEqU64LeLoop s len w0 w1 i rem Q1 m → lkStrEqU64LeLoop s len w0 w1 i rem Q2 m
  | _, 0, _, h => himp _ _ h
  | i, rem + 1, m, h => lkCps_mono lkStringByteAtSpec_mono h fun (b, ()) m1 h1 => by
      dsimp only at h1 ⊢
      by_cases hne : b ≠ lkU64LeWant (BitVec.ofNat 64 i) w0 w1
      · rw [ite_eq_left hne] at h1 ⊢; exact himp _ _ h1
      · rw [ite_eq_right hne] at h1 ⊢; exact lkStrEqU64LeLoop_mono himp h1

private theorem lkStrEqU64LeSpec_mono : SpecMono lkStrEqU64LeSpec := by
  rintro ⟨s, len, w0, w1, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkStrEqU64LeSpec] at h ⊢
  refine lkCps_mono lkStringSizeSpec_mono h fun (sz, ()) m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hne : sz ≠ len + 1#64
  · rw [ite_eq_left hne] at h1 ⊢; exact himp _ _ h1
  · rw [ite_eq_right hne] at h1 ⊢; exact lkStrEqU64LeLoop_mono himp h1

private theorem lkNameIsStr1Spec_mono : SpecMono lkNameIsStr1Spec := by
  rintro ⟨nm, len, w0, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkNameIsStr1Spec] at h ⊢
  by_cases hsc : (nm &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hsc] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hsc] at h ⊢
    refine lkCps_mono lkObjTagSpec_mono h fun (t, ()) m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases ht : t ≠ 1#32
    · rw [ite_eq_left ht] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right ht] at h1 ⊢
      refine lkCps_mono lkCtorGetSpec_mono h1 fun (pre, ()) m2 h2 => ?_; dsimp only at h2 ⊢
      by_cases hp : (pre &&& 1#64) = 0#64
      · rw [ite_eq_left hp] at h2 ⊢; exact himp _ _ h2
      · rw [ite_eq_right hp] at h2 ⊢
        exact lkCps_mono lkCtorGetSpec_mono h2 fun (s, ()) _ h3 =>
          lkCps_mono lkStrEqU64LeSpec_mono h3 himp

private theorem lkStrMatchChain_mono {s : BitVec 64} {Q1 Q2 : Post [i32]}
    (himp : ∀ r m, Q1 r m → Q2 r m) :
    ∀ {tbl : List (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32)} {m : Mem 64},
      lkStrMatchChain s tbl Q1 m → lkStrMatchChain s tbl Q2 m
  | [], _, h => himp _ _ h
  | (_, _, _, _) :: _, _, h =>
    lkCps_mono lkStrEqU64LeSpec_mono h fun (r, ()) m1 h1 => by
      dsimp only at h1 ⊢
      by_cases hne : r ≠ 0#32
      · rw [ite_eq_left hne] at h1 ⊢; exact himp _ _ h1
      · rw [ite_eq_right hne] at h1 ⊢; exact lkStrMatchChain_mono himp h1

private theorem lkNameIsNatOpSpec_mono : SpecMono lkNameIsNatOpSpec := by
  rintro ⟨nm, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkNameIsNatOpSpec] at h ⊢
  by_cases hsc : (nm &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hsc] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hsc] at h ⊢
    refine lkCps_mono lkObjTagSpec_mono h fun (t, ()) m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases ht : t ≠ 1#32
    · rw [ite_eq_left ht] at h1 ⊢; exact himp _ _ h1
    · rw [ite_eq_right ht] at h1 ⊢
      refine lkCps_mono lkCtorGetSpec_mono h1 fun (pre, ()) _ h2 =>
        lkCps_mono lkNameIsStr1Spec_mono h2 fun (isN, ()) m3 h3 => ?_; dsimp only at h3 ⊢
      by_cases hn : isN = 0#32
      · rw [ite_eq_left hn] at h3 ⊢; exact himp _ _ h3
      · rw [ite_eq_right hn] at h3 ⊢
        exact lkCps_mono lkCtorGetSpec_mono h3 fun (s, ()) _ h4 => lkStrMatchChain_mono himp h4

private theorem lkMkAsciiStrU64Spec_mono : SpecMono lkMkAsciiStrU64Spec := by
  rintro ⟨rt, len, w, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hle, regs, live, rm, R, hm, hOom, hOk⟩ himp
  exact ⟨hle, regs, live, rm, R, hm, fun m1 ho hm1 => himp _ _ (hOom m1 ho hm1),
    fun p m1 hp => himp _ _ (hOk p m1 hp)⟩

private theorem lkApplyRevArgsLoop_mono {rt ra : BitVec 64} {Q1 Q2 : Post [i64]}
    (himp : ∀ r m, Q1 r m → Q2 r m) :
    ∀ {rem : Nat} {cur : BitVec 64} {m : Mem 64},
      lkApplyRevArgsLoop rt ra rem cur Q1 m → lkApplyRevArgsLoop rt ra rem cur Q2 m
  | 0, _, _, h => himp _ _ h
  | rem + 1, cur, m, ⟨arg, R, hm, hInc⟩ =>
    ⟨arg, R, hm, lkCps_mono lkIncSpec_mono hInc fun () _ hApp =>
      lkCps_mono lkExprMkAppSpec_mono hApp fun (nxt, ()) m2 hbr => by
        dsimp only at hbr ⊢
        by_cases h0 : nxt = 0#64
        · rw [ite_eq_left h0] at hbr ⊢; exact himp _ _ hbr
        · rw [ite_eq_right h0] at hbr ⊢; exact lkApplyRevArgsLoop_mono himp hbr⟩

private theorem lkApplyRevArgsSpec_mono : SpecMono lkApplyRevArgsSpec :=
  fun _ _ _ _ _ _ ⟨hk, hl⟩ himp => ⟨hk, lkApplyRevArgsLoop_mono himp hl⟩

private theorem wp_str_match_step {Γ : Env} {Q : Post [i32]} {X : XPost} {m : Mem 64}
    {s len w0 w1 : BitVec 64} {code : BitVec 32}
    {rest : List (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32)}
    {k : Expr Val Cont [i32]}
    (hStr : Γ.Has "lk_str_eq_u64_le" lkStrEqU64LeSpec)
    (h : lkStrMatchChain s ((len, w0, w1, code) :: rest) Q m)
    (hRest : ∀ m1, lkStrMatchChain s rest Q m1 → wp Γ Q X k m1) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_str_eq_u64_le"
      (Arg.var s, Arg.imm len, Arg.imm w0, Arg.imm w1, PUnit.unit)
      fun p => .let_ (Op.mk (.cmp .ne i32 .bool (by decide))
        (Arg.var p.fst, Arg.imm 0#32, PUnit.unit))
        fun p1 => .jnz (Arg.var p1.fst) (.ret (Arg.imm code, PUnit.unit)) k) m := by
  refine wp_call_m hStr lkStrEqU64LeSpec_mono h fun (r, ()) m1 h1 => ?_
  dsimp only at h1
  by_cases hr : r ≠ 0#32
  · rw [ite_eq_left hr] at h1; sym => fsteps
  · rw [ite_eq_right hr] at h1
    have hr0 : r = 0#32 := Decidable.of_not_not hr; subst hr0
    have hk := hRest m1 h1
    sym => fsteps; ftactic => exact hk

public section

theorem lk_str_eq_u64_le_wp (Γ : Env)
    (hSz : Γ.Has "lk_string_size" lkStringSizeSpec)
    (hAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec) :
    ∀ xs m Q X, lkStrEqU64LeSpec xs m Q X → Func.wp Γ lk_str_eq_u64_le.body xs m Q X := by
  dsimp [lk_str_eq_u64_le]; rintro ⟨s, len, w0, w1, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_str_eq_u64_le_body; dsimp only [lkStrEqU64LeSpec] at hspec
  refine wp_call_m hSz lkStringSizeSpec_mono hspec fun (sz, ()) m1 h1 => ?_; dsimp only at h1
  by_cases hne : sz ≠ len + 1#64
  · rw [ite_eq_left hne] at h1; sym => fsteps
  · rw [ite_eq_right hne] at h1
    have hszEq : sz = len + 1#64 := Decidable.of_not_not hne; subst hszEq
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64]) (α := BitVec 64)
        (fun i => (i, ())) (fun i => len.toNat - i.toNat) (fun i => i.toNat ≤ len.toNat)
        (fun i m2 => lkStrEqU64LeLoop s len w0 w1 i.toNat (len.toNat - i.toNat) Q m2) emp
        (fun _L hL => hL 0#64 m1 (Nat.zero_le _) (by simpa [sep_emp] using h1))
        fun _L i m2 hile hInv ih => ?_
      rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
      by_cases hilt : i.toNat < len.toNat
      · have hult : i.ult len = true := by simp [BitVec.ult, hilt]
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hrem : len.toNat - i.toNat = (len.toNat - (i.toNat + 1)) + 1 := by omega
        rw [hrem] at hInv; unfold lkStrEqU64LeLoop at hInv
        rw [show BitVec.ofNat 64 i.toNat = i by simp] at hInv
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jw, ⟨⟩⟩ ⟨hJw, _⟩; dsimp only [Blocks.get] at hJw
          have hStep : _Jw (lkU64LeWant i w0 w1, ()) m2 := by
            apply hJw
            refine wp_call_m hAt lkStringByteAtSpec_mono hInv fun (b, ()) m3 h3 => ?_
            dsimp only at h3
            by_cases hbn : b ≠ lkU64LeWant i w0 w1
            · rw [ite_eq_left hbn] at h3; clear ih; sym => fsteps
            · rw [ite_eq_right hbn] at h3
              have hbeq : b = lkU64LeWant i w0 w1 := Decidable.of_not_not hbn; subst hbeq
              have hgo := ih (i + 1#64) m3 (by rw [hi1]; omega) (by rw [hi1]; omega)
                (by rw [sep_emp, hi1]; exact h3)
              clear ih; sym => fsteps
          clear ih hJw
          cases h8 : i.ult 8#64
          · simp only [lkU64LeWant, h8, Bool.false_eq_true, ↓reduceIte] at hStep
            sym => fsteps
          · simp only [lkU64LeWant, h8, ↓reduceIte] at hStep
            sym => fsteps
      · have hult : i.ult len = false := by simp [BitVec.ult, hilt]
        rw [show len.toNat - i.toNat = 0 by omega] at hInv; unfold lkStrEqU64LeLoop at hInv
        clear ih; sym => fsteps

theorem lk_name_is_str1_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStr : Γ.Has "lk_str_eq_u64_le" lkStrEqU64LeSpec) :
    ∀ xs m Q X, lkNameIsStr1Spec xs m Q X → Func.wp Γ lk_name_is_str1.body xs m Q X := by
  dsimp [lk_name_is_str1]; rintro ⟨nm, len, w0, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_name_is_str1_body; dsimp only [lkNameIsStr1Spec] at hspec
  by_cases hsc : (nm &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hsc] at hspec; sym => fsteps
  · rw [ite_eq_right hsc] at hspec
    have hsc0 : (nm &&& 1#64) = 0#64 := Decidable.of_not_not hsc
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hTag lkObjTagSpec_mono hspec fun (t, ()) _ h1 => ?_; dsimp only at h1
      by_cases ht : t ≠ 1#32
      · rw [ite_eq_left ht] at h1; sym => fsteps
      · rw [ite_eq_right ht] at h1; have ht1 : t = 1#32 := Decidable.of_not_not ht; subst ht1
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hGet lkCtorGetSpec_mono h1 fun (pre, ()) _ h2 => ?_; dsimp only at h2
          by_cases hp : (pre &&& 1#64) = 0#64
          · rw [ite_eq_left hp] at h2; sym => fsteps
          · rw [ite_eq_right hp] at h2
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hGet lkCtorGetSpec_mono h2 fun (s, ()) _ h3 => ?_
              apply wp_call_of_spec; apply hStr; exact h3

theorem lk_name_is_nat_op_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStr1 : Γ.Has "lk_name_is_str1" lkNameIsStr1Spec)
    (hStr : Γ.Has "lk_str_eq_u64_le" lkStrEqU64LeSpec) :
    ∀ xs m Q X, lkNameIsNatOpSpec xs m Q X → Func.wp Γ lk_name_is_nat_op.body xs m Q X := by
  dsimp [lk_name_is_nat_op]; rintro ⟨nm, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_name_is_nat_op_body; dsimp only [lkNameIsNatOpSpec] at hspec
  by_cases hsc : (nm &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hsc] at hspec; sym => fsteps
  · rw [ite_eq_right hsc] at hspec
    have hsc0 : (nm &&& 1#64) = 0#64 := Decidable.of_not_not hsc
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hTag lkObjTagSpec_mono hspec fun (t, ()) _ h1 => ?_; dsimp only at h1
      by_cases ht : t ≠ 1#32
      · rw [ite_eq_left ht] at h1; sym => fsteps
      · rw [ite_eq_right ht] at h1; have ht1 : t = 1#32 := Decidable.of_not_not ht; subst ht1
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hGet lkCtorGetSpec_mono h1 fun (pre, ()) _ h2 => ?_
          refine wp_call_m hStr1 lkNameIsStr1Spec_mono h2 fun (isN, ()) _ h3 => ?_
          dsimp only at h3
          by_cases hn : isN = 0#32
          · rw [ite_eq_left hn] at h3; subst hn; sym => fsteps
          · rw [ite_eq_right hn] at h3
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hGet lkCtorGetSpec_mono h3 fun (s, ()) _ h => ?_
              unfold lkNatOpTable at h
              refine wp_str_match_step hStr h fun _ h => wp_str_match_step hStr h fun _ h =>
                wp_str_match_step hStr h fun _ h => wp_str_match_step hStr h fun _ h =>
                wp_str_match_step hStr h fun _ h => wp_str_match_step hStr h fun _ h =>
                wp_str_match_step hStr h fun _ h => wp_str_match_step hStr h fun _ h =>
                wp_str_match_step hStr h fun _ h => wp_str_match_step hStr h fun _ h =>
                wp_str_match_step hStr h fun _ h => wp_str_match_step hStr h fun _ h =>
                wp_str_match_step hStr h fun _ h => wp_str_match_step hStr h fun _ h =>
                wp_str_match_step hStr h fun _ h => wp_str_match_step hStr h fun _ h => by
                  unfold lkStrMatchChain at h; sym => fsteps

theorem lk_mk_ascii_str_u64_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_string" lkAllocStringRegionSpec) :
    ∀ xs m Q X, lkMkAsciiStrU64Spec xs m Q X → Func.wp Γ lk_mk_ascii_str_u64.body xs m Q X := by
  dsimp [lk_mk_ascii_str_u64]
  rintro ⟨rt, len, w, ⟨⟩⟩ m Q X ⟨hle8, regs, live, rm, R, hm, hOom, hOk⟩
  unfold Func.wp lk_mk_ascii_str_u64_body
  have hsz : (len + 1#64).toNat = len.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocStringRegionSpec]
    have hne0 : (len + 1 : BitVec 64) ≠ 0#64 := fun hz => by
      have := congrArg BitVec.toNat hz; change (len + 1#64).toNat = 0 at this; rw [hsz] at this
      omega
    have hcond : ¬ ((len + 1 : BitVec 64) = 0#64 ∨ (len + 1 : BitVec 64).toNat <
        (len + 1 : BitVec 64).toNat ∨ 0x10000000 < (len + 1 : BitVec 64).toNat) := by
      rintro (h | h | h); exact hne0 h; omega
      change 0x10000000 < (len + 1#64).toNat at h; rw [hsz] at h; omega
    rw [ite_eq_right hcond]
    refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
    rcases hres with ⟨rfl, hoom, hm1⟩ |
        ⟨regs1, cap1, hgeom, hpNe, hpAl, hpNs, htot, hcapAc, hpFit, hnone, hm1⟩
    · have hq := hOom m1 hoom hm1; clear hOom hOk; sym => fsteps
    clear hOom
    rw [show (len + 1 : BitVec 64) = len + 1#64 from rfl] at hm1
    rw [hsz, show len.toNat + 1 - 1 = len.toNat by omega] at hm1
    have hSub : p + 32#64 + (len + 1#64) - 1#64 = p + 32#64 + len := by bv_omega
    have hEnd : p + 32#64 + (len + 1#64) = p + BitVec.ofNat 64 (32 + (len + 1#64).toNat) := by
      rw [BitVec.add_assoc, hsz, show (32#64 : BitVec 64) + (len + 1#64) =
        BitVec.ofNat 64 (32 + (len.toNat + 1)) by bv_omega]
    rw [hSub, hEnd] at hm1
    let F0 := MultiHeapInv rt regs1 (AllocMap.insert live p cap1) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p lkStrHdr ⋆
      cell64 (p + 8#64) (len + 1#64) ⋆ cell64 (p + 16#64) (len + 1#64) ⋆
      cell64 (p + 24#64) len ⋆ cell (t := i8) (p + 32#64 + len) 0#8 ⋆
      region (p + BitVec.ofNat 64 (32 + (len + 1#64).toNat))
        (cap1 - (32 + (len + 1#64).toNat)) ⋆ R
    have hm1' : (bytes (p + 32#64) (lkAsciiPackedBytes 0 w) ⋆
        region (p + 32#64 + BitVec.ofNat 64 0) (len.toNat - 0) ⋆ F0) m1 := by
      have hbn : bytes (p + 32#64) (lkAsciiPackedBytes 0 w) = emp := by
        simp [lkAsciiPackedBytes, bytes_nil]
      rw [hbn, emp_sep, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero]
      dsimp only [F0]; rw [hsz]; framecalc using hm1
    clear hm1; sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64]) (α := BitVec 64)
        (fun i => (i, ())) (fun i => len.toNat - i.toNat) (fun i => i.toNat ≤ len.toNat)
        (fun i m2 =>
          (bytes (p + 32#64) (lkAsciiPackedBytes i.toNat w) ⋆
           region (p + 32#64 + i) (len.toNat - i.toNat) ⋆ F0) m2) emp
        (fun _L hL => hL 0#64 m1 (Nat.zero_le _) (by rw [sep_emp]; exact hm1'))
        fun _L i m2 hile hInv ih => ?_
      rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
      by_cases hilt : i.toNat < len.toNat
      · have hult : i.ult len = true := by simp [BitVec.ult, hilt]
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        obtain ⟨oldB, hmSplit⟩ := region_split_byte1 (p := p + 32#64 + i) (m := m2)
          (n := len.toNat - i.toNat) (F := bytes (p + 32#64) (lkAsciiPackedBytes i.toNat w) ⋆ F0)
          (by omega) (by omega) (by framecalc using hInv)
        clear hInv
        sym =>
          fsteps
          · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
          · ftactic => rw [show (i + 1 : BitVec 64) = i + 1#64 from rfl, hi1]; omega
          · ftactic =>
              rename_i hm3
              have h3 : (i <<< (3 : BitVec 64)).toNat = i.toNat * 8 := by
                rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
                  show (3 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq,
                  show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
              have hsh : ((w >>> (i <<< (3 : BitVec 64))) &&& 255#64).setWidth 8 =
                  ((w >>> (i.toNat * 8)) &&& 255#64).setWidth 8 := by
                rw [BitVec.ushiftRight_eq', h3]
              have hshM : ((w >>> ((i <<< (3 : BitVec 64)).toNat % 64)) &&& 255#64).setWidth 8 =
                  ((w >>> (i <<< (3 : BitVec 64))) &&& 255#64).setWidth 8 := by
                rw [Nat.mod_eq_of_lt (by omega : (i <<< (3 : BitVec 64)).toNat < 64), h3, hsh]
              have hpack : lkAsciiPackedBytes (i.toNat + 1) w =
                  lkAsciiPackedBytes i.toNat w ++
                    [(((w >>> (i <<< (3 : BitVec 64))) &&& 255#64).setWidth 8).toNat.toUInt8] := by
                unfold lkAsciiPackedBytes
                rw [List.range_succ, List.map_append, List.map_singleton, hsh]; congr 2
                have hlt : ((w >>> (i.toNat * 8)) &&& 255#64).toNat < 256 := by
                  rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
              have hsn := bytes_snoc1 (p := p + 32#64) (bs := lkAsciiPackedBytes i.toNat w)
                (b := ((w >>> (i <<< (3 : BitVec 64))) &&& 255#64).setWidth 8)
                (by simp [lkAsciiPackedBytes]; omega)
              rw [show (lkAsciiPackedBytes i.toNat w).length = i.toNat by simp [lkAsciiPackedBytes],
                show BitVec.ofNat 64 i.toNat = i by simp] at hsn
              change (cell (t := i8) (p + 32#64 + i)
                  (((w >>> ((i <<< (3 : BitVec 64)).toNat % 64)) &&& 255#64).setWidth 8) ⋆
                (region (p + 32#64 + i + 1#64) (len.toNat - i.toNat - 1) ⋆
                  (bytes (p + 32#64) (lkAsciiPackedBytes i.toNat w) ⋆ F0))) _ at hm3
              rw [hshM] at hm3; rw [sep_emp, show (i + 1 : BitVec 64) = i + 1#64 from rfl,
                hi1, hpack, ← hsn,
                show len.toNat - (i.toNat + 1) = len.toNat - i.toNat - 1 by omega,
                ← BitVec.add_assoc]; framecalc using hm3
      · have hult : i.ult len = false := by simp [BitVec.ult, hilt]
        have hiEq : i = len := BitVec.eq_of_toNat_eq (by omega)
        rw [hiEq, Nat.sub_self, region_zero, sep_emp] at hInv; dsimp only [F0] at hInv
        clear ih; sym => fsteps; ftactic =>
          rename_i m3 hm3
          have hsn0 := bytes_snoc1 (p := p + 32#64) (bs := lkAsciiPackedBytes len.toNat w)
            (b := 0#8) (by simp [lkAsciiPackedBytes]; omega)
          rw [show (lkAsciiPackedBytes len.toNat w).length = len.toNat by simp [lkAsciiPackedBytes],
            show BitVec.ofNat 64 len.toNat = len by simp,
            show (0#8 : BitVec 8).toNat.toUInt8 = (0 : UInt8) from rfl] at hsn0
          exact ⟨regs1, cap1, hgeom, hpNe, hpAl, hpNs, htot, hcapAc, hnone,
            by rw [← hsn0]; framecalc using hm3⟩

theorem lk_mk_const_str1_wp (Γ : Env)
    (hAsc : Γ.Has "lk_mk_ascii_str_u64" lkMkAsciiStrU64Spec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAnon : Γ.Has "lk_name_anon" lkNameAnonSpec)
    (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstSpec) :
    ∀ xs m Q X, lkMkConstStr1Spec xs m Q X → Func.wp Γ lk_mk_const_str1.body xs m Q X := by
  dsimp [lk_mk_const_str1]; rintro ⟨rt, len, w, us, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_mk_const_str1_body; dsimp only [lkMkConstStr1Spec] at hspec
  refine wp_call_m hAsc lkMkAsciiStrU64Spec_mono hspec fun (s, ()) _ h1 => ?_; dsimp only at h1
  by_cases hs : s = 0#64
  · rw [ite_eq_left hs] at h1; subst hs
    sym => fsteps_nogrp; ftactic =>
      exact wp_call_m hDec lkDecCoreSpec_mono h1 fun _ _ h => by sym => fsteps
  · rw [ite_eq_right hs] at h1
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hAnon; dsimp only [vals, Arg.val, lkNameAnonSpec]
      refine wp_call_m hMkStr lkNameMkStrSpec_mono h1 fun (nm, ()) _ h2 => ?_; dsimp only at h2
      by_cases hnm : nm = 0#64
      · rw [ite_eq_left hnm] at h2; subst hnm
        sym => fsteps_nogrp; ftactic =>
          exact wp_call_m hDec lkDecCoreSpec_mono h2 fun _ _ h => by sym => fsteps
      · rw [ite_eq_right hnm] at h2
        sym => fsteps_nogrp; ftactic => apply wp_call_of_spec; apply hMkConst; exact h2

theorem lk_apply_rev_args_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec) :
    ∀ xs m Q X, lkApplyRevArgsSpec xs m Q X → Func.wp Γ lk_apply_rev_args.body xs m Q X := by
  dsimp [lk_apply_rev_args]; rintro ⟨rt, fnOwned, revArgs, k, ⟨⟩⟩ m Q X ⟨hkLt, hLoop⟩
  unfold Func.wp lk_apply_rev_args_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
      (fun s => (s.1, s.2, ())) (fun s => s.2.toNat) (fun s => s.2.toNat ≤ k.toNat)
      (fun s m1 => lkApplyRevArgsLoop rt revArgs s.2.toNat s.1 Q m1) emp
      (fun _L hL => hL (fnOwned, k) m (Nat.le_refl _) (by simpa [sep_emp] using hLoop))
      fun _L ⟨cur, i⟩ m1 hile hInv ih => ?_
    rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
    by_cases hpos : 0 < i.toNat
    · have hult : (0#64 : BitVec 64).ult i = true := by simp [BitVec.ult, hpos]
      have him1 : (i - 1#64).toNat = i.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
          show (1#64 : BitVec 64).toNat = 1 from rfl]
      have hsucc : i.toNat = (i.toNat - 1) + 1 := by omega
      rw [hsucc] at hInv; unfold lkApplyRevArgsLoop at hInv
      rcases hInv with ⟨arg, R, hmA, hIncPre⟩
      have hm8 : (i - 1#64) * 8#64 = BitVec.ofNat 64 ((i.toNat - 1) * 8) := by
        rw [← him1]; exact bv64_mul_eq (i - 1#64) 8 (by decide) (by omega)
      rw [← hm8] at hmA
      sym => fsteps; ftactic =>
        refine wp_call_m hInc lkIncSpec_mono hIncPre fun () _ hAppPre => ?_
        refine wp_call_m hApp lkExprMkAppSpec_mono hAppPre fun (nxt, ()) m3 hbr => ?_
        dsimp only at hbr
        by_cases h0 : nxt = 0#64
        · rw [ite_eq_left h0] at hbr; subst h0; clear ih; sym => fsteps
        · rw [ite_eq_right h0] at hbr
          have hgo := ih (nxt, i - 1#64) m3 (by dsimp only; omega) (by dsimp only; omega)
            (by rw [sep_emp, him1]; exact hbr)
          clear ih; sym => fsteps
    · have hult : (0#64 : BitVec 64).ult i = false := by simp [BitVec.ult, hpos]
      rw [show i.toNat = 0 by omega] at hInv; unfold lkApplyRevArgsLoop at hInv
      clear ih; sym => fsteps

/-! ## 2. `TypeChecker/State` Constant / Name / Literal / Level Queries (`8` fns) -/

@[expose] def lkTcMkDontCareSpec : Spec [i64] [i64] :=
  fun (rt, ()) m Q _ => lkCps lkMkConstStr1Spec (rt, 8#64, 0x65726163746E6F64#64, 1#64, ()) Q m

@[expose] def lkTcIsEagerReduceSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    lkCps lkExprGetAppNumArgsSpec (e, ()) (fun (n, ()) m1 =>
      if n ≠ 2#64 then Q (0#32, ()) m1
      else lkCps lkExprGetAppFnSpec (e, ()) (fun (fn, ()) =>
        lkCps lkObjTagSpec (fn, ()) (fun (t, ()) m3 =>
          if t ≠ 4#32 then Q (0#32, ()) m3
          else lkCps lkCtorGetSpec (fn, 0#32, ()) (fun (nm, ()) m4 =>
            if (nm &&& 1#64) ≠ 0#64 then Q (0#32, ()) m4
            else lkCps lkObjTagSpec (nm, ()) (fun (tn, ()) m5 =>
              if tn ≠ 1#32 then Q (0#32, ()) m5
              else lkCps lkCtorGetSpec (nm, 0#32, ()) (fun (pre, ()) m6 =>
                if (pre &&& 1#64) = 0#64 then Q (0#32, ()) m6
                else lkCps lkCtorGetSpec (nm, 1#32, ()) (fun (s, ()) =>
                  lkCps lkStrEqU64LeSpec
                    (s, 11#64, 0x6465527265676165#64, 0x0000000000656375#64, ()) Q)
                  m6) m5) m4) m3)) m1) m

@[expose] def lkTcIsBoolTrueSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    lkCps lkObjTagSpec (e, ()) (fun (t, ()) m1 =>
      if t ≠ 4#32 then Q (0#32, ()) m1
      else lkCps lkCtorGetSpec (e, 0#32, ()) (fun (nm, ()) m2 =>
        if (nm &&& 1#64) ≠ 0#64 then Q (0#32, ()) m2
        else lkCps lkObjTagSpec (nm, ()) (fun (tn, ()) m3 =>
          if tn ≠ 1#32 then Q (0#32, ()) m3
          else lkCps lkCtorGetSpec (nm, 0#32, ()) (fun (pre, ()) =>
            lkCps lkNameIsStr1Spec (pre, 4#64, 0x000000006C6F6F42#64, ()) (fun (isB, ()) m5 =>
              if isB = 0#32 then Q (0#32, ()) m5
              else lkCps lkCtorGetSpec (nm, 1#32, ()) (fun (s, ()) =>
                lkCps lkStrEqU64LeSpec (s, 4#64, 0x0000000065757274#64, 0#64, ()) Q)
                m5)) m3) m2) m1) m

@[expose] def lkQuotNameTable : List (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32) :=
  [ (2#64, 0x0000000000006B6D#64, 0#64, 1#32)
  , (4#64, 0x000000007466696C#64, 0#64, 2#32)
  , (3#64, 0x0000000000646E69#64, 0#64, 3#32) ]

@[expose] def lkTcIsQuotNameSpec : Spec [i64] [i32] :=
  fun (nm, ()) m Q _ =>
    if (nm &&& 1#64) ≠ 0#64 then Q (0#32, ()) m
    else lkCps lkObjTagSpec (nm, ()) (fun (t, ()) m1 =>
      if t ≠ 1#32 then Q (0#32, ()) m1
      else lkCps lkCtorGetSpec (nm, 0#32, ()) (fun (pre, ()) =>
        lkCps lkNameIsStr1Spec (pre, 4#64, 0x00000000746F7551#64, ()) (fun (isQ, ()) m3 =>
          if isQ = 0#32 then Q (0#32, ()) m3
          else lkCps lkCtorGetSpec (nm, 1#32, ()) (fun (s, ()) =>
            lkStrMatchChain s lkQuotNameTable Q) m3)) m1) m

@[expose] def lkTcIsNatZeroSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    lkCps lkObjTagSpec (e, ()) (fun (t, ()) m1 =>
      if t = 9#32 then
        lkCps lkCtorGetSpec (e, 0#32, ()) (fun (lit, ()) =>
          lkCps lkObjTagSpec (lit, ()) (fun (lt, ()) m3 =>
            if lt = 0#32 then
              lkCps lkCtorGetSpec (lit, 0#32, ()) (fun (v, ()) m4 =>
                Q (if v = 1#64 then 1#32 else 0#32, ()) m4) m3
            else Q (0#32, ()) m3)) m1
      else if t = 4#32 then
        lkCps lkCtorGetSpec (e, 0#32, ()) (fun (nm, ()) =>
          lkCps lkNameIsNatOpSpec (nm, ()) (fun (op, ()) m3 =>
            if op = 16#32 then
              lkCps lkCtorGetSpec (e, 1#32, ()) (fun (us, ()) m4 =>
                Q (if (us &&& 1#64) ≠ 0#64 then 1#32 else 0#32, ()) m4) m3
            else Q (0#32, ()) m3)) m1
      else Q (0#32, ()) m1) m

@[expose] def lkTcIsNatSuccSpec (SNatSub : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    ∃ (st rt pool : BitVec 64) (R : Mem 64 → Prop),
      (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m ∧
      lkCps lkObjTagSpec (e, ()) (fun (t, ()) m1 =>
        if t = 9#32 then
          lkCps lkCtorGetSpec (e, 0#32, ()) (fun (lit, ()) =>
            lkCps lkObjTagSpec (lit, ()) (fun (lt, ()) m3 =>
              if lt = 0#32 then
                lkCps lkCtorGetSpec (lit, 0#32, ()) (fun (val, ()) m4 =>
                  if val = 1#64 then Q (0#64, ()) m4
                  else lkCps SNatSub (rt, pool, val, 3#64, ()) (fun (pred, ()) m5 =>
                    if pred = 0#64 then
                      lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ())
                        (fun () m6 => Q (0#64, ()) m6) m5
                    else lkCps (lkLitMkSpec 0) (rt, pred, ()) (fun (plit, ()) m6 =>
                      if plit = 0#64 then
                        lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ())
                          (fun () m7 => Q (0#64, ()) m7) m6
                      else lkCps lkExprMkLitSpec (rt, plit, ()) (fun (pe, ()) m7 =>
                        if pe = 0#64 then
                          lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ())
                            (fun () m8 => Q (0#64, ()) m8) m7
                        else Q (pe, ()) m7) m6) m5) m4) m3
              else Q (0#64, ()) m3)) m1
        else if t = 5#32 then
          lkCps lkCtorGetSpec (e, 0#32, ()) (fun (fn, ()) =>
            lkCps lkObjTagSpec (fn, ()) (fun (ft, ()) m3 =>
              if ft = 4#32 then
                lkCps lkCtorGetSpec (fn, 0#32, ()) (fun (nm, ()) =>
                  lkCps lkNameIsNatOpSpec (nm, ()) (fun (op, ()) m5 =>
                    if op = 1#32 then
                      lkCps lkCtorGetSpec (fn, 1#32, ()) (fun (us, ()) m6 =>
                        if (us &&& 1#64) ≠ 0#64 then
                          lkCps lkCtorGetSpec (e, 1#32, ()) (fun (arg, ()) =>
                            lkCps lkIncSpec (arg, ()) (fun () m8 => Q (arg, ()) m8)) m6
                        else Q (0#64, ()) m6) m5
                    else Q (0#64, ()) m5)) m3
              else Q (0#64, ()) m3)) m1
        else Q (0#64, ()) m1) m

@[expose] def lkTcLevelListEquivLoop (SLevEqv : Spec [i64, i64, i64, i64] [i32])
    (tc rt pool : BitVec 64) : Nat → BitVec 64 → BitVec 64 → Post [i32] → Mem 64 → Prop
  | 0, a, b, Q, m =>
    ((a &&& 1#64) ≠ 0#64 ∨ (b &&& 1#64) ≠ 0#64) ∧
    Q (if (a &&& 1#64) ≠ 0#64 ∧ (b &&& 1#64) ≠ 0#64 then 1#32 else 0#32, ()) m
  | n + 1, a, b, Q, m =>
    (a &&& 1#64) = 0#64 ∧ (b &&& 1#64) = 0#64 ∧
    lkCps lkListHeadSpec (a, ()) (fun (ha, ()) =>
    lkCps lkListHeadSpec (b, ()) (fun (hb, ()) =>
    lkCps SLevEqv (rt, pool, ha, hb, ()) (fun (eq, ()) m3 =>
      if eq = 2#32 then
        lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ())
          (fun () m4 => Q (2#32, ()) m4) m3
      else if eq = 0#32 then Q (0#32, ()) m3
      else lkCps lkListTailSpec (a, ()) (fun (ta, ()) =>
        lkCps lkListTailSpec (b, ()) (fun (tb, ()) =>
          lkTcLevelListEquivLoop SLevEqv tc rt pool n ta tb Q)) m3))) m

@[expose] def lkTcLevelListEquivSpec (SLevEqv : Spec [i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64] [i32] :=
  fun (tc, ls1, ls2, ()) m Q _ =>
    ∃ (st rt pool : BitVec 64) (n : Nat) (R : Mem 64 → Prop),
      (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m ∧
      lkTcLevelListEquivLoop SLevEqv tc rt pool n ls1 ls2 Q m

@[expose] def lkTcCheckLevelSpec (SChkLvl : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64] [i32] :=
  fun (tc, l, ()) m Q _ =>
    ∃ (lps : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (tc + 40#64) lps ⋆ R0) m ∧
      if lps = 0#64 then Q (1#32, ()) m
      else
        ∃ (st rt pool : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
            cell64 (tc + 40#64) lps ⋆ R1) m ∧
          lkCps SChkLvl (rt, pool, l, lps, ()) (fun (undef, ()) m1 =>
            if undef = 0#64 then Q (1#32, ()) m1
            else if undef = 2#64 then
              lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ())
                (fun () m2 => Q (0#32, ()) m2) m1
            else if undef = 4#64 then
              lkCps lkTcSetErrSpec (tc, 4#32, 0#64, 0#64, 0#64, ())
                (fun () m2 => Q (0#32, ()) m2) m1
            else if undef = 6#64 then
              lkCps lkTcSetErrSpec (tc, 13#32, 0#64, 0#64, 0#64, ())
                (fun () m2 => Q (0#32, ()) m2) m1
            else
              lkCps lkTcSetErrSpec (tc, 13#32, 0#64, 0#64, undef, ())
                (fun () m2 => Q (0#32, ()) m2) m1) m

theorem lk_tc_mk_dont_care_wp (Γ : Env)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hMkC : Γ.Has "lk_mk_const_str1" lkMkConstStr1Spec) :
    ∀ xs m Q X, lkTcMkDontCareSpec xs m Q X → Func.wp Γ lk_tc_mk_dont_care.body xs m Q X := by
  dsimp [lk_tc_mk_dont_care]; rintro ⟨rt, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_tc_mk_dont_care_body; dsimp only [lkTcMkDontCareSpec] at hspec
  apply wp_call_of_spec; apply hNil; dsimp only [vals, Arg.val, lkListNilSpec]
  apply wp_call_of_spec; apply hMkC; exact hspec

theorem lk_tc_is_eager_reduce_wp (Γ : Env)
    (hNargs : Γ.Has "lk_expr_get_app_num_args" lkExprGetAppNumArgsSpec)
    (hFn : Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStr : Γ.Has "lk_str_eq_u64_le" lkStrEqU64LeSpec) :
    ∀ xs m Q X, lkTcIsEagerReduceSpec xs m Q X → Func.wp Γ lk_tc_is_eager_reduce.body xs m Q X := by
  dsimp [lk_tc_is_eager_reduce]; rintro ⟨e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_tc_is_eager_reduce_body; dsimp only [lkTcIsEagerReduceSpec] at hspec
  refine wp_call_m hNargs lkExprGetAppNumArgsSpec_mono hspec fun (n, ()) _ h1 => ?_
  dsimp only at h1
  by_cases hn : n ≠ 2#64
  · rw [ite_eq_left hn] at h1; sym => fsteps
  · rw [ite_eq_right hn] at h1; have hn2 : n = 2#64 := Decidable.of_not_not hn; subst hn2
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hFn lkExprGetAppFnSpec_mono h1 fun (fn, ()) _ h2 => ?_
      refine wp_call_m hTag lkObjTagSpec_mono h2 fun (t, ()) _ h3 => ?_; dsimp only at h3
      by_cases ht : t ≠ 4#32
      · rw [ite_eq_left ht] at h3; sym => fsteps
      · rw [ite_eq_right ht] at h3; have ht4 : t = 4#32 := Decidable.of_not_not ht; subst ht4
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hGet lkCtorGetSpec_mono h3 fun (nm, ()) _ h4 => ?_; dsimp only at h4
          by_cases hsc : (nm &&& 1#64) ≠ 0#64
          · rw [ite_eq_left hsc] at h4; sym => fsteps
          · rw [ite_eq_right hsc] at h4
            have hsc0 : (nm &&& 1#64) = 0#64 := Decidable.of_not_not hsc
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hTag lkObjTagSpec_mono h4 fun (tn, ()) _ h5 => ?_; dsimp only at h5
              by_cases htn : tn ≠ 1#32
              · rw [ite_eq_left htn] at h5; sym => fsteps
              · rw [ite_eq_right htn] at h5
                have htn1 : tn = 1#32 := Decidable.of_not_not htn; subst htn1
                sym => fsteps_nogrp; ftactic =>
                  refine wp_call_m hGet lkCtorGetSpec_mono h5 fun (pre, ()) _ h6 => ?_
                  dsimp only at h6
                  by_cases hp : (pre &&& 1#64) = 0#64
                  · rw [ite_eq_left hp] at h6; sym => fsteps
                  · rw [ite_eq_right hp] at h6
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_call_m hGet lkCtorGetSpec_mono h6 fun (s, ()) _ h7 => ?_
                      apply wp_call_of_spec; apply hStr; exact h7

theorem lk_tc_is_bool_true_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStr1 : Γ.Has "lk_name_is_str1" lkNameIsStr1Spec)
    (hStr : Γ.Has "lk_str_eq_u64_le" lkStrEqU64LeSpec) :
    ∀ xs m Q X, lkTcIsBoolTrueSpec xs m Q X → Func.wp Γ lk_tc_is_bool_true.body xs m Q X := by
  dsimp [lk_tc_is_bool_true]; rintro ⟨e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_tc_is_bool_true_body; dsimp only [lkTcIsBoolTrueSpec] at hspec
  refine wp_call_m hTag lkObjTagSpec_mono hspec fun (t, ()) _ h1 => ?_; dsimp only at h1
  by_cases ht : t ≠ 4#32
  · rw [ite_eq_left ht] at h1; sym => fsteps
  · rw [ite_eq_right ht] at h1; have ht4 : t = 4#32 := Decidable.of_not_not ht; subst ht4
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hGet lkCtorGetSpec_mono h1 fun (nm, ()) _ h2 => ?_; dsimp only at h2
      by_cases hsc : (nm &&& 1#64) ≠ 0#64
      · rw [ite_eq_left hsc] at h2; sym => fsteps
      · rw [ite_eq_right hsc] at h2
        have hsc0 : (nm &&& 1#64) = 0#64 := Decidable.of_not_not hsc
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hTag lkObjTagSpec_mono h2 fun (tn, ()) _ h3 => ?_; dsimp only at h3
          by_cases htn : tn ≠ 1#32
          · rw [ite_eq_left htn] at h3; sym => fsteps
          · rw [ite_eq_right htn] at h3
            have htn1 : tn = 1#32 := Decidable.of_not_not htn; subst htn1
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hGet lkCtorGetSpec_mono h3 fun (pre, ()) _ h4 => ?_
              refine wp_call_m hStr1 lkNameIsStr1Spec_mono h4 fun (isB, ()) _ h5 => ?_
              dsimp only at h5
              by_cases hb : isB = 0#32
              · rw [ite_eq_left hb] at h5; subst hb; sym => fsteps
              · rw [ite_eq_right hb] at h5
                sym => fsteps_nogrp; ftactic =>
                  refine wp_call_m hGet lkCtorGetSpec_mono h5 fun (s, ()) _ h6 => ?_
                  apply wp_call_of_spec; apply hStr; exact h6

theorem lk_tc_is_quot_name_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStr1 : Γ.Has "lk_name_is_str1" lkNameIsStr1Spec)
    (hStr : Γ.Has "lk_str_eq_u64_le" lkStrEqU64LeSpec) :
    ∀ xs m Q X, lkTcIsQuotNameSpec xs m Q X → Func.wp Γ lk_tc_is_quot_name.body xs m Q X := by
  dsimp [lk_tc_is_quot_name]; rintro ⟨nm, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_tc_is_quot_name_body; dsimp only [lkTcIsQuotNameSpec] at hspec
  by_cases hsc : (nm &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hsc] at hspec; sym => fsteps
  · rw [ite_eq_right hsc] at hspec
    have hsc0 : (nm &&& 1#64) = 0#64 := Decidable.of_not_not hsc
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hTag lkObjTagSpec_mono hspec fun (t, ()) _ h1 => ?_; dsimp only at h1
      by_cases ht : t ≠ 1#32
      · rw [ite_eq_left ht] at h1; sym => fsteps
      · rw [ite_eq_right ht] at h1; have ht1 : t = 1#32 := Decidable.of_not_not ht; subst ht1
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hGet lkCtorGetSpec_mono h1 fun (pre, ()) _ h2 => ?_
          refine wp_call_m hStr1 lkNameIsStr1Spec_mono h2 fun (isQ, ()) _ h3 => ?_
          dsimp only at h3
          by_cases hq : isQ = 0#32
          · rw [ite_eq_left hq] at h3; subst hq; sym => fsteps
          · rw [ite_eq_right hq] at h3
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hGet lkCtorGetSpec_mono h3 fun (s, ()) _ h => ?_
              unfold lkQuotNameTable at h
              refine wp_str_match_step hStr h fun _ h => wp_str_match_step hStr h fun _ h =>
                wp_str_match_step hStr h fun _ h => by unfold lkStrMatchChain at h; sym => fsteps

theorem lk_tc_is_nat_zero_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNatOp : Γ.Has "lk_name_is_nat_op" lkNameIsNatOpSpec) :
    ∀ xs m Q X, lkTcIsNatZeroSpec xs m Q X → Func.wp Γ lk_tc_is_nat_zero.body xs m Q X := by
  dsimp [lk_tc_is_nat_zero]; rintro ⟨e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_tc_is_nat_zero_body; dsimp only [lkTcIsNatZeroSpec] at hspec
  refine wp_call_m hTag lkObjTagSpec_mono hspec fun (t, ()) _ h1 => ?_; dsimp only at h1
  by_cases h9 : t = 9#32
  · rw [ite_eq_left h9] at h1; subst h9
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hGet lkCtorGetSpec_mono h1 fun (lit, ()) _ h2 => ?_
      refine wp_call_m hTag lkObjTagSpec_mono h2 fun (lt, ()) _ h3 => ?_; dsimp only at h3
      by_cases hl0 : lt = 0#32
      · rw [ite_eq_left hl0] at h3; subst hl0
        sym => fsteps; ftactic =>
          refine wp_call_m hGet lkCtorGetSpec_mono h3 fun (v, ()) _ h4 => ?_; dsimp only at h4
          by_cases hv : v = 1#64
          · rw [ite_eq_left hv] at h4; subst hv; sym => fsteps
          · rw [ite_eq_right hv] at h4; sym => fsteps
      · rw [ite_eq_right hl0] at h3; sym => fsteps
  · rw [ite_eq_right h9] at h1
    by_cases h4 : t = 4#32
    · rw [ite_eq_left h4] at h1; subst h4
      sym => fsteps; ftactic =>
        refine wp_call_m hGet lkCtorGetSpec_mono h1 fun (nm, ()) _ h2 => ?_
        refine wp_call_m hNatOp lkNameIsNatOpSpec_mono h2 fun (op, ()) _ h3 => ?_; dsimp only at h3
        by_cases hop : op = 16#32
        · rw [ite_eq_left hop] at h3; subst hop
          sym => fsteps; ftactic =>
            refine wp_call_m hGet lkCtorGetSpec_mono h3 fun (us, ()) _ h4 => ?_; dsimp only at h4
            by_cases hsc : (us &&& 1#64) ≠ 0#64
            · rw [ite_eq_left hsc] at h4; sym => fsteps
            · rw [ite_eq_right hsc] at h4
              have hsc0 : (us &&& 1#64) = 0#64 := Decidable.of_not_not hsc; sym => fsteps
        · rw [ite_eq_right hop] at h3; sym => fsteps
    · rw [ite_eq_right h4] at h1; sym => fsteps

theorem lk_tc_is_nat_succ_wp (Γ : Env)
    (SNatSub : Spec [i64, i64, i64, i64] [i64]) (hNatSubM : SpecMono SNatSub)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNatSub : Γ.Has "lk_nat_sub" SNatSub)
    (hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec)
    (hLitNat : Γ.Has "lk_lit_mk_nat" (lkLitMkSpec 0))
    (hMkLit : Γ.Has "lk_expr_mk_lit" lkExprMkLitSpec)
    (hNatOp : Γ.Has "lk_name_is_nat_op" lkNameIsNatOpSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkTcIsNatSuccSpec SNatSub xs m Q X →
      Func.wp Γ lk_tc_is_nat_succ.body xs m Q X := by
  dsimp [lk_tc_is_nat_succ]; rintro ⟨tc, e, ⟨⟩⟩ m Q X ⟨st, rt, pool, R, hm, hspec⟩
  unfold Func.wp lk_tc_is_nat_succ_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hTag lkObjTagSpec_mono hspec fun (t, ()) _ h1 => ?_; dsimp only at h1
    by_cases h9 : t = 9#32
    · rw [ite_eq_left h9] at h1; subst h9
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hGet lkCtorGetSpec_mono h1 fun (lit, ()) _ h2 => ?_
        rintro ⟨_J0, ⟨⟩⟩ ⟨hJ0, _⟩; dsimp only [Blocks.get] at hJ0
        refine wp_call_m hTag lkObjTagSpec_mono h2 fun (lt, ()) _ h3 => ?_; dsimp only at h3
        by_cases hl0 : lt = 0#32
        · rw [ite_eq_left hl0] at h3; subst hl0
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hGet lkCtorGetSpec_mono h3 fun (val, ()) _ h4 => ?_; dsimp only at h4
            by_cases hv1 : val = 1#64
            · rw [ite_eq_left hv1] at h4; subst hv1
              have hgo := hJ0 () _ h4; clear hJ0; sym => fsteps
            · rw [ite_eq_right hv1] at h4
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hNatSub hNatSubM h4 fun (pred, ()) _ h5 => ?_; dsimp only at h5
                by_cases hp0 : pred = 0#64
                · rw [ite_eq_left hp0] at h5; subst hp0; clear hJ0
                  sym => fsteps_nogrp; ftactic =>
                    exact wp_call_m hSetErr lkTcSetErrSpec_mono h5 fun () _ h => by sym => fsteps
                · rw [ite_eq_right hp0] at h5
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hLitNat (lkLitMkSpec_mono 0) h5 fun (plit, ()) _ h6 => ?_
                    dsimp only at h6
                    by_cases hpl0 : plit = 0#64
                    · rw [ite_eq_left hpl0] at h6; subst hpl0; clear hJ0
                      sym => fsteps_nogrp; ftactic =>
                        exact wp_call_m hSetErr lkTcSetErrSpec_mono h6 fun () _ h => by
                          sym => fsteps
                    · rw [ite_eq_right hpl0] at h6
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_call_m hMkLit lkExprMkLitSpec_mono h6 fun (pe, ()) _ h7 => ?_
                        dsimp only at h7; clear hJ0
                        by_cases hpe0 : pe = 0#64
                        · rw [ite_eq_left hpe0] at h7; subst hpe0
                          sym => fsteps; ftactic =>
                            exact wp_call_m hSetErr lkTcSetErrSpec_mono h7 fun () _ h => by
                              sym => fsteps
                        · rw [ite_eq_right hpe0] at h7; sym => fsteps
        · rw [ite_eq_right hl0] at h3
          have hgo := hJ0 () _ h3; clear hJ0; sym => fsteps
    · rw [ite_eq_right h9] at h1
      by_cases h5 : t = 5#32
      · rw [ite_eq_left h5] at h1; subst h5
        sym => fsteps; ftactic =>
          refine wp_call_m hGet lkCtorGetSpec_mono h1 fun (fn, ()) _ h2 => ?_
          refine wp_call_m hTag lkObjTagSpec_mono h2 fun (ft, ()) _ h3 => ?_; dsimp only at h3
          by_cases hf4 : ft = 4#32
          · rw [ite_eq_left hf4] at h3; subst hf4
            sym => fsteps; ftactic =>
              refine wp_call_m hGet lkCtorGetSpec_mono h3 fun (nm, ()) _ h4 => ?_
              refine wp_call_m hNatOp lkNameIsNatOpSpec_mono h4 fun (op, ()) _ h5' => ?_
              dsimp only at h5'
              by_cases hop : op = 1#32
              · rw [ite_eq_left hop] at h5'; subst hop
                sym => fsteps; ftactic =>
                  refine wp_call_m hGet lkCtorGetSpec_mono h5' fun (us, ()) _ h6 => ?_
                  dsimp only at h6
                  by_cases hsc : (us &&& 1#64) ≠ 0#64
                  · rw [ite_eq_left hsc] at h6
                    sym => fsteps; ftactic =>
                      refine wp_call_m hGet lkCtorGetSpec_mono h6 fun (arg, ()) _ h7 => ?_
                      exact wp_call_m hInc lkIncSpec_mono h7 fun () _ h => by sym => fsteps
                  · rw [ite_eq_right hsc] at h6
                    have hsc0 : (us &&& 1#64) = 0#64 := Decidable.of_not_not hsc; sym => fsteps
              · rw [ite_eq_right hop] at h5'; sym => fsteps
          · rw [ite_eq_right hf4] at h3; sym => fsteps
      · rw [ite_eq_right h5] at h1; sym => fsteps

theorem lk_tc_level_list_equiv_wp (Γ : Env)
    (SLevEqv : Spec [i64, i64, i64, i64] [i32]) (hLevEqvM : SpecMono SLevEqv)
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec)
    (hLevEqv : Γ.Has "lk_level_is_equivalent" SLevEqv)
    (hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec)
    (hTail : Γ.Has "lk_list_tail" lkListTailSpec) :
    ∀ xs m Q X, lkTcLevelListEquivSpec SLevEqv xs m Q X →
      Func.wp Γ lk_tc_level_list_equiv.body xs m Q X := by
  dsimp [lk_tc_level_list_equiv]; rintro ⟨tc, ls1, ls2, ⟨⟩⟩ m Q X ⟨st, rt, pool, n, R, hm, hLoop⟩
  unfold Func.wp lk_tc_level_list_equiv_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × Nat)
      (fun s => (s.1, s.2.1, ())) (fun s => s.2.2) (fun _ => True)
      (fun s m1 => lkTcLevelListEquivLoop SLevEqv tc rt pool s.2.2 s.1 s.2.1 Q m1) emp
      (fun _L hL => hL (ls1, ls2, n) m trivial (by rw [sep_emp]; exact hLoop))
      fun _L ⟨a, b, rem⟩ m1 _ hInv ih => ?_
    rw [sep_emp] at hInv; dsimp only [Blocks.get] at hInv ⊢
    cases rem with
    | zero =>
      rcases hInv with ⟨hor, hQ⟩; clear ih
      by_cases ha : (a &&& 1#64) = 0#64
      · have hb : (b &&& 1#64) ≠ 0#64 := hor.resolve_left (fun h => h ha)
        rw [ite_eq_right (fun h => h.1 ha)] at hQ; sym => fsteps
      · by_cases hb : (b &&& 1#64) = 0#64
        · rw [ite_eq_right (fun h => h.2 hb)] at hQ; sym => fsteps
        · rw [ite_eq_left ⟨ha, hb⟩] at hQ; sym => fsteps
    | succ rem' =>
      rcases hInv with ⟨ha0, hb0, hBody⟩
      sym => fsteps; ftactic =>
        refine wp_call_m hHead lkListHeadSpec_mono hBody fun (ha, ()) _ h1 => ?_
        refine wp_call_m hHead lkListHeadSpec_mono h1 fun (hb, ()) _ h2 => ?_
        refine wp_call_m hLevEqv hLevEqvM h2 fun (eq, ()) _ h3 => ?_; dsimp only at h3
        by_cases h2e : eq = 2#32
        · rw [ite_eq_left h2e] at h3; subst h2e; clear ih
          sym => fsteps_nogrp; ftactic =>
            exact wp_call_m hSetErr lkTcSetErrSpec_mono h3 fun () _ h => by sym => fsteps
        · rw [ite_eq_right h2e] at h3
          by_cases h0e : eq = 0#32
          · rw [ite_eq_left h0e] at h3; subst h0e; clear ih; sym => fsteps
          · rw [ite_eq_right h0e] at h3
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hTail lkListTailSpec_mono h3 fun (ta, ()) _ h4 => ?_
              refine wp_call_m hTail lkListTailSpec_mono h4 fun (tb, ()) m5 h5 => ?_
              exact ih (ta, tb, rem') m5 (Nat.lt_succ_self rem') trivial (by rw [sep_emp]; exact h5)

theorem lk_tc_check_level_wp (Γ : Env)
    (SChkLvl : Spec [i64, i64, i64, i64] [i64]) (hChkLvlM : SpecMono SChkLvl)
    (hChkLvl : Γ.Has "lk_level_check_structural" SChkLvl)
    (hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec) :
    ∀ xs m Q X, lkTcCheckLevelSpec SChkLvl xs m Q X →
      Func.wp Γ lk_tc_check_level.body xs m Q X := by
  dsimp [lk_tc_check_level]; rintro ⟨tc, l, ⟨⟩⟩ m Q X ⟨lps, R0, hm0, hbr⟩
  unfold Func.wp lk_tc_check_level_body
  by_cases hl : lps = 0#64
  · rw [ite_eq_left hl] at hbr; subst hl; sym => fsteps
  · rw [ite_eq_right hl] at hbr
    rcases hbr with ⟨st, rt, pool, R1, hm1, hGU⟩
    clear hm0 R0
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hChkLvl hChkLvlM hGU fun (undef, ()) _ h1 => ?_; dsimp only at h1
      by_cases hu0 : undef = 0#64
      · rw [ite_eq_left hu0] at h1; subst hu0; sym => fsteps
      · rw [ite_eq_right hu0] at h1
        by_cases hu2 : undef = 2#64
        · rw [ite_eq_left hu2] at h1; subst hu2
          sym => fsteps_nogrp; ftactic =>
            exact wp_call_m hSetErr lkTcSetErrSpec_mono h1 fun () _ h => by sym => fsteps
        · rw [ite_eq_right hu2] at h1
          by_cases hu4 : undef = 4#64
          · rw [ite_eq_left hu4] at h1; subst hu4
            sym => fsteps_nogrp; ftactic =>
              exact wp_call_m hSetErr lkTcSetErrSpec_mono h1 fun () _ h => by sym => fsteps
          · rw [ite_eq_right hu4] at h1
            by_cases hu6 : undef = 6#64
            · rw [ite_eq_left hu6] at h1; subst hu6
              sym => fsteps_nogrp; ftactic =>
                exact wp_call_m hSetErr lkTcSetErrSpec_mono h1 fun () _ h => by sym => fsteps
            · rw [ite_eq_right hu6] at h1
              sym => fsteps_nogrp; ftactic =>
                exact wp_call_m hSetErr lkTcSetErrSpec_mono h1 fun () _ h => by sym => fsteps

/-! ## 3. `TypeChecker/State` Delta Unfolding & Structure Queries (`7` fns) -/

@[expose] def lkTcIsDeltaSpec (SFind : Spec [i64, i64, i64, i64] [i64]) : Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    lkCps lkExprGetAppFnSpec (e, ()) (fun (f, ()) =>
    lkCps lkObjTagSpec (f, ()) (fun (t, ()) m2 =>
      if t ≠ 4#32 then Q (0#64, ()) m2
      else
        ∃ (st env : BitVec 64) (R : Mem 64 → Prop),
          (cell64 tc st ⋆ cell64 (st + 16#64) env ⋆ R) m2 ∧
          if env = 0#64 then Q (0#64, ()) m2
          else
            ∃ (rt pool : BitVec 64) (R1 : Mem 64 → Prop),
              (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
                cell64 (st + 16#64) env ⋆ R1) m2 ∧
              lkCps lkCtorGetSpec (f, 0#32, ()) (fun (nm, ()) =>
              lkCps SFind (rt, pool, env, nm, ()) (fun (ci, ()) m4 =>
                if ci = 0#64 then Q (0#64, ()) m4
                else lkCps lkCinfoHasValueSpec (ci, 0#32, ()) (fun (hv, ()) m5 =>
                  if hv = 0#32 then Q (0#64, ()) m5
                  else lkCps lkCtorGetSpec (f, 1#32, ()) (fun (us, ()) =>
                    lkCps lkListLengthSpec (us, ()) (fun (lu, ()) =>
                    lkCps lkCinfoNumLParamsSpec (ci, ()) (fun (ln, ()) m8 =>
                      Q (if lu ≠ ln then 0#64 else ci, ()) m8))) m5) m4)) m2)) m

@[expose] def lkTcUnfoldDefinitionCoreSpec
    (SDelta : Spec [i64, i64] [i64])
    (SMapFind : Spec [i64, i64, i64, i64] [i64])
    (SInstLp : Spec [i64, i64, i64, i64, i64] [i64])
    (SMapIns : Spec [i64, i64, i64, i64, i64] [i32]) : Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    lkCps lkObjTagSpec (e, ()) (fun (t, ()) m1 =>
      if t ≠ 4#32 then Q (0#64, ()) m1
      else lkCps SDelta (tc, e, ()) (fun (ci, ()) m2 =>
        if ci = 0#64 then Q (0#64, ()) m2
        else
          ∃ (st rt pool : BitVec 64) (R : Mem 64 → Prop),
            (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m2 ∧
            lkCps lkCtorGetSpec (e, 1#32, ()) (fun (us, ()) m3 =>
              if (us &&& 1#64) = 0#64 then
                lkCps lkTcSyncEnvSpec (tc, ()) (fun () =>
                lkCps SMapFind (rt, pool, st + 136#64, e, ()) (fun (hit, ()) m4 =>
                  if hit = 2#64 then
                    lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ())
                      (fun () m5 => Q (0#64, ()) m5) m4
                  else if hit ≠ 0#64 then
                    lkCps lkIncSpec (hit, ()) (fun () m5 => Q (hit, ()) m5) m4
                  else
                    lkCps lkCinfoValueOrNullSpec (ci, 0#32, ()) (fun (val, ()) =>
                    lkCps (lkCinfoCValFieldSpec 1) (ci, ()) (fun (lps, ()) =>
                    lkCps SInstLp (rt, pool, val, lps, us, ()) (fun (res, ()) m7 =>
                      if res = 0#64 then
                        lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ())
                          (fun () m8 => Q (0#64, ()) m8) m7
                      else lkCps SMapIns (rt, pool, st + 136#64, e, res, ()) (fun (ins, ()) m8 =>
                        if ins = 2#32 then
                          lkCps lkDecCoreSpec (rt, res, ()) (fun _ =>
                          lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ())
                            (fun () m10 => Q (0#64, ()) m10)) m8
                        else Q (res, ()) m8) m7))) m4)) m3
              else
                lkCps lkCinfoValueOrNullSpec (ci, 0#32, ()) (fun (val, ()) =>
                lkCps lkIncSpec (val, ()) (fun () m5 => Q (val, ()) m5)) m3) m2) m1) m

@[expose] def lkTcUnfoldDefinitionSpec (SUnfoldCore : Spec [i64, i64] [i64]) :
    Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    lkCps lkObjTagSpec (e, ()) (fun (t, ()) m1 =>
      if t = 5#32 then
        lkCps lkExprGetAppFnSpec (e, ()) (fun (f0, ()) =>
        lkCps SUnfoldCore (tc, f0, ()) (fun (f, ()) m3 =>
          if f = 0#64 then Q (0#64, ()) m3
          else
            ∃ (st rt : BitVec 64) (R : Mem 64 → Prop),
              (cell64 tc st ⋆ cell64 st rt ⋆ R) m3 ∧
              lkCps lkExprGetAppNumArgsSpec (e, ()) (fun (n, ()) m4 =>
                let cont (data sz ret : BitVec 64) (m5 : Mem 64) : Prop :=
                  if ret = 0#64 then
                    lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                    lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                    lkCps lkDecCoreSpec (rt, f, ()) (fun _ m8 => Q (0#64, ()) m8))) m5
                  else
                    lkCps lkApplyRevArgsSpec (rt, f, data, sz, ()) (fun (out, ()) m6 =>
                      if out = 0#64 then
                        lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                        lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () m8 => Q (0#64, ()) m8)) m6
                      else
                        lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () m7 => Q (out, ()) m7) m6) m5
                if n = 0#64 then cont 0#64 0#64 e m4
                else
                  lkCps lkTcU64VecAllocSpec (rt, 0#64, n, ()) (fun (raw, ()) m5 =>
                    if raw = 0#64 then cont 0#64 0#64 0#64 m5
                    else lkCps lkTcU64VecFillRevSpec (e, raw, n, ()) (fun (hd, ()) m6 =>
                      cont raw n hd m6) m5) m4) m3)) m1
      else lkCps SUnfoldCore (tc, e, ()) Q m1) m

@[expose] def lkTcHasEtaSpec (SFind : Spec [i64, i64, i64, i64] [i64]) : Spec [i64, i64] [i32] :=
  fun (tc, dname, ()) m Q _ =>
    ∃ (st env : BitVec 64) (R : Mem 64 → Prop),
      (cell64 tc st ⋆ cell64 (st + 16#64) env ⋆ R) m ∧
      if env = 0#64 then
        lkCps lkTcSetErrSpec (tc, 1#32, 0#64, 0#64, dname, ()) (fun () m1 => Q (2#32, ()) m1) m
      else
        ∃ (rt pool : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
            cell64 (st + 16#64) env ⋆ R1) m ∧
          lkCps SFind (rt, pool, env, dname, ()) (fun (ci, ()) m2 =>
            if ci = 0#64 then
              lkCps lkTcSetErrSpec (tc, 1#32, 0#64, 0#64, dname, ())
                (fun () m3 => Q (2#32, ()) m3) m2
            else lkCps (lkCinfoIsKindSpec 5#32) (ci, ()) (fun (isI, ()) m3 =>
              if isI = 0#32 then Q (0#32, ()) m3
              else lkCps lkCinfoValSpec (ci, ()) (fun (v, ()) =>
                lkCps (lkScalarU8GetSpec 53) (v, ()) Q) m3) m2) m

@[expose] def lkTcIsConstructorAppSpec (SFind : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64] [i32] :=
  fun (tc, e, ()) m Q _ =>
    lkCps lkExprGetAppFnSpec (e, ()) (fun (fn, ()) =>
    lkCps lkObjTagSpec (fn, ()) (fun (t, ()) m2 =>
      if t ≠ 4#32 then Q (0#32, ()) m2
      else
        ∃ (st env : BitVec 64) (R : Mem 64 → Prop),
          (cell64 tc st ⋆ cell64 (st + 16#64) env ⋆ R) m2 ∧
          if env = 0#64 then Q (0#32, ()) m2
          else
            ∃ (rt pool : BitVec 64) (R1 : Mem 64 → Prop),
              (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
                cell64 (st + 16#64) env ⋆ R1) m2 ∧
              lkCps lkCtorGetSpec (fn, 0#32, ()) (fun (nm, ()) =>
              lkCps SFind (rt, pool, env, nm, ()) (fun (ci, ()) m4 =>
                if ci = 0#64 then Q (0#32, ()) m4
                else lkCps (lkCinfoIsKindSpec 6#32) (ci, ()) Q m4)) m2)) m

@[expose] def lkTcGetFirstCnstrSpec (SFind : Spec [i64, i64, i64, i64] [i64]) :
    Spec [i64, i64] [i64] :=
  fun (tc, dname, ()) m Q _ =>
    ∃ (st env : BitVec 64) (R : Mem 64 → Prop),
      (cell64 tc st ⋆ cell64 (st + 16#64) env ⋆ R) m ∧
      if env = 0#64 then Q (0#64, ()) m
      else
        ∃ (rt pool : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
            cell64 (st + 16#64) env ⋆ R1) m ∧
          lkCps SFind (rt, pool, env, dname, ()) (fun (ci, ()) m2 =>
            if ci = 0#64 then Q (0#64, ()) m2
            else lkCps (lkCinfoIsKindSpec 5#32) (ci, ()) (fun (isI, ()) m3 =>
              if isI = 0#32 then Q (0#64, ()) m3
              else lkCps lkCinfoValSpec (ci, ()) (fun (v, ()) =>
                lkCps (lkFieldGetSpec 4) (v, ()) (fun (ctors, ()) m5 =>
                  if (ctors &&& 1#64) ≠ 0#64 then Q (0#64, ()) m5
                  else lkCps lkListHeadSpec (ctors, ()) Q m5)) m3) m2) m

@[expose] def lkTcGetRecRuleLoop (pool fnNm : BitVec 64) :
    Nat → BitVec 64 → Post [i64] → Mem 64 → Prop
  | 0, rules, Q, m => (rules &&& 1#64) ≠ 0#64 ∧ Q (0#64, ()) m
  | n + 1, rules, Q, m =>
    (rules &&& 1#64) = 0#64 ∧
    lkCps lkListHeadSpec (rules, ()) (fun (rule, ()) =>
    lkCps (lkFieldGetSpec 0) (rule, ()) (fun (cnm, ()) =>
    lkCps Env.ProofsUpstreamBase.lkNameEqSpec (pool, cnm, fnNm, ()) (fun (eq, ()) m3 =>
      if eq ≠ 0#32 then Q (rule, ()) m3
      else lkCps lkListTailSpec (rules, ()) (fun (tl, ()) =>
        lkTcGetRecRuleLoop pool fnNm n tl Q) m3))) m

@[expose] def lkTcGetRecRuleForSpec : Spec [i64, i64, i64] [i64] :=
  fun (tc, recVal, major, ()) m Q _ =>
    lkCps lkExprGetAppFnSpec (major, ()) (fun (fn, ()) =>
    lkCps lkObjTagSpec (fn, ()) (fun (t, ()) m2 =>
      if t ≠ 4#32 then Q (0#64, ()) m2
      else
        lkCps lkCtorGetSpec (fn, 0#32, ()) (fun (fnNm, ()) m3 =>
          ∃ (st pool : BitVec 64) (n : Nat) (R : Mem 64 → Prop),
            (cell64 tc st ⋆ cell64 (st + 8#64) pool ⋆ R) m3 ∧
            lkCps (lkFieldGetSpec 6) (recVal, ()) (fun (rules, ()) =>
              lkTcGetRecRuleLoop pool fnNm n rules Q) m3) m2)) m

end

public section

theorem lk_tc_is_delta_wp (Γ : Env)
    (SFind : Spec [i64, i64, i64, i64] [i64]) (hFindM : SpecMono SFind)
    (hFn : Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hFind : Γ.Has "lk_env_find_rt" SFind)
    (hHV : Γ.Has "lk_cinfo_has_value" lkCinfoHasValueSpec)
    (hLen : Γ.Has "lk_list_length" lkListLengthSpec)
    (hNumLp : Γ.Has "lk_cinfo_num_lparams" lkCinfoNumLParamsSpec) :
    ∀ xs m Q X, lkTcIsDeltaSpec SFind xs m Q X → Func.wp Γ lk_tc_is_delta.body xs m Q X := by
  dsimp [lk_tc_is_delta]; rintro ⟨tc, e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_tc_is_delta_body; dsimp only [lkTcIsDeltaSpec] at hspec
  refine wp_call_m hFn lkExprGetAppFnSpec_mono hspec fun (f, ()) _ h1 => ?_
  refine wp_call_m hTag lkObjTagSpec_mono h1 fun (t, ()) _ h2 => ?_; dsimp only at h2
  by_cases ht : t ≠ 4#32
  · rw [ite_eq_left ht] at h2; sym => fsteps
  · rw [ite_eq_right ht] at h2; have ht4 : t = 4#32 := Decidable.of_not_not ht; subst ht4
    rcases h2 with ⟨st, env, R, hm, hbr⟩
    by_cases he : env = 0#64
    · rw [ite_eq_left he] at hbr; subst he; sym => fsteps
    · rw [ite_eq_right he] at hbr
      rcases hbr with ⟨rt, pool, R1, hm1, hf⟩; clear hm R
      sym => fsteps; ftactic =>
        refine wp_call_m hGet lkCtorGetSpec_mono hf fun (nm, ()) _ h3 => ?_
        refine wp_call_m hFind hFindM h3 fun (ci, ()) _ h4 => ?_; dsimp only at h4
        by_cases hci : ci = 0#64
        · rw [ite_eq_left hci] at h4; subst hci; sym => fsteps
        · rw [ite_eq_right hci] at h4
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hHV lkCinfoHasValueSpec_mono h4 fun (hv, ()) _ h5 => ?_
            dsimp only at h5
            by_cases hhv : hv = 0#32
            · rw [ite_eq_left hhv] at h5; subst hhv; sym => fsteps
            · rw [ite_eq_right hhv] at h5
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hGet lkCtorGetSpec_mono h5 fun (us, ()) _ h6 => ?_
                refine wp_call_m hLen lkListLengthSpec_mono h6 fun (lu, ()) _ h7 => ?_
                refine wp_call_m hNumLp lkCinfoNumLParamsSpec_mono h7 fun (ln, ()) _ h8 => ?_
                dsimp only at h8
                by_cases hne : lu ≠ ln
                · rw [ite_eq_left hne] at h8; sym => fsteps
                · rw [ite_eq_right hne] at h8
                  have heq : lu = ln := Decidable.of_not_not hne; subst heq; sym => fsteps

theorem lk_tc_unfold_definition_core_wp (Γ : Env)
    (SDelta : Spec [i64, i64] [i64]) (hDeltaM : SpecMono SDelta)
    (SMapFind : Spec [i64, i64, i64, i64] [i64]) (hMapFindM : SpecMono SMapFind)
    (SInstLp : Spec [i64, i64, i64, i64, i64] [i64]) (hInstLpM : SpecMono SInstLp)
    (SMapIns : Spec [i64, i64, i64, i64, i64] [i32]) (hMapInsM : SpecMono SMapIns)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hDelta : Γ.Has "lk_tc_is_delta" SDelta)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hSync : Γ.Has "lk_tc_sync_env" lkTcSyncEnvSpec)
    (hMapFind : Γ.Has "lk_expr_map_find" SMapFind)
    (hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hVal : Γ.Has "lk_cinfo_value_or_null" lkCinfoValueOrNullSpec)
    (hLps : Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1))
    (hInstLp : Γ.Has "lk_expr_instantiate_lparams" SInstLp)
    (hMapIns : Γ.Has "lk_expr_map_insert" SMapIns)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkTcUnfoldDefinitionCoreSpec SDelta SMapFind SInstLp SMapIns xs m Q X →
      Func.wp Γ lk_tc_unfold_definition_core.body xs m Q X := by
  dsimp [lk_tc_unfold_definition_core]; rintro ⟨tc, e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_tc_unfold_definition_core_body
  dsimp only [lkTcUnfoldDefinitionCoreSpec] at hspec
  refine wp_call_m hTag lkObjTagSpec_mono hspec fun (t, ()) _ h1 => ?_; dsimp only at h1
  by_cases ht : t ≠ 4#32
  · rw [ite_eq_left ht] at h1; sym => fsteps
  · rw [ite_eq_right ht] at h1; have ht4 : t = 4#32 := Decidable.of_not_not ht; subst ht4
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hDelta hDeltaM h1 fun (ci, ()) _ h2 => ?_; dsimp only at h2
      by_cases hci : ci = 0#64
      · rw [ite_eq_left hci] at h2; subst hci; sym => fsteps
      · rw [ite_eq_right hci] at h2
        rcases h2 with ⟨st, rt, pool, R, hm, h3⟩
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hGet lkCtorGetSpec_mono h3 fun (us, ()) _ h4 => ?_; dsimp only at h4
          by_cases hsc : (us &&& 1#64) = 0#64
          · rw [ite_eq_left hsc] at h4; clear hm R
            sym => fsteps; ftactic =>
              refine wp_call_m hSync lkTcSyncEnvSpec_mono h4 fun () _ h4' => ?_
              sym => fsteps; ftactic =>
                refine wp_call_m hMapFind hMapFindM h4' fun (hit, ()) _ h5 => ?_
                dsimp only at h5
                by_cases h2h : hit = 2#64
                · rw [ite_eq_left h2h] at h5; subst h2h
                  sym => fsteps_nogrp; ftactic =>
                    exact wp_call_m hSetErr lkTcSetErrSpec_mono h5 fun () _ h => by sym => fsteps
                · rw [ite_eq_right h2h] at h5
                  by_cases hne0 : hit ≠ 0#64
                  · rw [ite_eq_left hne0] at h5
                    sym => fsteps_nogrp; ftactic =>
                      exact wp_call_m hInc lkIncSpec_mono h5 fun () _ h => by sym => fsteps
                  · rw [ite_eq_right hne0] at h5
                    have hh0 : hit = 0#64 := Decidable.of_not_not hne0; subst hh0
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_call_m hVal lkCinfoValueOrNullSpec_mono h5
                        fun (val, ()) _ h6 => ?_
                      refine wp_call_m hLps (lkCinfoCValFieldSpec_mono 1) h6
                        fun (lps, ()) _ h7 => ?_
                      refine wp_call_m hInstLp hInstLpM h7 fun (res, ()) _ h8 => ?_
                      dsimp only at h8
                      by_cases hr0 : res = 0#64
                      · rw [ite_eq_left hr0] at h8; subst hr0
                        sym => fsteps_nogrp; ftactic =>
                          exact wp_call_m hSetErr lkTcSetErrSpec_mono h8 fun () _ h => by
                            sym => fsteps
                      · rw [ite_eq_right hr0] at h8
                        sym => fsteps_nogrp; ftactic =>
                          refine wp_call_m hMapIns hMapInsM h8 fun (ins, ()) _ h9 => ?_
                          dsimp only at h9
                          by_cases hi2 : ins = 2#32
                          · rw [ite_eq_left hi2] at h9; subst hi2
                            sym => fsteps_nogrp; ftactic =>
                              refine wp_call_m hDec lkDecCoreSpec_mono h9 fun _ _ h10 => ?_
                              exact wp_call_m hSetErr lkTcSetErrSpec_mono h10 fun () _ h => by
                                sym => fsteps
                          · rw [ite_eq_right hi2] at h9; sym => fsteps
          · rw [ite_eq_right hsc] at h4
            sym => fsteps; ftactic =>
              refine wp_call_m hVal lkCinfoValueOrNullSpec_mono h4 fun (val, ()) _ h5 => ?_
              exact wp_call_m hInc lkIncSpec_mono h5 fun () _ h => by sym => fsteps

theorem lk_tc_unfold_definition_wp (Γ : Env)
    (SUnfoldCore : Spec [i64, i64] [i64]) (hUCoreM : SpecMono SUnfoldCore)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hFn : Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec)
    (hUCore : Γ.Has "lk_tc_unfold_definition_core" SUnfoldCore)
    (hNargs : Γ.Has "lk_expr_get_app_num_args" lkExprGetAppNumArgsSpec)
    (hVAlloc : Γ.Has "lk_tc_u64_vec_alloc" lkTcU64VecAllocSpec)
    (hVFill : Γ.Has "lk_tc_u64_vec_fill_rev" lkTcU64VecFillRevSpec)
    (hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec)
    (hVFree : Γ.Has "lk_tc_u64_vec_free" lkTcU64VecFreeSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hRevApp : Γ.Has "lk_apply_rev_args" lkApplyRevArgsSpec) :
    ∀ xs m Q X, lkTcUnfoldDefinitionSpec SUnfoldCore xs m Q X →
      Func.wp Γ lk_tc_unfold_definition.body xs m Q X := by
  dsimp [lk_tc_unfold_definition]; rintro ⟨tc, e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_tc_unfold_definition_body; dsimp only [lkTcUnfoldDefinitionSpec] at hspec
  refine wp_call_m hTag lkObjTagSpec_mono hspec fun (t, ()) _ h1 => ?_; dsimp only at h1
  by_cases h5 : t = 5#32
  · rw [ite_eq_left h5] at h1; subst h5
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hFn lkExprGetAppFnSpec_mono h1 fun (f0, ()) _ h2 => ?_
      refine wp_call_m hUCore hUCoreM h2 fun (f, ()) _ h3 => ?_; dsimp only at h3
      by_cases hf0 : f = 0#64
      · rw [ite_eq_left hf0] at h3; subst hf0; sym => fsteps
      · rw [ite_eq_right hf0] at h3
        rcases h3 with ⟨st, rt, R, hm, h4⟩
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jc, ⟨⟩⟩ ⟨hJc, _⟩; dsimp only [Blocks.get] at hJc
          have hCont : ∀ data sz cap ret m5,
              (if ret = 0#64 then
                lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () =>
                lkCps lkDecCoreSpec (rt, f, ()) (fun _ m8 => Q (0#64, ()) m8))) m5
              else
                lkCps lkApplyRevArgsSpec (rt, f, data, sz, ()) (fun (out, ()) m6 =>
                  if out = 0#64 then
                    lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) (fun () =>
                    lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () m8 => Q (0#64, ()) m8)) m6
                  else
                    lkCps lkTcU64VecFreeSpec (rt, data, ()) (fun () m7 => Q (out, ()) m7) m6) m5) →
              _Jc (rt, data, sz, cap, ret, ()) m5 := by
            intro data sz cap ret m5 hC; apply hJc
            by_cases hr0 : ret = 0#64
            · rw [ite_eq_left hr0] at hC; subst hr0
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hSetErr lkTcSetErrSpec_mono hC fun () _ h => ?_
                refine wp_call_m hVFree lkTcU64VecFreeSpec_mono h fun () _ h => ?_
                exact wp_call_m hDec lkDecCoreSpec_mono h fun _ _ h => by sym => fsteps
            · rw [ite_eq_right hr0] at hC
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hRevApp lkApplyRevArgsSpec_mono hC fun (out, ()) _ h => ?_
                dsimp only at h
                by_cases ho0 : out = 0#64
                · rw [ite_eq_left ho0] at h; subst ho0
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hSetErr lkTcSetErrSpec_mono h fun () _ h => ?_
                    refine wp_call_m hVFree lkTcU64VecFreeSpec_mono h fun () m8 h => ?_
                    refine wp_call_m hDec lkDecCoreSpec_mono
                      (dec_scalar_one rt m8 (fun _ m' => Q (0#64, ()) m') h) fun _ _ h => h
                · rw [ite_eq_right ho0] at h
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hVFree lkTcU64VecFreeSpec_mono h fun () m7 h => ?_
                    refine wp_call_m hDec lkDecCoreSpec_mono
                      (dec_scalar_one rt m7 (fun _ m' => Q (out, ()) m') h) fun _ _ h => h
          clear hJc
          refine wp_call_m hNargs lkExprGetAppNumArgsSpec_mono h4 fun (n, ()) m4 h5' => ?_
          dsimp only at h5'
          by_cases hn0 : n = 0#64
          · rw [ite_eq_left hn0] at h5'; subst hn0
            have hgo := hCont 0#64 0#64 0#64 e m4 h5'; clear hCont; sym => fsteps
          · rw [ite_eq_right hn0] at h5'
            have hgt0 : (0#64 : BitVec 64).ult n = true := by
              unfold BitVec.ult; simp only [BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
              cases h : n.toNat with
              | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hn0
              | succ _ => exact Nat.succ_pos _
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_Jf, ⟨⟩⟩ ⟨hJf, _⟩; dsimp only [Blocks.get] at hJf
              sym => fsteps; ftactic =>
                refine wp_call_m hVAlloc lkTcU64VecAllocSpec_mono h5' fun (raw, ()) m5 h6 => ?_
                dsimp only at h6
                by_cases hr0 : raw = 0#64
                · rw [ite_eq_left hr0] at h6; subst hr0
                  have hgo := hCont 0#64 0#64 0#64 0#64 m5 h6; clear hCont hJf; sym => fsteps
                · rw [ite_eq_right hr0] at h6
                  have hgo : _Jf (raw, n, ()) m5 := by
                    apply hJf
                    refine wp_call_m hVFill lkTcU64VecFillRevSpec_mono h6 fun (hd, ()) m6 h7 => ?_
                    exact hCont raw n n hd m6 h7
                  clear hCont hJf; sym => fsteps
  · rw [ite_eq_right h5] at h1
    sym => fsteps_nogrp; ftactic =>
      exact wp_call_m hUCore hUCoreM h1 fun (r, ()) _ h => h

theorem lk_tc_has_eta_wp (Γ : Env)
    (SFind : Spec [i64, i64, i64, i64] [i64]) (hFindM : SpecMono SFind)
    (hFind : Γ.Has "lk_env_find_rt" SFind)
    (hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec)
    (hIsI : Γ.Has "lk_cinfo_is_induct" (lkCinfoIsKindSpec 5#32))
    (hVal : Γ.Has "lk_cinfo_val" lkCinfoValSpec)
    (hEta : Γ.Has "lk_induct_val_has_eta" (lkScalarU8GetSpec 53)) :
    ∀ xs m Q X, lkTcHasEtaSpec SFind xs m Q X →
      Func.wp Γ lk_tc_has_eta.body xs m Q X := by
  dsimp [lk_tc_has_eta]; rintro ⟨tc, dname, ⟨⟩⟩ m Q X ⟨st, env, R, hm, hbr⟩
  unfold Func.wp lk_tc_has_eta_body
  by_cases he : env = 0#64
  · rw [ite_eq_left he] at hbr; subst he
    sym => fsteps_nogrp; ftactic =>
      exact wp_call_m hSetErr lkTcSetErrSpec_mono hbr fun () _ h => by sym => fsteps
  · rw [ite_eq_right he] at hbr
    rcases hbr with ⟨rt, pool, R1, hm1, hf⟩; clear hm R
    sym => fsteps; ftactic =>
      refine wp_call_m hFind hFindM hf fun (ci, ()) _ h1 => ?_; dsimp only at h1
      by_cases hci : ci = 0#64
      · rw [ite_eq_left hci] at h1; subst hci
        sym => fsteps_nogrp; ftactic =>
          exact wp_call_m hSetErr lkTcSetErrSpec_mono h1 fun () _ h => by sym => fsteps
      · rw [ite_eq_right hci] at h1
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hIsI (lkCinfoIsKindSpec_mono 5#32) h1 fun (isI, ()) _ h2 => ?_
          dsimp only at h2
          by_cases hi0 : isI = 0#32
          · rw [ite_eq_left hi0] at h2; subst hi0; sym => fsteps
          · rw [ite_eq_right hi0] at h2
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hVal (lkFieldGetSpec_mono 0) h2 fun (v, ()) _ h3 => ?_
              apply wp_call_of_spec; apply hEta; exact h3

theorem lk_tc_is_constructor_app_wp (Γ : Env)
    (SFind : Spec [i64, i64, i64, i64] [i64]) (hFindM : SpecMono SFind)
    (hFn : Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hFind : Γ.Has "lk_env_find_rt" SFind)
    (hIsC : Γ.Has "lk_cinfo_is_ctor" (lkCinfoIsKindSpec 6#32)) :
    ∀ xs m Q X, lkTcIsConstructorAppSpec SFind xs m Q X →
      Func.wp Γ lk_tc_is_constructor_app.body xs m Q X := by
  dsimp [lk_tc_is_constructor_app]; rintro ⟨tc, e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_tc_is_constructor_app_body; dsimp only [lkTcIsConstructorAppSpec] at hspec
  refine wp_call_m hFn lkExprGetAppFnSpec_mono hspec fun (fn, ()) _ h1 => ?_
  refine wp_call_m hTag lkObjTagSpec_mono h1 fun (t, ()) _ h2 => ?_; dsimp only at h2
  by_cases ht : t ≠ 4#32
  · rw [ite_eq_left ht] at h2; sym => fsteps
  · rw [ite_eq_right ht] at h2; have ht4 : t = 4#32 := Decidable.of_not_not ht; subst ht4
    rcases h2 with ⟨st, env, R, hm, hbr⟩
    by_cases he : env = 0#64
    · rw [ite_eq_left he] at hbr; subst he; sym => fsteps
    · rw [ite_eq_right he] at hbr
      rcases hbr with ⟨rt, pool, R1, hm1, hf⟩; clear hm R
      sym => fsteps; ftactic =>
        refine wp_call_m hGet lkCtorGetSpec_mono hf fun (nm, ()) _ h3 => ?_
        refine wp_call_m hFind hFindM h3 fun (ci, ()) _ h4 => ?_; dsimp only at h4
        by_cases hci : ci = 0#64
        · rw [ite_eq_left hci] at h4; subst hci; sym => fsteps
        · rw [ite_eq_right hci] at h4
          sym => fsteps_nogrp; ftactic => apply wp_call_of_spec; apply hIsC; exact h4

theorem lk_tc_get_first_cnstr_wp (Γ : Env)
    (SFind : Spec [i64, i64, i64, i64] [i64]) (hFindM : SpecMono SFind)
    (hFind : Γ.Has "lk_env_find_rt" SFind)
    (hIsI : Γ.Has "lk_cinfo_is_induct" (lkCinfoIsKindSpec 5#32))
    (hVal : Γ.Has "lk_cinfo_val" lkCinfoValSpec)
    (hCtors : Γ.Has "lk_induct_val_ctors" (lkFieldGetSpec 4))
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec) :
    ∀ xs m Q X, lkTcGetFirstCnstrSpec SFind xs m Q X →
      Func.wp Γ lk_tc_get_first_cnstr.body xs m Q X := by
  dsimp [lk_tc_get_first_cnstr]; rintro ⟨tc, dname, ⟨⟩⟩ m Q X ⟨st, env, R, hm, hbr⟩
  unfold Func.wp lk_tc_get_first_cnstr_body
  by_cases he : env = 0#64
  · rw [ite_eq_left he] at hbr; subst he; sym => fsteps
  · rw [ite_eq_right he] at hbr
    rcases hbr with ⟨rt, pool, R1, hm1, hf⟩; clear hm R
    sym => fsteps; ftactic =>
      refine wp_call_m hFind hFindM hf fun (ci, ()) _ h1 => ?_; dsimp only at h1
      by_cases hci : ci = 0#64
      · rw [ite_eq_left hci] at h1; subst hci; sym => fsteps
      · rw [ite_eq_right hci] at h1
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hIsI (lkCinfoIsKindSpec_mono 5#32) h1 fun (isI, ()) _ h2 => ?_
          dsimp only at h2
          by_cases hi0 : isI = 0#32
          · rw [ite_eq_left hi0] at h2; subst hi0; sym => fsteps
          · rw [ite_eq_right hi0] at h2
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hVal (lkFieldGetSpec_mono 0) h2 fun (v, ()) _ h3 => ?_
              refine wp_call_m hCtors (lkFieldGetSpec_mono 4) h3 fun (ctors, ()) _ h4 => ?_
              dsimp only at h4
              by_cases hsc : (ctors &&& 1#64) ≠ 0#64
              · rw [ite_eq_left hsc] at h4; sym => fsteps
              · rw [ite_eq_right hsc] at h4
                have hsc0 : (ctors &&& 1#64) = 0#64 := Decidable.of_not_not hsc
                sym => fsteps_nogrp; ftactic => apply wp_call_of_spec; apply hHead; exact h4

theorem lk_tc_get_rec_rule_for_wp (Γ : Env)
    (hFn : Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hRules : Γ.Has "lk_rec_val_rules" (lkFieldGetSpec 6))
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec)
    (hRuleCtor : Γ.Has "lk_rec_rule_ctor" (lkFieldGetSpec 0))
    (hNameEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hTail : Γ.Has "lk_list_tail" lkListTailSpec) :
    ∀ xs m Q X, lkTcGetRecRuleForSpec xs m Q X →
      Func.wp Γ lk_tc_get_rec_rule_for.body xs m Q X := by
  dsimp [lk_tc_get_rec_rule_for]; rintro ⟨tc, recVal, major, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_tc_get_rec_rule_for_body; dsimp only [lkTcGetRecRuleForSpec] at hspec
  refine wp_call_m hFn lkExprGetAppFnSpec_mono hspec fun (fn, ()) _ h1 => ?_
  refine wp_call_m hTag lkObjTagSpec_mono h1 fun (t, ()) _ h2 => ?_; dsimp only at h2
  by_cases ht : t ≠ 4#32
  · rw [ite_eq_left ht] at h2; sym => fsteps
  · rw [ite_eq_right ht] at h2; have ht4 : t = 4#32 := Decidable.of_not_not ht; subst ht4
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hGet lkCtorGetSpec_mono h2 fun (fnNm, ()) _ ⟨st, pool, n, R, hm, h3⟩ => ?_
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hRules (lkFieldGetSpec_mono 6) h3 fun (rules0, ()) m4 hLoop => ?_
        refine wp_while_record (ts := [i64]) (α := BitVec 64 × Nat)
          (fun s => (s.1, ())) (fun s => s.2) (fun _ => True)
          (fun s m1 => lkTcGetRecRuleLoop pool fnNm s.2 s.1 Q m1) emp
          (fun _L hL => hL (rules0, n) m4 trivial (by rw [sep_emp]; exact hLoop))
          fun _L ⟨rules, rem⟩ m1 _ hInv ih => ?_
        rw [sep_emp] at hInv; dsimp only [Blocks.get] at hInv ⊢
        cases rem with
        | zero => rcases hInv with ⟨hne, hQ⟩; clear ih; sym => fsteps
        | succ rem' =>
          rcases hInv with ⟨hr0, hBody⟩
          sym => fsteps; ftactic =>
            refine wp_call_m hHead lkListHeadSpec_mono hBody fun (rule, ()) _ h4 => ?_
            refine wp_call_m hRuleCtor (lkFieldGetSpec_mono 0) h4 fun (cnm, ()) _ h5 => ?_
            refine wp_call_m hNameEq lkNameEqSpec_mono h5 fun (eq, ()) _ h6 => ?_; dsimp only at h6
            by_cases heq : eq ≠ 0#32
            · rw [ite_eq_left heq] at h6; clear ih; sym => fsteps
            · rw [ite_eq_right heq] at h6
              have heq0 : eq = 0#32 := Decidable.of_not_not heq; subst heq0
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hTail lkListTailSpec_mono h6 fun (tl, ()) m7 h7 => ?_
                exact ih (tl, rem') m7 (Nat.lt_succ_self rem') trivial (by rw [sep_emp]; exact h7)

/-! ## 4. Closed `333`-Function Acyclic `ModuleOk` Certificate (`lkTcStateFullCertMod`) -/

/-- `25` Core bridge functions linking `lkEnvCertMod` to `LocalCtx` + `WhnfLit` + `State`. -/
@[expose] def lkTcCoreBridge_fns : List Fn :=
  [ lk_mix_hash32, lk_nat_hash, lk_name_num_hash_part, lk_name_anon
  , lk_list_nil, lk_list_head, lk_list_tail
  , lk_level_zero, lk_level_data, lk_level_hash, lk_level_has_mvar, lk_level_has_param
  , lk_name_mk_num
  , lk_expr_mk_data, lk_expr_mk_app_data
  , lk_expr_has_fvar, lk_expr_has_loose_bvars, lk_expr_binder_info
  , lk_list_level_hash, lk_list_level_flags
  , lk_expr_mk_fvar, lk_expr_mk_const, lk_expr_mk_app
  , lk_expr_get_app_fn, lk_expr_get_app_num_args ]

@[expose] def lkTcCoreBridgeSpecs : List SpecEntry :=
  [ ⟨"lk_mix_hash32", [i32, i32], [i32], lkMixHash32Spec, false⟩
  , ⟨"lk_nat_hash", [i64], [i64], lkNatHashSpec, false⟩
  , ⟨"lk_name_num_hash_part", [i64], [i64], lkNameNumHashPartSpec, false⟩
  , ⟨"lk_name_anon", [], [i64], lkNameAnonSpec, false⟩
  , ⟨"lk_list_nil", [], [i64], lkListNilSpec, false⟩
  , ⟨"lk_list_head", [i64], [i64], lkListHeadSpec, false⟩
  , ⟨"lk_list_tail", [i64], [i64], lkListTailSpec, false⟩
  , ⟨"lk_level_zero", [], [i64], lkLevelZeroSpec, false⟩
  , ⟨"lk_level_data", [i64], [i64], lkLevelDataSpec, false⟩
  , ⟨"lk_level_hash", [i64], [i64], lkLevelHashSpec, false⟩
  , ⟨"lk_level_has_mvar", [i64], [i32], lkLevelHasMVarSpec, false⟩
  , ⟨"lk_level_has_param", [i64], [i32], lkLevelHasParamSpec, false⟩
  , ⟨"lk_name_mk_num", [i64, i64, i64], [i64], lkNameMkNumSpec, false⟩
  , ⟨"lk_expr_mk_data", [i32, i64, i32, i32], [i64], lkExprMkDataSpec, false⟩
  , ⟨"lk_expr_mk_app_data", [i64, i64], [i64], lkExprMkAppDataSpec, false⟩
  , ⟨"lk_expr_has_fvar", [i64], [i32], lkExprHasFVarSpec, false⟩
  , ⟨"lk_expr_has_loose_bvars", [i64], [i32], lkExprHasLooseBVarsSpec, false⟩
  , ⟨"lk_expr_binder_info", [i64], [i32], lkExprBinderInfoSpec, false⟩
  , ⟨"lk_list_level_hash", [i64], [i64], lkListLevelHashSpec, false⟩
  , ⟨"lk_list_level_flags", [i64], [i32], lkListLevelFlagsSpec, false⟩
  , ⟨"lk_expr_mk_fvar", [i64, i64], [i64], lkExprMkFVarSpec, false⟩
  , ⟨"lk_expr_mk_const", [i64, i64, i64], [i64], lkExprMkConstSpec, false⟩
  , ⟨"lk_expr_mk_app", [i64, i64, i64], [i64], lkExprMkAppSpec, false⟩
  , ⟨"lk_expr_get_app_fn", [i64], [i64], lkExprGetAppFnSpec, false⟩
  , ⟨"lk_expr_get_app_num_args", [i64], [i64], lkExprGetAppNumArgsSpec, false⟩ ]

/-- `13` newly WP-proved lower-layer helpers (`LocalCtx` + `Core/ExprMap` + `Env/WhnfLit`). -/
@[expose] def lkTcExtraHelpers_fns : List Fn :=
  [ lk_ngen_init_kernel_fresh
  , lk_expr_map_init, lk_expr_map_clear, lk_expr_map_destroy
  , lk_expr_pset_init, lk_expr_pset_clear, lk_expr_pset_destroy
  , lk_str_eq_u64_le, lk_name_is_str1, lk_name_is_nat_op
  , lk_mk_ascii_str_u64, lk_mk_const_str1, lk_apply_rev_args ]

@[expose] def lkTcExtraHelpersSpecs : List SpecEntry :=
  [ ⟨"lk_ngen_init_kernel_fresh", [i64, i64], [i32], lkNgenInitKernelFreshSpec, false⟩
  , ⟨"lk_expr_map_init", [i64], [], lkExprMapInitSpec, false⟩
  , ⟨"lk_expr_map_clear", [i64, i64], [], lkExprMapClearSpec, false⟩
  , ⟨"lk_expr_map_destroy", [i64, i64], [], lkExprMapDestroySpec, false⟩
  , ⟨"lk_expr_pset_init", [i64], [], lkExprPsetInitSpec, false⟩
  , ⟨"lk_expr_pset_clear", [i64, i64], [], lkExprPsetClearSpec, false⟩
  , ⟨"lk_expr_pset_destroy", [i64, i64], [], lkExprPsetDestroySpec, false⟩
  , ⟨"lk_str_eq_u64_le", [i64, i64, i64, i64], [i32], lkStrEqU64LeSpec, false⟩
  , ⟨"lk_name_is_str1", [i64, i64, i64], [i32], lkNameIsStr1Spec, false⟩
  , ⟨"lk_name_is_nat_op", [i64], [i32], lkNameIsNatOpSpec, false⟩
  , ⟨"lk_mk_ascii_str_u64", [i64, i64, i64], [i64], lkMkAsciiStrU64Spec, false⟩
  , ⟨"lk_mk_const_str1", [i64, i64, i64, i64], [i64], lkMkConstStr1Spec, false⟩
  , ⟨"lk_apply_rev_args", [i64, i64, i64, i64], [i64], lkApplyRevArgsSpec, false⟩ ]

/-- `26` closed acyclic `TypeChecker/State` functions (`9` `EngineProofs` + `17` here;
the `4` `lk_env_find_rt` query functions are verified polymorphically in `LkTcStateFullWpCert`). -/
@[expose] def lkTcStateClosed_fns : List Fn :=
  [ lk_tc_vec_next_cap, lk_tc_u64_vec_free, lk_tc_u64_vec_alloc
  , lk_tc_obj_vec_free, lk_tc_u64_vec_fill_fwd, lk_tc_u64_vec_fill_rev
  , lk_tc_state_init, lk_tc_state_clear_caches, lk_tc_state_destroy
  , lk_tc_init, lk_tc_clear_err, lk_tc_set_err, lk_tc_has_err, lk_tc_destroy
  , lk_tc_sync_env, lk_tc_mk_app_slice
  , lk_tc_is_eager_reduce, lk_tc_is_bool_true, lk_tc_is_quot_name
  , lk_tc_mk_dont_care, lk_tc_to_proj_idx, lk_tc_is_nat_zero
  , lk_tc_check_nat_size, lk_tc_get_count_arg
  , lk_tc_get_rec_rule_for
  , lk_tc_accel_dispatch_noop ]

@[expose] def lkTcStateClosedSpecs : List SpecEntry :=
  [ ⟨"lk_tc_vec_next_cap", [i64, i64], [i64], lkTcVecNextCapSpec, false⟩
  , ⟨"lk_tc_u64_vec_free", [i64, i64], [], lkTcU64VecFreeSpec, false⟩
  , ⟨"lk_tc_u64_vec_alloc", [i64, i64, i64], [i64], lkTcU64VecAllocSpec, false⟩
  , ⟨"lk_tc_obj_vec_free", [i64, i64, i64], [], lkTcObjVecFreeSpec, false⟩
  , ⟨"lk_tc_u64_vec_fill_fwd", [i64, i64, i64], [i64], lkTcU64VecFillFwdSpec, false⟩
  , ⟨"lk_tc_u64_vec_fill_rev", [i64, i64, i64], [i64], lkTcU64VecFillRevSpec, false⟩
  , ⟨"lk_tc_state_init", [i64, i64, i64, i64], [i32], lkTcStateInitSpec, false⟩
  , ⟨"lk_tc_state_clear_caches", [i64], [], lkTcStateClearCachesSpec, false⟩
  , ⟨"lk_tc_state_destroy", [i64], [], lkTcStateDestroySpec, false⟩
  , ⟨"lk_tc_init", [i64, i64, i32, i64, i64, i64], [], lkTcInitSpec, false⟩
  , ⟨"lk_tc_clear_err", [i64], [], lkTcClearErrSpec, false⟩
  , ⟨"lk_tc_set_err", [i64, i32, i64, i64, i64], [], lkTcSetErrSpec, false⟩
  , ⟨"lk_tc_has_err", [i64], [i32], lkTcHasErrSpec, false⟩
  , ⟨"lk_tc_destroy", [i64], [], lkTcDestroySpec, false⟩
  , ⟨"lk_tc_sync_env", [i64], [], lkTcSyncEnvSpec, false⟩
  , ⟨"lk_tc_mk_app_slice", [i64, i64, i64, i64, i64], [i64], lkTcMkAppSliceSpec, false⟩
  , ⟨"lk_tc_is_eager_reduce", [i64], [i32], lkTcIsEagerReduceSpec, false⟩
  , ⟨"lk_tc_is_bool_true", [i64], [i32], lkTcIsBoolTrueSpec, false⟩
  , ⟨"lk_tc_is_quot_name", [i64], [i32], lkTcIsQuotNameSpec, false⟩
  , ⟨"lk_tc_mk_dont_care", [i64], [i64], lkTcMkDontCareSpec, false⟩
  , ⟨"lk_tc_to_proj_idx", [i64], [i64], lkTcToProjIdxSpec, false⟩
  , ⟨"lk_tc_is_nat_zero", [i64], [i32], lkTcIsNatZeroSpec, false⟩
  , ⟨"lk_tc_check_nat_size", [i64, i64], [i32], lkTcCheckNatSizeSpec, false⟩
  , ⟨"lk_tc_get_count_arg", [i64, i64], [i64], lkTcGetCountArgSpec, false⟩
  , ⟨"lk_tc_get_rec_rule_for", [i64, i64, i64], [i64], lkTcGetRecRuleForSpec, false⟩
  , ⟨"lk_tc_accel_dispatch_noop", [i64, i64], [i64], lkTcAccelNoopSpec, false⟩ ]

/-- Closed `333`-function acyclic module (`246` `lkEnvCertMod` + `25` Core bridge +
`23` `lkLocalCtxCore_fns` + `13` helpers + `26` `State.lean` functions, `0` externs, `0` exits). -/
@[expose] def lkTcStateFullCertMod : LeanQbe.T.Module :=
  { fns := lkEnvCertMod.fns ++ lkTcCoreBridge_fns ++ lkLocalCtxCore_fns ++
      lkTcExtraHelpers_fns ++ lkTcStateClosed_fns
    externs := []
    exits := [] }

@[expose] def lkTcStateFullCertSpecs : List SpecEntry :=
  lkEnvCertSpecs ++ lkTcCoreBridgeSpecs ++ lkLocalCtxOwnSpecs ++
    lkTcExtraHelpersSpecs ++ lkTcStateClosedSpecs

abbrev lkTcStateFullCertEnv : Env :=
  Env.ofTable lkTcStateFullCertSpecs

end

private theorem tableImpl_append {Γ : Env} {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry}
    (hlen : fs1.length = ss1.length) (h1 : TableImpl Γ fs1 ss1) (h2 : TableImpl Γ fs2 ss2) :
    TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2) := by
  induction fs1 generalizing ss1 with
  | nil => cases ss1 with | nil => exact h2 | cons _ _ => simp at hlen
  | cons _ _ ih => cases ss1 with | nil => simp at hlen | cons _ _ =>
      exact ⟨h1.1, ih (by simpa using hlen) h1.2⟩

private theorem allFns_append {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h1 : AllFns P fs1) (h2 : AllFns P fs2) : AllFns P (fs1 ++ fs2) := by
  induction fs1 with | nil => exact h2 | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩

private theorem sat_append_split {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he), fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    (nm : Sym) {as bs : List Ty} (S : Spec as bs)
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

local macro "mspec" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem lkTcCoreBridgeSegCert :
    SegCert lkEnvRuntimeSpecs lkTcCoreBridge_fns lkTcCoreBridgeSpecs := by
  intro Γ hRt hOwn
  have hasR : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hRt nm S h
  have hasB : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkTcCoreBridgeSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hOwn nm S h
  have hTag := hasR "lk_obj_tag" lkObjTagSpec (by mspec lkEnvRuntimeSpecs)
  have hDec := hasR "lk_dec" lkDecCoreSpec (by mspec lkEnvRuntimeSpecs)
  have hAlloc := hasR "lk_alloc_ctor" lkAllocCtorRegionSpec (by mspec lkEnvRuntimeSpecs)
  have hGet := hasR "lk_ctor_get" lkCtorGetSpec (by mspec lkEnvRuntimeSpecs)
  have hSet := hasR "lk_ctor_set" lkCtorSetSpec (by mspec lkEnvRuntimeSpecs)
  have hGetU8 := hasR "lk_ctor_get_uint8" lkCtorGetU8Spec (by mspec lkEnvRuntimeSpecs)
  have hSetU64 := hasR "lk_ctor_set_uint64" lkCtorSetU64Spec (by mspec lkEnvRuntimeSpecs)
  have hED := hasR "lk_expr_data" lkExprDataSpec (by mspec lkEnvRuntimeSpecs)
  have hMix := hasR "lk_mix_hash" lkMixHashSpec (by mspec lkEnvRuntimeSpecs)
  have hNH := hasR "lk_name_hash" lkNameHashSpec (by mspec lkEnvRuntimeSpecs)
  have hMix32 := hasB "lk_mix_hash32" lkMixHash32Spec (by mspec lkTcCoreBridgeSpecs)
  have hNumH := hasB "lk_name_num_hash_part" lkNameNumHashPartSpec (by mspec lkTcCoreBridgeSpecs)
  have hLD := hasB "lk_level_data" lkLevelDataSpec (by mspec lkTcCoreBridgeSpecs)
  have hLH := hasB "lk_level_hash" lkLevelHashSpec (by mspec lkTcCoreBridgeSpecs)
  have hHM := hasB "lk_level_has_mvar" lkLevelHasMVarSpec (by mspec lkTcCoreBridgeSpecs)
  have hHP := hasB "lk_level_has_param" lkLevelHasParamSpec (by mspec lkTcCoreBridgeSpecs)
  have hMkData := hasB "lk_expr_mk_data" lkExprMkDataSpec (by mspec lkTcCoreBridgeSpecs)
  have hAppData := hasB "lk_expr_mk_app_data" lkExprMkAppDataSpec (by mspec lkTcCoreBridgeSpecs)
  have hLLH := hasB "lk_list_level_hash" lkListLevelHashSpec (by mspec lkTcCoreBridgeSpecs)
  have hLLF := hasB "lk_list_level_flags" lkListLevelFlagsSpec (by mspec lkTcCoreBridgeSpecs)
  simp only [TableImpl, lkTcCoreBridge_fns, lkTcCoreBridgeSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_mix_hash32_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_hash_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_num_hash_part_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_anon_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_list_nil_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_list_head_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_list_tail_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_data_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_hash_wp Γ hLD⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_has_mvar_wp Γ hLD⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_level_has_param_wp Γ hLD⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_mk_num_wp Γ hNH hNumH hMix hAlloc hDec hSet hSetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_data_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_app_data_wp Γ hMix32⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_has_fvar_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_has_loose_bvars_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_binder_info_wp Γ hTag hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_list_level_hash_wp Γ hGet hMix hLH⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_list_level_flags_wp Γ hGet hHM hHP⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_fvar_wp Γ hDec hAlloc hSet hSetU64 hMix hNH hMkData⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_const_wp Γ hDec hAlloc hSet hSetU64 hMix hNH hLLH hLLF hMkData⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_mk_app_wp Γ hDec hED hAppData hAlloc hSet hSetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_get_app_fn_wp Γ hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_get_app_num_args_wp Γ hTag hGet⟩, trivial⟩

private theorem lkTcLocalCtxBridgeSegCert :
    SegCert (lkEnvRuntimeSpecs ++ lkTcCoreBridgeSpecs) lkLocalCtxCore_fns lkLocalCtxOwnSpecs := by
  intro Γ hDep hOwn
  obtain ⟨hRt, hBr⟩ := sat_append_split hDep
  have hasR : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hRt nm S h
  have hasB : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkTcCoreBridgeSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hBr nm S h
  have hasL : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkLocalCtxOwnSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hOwn nm S h
  have hBox := hasR "lk_box" lkBoxSpec (by mspec lkEnvRuntimeSpecs)
  have hTag := hasR "lk_obj_tag" lkObjTagSpec (by mspec lkEnvRuntimeSpecs)
  have hInc := hasR "lk_inc" lkIncSpec (by mspec lkEnvRuntimeSpecs)
  have hDec := hasR "lk_dec" lkDecCoreSpec (by mspec lkEnvRuntimeSpecs)
  have hAlloc := hasR "lk_alloc_ctor" lkAllocCtorRegionSpec (by mspec lkEnvRuntimeSpecs)
  have hGet := hasR "lk_ctor_get" lkCtorGetSpec (by mspec lkEnvRuntimeSpecs)
  have hSet := hasR "lk_ctor_set" lkCtorSetSpec (by mspec lkEnvRuntimeSpecs)
  have hGetU8 := hasR "lk_ctor_get_uint8" lkCtorGetU8Spec (by mspec lkEnvRuntimeSpecs)
  have hSetU8 := hasR "lk_ctor_set_uint8" lkCtorSetU8Spec (by mspec lkEnvRuntimeSpecs)
  have hSetU64 := hasR "lk_ctor_set_uint64" lkCtorSetU64Spec (by mspec lkEnvRuntimeSpecs)
  have hNH := hasR "lk_name_hash" lkNameHashSpec (by mspec lkEnvRuntimeSpecs)
  have hMkNum := hasB "lk_name_mk_num" lkNameMkNumSpec (by mspec lkTcCoreBridgeSpecs)
  have hFVar := hasB "lk_expr_mk_fvar" lkExprMkFVarSpec (by mspec lkTcCoreBridgeSpecs)
  have hNext := hasL "lk_ngen_next" lkNgenNextSpec (by mspec lkLocalCtxOwnSpecs)
  have hMkC := hasL "lk_ldecl_mk_cdecl" lkLdeclMkCdeclSpec (by mspec lkLocalCtxOwnSpecs)
  have hMkL := hasL "lk_ldecl_mk_ldecl" lkLdeclMkLdeclSpec (by mspec lkLocalCtxOwnSpecs)
  have hLctxC := hasL "lk_lctx_mk_cdecl" lkLctxMkCdeclSpec (by mspec lkLocalCtxOwnSpecs)
  have hLctxL := hasL "lk_lctx_mk_ldecl" lkLctxMkLdeclSpec (by mspec lkLocalCtxOwnSpecs)
  simp only [TableImpl, lkLocalCtxCore_fns, lkLocalCtxCoreSrc_fns, lkLocalCtxOwnSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_ngen_init_wp Γ hInc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ngen_destroy_wp Γ hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ngen_next_wp Γ hBox hInc hDec hMkNum⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ngen_mk_child_wp Γ hNext⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_mk_cdecl_wp Γ hAlloc hDec hSet hSetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_mk_ldecl_wp Γ hAlloc hDec hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_is_let_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_idx_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_fvar_id_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_user_name_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_type_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_value_wp Γ hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_binder_info_wp Γ hTag hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ldecl_mk_ref_wp Γ hGet hInc hFVar⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_destroy_wp Γ hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_num_indices_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_snapshot_wp Γ hInc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_restore_wp Γ hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_mk_cdecl_wp Γ hBox hInc hDec hAlloc hSet hSetU64 hNH hMkC⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_mk_ldecl_wp Γ hBox hInc hDec hAlloc hSet hSetU64 hNH hMkL⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_mk_cdecl_fresh_wp Γ hNext hInc hDec hFVar hLctxC⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_lctx_mk_ldecl_fresh_wp Γ hNext hInc hDec hFVar hLctxL⟩, trivial⟩

private theorem lkTcExtraHelpersSegCert :
    SegCert (multiHeapSpecs ++ lkEnvRuntimeSpecs ++ lkTcCoreBridgeSpecs)
      lkTcExtraHelpers_fns lkTcExtraHelpersSpecs := by
  intro Γ hDep hOwn
  obtain ⟨h0, hBr⟩ := sat_append_split hDep
  obtain ⟨hMh, hRt⟩ := sat_append_split h0
  have hFree := has_c0_mheap_free hMh.right
  have hasR : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hRt nm S h
  have hasB : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkTcCoreBridgeSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hBr nm S h
  have hasH : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkTcExtraHelpersSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hOwn nm S h
  have hTag := hasR "lk_obj_tag" lkObjTagSpec (by mspec lkEnvRuntimeSpecs)
  have hInc := hasR "lk_inc" lkIncSpec (by mspec lkEnvRuntimeSpecs)
  have hDec := hasR "lk_dec" lkDecCoreSpec (by mspec lkEnvRuntimeSpecs)
  have hAllocStr := hasR "lk_alloc_string" lkAllocStringRegionSpec (by mspec lkEnvRuntimeSpecs)
  have hGet := hasR "lk_ctor_get" lkCtorGetSpec (by mspec lkEnvRuntimeSpecs)
  have hStrSz := hasR "lk_string_size" lkStringSizeSpec (by mspec lkEnvRuntimeSpecs)
  have hStrAt := hasR "lk_string_byte_at" lkStringByteAtSpec (by mspec lkEnvRuntimeSpecs)
  have hMkStr := hasR "lk_name_mk_str" lkNameMkStrSpec (by mspec lkEnvRuntimeSpecs)
  have hAnon := hasB "lk_name_anon" lkNameAnonSpec (by mspec lkTcCoreBridgeSpecs)
  have hMkConst := hasB "lk_expr_mk_const" lkExprMkConstSpec (by mspec lkTcCoreBridgeSpecs)
  have hMkApp := hasB "lk_expr_mk_app" lkExprMkAppSpec (by mspec lkTcCoreBridgeSpecs)
  have hMapC := hasH "lk_expr_map_clear" lkExprMapClearSpec (by mspec lkTcExtraHelpersSpecs)
  have hPsetC := hasH "lk_expr_pset_clear" lkExprPsetClearSpec (by mspec lkTcExtraHelpersSpecs)
  have hStrEq := hasH "lk_str_eq_u64_le" lkStrEqU64LeSpec (by mspec lkTcExtraHelpersSpecs)
  have hStr1 := hasH "lk_name_is_str1" lkNameIsStr1Spec (by mspec lkTcExtraHelpersSpecs)
  have hAsc := hasH "lk_mk_ascii_str_u64" lkMkAsciiStrU64Spec (by mspec lkTcExtraHelpersSpecs)
  simp only [TableImpl, lkTcExtraHelpers_fns, lkTcExtraHelpersSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_ngen_init_kernel_fresh_wp Γ hAllocStr hAnon hMkStr⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_map_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_map_clear_wp Γ hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_map_destroy_wp Γ hMapC hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_pset_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_pset_clear_wp Γ hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_pset_destroy_wp Γ hPsetC hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_str_eq_u64_le_wp Γ hStrSz hStrAt⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_is_str1_wp Γ hTag hGet hStrEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_is_nat_op_wp Γ hTag hGet hStr1 hStrEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_mk_ascii_str_u64_wp Γ hAllocStr⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_mk_const_str1_wp Γ hAsc hDec hAnon hMkStr hMkConst⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_apply_rev_args_wp Γ hInc hMkApp⟩, trivial⟩

private theorem lkTcStateClosedSegCert :
    SegCert (lkEnvCertSpecs ++ lkTcCoreBridgeSpecs ++ lkLocalCtxOwnSpecs ++ lkTcExtraHelpersSpecs)
      lkTcStateClosed_fns lkTcStateClosedSpecs := by
  intro Γ hDep hOwn
  obtain ⟨h0, hHlp⟩ := sat_append_split hDep
  obtain ⟨h1, hLctx⟩ := sat_append_split h0
  obtain ⟨hEnv, hBr⟩ := sat_append_split h1
  obtain ⟨hE0, _⟩ := sat_append_split hEnv
  obtain ⟨hE1, hTbl⟩ := sat_append_split hE0
  obtain ⟨hE2, _⟩ := sat_append_split hE1
  obtain ⟨hE3, hDecl⟩ := sat_append_split hE2
  obtain ⟨hMh, hRt⟩ := sat_append_split hE3
  have hMalloc := has_c0_mheap_malloc hMh.right
  have hFree := has_c0_mheap_free hMh.right
  have hRealloc := has_c0_mheap_realloc hMh.right
  have hasR : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hRt nm S h
  have hasD : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvDeclFullSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hDecl nm S h
  have hasT : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvTableFullSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hTbl nm S h
  have hasB : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkTcCoreBridgeSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hBr nm S h
  have hasL : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkLocalCtxOwnSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hLctx nm S h
  have hasH : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkTcExtraHelpersSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hHlp nm S h
  have hasS : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkTcStateClosedSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hOwn nm S h
  have hTag := hasR "lk_obj_tag" lkObjTagSpec (by mspec lkEnvRuntimeSpecs)
  have hInc := hasR "lk_inc" lkIncSpec (by mspec lkEnvRuntimeSpecs)
  have hDec := hasR "lk_dec" lkDecCoreSpec (by mspec lkEnvRuntimeSpecs)
  have hGet := hasR "lk_ctor_get" lkCtorGetSpec (by mspec lkEnvRuntimeSpecs)
  have hNameEq := hasR "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec (by mspec lkEnvRuntimeSpecs)
  have hRuleCtor := hasD "lk_rec_rule_ctor" (lkFieldGetSpec 0) (by mspec lkEnvDeclFullSpecs)
  have hRecRules := hasD "lk_rec_val_rules" (lkFieldGetSpec 6) (by mspec lkEnvDeclFullSpecs)
  have hNil := hasB "lk_list_nil" lkListNilSpec (by mspec lkTcCoreBridgeSpecs)
  have hHead := hasB "lk_list_head" lkListHeadSpec (by mspec lkTcCoreBridgeSpecs)
  have hTail := hasB "lk_list_tail" lkListTailSpec (by mspec lkTcCoreBridgeSpecs)
  have hMkApp := hasB "lk_expr_mk_app" lkExprMkAppSpec (by mspec lkTcCoreBridgeSpecs)
  have hAppFn := hasB "lk_expr_get_app_fn" lkExprGetAppFnSpec (by mspec lkTcCoreBridgeSpecs)
  have hAppN := hasB "lk_expr_get_app_num_args" lkExprGetAppNumArgsSpec
    (by mspec lkTcCoreBridgeSpecs)
  have hNgD := hasL "lk_ngen_destroy" lkNgenDestroySpec (by mspec lkLocalCtxOwnSpecs)
  have hLctxI := hasL "lk_lctx_init" lkLctxInitSpec (by mspec lkLocalCtxOwnSpecs)
  have hLctxD := hasL "lk_lctx_destroy" lkLctxDestroySpec (by mspec lkLocalCtxOwnSpecs)
  have hNgKF := hasH "lk_ngen_init_kernel_fresh" lkNgenInitKernelFreshSpec
    (by mspec lkTcExtraHelpersSpecs)
  have hMapI := hasH "lk_expr_map_init" lkExprMapInitSpec (by mspec lkTcExtraHelpersSpecs)
  have hMapC := hasH "lk_expr_map_clear" lkExprMapClearSpec (by mspec lkTcExtraHelpersSpecs)
  have hMapD := hasH "lk_expr_map_destroy" lkExprMapDestroySpec (by mspec lkTcExtraHelpersSpecs)
  have hPsI := hasH "lk_expr_pset_init" lkExprPsetInitSpec (by mspec lkTcExtraHelpersSpecs)
  have hPsC := hasH "lk_expr_pset_clear" lkExprPsetClearSpec (by mspec lkTcExtraHelpersSpecs)
  have hPsD := hasH "lk_expr_pset_destroy" lkExprPsetDestroySpec (by mspec lkTcExtraHelpersSpecs)
  have hStrEq := hasH "lk_str_eq_u64_le" lkStrEqU64LeSpec (by mspec lkTcExtraHelpersSpecs)
  have hStr1 := hasH "lk_name_is_str1" lkNameIsStr1Spec (by mspec lkTcExtraHelpersSpecs)
  have hNatOp := hasH "lk_name_is_nat_op" lkNameIsNatOpSpec (by mspec lkTcExtraHelpersSpecs)
  have hMkC1 := hasH "lk_mk_const_str1" lkMkConstStr1Spec (by mspec lkTcExtraHelpersSpecs)
  have hStClr := hasS "lk_tc_state_clear_caches" lkTcStateClearCachesSpec
    (by mspec lkTcStateClosedSpecs)
  have hClrE := hasS "lk_tc_clear_err" lkTcClearErrSpec (by mspec lkTcStateClosedSpecs)
  have hSetE := hasS "lk_tc_set_err" lkTcSetErrSpec (by mspec lkTcStateClosedSpecs)
  simp only [TableImpl, lkTcStateClosed_fns, lkTcStateClosedSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, lk_tc_vec_next_cap_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_u64_vec_free_wp Γ hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_u64_vec_alloc_wp Γ hMalloc hRealloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_obj_vec_free_wp Γ hDec hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_u64_vec_fill_fwd_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_u64_vec_fill_rev_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_state_init_wp Γ hMapI hPsI hNgKF⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_state_clear_caches_wp Γ hMapC hPsC⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_state_destroy_wp Γ hNgD hMapD hPsD⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_init_wp Γ hLctxI⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_clear_err_wp Γ hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_set_err_wp Γ hInc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_has_err_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_destroy_wp Γ hClrE hLctxD⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_sync_env_wp Γ hStClr⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_mk_app_slice_wp Γ hInc hMkApp⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_is_eager_reduce_wp Γ hAppN hAppFn hTag hGet hStrEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_is_bool_true_wp Γ hTag hGet hStr1 hStrEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_is_quot_name_wp Γ hTag hGet hStr1 hStrEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_mk_dont_care_wp Γ hNil hMkC1⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_to_proj_idx_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_is_nat_zero_wp Γ hTag hGet hNatOp⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_check_nat_size_wp Γ hSetE⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_get_count_arg_wp Γ hSetE⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_get_rec_rule_for_wp Γ hAppFn hTag hGet hRecRules hHead hRuleCtor
      hNameEq hTail⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_tc_accel_dispatch_noop_wp Γ⟩, trivial⟩

private theorem lkTcCoreBridge_sigs :
    lkTcCoreBridgeSpecs.map SpecEntry.sig = lkTcCoreBridge_fns.map Fn.sig := by
  simp only [lkTcCoreBridgeSpecs, lkTcCoreBridge_fns, List.map_cons, List.map_nil,
    SpecEntry.sig, Fn.sig]; rfl

private theorem lkLocalCtxOwn_sigs :
    lkLocalCtxOwnSpecs.map SpecEntry.sig = lkLocalCtxCore_fns.map Fn.sig := by
  simp only [lkLocalCtxOwnSpecs, lkLocalCtxCore_fns, lkLocalCtxCoreSrc_fns,
    List.map_cons, List.map_nil, SpecEntry.sig, Fn.sig]; rfl

private theorem lkTcExtraHelpers_sigs :
    lkTcExtraHelpersSpecs.map SpecEntry.sig = lkTcExtraHelpers_fns.map Fn.sig := by
  simp only [lkTcExtraHelpersSpecs, lkTcExtraHelpers_fns, List.map_cons, List.map_nil,
    SpecEntry.sig, Fn.sig]; rfl

private theorem lkTcStateClosed_sigs :
    lkTcStateClosedSpecs.map SpecEntry.sig = lkTcStateClosed_fns.map Fn.sig := by
  simp only [lkTcStateClosedSpecs, lkTcStateClosed_fns, List.map_cons, List.map_nil,
    SpecEntry.sig, Fn.sig]; rfl

public section

theorem lkTcStateFullCertMod_checkAcyclicTrie : lkTcStateFullCertMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkTcStateFullCertSpecs_sigs :
    lkTcStateFullCertSpecs.map SpecEntry.sig = lkTcStateFullCertMod.fns.map Fn.sig := by
  simp only [lkTcStateFullCertSpecs, lkTcStateFullCertMod, List.map_append]
  rw [lkEnvCertSpecs_sigs, lkTcCoreBridge_sigs, lkLocalCtxOwn_sigs,
    lkTcExtraHelpers_sigs, lkTcStateClosed_sigs]

theorem lkTcStateFullCert : SegCert [] lkTcStateFullCertMod.fns lkTcStateFullCertSpecs := by
  intro Γ _ hOwn
  obtain ⟨h0, hSt⟩ := sat_append_split hOwn
  obtain ⟨h1, hHlp⟩ := sat_append_split h0
  obtain ⟨h2, hLctx⟩ := sat_append_split h1
  obtain ⟨hEnv, hBr⟩ := sat_append_split h2
  obtain ⟨hE0, _⟩ := sat_append_split hEnv
  obtain ⟨hE1, _⟩ := sat_append_split hE0
  obtain ⟨hE2, _⟩ := sat_append_split hE1
  obtain ⟨hE3, _⟩ := sat_append_split hE2
  obtain ⟨hMh, hRt⟩ := sat_append_split hE3
  have hEnvImpl := lkEnvCert Γ (Env.Sat.nil Γ) hEnv
  have hBrImpl := lkTcCoreBridgeSegCert Γ hRt hBr
  have hLctxImpl := lkTcLocalCtxBridgeSegCert Γ
    (fun e he => by rcases List.mem_append.mp he with h | h; exact hRt e h; exact hBr e h) hLctx
  have hHlpImpl := lkTcExtraHelpersSegCert Γ (fun e he => by
    rcases List.mem_append.mp he with h | h
    · rcases List.mem_append.mp h with h' | h'; exact hMh e h'; exact hRt e h'
    · exact hBr e h) hHlp
  have hStImpl := lkTcStateClosedSegCert Γ h0 hSt
  have hlEnv : lkEnvCertMod.fns.length = lkEnvCertSpecs.length := by
    simpa only [List.length_map] using (congrArg List.length lkEnvCertSpecs_sigs).symm
  have hlBr : lkTcCoreBridge_fns.length = lkTcCoreBridgeSpecs.length := by
    simp only [lkTcCoreBridge_fns, lkTcCoreBridgeSpecs, List.length_cons, List.length_nil]
  have hlLctx : lkLocalCtxCore_fns.length = lkLocalCtxOwnSpecs.length := by
    simp only [lkLocalCtxCore_fns, lkLocalCtxCoreSrc_fns, lkLocalCtxOwnSpecs,
      List.length_cons, List.length_nil]
  have hlHlp : lkTcExtraHelpers_fns.length = lkTcExtraHelpersSpecs.length := by
    simp only [lkTcExtraHelpers_fns, lkTcExtraHelpersSpecs, List.length_cons, List.length_nil]
  exact tableImpl_append (by simp only [List.length_append, hlEnv, hlBr, hlLctx, hlHlp])
    (tableImpl_append (by simp only [List.length_append, hlEnv, hlBr, hlLctx])
      (tableImpl_append (by simp only [List.length_append, hlEnv, hlBr])
        (tableImpl_append hlEnv hEnvImpl hBrImpl) hLctxImpl) hHlpImpl) hStImpl

theorem lkTcStateFullCertMod_allFns_wf : AllFns Fn.Wf lkTcStateFullCertMod.fns := by
  have hBrWf : AllFns Fn.Wf lkTcCoreBridge_fns := by
    simp only [AllFns, lkTcCoreBridge_fns]
    exact ⟨lk_mix_hash32_wf, lk_nat_hash_wf, lk_name_num_hash_part_wf, lk_name_anon_wf,
      lk_list_nil_wf, lk_list_head_wf, lk_list_tail_wf, lk_level_zero_wf, lk_level_data_wf,
      lk_level_hash_wf, lk_level_has_mvar_wf, lk_level_has_param_wf, lk_name_mk_num_wf,
      lk_expr_mk_data_wf, lk_expr_mk_app_data_wf, lk_expr_has_fvar_wf,
      lk_expr_has_loose_bvars_wf, lk_expr_binder_info_wf, lk_list_level_hash_wf,
      lk_list_level_flags_wf, lk_expr_mk_fvar_wf, lk_expr_mk_const_wf, lk_expr_mk_app_wf,
      lk_expr_get_app_fn_wf, lk_expr_get_app_num_args_wf, trivial⟩
  have hLctxWf : AllFns Fn.Wf lkLocalCtxCore_fns := by
    have aux : ∀ {fs : List Fn}, (∀ f ∈ fs, f.Wf) → AllFns Fn.Wf fs := by
      intro fs h; induction fs with
      | nil => trivial
      | cons g gs ih =>
        exact ⟨h g List.mem_cons_self, ih fun f hf => h f (List.mem_cons_of_mem _ hf)⟩
    exact aux lkLocalCtxCore_fns_wf
  have hHlpWf : AllFns Fn.Wf lkTcExtraHelpers_fns := by
    simp only [AllFns, lkTcExtraHelpers_fns]
    exact ⟨lk_ngen_init_kernel_fresh_wf, lk_expr_map_init_wf, lk_expr_map_clear_wf,
      lk_expr_map_destroy_wf, lk_expr_pset_init_wf, lk_expr_pset_clear_wf, lk_expr_pset_destroy_wf,
      lk_str_eq_u64_le_wf, lk_name_is_str1_wf, lk_name_is_nat_op_wf, lk_mk_ascii_str_u64_wf,
      lk_mk_const_str1_wf, lk_apply_rev_args_wf, trivial⟩
  have hStWf : AllFns Fn.Wf lkTcStateClosed_fns := by
    simp only [AllFns, lkTcStateClosed_fns]
    exact ⟨lk_tc_vec_next_cap_wf, lk_tc_u64_vec_free_wf, lk_tc_u64_vec_alloc_wf,
      lk_tc_obj_vec_free_wf, lk_tc_u64_vec_fill_fwd_wf, lk_tc_u64_vec_fill_rev_wf,
      lk_tc_state_init_wf, lk_tc_state_clear_caches_wf, lk_tc_state_destroy_wf,
      lk_tc_init_wf, lk_tc_clear_err_wf, lk_tc_set_err_wf, lk_tc_has_err_wf, lk_tc_destroy_wf,
      lk_tc_sync_env_wf, lk_tc_mk_app_slice_wf, lk_tc_is_eager_reduce_wf, lk_tc_is_bool_true_wf,
      lk_tc_is_quot_name_wf, lk_tc_mk_dont_care_wf, lk_tc_to_proj_idx_wf, lk_tc_is_nat_zero_wf,
      lk_tc_check_nat_size_wf, lk_tc_get_count_arg_wf,
      lk_tc_get_rec_rule_for_wf, lk_tc_accel_dispatch_noop_wf, trivial⟩
  exact allFns_append (allFns_append (allFns_append
    (allFns_append lkEnvCertMod_allFns_wf hBrWf) hLctxWf) hHlpWf) hStWf

/-- **Closed `333`-function whole-module `ModuleOk` soundness certificate for
`lkTcStateFullCertMod` (`<= std3`, `0` `sorry`, `XPost := False`, `0` externs, `0` exits)!** -/
theorem lkTcStateFullCertMod_moduleOk : ModuleOk lkTcStateFullCertEnv lkTcStateFullCertMod :=
  ModuleOk.ofCanonicalTrie lkTcStateFullCertMod_checkAcyclicTrie lkTcStateFullCertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkTcStateFullCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkTcStateFullCert Γ (Env.Sat.nil Γ) hOwn)

/-- Closed `QbeUnit` for the `333`-function certified `TypeChecker/State` + `LocalCtx` +
`ExprMap` + `WhnfLit` + `Env` + `Core` + `Runtime` module. -/
@[expose] def lkTcStateFullCertUnit : QbeUnit :=
  ⟨lkTcStateFullCertMod, lkTcStateFullCertEnv, lkTcStateFullCertMod_moduleOk⟩

theorem lkTcStateFullCertMod_fn_count : lkTcStateFullCertMod.fns.length = 333 := by
  have hEnv : lkEnvCertMod.fns.length = 246 := by
    simp only [lkEnvCertMod, List.length_append]
    have hMh : c0MultiHeapMod.fns.length = 35 := by
      have h := congrArg List.length multiHeapSpecs_sigs
      simp only [List.length_map, multiHeapSpecs, allocSpecs, Buddy.specs, slabSpecs, mheapSpecs,
        List.length_append, List.length_cons, List.length_nil] at h
      exact h.symm
    have hRt : lkEnvRuntime_fns.length = 34 := by
      simp only [lkEnvRuntime_fns, List.length_cons, List.length_nil]
    have hDecl : lkEnvDeclFull_fns.length = 129 := by
      simp only [lkEnvDeclFull_fns, lkDecl_fns, lkDeclHints_fns, lkDeclVals_fns, lkDeclCInfo_fns,
        List.length_append, List.length_cons, List.length_nil]
    have hUp : lkEnvUpstreamCert_fns.length = 15 := by
      simp only [lkEnvUpstreamCert_fns, lkUpEnvLookup_fns,
        List.length_append, List.length_cons, List.length_nil]
    have hTbl : lkEnvTableFull_fns.length = 23 := by
      simp only [lkEnvTableFull_fns, lkEnv_fns, lkEnvCore_fns,
        List.length_cons, List.length_nil]
    have hWhnf : lkEnvWhnfCert_fns.length = 10 := by
      simp only [lkEnvWhnfCert_fns, List.length_cons, List.length_nil]
    omega
  have hBr : lkTcCoreBridge_fns.length = 25 := by
    simp only [lkTcCoreBridge_fns, List.length_cons, List.length_nil]
  have hLctx : lkLocalCtxCore_fns.length = 23 := by
    simp only [lkLocalCtxCore_fns, lkLocalCtxCoreSrc_fns, List.length_cons, List.length_nil]
  have hHlp : lkTcExtraHelpers_fns.length = 13 := by
    simp only [lkTcExtraHelpers_fns, List.length_cons, List.length_nil]
  have hSt : lkTcStateClosed_fns.length = 26 := by
    simp only [lkTcStateClosed_fns, List.length_cons, List.length_nil]
  simp only [lkTcStateFullCertMod, List.length_append]; omega

/-! ## 5. Master `LkTcStateFullWpCert` & Concrete Non-Vacuity Witnesses -/

/-- Master architecture-free FrameCalc WP certificate covering **100% (`35/35`)** of all
zero-`callInd` `TypeChecker/State.lean` functions (`26` closed inside the `333`-function
`ModuleOk` + `9` polymorphic WPs over lower-layer `Γ.Has` specs) plus `13` newly certified
`Core/ExprMap`, `LocalCtx`, and `Env/WhnfLit` helpers! -/
structure LkTcStateFullWpCert : Prop where
  moduleOk : ModuleOk lkTcStateFullCertEnv lkTcStateFullCertMod
  acyclic : lkTcStateFullCertMod.checkAcyclicTrie = true
  fn_count : lkTcStateFullCertMod.fns.length = 333
  is_nat_succ_wp : ∀ (Γ : Env) (S : Spec [i64, i64, i64, i64] [i64]), SpecMono S →
    Γ.Has "lk_obj_tag" lkObjTagSpec → Γ.Has "lk_ctor_get" lkCtorGetSpec →
    Γ.Has "lk_nat_sub" S → Γ.Has "lk_tc_set_err" lkTcSetErrSpec →
    Γ.Has "lk_lit_mk_nat" (lkLitMkSpec 0) → Γ.Has "lk_expr_mk_lit" lkExprMkLitSpec →
    Γ.Has "lk_name_is_nat_op" lkNameIsNatOpSpec → Γ.Has "lk_inc" lkIncSpec →
    ∀ xs m Q X, lkTcIsNatSuccSpec S xs m Q X → Func.wp Γ lk_tc_is_nat_succ.body xs m Q X
  level_list_equiv_wp : ∀ (Γ : Env) (S : Spec [i64, i64, i64, i64] [i32]), SpecMono S →
    Γ.Has "lk_list_head" lkListHeadSpec → Γ.Has "lk_level_is_equivalent" S →
    Γ.Has "lk_tc_set_err" lkTcSetErrSpec → Γ.Has "lk_list_tail" lkListTailSpec →
    ∀ xs m Q X, lkTcLevelListEquivSpec S xs m Q X → Func.wp Γ lk_tc_level_list_equiv.body xs m Q X
  check_level_wp : ∀ (Γ : Env) (S : Spec [i64, i64, i64, i64] [i64]), SpecMono S →
    Γ.Has "lk_level_check_structural" S → Γ.Has "lk_tc_set_err" lkTcSetErrSpec →
    ∀ xs m Q X, lkTcCheckLevelSpec S xs m Q X → Func.wp Γ lk_tc_check_level.body xs m Q X
  is_delta_wp : ∀ (Γ : Env) (SF : Spec [i64, i64, i64, i64] [i64]), SpecMono SF →
    Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec → Γ.Has "lk_obj_tag" lkObjTagSpec →
    Γ.Has "lk_ctor_get" lkCtorGetSpec → Γ.Has "lk_env_find_rt" SF →
    Γ.Has "lk_cinfo_has_value" lkCinfoHasValueSpec → Γ.Has "lk_list_length" lkListLengthSpec →
    Γ.Has "lk_cinfo_num_lparams" lkCinfoNumLParamsSpec →
    ∀ xs m Q X, lkTcIsDeltaSpec SF xs m Q X → Func.wp Γ lk_tc_is_delta.body xs m Q X
  has_eta_wp : ∀ (Γ : Env) (SF : Spec [i64, i64, i64, i64] [i64]), SpecMono SF →
    Γ.Has "lk_env_find_rt" SF → Γ.Has "lk_tc_set_err" lkTcSetErrSpec →
    Γ.Has "lk_cinfo_is_induct" (lkCinfoIsKindSpec 5#32) → Γ.Has "lk_cinfo_val" lkCinfoValSpec →
    Γ.Has "lk_induct_val_has_eta" (lkScalarU8GetSpec 53) →
    ∀ xs m Q X, lkTcHasEtaSpec SF xs m Q X → Func.wp Γ lk_tc_has_eta.body xs m Q X
  is_ctor_app_wp : ∀ (Γ : Env) (SF : Spec [i64, i64, i64, i64] [i64]), SpecMono SF →
    Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec → Γ.Has "lk_obj_tag" lkObjTagSpec →
    Γ.Has "lk_ctor_get" lkCtorGetSpec → Γ.Has "lk_env_find_rt" SF →
    Γ.Has "lk_cinfo_is_ctor" (lkCinfoIsKindSpec 6#32) →
    ∀ xs m Q X, lkTcIsConstructorAppSpec SF xs m Q X →
      Func.wp Γ lk_tc_is_constructor_app.body xs m Q X
  get_first_cnstr_wp : ∀ (Γ : Env) (SF : Spec [i64, i64, i64, i64] [i64]), SpecMono SF →
    Γ.Has "lk_env_find_rt" SF → Γ.Has "lk_cinfo_is_induct" (lkCinfoIsKindSpec 5#32) →
    Γ.Has "lk_cinfo_val" lkCinfoValSpec → Γ.Has "lk_induct_val_ctors" (lkFieldGetSpec 4) →
    Γ.Has "lk_list_head" lkListHeadSpec →
    ∀ xs m Q X, lkTcGetFirstCnstrSpec SF xs m Q X → Func.wp Γ lk_tc_get_first_cnstr.body xs m Q X
  unfold_core_wp : ∀ (Γ : Env) (SD : Spec [i64, i64] [i64]), SpecMono SD →
    ∀ (SF : Spec [i64, i64, i64, i64] [i64]), SpecMono SF →
    ∀ (SI : Spec [i64, i64, i64, i64, i64] [i64]), SpecMono SI →
    ∀ (SM : Spec [i64, i64, i64, i64, i64] [i32]), SpecMono SM →
    Γ.Has "lk_obj_tag" lkObjTagSpec → Γ.Has "lk_tc_is_delta" SD →
    Γ.Has "lk_ctor_get" lkCtorGetSpec → Γ.Has "lk_tc_sync_env" lkTcSyncEnvSpec →
    Γ.Has "lk_expr_map_find" SF →
    Γ.Has "lk_tc_set_err" lkTcSetErrSpec → Γ.Has "lk_inc" lkIncSpec →
    Γ.Has "lk_cinfo_value_or_null" lkCinfoValueOrNullSpec →
    Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1) →
    Γ.Has "lk_expr_instantiate_lparams" SI → Γ.Has "lk_expr_map_insert" SM →
    Γ.Has "lk_dec" lkDecCoreSpec →
    ∀ xs m Q X, lkTcUnfoldDefinitionCoreSpec SD SF SI SM xs m Q X →
      Func.wp Γ lk_tc_unfold_definition_core.body xs m Q X
  unfold_wp : ∀ (Γ : Env) (SU : Spec [i64, i64] [i64]), SpecMono SU →
    Γ.Has "lk_obj_tag" lkObjTagSpec → Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec →
    Γ.Has "lk_tc_unfold_definition_core" SU →
    Γ.Has "lk_expr_get_app_num_args" lkExprGetAppNumArgsSpec →
    Γ.Has "lk_tc_u64_vec_alloc" lkTcU64VecAllocSpec →
    Γ.Has "lk_tc_u64_vec_fill_rev" lkTcU64VecFillRevSpec →
    Γ.Has "lk_tc_set_err" lkTcSetErrSpec → Γ.Has "lk_tc_u64_vec_free" lkTcU64VecFreeSpec →
    Γ.Has "lk_dec" lkDecCoreSpec → Γ.Has "lk_apply_rev_args" lkApplyRevArgsSpec →
    ∀ xs m Q X, lkTcUnfoldDefinitionSpec SU xs m Q X →
      Func.wp Γ lk_tc_unfold_definition.body xs m Q X

theorem lkTcStateFullWpCert : LkTcStateFullWpCert where
  moduleOk := lkTcStateFullCertMod_moduleOk
  acyclic := lkTcStateFullCertMod_checkAcyclicTrie
  fn_count := lkTcStateFullCertMod_fn_count
  is_nat_succ_wp := lk_tc_is_nat_succ_wp
  level_list_equiv_wp := lk_tc_level_list_equiv_wp
  check_level_wp := lk_tc_check_level_wp
  is_delta_wp := lk_tc_is_delta_wp
  has_eta_wp := lk_tc_has_eta_wp
  is_ctor_app_wp := lk_tc_is_constructor_app_wp
  get_first_cnstr_wp := lk_tc_get_first_cnstr_wp
  unfold_core_wp := lk_tc_unfold_definition_core_wp
  unfold_wp := lk_tc_unfold_definition_wp

/-- Non-vacuity witness 1: `lk_tc_vec_next_cap(0, 5) = 8`, `(8, 9) = 16`, `(0, 0x01000001) = 0`. -/
theorem nv_tc_vec_next_cap_exact (m : Mem 64) :
    Func.wp lkTcStateFullCertEnv lk_tc_vec_next_cap.body (0#64, 5#64, ()) m
      (fun (r, ()) m1 => r = 8#64 ∧ m1 = m) (fun _ _ _ _ => False) ∧
    Func.wp lkTcStateFullCertEnv lk_tc_vec_next_cap.body (8#64, 9#64, ()) m
      (fun (r, ()) m1 => r = 16#64 ∧ m1 = m) (fun _ _ _ _ => False) ∧
    Func.wp lkTcStateFullCertEnv lk_tc_vec_next_cap.body (0#64, 0x01000001#64, ()) m
      (fun (r, ()) m1 => r = 0#64 ∧ m1 = m) (fun _ _ _ _ => False) :=
  ⟨lk_tc_vec_next_cap_wp _ _ _ _ _ ⟨by decide, rfl⟩,
   lk_tc_vec_next_cap_wp _ _ _ _ _ ⟨by decide, rfl⟩,
   lk_tc_vec_next_cap_wp _ _ _ _ _ ⟨by decide, rfl⟩⟩

/-- Non-vacuity witness 2: `lk_tc_u64_vec_free(mh, 0)` is a zero-footprint no-op under
`lkTcStateFullCertEnv`. -/
theorem nv_tc_u64_vec_free_null (mh : BitVec 64) (m : Mem 64) :
    Func.wp lkTcStateFullCertEnv lk_tc_u64_vec_free.body (mh, 0#64, ()) m
      (fun () m1 => m1 = m) (fun _ _ _ _ => False) :=
  lk_tc_u64_vec_free_wp lkTcStateFullCertEnv (by
    have hnodup := nodup_of_checkAcyclicTrie lkTcStateFullCertMod_checkAcyclicTrie
      (by have h := congrArg (List.map Prod.fst) lkTcStateFullCertSpecs_sigs
          simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    have hsat := Env.Sat.ofTable_self hnodup
    exact has_of_sat_mem hsat "c0_mheap_free" c0MheapFreeSpec (by
      dsimp only [lkTcStateFullCertSpecs, lkEnvCertSpecs, multiHeapSpecs]
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_right
      dsimp only [mheapSpecs, e_c0_mheap_free]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (mh, 0#64, ()) m _ _ (by dsimp only [lkTcU64VecFreeSpec]; rw [ite_eq_left rfl])

/-- Non-vacuity witness 3: `lk_tc_sync_env` on concrete null-env `LkTypeChecker`/`LkTcState`
with `env_ver = 0` returns immediately with unchanged memory! -/
theorem nv_tc_sync_env_noop :
    let tc : BitVec 64 := 0x4000#64
    let st : BitVec 64 := 0x4100#64
    let m0 : Mem 64 := (Int.toBytes 8 st.toInt).At tc ∪
      (Int.toBytes 8 (0#64 : BitVec 64).toInt).At (st + 16#64) ∪
      (Int.toBytes 8 (0#64 : BitVec 64).toInt).At (st + 208#64)
    (cell64 tc st ⋆ cell64 (st + 16#64) 0#64 ⋆ cell64 (st + 208#64) 0#64) m0 →
    Func.wp lkTcStateFullCertEnv lk_tc_sync_env.body (tc, ()) m0
      (fun () m1 => m1 = m0) (fun _ _ _ _ => False) := by
  intro tc st m0 hm0
  have hnodup := nodup_of_checkAcyclicTrie lkTcStateFullCertMod_checkAcyclicTrie
    (by have h := congrArg (List.map Prod.fst) lkTcStateFullCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
  have hsat := Env.Sat.ofTable_self hnodup
  have hClr : lkTcStateFullCertEnv.Has "lk_tc_state_clear_caches" lkTcStateClearCachesSpec :=
    has_of_sat_mem hsat "lk_tc_state_clear_caches" lkTcStateClearCachesSpec (by
      dsimp only [lkTcStateFullCertSpecs]
      apply List.mem_append_right; mspec lkTcStateClosedSpecs)
  refine lk_tc_sync_env_wp lkTcStateFullCertEnv hClr (tc, ()) m0 _ _ ?_
  refine ⟨st, 0#64, 0#64, 0#64, emp, ?_, by simp [lkTcEnvVerTag]⟩
  simp only [↓reduceIte, sep_emp]; exact ⟨trivial, hm0⟩

end

private theorem lkEngineWpState2_std3_bundle : True := by
  let _ := @lk_str_eq_u64_le_wp
  let _ := @lk_name_is_str1_wp
  let _ := @lk_name_is_nat_op_wp
  let _ := @lk_mk_ascii_str_u64_wp
  let _ := @lk_mk_const_str1_wp
  let _ := @lk_apply_rev_args_wp
  let _ := @lk_tc_mk_dont_care_wp
  let _ := @lk_tc_is_eager_reduce_wp
  let _ := @lk_tc_is_bool_true_wp
  let _ := @lk_tc_is_quot_name_wp
  let _ := @lk_tc_is_nat_zero_wp
  let _ := @lk_tc_is_nat_succ_wp
  let _ := @lk_tc_level_list_equiv_wp
  let _ := @lk_tc_check_level_wp
  let _ := @lk_tc_is_delta_wp
  let _ := @lk_tc_unfold_definition_core_wp
  let _ := @lk_tc_unfold_definition_wp
  let _ := @lk_tc_has_eta_wp
  let _ := @lk_tc_is_constructor_app_wp
  let _ := @lk_tc_get_first_cnstr_wp
  let _ := @lk_tc_get_rec_rule_for_wp
  let _ := @lkTcStateFullCertMod_checkAcyclicTrie
  let _ := @lkTcStateFullCertMod_moduleOk
  let _ := @lkTcStateFullCertUnit
  let _ := @lkTcStateFullWpCert
  let _ := @nv_tc_vec_next_cap_exact
  let _ := @nv_tc_u64_vec_free_null
  let _ := @nv_tc_sync_env_noop
  trivial

#assert_std3 lkEngineWpState2_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
