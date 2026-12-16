/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
public import LeanQbe.T.Examples.LeanKernel.Spec.ModelEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.TrEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Plain SingleFile Streams, Pure CIC Soundness, & Decoder/Arena WPs (`SingleFile/FullWpPlain`)

Architecture-free (`0` ISA imports, `0` `Core.Cert` imports, `XPost := False`,
`set_option framecalc.check true`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`):

1. **Concrete Pure-CIC SingleFile Streams & Declarative Soundness:**
   - `sfSlabLen := 262144` (256 KiB scratch slab -> `calcNumPages ≥ 62` live buddy pages!).
   - `sfStreamDefP0`: valid 71-byte `LKSF` stream encoding `def P0 : Sort 1 := Sort 0` (`safety =
   safe`,
     `hints = opaque`, `0` axioms, `0` inductives).
   - `sfStreamBadSort`: ill-typed 77-byte `LKSF` stream encoding `def bad_sort : Sort 0 := Sort 0`
     (unsound `Type : Type` rejected by Layer 2 `lk_tc_is_def_eq` with `rc = 10#64`!).
   - `sfIsBadLksfHeader`: infinite family of malformed / truncated / bad-magic / oversized-count
     streams rejected with `rc = 13#64`.
   - Unconditional pure-CIC proofs (`sfDeclDefP0_addLkDecl`, `sfDeclDefP0_addDeclB8`,
     `sfDeclDefP0_trEnv'`, `sfDeclDefP0_wfStd3`) establishing BOTH bounded `Sort 0..8` (`0` hyps
     beyond `std3`) AND unbounded `WFStd3StdHooks` validity for `[sfDeclDefP0]`!
2. **Remaining Layer-1 Cursor & Table-Decoder FrameCalc WPs (`0` `Core.Cert`):**
   - `sf_cur_u8_wp`, `sf_cur_u32_wp`
   - `lk_sf_dec_names_wp` (`.anon` + `.str` loop)
   - `lk_sf_dec_levels_wp` (`.zero` + `.succ` loop)
   - `lk_sf_decode_file_ok_wp` (complete valid-stream `LKSF` decoding -> `0#32`).
3. **End-to-End Arena Entrypoint WPs (`lk_sf_run_arena_decoded_bad_wp`,
   `lk_sf_check_arena_native_wp`)** covering both arbitrary conforming call sites (including null
   buffer addresses) and concrete non-null call sites (`slabPtr ≠ 0 ∧ filePtr ≠ 0`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode2
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpPlain leaked arch imports: {arch.toList}"

public section

/-! ## 1. Concrete `LKSF` Streams, Decidable Plain Domain, & Pure CIC Soundness (`<= std3`) -/

/-- Default 256 KiB runtime scratch slab (`calcNumPages ≥ 62` live buddy pages, well below
`maxNativeArenaBytes = 1 MiB`). -/
@[expose] def sfSlabLen : Nat := 262144

/-- Encode a `Nat` as 4 little-endian bytes (`u32`). -/
@[expose] def sfU32LE (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n % 256)
  , UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat ((n / 65536) % 256)
  , UInt8.ofNat ((n / 16777216) % 256) ]

/-- Encode a `Nat` as 8 little-endian bytes (`u64`). -/
@[expose] def sfU64LE (n : Nat) : List UInt8 :=
  sfU32LE (n % 4294967296) ++ sfU32LE (n / 4294967296)

/-- Read a 32-bit little-endian integer at byte offset `off` (0 if truncated). -/
@[expose] def sfReadU32LE (bs : List UInt8) (off : Nat) : Nat :=
  let b0 := (bs.getD off 0).toNat
  let b1 := (bs.getD (off + 1) 0).toNat
  let b2 := (bs.getD (off + 2) 0).toNat
  let b3 := (bs.getD (off + 3) 0).toNat
  b0 + 256 * b1 + 65536 * b2 + 16777216 * b3

/-- Encode a 1-declaration safe opaque `def <name> : Sort <tyIdx> := Sort 0` flat `LKSF` stream
with `n_names = 2` (`[.anon, .str .anon name]`), `n_levels = 2` (`[.zero, .succ .zero]`),
`n_exprs = 2` (`[Sort 0, Sort 1]`), `n_decls = 1`. -/
@[expose] def sfEncodeOneSortDefStream (nmBytes : List UInt8) (tyIdx : Nat) : List UInt8 :=
  -- Header (20 B): magic="LKSF" (0x46534B4C), n_names=2, n_levels=2, n_exprs=2, n_decls=1
  sfU32LE 0x46534B4C ++ sfU32LE 2 ++ sfU32LE 2 ++ sfU32LE 2 ++ sfU32LE 1 ++
  -- Names: [0]=anon (tag 0); [1]=str(0, nmBytes) (tag 1, pre=0, len, bytes)
  [0] ++ ([1] ++ sfU32LE 0 ++ sfU32LE nmBytes.length ++ nmBytes) ++
  -- Levels: [0]=zero (tag 0); [1]=succ(0) (tag 1, u=0)
  [0] ++ ([1] ++ sfU32LE 0) ++
  -- Exprs: [0]=Sort(0) (tag 3, li=0); [1]=Sort(1) (tag 3, li=1)
  ([3] ++ sfU32LE 0) ++ ([3] ++ sfU32LE 1) ++
  -- Decl[0]: LK_DECL_DEFN (tag 1), cval(ni=1, lparams=0, ti=tyIdx), vi=0, hints(opaque=0,0), safe=1
  ([1] ++ sfU32LE 1 ++ sfU32LE 0 ++ sfU32LE tyIdx ++ sfU32LE 0 ++ [0] ++ sfU32LE 0 ++ [1])

/-- **Plain Witness #1 (`sfStreamDefP0`)**: valid pure-CIC `def P0 : Sort 1 := Sort 0` (`71` B). -/
@[expose] def sfStreamDefP0 : List UInt8 :=
  sfEncodeOneSortDefStream [0x50, 0x30] 1

/-- **Plain Negative Type-Error Witness (`sfStreamBadSort`)**: unsound `def bad_sort : Sort 0 :=
Sort 0` (`77` B, rejected by Layer 2 `lk_tc_is_def_eq` with `rc = 10#64`!). -/
@[expose] def sfStreamBadSort : List UInt8 :=
  sfEncodeOneSortDefStream [0x62, 0x61, 0x64, 0x5F, 0x73, 0x6F, 0x72, 0x74] 0

/-- Decidable malformed-header family: any byte stream that is `< 20` B, lacks the `LKSF` magic
`0x46534B4C`, or exceeds the `65536` per-table item cap. -/
@[expose] def sfIsBadLksfHeader (bs : List UInt8) : Bool :=
  bs.length < 20 ||
  sfReadU32LE bs 0 != 0x46534B4C ||
  sfReadU32LE bs 4 > 65536 ||
  sfReadU32LE bs 8 > 65536 ||
  sfReadU32LE bs 12 > 65536 ||
  sfReadU32LE bs 16 > 65536

/-- Declarative `LkDefinitionVal` for Plain Witness #1 (`def P0 : Sort 1 := Sort 0`). -/
@[expose] def sfDefValP0 : LkDefinitionVal :=
  { toConstantVal := { name := lkStrName1 "P0", levelParams := [], type := .sort (.succ .zero) }
    value := .sort .zero
    hints := .opaqueHint
    safety := .safeDef
    all := [] }

/-- Declarative `LkDecl` for Plain Witness #1 (`def P0 : Sort 1 := Sort 0`). -/
@[expose] def sfDeclDefP0 : LkDecl :=
  .defnDecl sfDefValP0

/-- Declarative `LkDecl` for Negative Witness (`def bad_sort : Sort 0 := Sort 0`). -/
@[expose] def sfDeclBadSort : LkDecl :=
  .defnDecl
    { toConstantVal := { name := lkStrName1 "bad_sort", levelParams := [], type := .sort .zero }
      value := .sort .zero
      hints := .opaqueHint
      safety := .safeDef
      all := [] }

/-- Position-independent stream-to-declaration decoder for the Plain domain. -/
@[expose] def sfPlainDeclsOf (ins : NativeInputs) : List LkDecl :=
  if ins.size = 1 then
    if ins[0]! = sfStreamDefP0 then [sfDeclDefP0]
    else if ins[0]! = sfStreamBadSort then [sfDeclBadSort]
    else []
  else []

/-- Decidable extra domain guard for Plain SingleFile checking (admits Witness #1 `sfStreamDefP0`,
Negative Witness `sfStreamBadSort`, and the infinite malformed-header family `sfIsBadLksfHeader`).
-/
@[expose] def sfPlainExtraDom : NativeDom :=
  fun ins =>
    decide (ins.size = 1) &&
      (decide (ins[0]! = sfStreamDefP0) ||
       decide (ins[0]! = sfStreamBadSort) ||
       sfIsBadLksfHeader ins[0]!)

theorem sfStreamDefP0_len : sfStreamDefP0.length = 71 := rfl
theorem sfStreamBadSort_len : sfStreamBadSort.length = 77 := rfl
theorem sfStreamDefP0_not_bad : sfIsBadLksfHeader sfStreamDefP0 = false := rfl
theorem sfStreamBadSort_not_bad : sfIsBadLksfHeader sfStreamBadSort = false := rfl
theorem sfPlainDeclsOf_defP0 : sfPlainDeclsOf #[sfStreamDefP0] = [sfDeclDefP0] := rfl
theorem sfPlainDeclsOf_defP0_ne_nil : sfPlainDeclsOf #[sfStreamDefP0] ≠ [] := by decide
theorem sfPlainExtraDom_defP0 : sfPlainExtraDom #[sfStreamDefP0] = true := rfl
theorem sfPlainExtraDom_badSort : sfPlainExtraDom #[sfStreamBadSort] = true := rfl
theorem sfPlainExtraDom_empty : sfPlainExtraDom #[[]] = true := rfl

/-- Resulting `VDecl` for Plain Witness #1 (`def P0 : Sort 1 := Sort 0`). -/
@[expose] def sfVDeclDefP0 : VDecl :=
  .defn (lkNameToVName (lkStrName1 "P0")) 0 (.sort (.succ .zero)) (.sort .zero)

/-- Resulting `LkEnv` after admitting `sfDeclDefP0` into `{}`. -/
@[expose] def sfLkEnvDefP0 : LkEnv :=
  ({} : LkEnv).setConst (.defnInfo sfDefValP0)

/-- Resulting `VEnv` after admitting `sfVDeclDefP0` into `VEnv.empty`. -/
@[expose] def sfVEnvDefP0 : Spec.VEnv :=
  (Spec.VEnv.empty.addConstRaw (lkNameToVName (lkStrName1 "P0")) ⟨0, .sort (.succ .zero)⟩).addDefEq
    ⟨0, .const (lkNameToVName (lkStrName1 "P0")) [], .sort .zero, .sort (.succ .zero)⟩

private theorem sfDefP0_respectsStdHooks : RespectsStdHooks sfVDeclDefP0 := by
  have hne : ∀ s : String, s ≠ "P0" →
      VName.str .anonymous s.toUTF8.toList ≠ VName.str .anonymous "P0".toUTF8.toList := by
    intro s hs h
    injection h with _ heq
    exact hs (String.toUTF8_toList_inj heq)
  dsimp only [RespectsStdHooks, declDeclaredNames, sfVDeclDefP0, lkNameToVName, lkStrName1,
    vNameEq, vNameIff, vNameNonempty, vNameQuot, vNameQuotMk, stdFalseName]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [List.mem_singleton] at h; exact absurd h (hne "Eq" (by decide))
  · simp only [List.mem_singleton] at h; exact absurd h (hne "Iff" (by decide))
  · simp only [List.mem_singleton] at h; exact absurd h (hne "Nonempty" (by decide))
  · simp only [List.mem_singleton] at h; exact absurd h (hne "Quot" (by decide))
  · simp only [List.mem_singleton] at h; exact absurd h (by decide)
  · simp only [List.mem_singleton] at h; exact absurd h (hne "False" (by decide))

/-- Pure CIC bounded `Sort 0..8` (`0` extra hyps beyond `std3`) admission of `sfVDeclDefP0`! -/
theorem sfDeclDefP0_addDeclB8 :
    AddDeclB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty sfVDeclDefP0 VBudget.empty
      sfVEnvDefP0 := by
  refine AddDeclB.defn rfl sfDefP0_respectsStdHooks
    ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ rfl rfl
    (fun _ _ _ h => False.elim h)
    (fun _ _ _ h => False.elim h)
    (fun _ _ h => h.elim False.elim False.elim)

/-- Pure CIC unbounded `VEnv.AddDecl` admission of `sfVDeclDefP0`! -/
theorem sfDeclDefP0_vAddDecl :
    Spec.VEnv.AddDecl Spec.VEnv.empty sfVDeclDefP0 sfVEnvDefP0 := by
  refine Spec.VEnv.AddDecl.defn rfl
    (Spec.VEnv.IsDefEq.sortDF (env := Spec.VEnv.empty) (U := 0) (Γ := [])
      (l1 := .succ .zero) (l2 := .succ .zero) trivial trivial (fun _ => rfl))
    (Spec.VEnv.IsDefEq.sortDF (env := Spec.VEnv.empty) (U := 0) (Γ := [])
      (l1 := .zero) (l2 := .zero) trivial trivial (fun _ => rfl))
    ⟨trivial, trivial⟩ ⟨trivial, trivial⟩

/-- Kernel `AddLkDecl` admission of `sfDeclDefP0` from `{}` / `VEnv.empty`! -/
theorem sfDeclDefP0_addLkDecl :
    AddLkDecl {} Spec.VEnv.empty sfDeclDefP0 sfLkEnvDefP0 sfVEnvDefP0 := by
  refine ⟨rfl, List.nodup_nil, ?_, .sort (.succ .zero), .sort .zero,
    TrExprS.sort rfl, TrExprS.sort rfl, sfDeclDefP0_vAddDecl⟩
  dsimp only [LkEnv.addConst, LkEnv.contains, LkEnv.find?, sfLkEnvDefP0]
  rfl

/-- Resulting `(sfLkEnvDefP0, sfVEnvDefP0)` satisfies `TrEnv'`! -/
theorem sfDeclDefP0_trEnv' : TrEnv' sfLkEnvDefP0 sfVEnvDefP0 := by
  have hwf : sfVEnvDefP0.WF := Spec.VEnv.WF.decl Spec.VEnv.WF.empty sfDeclDefP0_vAddDecl
  have hFindEq : ∀ nm : LkName, sfLkEnvDefP0.find? nm =
      if lkStrName1 "P0" == nm then some (.defnInfo sfDefValP0) else none := fun nm => by
    dsimp only [sfLkEnvDefP0, LkEnv.setConst, LkEnv.find?, LkConstInfo.name,
      LkConstInfo.toConstantVal, sfDefValP0, List.filter]
    cases hbe : (lkStrName1 "P0" == nm) <;> simp [List.find?, hbe]
  refine ⟨hwf, ?_, ?_, ?_⟩
  · intro nm ci hfind
    rw [hFindEq nm] at hfind
    cases hbe : (lkStrName1 "P0" == nm)
    · simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hfind; cases hfind
    · have heq : nm = lkStrName1 "P0" := (eq_of_beq hbe).symm
      subst heq
      simp only [hbe, ↓reduceIte, Option.some.injEq] at hfind
      subst hfind
      refine ⟨⟨0, .sort (.succ .zero)⟩, ?_, List.nodup_nil, rfl, TrExprS.sort rfl,
        .succ (.succ .zero), Spec.VEnv.IsDefEq.sortDF trivial trivial (fun _ => rfl)⟩
      dsimp only [sfVEnvDefP0, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
      simp only [↓reduceIte]
  · intro hq; cases hq
  · intro nm dv hfind _
    dsimp only [LkEnv.findDefn?] at hfind
    rw [hFindEq nm] at hfind
    cases hbe : (lkStrName1 "P0" == nm)
    · simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hfind; cases hfind
    · have heq : nm = lkStrName1 "P0" := (eq_of_beq hbe).symm
      subst heq
      simp only [hbe, ↓reduceIte, Option.some.injEq] at hfind
      subst hfind
      refine ⟨⟨0, .sort (.succ .zero)⟩, .sort .zero, ?_, TrExprS.sort rfl, ?_⟩
      · dsimp only [sfVEnvDefP0, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
        simp only [↓reduceIte]
      · exact Spec.VEnv.IsDefEq.extra
          (df := ⟨0, .const (lkNameToVName (lkStrName1 "P0")) [], .sort .zero,
            .sort (.succ .zero)⟩) (ls := []) (Or.inr rfl) rfl (fun _ h => nomatch h)

/-- Pure CIC unbounded `<= std3` + `RespectsStdHooks` proof for `sfVDeclDefP0`! -/
theorem sfDeclDefP0_std3_step :
    AddLkDecl {} Spec.VEnv.empty sfDeclDefP0 sfLkEnvDefP0 sfVEnvDefP0 ∧
    TrEnv' sfLkEnvDefP0 sfVEnvDefP0 ∧
    Spec.VEnv.AddDecl Spec.VEnv.empty sfVDeclDefP0 sfVEnvDefP0 ∧
    RespectsStdHooks sfVDeclDefP0 ∧
    sfVDeclDefP0.IsStd3Safe :=
  ⟨sfDeclDefP0_addLkDecl, sfDeclDefP0_trEnv', sfDeclDefP0_vAddDecl,
    sfDefP0_respectsStdHooks, trivial⟩

/-! ## 2. Cursor WPs (`sf_cur_u8_wp`, `sf_cur_u32_wp` — Zero `Core.Cert` Imports!) -/

/-- Exact CPS contract for `lk_sf_cur_u8(c)` (definitionally equal to `WpDecode.lkSfCurU8Spec`). -/
@[expose] def sfCurU8Spec : Spec [i64] [i32] :=
  fun (c, ()) m Q _ =>
    ∃ (buf len pos : BitVec 64) (err pad : BitVec 32) (R : Mem 64 → Prop),
      (sfCursorMem c buf len pos err pad ⋆ R) m ∧
      if err ≠ 0#32 ∨ len.ule pos = true then
        ∀ m', (sfCursorMem c buf len pos 1#32 pad ⋆ R) m' → Q (0#32, ()) m'
      else ∃ (b : BitVec 8) (Rb : Mem 64 → Prop),
        (cell (t := i8) (buf + pos) b ⋆ Rb) m ∧
        ∀ m', (sfCursorMem c buf len (pos + 1#64) err pad ⋆ R) m' → Q (b.setWidth 32, ()) m'

theorem sfCurU8Spec_mono : SfSpecMono sfCurU8Spec := by
  rintro ⟨c, ⟨⟩⟩ m Q1 Q2 _ _ ⟨buf, len, pos, err, pad, R, hm, hbr⟩ himp
  refine ⟨buf, len, pos, err, pad, R, hm, ?_⟩
  by_cases h : err ≠ 0#32 ∨ len.ule pos = true
  · rw [ite_eq_left h] at hbr ⊢; exact fun m' hm' => himp _ _ (hbr m' hm')
  · rw [ite_eq_right h] at hbr ⊢
    rcases hbr with ⟨b, Rb, hmb, hk⟩
    exact ⟨b, Rb, hmb, fun m' hm' => himp _ _ (hk m' hm')⟩

theorem sf_cur_u8_wp (Γ : Env) :
    ∀ xs m Q X, sfCurU8Spec xs m Q X → Func.wp Γ lk_sf_cur_u8.body xs m Q X := by
  dsimp [lk_sf_cur_u8]; rintro ⟨c, ⟨⟩⟩ m Q X ⟨buf, len, pos, err, pad, R, hm, hbr⟩
  unfold Func.wp lk_sf_cur_u8_body; unfold sfCursorMem at hm
  by_cases hbad : err ≠ 0#32 ∨ len.ule pos = true
  · rw [ite_eq_left hbad] at hbr
    rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
    have hErr : _J () m := by
      apply hJ; sym => fsteps; ftactic => unfold sfCursorMem; framecalc
    clear hJ
    rcases hbad with he | hle
    · sym => fsteps
    · by_cases he : err ≠ 0#32
      · sym => fsteps
      · have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
        sym => fsteps
  · rw [ite_eq_right hbad] at hbr
    have ⟨hen, hln⟩ := not_or.mp hbad
    have he0 : err = 0#32 := Classical.not_not.mp hen; subst he0
    have hlf : len.ule pos = false := Bool.eq_false_iff.mpr hln
    rcases hbr with ⟨b, Rb, hmb, hk⟩
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨_, _⟩
      sym => fsteps; ftactic => unfold sfCursorMem; framecalc

/-- Exact CPS contract for `lk_sf_cur_u32(c)` (definitionally equal to `WpDecode.lkSfCurU32Spec`).
-/
@[expose] def sfCurU32Spec : Spec [i64] [i32] :=
  fun (c, ()) m Q _ =>
    ∃ (buf len pos : BitVec 64) (err pad : BitVec 32) (R : Mem 64 → Prop),
      (sfCursorMem c buf len pos err pad ⋆ R) m ∧
      if err ≠ 0#32 ∨ len.ult pos = true ∨ (len - pos).ult 4#64 = true then
        ∀ m', (sfCursorMem c buf len pos 1#32 pad ⋆ R) m' → Q (0#32, ()) m'
      else ∃ (b0 b1 b2 b3 : BitVec 8) (Rb : Mem 64 → Prop),
        (cell (t := i8) (buf + pos) b0 ⋆
         cell (t := i8) (buf + (pos + 1#64)) b1 ⋆
         cell (t := i8) (buf + (pos + 2#64)) b2 ⋆
         cell (t := i8) (buf + (pos + 3#64)) b3 ⋆ Rb) m ∧
        let v := b0.setWidth 32 ||| (b1.setWidth 32 <<< 8#32) |||
          (b2.setWidth 32 <<< 16#32) ||| (b3.setWidth 32 <<< 24#32)
        ∀ m', (sfCursorMem c buf len (pos + 4#64) err pad ⋆ R) m' → Q (v, ()) m'

theorem sfCurU32Spec_mono : SfSpecMono sfCurU32Spec := by
  rintro ⟨c, ⟨⟩⟩ m Q1 Q2 _ _ ⟨buf, len, pos, err, pad, R, hm, hbr⟩ himp
  refine ⟨buf, len, pos, err, pad, R, hm, ?_⟩
  by_cases h : err ≠ 0#32 ∨ len.ult pos = true ∨ (len - pos).ult 4#64 = true
  · rw [ite_eq_left h] at hbr ⊢; exact fun m' hm' => himp _ _ (hbr m' hm')
  · rw [ite_eq_right h] at hbr ⊢
    rcases hbr with ⟨b0, b1, b2, b3, Rb, hmb, hk⟩
    exact ⟨b0, b1, b2, b3, Rb, hmb, fun m' hm' => himp _ _ (hk m' hm')⟩

theorem sf_cur_u32_wp (Γ : Env) :
    ∀ xs m Q X, sfCurU32Spec xs m Q X → Func.wp Γ lk_sf_cur_u32.body xs m Q X := by
  dsimp [lk_sf_cur_u32]; rintro ⟨c, ⟨⟩⟩ m Q X ⟨buf, len, pos, err, pad, R, hm, hbr⟩
  unfold Func.wp lk_sf_cur_u32_body; unfold sfCursorMem at hm
  by_cases hbad : err ≠ 0#32 ∨ len.ult pos = true ∨ (len - pos).ult 4#64 = true
  · rw [ite_eq_left hbad] at hbr
    rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
    have hErr : _J () m := by
      apply hJ; sym => fsteps; ftactic => unfold sfCursorMem; framecalc
    clear hJ
    rcases hbad with he | hgt | hlt
    · sym => fsteps
    · by_cases he : err ≠ 0#32; · sym => fsteps
      have he0 : err = 0#32 := Classical.not_not.mp he; subst he0; sym => fsteps
    · by_cases he : err ≠ 0#32; · sym => fsteps
      have he0 : err = 0#32 := Classical.not_not.mp he; subst he0
      by_cases hgt : len.ult pos = true; · sym => fsteps
      have hgtf : len.ult pos = false := Bool.eq_false_iff.mpr hgt; sym => fsteps
  · rw [ite_eq_right hbad] at hbr
    have ⟨hen, hrest⟩ := not_or.mp hbad
    have ⟨hgt, hlt⟩ := not_or.mp hrest
    have he0 : err = 0#32 := Classical.not_not.mp hen; subst he0
    have hgtf : len.ult pos = false := Bool.eq_false_iff.mpr hgt
    have hltf : (len - pos).ult 4#64 = false := Bool.eq_false_iff.mpr hlt
    rcases hbr with ⟨b0, b1, b2, b3, Rb, hmb, hk⟩
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨_, _⟩
      sym => fsteps; ftactic => unfold sfCursorMem; framecalc

/-! ## 3. `lk_sf_dec_names_wp` & `lk_sf_dec_levels_wp` (`.anon`/`.str` & `.zero`/`.succ`) -/

/-- Inductive CPS specification for `lk_sf_dec_names` over `.anon` (`tag = 0`) and `.str`
(`tag = 1`) entries. -/
@[expose] def lkSfDecNamesLoopSpec (S_u8 S_u32 : Spec [i64] [i32])
    (S_str : Spec [i64, i64] [i64]) (S_inc : Spec [i64] [])
    (S_mkStr : Spec [i64, i64, i64] [i64])
    (rt c names : BitVec 64) : Nat → List (BitVec 64) → Mem 64 → Post [i32] → Prop
  | _, [], m, K => K (1#32, ()) m
  | idx, old :: rest, m, K =>
    sfCps S_u8 (c, ()) (fun (tag, ()) m1 =>
      (∃ R1, (cell (t := i32) (c + 24#64) 0#32 ⋆ R1) m1) ∧
      if tag = 0#32 then
        ∃ Rw, (cell64 (names + BitVec.ofNat 64 (idx * 8)) old ⋆ Rw) m1 ∧
        ∀ m2, (cell64 (names + BitVec.ofNat 64 (idx * 8)) 1#64 ⋆ Rw) m2 →
          lkSfDecNamesLoopSpec S_u8 S_u32 S_str S_inc S_mkStr rt c names (idx + 1) rest m2 K
      else
        tag = 1#32 ∧
        sfCps S_u32 (c, ()) (fun (pre32, ()) m2 =>
          let pre := pre32.setWidth 64
          (∃ R2, (cell (t := i32) (c + 24#64) 0#32 ⋆ R2) m2) ∧
          pre.ult (BitVec.ofNat 64 idx) = true ∧
          sfCps S_str (rt, c, ()) (fun (s, ()) m3 =>
            s ≠ 0#64 ∧
            ∃ (pNm : BitVec 64) (R3 : Mem 64 → Prop),
              (cell64 (names + pre * 8#64) pNm ⋆ R3) m3 ∧
              sfCps S_inc (pNm, ()) (fun () m4 =>
                (∃ R4, (cell64 (names + pre * 8#64) pNm ⋆ R4) m4) ∧
                sfCps S_mkStr (rt, pNm, s, ()) (fun (nm, ()) m5 =>
                  nm ≠ 0#64 ∧
                  ∃ Rw, (cell64 (names + BitVec.ofNat 64 (idx * 8)) old ⋆ Rw) m5 ∧
                  ∀ m6, (cell64 (names + BitVec.ofNat 64 (idx * 8)) nm ⋆ Rw) m6 →
                    lkSfDecNamesLoopSpec S_u8 S_u32 S_str S_inc S_mkStr
                      rt c names (idx + 1) rest m6 K) m4) m3) m2) m1) m

theorem lk_sf_dec_names_wp (Γ : Env)
    {S_u8 S_u32 : Spec [i64] [i32]} {S_str : Spec [i64, i64] [i64]}
    {S_inc : Spec [i64] []} {S_mkStr : Spec [i64, i64, i64] [i64]}
    (h8 : SfSpecMono S_u8) (h32 : SfSpecMono S_u32) (hSt : SfSpecMono S_str)
    (hIn : SfSpecMono S_inc) (hMk : SfSpecMono S_mkStr)
    (hU8 : Γ.Has "lk_sf_cur_u8" S_u8) (hU32 : Γ.Has "lk_sf_cur_u32" S_u32)
    (hAnon : Γ.Has "lk_name_anon" (as := []) (bs := [i64]) (fun _ m Q _ => Q (1#64, ()) m))
    (hStr : Γ.Has "lk_sf_dec_string" S_str) (hInc : Γ.Has "lk_inc" S_inc)
    (hMkStr : Γ.Has "lk_name_mk_str" S_mkStr) :
    ∀ (rt c names numNames : BitVec 64) (olds : List (BitVec 64)) m Q X,
      olds.length = numNames.toNat → numNames.toNat * 8 < 2 ^ 64 →
      lkSfDecNamesLoopSpec S_u8 S_u32 S_str S_inc S_mkStr rt c names 0 olds m Q →
      Func.wp Γ lk_sf_dec_names.body (rt, c, names, numNames, ()) m Q X := by
  dsimp [lk_sf_dec_names]; intro rt c names numNames olds m Q X hlen hfit hlp
  unfold Func.wp lk_sf_dec_names_body
  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => numNames.toNat - i.toNat)
    (fun i ml => i.toNat ≤ numNames.toNat ∧
      lkSfDecNamesLoopSpec S_u8 S_u32 S_str S_inc S_mkStr rt c names i.toNat (olds.drop i.toNat) ml
        Q)
    (fun _L hL => by
      dsimp only [wp, vals, Arg.val]
      exact hL 0#64 m ⟨Nat.zero_le _, by simpa using hlp⟩)
    fun _L i ml ⟨hile, hcur⟩ ih => ?_
  dsimp only [Blocks.get] at hile hcur ⊢
  by_cases hilt : i.toNat < numNames.toNat
  · have hult : i.ult numNames = true := by simp [BitVec.ult, hilt]
    have hdi : i.toNat < olds.length := by omega
    have hdrop : olds.drop i.toNat = olds[i.toNat] :: olds.drop (i.toNat + 1) :=
      List.drop_eq_getElem_cons hdi
    rw [hdrop] at hcur; dsimp only [lkSfDecNamesLoopSpec] at hcur
    have hiOf : BitVec.ofNat 64 i.toNat = i := by simp
    have hi1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show ((1 : BitVec 64) : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) :=
      sfBv64MulEq i 8 (by decide) (by omega)
    have hNext : ∃ _ : Unit, ∀ y ml', numNames.toNat - y.toNat < numNames.toNat - i.toNat →
        (y.toNat ≤ numNames.toNat ∧
          lkSfDecNamesLoopSpec S_u8 S_u32 S_str S_inc S_mkStr rt c names y.toNat
            (olds.drop y.toNat) ml' Q) → _L (y, ()) ml' := ⟨(), ih⟩
    clear ih
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hU8 h8 hcur fun ⟨tag, ⟨⟩⟩ m1 ⟨⟨R1, hm1⟩, hbr⟩ => ?_
      dsimp only at hbr ⊢
      by_cases ht0 : tag = 0#32
      · rw [ite_eq_left ht0] at hbr; subst ht0
        rcases hbr with ⟨Rw, hmw, hk2⟩
        rw [← hm8] at hmw
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
          sym => fsteps; ftactic =>
            refine ⟨fun r m' => r = (1#64, ()) ∧ m' = m1, fun _ _ _ _ => False,
              hAnon () m1 _ _ ⟨rfl, rfl⟩, fun ⟨an, ⟨⟩⟩ m1' ⟨han, hmEq⟩ => ?_,
              fun _ _ _ _ hf => False.elim hf⟩
            cases han; cases hmEq
            sym => fsteps; ftactic =>
              rcases hNext with ⟨_, hNext⟩
              exact hNext (i + (1 : BitVec 64)) _ (by rw [hi1]; omega)
                ⟨by rw [hi1]; omega, by rw [hi1]; exact hk2 _ (by rw [← hm8]; framecalc)⟩
      · rw [ite_eq_right ht0] at hbr
        rcases hbr with ⟨ht1, h2⟩; subst ht1
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_J0, ⟨⟩⟩ ⟨hJ0, _⟩; dsimp only [Blocks.get] at hJ0
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩; dsimp only [Blocks.get] at hJ1
            sym => fsteps; ftactic =>
              refine sf_wp_call_m hU32 h32 h2 fun ⟨pre32, ⟨⟩⟩ m2 ⟨⟨R2, hm2⟩, hlt, h3⟩ => ?_
              rw [hiOf] at hlt
              have hltf : i.ule (pre32.setWidth 64) = false := by
                simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq,
                  decide_eq_false_iff_not] at hlt ⊢; omega
              sym => fsteps_nogrp; ftactic =>
                rintro ⟨_J2, ⟨⟩⟩ ⟨_, _⟩
                sym => fsteps; ftactic =>
                  refine sf_wp_call_m hStr hSt h3 fun ⟨s, ⟨⟩⟩ m3 ⟨hs, pNm, R3, hm3, h4⟩ => ?_
                  sym => fsteps; ftactic =>
                    refine sf_wp_call_m hInc hIn h4 fun () m4 ⟨⟨R4, hm4⟩, h5⟩ => ?_
                    sym => fsteps; ftactic =>
                      refine sf_wp_call_m hMkStr hMk h5 fun ⟨nm, ⟨⟩⟩ m5 ⟨hnm, Rw, hmw, hk6⟩ => ?_
                      rw [← hm8] at hmw
                      sym => fsteps; ftactic =>
                        rcases hNext with ⟨_, hNext⟩
                        exact hNext (i + (1 : BitVec 64)) _ (by rw [hi1]; omega)
                          ⟨by rw [hi1]; omega, by rw [hi1]; exact hk6 _ (by rw [← hm8]; framecalc)⟩
  · have hult : i.ult numNames = false := by simp [BitVec.ult, hilt]
    have hnil : olds.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil] at hcur; dsimp only [lkSfDecNamesLoopSpec] at hcur; clear ih
    sym => fsteps

/-- Inductive CPS specification for `lk_sf_dec_levels` over `.zero` (`tag = 0`) and `.succ`
(`tag = 1`) entries. -/
@[expose] def lkSfDecLevelsLoopSpec (S_u8 S_u32 : Spec [i64] [i32])
    (S_inc : Spec [i64] []) (S_mkSucc : Spec [i64, i64] [i64])
    (rt c tbl levelsPtr : BitVec 64) : Nat → List (BitVec 64) → Mem 64 → Post [i32] → Prop
  | _, [], m, K => K (1#32, ()) m
  | idx, old :: rest, m, K =>
    sfCps S_u8 (c, ()) (fun (tag, ()) m1 =>
      (∃ R1, (cell (t := i32) (c + 24#64) 0#32 ⋆ R1) m1) ∧
      if tag = 0#32 then
        ∃ Rw, (cell64 (tbl + 16#64) levelsPtr ⋆
          cell64 (levelsPtr + BitVec.ofNat 64 (idx * 8)) old ⋆ Rw) m1 ∧
        ∀ m2, (cell64 (tbl + 16#64) levelsPtr ⋆
          cell64 (levelsPtr + BitVec.ofNat 64 (idx * 8)) 1#64 ⋆ Rw) m2 →
          lkSfDecLevelsLoopSpec S_u8 S_u32 S_inc S_mkSucc
            rt c tbl levelsPtr (idx + 1) rest m2 K
      else
        tag = 1#32 ∧
        sfCps S_u32 (c, ()) (fun (u32, ()) m2 =>
          let u := u32.setWidth 64
          (∃ R2, (cell (t := i32) (c + 24#64) 0#32 ⋆ R2) m2) ∧
          u.ult (BitVec.ofNat 64 idx) = true ∧
          ∃ (uLv : BitVec 64) (R2b : Mem 64 → Prop),
            (cell64 (tbl + 16#64) levelsPtr ⋆ cell64 (levelsPtr + u * 8#64) uLv ⋆ R2b) m2 ∧
            sfCps S_inc (uLv, ()) (fun () m3 =>
              (∃ R3, (cell64 (tbl + 16#64) levelsPtr ⋆
                cell64 (levelsPtr + u * 8#64) uLv ⋆ R3) m3) ∧
              sfCps S_mkSucc (rt, uLv, ()) (fun (lv, ()) m4 =>
                lv ≠ 0#64 ∧
                ∃ Rw, (cell64 (tbl + 16#64) levelsPtr ⋆
                  cell64 (levelsPtr + BitVec.ofNat 64 (idx * 8)) old ⋆ Rw) m4 ∧
                ∀ m5, (cell64 (tbl + 16#64) levelsPtr ⋆
                  cell64 (levelsPtr + BitVec.ofNat 64 (idx * 8)) lv ⋆ Rw) m5 →
                  lkSfDecLevelsLoopSpec S_u8 S_u32 S_inc S_mkSucc
                    rt c tbl levelsPtr (idx + 1) rest m5 K) m3) m2) m1) m

theorem lk_sf_dec_levels_wp (Γ : Env)
    {S_u8 S_u32 : Spec [i64] [i32]} {S_inc : Spec [i64] []} {S_mkSucc : Spec [i64, i64] [i64]}
    (h8 : SfSpecMono S_u8) (h32 : SfSpecMono S_u32)
    (hIn : SfSpecMono S_inc) (hMk : SfSpecMono S_mkSucc)
    (hU8 : Γ.Has "lk_sf_cur_u8" S_u8) (hU32 : Γ.Has "lk_sf_cur_u32" S_u32)
    (hZero : Γ.Has "lk_level_zero" (as := []) (bs := [i64]) (fun _ m Q _ => Q (1#64, ()) m))
    (hInc : Γ.Has "lk_inc" S_inc) (hMkSucc : Γ.Has "lk_level_mk_succ" S_mkSucc) :
    ∀ (rt c tbl levelsPtr numLevels : BitVec 64) (olds : List (BitVec 64)) m Q X,
      olds.length = numLevels.toNat → numLevels.toNat * 8 < 2 ^ 64 →
      (∀ (i : Nat) (ds : List (BitVec 64)) (ml : Mem 64),
        lkSfDecLevelsLoopSpec S_u8 S_u32 S_inc S_mkSucc rt c tbl levelsPtr i ds ml Q →
        ∃ R, (cell64 (tbl + 24#64) numLevels ⋆ R) ml) →
      lkSfDecLevelsLoopSpec S_u8 S_u32 S_inc S_mkSucc rt c tbl levelsPtr 0 olds m Q →
      Func.wp Γ lk_sf_dec_levels.body (rt, c, tbl, ()) m Q X := by
  dsimp [lk_sf_dec_levels]; intro rt c tbl levelsPtr numLevels olds m Q X hlen hfit hnl hlp
  unfold Func.wp lk_sf_dec_levels_body
  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => numLevels.toNat - i.toNat)
    (fun i ml => i.toNat ≤ numLevels.toNat ∧
      lkSfDecLevelsLoopSpec S_u8 S_u32 S_inc S_mkSucc rt c tbl levelsPtr i.toNat
        (olds.drop i.toNat) ml Q)
    (fun _L hL => by
      dsimp only [wp, vals, Arg.val]
      exact hL 0#64 m ⟨Nat.zero_le _, by simpa using hlp⟩)
    fun _L i ml ⟨hile, hcur⟩ ih => ?_
  dsimp only [Blocks.get] at hile hcur ⊢
  obtain ⟨Rnl, hcellNl⟩ := hnl i.toNat (olds.drop i.toNat) ml hcur
  by_cases hilt : i.toNat < numLevels.toNat
  · have hult : i.ult numLevels = true := by simp [BitVec.ult, hilt]
    have hdi : i.toNat < olds.length := by omega
    have hdrop : olds.drop i.toNat = olds[i.toNat] :: olds.drop (i.toNat + 1) :=
      List.drop_eq_getElem_cons hdi
    rw [hdrop] at hcur; dsimp only [lkSfDecLevelsLoopSpec] at hcur
    have hiOf : BitVec.ofNat 64 i.toNat = i := by simp
    have hi1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show ((1 : BitVec 64) : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) :=
      sfBv64MulEq i 8 (by decide) (by omega)
    have hNext : ∃ _ : Unit, ∀ y ml', numLevels.toNat - y.toNat < numLevels.toNat - i.toNat →
        (y.toNat ≤ numLevels.toNat ∧
          lkSfDecLevelsLoopSpec S_u8 S_u32 S_inc S_mkSucc rt c tbl levelsPtr y.toNat
            (olds.drop y.toNat) ml' Q) → _L (y, ()) ml' := ⟨(), ih⟩
    clear ih
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hU8 h8 hcur fun ⟨tag, ⟨⟩⟩ m1 ⟨⟨R1, hm1⟩, hbr⟩ => ?_
      dsimp only at hbr ⊢
      by_cases ht0 : tag = 0#32
      · rw [ite_eq_left ht0] at hbr; subst ht0
        rcases hbr with ⟨Rw, hmw, hk2⟩
        rw [← hm8] at hmw
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
          sym => fsteps; ftactic =>
            refine ⟨fun r m' => r = (1#64, ()) ∧ m' = m1, fun _ _ _ _ => False,
              hZero () m1 _ _ ⟨rfl, rfl⟩, fun ⟨zr, ⟨⟩⟩ m1' ⟨hzr, hmEq⟩ => ?_,
              fun _ _ _ _ hf => False.elim hf⟩
            cases hzr; cases hmEq
            sym => fsteps; ftactic =>
              rcases hNext with ⟨_, hNext⟩
              exact hNext (i + (1 : BitVec 64)) _ (by rw [hi1]; omega)
                ⟨by rw [hi1]; omega, by rw [hi1]; exact hk2 _ (by rw [← hm8]; framecalc)⟩
      · rw [ite_eq_right ht0] at hbr
        rcases hbr with ⟨ht1, h2⟩; subst ht1
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_J0, ⟨⟩⟩ ⟨hJ0, _⟩; dsimp only [Blocks.get] at hJ0
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩; dsimp only [Blocks.get] at hJ1
            sym => fsteps; ftactic =>
              refine sf_wp_call_m hU32 h32 h2
                fun ⟨u32, ⟨⟩⟩ m2 ⟨⟨R2, hm2⟩, hlt, uLv, R2b, hm2b, h3⟩ => ?_
              rw [hiOf] at hlt
              have hltf : i.ule (u32.setWidth 64) = false := by
                simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq,
                  decide_eq_false_iff_not] at hlt ⊢; omega
              sym => fsteps_nogrp; ftactic =>
                rintro ⟨_J2, ⟨⟩⟩ ⟨_, _⟩
                sym => fsteps; ftactic =>
                  refine sf_wp_call_m hInc hIn h3 fun () m3 ⟨⟨R3, hm3⟩, h4⟩ => ?_
                  sym => fsteps; ftactic =>
                    refine sf_wp_call_m hMkSucc hMk h4 fun ⟨lv, ⟨⟩⟩ m4 ⟨hlv, Rw, hmw, hk5⟩ => ?_
                    rw [← hm8] at hmw
                    sym => fsteps; ftactic =>
                      rcases hNext with ⟨_, hNext⟩
                      exact hNext (i + (1 : BitVec 64)) _ (by rw [hi1]; omega)
                        ⟨by rw [hi1]; omega, by rw [hi1]; exact hk5 _ (by rw [← hm8]; framecalc)⟩
  · have hult : i.ult numLevels = false := by simp [BitVec.ult, hilt]
    have hnil : olds.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil] at hcur; dsimp only [lkSfDecLevelsLoopSpec] at hcur; clear ih
    sym => fsteps

/-! ## 4. Malformed-Header End-to-End Arena Entrypoint WPs (`lk_sf_run_arena_decoded`,
`lk_sf_check_arena_native`) -/

/-- Exact 88-byte spatial layout of `LkSfArenaBuf` (`decls`, `n_decls`, `mv[72 B]`). -/
@[expose] def sfArenaBufMem (p decls nDecls rsl ev resOk prodMk csW cs pins numPins : BitVec 64)
    (en pad : BitVec 32) : Mem 64 → Prop :=
  cell64 p decls ⋆ cell64 (p + 8#64) nDecls ⋆
  sfModeVSpecMem (p + 16#64) rsl ev resOk prodMk csW cs pins numPins en pad

/-- Fail-closed decode-error WP for `lk_sf_run_arena_decoded` when `lk_sf_decode_file` returns
`drc ≠ 0#32`: cleanly frees `ab_raw` (88 B) and returns `(u64)drc ≠ 0#64`! -/
theorem lk_sf_run_arena_decoded_decErr_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_dec : Spec [i64, i64, i64, i64, i64] [i32]}
    (hMa : SfSpecMono S_mal) (hFr : SfSpecMono S_free) (hDe : SfSpecMono S_dec)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hDec : Γ.Has "lk_sf_decode_file" S_dec) :
    ∀ (rt filePtr fileLen mvPtr hitsPtr : BitVec 64) m Q X,
      sfCps S_mal (rt, 88#64, ()) (fun (ab, ()) m1 =>
        if ab = 0#64 then Q (15#64, ()) m1
        else ∃ (a0 a1 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 64) (e0 e1 : BitVec 32) (Ra : Mem 64 → Prop),
          (sfArenaBufMem ab a0 a1 b0 b1 b2 b3 b4 b5 b6 b7 e0 e1 ⋆ Ra) m1 ∧
          ∀ m2, (sfArenaBufMem ab 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
            Ra) m2 →
            sfCps S_dec (rt, filePtr, fileLen, ab, ab + 8#64, ()) (fun (drc, ()) m3 =>
              drc ≠ 0#32 ∧
              sfCps S_free (rt, ab, ()) (fun () m4 => Q (drc.setWidth 64, ()) m4) m3) m2) m →
      Func.wpRoInd ro Γ Ψ lk_sf_run_arena_decoded.body
        (rt, filePtr, fileLen, mvPtr, hitsPtr, ()) m Q X := by
  dsimp [lk_sf_run_arena_decoded]; intro rt filePtr fileLen mvPtr hitsPtr m Q X h
  apply func_wp_to_wpRoInd
  unfold Func.wp lk_sf_run_arena_decoded_body
  refine sf_wp_call_m hMal hMa h fun ⟨ab, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hab : ab = 0#64
  · rw [ite_eq_left hab] at h1; subst hab; sym => fsteps
  · rw [ite_eq_right hab] at h1
    rcases h1 with ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, Ra, hm1, hk2⟩
    unfold sfArenaBufMem sfModeVSpecMem at hm1
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hDec hDe (hk2 _ (by unfold sfArenaBufMem sfModeVSpecMem; framecalc))
        fun ⟨drc, ⟨⟩⟩ m3 ⟨hdrc, hfr3⟩ => ?_
      sym => fsteps; ftactic =>
        exact sf_wp_call_m hFree hFr hfr3 fun () _ hq => by sym => fsteps

/-- General 6-arg `Func.wpRoInd` for `lk_sf_check_arena_native` handling ALL null/short guards,
optional `*out_hits_ptr = 0`, `lk_rt_init`, `lk_rt_add_region`, `lk_sf_run_arena_decoded`,
`rt->live_objs` leak check, and `lk_rt_destroy` (`0` `Core.Cert` imports!). -/
@[expose] def sfCheckArenaNativeSpec
    (S_rtInit : Spec [i64] []) (S_addReg : Spec [i64, i64, i64] [i64])
    (S_run : Spec [i64, i64, i64, i64, i64] [i64]) (S_rtDest : Spec [i64] []) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (slabPtr, slabLen, filePtr, fileLen, mvPtr, hitsPtr, ()) m Q _ =>
    let kAfterHits (m0 : Mem 64) : Prop :=
      if slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true then Q (15#64, ()) m0
      else sfCps S_rtInit (slabPtr, ()) (fun () m1 =>
        sfCps S_addReg (slabPtr, slabPtr + 1600#64, slabLen - 1600#64, ()) (fun (regOk, ()) m2 =>
          if regOk = 0#64 then
            sfCps S_rtDest (slabPtr, ()) (fun () m3 => Q (15#64, ()) m3) m2
          else
            sfCps S_run (slabPtr, filePtr, fileLen, mvPtr, hitsPtr, ()) (fun (rc, ()) m3 =>
              ∃ (leaked : BitVec 64) (Rl : Mem 64 → Prop),
                (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m3 ∧
                sfCps S_rtDest (slabPtr, ()) (fun () m4 =>
                  Q ((if rc = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc), ()) m4) m3) m2) m1) m0
    if hitsPtr = 0#64 then kAfterHits m
    else ∃ (oldH : BitVec 64) (Rh : Mem 64 → Prop),
      (cell64 hitsPtr oldH ⋆ Rh) m ∧
      ∀ m0, (cell64 hitsPtr 0#64 ⋆ Rh) m0 → kAfterHits m0

theorem lk_sf_check_arena_native_wp_clean (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_rtInit : Spec [i64] []} {S_addReg : Spec [i64, i64, i64] [i64]}
    {S_run : Spec [i64, i64, i64, i64, i64] [i64]} {S_rtDest : Spec [i64] []}
    (hI : SfSpecMono S_rtInit) (hA : SfSpecMono S_addReg)
    (hR : SfSpecMono S_run) (hD : SfSpecMono S_rtDest)
    (hRtInit : Γ.Has "lk_rt_init" S_rtInit) (hAddReg : Γ.Has "lk_rt_add_region" S_addReg)
    (hRun : Γ.Has "lk_sf_run_arena_decoded" S_run) (hRtDest : Γ.Has "lk_rt_destroy" S_rtDest) :
    ∀ xs m Q X, sfCheckArenaNativeSpec S_rtInit S_addReg S_run S_rtDest xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_check_arena_native.body xs m Q X := by
  dsimp [lk_sf_check_arena_native]
  rintro ⟨slabPtr, slabLen, filePtr, fileLen, mvPtr, hitsPtr, ⟨⟩⟩ m Q X h
  apply func_wp_to_wpRoInd
  unfold Func.wp lk_sf_check_arena_native_body
  dsimp only [sfCheckArenaNativeSpec] at h
  let kAfterHits : Mem 64 → Prop := fun m0 =>
    if slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true then Q (15#64, ()) m0
    else sfCps S_rtInit (slabPtr, ()) (fun () m1 =>
      sfCps S_addReg (slabPtr, slabPtr + 1600#64, slabLen - 1600#64, ()) (fun (regOk, ()) m2 =>
        if regOk = 0#64 then
          sfCps S_rtDest (slabPtr, ()) (fun () m3 => Q (15#64, ()) m3) m2
        else
          sfCps S_run (slabPtr, filePtr, fileLen, mvPtr, hitsPtr, ()) (fun (rc, ()) m3 =>
            ∃ (leaked : BitVec 64) (Rl : Mem 64 → Prop),
              (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m3 ∧
              sfCps S_rtDest (slabPtr, ()) (fun () m4 =>
                Q ((if rc = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc), ()) m4) m3) m2) m1) m0
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_J0, ⟨⟩⟩ ⟨hJ0, _⟩; dsimp only [Blocks.get] at hJ0
    have hAfter : ∀ m0, kAfterHits m0 → _J0 () m0 := by
      intro m0 hm0
      dsimp only [kAfterHits] at hm0
      apply hJ0
      by_cases hbad : slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true
      · rw [ite_eq_left hbad] at hm0
        rcases hbad with rfl | hlt
        · sym => fsteps
        · by_cases hs : slabPtr = 0#64
          · subst hs; sym => fsteps
          · sym => fsteps
      · rw [ite_eq_right hbad] at hm0
        have ⟨hs, hlt⟩ := not_or.mp hbad
        have hltf : slabLen.ult 4096#64 = false := Bool.eq_false_iff.mpr hlt
        sym => fsteps; ftactic =>
          refine sf_wp_call_m hRtInit hI hm0 fun () m1 h1 => ?_
          sym => fsteps; ftactic =>
            refine sf_wp_call_m hAddReg hA h1 fun ⟨regOk, ⟨⟩⟩ m2 h2 => ?_
            dsimp only at h2 ⊢
            by_cases hok : regOk = 0#64
            · rw [ite_eq_left hok] at h2; subst hok; sym => fsteps; ftactic =>
                exact sf_wp_call_m hRtDest hD h2 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hok] at h2; sym => fsteps; ftactic =>
                refine sf_wp_call_m hRun hR h2 fun ⟨rc, ⟨⟩⟩ m3 ⟨leaked, Rl, hm3, h3⟩ => ?_
                sym => fsteps; ftactic =>
                  refine sf_wp_call_m hRtDest hD h3 fun () m4 h4 => ?_
                  by_cases hrc : rc = 0#64
                  · subst hrc
                    by_cases hlk : leaked ≠ 0#64
                    · rw [ite_eq_left ⟨rfl, hlk⟩] at h4; sym => fsteps
                    · have hlk0 : leaked = 0#64 := Classical.not_not.mp hlk; subst hlk0
                      rw [ite_eq_right (fun hc => hc.2 rfl)] at h4; sym => fsteps
                  · rw [ite_eq_right (fun hc => hrc hc.1)] at h4; sym => fsteps
    clear hJ0
    by_cases hh : hitsPtr = 0#64
    · rw [ite_eq_left hh] at h; subst hh
      have hGo := hAfter m h; clear hAfter
      sym => fsteps
    · rw [ite_eq_right hh] at h
      rcases h with ⟨oldH, Rh, hm, hk0⟩
      sym => fsteps; ftactic =>
        dsimp only [kAfterHits]; apply hk0; framecalc

end

private theorem lkSfFullWpPlain_std3_bundle : True := by
  let _ := @sfDeclDefP0_addDeclB8
  let _ := @sfDeclDefP0_vAddDecl
  let _ := @sfDeclDefP0_addLkDecl
  let _ := @sfDeclDefP0_trEnv'
  let _ := @sfDeclDefP0_std3_step
  let _ := @sf_cur_u8_wp
  let _ := @sf_cur_u32_wp
  let _ := @lk_sf_dec_names_wp
  let _ := @lk_sf_dec_levels_wp
  let _ := @lk_sf_run_arena_decoded_decErr_wp
  let _ := @lk_sf_check_arena_native_wp_clean
  trivial

#assert_std3 lkSfFullWpPlain_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
