/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase
import LeanQbe.T.Det.OpDet
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Det.BoundaryKit
import LeanQbe.T.Det.BoundaryTactics
import LeanQbe.T.Det.Frame
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack Kissat Workspace Initialization Relocation & Same-Placement Normalization
(`SingleFile/UnivNativeBinSlabIndepKissatInit`)

100% arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`):
1. `ZSKissatPreInitRel` + `zsCheckPreArenas` / `zsCheckPostArenas` (`t_kernel_rfl` on
   `fnInitStateImpl`!): handles `kissat_init_state_impl` directly from raw `zsKissatWorkScalEq`
   workspaces (including `zeroByteArray`, Bitblast's `[0..128)` `BVHdr` overlay, and CEC's
   Kitten-reused `sat_buf`) for BOTH cross-placement (`ρ_canon → ρ₂`) AND same-placement (`ρ → ρ`).
2. `zs_postArenas_preserves_41ptrs`, `zs_postArenas_self_eq`, `zs_postArenas_lockstep`,
   `zs_cal_postInit_canon`.
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepKissatInit leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInit

open _root_.Std _root_.Std.ExtHashMap
open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Det
open LeanQbe.T.Native
open LeanQbe.T.Det.BoundaryKit
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCmp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepOp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBoundary
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck01
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck12
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase

public section

/-! ## 1. Phase-Switching Pre-Init Relation & Checker (`fnInitStateImpl`) -/

/-- Pre-`init_arenas` memory relation: identical domain, mappedness, and scalar bytes across `ρ₁`
and `ρ₂` (ZERO requirements on the `42` pointer slots of `FullHdr`), plus `d.cur` bounded agreement
once `curSet = true`! -/
structure ZSKissatPreInitRel (ρ₁ ρ₂ : Placement) (curSet : Bool) (m₁ m₂ : Mem 64) : Prop where
  dom₁ : ∀ p, (m₁.get? p).isSome = true → zsInDom kissatZSCfg ρ₁ p
  dom₂ : ∀ p, (m₂.get? p).isSome = true → zsInDom kissatZSCfg ρ₂ p
  mappedEq : ∀ r < 3, ∀ off < ρ₁.size r,
    (m₁.get? (ρ₁.base r + BitVec.ofNat 64 off)).isSome =
    (m₂.get? (ρ₂.base r + BitVec.ofNat 64 off)).isSome
  scalarBytes : ∀ r < 3, ∀ off < ρ₁.size r, kissatZSCfg.isScalarByte r off = true →
    m₁.get? (ρ₁.base r + BitVec.ofNat 64 off) = m₂.get? (ρ₂.base r + BitVec.ofNat 64 off)
  curOk : curSet = true →
    ∃ off ≤ ρ₁.size 0,
      loadVal m₁ i64 (ρ₁.base 1 + 2320#64) = some (ρ₁.base 0 + BitVec.ofNat 64 off) ∧
      loadVal m₂ i64 (ρ₂.base 1 + 2320#64) = some (ρ₂.base 0 + BitVec.ofNat 64 off)

@[expose] def zsInitSigs : ZSSigTable :=
  [ ("kissat_parse_header", zsKmkSig [zsKInPtr, zsKInPtr, zsKHdr] [zsKScal])
  , ("kissat_fixed_bytes", zsKpureScalSig 1 1)
  , ("kissat_calc_max_vars", zsKpureScalSig 4 1)
  , ("kissat_calc_extend_cap", zsKpureScalSig 1 1)
  , ("kissat_calc_scratch_cap", zsKpureScalSig 1 1)
  , ("kissat_init_arenas", zsKmkSig [zsKHdr, zsKHdr, zsKScal, zsKScal] [])
  , ("kissat_init_header", zsKhdrScalSig 4 0)
  , ("kissat_zero_tables_part1", zsKhdrScalSig 1 0)
  , ("kissat_zero_tables_part2", zsKhdrScalSig 1 0) ]

@[expose] def zsPostInitSigs : ZSSigTable :=
  [ ("kissat_init_header", zsKhdrScalSig 4 0)
  , ("kissat_zero_tables_part1", zsKhdrScalSig 1 0)
  , ("kissat_zero_tables_part2", zsKhdrScalSig 1 0) ]

@[expose] def zsIsHdrScalarLoad (t : Ty) (k : ZSRKind) : Bool :=
  match k with
  | .hdr 1 lo hi _ => zsCheckScalarSpan fullM6HdrDesc lo hi t.bytes
  | _ => false

/-- Linear post-`kissat_init_arenas` checker (`let_` + `init_header` / `zero_tables_part1..2`
+ `ret true`). -/
@[expose] def zsCheckPostArenas {rs : List Ty} (nv : Nat) (env : Trie ZSVarInfo)
    (tf : TFlat rs) : Bool :=
  match tf with
  | .let_ (ts := ts) op k =>
      match zsCheckOp kissatZSCfg nv env op with
      | some vis =>
          if vis.length == ts.length then
            zsCheckPostArenas (nv + ts.length) (zsInsertVarInfos env nv vis) k
          else false
      | none => false
  | .call f bs args k _ =>
      if f == "kissat_init_header" || f == "kissat_zero_tables_part1" ||
         f == "kissat_zero_tables_part2" then
        match (zsSigTableLookup zsInitSigs f).find? fun sig =>
            sig.retKinds.length == bs.length &&
              zsCheckArgSubtypes kissatZSCfg nv env args sig.argKinds with
        | some sig => zsCheckPostArenas (nv + bs.length) (zsInsertRKinds env nv sig.retKinds) k
        | none => false
      else false
  | .ret vs =>
      match rs, vs with
      | [.bool], (.imm true, ()) => true
      | _, _ => false
  | _ => false

mutual
/-- Pre-`kissat_init_arenas` checker (pure scalar `load`/`store` in `FullHdr`, `parse_header`,
pure scalar callees, and phase switch at `kissat_init_arenas`). -/
@[expose] def zsCheckPreArenas (curSet : Bool) {rs : List Ty}
    (ls : List (List ZSLabelSpec)) (nv : Nat) (env : Trie ZSVarInfo)
    (tf : TFlat rs) : Bool :=
  match tf with
  | .let_ (ts := ts) op k =>
      match zsCheckOp kissatZSCfg nv env op with
      | some vis =>
          if vis.length == ts.length then
            zsCheckPreArenas curSet ls (nv + ts.length) (zsInsertVarInfos env nv vis) k
          else false
      | none => false
  | .load t a k =>
      match zsArgInfo nv env i64 a with
      | some ai =>
          if zsIsHdrScalarLoad t ai.kind then
            zsCheckPreArenas curSet ls (nv + 1)
              (env.insert nv (.ofKind (.scal (zsLoadScalInfo t)))) k
          else false
      | none => false
  | .store (t := t) v a k =>
      match zsArgInfo nv env t v, zsArgInfo nv env i64 a with
      | some vi, some ai =>
          if vi.kind.isScal && zsIsHdrScalarLoad t ai.kind then
            zsCheckPreArenas curSet ls nv env k
          else false
      | _, _ => false
  | .call f bs args k _ =>
      match (zsSigTableLookup zsInitSigs f).find? fun sig =>
          sig.retKinds.length == bs.length &&
            zsCheckArgSubtypes kissatZSCfg nv env args sig.argKinds with
      | some sig =>
          if f == "kissat_init_arenas" then
            curSet && bs == [] && zsCheckPostArenas nv env k
          else if f == "kissat_parse_header" then
            bs == [.bool] && zsCheckPreArenas true ls (nv + 1)
              (zsInsertRKinds env nv sig.retKinds) k
          else if f == "kissat_fixed_bytes" || f == "kissat_calc_max_vars" ||
                  f == "kissat_calc_extend_cap" || f == "kissat_calc_scratch_cap" then
            bs == [i64] && zsCheckPreArenas curSet ls (nv + 1)
              (zsInsertRKinds env nv sig.retKinds) k
          else false
      | none => false
  | .jnz c t e =>
      match zsArgInfo nv env .bool c with
      | some ci =>
          ci.kind.isScal &&
            zsCheckPreArenas curSet ls nv (zsApplyBranchRefs env ci.trueRefs) t &&
            zsCheckPreArenas curSet ls nv (zsApplyBranchRefs env ci.falseRefs) e
      | none => false
  | .jump (ts := ts) j args =>
      match zsLookupLabelSpec ls j with
      | some (ts', ks) =>
          Ty.listBeq ts ts' && zsCheckArgSubtypes kissatZSCfg nv env args ks
      | none => false
  | .ret vs =>
      match rs, vs with
      | [.bool], (.imm false, ()) => true
      | _, _ => false
  | .group (sig := bsig) bodies k =>
      match zsPushLabelSpecs .empty bsig 0 [] with
      | some frame =>
          let ls' := frame :: ls
          zsCheckPreBlocks curSet ls' nv env bodies &&
            zsCheckPreArenas curSet ls' nv env k
      | none => false
  | _ => false

@[expose] def zsCheckPreBlocks (curSet : Bool) {rs : List Ty}
    (ls : List (List ZSLabelSpec)) (nv : Nat) (env : Trie ZSVarInfo) :
    {sig : List (List Ty)} → TBlocks rs sig → Bool
  | [], .nil => true
  | ts :: _, .cons b bs =>
      let ks := ts.map fun _ => .scal .any
      zsCheckPreArenas curSet ls (nv + ts.length) (zsInsertRKinds env nv ks) b &&
        zsCheckPreBlocks curSet ls nv env bs
end

theorem zs_fnInitStateImpl_checkPreArenas :
    zsCheckPreArenas false [] 5
      (zsInsertRKinds Trie.empty 0 [zsKInPtr, zsKInPtr, zsKHdr, zsKScal, zsKScal])
      (reifyFunc fnInitStateImpl.body) = true := by
  t_kernel_rfl

/-! ## 2. Run-2 Eval Helpers & `FullHdr` Slot Load -/

theorem zs_kHdr_eq {ρ₁ ρ₂ : Placement} {x₁ x₂ : BitVec 64}
    (h : ZSValRel kissatZSCfg ρ₁ ρ₂ zsKHdr i64 x₁ x₂) :
    x₁ = ρ₁.base 1 + 2304#64 ∧ x₂ = ρ₂.base 1 + 2304#64 := by
  rcases h with ⟨_, o, hlo, hhi, _, _, rfl, rfl⟩
  have ho : o = 2304 := by omega
  subst ho; exact ⟨rfl, rfl⟩

private theorem zs_initHeaderUpd_ptr (hd : FullHdr) (mv max_v fuel : BitVec 64)
    (a : ArrayFieldTag) :
    ArrayFieldTag.ptr (initHeaderUpd hd mv max_v fuel) a = ArrayFieldTag.ptr hd a := by
  cases a <;> rfl

private theorem zs_wordsToBytes_len (ws : List (BitVec 64)) :
    (zsWordsToBytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [zsWordsToBytes, List.flatMap_cons, List.length_append,
      Int.toBytes_length, List.length_cons] at ih ⊢; omega

theorem zs_fullHdr_toBytes_len (hd : FullHdr) : hd.toBytes.length = 1152 := by
  rw [zsFullHdrToBytes_eq_wordsToBytes, zs_wordsToBytes_len, zsFullHdrWords_length]

theorem zs_fullHdr_loadVal_slot_sep {hd : FullHdr} {hp : BitVec 64} {m : Mem 64}
    {R : Mem 64 → Prop} (h : (Eq (hd.At hp) ⋆ R) m) {j : Nat} (hj : j < 144) :
    loadVal m i64 (hp + BitVec.ofNat 64 (8 * j)) =
      some ((zsFullHdrWords hd)[j]'(by rw [zsFullHdrWords_length]; exact hj)) := by
  rw [sep_iff] at h; obtain ⟨_, r, hu, hdj, rfl, _⟩ := h
  have hbs : m.loadBytes (hp + BitVec.ofNat 64 (8 * j)) 8 =
      some (Int.toBytes 8 ((zsFullHdrWords hd)[j]'(by
        rw [zsFullHdrWords_length]; exact hj)).toInt) := by
    rw [zs_loadBytes_eq_some_iff]
    refine ⟨Int.toBytes_length _ _, fun i hi => ?_⟩
    have hidx : 8 * j + i < 1152 := by omega
    have hlen := zs_fullHdr_toBytes_len hd
    have hga : (hd.At hp).get? (hp + BitVec.ofNat 64 (8 * j + i)) =
        some ((Int.toBytes 8 ((zsFullHdrWords hd)[j]'(by
          rw [zsFullHdrWords_length]; exact hj)).toInt)[i]'(by
          rw [Int.toBytes_length]; exact hi)) := by
      change (hd.toBytes.At hp).get? _ = _
      rw [get?_At_idx hd.toBytes hp (8 * j + i) (by omega) (by omega),
        List.getElem?_eq_getElem (by omega)]
      apply congrArg some
      have hwb := zsFullHdrToBytes_eq_wordsToBytes hd
      have hget : (hd.toBytes)[8 * j + i]'(by omega) =
          (zsWordsToBytes (zsFullHdrWords hd))[8 * j + i]'(by
            rw [zs_wordsToBytes_len, zsFullHdrWords_length]; omega) := by simp only [hwb]
      rw [hget]
      have hdiv : (8 * j + i) / 8 = j := by omega
      have hmod : (8 * j + i) % 8 = i := by omega
      have hge : ∀ (ws : List (BitVec 64)) (k : Nat) (hk : k < 8 * ws.length),
          (zsWordsToBytes ws)[k]'(by rw [zs_wordsToBytes_len]; exact hk) =
            (Int.toBytes 8 (ws[k / 8]'(by omega)).toInt)[k % 8]'(by
              rw [Int.toBytes_length]; omega) := by
        intro ws; induction ws with
        | nil => intro k hk; simp at hk
        | cons w ws ih =>
          intro k hk; simp only [zsWordsToBytes, List.flatMap_cons]
          by_cases hlt : k < 8
          · rw [List.getElem_append_left (by rw [Int.toBytes_length]; exact hlt)]
            simp only [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, List.getElem_cons_zero]
          · rw [List.getElem_append_right (by rw [Int.toBytes_length]; omega)]
            simp only [Int.toBytes_length]
            have hrec := ih (k - 8) (by simp only [List.length_cons] at hk; omega)
            have hd1 : k / 8 = (k - 8) / 8 + 1 := by omega
            have hm1 : (k - 8) % 8 = k % 8 := by omega
            simp only [hd1, hm1, List.getElem_cons_succ] at hrec ⊢; exact hrec
      rw [hge (zsFullHdrWords hd) (8 * j + i) (by rw [zsFullHdrWords_length]; omega)]
      simp only [hdiv, hmod]
    have hnot : hp + BitVec.ofNat 64 (8 * j + i) ∉ r := by
      intro hmr
      have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj
        (hp + BitVec.ofNat 64 (8 * j + i))
      rw [inter_eq, mem_inter_iff] at hbot
      exact hbot ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr
        (by rw [← ExtHashMap.get?_eq_getElem?, hga]; rfl), hmr⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hu, union_comm_of_disjoint _ _ hdj,
      ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union,
      Std.ExtHashMap.getElem?_eq_none hnot, Option.or_none, ← ExtHashMap.get?_eq_getElem?, hga,
      List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hi)]
  have hlv : loadVal m i64 (hp + BitVec.ofNat 64 (8 * j)) =
      some (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8
        ((zsFullHdrWords hd)[j]'(by rw [zsFullHdrWords_length]; exact hj)).toInt))) := by
    unfold loadVal; dsimp only [Ty.bytes, Ty.size]; rw [mem_loadInt_def, hbs]; rfl
  rw [hlv, BitVec.ofInt_ofBytes_toBytes 64 8 rfl _]

theorem zs_fullHdr_loadVal_arrSlot {hd : FullHdr} {hp : BitVec 64} {m : Mem 64}
    {R : Mem 64 → Prop} (h : (Eq (hd.At hp) ⋆ R) m) (a : ArrayFieldTag) :
    loadVal m i64 (hp + BitVec.ofNat 64 (8 * zsArrayFieldSlot a)) =
      some (ArrayFieldTag.ptr hd a) := by
  rw [zs_fullHdr_loadVal_slot_sep h (zs_arrayFieldSlot_lt a), zs_arrayFieldSlot_word]

private theorem zs_find_internal_mem {nm : Sym}
    (hs : (Internal.fns.find? (·.name == nm)).isSome = true) :
    (Internal.fns.find? (·.name == nm)).getD fnSolveBytes ∈ kissatModule.fns := by
  have h : (Internal.fns.find? (·.name == nm)).getD fnSolveBytes ∈ Internal.fns := by
    cases hf : Internal.fns.find? (·.name == nm) with
    | none => simp [hf] at hs
    | some fn => exact List.mem_of_find?_eq_some hf
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

private theorem zs_castTy_refl_i : ∀ (t : Ty) (x : Val t), castTy t t x = some x
  | .bool, _ => rfl
  | .bits _, _ => by simp [castTy]
  | .float _, _ => by simp [castTy]
  | .pair a b, x => by
    dsimp only [castTy]
    cases h1 : tyDecEq a a with
    | isFalse h => exact absurd rfl h
    | isTrue _ =>
      cases h2 : tyDecEq b b with
      | isFalse h => exact absurd rfl h
      | isTrue _ => rfl

private theorem zs_castTy_eq_ty_i : ∀ {t₁ t₂ : Ty} {x : Val t₁} {y : Val t₂},
    castTy t₁ t₂ x = some y → t₁ = t₂
  | .bool, .bool, _, _, _ => rfl
  | .bits n₁, .bits n₂, _, _, h => by
    simp only [castTy] at h; split at h
    · next hn => exact congrArg Ty.bits hn
    · cases h
  | .float f₁, .float f₂, _, _, h => by
    simp only [castTy] at h; split at h
    · next hf => exact congrArg Ty.float hf
    · cases h
  | .pair a₁ b₁, .pair a₂ b₂, _, _, h => by
    dsimp only [castTy] at h
    cases h1 : tyDecEq a₁ a₂ with
    | isFalse _ => rw [h1] at h; cases h
    | isTrue ha =>
      cases h2 : tyDecEq b₁ b₂ with
      | isFalse _ => rw [h1, h2] at h; cases h
      | isTrue hb => rw [ha, hb]
  | .bool, .bits _, _, _, h | .bool, .float _, _, _, h | .bool, .pair _ _, _, _, h
  | .bits _, .bool, _, _, h | .bits _, .float _, _, _, h | .bits _, .pair _ _, _, _, h
  | .float _, .bool, _, _, h | .float _, .bits _, _, _, h | .float _, .pair _ _, _, _, h
  | .pair _ _, .bool, _, _, h | .pair _ _, .bits _, _, _, h | .pair _ _, .float _, _, _, h => by
    cases h

theorem zs_evalArg_some_i {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {t : Ty} {a : Arg K t} {vi : ZSVarInfo}
    (hai : zsArgInfo nv env t a = some vi) {v₁ : Val t} (he₁ : evalArg vs₁ a = some v₁) :
    ∃ v₂, evalArg vs₂ a = some v₂ := by
  cases a with
  | imm c => exact ⟨c, rfl⟩
  | var idx =>
    dsimp only [zsArgInfo] at hai
    split at hai
    · next hlt =>
      have hj : ∀ a b : Nat, a < b → b - 1 - a < b ∧ b - 1 - (b - 1 - a) = a :=
        fun _ _ _ => by omega
      obtain ⟨hlv, hsub⟩ := hj idx nv hlt
      obtain ⟨t', x₁, x₂, hg1, hg2, _⟩ := henv.entries (nv - 1 - idx) vi hlv hai
      rw [hsub] at hg1 hg2
      dsimp only [evalArg, lookupV] at he₁ ⊢
      rw [hg1] at he₁; rw [hg2]
      obtain rfl := zs_castTy_eq_ty_i he₁
      exact ⟨x₂, zs_castTy_refl_i t' x₂⟩
    · cases hai

theorem zs_evalArgs_some_sub_i {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts} {ks : List ZSRKind} {xs₁ : Tup Val ts},
      zsCheckArgSubtypes cfg nv env args ks = true → evalArgs vs₁ args = some xs₁ →
      ∃ xs₂, evalArgs vs₂ args = some xs₂
  | [], (), [], (), _, _ => ⟨(), rfl⟩
  | _ :: _, (a, rest), k :: ks, (x₁, xr₁), hsub, he => by
      dsimp only [zsCheckArgSubtypes] at hsub
      cases hai : zsArgInfo nv env _ a with
      | none => rw [hai] at hsub; cases hsub
      | some ai =>
        rw [hai] at hsub; dsimp only at hsub
        have hrest := (Bool.and_eq_true_iff.mp hsub).2
        dsimp only [evalArgs] at he ⊢
        cases ha1 : evalArg vs₁ a with
        | none => rw [ha1] at he; cases he
        | some v1 =>
          rw [ha1] at he; dsimp only [bind, Option.bind] at he
          cases hr1 : evalArgs vs₁ rest with
          | none => rw [hr1] at he; cases he
          | some vr1 =>
            obtain ⟨v2, ha2⟩ := zs_evalArg_some_i henv hai ha1
            obtain ⟨vr2, hr2⟩ := zs_evalArgs_some_sub_i henv hrest hr1
            exact ⟨(v2, vr2), by rw [ha2, hr2]; rfl⟩
  | _ :: _, _, [], _, hsub, _ => by cases hsub
  | [], _, _ :: _, _, hsub, _ => by cases hsub

theorem zs_evalOp_some_i {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {rs : List Ty} (op : Op K rs) {vis : List ZSVarInfo}
    (hchk : zsCheckOp cfg nv env op = some vis) {r₁ : Tup Val rs} (he₁ : evalOp vs₁ op = some r₁) :
    ∃ r₂, evalOp vs₂ op = some r₂ := by
  have hev_all : ∀ {ts : List Ty} {args : Tup (Arg K) ts} {xs₁ : Tup Val ts},
      zsCheckAllScalArgs nv env args = true → evalArgs vs₁ args = some xs₁ →
      ∃ xs₂, evalArgs vs₂ args = some xs₂ := by
    intro ts; induction ts with
    | nil => intro _ _ _ _; exact ⟨(), rfl⟩
    | cons t ts ih =>
      intro ⟨a, rest⟩ ⟨x₁, xr₁⟩ hsc he
      dsimp only [zsCheckAllScalArgs] at hsc
      cases hai : zsArgInfo nv env t a with
      | none => rw [hai] at hsc; cases hsc
      | some ai =>
        rw [hai] at hsc
        have hrest := (Bool.and_eq_true_iff.mp hsc).2
        dsimp only [evalArgs] at he ⊢
        cases ha1 : evalArg vs₁ a with
        | none => rw [ha1] at he; cases he
        | some v1 =>
          rw [ha1] at he; dsimp only [bind, Option.bind] at he
          cases hr1 : evalArgs vs₁ rest with
          | none => rw [hr1] at he; cases he
          | some vr1 =>
            obtain ⟨v2, ha2⟩ := zs_evalArg_some_i henv hai ha1
            obtain ⟨vr2, hr2⟩ := ih hrest hr1
            exact ⟨(v2, vr2), by rw [ha2, hr2]; rfl⟩
  unfold zsCheckOp at hchk
  split at hchk
  · cases hchk
  · rcases op with ⟨code, args⟩
    dsimp only at hchk he₁ ⊢
    have hfallChk : (if zsCheckAllScalArgs nv env args then
        some (rs.map fun _ => .ofKind (.scal .any)) else none) = some vis →
        ∃ r₂, evalOp vs₂ ⟨code, args⟩ = some r₂ := by
      intro hc
      cases hsc : zsCheckAllScalArgs nv env args <;> rw [hsc] at hc
      · cases hc
      · dsimp only [evalOp] at he₁ ⊢
        cases ha1 : evalArgs vs₁ args with
        | none => rw [ha1] at he₁; cases he₁
        | some va1 =>
          rw [ha1] at he₁; simp only [Option.bind_eq_bind, Option.bind_some] at he₁
          obtain ⟨va2, ha2⟩ := hev_all hsc ha1
          have heq := zsCheckAllScalArgs_sound henv hsc ha1 ha2; subst heq
          exact ⟨r₁, by rw [ha2]; exact he₁⟩
    cases code with
    | copy t | declassify t =>
      rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk; peel1 hchk => _ hai
      dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1
      obtain ⟨a₂, ha2⟩ := zs_evalArg_some_i henv hai ha1
      exact ⟨(a₂, ()), by rw [ha2]; rfl⟩
    | prefetch _ =>
      rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk; peel1 hchk => _ hai
      dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1
      obtain ⟨a₂, ha2⟩ := zs_evalArg_some_i henv hai ha1
      exact ⟨(), by rw [ha2]; rfl⟩
    | not t =>
      cases t with
      | bool =>
        rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk; peel1 hchk => _ hai
        dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1
        obtain ⟨a₂, ha2⟩ := zs_evalArg_some_i henv hai ha1
        exact ⟨(!a₂, ()), by rw [ha2]; rfl⟩
      | bits n =>
        rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk; peel1 hchk => _ hai
        dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1
        obtain ⟨a₂, ha2⟩ := zs_evalArg_some_i henv hai ha1
        exact ⟨(~~~a₂, ()), by rw [ha2]; dsimp only [OpCode.eval?, lift1]⟩
      | float _ | pair _ _ => dsimp only [zsCheckOpCode] at hchk; exact hfallChk hchk
    | select t =>
      rcases args with ⟨c, a, b, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk
      peel1 hchk => _ hci; peel1 hchk => _ hai; peel1 hchk => _ hbi
      dsimp only [evalOp, evalArgs] at he₁ ⊢
      peel1 he₁ => _ hc1; peel1 he₁ => _ ha1; peel1 he₁ => _ hb1
      obtain ⟨c₂, hc2⟩ := zs_evalArg_some_i henv hci hc1
      obtain ⟨a₂, ha2⟩ := zs_evalArg_some_i henv hai ha1
      obtain ⟨b₂, hb2⟩ := zs_evalArg_some_i henv hbi hb1
      exact ⟨(if c₂ then a₂ else b₂, ()), by rw [hc2, ha2, hb2]; rfl⟩
    | zext m n =>
      rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk
      split at hchk <;> try cases hchk
      peel1 hchk => _ hai; dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1
      obtain ⟨a₂, ha2⟩ := zs_evalArg_some_i henv hai ha1
      exact ⟨(a₂.setWidth n, ()), by rw [ha2]; dsimp only [OpCode.eval?]⟩
    | sext m n =>
      rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk
      split at hchk <;> try cases hchk
      peel1 hchk => _ hai; dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1
      obtain ⟨a₂, ha2⟩ := zs_evalArg_some_i henv hai ha1
      exact ⟨(a₂.signExtend n, ()), by rw [ha2]; dsimp only [OpCode.eval?]⟩
    | trunc m n =>
      rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk
      split at hchk <;> try cases hchk
      peel1 hchk => _ hai; dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1
      obtain ⟨a₂, ha2⟩ := zs_evalArg_some_i henv hai ha1
      exact ⟨(a₂.setWidth n, ()), by rw [ha2]; dsimp only [OpCode.eval?]⟩
    | ofBool n =>
      rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk; peel1 hchk => _ hai
      dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1
      obtain ⟨a₂, ha2⟩ := zs_evalArg_some_i henv hai ha1
      exact ⟨(BitVec.ofNat n a₂.toNat, ()), by rw [ha2]; rfl⟩
    | shl t | lshr t | mul t | and t | xor t | add t | sub t =>
      cases t with
      | bits n =>
        rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk
        peel1 hchk => _ hai; peel1 hchk => _ hbi
        dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1; peel1 he₁ => _ hb1
        obtain ⟨a₂, ha2⟩ := zs_evalArg_some_i henv hai ha1
        obtain ⟨b₂, hb2⟩ := zs_evalArg_some_i henv hbi hb1
        exact ⟨_, by rw [ha2, hb2]; dsimp only [OpCode.eval?, Ty.hasFloat, lift2]⟩
      | bool | float _ | pair _ _ => dsimp only [zsCheckOpCode] at hchk; exact hfallChk hchk
    | cmp o t _ hm =>
      subst hm
      cases t with
      | bits n =>
        rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk
        peel1 hchk => _ hai; peel1 hchk => _ hbi
        dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1; peel1 he₁ => _ hb1
        obtain ⟨a₂, ha2⟩ := zs_evalArg_some_i henv hai ha1
        obtain ⟨b₂, hb2⟩ := zs_evalArg_some_i henv hbi hb1
        exact ⟨(o.evalBits a₂ b₂, ()), by rw [ha2, hb2]; dsimp only [OpCode.eval?, liftCmp]; rfl⟩
      | bool =>
        rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hchk
        peel1 hchk => _ hai; peel1 hchk => _ hbi
        dsimp only [evalOp, evalArgs] at he₁ ⊢; peel1 he₁ => _ ha1; peel1 he₁ => _ hb1
        obtain ⟨a₂, ha2⟩ := zs_evalArg_some_i henv hai ha1
        obtain ⟨b₂, hb2⟩ := zs_evalArg_some_i henv hbi hb1
        exact ⟨(o.evalBool a₂ b₂, ()), by rw [ha2, hb2]; dsimp only [OpCode.eval?, liftCmp]; rfl⟩
      | float _ | pair _ _ => dsimp only [zsCheckOpCode] at hchk; exact hfallChk hchk
    | neg _ | or _ | ternlog _ _ | ashr _ | rotl _ | rotr _ | fshl _ | fshr _
    | bswap _ | clz _ | cls _ | rbit _ | ctz _ | popcnt _ | blend _ _ _
    | addc _ | subb _ | umulw _ | smulw _ | udiv _ | sdiv _ | urem _ | srem _
    | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _ | mkpair _ _ | unpair _ _ | bitcast _ _ _
    | shufd _ _ | shufb _ | alignr _ _ | blendw _ _ | sha256rnds2 | sha256msg1 | sha256msg2
    | pcmpMask _ _ | vmovemask _ | splat _ _ | insertLane _ _ _
    | extractLane _ _ _ | perm128 _ _ | permd _ _
    | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fsqrt _ | fneg _ | fabs _ | fcmp _ _ _ _
    | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _ | vfcvt _ _ =>
      dsimp only [zsCheckOpCode] at hchk; exact hfallChk hchk

theorem zs_env_ofModule_zero_exit_i {M : Module} {Γ : Env} {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {P : Post bs} {E : XPost}
    (hG : Env.ofModule M Γ f as bs xs m P E) (hE : ∀ s ts xs' m', E s ts xs' m' → False) :
    Env.ofModule M Γ f as bs xs m P (fun _ _ _ _ => False) := by
  have heq : E = fun _ _ _ _ => False := by
    funext s ts xs' m'; exact propext ⟨hE s ts xs' m', False.elim⟩
  exact heq ▸ hG

/-! ## 3. Post-Arenas Preservation, Self-Eq, Lockstep, & Canonical Callee Specs -/

/-- Linear post-`kissat_init_arenas` tail preserves all `41` `ArrayFieldTag` pointers at
`ρ₁.base 1 + 2304#64` and reaches `Q_top (true, ()) m₁_fin`. -/
theorem zs_postArenas_preserves_41ptrs
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    {Q_top : Post [.bool]} :
    ∀ {tf : TFlat [.bool]} {nv : Nat} {env : Trie ZSVarInfo}
      {vs₁ vs₂ : List ((t : Ty) × Val t)} {ls_d : List ((ts : List Ty) × Cont ts)} {m₁ : Mem 64},
      ZSEnvRel kissatZSCfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      zsCheckPostArenas nv env tf = true →
      wp (Env.ofModule kissatModule fullEnv) Q_top (fun _ _ _ _ => False)
        (denote Val Cont tf vs₁ ls_d) m₁ →
      ∃ m₁_fin, Q_top (true, ()) m₁_fin ∧
        ∀ a : ArrayFieldTag,
          loadVal m₁_fin i64 (ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 (8 * zsArrayFieldSlot a)) =
            loadVal m₁ i64 (ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 (8 * zsArrayFieldSlot a))
  | .let_ op k, nv, env, vs₁, vs₂, ls_d, m₁, henv, hchk, hwp => by
      dsimp only [denote] at hwp
      cases hd : denoteArgs vs₁ op.args with
      | none => rw [hd] at hwp; exact False.elim hwp
      | some dargs =>
        rw [hd] at hwp; dsimp only [Option.elim] at hwp
        obtain ⟨r₁, hev1, hwp_k⟩ := OpCode.eval?_of_wp op.code (vals dargs) hwp
        have hop1 : evalOp vs₁ op = some r₁ := by
          dsimp only [evalOp]; rw [evalArgs_of_denoteArgs hd]; exact hev1
        dsimp only [zsCheckPostArenas] at hchk
        cases hop : zsCheckOp kissatZSCfg nv env op with
        | none => rw [hop] at hchk; cases hchk
        | some vis =>
          rw [hop] at hchk; dsimp only at hchk
          split at hchk
          · obtain ⟨r₂, hop2⟩ := zs_evalOp_some_i henv op hop hop1
            obtain ⟨_, henv'⟩ := zsCheckOp_sound hvp henv op hop hop1 hop2
            exact zs_postArenas_preserves_41ptrs hvp henv' hchk hwp_k
          · cases hchk
  | .call f bs args k _, nv, env, vs₁, vs₂, ls_d, m₁, henv, hchk, hwp => by
      dsimp only [denote] at hwp
      cases hd : denoteArgs vs₁ args with
      | none => rw [hd] at hwp; exact False.elim hwp
      | some dargs =>
        rw [hd] at hwp; dsimp only [Option.elim, wp] at hwp
        obtain ⟨P, E, hΓ, hP, hE⟩ := hwp
        have hΓ0 := zs_env_ofModule_zero_exit_i hΓ hE
        have ha1 := evalArgs_of_denoteArgs hd
        dsimp only [zsCheckPostArenas] at hchk
        have hfd_match : ∀ (g : Sym) (sig0 : ZSSig),
            f = g → zsSigTableLookup zsInitSigs g = [sig0] →
            (if (g == "kissat_init_header" || g == "kissat_zero_tables_part1" ||
                 g == "kissat_zero_tables_part2") = true then
              match [sig0].find? fun sig =>
                  sig.retKinds.length == bs.length &&
                    zsCheckArgSubtypes kissatZSCfg nv env args sig.argKinds with
              | some sig =>
                zsCheckPostArenas (nv + bs.length) (zsInsertRKinds env nv sig.retKinds) k
              | none => false
            else false) = true →
            sig0.retKinds = [] →
            bs = [] ∧ zsCheckArgSubtypes kissatZSCfg nv env args sig0.argKinds = true ∧
            zsCheckPostArenas nv env k = true := by
          intro g sig0 _ _ hc hret
          split at hc
          · simp only [List.find?_cons, hret, List.length_nil] at hc
            cases hp : (0 == bs.length && zsCheckArgSubtypes kissatZSCfg nv env args sig0.argKinds)
              with
            | false => simp [hp] at hc
            | true =>
              simp only [hp] at hc
              have hbl := (Bool.and_eq_true_iff.mp hp).1
              have hsub := (Bool.and_eq_true_iff.mp hp).2
              have hbs : bs = [] := List.eq_nil_of_length_eq_zero (beq_iff_eq.mp hbl).symm
              subst hbs
              exact ⟨rfl, hsub, by simpa [hret, zsInsertRKinds] using hc⟩
          · cases hc
        have hpeelL : ∀ {A B C : Mem 64 → Prop} {m : Mem 64},
            ((A ⋆ B) ⋆ C) m → (A ⋆ fun _ => True) m := by
          intro A B C m h; rw [sep_assoc] at h; exact sep_mono_r (fun _ _ => trivial) h
        have hfn_eq_name : ∀ {fns : List Fn}, (fns.map Fn.name).Nodup →
            ∀ {f₁ f₂ : Fn}, f₁ ∈ fns → f₂ ∈ fns → f₁.name = f₂.name → f₁ = f₂ := by
          intro fns; induction fns with
          | nil => intro _ _ _ h1; cases h1
          | cons f rest ih =>
            intro hnd f₁ f₂ h1 h2 hnm
            rw [List.map_cons, List.nodup_cons] at hnd
            rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
            · rfl
            · exact False.elim (hnd.1 (hnm ▸ List.mem_map_of_mem h2'))
            · exact False.elim (hnd.1 (hnm.symm ▸ List.mem_map_of_mem h1'))
            · exact ih hnd.2 h1' h2' hnm
        have hsig_as : ∀ {fn : Fn} (hfn : fn ∈ kissatModule.fns) {as' : List Ty},
            (fn.name, as', []) ∈ kissatModule.sigs → as' = fn.as := by
          intro fn hfn as' hmem
          have hnd := (List.nodup_append.mp full_moduleOk.nodup).1
          simp only [Module.sigs, List.mem_append, List.mem_map] at hmem
          rcases hmem with ⟨fn', hfn', hfe⟩ | hex
          · have heq := hfn_eq_name hnd hfn' hfn (Prod.mk.inj hfe).1
            subst heq; exact (Prod.mk.inj (Prod.mk.inj hfe).2).1.symm
          · rcases hex with ⟨_, hmem_e, _⟩; cases hmem_e
        by_cases hf1 : f = "kissat_init_header"
        · subst hf1
          have hlu : zsSigTableLookup zsInitSigs "kissat_init_header" = [zsKhdrScalSig 4 0] := by
            decide
          rw [hlu] at hchk
          obtain ⟨rfl, hsub, hk⟩ := hfd_match _ _ rfl hlu hchk rfl
          let fnIh : Fn := ⟨"kissat_init_header", [i64, i64, i64, i64], [],
            Src.Internal.kissat_init_header_body⟩
          have hfnIh : fnIh ∈ kissatModule.fns := by
            have h : fnIh ∈ Internal.fns := List.mem_of_getElem? (i := 4) rfl
            change _ ∈ kissatFns; unfold kissatFns; simp [h]
          have has_eq : _ = [i64, i64, i64, i64] := hsig_as hfnIh hΓ0.1
          subst has_eq
          obtain ⟨vargs2, ha2⟩ := zs_evalArgs_some_sub_i henv hsub ha1
          have hargs_rel := zsCheckArgSubtypes_sound hvp henv hsub ha1 ha2
          have hspec := zs_fullEnv_extract (nm := "kissat_init_header")
            (as := [i64, i64, i64, i64]) (rs := []) (S := kissatInitHeaderSpec)
            (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) hΓ0.2
          rcases hargs_rel with ⟨hhp, _⟩
          obtain ⟨hhp_eq, _⟩ := zs_kHdr_eq hhp
          rcases hspec with ⟨hd, R, hm_sep, hcont⟩
          rw [hhp_eq] at hm_sep hcont
          let hd' := initHeaderUpd hd (vals dargs).2.1 (vals dargs).2.2.1 (vals dargs).2.2.2.1
          obtain ⟨_, r_fr, _, hdj_fr, rfl, hr_fr⟩ := sep_iff.mp hm_sep
          let m₁' := (hd'.At (ρ₁.base 1 + 2304#64)).union r_fr
          have hdj_fr' : (hd'.At (ρ₁.base 1 + 2304#64)).inter r_fr = ∅ := by
            rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
            rw [inter_eq, mem_inter_iff] at hp
            have hmem_orig : p ∈ hd.At (ρ₁.base 1 + 2304#64) := by
              have hp1 : p ∈ hd'.toBytes.At (ρ₁.base 1 + 2304#64) := hp.1
              change p ∈ hd.toBytes.At _
              rw [mem_At_iff, zs_fullHdr_toBytes_len hd]
              rw [mem_At_iff, zs_fullHdr_toBytes_len hd'] at hp1; exact hp1
            exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj_fr p)
              (by rw [inter_eq, mem_inter_iff]; exact ⟨hmem_orig, hp.2⟩)
          have hm1'_sep : (Eq (hd'.At (ρ₁.base 1 + 2304#64)) ⋆ R) m₁' :=
            sep_iff.mpr ⟨_, r_fr, rfl, hdj_fr', rfl, hr_fr⟩
          obtain ⟨m_fin, hq_fin, h41⟩ :=
            zs_postArenas_preserves_41ptrs hvp henv hk (hP () m₁' (hcont m₁' hm1'_sep))
          refine ⟨m_fin, hq_fin, fun a => ?_⟩
          rw [h41 a, zs_fullHdr_loadVal_arrSlot hm1'_sep a, zs_fullHdr_loadVal_arrSlot hm_sep a,
            zs_initHeaderUpd_ptr]
        · by_cases hf2 : f = "kissat_zero_tables_part1"
          · subst hf2
            have hlu : zsSigTableLookup zsInitSigs "kissat_zero_tables_part1" =
                [zsKhdrScalSig 1 0] := by decide
            rw [hlu] at hchk
            obtain ⟨rfl, hsub, hk⟩ := hfd_match _ _ rfl hlu hchk rfl
            let fnZ1 : Fn := ⟨"kissat_zero_tables_part1", [i64], [],
              Src.Internal.kissat_zero_tables_part1_body⟩
            have hfnZ1 : fnZ1 ∈ kissatModule.fns := by
              have h : fnZ1 ∈ Internal.fns := List.mem_of_getElem? (i := 0) rfl
              change _ ∈ kissatFns; unfold kissatFns; simp [h]
            have has_eq : _ = [i64] := hsig_as hfnZ1 hΓ0.1
            subst has_eq
            obtain ⟨vargs2, ha2⟩ := zs_evalArgs_some_sub_i henv hsub ha1
            have hargs_rel := zsCheckArgSubtypes_sound hvp henv hsub ha1 ha2
            have hspec := zs_fullEnv_extract (nm := "kissat_zero_tables_part1")
              (as := [i64]) (rs := []) (S := kissatZeroTables1Spec)
              (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) hΓ0.2
            rcases hargs_rel with ⟨hhp, _⟩
            obtain ⟨hhp_eq, _⟩ := zs_kHdr_eq hhp
            rcases hspec with ⟨hd, _, _, _, _, _, _, _, _, _, _, _, R, _, _, _, _, _, _, _, _, _, _,
              _, _, _, _,
              hm_sep, hcont⟩
            rw [hhp_eq] at hm_sep hcont
            have hwp_both : fullEnv "kissat_zero_tables_part1" [i64] [] (ρ₁.base 1 + 2304#64, ()) m₁
                (fun _ m' => (Eq (hd.At (ρ₁.base 1 + 2304#64)) ⋆ fun _ => True) m' ∧ P () m')
                (fun _ _ _ _ => False) := by
              refine zs_fullEnv_has_zt1 _ _ _ _ ⟨hd, _, _, _, _, _, _, _, _, _, _, _, R,
                ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hm_sep,
                fun m' hm' => ⟨?_, hcont m' hm'⟩⟩
              exact hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL
                (hpeelL (hpeelL hm'))))))))))
            let fnZt1 :=
                (Internal.fns.find? (·.name == "kissat_zero_tables_part1")).getD fnSolveBytes
            have hfn_zt1 : fnZt1 ∈ kissatModule.fns := zs_find_internal_mem (by decide)
            have hnm_zt1 : fnZt1.name = "kissat_zero_tables_part1" := by decide
            have has_zt1 : fnZt1.as = [i64] := by decide
            have hrs_zt1 : fnZt1.rs = [] := by decide
            have hwp_fn : fullEnv fnZt1.name fnZt1.as fnZt1.rs
                (cast (by rw [has_zt1]) (ρ₁.base 1 + 2304#64, ())) m₁
                (fun _ m' => (Eq (hd.At (ρ₁.base 1 + 2304#64)) ⋆ fun _ => True) m' ∧ P () m')
                (fun _ _ _ _ => False) := by
              cases has_zt1; cases hrs_zt1; rw [hnm_zt1]; exact hwp_both
            have hwp_mod := full_moduleOk.ofModule.wp_mem hfn_zt1
              ⟨List.mem_append_left _ (List.mem_map_of_mem hfn_zt1), hwp_fn⟩
            obtain ⟨_, _, m₁', _, ⟨hhd', hp'⟩⟩ :=
              interpFn_terminates_of_wp full_moduleOk rfl hfn_zt1 hwp_mod
            have hhd_orig : (Eq (hd.At (ρ₁.base 1 + 2304#64)) ⋆ fun _ => True) m₁ :=
              hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL
                (hpeelL (hpeelL hm_sep))))))))))
            obtain ⟨m_fin, hq_fin, h41⟩ :=
              zs_postArenas_preserves_41ptrs hvp henv hk (hP () m₁' hp')
            refine ⟨m_fin, hq_fin, fun a => ?_⟩
            rw [h41 a, zs_fullHdr_loadVal_arrSlot hhd' a, zs_fullHdr_loadVal_arrSlot hhd_orig a]
          · by_cases hf3 : f = "kissat_zero_tables_part2"
            · subst hf3
              have hlu : zsSigTableLookup zsInitSigs "kissat_zero_tables_part2" =
                  [zsKhdrScalSig 1 0] := by decide
              rw [hlu] at hchk
              obtain ⟨rfl, hsub, hk⟩ := hfd_match _ _ rfl hlu hchk rfl
              let fnZ2 : Fn := ⟨"kissat_zero_tables_part2", [i64], [],
                Src.Internal.kissat_zero_tables_part2_body⟩
              have hfnZ2 : fnZ2 ∈ kissatModule.fns := by
                have h : fnZ2 ∈ Internal.fns := List.mem_of_getElem? (i := 1) rfl
                change _ ∈ kissatFns; unfold kissatFns; simp [h]
              have has_eq : _ = [i64] := hsig_as hfnZ2 hΓ0.1
              subst has_eq
              obtain ⟨vargs2, ha2⟩ := zs_evalArgs_some_sub_i henv hsub ha1
              have hargs_rel := zsCheckArgSubtypes_sound hvp henv hsub ha1 ha2
              have hspec := zs_fullEnv_extract (nm := "kissat_zero_tables_part2")
                (as := [i64]) (rs := []) (S := kissatZeroTables2Spec)
                (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) hΓ0.2
              rcases hargs_rel with ⟨hhp, _⟩
              obtain ⟨hhp_eq, _⟩ := zs_kHdr_eq hhp
              rcases hspec with ⟨hd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, R,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm_sep, hcont⟩
              rw [hhp_eq] at hm_sep hcont
              have hwp_both : fullEnv "kissat_zero_tables_part2" [i64] [] (ρ₁.base 1 +
                  2304#64, ()) m₁
                  (fun _ m' => (Eq (hd.At (ρ₁.base 1 + 2304#64)) ⋆ fun _ => True) m' ∧ P () m')
                  (fun _ _ _ _ => False) := by
                refine zs_fullEnv_has_zt2 _ _ _ _ ⟨hd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                    _, _, R,
                  ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
                    ‹_›, ‹_›,
                  hm_sep, fun m' hm' => ⟨?_, hcont m' hm'⟩⟩
                exact hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL
                  (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL
                    hm'))))))))))))))))
              let fnZt2 :=
                  (Internal.fns.find? (·.name == "kissat_zero_tables_part2")).getD fnSolveBytes
              have hfn_zt2 : fnZt2 ∈ kissatModule.fns := zs_find_internal_mem (by decide)
              have hnm_zt2 : fnZt2.name = "kissat_zero_tables_part2" := by decide
              have has_zt2 : fnZt2.as = [i64] := by decide
              have hrs_zt2 : fnZt2.rs = [] := by decide
              have hwp_fn : fullEnv fnZt2.name fnZt2.as fnZt2.rs
                  (cast (by rw [has_zt2]) (ρ₁.base 1 + 2304#64, ())) m₁
                  (fun _ m' => (Eq (hd.At (ρ₁.base 1 + 2304#64)) ⋆ fun _ => True) m' ∧ P () m')
                  (fun _ _ _ _ => False) := by
                cases has_zt2; cases hrs_zt2; rw [hnm_zt2]; exact hwp_both
              have hwp_mod := full_moduleOk.ofModule.wp_mem hfn_zt2
                ⟨List.mem_append_left _ (List.mem_map_of_mem hfn_zt2), hwp_fn⟩
              obtain ⟨_, _, m₁', _, ⟨hhd', hp'⟩⟩ :=
                interpFn_terminates_of_wp full_moduleOk rfl hfn_zt2 hwp_mod
              have hhd_orig : (Eq (hd.At (ρ₁.base 1 + 2304#64)) ⋆ fun _ => True) m₁ :=
                hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL
                  (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL (hpeelL
                    hm_sep))))))))))))))))
              obtain ⟨m_fin, hq_fin, h41⟩ :=
                zs_postArenas_preserves_41ptrs hvp henv hk (hP () m₁' hp')
              refine ⟨m_fin, hq_fin, fun a => ?_⟩
              rw [h41 a, zs_fullHdr_loadVal_arrSlot hhd' a, zs_fullHdr_loadVal_arrSlot hhd_orig a]
            · simp [beq_false_of_ne hf1, beq_false_of_ne hf2, beq_false_of_ne hf3] at hchk
  | .ret vs, _, _, _, _, _, m₁, _, hchk, hwp => by
      dsimp only [zsCheckPostArenas] at hchk
      rcases vs with ⟨v, ⟨⟩⟩
      cases v with
      | var _ => cases hchk
      | imm b =>
        cases b with
        | false => cases hchk
        | true => exact ⟨m₁, hwp, fun _ => rfl⟩
  | .load _ _ _, _, _, _, _, _, _, _, hchk, _
  | .store _ _ _, _, _, _, _, _, _, _, hchk, _
  | .jnz _ _ _, _, _, _, _, _, _, _, hchk, _
  | .jump _ _, _, _, _, _, _, _, _, hchk, _
  | .group _ _, _, _, _, _, _, _, _, hchk, _
  | .hlt, _, _, _, _, _, _, _, hchk, _
  | .exit _ _, _, _, _, _, _, _, _, hchk, _
  | .roAddr _ _, _, _, _, _, _, _, _, hchk, _
  | .fnAddr _ _, _, _, _, _, _, _, _, hchk, _
  | .callTable _ _ _ _ _, _, _, _, _, _, _, _, hchk, _
  | .callInd _ _ _ _, _, _, _, _, _, _, _, hchk, _
  | .stackalloc _ _ _ _ _, _, _, _, _, _, _, _, hchk, _ => by cases hchk

/-- Post-`kissat_init_arenas` same-placement execution (`m₁ = m₂` → identical output `m₁' = m₂'`).
-/
theorem zs_postArenas_self_eq
    {ρ : Placement} (hV : ZSValidPlacement kissatZSCfg ρ)
    (hEnv : EnvTerminates kissatModule (Env.ofModule kissatModule fullEnv))
    {Q_top : Post [.bool]} :
    ∀ {tf : TFlat [.bool]} {nv : Nat} {env : Trie ZSVarInfo}
      {vs₁ vs₂ : List ((t : Ty) × Val t)} {ls₁ ls₂ : List (GroupFrame [.bool])}
      {ls_d : List ((ts : List Ty) × Cont ts)} {m : Mem 64},
      ZSEnvRel kissatZSCfg ρ ρ nv env vs₁ vs₂ →
      zsCheckPostArenas nv env tf = true →
      wp (Env.ofModule kissatModule fullEnv) Q_top (fun _ _ _ _ => False)
        (denote Val Cont tf vs₁ ls_d) m →
      ∃ f₁ m',
        interpFlat kissatModule f₁ ls₁ vs₁ tf m = .ok (true, ()) m' ∧
        interpFlat kissatModule f₁ ls₂ vs₂ tf m = .ok (true, ()) m' ∧
        Q_top (true, ()) m'
  | .let_ op k, nv, env, vs₁, vs₂, ls₁, ls₂, ls_d, m, henv, hchk, hwp => by
      dsimp only [denote] at hwp
      cases hd : denoteArgs vs₁ op.args with
      | none => rw [hd] at hwp; exact False.elim hwp
      | some dargs =>
        rw [hd] at hwp; dsimp only [Option.elim] at hwp
        obtain ⟨r₁, hev1, hwp_k⟩ := OpCode.eval?_of_wp op.code (vals dargs) hwp
        have hop1 : evalOp vs₁ op = some r₁ := by
          dsimp only [evalOp]; rw [evalArgs_of_denoteArgs hd]; exact hev1
        dsimp only [zsCheckPostArenas] at hchk
        cases hop : zsCheckOp kissatZSCfg nv env op with
        | none => rw [hop] at hchk; cases hchk
        | some vis =>
          rw [hop] at hchk; dsimp only at hchk
          split at hchk
          · have hvp : ZSValidPair kissatZSCfg ρ ρ := ⟨hV, hV, fun _ _ => rfl⟩
            obtain ⟨r₂, hop2⟩ := zs_evalOp_some_i henv op hop hop1
            obtain ⟨_, henv'⟩ := zsCheckOp_sound hvp henv op hop hop1 hop2
            obtain ⟨f₁, m', h1, h2, hq⟩ := zs_postArenas_self_eq hV hEnv henv' hchk hwp_k
            exact ⟨f₁ + 1, m', by dsimp only [interpFlat]; rw [hop1]; exact h1,
              by dsimp only [interpFlat]; rw [hop2]; exact h2, hq⟩
          · cases hchk
  | .call f bs args k _, nv, env, vs₁, vs₂, ls₁, ls₂, ls_d, m, henv, hchk, hwp => by
      dsimp only [denote] at hwp
      cases hd : denoteArgs vs₁ args with
      | none => rw [hd] at hwp; exact False.elim hwp
      | some dargs =>
        rw [hd] at hwp; dsimp only [Option.elim, wp] at hwp
        obtain ⟨P, E, hΓ, hP, hE⟩ := hwp
        have hΓ0 := zs_env_ofModule_zero_exit_i hΓ hE
        have ha1 := evalArgs_of_denoteArgs hd
        dsimp only [zsCheckPostArenas] at hchk
        split at hchk
        · next hcond =>
          cases hfd : (zsSigTableLookup zsInitSigs f).find? _ with
          | none => rw [hfd] at hchk; cases hchk
          | some sig =>
            rw [hfd] at hchk
            have hpred := List.find?_some hfd
            obtain ⟨vargs2, ha2⟩ :=
                zs_evalArgs_some_sub_i henv (Bool.and_eq_true_iff.mp hpred).2 ha1
            have hvp : ZSValidPair kissatZSCfg ρ ρ := ⟨hV, hV, fun _ _ => rfl⟩
            have hargs_eq : vals dargs = vargs2 :=
              zsTupValRel_self_eq (zsCheckArgSubtypes_sound hvp henv (Bool.and_eq_true_iff.mp
                hpred).2 ha1 ha2)
            obtain ⟨calleeBody, hlook_e, fc, res_c, hrun_c, hne_c, hok_c⟩ :=
              hEnv f _ bs (vals dargs) m P (fun _ _ _ _ => False) hΓ0
            cases res_c with
            | outOfFuel => exact False.elim (hne_c rfl)
            | ub => exact False.elim hok_c
            | exit _ _ _ => exact False.elim hok_c
            | ok rets m_mid =>
              have hsig_ret : sig.retKinds = [] := by
                have hmem_in := List.mem_of_find?_eq_some hfd
                simp only [Bool.or_eq_true, beq_iff_eq] at hcond
                rcases hcond with (h | h) | h
                · rw [h] at hmem_in
                  have hlu : zsSigTableLookup zsInitSigs "kissat_init_header" =
                      [zsKhdrScalSig 4 0] := by decide
                  rw [hlu, List.mem_singleton] at hmem_in; subst hmem_in; rfl
                · rw [h] at hmem_in
                  have hlu : zsSigTableLookup zsInitSigs "kissat_zero_tables_part1" =
                      [zsKhdrScalSig 1 0] := by decide
                  rw [hlu, List.mem_singleton] at hmem_in; subst hmem_in; rfl
                · rw [h] at hmem_in
                  have hlu : zsSigTableLookup zsInitSigs "kissat_zero_tables_part2" =
                      [zsKhdrScalSig 1 0] := by decide
                  rw [hlu, List.mem_singleton] at hmem_in; subst hmem_in; rfl
              have hrs0 : bs = [] := List.eq_nil_of_length_eq_zero (by
                have hbl := (Bool.and_eq_true_iff.mp hpred).1
                rw [hsig_ret, List.length_nil] at hbl; exact (beq_iff_eq.mp hbl).symm)
              have hret_rel : ZSTupValRel kissatZSCfg ρ ρ sig.retKinds bs rets rets := by
                rw [hsig_ret]; subst hrs0; trivial
              obtain ⟨fk, m', hk1, hk2, hq⟩ :=
                zs_postArenas_self_eq hV hEnv (ZSEnvRel.pushRKinds henv hret_rel) hchk
                  (hP rets m_mid hok_c)
              let F := Nat.max fc fk
              have hc' : interpFlat kissatModule F [] (pushTup (vals dargs) [])
                  (reifyFunc calleeBody) m = .ok rets m_mid := by
                rw [← hrun_c]
                exact interpFlat_mono (Nat.le_max_left fc fk) (by rw [hrun_c]; intro h; cases h)
              have hk1' : interpFlat kissatModule F ls₁ (pushTup rets vs₁) k m_mid =
                  .ok (true, ()) m' := by
                rw [← hk1]
                exact interpFlat_mono (Nat.le_max_right fc fk) (by rw [hk1]; intro h; cases h)
              have hk2' : interpFlat kissatModule F ls₂ (pushTup rets vs₂) k m_mid =
                  .ok (true, ()) m' := by
                rw [← hk2]
                exact interpFlat_mono (Nat.le_max_right fc fk) (by rw [hk2]; intro h; cases h)
              refine ⟨F + 1, m', ?_, ?_, hq⟩
              · dsimp only [interpFlat]; rw [ha1, hlook_e]; dsimp only; rw [hc']; exact hk1'
              · dsimp only [interpFlat]
                rw [ha2, hlook_e, ← hargs_eq]; dsimp only; rw [hc']; exact hk2'
        · cases hchk
  | .ret vs, _, _, _, _, _, _, _, m, _, hchk, hwp => by
      dsimp only [zsCheckPostArenas] at hchk
      rcases vs with ⟨v, ⟨⟩⟩
      cases v with
      | var _ => cases hchk
      | imm b =>
        cases b with
        | false => cases hchk
        | true => exact ⟨1, m, rfl, rfl, hwp⟩
  | .load _ _ _, _, _, _, _, _, _, _, _, _, hchk, _
  | .store _ _ _, _, _, _, _, _, _, _, _, _, hchk, _
  | .jnz _ _ _, _, _, _, _, _, _, _, _, _, hchk, _
  | .jump _ _, _, _, _, _, _, _, _, _, _, hchk, _
  | .group _ _, _, _, _, _, _, _, _, _, _, hchk, _
  | .hlt, _, _, _, _, _, _, _, _, _, hchk, _
  | .exit _ _, _, _, _, _, _, _, _, _, _, hchk, _
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, hchk, _
  | .fnAddr _ _, _, _, _, _, _, _, _, _, _, hchk, _
  | .callTable _ _ _ _ _, _, _, _, _, _, _, _, _, _, hchk, _
  | .callInd _ _ _ _, _, _, _, _, _, _, _, _, _, hchk, _
  | .stackalloc _ _ _ _ _, _, _, _, _, _, _, _, _, _, hchk, _ => by cases hchk

/-- Post-`kissat_init_arenas` cross-placement lock-step (`ZSMemRel kissatZSCfg` preserved). -/
theorem zs_postArenas_lockstep
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hEnv : EnvTerminates kissatModule (Env.ofModule kissatModule fullEnv))
    (hcal : ZSCalleeBoundaryReloc kissatZSCfg ρ₁ ρ₂ fullEnv kissatModule
      (zsSigTableLookup zsPostInitSigs))
    {Q_top : Post [.bool]} :
    ∀ {tf : TFlat [.bool]} {nv : Nat} {env : Trie ZSVarInfo}
      {vs₁ vs₂ : List ((t : Ty) × Val t)} {ls₁ ls₂ : List (GroupFrame [.bool])}
      {ls_d : List ((ts : List Ty) × Cont ts)} {m₁ m₂ : Mem 64},
      ZSEnvRel kissatZSCfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂ →
      zsCheckPostArenas nv env tf = true →
      wp (Env.ofModule kissatModule fullEnv) Q_top (fun _ _ _ _ => False)
        (denote Val Cont tf vs₁ ls_d) m₁ →
      ∃ f₁ f₂ m₁' m₂',
        interpFlat kissatModule f₁ ls₁ vs₁ tf m₁ = .ok (true, ()) m₁' ∧
        interpFlat kissatModule f₂ ls₂ vs₂ tf m₂ = .ok (true, ()) m₂' ∧
        Q_top (true, ()) m₁' ∧
        ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁' m₂'
  | .let_ op k, nv, env, vs₁, vs₂, ls₁, ls₂, ls_d, m₁, m₂, henv, hm, hchk, hwp => by
      dsimp only [denote] at hwp
      cases hd : denoteArgs vs₁ op.args with
      | none => rw [hd] at hwp; exact False.elim hwp
      | some dargs =>
        rw [hd] at hwp; dsimp only [Option.elim] at hwp
        obtain ⟨r₁, hev1, hwp_k⟩ := OpCode.eval?_of_wp op.code (vals dargs) hwp
        have hop1 : evalOp vs₁ op = some r₁ := by
          dsimp only [evalOp]; rw [evalArgs_of_denoteArgs hd]; exact hev1
        dsimp only [zsCheckPostArenas] at hchk
        cases hop : zsCheckOp kissatZSCfg nv env op with
        | none => rw [hop] at hchk; cases hchk
        | some vis =>
          rw [hop] at hchk; dsimp only at hchk
          split at hchk
          · obtain ⟨r₂, hop2⟩ := zs_evalOp_some_i henv op hop hop1
            obtain ⟨_, henv'⟩ := zsCheckOp_sound hvp henv op hop hop1 hop2
            obtain ⟨f₁, f₂, m₁', m₂', h1, h2, hq, hm'⟩ :=
              zs_postArenas_lockstep hvp hEnv hcal henv' hm hchk hwp_k
            exact ⟨f₁ + 1, f₂ + 1, m₁', m₂', by dsimp only [interpFlat]; rw [hop1]; exact h1,
              by dsimp only [interpFlat]; rw [hop2]; exact h2, hq, hm'⟩
          · cases hchk
  | .call f bs args k _, nv, env, vs₁, vs₂, ls₁, ls₂, ls_d, m₁, m₂, henv, hm, hchk, hwp => by
      dsimp only [denote] at hwp
      cases hd : denoteArgs vs₁ args with
      | none => rw [hd] at hwp; exact False.elim hwp
      | some dargs =>
        rw [hd] at hwp; dsimp only [Option.elim, wp] at hwp
        obtain ⟨P, E, hΓ, hP, hE⟩ := hwp
        have hΓ0 := zs_env_ofModule_zero_exit_i hΓ hE
        have ha1 := evalArgs_of_denoteArgs hd
        dsimp only [zsCheckPostArenas] at hchk
        split at hchk
        · next hfn_ok =>
          cases hfd : (zsSigTableLookup zsInitSigs f).find? _ with
          | none => rw [hfd] at hchk; cases hchk
          | some sig =>
            rw [hfd] at hchk
            have hmem_sig : sig ∈ zsSigTableLookup zsPostInitSigs f := by
              have hm_in := List.mem_of_find?_eq_some hfd
              simp only [Bool.or_eq_true, beq_iff_eq] at hfn_ok
              rcases hfn_ok with (rfl | rfl) | rfl <;> exact hm_in
            have hpred := List.find?_some hfd
            obtain ⟨vargs2, ha2⟩ :=
                zs_evalArgs_some_sub_i henv (Bool.and_eq_true_iff.mp hpred).2 ha1
            have hargs_rel :=
                zsCheckArgSubtypes_sound hvp henv (Bool.and_eq_true_iff.mp hpred).2 ha1 ha2
            obtain ⟨calleeBody, hlook_e, fc1, res_c1, hrun_c1, hne_c1, hok_c1⟩ :=
              hEnv f _ bs (vals dargs) m₁ P (fun _ _ _ _ => False) hΓ0
            cases res_c1 with
            | outOfFuel => exact False.elim (hne_c1 rfl)
            | ub => exact False.elim hok_c1
            | exit _ _ _ => exact False.elim hok_c1
            | ok rets₁ m_mid₁ =>
              obtain ⟨body2, hlook2, hstep2⟩ :=
                hcal f _ bs sig hmem_sig (vals dargs) vargs2 m₁ m₂ P hΓ0 hargs_rel hm
              rw [hlook_e, Option.some.injEq] at hlook2; subst hlook2
              obtain ⟨fc2, rets₂, m_mid₂, hrun_c2, hrets_rel, hm_mid⟩ :=
                hstep2 fc1 rets₁ m_mid₁ hrun_c1
              obtain ⟨fk1, fk2, m₁', m₂', hrk1, hrk2, hq, hm'⟩ :=
                zs_postArenas_lockstep hvp hEnv hcal (ZSEnvRel.pushRKinds henv hrets_rel)
                  hm_mid hchk (hP rets₁ m_mid₁ hok_c1)
              let F1 := Nat.max fc1 fk1; let F2 := Nat.max fc2 fk2
              have hc1' : interpFlat kissatModule F1 [] (pushTup (vals dargs) [])
                  (reifyFunc calleeBody) m₁ = .ok rets₁ m_mid₁ := by
                rw [← hrun_c1]
                exact interpFlat_mono (Nat.le_max_left fc1 fk1) (by rw [hrun_c1]; intro h; cases h)
              have hk1' : interpFlat kissatModule F1 ls₁ (pushTup rets₁ vs₁) k m_mid₁ =
                  .ok (true, ()) m₁' := by
                rw [← hrk1]
                exact interpFlat_mono (Nat.le_max_right fc1 fk1) (by rw [hrk1]; intro h; cases h)
              have hc2' : interpFlat kissatModule F2 [] (pushTup vargs2 [])
                  (reifyFunc calleeBody) m₂ = .ok rets₂ m_mid₂ := by
                dsimp only [interpFunc] at hrun_c2; rw [← hrun_c2]
                exact interpFlat_mono (Nat.le_max_left fc2 fk2) (by rw [hrun_c2]; intro h; cases h)
              have hk2' : interpFlat kissatModule F2 ls₂ (pushTup rets₂ vs₂) k m_mid₂ =
                  .ok (true, ()) m₂' := by
                rw [← hrk2]
                exact interpFlat_mono (Nat.le_max_right fc2 fk2) (by rw [hrk2]; intro h; cases h)
              refine ⟨F1 + 1, F2 + 1, m₁', m₂', ?_, ?_, hq, hm'⟩
              · dsimp only [interpFlat]; rw [ha1, hlook_e]; dsimp only; rw [hc1']; exact hk1'
              · dsimp only [interpFlat]; rw [ha2, hlook_e]; dsimp only; rw [hc2']; exact hk2'
        · cases hchk
  | .ret vs, _, _, _, _, _, _, _, m₁, m₂, _, hm, hchk, hwp => by
      dsimp only [zsCheckPostArenas] at hchk
      rcases vs with ⟨v, ⟨⟩⟩
      cases v with
      | var _ => cases hchk
      | imm b =>
        cases b with
        | false => cases hchk
        | true => exact ⟨1, 1, m₁, m₂, rfl, rfl, hwp, hm⟩
  | .load _ _ _, _, _, _, _, _, _, _, _, _, _, _, hchk, _
  | .store _ _ _, _, _, _, _, _, _, _, _, _, _, _, hchk, _
  | .jnz _ _ _, _, _, _, _, _, _, _, _, _, _, _, hchk, _
  | .jump _ _, _, _, _, _, _, _, _, _, _, _, _, hchk, _
  | .group _ _, _, _, _, _, _, _, _, _, _, _, _, hchk, _
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, hchk, _
  | .exit _ _, _, _, _, _, _, _, _, _, _, _, _, hchk, _
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, hchk, _
  | .fnAddr _ _, _, _, _, _, _, _, _, _, _, _, _, hchk, _
  | .callTable _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, hchk, _
  | .callInd _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, hchk, _
  | .stackalloc _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, hchk, _ => by cases hchk

private def zt1Arrs : List ArrayFieldTag :=
  [.values, .walk_vals, .lit_mark, .watch_vec, .repr, .tarjan_mark, .tarjan_reach,
   .watch_stk, .min_stk, .glue_used, .last_learned]

private def zt2Arrs : List ArrayFieldTag :=
  [.mark, .phases, .phases_target, .phases_best, .walk_best, .flags, .level, .reason,
   .heap, .pos, .q_prev, .q_next, .q_stamp, .frame_trail, .frame_dec, .score, .sim_sig]

theorem zs_cal_postInit_canon {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hgap2 : ¬ zsInDom kissatZSCfg ρ₁ (ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2))) :
    ZSCalleeBoundaryReloc kissatZSCfg ρ₁ ρ₂ fullEnv kissatModule
      (zsSigTableLookup zsPostInitSigs) := by
  have c_ih : ZSCalleeBoundaryReloc kissatZSCfg ρ₁ ρ₂ fullEnv kissatModule
      (fun g => if g == "kissat_init_header" then [zsKhdrScalSig 4 0] else []) := by
    let fnIh : Fn := ⟨"kissat_init_header", [i64, i64, i64, i64], [],
      Src.Internal.kissat_init_header_body⟩
    have hfn : fnIh ∈ kissatModule.fns := by
      have h : fnIh ∈ Internal.fns := List.mem_of_getElem? (i := 4) rfl
      change _ ∈ kissatFns; unfold kissatFns; simp [h]
    have hlock :=
        kissat_zsFnLockstepGood hfn (by decide : zsKhdrScalSig 4 0 ∈ zsSigTableLookup
          kissatPhaseZSTbl fnIh.name)
    refine zsCalleeBoundary_of_phase full_moduleOk rfl (by decide)
      kissatZSCfg_fieldRangesScalar (by t_kernel_rfl) zs_kissat_shOk hvp hfn hlock
      (by intro k hk; simp [zsKhdrScalSig, zsKHdr,
        zsKScal] at hk; rcases hk with rfl | rfl <;> trivial)
      (by intro k hk; simp [zsKhdrScalSig, zsKHdr,
        zsKScal] at hk; rcases hk with rfl | rfl <;> trivial)
      (by intro k hk; simp [zsKhdrScalSig, zsKHdr, zsKScal] at hk; rcases hk with rfl | rfl <;> rfl)
      (by intro k hk; simp [zsKhdrScalSig] at hk) ?_
    intro xs₁ m₁ Q₁ hΓ ρm xs_m mm hVm hszm hargs hm
    have hsp := zs_fullEnv_extract (nm := "kissat_init_header") (as := [i64, i64, i64, i64])
      (rs := []) (S := kissatInitHeaderSpec)
      (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) hΓ
    rcases xs₁ with ⟨hp₁, mv₁, mx₁, fl₁, ⟨⟩⟩
    rcases xs_m with ⟨hpm, mvm, mxm, flm, ⟨⟩⟩
    rcases hargs with ⟨hhp, ⟨rfl, _⟩, ⟨rfl, _⟩, ⟨rfl, _⟩, _⟩
    obtain ⟨rfl, rfl⟩ := zs_kHdr_eq hhp
    rcases hsp with ⟨hd, R, hm1, _⟩
    obtain ⟨_, _, r₂, hhdr2⟩ := zs_memRel_fullHdr_extract ⟨hvp.valid₁, hVm, hszm⟩ hm hm1
    exact ⟨fun _ _ => True, zs_fullEnv_has_init_header _ _ _ _
      ⟨_, Eq r₂, hhdr2, fun _ _ => trivial⟩⟩
  have c_zt1 : ZSCalleeBoundaryReloc kissatZSCfg ρ₁ ρ₂ fullEnv kissatModule
      (fun g => if g == "kissat_zero_tables_part1" then [zsKhdrScalSig 1 0] else []) := by
    let fnZ1 : Fn := ⟨"kissat_zero_tables_part1", [i64], [],
      Src.Internal.kissat_zero_tables_part1_body⟩
    have hfn : fnZ1 ∈ kissatModule.fns := by
      have h : fnZ1 ∈ Internal.fns := List.mem_of_getElem? (i := 0) rfl
      change _ ∈ kissatFns; unfold kissatFns; simp [h]
    have hlock :=
        kissat_zsFnLockstepGood hfn (by decide : zsKhdrScalSig 1 0 ∈ zsSigTableLookup
          kissatPhaseZSTbl fnZ1.name)
    refine zsCalleeBoundary_of_phase full_moduleOk rfl (by decide)
      kissatZSCfg_fieldRangesScalar (by t_kernel_rfl) zs_kissat_shOk hvp hfn hlock
      (by intro k hk; simp [zsKhdrScalSig, zsKHdr] at hk; subst hk; trivial)
      (by intro k hk; simp [zsKhdrScalSig, zsKHdr] at hk; subst hk; trivial)
      (by intro k hk; simp [zsKhdrScalSig, zsKHdr] at hk; subst hk; rfl)
      (by intro k hk; simp [zsKhdrScalSig] at hk) ?_
    intro xs₁ m₁ Q₁ hΓ ρm xs_m mm hVm hszm hargs hm
    have hsp := zs_fullEnv_extract (nm := "kissat_zero_tables_part1") (as := [i64])
      (rs := []) (S := kissatZeroTables1Spec)
      (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) hΓ
    rcases xs₁ with ⟨hp₁, ⟨⟩⟩; rcases xs_m with ⟨hpm, ⟨⟩⟩
    rcases hargs with ⟨hhp, _⟩; obtain ⟨rfl, rfl⟩ := zs_kHdr_eq hhp
    rcases hsp with ⟨hd, vals, wvals, lmrk, wvec, repr, tmk, trc, wstk, mstk, gu, ll, R,
      hmx, hmd, hwc, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, hm1, _⟩
    let vs : ArrVals :=
      { ArrVals.empty with
        values := vals, walk_vals := wvals, lit_mark := lmrk, watch_vec := wvec,
        repr := repr, tarjan_mark := tmk, tarjan_reach := trc, watch_stk := wstk,
        min_stk := mstk, glue_used := gu, last_learned := ll }
    have hm1_arr : (Eq (hd.At (ρ₁.base 1 + 2304#64)) ⋆ ArrSet hd zt1Arrs vs ⋆ R) m₁ := by
      unfold ArrSet zt1Arrs; dsimp only [List.map, ArrSet.sepL, arrAtom, vs]
      rw [sep_emp]; fperm hm1
    obtain ⟨r₂, hm2⟩ := zs_reloc_hdr_arrSet ⟨hvp.valid₁, hVm, hszm⟩ hgap2 hm hm1_arr
    let hd₂ := zsRelocFullHdr hd (ρ₁.delta ρm 0) (ρ₁.delta ρm 2)
    have hm2_u : (Eq (hd₂.At (ρm.base 1 + 2304#64)) ⋆ array (t := i8) hd₂.values vals ⋆
        array (t := i8) hd₂.walk_vals wvals ⋆ array (t := i8) hd₂.lit_mark lmrk ⋆
        array (t := i32) hd₂.watch_vec wvec ⋆ array (t := i32) hd₂.repr repr ⋆
        array (t := i32) hd₂.tarjan_mark tmk ⋆ array (t := i32) hd₂.tarjan_reach trc ⋆
        array (t := i32) hd₂.watch_stk wstk ⋆ array (t := i32) hd₂.min_stk mstk ⋆
        array (t := i32) hd₂.glue_used gu ⋆ array (t := i32) hd₂.last_learned ll ⋆ Eq r₂) mm := by
      unfold ArrSet zt1Arrs at hm2; dsimp only [List.map, ArrSet.sepL, arrAtom, vs] at hm2
      rw [sep_emp] at hm2; fperm hm2
    exact ⟨fun _ _ => True, zs_fullEnv_has_zt1 _ _ _ _
      ⟨hd₂, vals, wvals, lmrk, wvec, repr, tmk, trc, wstk, mstk, gu, ll, Eq r₂,
        hmx, hmd, hwc, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, hm2_u, fun _ _ => trivial⟩⟩
  have c_zt2 : ZSCalleeBoundaryReloc kissatZSCfg ρ₁ ρ₂ fullEnv kissatModule
      (fun g => if g == "kissat_zero_tables_part2" then [zsKhdrScalSig 1 0] else []) := by
    let fnZ2 : Fn := ⟨"kissat_zero_tables_part2", [i64], [],
      Src.Internal.kissat_zero_tables_part2_body⟩
    have hfn : fnZ2 ∈ kissatModule.fns := by
      have h : fnZ2 ∈ Internal.fns := List.mem_of_getElem? (i := 1) rfl
      change _ ∈ kissatFns; unfold kissatFns; simp [h]
    have hlock :=
        kissat_zsFnLockstepGood hfn (by decide : zsKhdrScalSig 1 0 ∈ zsSigTableLookup
          kissatPhaseZSTbl fnZ2.name)
    refine zsCalleeBoundary_of_phase full_moduleOk rfl (by decide)
      kissatZSCfg_fieldRangesScalar (by t_kernel_rfl) zs_kissat_shOk hvp hfn hlock
      (by intro k hk; simp [zsKhdrScalSig, zsKHdr] at hk; subst hk; trivial)
      (by intro k hk; simp [zsKhdrScalSig, zsKHdr] at hk; subst hk; trivial)
      (by intro k hk; simp [zsKhdrScalSig, zsKHdr] at hk; subst hk; rfl)
      (by intro k hk; simp [zsKhdrScalSig] at hk) ?_
    intro xs₁ m₁ Q₁ hΓ ρm xs_m mm hVm hszm hargs hm
    have hsp := zs_fullEnv_extract (nm := "kissat_zero_tables_part2") (as := [i64])
      (rs := []) (S := kissatZeroTables2Spec)
      (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) hΓ
    rcases xs₁ with ⟨hp₁, ⟨⟩⟩; rcases xs_m with ⟨hpm, ⟨⟩⟩
    rcases hargs with ⟨hhp, _⟩; obtain ⟨rfl, rfl⟩ := zs_kHdr_eq hhp
    rcases hsp with ⟨hd, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, hpa, pos, qp, qn, qs, ftrl, fdec,
      sc, sig, R, hmx, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17,
      hm1, _⟩
    let vs : ArrVals :=
      { ArrVals.empty with
        mark := mrk, phases := ph, phases_target := ptgt, phases_best := pbst, walk_best := wbst,
        flags := fl, level := lvl, reason := rsns, heap := hpa, pos := pos, q_prev := qp,
        q_next := qn, q_stamp := qs, frame_trail := ftrl, frame_dec := fdec, score := sc,
        sim_sig := sig }
    have hm1_arr : (Eq (hd.At (ρ₁.base 1 + 2304#64)) ⋆ ArrSet hd zt2Arrs vs ⋆ R) m₁ := by
      unfold ArrSet zt2Arrs; dsimp only [List.map, ArrSet.sepL, arrAtom, vs]
      rw [sep_emp]; fperm hm1
    obtain ⟨r₂, hm2⟩ := zs_reloc_hdr_arrSet ⟨hvp.valid₁, hVm, hszm⟩ hgap2 hm hm1_arr
    let hd₂ := zsRelocFullHdr hd (ρ₁.delta ρm 0) (ρ₁.delta ρm 2)
    have hm2_u : (Eq (hd₂.At (ρm.base 1 + 2304#64)) ⋆ array (t := i8) hd₂.mark mrk ⋆
        array (t := i8) hd₂.phases ph ⋆ array (t := i8) hd₂.phases_target ptgt ⋆
        array (t := i8) hd₂.phases_best pbst ⋆ array (t := i8) hd₂.walk_best wbst ⋆
        array (t := i32) hd₂.flags fl ⋆ array (t := i32) hd₂.level lvl ⋆
        array (t := i32) hd₂.reason rsns ⋆ array (t := i32) hd₂.heap hpa ⋆
        array (t := i32) hd₂.pos pos ⋆ array (t := i32) hd₂.q_prev qp ⋆
        array (t := i32) hd₂.q_next qn ⋆ array (t := i32) hd₂.q_stamp qs ⋆
        array (t := i32) hd₂.frame_trail ftrl ⋆ array (t := i32) hd₂.frame_dec fdec ⋆
        array64 hd₂.score sc ⋆ array64 hd₂.sim_sig sig ⋆ Eq r₂) mm := by
      unfold ArrSet zt2Arrs at hm2; dsimp only [List.map, ArrSet.sepL, arrAtom, vs] at hm2
      rw [sep_emp] at hm2; fperm hm2
    exact ⟨fun _ _ => True, zs_fullEnv_has_zt2 _ _ _ _
      ⟨hd₂, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, hpa, pos, qp, qn, qs, ftrl, fdec, sc, sig,
        Eq r₂, hmx, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17,
        hm2_u, fun _ _ => trivial⟩⟩
  exact ZSCalleeBoundaryReloc.consTbl c_ih
    (ZSCalleeBoundaryReloc.consTbl c_zt1
      (ZSCalleeBoundaryReloc.consTbl c_zt2 ZSCalleeBoundaryReloc.empty))

end

#assert_std3 ZSKissatPreInitRel
#assert_std3 zsInitSigs
#assert_std3 zsPostInitSigs
#assert_std3 zsIsHdrScalarLoad
#assert_std3 zsCheckPostArenas
#assert_std3 zsCheckPreArenas
#assert_std3 zsCheckPreBlocks
#assert_std3 zs_fnInitStateImpl_checkPreArenas
#assert_std3 zs_kHdr_eq
#assert_std3 zs_fullHdr_toBytes_len
#assert_std3 zs_fullHdr_loadVal_slot_sep
#assert_std3 zs_fullHdr_loadVal_arrSlot
#assert_std3 zs_evalArg_some_i
#assert_std3 zs_evalArgs_some_sub_i
#assert_std3 zs_evalOp_some_i
#assert_std3 zs_env_ofModule_zero_exit_i
#assert_std3 zs_postArenas_preserves_41ptrs
#assert_std3 zs_postArenas_self_eq
#assert_std3 zs_postArenas_lockstep
#assert_std3 zs_cal_postInit_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInit
