/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissatPh
import LeanQbe.T.Det.Frame
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Ops
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack `kissat_init_workspace = 0#64` Failure-Path Preservation
(`SingleFile/UnivNativeBinSlabIndepCecKissatFail`)

Strictly arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`):
- `zs_noMemFlat_sound`: generic pure-callee preservation for memory-free `TFlat` functions
  (`kissat_fixed_bytes`, `kissat_calc_max_vars`, `kissat_calc_extend_cap`,
  `kissat_calc_scratch_cap`).
- `zs_preArenas_false_lockstep`: proves every failing (`ret false`) pre-arenas execution of
  `kissat_init_state_impl` preserves `ZSKissatOptRel`.
- `zs_kissat_init_ws_fail_optRel`: proves `kissat_init_workspace` returning `0#64` preserves
  `ZSKissatOptRel` unconditionally (preserving BOTH `zsKissatWorkScalEq` AND all `42` pointer
  slots of `FullHdr` under `.optPtrOff`).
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
    throwError "UnivNativeBinSlabIndepCecKissatFail leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissatFail

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCmp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepOp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitExec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissatPh

/-! ## 1. Pure-NoMem Soundness & `ZSKissatOptRel` Scalar Store Preservation -/

public section

mutual
@[expose] def zsNoMemFlat (pureOk : Sym → Bool) : {rs : List Ty} → TFlat rs → Bool
  | _, .let_ _ k => zsNoMemFlat pureOk k
  | _, .call f _ _ k _ => pureOk f && zsNoMemFlat pureOk k
  | _, .jnz _ t e => zsNoMemFlat pureOk t && zsNoMemFlat pureOk e
  | _, .jump _ _ | _, .ret _ => true
  | _, .group bodies k => zsNoMemBlocks pureOk bodies && zsNoMemFlat pureOk k
  | _, _ => false

@[expose] def zsNoMemBlocks (pureOk : Sym → Bool) :
    {rs : List Ty} → {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, [], .nil => true
  | _, _ :: _, .cons b bs => zsNoMemFlat pureOk b && zsNoMemBlocks pureOk bs
end

end

private def zsIsPureInitCallee (f : Sym) : Bool :=
  f == "kissat_fixed_bytes" || f == "kissat_calc_max_vars" ||
    f == "kissat_calc_extend_cap" || f == "kissat_calc_scratch_cap"

private theorem zs_pureInitCallees_noMem :
    ([2, 5, 6, 7] : List Nat).all (fun i =>
      match Internal.fns[i]? with
      | some fn => zsNoMemFlat zsIsPureInitCallee (reifyFunc fn.body)
      | none => false) = true := by
  t_kernel_rfl

private inductive ZSNoMemFrames (pureOk : Sym → Bool) {rs : List Ty} :
    List (GroupFrame rs) → Prop where
  | nil : ZSNoMemFrames pureOk []
  | cons {entries : List ((_ts : List Ty) × TFlat rs)} {vs : List ((t : Ty) × Val t)}
      {rest : List (GroupFrame rs)}
      (hent : ∀ idx ts b, listGet? entries idx = some ⟨ts, b⟩ → zsNoMemFlat pureOk b = true)
      (hrest : ZSNoMemFrames pureOk rest) :
      ZSNoMemFrames pureOk (⟨entries, vs⟩ :: rest)

private theorem zsNoMemFrames_lookup {pureOk : Sym → Bool} {rs : List Ty}
    {ls : List (GroupFrame rs)} (hfr : ZSNoMemFrames pureOk ls) :
    ∀ {j : Nat} {ts : List Ty} {b : TFlat rs} {vs_t ls_t},
      lookupLabel ls j = some ⟨ts, b, vs_t, ls_t⟩ →
      zsNoMemFlat pureOk b = true ∧ ZSNoMemFrames pureOk ls_t := by
  induction hfr with
  | nil => intro j _ _ _ _ h; cases h
  | cons hent hrest ih =>
    intro j ts b vs_t ls_t h
    dsimp only [lookupLabel] at h
    split at h
    · cases hg : listGet? _ j with
      | none => rw [hg] at h; cases h
      | some p =>
        rcases p with ⟨ts', b'⟩
        rw [hg] at h; dsimp only [Option.some.injEq] at h
        cases h; exact ⟨hent j ts b hg, .cons hent hrest⟩
    · exact ih h

private theorem zsNoMemBlocks_entries {pureOk : Sym → Bool} {rs : List Ty} :
    ∀ {sig : List (List Ty)} {bodies : TBlocks rs sig},
      zsNoMemBlocks pureOk bodies = true →
      ∀ idx ts b, listGet? (pushTBlocks bodies []) idx = some ⟨ts, b⟩ →
        zsNoMemFlat pureOk b = true
  | [], .nil, _, idx, _, _, h => by cases idx <;> cases h
  | ts₀ :: rest, .cons b₀ bs, h, idx, ts, b, hg => by
      simp only [zsNoMemBlocks, Bool.and_eq_true] at h
      change listGet? (pushTBlocks bs [⟨ts₀, b₀⟩]) idx = some ⟨ts, b⟩ at hg
      rw [pushTBlocks_append bs [⟨ts₀, b₀⟩]] at hg
      have hget_app : ∀ {α : Type _} (xs ys : List α) (i : Nat),
          listGet? (xs ++ ys) i =
            if i < xs.length then listGet? xs i else listGet? ys (i - xs.length) := by
        intro α xs ys; induction xs with
        | nil => intro i; simp
        | cons x xs ih =>
          intro i; cases i with
          | zero => simp [listGet?]
          | succ j =>
            dsimp only [List.cons_append, listGet?, List.length_cons]
            simp only [Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
            exact ih j
      rw [hget_app] at hg
      split at hg
      · exact zsNoMemBlocks_entries h.2 idx ts b hg
      · cases hs : idx - (pushTBlocks bs []).length with
        | zero => rw [hs] at hg; dsimp only [listGet?, Option.some.injEq] at hg; cases hg; exact h.1
        | succ k => rw [hs] at hg; cases hg

private theorem zs_noMemFlat_sound {M : Module} {pureOk : Sym → Bool}
    (hpure : ∀ f as bs body, lookupFn M f as bs = some body → pureOk f = true →
      zsNoMemFlat pureOk (reifyFunc body) = true) :
    ∀ (fuel : Nat) {rs : List Ty} {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
      {tf : TFlat rs} {m₁ m₂ m₁' : Mem 64} {r : Tup Val rs},
      ZSNoMemFrames pureOk ls →
      zsNoMemFlat pureOk tf = true →
      interpFlat M fuel ls vs tf m₁ = .ok r m₁' →
      m₁' = m₁ ∧ interpFlat M fuel ls vs tf m₂ = .ok r m₂
  | 0, _, _, _, _, _, _, _, _, _, _, h1 => by cases h1
  | fuel + 1, rs, ls, vs, tf, m₁, m₂, m₁', r, hfr, hnm, h1 => by
      cases tf with
      | let_ op k =>
        dsimp only [interpFlat] at h1 ⊢
        simp only [zsNoMemFlat] at hnm
        cases hop : evalOp vs op with
        | none => rw [hop] at h1; cases h1
        | some opR => rw [hop] at h1; exact zs_noMemFlat_sound hpure fuel hfr hnm h1
      | call f bs args k _ =>
        dsimp only [interpFlat] at h1 ⊢
        simp only [zsNoMemFlat, Bool.and_eq_true] at hnm
        cases ha : evalArgs vs args with
        | none => rw [ha] at h1; cases h1
        | some vargs =>
          rw [ha] at h1; dsimp only at h1 ⊢
          cases hlk : lookupFn M f _ bs with
          | none => rw [hlk] at h1; cases h1
          | some body =>
            rw [hlk] at h1; dsimp only at h1 ⊢
            cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc body) m₁ with
            | outOfFuel | ub | exit _ _ _ => rw [hc] at h1; cases h1
            | ok rets m_mid =>
              rw [hc] at h1; dsimp only at h1
              obtain ⟨rfl, hc2⟩ :=
                  zs_noMemFlat_sound hpure fuel .nil (hpure f _ bs body hlk hnm.1) hc
              rw [hc2]; exact zs_noMemFlat_sound hpure fuel hfr hnm.2 h1
      | jnz c t e =>
        dsimp only [interpFlat] at h1 ⊢
        simp only [zsNoMemFlat, Bool.and_eq_true] at hnm
        cases hc : evalArg vs c with
        | none => rw [hc] at h1; cases h1
        | some b =>
          rw [hc] at h1
          cases b with
          | true => exact zs_noMemFlat_sound hpure fuel hfr hnm.1 h1
          | false => exact zs_noMemFlat_sound hpure fuel hfr hnm.2 h1
      | jump j args =>
        rename_i ts
        dsimp only [interpFlat] at h1 ⊢
        cases ha : evalArgs vs args with
        | none => rw [ha] at h1; cases h1
        | some vargs =>
          rw [ha] at h1; dsimp only at h1 ⊢
          cases hlk : lookupLabel ls j with
          | none => rw [hlk] at h1; cases h1
          | some tgt =>
            rcases tgt with ⟨ts', b, vs_t, ls_t⟩
            rw [hlk] at h1; dsimp only at h1 ⊢
            obtain ⟨hnm_b, hfr_t⟩ := zsNoMemFrames_lookup hfr hlk
            cases hdec : listTyDecEq ts' ts with
            | isFalse _ => rw [hdec] at h1; cases h1
            | isTrue _ => rw [hdec] at h1; exact zs_noMemFlat_sound hpure fuel hfr_t hnm_b h1
      | ret vs' =>
        dsimp only [interpFlat] at h1 ⊢
        cases ha : evalArgs vs vs' with
        | none => rw [ha] at h1; cases h1
        | some rets => rw [ha] at h1; cases h1; exact ⟨rfl, rfl⟩
      | group bodies k =>
        dsimp only [interpFlat] at h1 ⊢
        simp only [zsNoMemFlat, Bool.and_eq_true] at hnm
        exact zs_noMemFlat_sound hpure fuel (.cons (zsNoMemBlocks_entries hnm.1) hfr) hnm.2 h1
      | load _ _ _ | store _ _ _ | roAddr _ _ | fnAddr _ _ | callTable _ _ _ _ _
      | callInd _ _ _ _ | stackalloc _ _ _ _ _ | exit _ _ | hlt =>
        simp only [zsNoMemFlat] at hnm; cases hnm

private theorem zs_pureInitCallee_sound {f : Sym} {as bs : List Ty} {body : Func as bs}
    (hlk : lookupFn kissatModule f as bs = some body) (hp : zsIsPureInitCallee f = true) :
    zsNoMemFlat zsIsPureInitCallee (reifyFunc body) = true := by
  obtain ⟨fn, hfn, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlk
  have hnd := (List.nodup_append.mp full_moduleOk.nodup).1
  have huniq : ∀ {g : Fn}, g ∈ kissatModule.fns → g.name = fn.name → g = fn := by
    intro g hg hnm
    have : ∀ {fs : List Fn}, (fs.map Fn.name).Nodup → ∀ {a b : Fn},
        a ∈ fs → b ∈ fs → a.name = b.name → a = b := by
      intro fs; induction fs with
      | nil => intro _ _ _ ha; cases ha
      | cons x xs ih =>
        intro hn a b ha hb hne; rw [List.map_cons, List.nodup_cons] at hn
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact False.elim (hn.1 (hne ▸ List.mem_map_of_mem hb'))
        · exact False.elim (hn.1 (hne.symm ▸ List.mem_map_of_mem ha'))
        · exact ih hn.2 ha' hb' hne
    exact this hnd hg hfn hnm
  have hmem_at : ∀ (i : Nat) (fn0 : Fn), Internal.fns[i]? = some fn0 → fn0 ∈ kissatModule.fns := by
    intro i fn0 h; have hi := List.mem_of_getElem? h
    change _ ∈ kissatFns; unfold kissatFns; simp [hi]
  have hall := List.all_eq_true.mp zs_pureInitCallees_noMem
  simp only [zsIsPureInitCallee, Bool.or_eq_true, beq_iff_eq] at hp
  rcases hp with ((h | h) | h) | h
  · have h2 : Internal.fns[2]? = some ⟨"kissat_fixed_bytes", [i64], [i64],
        Src.Internal.kissat_fixed_bytes_body⟩ := rfl
    have heq := huniq (hmem_at 2 _ h2) h.symm; subst heq
    have hok := hall 2 (by decide); rw [h2] at hok; exact hok
  · have h5 : Internal.fns[5]? = some ⟨"kissat_calc_max_vars", [i64, i64, i64, i64], [i64],
        Src.Internal.kissat_calc_max_vars_body⟩ := rfl
    have heq := huniq (hmem_at 5 _ h5) h.symm; subst heq
    have hok := hall 5 (by decide); rw [h5] at hok; exact hok
  · have h6 : Internal.fns[6]? = some ⟨"kissat_calc_extend_cap", [i64], [i64],
        Src.Internal.kissat_calc_extend_cap_body⟩ := rfl
    have heq := huniq (hmem_at 6 _ h6) h.symm; subst heq
    have hok := hall 6 (by decide); rw [h6] at hok; exact hok
  · have h7 : Internal.fns[7]? = some ⟨"kissat_calc_scratch_cap", [i64], [i64],
        Src.Internal.kissat_calc_scratch_cap_body⟩ := rfl
    have heq := huniq (hmem_at 7 _ h7) h.symm; subst heq
    have hok := hall 7 (by decide); rw [h7] at hok; exact hok

private theorem zs_preInit_store_scalar_local {ρ₁ ρ₂ : Placement} {m₁ m₂ : Mem 64}
    (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂) (hm : ZSKissatPreInitRel ρ₁ ρ₂ false m₁ m₂)
    {t : Ty} {k : ZSRKind} {a₁ a₂ : BitVec 64} {v : Val t}
    (hhl : zsIsHdrScalarLoad t k = true) (ha : ZSValRel kissatZSCfg ρ₁ ρ₂ k i64 a₁ a₂)
    (hs₁ : storeOk m₁ t a₁) :
    storeOk m₂ t a₂ ∧
      ZSKissatPreInitRel ρ₁ ρ₂ false (storeMem m₁ t a₁ v) (storeMem m₂ t a₂ v) := by
  cases k with
  | hdr r lo hi step =>
    cases r with
    | zero => cases hhl
    | succ r' =>
      cases r' with
      | succ _ => cases hhl
      | zero =>
        dsimp only [zsIsHdrScalarLoad] at hhl
        rcases ha with ⟨_, off, hlo, hhi, _, _, rfl, rfl⟩
        obtain ⟨_, _, hhi_sz, hspan⟩ := zsCheckScalarSpan_sound hhl
        have hsd_sz : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
        have hspan_lt : off + t.bytes ≤ 3456 := by
          have : fullM6HdrDesc.size = 3456 := rfl; omega
        let bs := Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt
        have hbs_len : bs.length = t.bytes := Int.toBytes_length _ _
        have hs₂ : storeOk m₂ t (ρ₂.base 1 + BitVec.ofNat 64 off) := by
          obtain ⟨iv, hiv⟩ := hs₁
          rw [mem_loadInt_def, Option.map_eq_some_iff] at hiv
          obtain ⟨bs1, hbs1, _⟩ := hiv
          have his : (m₂.loadBytes (ρ₂.base 1 + BitVec.ofNat 64 off) t.bytes).isSome = true := by
            rw [zs_loadBytes_isSome_iff]; intro i hi
            rw [BitVec.add_assoc, ← BitVec.ofNat_add,
              ← hm.mappedEq 1 (by decide) (off + i) (by omega)]
            have h1 := (zs_loadBytes_eq_some_iff.mp hbs1).2 i hi
            have hlen1 := (zs_loadBytes_eq_some_iff.mp hbs1).1
            rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
            rw [h1, List.getElem?_eq_getElem (by omega)]; rfl
          obtain ⟨bs2, hbs2⟩ := Option.isSome_iff_exists.mp his
          exact ⟨Int.ofBytes bs2, by rw [mem_loadInt_def, hbs2]; rfl⟩
        refine ⟨hs₂, ?_⟩
        have hget_st : ∀ (m : Mem 64) (base : BitVec 64) (p : BitVec 64),
            (storeMem m t base v).get? p =
              if p ∈ bs.At base then (bs.At base).get? p else m.get? p := by
          intro m base p; unfold storeMem
          rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.get?_eq_getElem?, union_eq,
            getElem?_union]
          change (bs.At base)[p]?.or m[p]? = _
          by_cases hp : p ∈ bs.At base
          · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hp)
            simp only [hp, ↓reduceIte, hb, Option.some_or, ExtHashMap.get?_eq_getElem?]
          · simp only [hp, ↓reduceIte, ExtHashMap.getElem?_eq_none hp, Option.none_or,
              ExtHashMap.get?_eq_getElem?]
        refine ⟨?_, ?_, ?_, ?_, fun h => by cases h⟩
        · intro p hp; rw [hget_st] at hp; split at hp
          · next hmem =>
            obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hmem; rw [hbs_len] at hi
            exact ⟨1, by decide, off + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
          · exact hm.dom₁ p hp
        · intro p hp; rw [hget_st] at hp; split at hp
          · next hmem =>
            obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hmem; rw [hbs_len] at hi
            exact ⟨1, by decide, off + i, by rw [← hvp.sameSize 1 (by decide)]; omega,
              by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
          · exact hm.dom₂ p hp
        · intro r hr o ho; rw [hget_st, hget_st]
          have hiff : ρ₁.base r + BitVec.ofNat 64 o ∈ bs.At (ρ₁.base 1 + BitVec.ofNat 64 off) ↔
              ρ₂.base r + BitVec.ofNat 64 o ∈ bs.At (ρ₂.base 1 + BitVec.ofNat 64 off) := by
            rw [mem_At_iff, mem_At_iff, hbs_len]
            constructor <;> rintro ⟨i, hi, heq⟩
            · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
              have hr1 : r = 1 := by
                by_cases h : r = 1; · exact h
                · exact False.elim (hvp.valid₁.disjoint r hr 1 (by decide) h _ ⟨o, ho, rfl⟩
                    ⟨off + i, by omega, heq⟩)
              subst hr1
              have hoo := hvp.valid₁.add_ofNat_inj (by decide) (Nat.le_of_lt ho) (by omega) heq
              exact ⟨i, hi, by rw [BitVec.add_assoc, ← BitVec.ofNat_add, hoo]⟩
            · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
              have hr1 : r = 1 := by
                by_cases h : r = 1; · exact h
                · exact False.elim (hvp.valid₂.disjoint r hr 1 (by decide) h _
                    ⟨o, (hvp.sameSize r hr) ▸ ho, rfl⟩
                    ⟨off + i, by rw [← hvp.sameSize 1 (by decide)]; omega, heq⟩)
              subst hr1
              have hoo := hvp.valid₂.add_ofNat_inj (by decide)
                (Nat.le_of_lt ((hvp.sameSize 1 (by decide)) ▸ ho))
                (by rw [← hvp.sameSize 1 (by decide)]; omega) heq
              exact ⟨i, hi, by rw [BitVec.add_assoc, ← BitVec.ofNat_add, hoo]⟩
          by_cases h1 : ρ₁.base r + BitVec.ofNat 64 o ∈ bs.At (ρ₁.base 1 + BitVec.ofNat 64 off)
          · have h2 := hiff.mp h1
            simp only [h1, h2, ↓reduceIte, ExtHashMap.get?_eq_getElem?,
              ExtHashMap.mem_iff_isSome_getElem?.mp h1, ExtHashMap.mem_iff_isSome_getElem?.mp h2]
          · have h2 : ¬ ρ₂.base r + BitVec.ofNat 64 o ∈ bs.At (ρ₂.base 1 + BitVec.ofNat 64 off) :=
              fun h => h1 (hiff.mpr h)
            simp only [h1, h2, ↓reduceIte]; exact hm.mappedEq r hr o ho
        · intro r hr o ho hsc; rw [hget_st, hget_st]
          by_cases h1 : ρ₁.base r + BitVec.ofNat 64 o ∈ bs.At (ρ₁.base 1 + BitVec.ofNat 64 off)
          · obtain ⟨i, hi, heq⟩ := (mem_At_iff _ _ _).mp h1
            rw [hbs_len] at hi; rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
            have hr1 : r = 1 := by
              by_cases h : r = 1; · exact h
              · exact False.elim (hvp.valid₁.disjoint r hr 1 (by decide) h _ ⟨o, ho, rfl⟩
                  ⟨off + i, by omega, heq⟩)
            subst hr1
            have hoo := hvp.valid₁.add_ofNat_inj (by decide) (Nat.le_of_lt ho) (by omega) heq
            subst hoo
            have h2 : ρ₂.base 1 + BitVec.ofNat 64 (off + i) ∈ bs.At (ρ₂.base 1 +
                BitVec.ofNat 64 off) :=
              (mem_At_iff _ _ _).mpr ⟨i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
            simp only [h1, h2, ↓reduceIte]
            have ha1 : ρ₁.base 1 + BitVec.ofNat 64 (off + i) =
                ρ₁.base 1 + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            have ha2 : ρ₂.base 1 + BitVec.ofNat 64 (off + i) =
                ρ₂.base 1 + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            rw [ha1, ha2, get?_At_idx bs _ i (by omega) (by omega),
              get?_At_idx bs _ i (by omega) (by omega)]
          · have h2 : ¬ ρ₂.base r + BitVec.ofNat 64 o ∈ bs.At (ρ₂.base 1 + BitVec.ofNat 64 off) :=
              by
              intro h2; apply h1
              obtain ⟨i, hi, heq⟩ := (mem_At_iff _ _ _).mp h2
              rw [hbs_len] at hi; rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
              have hr1 : r = 1 := by
                by_cases h : r = 1; · exact h
                · exact False.elim (hvp.valid₂.disjoint r hr 1 (by decide) h _
                    ⟨o, (hvp.sameSize r hr) ▸ ho, rfl⟩
                    ⟨off + i, by rw [← hvp.sameSize 1 (by decide)]; omega, heq⟩)
              subst hr1
              have hoo := hvp.valid₂.add_ofNat_inj (by decide)
                (Nat.le_of_lt ((hvp.sameSize 1 (by decide)) ▸ ho))
                (by rw [← hvp.sameSize 1 (by decide)]; omega) heq
              exact (mem_At_iff _ _ _).mpr ⟨i, by omega, by rw [BitVec.add_assoc,
                ← BitVec.ofNat_add, hoo]⟩
            simp only [h1, h2, ↓reduceIte]; exact hm.scalarBytes r hr o ho hsc
  | scal _ | ptr _ _ | optPtr _ | optHdr _ _ | optPtrOff _ | shiftedBase _ _ | wrapLimit _ =>
      cases hhl

private theorem zs_kissatOptRel_store_scalar {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂) {m₁ m₂ : Mem 64}
    (hm : ZSKissatOptRel ρ₁ ρ₂ m₁ m₂) {t : Ty} {ak : ZSRKind}
    (hhl : zsIsHdrScalarLoad t ak = true) {a₁ a₂ : BitVec 64}
    (ha : ZSValRel kissatZSCfg ρ₁ ρ₂ ak i64 a₁ a₂) (v : Val t) (hs1 : storeOk m₁ t a₁) :
    storeOk m₂ t a₂ ∧
      ZSKissatOptRel ρ₁ ρ₂ (storeMem m₁ t a₁ v) (storeMem m₂ t a₂ v) := by
  obtain ⟨hs2, hpre'⟩ := zs_preInit_store_scalar_local hvp hm.1 hhl ha hs1 (v := v)
  refine ⟨hs2, hpre', ?_⟩
  unfold zsIsHdrScalarLoad at hhl
  cases ak with
  | hdr r lo hi step =>
    cases hr_eq : r == 1 with
    | false =>
      have : r ≠ 1 := fun h => by subst h; simp at hr_eq
      cases r with
      | zero => cases hhl
      | succ r' => cases r' with | zero => exact absurd rfl this | succ _ => cases hhl
    | true =>
      obtain rfl : r = 1 := beq_iff_eq.mp hr_eq
      rcases ha with ⟨_, off, hlo, hhi, _, _, rfl, rfl⟩
      obtain ⟨_, ht_pos, hbd, hsc_all⟩ := zsCheckScalarSpan_sound hhl
      have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
      have hsz2 : 3456 ≤ ρ₂.size 1 := hvp.valid₂.structSize 1 (by decide) fullM6HdrDesc rfl
      have hdisj_slot : ∀ (ρ : Placement) (hV : ZSValidPlacement kissatZSCfg ρ)
          (hsz : 3456 ≤ ρ.size 1) (m : Mem 64) (q : Nat) (hq : q < 432)
          (hne : fullM6HdrDesc.slotKind q ≠ .scal),
          loadVal (storeMem m t (ρ.base 1 + BitVec.ofNat 64 off) v) i64
            (ρ.base 1 + BitVec.ofNat 64 (8 * q)) =
          loadVal m i64 (ρ.base 1 + BitVec.ofNat 64 (8 * q)) := by
        intro ρ hV hsz m q hq hne
        apply zs_loadVal_congr; intro j hj; rw [show i64.bytes = 8 from rfl] at hj
        have hfh_sz : fullM6HdrDesc.size = 3456 := rfl
        rw [zs_storeMem_get? (by omega)]
        have hdiff_ge : t.bytes ≤
            ((ρ.base 1 + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 j) -
              (ρ.base 1 + BitVec.ofNat 64 off)).toNat := by
          by_cases hlt :
              ((ρ.base 1 + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 j) -
                (ρ.base 1 + BitVec.ofNat 64 off)).toNat < t.bytes
          · exfalso
            let k := ((ρ.base 1 + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 j) -
              (ρ.base 1 + BitVec.ofNat 64 off)).toNat
            have heq_bv : ρ.base 1 + BitVec.ofNat 64 (8 * q + j) =
                ρ.base 1 + BitVec.ofNat 64 (off + k) := by
              rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_add, ← BitVec.add_assoc]
              have hk : BitVec.ofNat 64 k =
                  (ρ.base 1 + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 j) -
                    (ρ.base 1 + BitVec.ofNat 64 off) := BitVec.eq_of_toNat_eq (by simp [k])
              rw [hk]; bv_omega
            have hidx_eq : 8 * q + j = off + k :=
              hV.add_ofNat_inj (by decide) (by omega) (by change off + k ≤ ρ.size 1; omega) heq_bv
            have hsc_k := (hsc_all (off + k) (by omega) (by omega)).2
            rw [← hidx_eq] at hsc_k
            unfold ZSStructDesc.isScalarByte ZSStructDesc.isPureScalarSlot at hsc_k
            simp only [show 8 * q + j < fullM6HdrDesc.size by omega,
              ↓reduceIte, show (8 * q + j) / 8 = q by omega] at hsc_k
            have hno_sc : ((List.range 432).all fun m =>
                match fullM6HdrDesc.slotKind m with | .shiftedCap _ _ => false | _ => true) =
                  true := by
              t_kernel_rfl
            cases hk_q : fullM6HdrDesc.slotKind q with
            | scal => exact hne hk_q
            | shiftedCap r h =>
              have := List.all_eq_true.mp hno_sc q (List.mem_range.mpr hq)
              rw [hk_q] at this; cases this
            | ptr _ _ | optPtr _ | optPtrOff _ | shiftedBase _ _ | tailPtr _ _ _ | hdrPtr _ _ =>
              rw [hk_q] at hsc_k; cases hsc_k
          · omega
        rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; exact hdiff_ge), Option.none_or]
      intro q hq hne v₁ v₂ hl1 hl2
      rw [hdisj_slot ρ₁ hvp.valid₁ hsz1 m₁ q hq hne] at hl1
      rw [hdisj_slot ρ₂ hvp.valid₂ hsz2 m₂ q hq hne] at hl2
      exact hm.2 q hq hne v₁ v₂ hl1 hl2
  | scal _ | ptr _ _ | optPtr _ | optHdr _ _ | optPtrOff _ | shiftedBase _ _ | wrapLimit _ =>
      cases hhl

private theorem zs_postArenas_ne_false {nv : Nat} {env : Trie ZSVarInfo} {tf : TFlat [.bool]}
    (hchk : zsCheckPostArenas nv env tf = true) :
    ∀ fuel ls vs m m', interpFlat kissatModule fuel ls vs tf m ≠ .ok (false, ()) m' := by
  intro fuel
  induction fuel generalizing nv env tf with
  | zero => intro _ _ _ _ h; cases h
  | succ fuel ih =>
    intro ls vs m m' h
    cases tf with
    | let_ op k =>
      dsimp only [zsCheckPostArenas] at hchk; dsimp only [interpFlat] at h
      cases hop : evalOp vs op with
      | none => rw [hop] at h; cases h
      | some opR =>
        rw [hop] at h; dsimp only at h
        cases hc : zsCheckOp kissatZSCfg nv env op with
        | none => rw [hc] at hchk; cases hchk
        | some vis =>
          rw [hc] at hchk; dsimp only at hchk; split at hchk
          · exact ih hchk ls _ m m' h
          · cases hchk
    | call f bs args k _ =>
      dsimp only [zsCheckPostArenas] at hchk; dsimp only [interpFlat] at h
      split at hchk
      · cases hfd : (zsSigTableLookup zsInitSigs f).find? _ with
        | none => rw [hfd] at hchk; cases hchk
        | some sig =>
          rw [hfd] at hchk
          cases ha : evalArgs vs args with
          | none => rw [ha] at h; cases h
          | some vargs =>
            rw [ha] at h; dsimp only at h
            cases hlk : lookupFn kissatModule f _ bs with
            | none => rw [hlk] at h; cases h
            | some body =>
              rw [hlk] at h; dsimp only at h
              cases hc : interpFlat kissatModule fuel [] (pushTup vargs []) (reifyFunc body) m with
              | outOfFuel | ub | exit _ _ _ => rw [hc] at h; cases h
              | ok rets m_mid => rw [hc] at h; exact ih hchk ls _ m_mid m' h
      · cases hchk
    | ret vs' =>
      dsimp only [zsCheckPostArenas] at hchk
      rcases vs' with ⟨v, ⟨⟩⟩
      cases v with
      | var _ => cases hchk
      | imm b =>
        cases b with
        | false => cases hchk
        | true => dsimp only [interpFlat, evalArgs, evalArg] at h; cases h
    | roAddr _ _ | fnAddr _ _ | load _ _ _ | store _ _ _ | callTable _ _ _ _ _
    | callInd _ _ _ _ | stackalloc _ _ _ _ _ | jnz _ _ _ | jump _ _ | exit _ _ | hlt
    | group _ _ => cases hchk

/-! ## 2. Pre-Arenas Failure-Path Lock-Step & `kissat_init_workspace = 0#64` Theorem -/

private inductive ZSOptFramesRel (ρ₁ ρ₂ : Placement) (curSet : Bool) :
    List (GroupFrame [.bool]) → List (GroupFrame [.bool]) → List (List ZSLabelSpec) → Prop where
  | nil : ZSOptFramesRel ρ₁ ρ₂ curSet [] [] []
  | cons {entries : List ((_ts : List Ty) × TFlat [.bool])}
      {vs₁ vs₂ : List ((t : Ty) × Val t)} {specs : List ZSLabelSpec}
      {rest₁ rest₂ : List (GroupFrame [.bool])} {rest_chk : List (List ZSLabelSpec)}
      {nv_f : Nat} {env_f : Trie ZSVarInfo}
      (henv : ZSEnvRel kissatZSCfg ρ₁ ρ₂ nv_f env_f vs₁ vs₂)
      (hlen : entries.length = specs.length)
      (hchk : ∀ idx ts ks, listGet? specs idx = some (ts, ks) →
        ∃ b, listGet? entries idx = some ⟨ts, b⟩ ∧ ks.length = ts.length ∧
          zsCheckPreArenas curSet (specs :: rest_chk) (nv_f + ts.length)
            (zsInsertRKinds env_f nv_f ks) b = true ∧
          zsNoParseHdr b = true)
      (hrest : ZSOptFramesRel ρ₁ ρ₂ curSet rest₁ rest₂ rest_chk) :
      ZSOptFramesRel ρ₁ ρ₂ curSet
        (⟨entries, vs₁⟩ :: rest₁) (⟨entries, vs₂⟩ :: rest₂) (specs :: rest_chk)

private theorem zsOptFramesRel_lookup {ρ₁ ρ₂ : Placement} {curSet : Bool}
    {ls₁ ls₂ : List (GroupFrame [.bool])} {ls_chk : List (List ZSLabelSpec)}
    (hfr : ZSOptFramesRel ρ₁ ρ₂ curSet ls₁ ls₂ ls_chk) :
    ∀ {j : Nat} {ts : List Ty} {ks : List ZSRKind},
      zsLookupLabelSpec ls_chk j = some (ts, ks) →
      ∃ b vs_t₁ vs_t₂ ls_t₁ ls_t₂ ls_t_chk nv_f env_f,
        lookupLabel ls₁ j = some ⟨ts, b, vs_t₁, ls_t₁⟩ ∧
        lookupLabel ls₂ j = some ⟨ts, b, vs_t₂, ls_t₂⟩ ∧
        ks.length = ts.length ∧
        ZSEnvRel kissatZSCfg ρ₁ ρ₂ nv_f env_f vs_t₁ vs_t₂ ∧
        ZSOptFramesRel ρ₁ ρ₂ curSet ls_t₁ ls_t₂ ls_t_chk ∧
        zsCheckPreArenas curSet ls_t_chk (nv_f + ts.length) (zsInsertRKinds env_f nv_f ks) b =
          true ∧
        zsNoParseHdr b = true := by
  induction hfr with
  | nil => intro j _ _ hlk; cases hlk
  | @cons entries vs₁ vs₂ specs rest₁ rest₂ rest_chk nv_f env_f henv hlen hchk hrest ih =>
    intro j ts ks hlk
    dsimp only [zsLookupLabelSpec] at hlk; dsimp only [lookupLabel]; rw [hlen]
    by_cases hlt : j < specs.length
    · simp only [hlt, ↓reduceIte] at hlk ⊢
      obtain ⟨b, hge, hkl, hb, hno⟩ := hchk j ts ks hlk
      rw [hge]
      exact ⟨b, _, _, _, _, _, _, _, rfl, rfl, hkl, henv, .cons henv hlen hchk hrest, hb, hno⟩
    · simp only [hlt, ↓reduceIte] at hlk ⊢; exact ih hlk

private theorem zsCheckPreBlocks_entries {curSet : Bool} {ls_chk : List (List ZSLabelSpec)}
    {nv : Nat} {env : Trie ZSVarInfo} :
    ∀ {sig : List (List Ty)} {bodies : TBlocks [.bool] sig} {frame : List ZSLabelSpec},
      zsPushLabelSpecs .empty sig 0 [] = some frame →
      zsCheckPreBlocks curSet ls_chk nv env bodies = true →
      zsNoParseHdrBlocks bodies = true →
      (pushTBlocks bodies []).length = frame.length ∧
      ∀ idx ts ks, listGet? frame idx = some (ts, ks) →
        ∃ b, listGet? (pushTBlocks bodies []) idx = some ⟨ts, b⟩ ∧ ks.length = ts.length ∧
          zsCheckPreArenas curSet ls_chk (nv + ts.length) (zsInsertRKinds env nv ks) b = true ∧
          zsNoParseHdr b = true
  | [], .nil, _, hps, _, _ => by
      dsimp only [zsPushLabelSpecs] at hps; cases hps
      exact ⟨rfl, fun idx _ _ h => by cases idx <;> cases h⟩
  | ts :: rest, .cons b bs, frame, hps, hb, hno => by
      dsimp only [zsPushLabelSpecs] at hps
      simp only [Trie.find?, List.length_map, beq_self_eq_true, ↓reduceIte] at hps
      simp only [zsCheckPreBlocks, Bool.and_eq_true] at hb
      simp only [zsNoParseHdrBlocks, Bool.and_eq_true] at hno
      have hshift : ∀ hid acc',
          zsPushLabelSpecs .empty rest hid acc' =
            (zsPushLabelSpecs .empty rest 0 []).map (· ++ acc') := by
        clear hps hb hno b bs frame ts
        induction rest with
        | nil => intro _ _; rfl
        | cons t r ih =>
          intro hid acc'
          dsimp only [zsPushLabelSpecs]
          simp only [Trie.find?, List.length_map, beq_self_eq_true, ↓reduceIte]
          rw [ih (hid + 1) ((t, t.map fun _ => ZSRKind.scal .any) :: acc'),
            ih 1 [(t, t.map fun _ => ZSRKind.scal .any)]]
          cases zsPushLabelSpecs .empty r 0 [] <;> simp [List.append_assoc]
      rw [hshift 1 [(ts, ts.map fun _ => ZSRKind.scal .any)]] at hps
      cases hps0 : zsPushLabelSpecs .empty rest 0 [] with
      | none => rw [hps0] at hps; cases hps
      | some frame0 =>
        rw [hps0] at hps; simp only [Option.map_some, Option.some.injEq] at hps; subst hps
        obtain ⟨hlen0, hchk0⟩ := zsCheckPreBlocks_entries hps0 hb.2 hno.2
        have hlen_app : (pushTBlocks (TBlocks.cons (ts := ts) b bs) []).length =
            (frame0 ++ [(ts, ts.map fun _ => ZSRKind.scal .any)]).length := by
          change (pushTBlocks bs [⟨ts, b⟩]).length = _
          rw [pushTBlocks_append bs [⟨ts, b⟩], List.length_append, List.length_append, hlen0]; rfl
        refine ⟨hlen_app, fun idx ts' ks' hg => ?_⟩
        change ∃ b', listGet? (pushTBlocks bs [⟨ts, b⟩]) idx = some ⟨ts', b'⟩ ∧ _
        rw [pushTBlocks_append bs [⟨ts, b⟩]]
        have hget_app : ∀ {α : Type _} (xs ys : List α) (i : Nat),
            listGet? (xs ++ ys) i =
              if i < xs.length then listGet? xs i else listGet? ys (i - xs.length) := by
          intro α xs ys; induction xs with
          | nil => intro i; simp
          | cons x xs ih =>
            intro i; cases i with
            | zero => simp [listGet?]
            | succ j =>
              dsimp only [List.cons_append, listGet?, List.length_cons]
              simp only [Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
              exact ih j
        rw [hget_app frame0 _ idx] at hg
        rw [hget_app (pushTBlocks bs []) _ idx, hlen0]
        by_cases hlt : idx < frame0.length
        · simp only [hlt, ↓reduceIte] at hg ⊢; exact hchk0 idx ts' ks' hg
        · simp only [hlt, ↓reduceIte] at hg ⊢
          cases hsub : idx - frame0.length with
          | zero =>
            rw [hsub] at hg; dsimp only [listGet?, Option.some.injEq, Prod.mk.injEq] at hg
            rcases hg with ⟨rfl, rfl⟩; exact ⟨b, rfl, List.length_map _, hb.1, hno.1⟩
          | succ k => rw [hsub] at hg; cases hg

private theorem zs_preArenas_false_lockstep {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂) :
    ∀ (fuel₁ : Nat) {curSet : Bool} {ls_chk : List (List ZSLabelSpec)}
      {ls₁ ls₂ : List (GroupFrame [.bool])} {nv : Nat} {env : Trie ZSVarInfo}
      {vs₁ vs₂ : List ((t : Ty) × Val t)} {tf : TFlat [.bool]} {m₁ m₂ m₁' : Mem 64},
      ZSOptFramesRel ρ₁ ρ₂ curSet ls₁ ls₂ ls_chk →
      ZSEnvRel kissatZSCfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      ZSKissatOptRel ρ₁ ρ₂ m₁ m₂ →
      zsCheckPreArenas curSet ls_chk nv env tf = true →
      zsNoParseHdr tf = true →
      interpFlat kissatModule fuel₁ ls₁ vs₁ tf m₁ = .ok (false, ()) m₁' →
      ∃ f₂ m₂', interpFlat kissatModule f₂ ls₂ vs₂ tf m₂ = .ok (false, ()) m₂' ∧
        ZSKissatOptRel ρ₁ ρ₂ m₁' m₂'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1 => by cases h1
  | fuel₁ + 1, curSet, ls_chk, ls₁, ls₂, nv, env, vs₁, vs₂, tf, m₁, m₂, m₁',
      hfr, henv, hm, hchk, hno, h1 => by
      cases tf with
      | let_ op k =>
        dsimp only [interpFlat] at h1; dsimp only [zsCheckPreArenas] at hchk
        simp only [zsNoParseHdr] at hno
        peel1 h1 => opR₁ hop1; peel1 hchk => vis hcop
        split at hchk
        · obtain ⟨opR₂, hop2⟩ := zs_evalOp_some_i henv op hcop hop1
          obtain ⟨_, henv'⟩ := zsCheckOp_sound hvp henv op hcop hop1 hop2
          obtain ⟨f₂, m₂', hr2, hm'⟩ :=
            zs_preArenas_false_lockstep hvp fuel₁ hfr henv' hm hchk hno h1
          exact ⟨f₂ + 1, m₂', by dsimp only [interpFlat]; rw [hop2]; exact hr2, hm'⟩
        · cases hchk
      | load t a k =>
        dsimp only [interpFlat] at h1; dsimp only [zsCheckPreArenas] at hchk
        simp only [zsNoParseHdr] at hno
        peel1 h1 => a₁ ha1; peel1 h1 => v₁ hl1; peel1 hchk => ai hai
        split at hchk
        · next hhl =>
          obtain ⟨a₂, ha2⟩ := zs_evalArg_some_i henv hai ha1
          have hav := (zsArgInfo_sound henv hai ha1 ha2).1
          have hl2 : loadVal m₂ t a₂ = some v₁ := zs_preInit_load_scalar hvp hm.1 hhl hav hl1
          have hsc_rel : ZSScalRel kissatZSCfg ρ₁ ρ₂ (zsLoadScalInfo t) t v₁ := by
            unfold zsLoadScalInfo; split
            · exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v₁.isLt, Nat.one_dvd _⟩
            · exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v₁.isLt, Nat.one_dvd _⟩
            · exact ⟨Nat.zero_le _, Nat.le_of_lt_succ v₁.isLt, Nat.one_dvd _⟩
            · cases t <;> trivial
          have henv' : ZSEnvRel kissatZSCfg ρ₁ ρ₂ (nv + 1)
              (env.insert nv (.ofKind (.scal (zsLoadScalInfo t))))
              (⟨t, v₁⟩ :: vs₁) (⟨t, v₁⟩ :: vs₂) :=
            henv.push_ofKind ⟨rfl, hsc_rel⟩
          obtain ⟨f₂, m₂', hr2, hm'⟩ :=
            zs_preArenas_false_lockstep hvp fuel₁ hfr henv' hm hchk hno h1
          exact ⟨f₂ + 1, m₂', by
            dsimp only [interpFlat]; rw [ha2]; dsimp only; rw [hl2]; exact hr2, hm'⟩
        · cases hchk
      | store v a k =>
        dsimp only [interpFlat] at h1; dsimp only [zsCheckPreArenas] at hchk
        simp only [zsNoParseHdr] at hno
        peel1 h1 => v₁ hv1; peel1 h1 => a₁ ha1; peel1 h1 => i₁ hs1
        peel1 hchk => vi hvi; peel1 hchk => ai hai
        split at hchk
        · next hboth =>
          have hsc := (Bool.and_eq_true_iff.mp hboth).1
          have hhl := (Bool.and_eq_true_iff.mp hboth).2
          obtain ⟨v₂, hv2⟩ := zs_evalArg_some_i henv hvi hv1
          obtain ⟨a₂, ha2⟩ := zs_evalArg_some_i henv hai ha1
          have hvv := (zsArgInfo_sound henv hvi hv1 hv2).1
          have hav := (zsArgInfo_sound henv hai ha1 ha2).1
          have hveq : v₁ = v₂ := by
            cases hk : vi.kind <;> rw [hk] at hsc hvv
            · exact hvv.1
            all_goals cases hsc
          subst hveq
          obtain ⟨⟨i₂, hs2⟩, hm'⟩ := zs_kissatOptRel_store_scalar hvp hm hhl hav v₁ ⟨i₁, hs1⟩
          obtain ⟨f₂, m₂', hr2, hm''⟩ :=
            zs_preArenas_false_lockstep hvp fuel₁ hfr henv hm' hchk hno h1
          exact ⟨f₂ + 1, m₂', by
            dsimp only [interpFlat]; rw [hv2, ha2]; dsimp only; rw [hs2]; exact hr2, hm''⟩
        · cases hchk
      | call f bs args k _ =>
        dsimp only [interpFlat] at h1; dsimp only [zsCheckPreArenas] at hchk
        simp only [zsNoParseHdr, Bool.and_eq_true, bne_iff_ne] at hno
        peel1 h1 => vargs₁ ha1; peel1 h1 => body hlk
        cases hc1 : interpFlat kissatModule fuel₁ [] (pushTup vargs₁ []) (reifyFunc body) m₁ with
        | outOfFuel | ub | exit _ _ _ => rw [hc1] at h1; cases h1
        | ok rets₁ m_mid₁ =>
          rw [hc1] at h1
          cases hfd : (zsSigTableLookup zsInitSigs f).find? _ with
          | none => rw [hfd] at hchk; cases hchk
          | some sig =>
            rw [hfd] at hchk
            have hpred := List.find?_some hfd
            have hsub := (Bool.and_eq_true_iff.mp hpred).2
            obtain ⟨vargs₂, ha2⟩ := zs_evalArgs_some_sub_i henv hsub ha1
            have hargs_rel := zsCheckArgSubtypes_sound hvp henv hsub ha1 ha2
            by_cases hia : f = "kissat_init_arenas"
            · subst hia
              simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
              exact False.elim (zs_postArenas_ne_false hchk.2 fuel₁ ls₁ _ m_mid₁ m₁' h1)
            · simp only [beq_false_of_ne hia, beq_false_of_ne hno.1,
                Bool.false_eq_true, ↓reduceIte] at hchk
              split at hchk
              · next hpure_f =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                rcases hchk with ⟨rfl, hk_chk⟩
                have hargs_eq : vargs₁ = vargs₂ := by
                  have hsig_pure : ∀ s ∈ zsSigTableLookup zsInitSigs f,
                      ∀ k ∈ s.argKinds, k = zsKScal := by
                    have hp' : ((f = "kissat_fixed_bytes" ∨ f = "kissat_calc_max_vars") ∨
                        f = "kissat_calc_extend_cap") ∨ f = "kissat_calc_scratch_cap" := by
                      simp only [Bool.or_eq_true, beq_iff_eq] at hpure_f; exact hpure_f
                    rcases hp' with ((rfl | rfl) | rfl) | rfl <;> (intro s hs; revert s hs; decide)
                  have hall := hsig_pure sig (List.mem_of_find?_eq_some hfd)
                  have hgen : ∀ (ks : List ZSRKind) (ts : List Ty) (xs₁ xs₂ : Tup Val ts),
                      (∀ k ∈ ks, k = zsKScal) →
                      ZSTupValRel kissatZSCfg ρ₁ ρ₂ ks ts xs₁ xs₂ → xs₁ = xs₂ := by
                    intro ks; induction ks with
                    | nil =>
                      intro ts xs₁ xs₂ _ hr; cases ts with | nil => rfl | cons _ _ => cases hr
                    | cons k ks ih =>
                      intro ts xs₁ xs₂ hk hr
                      cases ts with
                      | nil => cases hr
                      | cons t ts =>
                        rcases xs₁ with ⟨a1, r1⟩; rcases xs₂ with ⟨a2, r2⟩
                        rcases hr with ⟨ha, hr'⟩
                        have hke : k = zsKScal := hk k List.mem_cons_self
                        subst hke
                        exact Prod.ext ha.1
                          (ih ts r1 r2 (fun x hx => hk x (List.mem_cons_of_mem _ hx)) hr')
                  exact hgen _ _ _ _ hall hargs_rel
                subst hargs_eq
                have hnm_c := zs_pureInitCallee_sound hlk hpure_f
                obtain ⟨rfl, hc2⟩ := zs_noMemFlat_sound
                  (fun _ _ _ _ hl hp => zs_pureInitCallee_sound hl hp) fuel₁ .nil hnm_c hc1
                have hrets_rel : ZSTupValRel kissatZSCfg ρ₁ ρ₂ sig.retKinds [i64] rets₁ rets₁ := by
                  have hsig_r : sig.retKinds = [zsKScal] := by
                    have hp' : ((f = "kissat_fixed_bytes" ∨ f = "kissat_calc_max_vars") ∨
                        f = "kissat_calc_extend_cap") ∨ f = "kissat_calc_scratch_cap" := by
                      simp only [Bool.or_eq_true, beq_iff_eq] at hpure_f; exact hpure_f
                    have hall_r : ∀ s ∈ zsSigTableLookup zsInitSigs f, s.retKinds = [zsKScal] := by
                      rcases hp' with ((rfl | rfl) | rfl) | rfl <;>
                        (intro s hs; revert s hs; decide)
                    exact hall_r sig (List.mem_of_find?_eq_some hfd)
                  rw [hsig_r]; rcases rets₁ with ⟨r0, ⟨⟩⟩; exact ⟨⟨rfl, trivial⟩, trivial⟩
                have henv' := ZSEnvRel.pushRKinds henv hrets_rel
                obtain ⟨fk₂, m₂', hk2, hm'⟩ :=
                  zs_preArenas_false_lockstep hvp fuel₁ hfr henv' hm hk_chk hno.2 h1
                let fm := max fuel₁ fk₂
                have hc2m : interpFlat kissatModule fm [] (pushTup vargs₁ []) (reifyFunc body) m₂ =
                    .ok rets₁ m₂ := by
                  rw [interpFlat_mono (Nat.le_max_left fuel₁ fk₂) (by rw [hc2]; intro h; cases h),
                    hc2]
                have hk2m : interpFlat kissatModule fm ls₂ (pushTup rets₁ vs₂) k m₂ =
                    .ok (false, ()) m₂' := by
                  rw [interpFlat_mono (Nat.le_max_right fuel₁ fk₂) (by rw [hk2]; intro h; cases h),
                    hk2]
                exact ⟨fm + 1, m₂', by
                  dsimp only [interpFlat]; rw [ha2]; dsimp only; rw [hlk]; dsimp only
                  rw [hc2m]; exact hk2m, hm'⟩
              · cases hchk
      | jnz c t e =>
        dsimp only [interpFlat] at h1; dsimp only [zsCheckPreArenas] at hchk
        simp only [zsNoParseHdr, Bool.and_eq_true] at hno
        peel1 h1 => b₁ hc1; peel1 hchk => ci hci
        simp only [Bool.and_eq_true] at hchk; rcases hchk with ⟨⟨hsc, hct⟩, hce⟩
        obtain ⟨b₂, hc2⟩ := zs_evalArg_some_i henv hci hc1
        obtain ⟨hcv, hcb, _⟩ := zsArgInfo_sound henv hci hc1 hc2
        have hb_eq : b₁ = b₂ := by
          cases hk : ci.kind <;> rw [hk] at hsc hcv
          · exact hcv.1
          all_goals cases hsc
        subst hb_eq
        obtain ⟨ht_refs, hf_refs, _⟩ := hcb rfl; simp only [cast_eq] at ht_refs hf_refs
        cases b₁ with
        | true =>
          obtain ⟨f₂, m₂', hr2, hm'⟩ :=
            zs_preArenas_false_lockstep hvp fuel₁ hfr
              (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.trueRefs env henv (ht_refs rfl))
              hm hct hno.1 h1
          exact ⟨f₂ + 1, m₂', by dsimp only [interpFlat]; rw [hc2]; exact hr2, hm'⟩
        | false =>
          obtain ⟨f₂, m₂', hr2, hm'⟩ :=
            zs_preArenas_false_lockstep hvp fuel₁ hfr
              (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.falseRefs env henv (hf_refs rfl))
              hm hce hno.2 h1
          exact ⟨f₂ + 1, m₂', by dsimp only [interpFlat]; rw [hc2]; exact hr2, hm'⟩
      | jump j args =>
        rename_i ts
        dsimp only [interpFlat] at h1; dsimp only [zsCheckPreArenas] at hchk
        peel1 h1 => vargs₁ ha1; peel1 hchk => spec hlk; rcases spec with ⟨ts', ks⟩
        simp only [Bool.and_eq_true, Ty.listBeq_iff_eq] at hchk
        rcases hchk with ⟨rfl, hsub⟩
        obtain ⟨vargs₂, ha2⟩ := zs_evalArgs_some_sub_i henv hsub ha1
        obtain ⟨b, vs_t₁, vs_t₂, ls_t₁, ls_t₂, ls_t_chk, nv_f, env_f,
          hll1, hll2, _, henv_f, hfr_t, hbchk, hno_b⟩ := zsOptFramesRel_lookup hfr hlk
        rw [hll1] at h1; dsimp only at h1
        cases hdec : listTyDecEq ts ts with
        | isFalse hne => exact False.elim (hne rfl)
        | isTrue _ =>
          rw [hdec] at h1; dsimp only at h1
          have henv_t := ZSEnvRel.pushRKinds henv_f (zsCheckArgSubtypes_sound hvp henv hsub ha1 ha2)
          obtain ⟨f₂, m₂', hr2, hm'⟩ :=
            zs_preArenas_false_lockstep hvp fuel₁ hfr_t henv_t hm hbchk hno_b h1
          exact ⟨f₂ + 1, m₂', by
            dsimp only [interpFlat]; rw [ha2]; dsimp only; rw [hll2]; dsimp only
            rw [hdec]; exact hr2, hm'⟩
      | ret vs' =>
        dsimp only [interpFlat] at h1; peel1 h1 => r₁ ha1; cases h1
        dsimp only [zsCheckPreArenas] at hchk
        rcases vs' with ⟨v, ⟨⟩⟩
        cases v with
        | var _ => cases hchk
        | imm b =>
          cases b with
          | true => cases hchk
          | false => exact ⟨1, m₂, rfl, hm⟩
      | group bodies k =>
        dsimp only [interpFlat] at h1; dsimp only [zsCheckPreArenas] at hchk
        simp only [zsNoParseHdr, Bool.and_eq_true] at hno
        peel1 hchk => frame hps
        simp only [Bool.and_eq_true] at hchk; rcases hchk with ⟨hb, hk⟩
        obtain ⟨hlen_b, hchk_b⟩ := zsCheckPreBlocks_entries hps hb hno.1
        have hfr' := ZSOptFramesRel.cons henv hlen_b hchk_b hfr
        obtain ⟨f₂, m₂', hr2, hm'⟩ :=
          zs_preArenas_false_lockstep hvp fuel₁ hfr' henv hm hk hno.2 h1
        exact ⟨f₂ + 1, m₂', hr2, hm'⟩
      | roAddr _ _ | fnAddr _ _ | callTable _ _ _ _ _ | callInd _ _ _ _
      | stackalloc _ _ _ _ _ | exit _ _ | hlt => cases hchk

private def zsInitImplTail : TFlat [.bool] :=
  match reifyFunc Src.Internal.kissat_init_state_impl_body with
  | .call (as := [.bits 64, .bits 64, .bits 64]) "kissat_parse_header" [.bool]
      (.var 4, .var 3, .var 2, ()) (.jnz (.var 0) k_true (.ret (.imm false, ()))) _ => k_true
  | _ => .hlt

private def zsInitImplHint : InlineHint :=
  match reifyFunc Src.Internal.kissat_init_state_impl_body with
  | .call (as := [.bits 64, .bits 64, .bits 64]) "kissat_parse_header" [.bool]
      (.var 4, .var 3, .var 2, ()) (.jnz (.var 0) _ (.ret (.imm false, ()))) hint => hint
  | _ => .auto

private theorem zs_initImpl_reify :
    reifyFunc Src.Internal.kissat_init_state_impl_body =
      .call (as := [i64, i64, i64]) "kissat_parse_header" [.bool]
        (.var 4, .var 3, .var 2, ())
        (.jnz (.var 0) zsInitImplTail (.ret (.imm false, ()))) zsInitImplHint := by
  t_kernel_rfl

private theorem zs_initImplTail_noPh : zsNoParseHdr zsInitImplTail = true := by
  t_kernel_rfl

private theorem zs_initImplTail_chk :
    zsCheckPreArenas true [] 6
      (zsInsertRKinds (zsInsertRKinds Trie.empty 0
        [zsKInPtr, zsKInPtr, zsKHdr, zsKScal, zsKScal]) 5 [zsKScal])
      zsInitImplTail = true := by
  t_kernel_rfl

/-- **Main Failure-Path Theorem:** Whenever `kissat_init_workspace` returns `0#64` on a `3456 ≤
wlen`
workspace pair satisfying `ZSKissatOptRel ρ₁ ρ₂`, the outputs `m₁', m₂'` STILL satisfy
`ZSKissatOptRel ρ₁ ρ₂ m₁' m₂'` (preserving BOTH `zsKissatWorkScalEq` AND all `42` pointer slots
of `FullHdr` under `.optPtrOff`)! -/
public theorem zs_kissat_init_ws_fail_optRel {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hsz1 : ρ₁.size 1 = 3456)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64) (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64)
    {cnfBytes : List UInt8} (hlen0 : cnfBytes.length = ρ₁.size 0)
    {m₁ m₂ m₁' m₂' : Mem 64} (hm : ZSKissatOptRel ρ₁ ρ₂ m₁ m₂)
    (hin1 : ∀ i (hi : i < cnfBytes.length),
      m₁.get? (ρ₁.base 0 + BitVec.ofNat 64 i) = some (cnfBytes[i]'hi))
    (hfull1 : ∀ o, 2304 ≤ o → o < 3456 →
      (m₁.get? (ρ₁.base 1 + BitVec.ofNat 64 o)).isSome = true)
    (fuel : BitVec 64) {f₁ f₂ : Nat}
    (h1 : interpFn kissatModule f₁
      ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
        Src.Internal.kissat_init_workspace_body⟩
      (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1,
        BitVec.ofNat 64 (3456 + ρ₁.size 2), fuel, ()) m₁ = .ok (0#64, ()) m₁')
    (h2 : interpFn kissatModule f₂
      ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
        Src.Internal.kissat_init_workspace_body⟩
      (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1,
        BitVec.ofNat 64 (3456 + ρ₁.size 2), fuel, ()) m₂ = .ok (0#64, ()) m₂') :
    ZSKissatOptRel ρ₁ ρ₂ m₁' m₂' := by
  let avail := BitVec.ofNat 64 (3456 + ρ₁.size 2)
  have hmax2 : ρ₁.size 2 ≤ qbe3MaxBytes := hvp.valid₁.size_le_max (by decide)
  have hqbe : qbe3MaxBytes = 2 ^ 36 := rfl
  have hav_tn : avail.toNat = 3456 + ρ₁.size 2 := by
    dsimp only [avail]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hfit1 : (ρ₁.base 1).toNat + avail.toNat < 2 ^ 64 := by
    have hf1 := hvp.valid₁.fits 1 (by decide); have hf2 := hvp.valid₁.fits 2 (by decide)
    have hb2 : (ρ₁.base 2).toNat = (ρ₁.base 1).toNat + 3456 := by
      rw [hcarve₁, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    omega
  have hfit2 : (ρ₂.base 1).toNat + avail.toNat < 2 ^ 64 := by
    have hf1 := hvp.valid₂.fits 1 (by decide); have hf2 := hvp.valid₂.fits 2 (by decide)
    have hsz2 := hvp.sameSize 2 (by decide); have hsz1_2 := hvp.sameSize 1 (by decide)
    have hb2 : (ρ₂.base 2).toNat = (ρ₂.base 1).toNat + 3456 := by
      rw [hcarve₂, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    omega
  have hwp1 : Func.wp (runEnv kissatModule) Src.Internal.kissat_init_workspace_body
      (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1, avail, fuel, ()) m₁
      (fun rv mv => rv = (0#64, ()) ∧ mv = m₁') (fun _ _ _ _ => False) := by
    have hren_eq := Func.renorm_eq_self (full_moduleOk.wf_mem zs_fnInitWsLit_mem)
    dsimp only at hren_eq; rw [← hren_eq]
    exact interpFlat_complete (M := kissatModule) (fun _ _ _ _ _ _ _ h => h) f₁
      (fun rv mv => rv = (0#64, ()) ∧ mv = m₁') (fun _ _ _ _ => False) [] []
      (pushTup (as := [i64, i64, i64, i64, i64])
        (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1, avail, fuel, ()) [])
      (reifyFunc Src.Internal.kissat_init_workspace_body) m₁ (.ok (0#64, ()) m₁')
      (by t_kernel_rfl) .nil h1 (by intro h; cases h) ⟨rfl, rfl⟩
  have hlt_f : avail.ult 3456 = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, hav_tn,
      show (3456 : BitVec 64).toNat = 3456 from rfl]; omega
  have hgt_f : (18446744073709551615 - avail).ult (ρ₁.base 1) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not]
    have hsub : ((18446744073709551615 : BitVec 64) - avail).toNat = 2 ^ 64 - 1 - avail.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [show (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]; omega)),
        show (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]
    rw [hsub]; omega
  simp only [Func.wp, Src.Internal.kissat_init_workspace_body, wp_let_cmp_eq, wp_let_sub_eq,
    wp_let_add_eq, wp_jnz, wp_ret, vals_nil, vals_cons, Arg.val_var, Arg.val_imm,
    CmpOp.evalBits, liftCmp, lift2, cast_eq, hlt_f, hgt_f,
    Bool.false_eq_true, false_implies, true_implies, true_and] at hwp1
  dsimp only [wp, vals, Arg.val] at hwp1
  obtain ⟨P_is, E_is, ⟨b_is, f_is, res_is, hlk_is, hrun_is, hne_is, hok_is⟩, hP_is, hE_is⟩ := hwp1
  have hlk_is_eq := lookupFn_of_mem full_moduleOk.nodup zs_fnInitStateLit_mem
  rw [hlk_is_eq] at hlk_is; cases hlk_is
  cases res_is with
  | outOfFuel => exact False.elim (hne_is rfl)
  | ub => exact False.elim hok_is
  | exit _ _ _ => exact False.elim (hE_is _ _ _ _ hok_is)
  | ok r_is m_is =>
    rcases r_is with ⟨b_ret, ⟨⟩⟩
    have hcont_is := hP_is (b_ret, ()) m_is hok_is
    cases b_ret with
    | true =>
      simp only [Bool.true_eq_false, false_implies, true_implies, and_true] at hcont_is
      obtain ⟨P_ti, E_ti, ⟨b_ti, f_ti, res_ti, hlk_ti, _, hne_ti, hok_ti⟩, hP_ti, hE_ti⟩ := hcont_is
      cases res_ti with
      | outOfFuel => exact False.elim (hne_ti rfl)
      | ub => exact False.elim hok_ti
      | exit _ _ _ => exact False.elim (hE_ti _ _ _ _ hok_ti)
      | ok r_ti m_ti =>
        have ⟨h0_eq, _⟩ := hP_ti r_ti m_ti hok_ti
        have hhp_ne : ρ₁.base 1 + 2304#64 ≠ 0#64 := by
          intro h0; have hn := congrArg BitVec.toNat h0
          rw [BitVec.toNat_add, show (2304#64 : BitVec 64).toNat = 2304 from rfl,
            Nat.mod_eq_of_lt (by omega)] at hn
          change _ = 0 at hn; omega
        exact False.elim (hhp_ne (Prod.mk.inj h0_eq).1)
    | false =>
      simp only [Bool.false_eq_true, false_implies, true_implies, true_and] at hcont_is
      obtain ⟨_, hmis_eq⟩ := hcont_is; subst m_is
      have hwp_is : Func.wp (runEnv kissatModule) Src.Internal.kissat_init_state_body
          (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64,
            avail - 2304#64, fuel, ()) m₁
          (fun rv mv => rv = (false, ()) ∧ mv = m₁') (fun _ _ _ _ => False) := by
        have hren_eq := Func.renorm_eq_self (full_moduleOk.wf_mem zs_fnInitStateLit_mem)
        dsimp only at hren_eq; rw [← hren_eq]
        exact interpFlat_complete (M := kissatModule) (fun _ _ _ _ _ _ _ h => h) f_is
          (fun rv mv => rv = (false, ()) ∧ mv = m₁') (fun _ _ _ _ => False) [] []
          (pushTup (as := [i64, i64, i64, i64, i64])
            (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64,
              avail - 2304#64, fuel, ()) [])
          (reifyFunc Src.Internal.kissat_init_state_body) m₁ (.ok (false, ()) m₁')
          (by t_kernel_rfl) .nil hrun_is (by intro h; cases h) ⟨rfl, rfl⟩
      dsimp only [Func.wp, Src.Internal.kissat_init_state_body, wp, vals, Arg.val] at hwp_is
      obtain ⟨P_im, E_im, ⟨b_im, f_im, res_im, hlk_im, hrun_im, hne_im, hok_im⟩, hP_im, hE_im⟩ :=
          hwp_is
      have hlk_im_eq := lookupFn_of_mem full_moduleOk.nodup zs_fnInitStateImplLit_mem
      rw [hlk_im_eq] at hlk_im; cases hlk_im
      cases res_im with
      | outOfFuel => exact False.elim (hne_im rfl)
      | ub => exact False.elim hok_im
      | exit _ _ _ => exact False.elim (hE_im _ _ _ _ hok_im)
      | ok r_im m_im =>
        rcases hP_im r_im m_im hok_im with ⟨hr_im_eq, hm_im_eq⟩
        subst hm_im_eq
        rcases r_im with ⟨b_im_v, ⟨⟩⟩
        have hb_im_f : b_im_v = false := congrArg Prod.fst hr_im_eq
        subst hb_im_f
        obtain ⟨fph1, fph2, ok_ph, m₁p, m₂p, hph1, hph2, hm_p⟩ :=
          zs_kissat_parse_header_step_opt hvp hsz1 hlen0 hm hin1 hfull1
        have hf_pos : 0 < f_im := by cases f_im with | zero => cases hrun_im | succ _ => omega
        obtain ⟨f_im', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hf_pos)
        dsimp only [interpFunc] at hrun_im
        rw [zs_initImpl_reify] at hrun_im; dsimp only [interpFlat] at hrun_im
        have hev1 : evalArgs (ts := [i64, i64, i64])
            (pushTup (as := [i64, i64, i64, i64, i64])
              (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64,
                avail - 2304#64, fuel, ()) [])
            (.var 4, .var 3, .var 2, ()) =
            some (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 +
              2304#64, ()) := by
          simp [evalArgs, evalArg, pushTup, lookupV, listGet?, castTy]
        have hlk_ph := lookupFn_of_mem full_moduleOk.nodup zs_fnParseHeaderLit_mem
        rw [hev1, hlk_ph] at hrun_im; dsimp only at hrun_im
        cases hc_ph : interpFlat kissatModule f_im' []
            (pushTup (as := [i64, i64, i64])
              (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64, ()) [])
            (reifyFunc Src.Dimacs.kissat_parse_header_body) m₁ with
        | outOfFuel | ub | exit _ _ _ => rw [hc_ph] at hrun_im; cases hrun_im
        | ok r_ph m_ph =>
          rw [hc_ph] at hrun_im
          have heq_ph := interpFn_ok_eq (by exact hc_ph :
            interpFn kissatModule f_im' ⟨"kissat_parse_header", [i64, i64, i64], [.bool],
              Src.Dimacs.kissat_parse_header_body⟩ _ m₁ = .ok r_ph m_ph) hph1
          rcases heq_ph with ⟨rfl, rfl⟩
          have hrun_im2 : ∃ f_im2 m₂'',
              interpFn kissatModule f_im2
                ⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool],
                  Src.Internal.kissat_init_state_impl_body⟩
                (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 + 2304#64,
                  avail - 2304#64, fuel, ()) m₂ = .ok (false, ()) m₂'' ∧
              ZSKissatOptRel ρ₁ ρ₂ m_im m₂'' := by
            have hev2 : evalArgs (ts := [i64, i64, i64])
                (pushTup (as := [i64, i64, i64, i64, i64])
                  (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 + 2304#64,
                    avail - 2304#64, fuel, ()) [])
                (.var 4, .var 3, .var 2, ()) =
                some (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 +
                  2304#64, ()) := by
              simp [evalArgs, evalArg, pushTup, lookupV, listGet?, castTy]
            cases ok_ph with
            | false =>
              cases f_im' with
              | zero => cases hrun_im
              | succ f_im'' =>
                dsimp only [interpFlat] at hrun_im
                have hev0 : evalArg (pushTup (as := [.bool]) (false, ())
                    (pushTup (as := [i64, i64, i64, i64, i64])
                      (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64,
                        avail - 2304#64, fuel, ()) [])) (.var (t := .bool) 0) = some false := by
                  simp [evalArg, pushTup, lookupV, listGet?, castTy]
                rw [hev0] at hrun_im
                cases f_im'' with
                | zero => cases hrun_im
                | succ _ =>
                  dsimp only [interpFlat, evalArgs, evalArg] at hrun_im; cases hrun_im
                  let fm := max fph2 2
                  have hph2m : interpFlat kissatModule fm []
                      (pushTup (as := [i64, i64, i64])
                        (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 +
                          2304#64, ()) [])
                      (reifyFunc Src.Dimacs.kissat_parse_header_body) m₂ = .ok (false, ()) m₂p := by
                    dsimp only [interpFn, interpFunc] at hph2
                    rw [interpFlat_mono (Nat.le_max_left fph2 2) (by rw [hph2]; intro h; cases h),
                      hph2]
                  refine ⟨fm + 1, m₂p, ?_, hm_p⟩
                  dsimp only [interpFn, interpFunc]; rw [zs_initImpl_reify]; dsimp only [interpFlat]
                  rw [hev2]; dsimp only; rw [hlk_ph]; dsimp only; rw [hph2m]
                  obtain ⟨fm', hfm'⟩ : ∃ k, fm = k + 2 := ⟨fm - 2, by omega⟩
                  rw [hfm']; dsimp only [interpFlat]
                  have hev0_2 : evalArg (pushTup (as := [.bool]) (false, ())
                      (pushTup (as := [i64, i64, i64, i64, i64])
                        (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 +
                          2304#64,
                          avail - 2304#64, fuel, ()) [])) (.var (t := .bool) 0) = some false := by
                    simp [evalArg, pushTup, lookupV, listGet?, castTy]
                  rw [hev0_2]; rfl
            | true =>
              cases f_im' with
              | zero => cases hrun_im
              | succ f_im'' =>
                dsimp only [interpFlat] at hrun_im
                have hev0 : evalArg (pushTup (as := [.bool]) (true, ())
                    (pushTup (as := [i64, i64, i64, i64, i64])
                      (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64,
                        avail - 2304#64, fuel, ()) [])) (.var (t := .bool) 0) = some true := by
                  simp [evalArg, pushTup, lookupV, listGet?, castTy]
                rw [hev0] at hrun_im
                have hargs0 : ZSTupValRel kissatZSCfg ρ₁ ρ₂
                    [zsKInPtr, zsKInPtr, zsKHdr, zsKScal, zsKScal] [i64, i64, i64, i64, i64]
                    (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 + 2304#64,
                      avail - 2304#64, fuel, ())
                    (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 + 2304#64,
                      avail - 2304#64, fuel, ()) :=
                  ⟨⟨by decide, 0, Nat.zero_le _, Nat.zero_le _, by simp, by simp⟩,
                   ⟨by decide, cnfBytes.length, Nat.zero_le _, by omega, rfl, rfl⟩,
                   ⟨by decide, 2304, Nat.le_refl _, Nat.le_refl _, by simp, by omega, rfl, rfl⟩,
                   ⟨rfl, trivial⟩, ⟨rfl, trivial⟩, trivial⟩
                have henv1 : ZSEnvRel kissatZSCfg ρ₁ ρ₂ 6
                    (zsInsertRKinds (zsInsertRKinds Trie.empty 0
                      [zsKInPtr, zsKInPtr, zsKHdr, zsKScal, zsKScal]) 5 [zsKScal])
                    (pushTup (as := [.bool]) (true, ())
                      (pushTup (as := [i64, i64, i64, i64, i64])
                        (ρ₁.base 0, ρ₁.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₁.base 1 +
                          2304#64,
                          avail - 2304#64, fuel, ()) []))
                    (pushTup (as := [.bool]) (true, ())
                      (pushTup (as := [i64, i64, i64, i64, i64])
                        (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 +
                          2304#64,
                          avail - 2304#64, fuel, ()) [])) :=
                  ZSEnvRel.pushRKinds (ts := [.bool]) (ks := [zsKScal]) (xs₁ := (true, ())) (xs₂ :=
                    (true, ()))
                    (ZSEnvRel.init hargs0) ⟨⟨rfl, trivial⟩, trivial⟩
                obtain ⟨ft2, m₂'', hrt2, hm_fin⟩ :=
                    zs_preArenas_false_lockstep hvp f_im'' .nil henv1
                  hm_p zs_initImplTail_chk zs_initImplTail_noPh hrun_im
                let fm := max fph2 (ft2 + 1)
                have hph2m : interpFlat kissatModule fm []
                    (pushTup (as := [i64, i64, i64])
                      (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 +
                        2304#64, ()) [])
                    (reifyFunc Src.Dimacs.kissat_parse_header_body) m₂ = .ok (true, ()) m₂p := by
                  dsimp only [interpFn, interpFunc] at hph2
                  rw [interpFlat_mono (Nat.le_max_left fph2 (ft2 +
                    1)) (by rw [hph2]; intro h; cases h), hph2]
                have hjnz2 : interpFlat kissatModule fm []
                    (pushTup (as := [.bool]) (true, ())
                      (pushTup (as := [i64, i64, i64, i64, i64])
                        (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 +
                          2304#64,
                          avail - 2304#64, fuel, ()) []))
                    (.jnz (.var 0) zsInitImplTail (.ret (.imm false, ()))) m₂p =
                      .ok (false, ()) m₂'' := by
                  have h1' : interpFlat kissatModule (ft2 + 1) []
                      (pushTup (as := [.bool]) (true, ())
                        (pushTup (as := [i64, i64, i64, i64, i64])
                          (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 +
                            2304#64,
                            avail - 2304#64, fuel, ()) []))
                      (.jnz (.var 0) zsInitImplTail (.ret (.imm false, ()))) m₂p =
                        .ok (false, ()) m₂'' := by
                    dsimp only [interpFlat]
                    have hev0_2 : evalArg (pushTup (as := [.bool]) (true, ())
                        (pushTup (as := [i64, i64, i64, i64, i64])
                          (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 +
                            2304#64,
                            avail - 2304#64, fuel, ()) [])) (.var (t := .bool) 0) = some true := by
                      simp [evalArg, pushTup, lookupV, listGet?, castTy]
                    rw [hev0_2]; exact hrt2
                  rw [interpFlat_mono (Nat.le_max_right fph2 (ft2 +
                    1)) (by rw [h1']; intro h; cases h), h1']
                refine ⟨fm + 1, m₂'', ?_, hm_fin⟩
                dsimp only [interpFn, interpFunc]; rw [zs_initImpl_reify]; dsimp only [interpFlat]
                rw [hev2]; dsimp only; rw [hlk_ph]; dsimp only; rw [hph2m]; exact hjnz2
          obtain ⟨f_im2, m₂'', him2, hm_fin⟩ := hrun_im2
          have hterm_run : EnvTerminates kissatModule (runEnv kissatModule) :=
            fun _ _ _ _ _ _ _ ⟨b, f, res, hl, hr, hn, ho⟩ => ⟨b, hl, f, res, hr, hn, ho⟩
          have his2 : ∃ f_s, interpFn kissatModule f_s
              ⟨"kissat_init_state", [i64, i64, i64, i64, i64], [.bool],
                Src.Internal.kissat_init_state_body⟩
              (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 + 2304#64,
                avail - 2304#64, fuel, ()) m₂ = .ok (false, ()) m₂'' := by
            have hwp_s : Func.wp (runEnv kissatModule) Src.Internal.kissat_init_state_body
                (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 + 2304#64,
                  avail - 2304#64, fuel, ()) m₂
                (fun rv mv => rv = (false, ()) ∧ mv = m₂'') (fun _ _ _ _ => False) := by
              dsimp only [Func.wp, Src.Internal.kissat_init_state_body, wp, vals, Arg.val]
              exact ⟨fun rv mv => rv = (false, ()) ∧ mv = m₂'', fun _ _ _ _ => False,
                zs_runEnv_of_interpFn zs_fnInitStateImplLit_mem him2, fun _ _ h => h,
                  fun _ _ _ _ h => h⟩
            have hren := Func.renorm_spec (full_moduleOk.wf_mem zs_fnInitStateLit_mem) hwp_s
            dsimp only [Func.wp, Func.renorm, denoteFunc] at hren
            obtain ⟨f_s, res, hr, hne, hok⟩ := wp_terminates_flat hterm_run
              (fun rv mv => rv = (false, ()) ∧ mv = m₂'') (fun _ _ _ _ => False)
              (reifyFunc Src.Internal.kissat_init_state_body) (by t_kernel_rfl) [] []
              (pushTup (as := [i64, i64, i64, i64, i64])
                (ρ₂.base 0, ρ₂.base 0 + BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1 + 2304#64,
                  avail - 2304#64, fuel, ()) []) m₂ .nil hren
            cases res with
            | outOfFuel => exact False.elim (hne rfl)
            | ub | exit _ _ _ => exact False.elim hok
            | ok rv mv => rcases hok with ⟨rfl, rfl⟩; exact ⟨f_s, hr⟩
          obtain ⟨f_s2, hr_s2⟩ := his2
          have hgt_f2 : (18446744073709551615 - avail).ult (ρ₂.base 1) = false := by
            simp only [BitVec.ult, decide_eq_false_iff_not]
            have hsub : ((18446744073709551615 : BitVec 64) - avail).toNat =
                2 ^ 64 - 1 - avail.toNat := by
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                rw [show (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]; omega)),
                show (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]
            rw [hsub]; omega
          have hwp_w2 : Func.wp (runEnv kissatModule) Src.Internal.kissat_init_workspace_body
              (ρ₂.base 0, ρ₂.base 0 +
                BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1, avail, fuel, ()) m₂
              (fun rv mv => rv = (0#64, ()) ∧ mv = m₂'') (fun _ _ _ _ => False) := by
            simp only [Func.wp, Src.Internal.kissat_init_workspace_body, wp_let_cmp_eq,
              wp_let_sub_eq,
              wp_let_add_eq, wp_jnz, wp_ret, vals_nil, vals_cons, Arg.val_var, Arg.val_imm,
              CmpOp.evalBits, liftCmp, lift2, cast_eq, hlt_f, hgt_f2,
              Bool.false_eq_true, false_implies, true_implies, true_and]
            dsimp only [wp, vals, Arg.val]
            exact ⟨fun rv mv => rv = (false, ()) ∧ mv = m₂'', fun _ _ _ _ => False,
              zs_runEnv_of_interpFn zs_fnInitStateLit_mem hr_s2,
              fun _ _ ⟨hrv, hmv⟩ => by
                subst hrv; subst hmv; exact ⟨(fun h => by cases h), fun _ => ⟨rfl, rfl⟩⟩,
              fun _ _ _ _ h => h⟩
          have hren2 := Func.renorm_spec (full_moduleOk.wf_mem zs_fnInitWsLit_mem) hwp_w2
          dsimp only [Func.wp, Func.renorm, denoteFunc] at hren2
          obtain ⟨f_w2, res_w2, hr_w2, hne_w2, hok_w2⟩ := wp_terminates_flat hterm_run
            (fun rv mv => rv = (0#64, ()) ∧ mv = m₂'') (fun _ _ _ _ => False)
            (reifyFunc Src.Internal.kissat_init_workspace_body) (by t_kernel_rfl) [] []
            (pushTup (as := [i64, i64, i64, i64, i64])
              (ρ₂.base 0, ρ₂.base 0 +
                BitVec.ofNat 64 cnfBytes.length, ρ₂.base 1, avail, fuel, ()) [])
            m₂ .nil hren2
          cases res_w2 with
          | outOfFuel => exact False.elim (hne_w2 rfl)
          | ub | exit _ _ _ => exact False.elim hok_w2
          | ok rv mv =>
            rcases hok_w2 with ⟨rfl, rfl⟩
            have heq2 := interpFn_ok_eq h2 hr_w2
            rw [heq2.2]; exact hm_fin

private theorem univNativeBinSlabIndepCecKissatFail_std3_bundle : True := by
  let _ := @zs_kissat_init_ws_fail_optRel
  trivial

#assert_std3 univNativeBinSlabIndepCecKissatFail_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissatFail
