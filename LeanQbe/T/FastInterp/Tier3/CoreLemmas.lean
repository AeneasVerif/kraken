/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Tier3.Core
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.OpSimLemmas
public import LeanQbe.T.FastInterp.WordLemmas
public import LeanQbe.T.FastInterp.Compile
public import LeanQbe.T.FlatInterp
import LeanQbe.T.OpsLemmas

/-!
# Tier-3 Translation-Validation Lemmas (`LeanQbe.T.FastInterp.Tier3.CoreLemmas`)

Generic block-step, word-op, memory-op, and fuel-free `Acc` loop-lifting lemmas (`<= std3`,
zero `sorry`, zero `unsafe`) used by `tier3_fn!` to validate compiled Tier-3 functions against
`LeanQbe.T.interpFn`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.Tier3

open LeanQbe.T
open LeanQbe.T.FastInterp

/-! ## 1. Fuel, `UInt64`, and `limK` Arithmetic Helpers -/

public theorem fuel_dec_lt {fuel : UInt64} (h : ¬ (fuel == 0) = true) :
    (fuel - 1).toNat < fuel.toNat := by
  have hne : fuel ≠ 0 := fun e => h (beq_iff_eq.mpr e)
  have hpos : 1 ≤ fuel.toNat := Nat.pos_of_ne_zero fun hz =>
    hne (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
  rw [UInt64.toNat_sub_of_le _ _
    (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.toNat_one]; exact hpos))]
  simp only [UInt64.toNat_one]; omega

public theorem u32_eq_ofNat_of_toNat {b : UInt32} {k : Nat} (hk : k < 2 ^ 32) (h : b.toNat = k) :
    b = UInt32.ofNat k := UInt32.toNat.inj (by rw [h, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hk])
public theorem getElem?_some_lt {α : Type} {xs : List α} {i : Nat} {v : α}
    (h : xs[i]? = some v) : i < xs.length := (List.getElem?_eq_some_iff.mp h).1
public theorem nat_forall_lt_zero {P : Nat → Prop} : ∀ (i : Nat), i < 0 → P i :=
  fun _ h => absurd h (Nat.not_lt_zero _)
public theorem nat_forall_lt_succ {n : Nat} {P : Nat → Prop}
    (h0 : P 0) (hs : ∀ j, j < n → P (j + 1)) : ∀ (i : Nat), i < n + 1 → P i
  | 0, _ => h0
  | j + 1, h => hs j (Nat.lt_of_succ_lt_succ h)

private theorem lt_lim_sub_of_lt {sz addr : UInt64} {k : Nat} (hk : k < 2 ^ 64)
    (hk_nat : (OfNat.ofNat k : UInt64).toNat = k) (h : addr.toNat + (k + 1) ≤ sz.toNat) :
    addr < (if sz < OfNat.ofNat k then 0 else sz - OfNat.ofNat k) := by
  have hk_nat' : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk]
  have hnot : ¬ (sz < OfNat.ofNat k) := fun hlt => by
    have := UInt64.lt_iff_toNat_lt.mp hlt; rw [hk_nat] at this; omega
  have hle : OfNat.ofNat k ≤ sz := by rw [UInt64.le_iff_toNat_le, hk_nat]; omega
  simp only [hnot, ↓reduceIte]; rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ hle]
  change addr.toNat < sz.toNat - (UInt64.ofNat k).toNat; rw [hk_nat']; omega

public theorem lt_lim1_of_lt {sz addr : UInt64} (h : addr.toNat + 1 ≤ sz.toNat) :
    addr < lim1 sz := by dsimp only [lim1]; exact UInt64.lt_iff_toNat_lt.mpr (by omega)
public theorem lt_lim2_of_lt {sz addr : UInt64} (h : addr.toNat + 2 ≤ sz.toNat) :
    addr < lim2 sz := lt_lim_sub_of_lt (k := 1) (by decide) rfl h
public theorem lt_lim4_of_lt {sz addr : UInt64} (h : addr.toNat + 4 ≤ sz.toNat) :
    addr < lim4 sz := lt_lim_sub_of_lt (k := 3) (by decide) rfl h
public theorem lt_lim8_of_lt {sz addr : UInt64} (h : addr.toNat + 8 ≤ sz.toNat) :
    addr < lim8 sz := lt_lim_sub_of_lt (k := 7) (by decide) rfl h

public theorem t3_addr_mask40_eq {sz : UInt64} (m : T3Mem sz) {addr : UInt64}
    (h : addr.toNat < sz.toNat) : addr &&& 0xFFFFFFFFFF = addr := by
  have h1 : addr.toNat < m.mem.size := m.hsz ▸ h
  have h2 : addr.toNat < 2 ^ 40 := Nat.lt_trans h1 m.h40
  apply UInt64.toNat.inj
  change (addr.toBitVec &&& (0xFFFFFFFFFF : UInt64).toBitVec).toNat = addr.toNat
  rw [BitVec.toNat_and, UInt64.toNat_toBitVec,
    show ((0xFFFFFFFFFF : UInt64).toBitVec).toNat = 2 ^ 40 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h2]

public theorem t3_lt_lim1_mask40 {sz : UInt64} (m : T3Mem sz) (addr : UInt64)
    (h : addr < lim1 sz) : addr &&& 0xFFFFFFFFFF = addr :=
  t3_addr_mask40_eq m (UInt64.lt_iff_toNat_lt.mp h)

private theorem t3_lt_lim_sub_mask40 {sz addr k : UInt64} (m : T3Mem sz)
    (h : addr < if sz < k then 0 else sz - k) : addr &&& 0xFFFFFFFFFF = addr := by
  apply t3_addr_mask40_eq m
  by_cases h0 : sz < k
  · simp only [h0, ↓reduceIte] at h
    exact absurd (UInt64.lt_iff_toNat_lt.mp h) (by simp)
  · simp only [h0, ↓reduceIte] at h
    have hs := UInt64.lt_iff_toNat_lt.mp h
    have hle : k ≤ sz := by
      rw [UInt64.le_iff_toNat_le]
      exact Nat.le_of_not_lt fun hlt => h0 (UInt64.lt_iff_toNat_lt.mpr hlt)
    rw [UInt64.toNat_sub_of_le _ _ hle] at hs; omega

public theorem t3_lt_lim2_mask40 {sz : UInt64} (m : T3Mem sz) (addr : UInt64)
    (h : addr < lim2 sz) : addr &&& 0xFFFFFFFFFF = addr := t3_lt_lim_sub_mask40 m h
public theorem t3_lt_lim4_mask40 {sz : UInt64} (m : T3Mem sz) (addr : UInt64)
    (h : addr < lim4 sz) : addr &&& 0xFFFFFFFFFF = addr := t3_lt_lim_sub_mask40 m h
public theorem t3_lt_lim8_mask40 {sz : UInt64} (m : T3Mem sz) (addr : UInt64)
    (h : addr < lim8 sz) : addr &&& 0xFFFFFFFFFF = addr := t3_lt_lim_sub_mask40 m h

/-! ## 2. Value Environment Refinement (`EnvRefines`) -/

/-- Evaluate a single `Arg K t` against a newest-first `List UInt64`. -/
@[expose] public def evalArgU (us : List UInt64) {t : Ty} : Arg K t → UInt64
  | .var i => us.getD i 0
  | .imm c => enc t c
/-- Evaluate a tuple of `Arg K`s against a newest-first `List UInt64`. -/
@[expose] public def evalArgsU (us : List UInt64) :
    {ts : List Ty} → Tup (Arg K) ts → Tup (fun _ : Ty => UInt64) ts
  | [], () => ()
  | _ :: _, (a, as) => (evalArgU us a, evalArgsU us as)
/-- Evaluate a tuple of `Arg K`s to a `List UInt64` matching `encTup`. -/
@[expose] public def evalArgsListU (us : List UInt64) :
    {ts : List Ty} → Tup (Arg K) ts → List UInt64
  | [], () => []
  | _ :: _, (a, as) => evalArgU us a :: evalArgsListU us as
/-- Push encoded result words onto a newest-first `List UInt64` matching `pushTup`. -/
@[expose] public def pushEncTup :
    {ts : List Ty} → Tup (fun _ : Ty => UInt64) ts → List UInt64 → List UInt64
  | [], (), acc => acc
  | _ :: _, (u, us), acc => pushEncTup us (u :: acc)

/-- Entry-wise correspondence between `interpFlat`'s `vs` and Tier-3's `UInt64` locals `us`. -/
@[expose] public def EnvRefines : List ((t : Ty) × Val t) → List UInt64 → Prop
  | [], [] => True
  | ⟨t, v⟩ :: vs, u :: us => u = enc t v ∧ EnvRefines vs us
  | _, _ => False

public theorem encVal_eq_enc (t : Ty) (v : Val t) : encVal v = enc t v := rfl

public theorem envRefines_length :
    {vs : List ((t : Ty) × Val t)} → {us : List UInt64} →
    EnvRefines vs us → vs.length = us.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, hrest⟩ => by simp [envRefines_length hrest]

public theorem envRefines_push {t : Ty} {v : Val t} {vs : List ((t : Ty) × Val t)}
    {u : UInt64} {us : List UInt64} (hu : u = enc t v) (h : EnvRefines vs us) :
    EnvRefines (⟨t, v⟩ :: vs) (u :: us) := ⟨hu, h⟩

public theorem envRefines_pushTup :
    {ts : List Ty} → (xs : Tup Val ts) →
    {vs : List ((t : Ty) × Val t)} → {us : List UInt64} →
    EnvRefines vs us → EnvRefines (pushTup xs vs) (pushEncTup (encWordTup xs) us)
  | [], (), _, _, h => h
  | _ :: _, (_, xs), _, _, h => envRefines_pushTup xs (envRefines_push rfl h)

private theorem castTy_some_iff {V : Ty → Type} :
    ∀ {a b : Ty} {x : V a} {y : V b}, castTy a b x = some y → ∃ h : a = b, h ▸ x = y
  | .bool, .bool, _, _, h => by dsimp only [castTy] at h; cases h; exact ⟨rfl, rfl⟩
  | .bits _, .bits _, _, _, h | .float _, .float _, _, _, h => by
    dsimp only [castTy] at h; split at h
    · rename_i heq; subst heq; cases h; exact ⟨rfl, rfl⟩
    · cases h
  | .pair a1 b1, .pair a2 b2, _, _, h => by
    dsimp only [castTy] at h
    cases h1 : tyDecEq a1 a2 <;> cases h2 : tyDecEq b1 b2 <;> simp [h1, h2] at h
    rename_i e1 e2; subst e1; subst e2; exact ⟨rfl, h⟩
  | .bool, .bits _, _, _, h | .bool, .float _, _, _, h | .bool, .pair _ _, _, _, h
  | .bits _, .bool, _, _, h | .bits _, .float _, _, _, h | .bits _, .pair _ _, _, _, h
  | .float _, .bool, _, _, h | .float _, .bits _, _, _, h | .float _, .pair _ _, _, _, h
  | .pair _ _, .bool, _, _, h | .pair _ _, .bits _, _, _, h | .pair _ _, .float _, _, _, h => by
    dsimp only [castTy] at h; cases h

private theorem lookupV_envRefines :
    {vs : List ((t : Ty) × Val t)} → {us : List UInt64} → EnvRefines vs us →
    ∀ {t : Ty} {i : Nat} {v : Val t}, lookupV vs t i = some v → us.getD i 0 = enc t v
  | [], [], _, _, _, _, h => by dsimp only [lookupV, listGet?] at h; cases h
  | ⟨_, _⟩ :: _, u :: _, ⟨hu, _⟩, _, 0, _, h => by
    dsimp only [lookupV, listGet?] at h
    obtain ⟨heq, hval⟩ := castTy_some_iff h
    subst heq; subst hval; exact hu
  | _ :: _, _ :: _, ⟨_, hrest⟩, _, _ + 1, _, h => by
    dsimp only [lookupV, listGet?] at h
    exact lookupV_envRefines hrest h

public theorem evalArgU_eq_enc {vs : List ((t : Ty) × Val t)} {us : List UInt64}
    (henv : EnvRefines vs us) {t : Ty} {a : Arg K t} {v : Val t}
    (h : evalArg vs a = some v) : evalArgU us a = enc t v := by
  cases a with
  | var _ => exact lookupV_envRefines henv h
  | imm _ => dsimp only [evalArg] at h; cases h; rfl

public theorem evalArgsU_eq_encWordTup {vs : List ((t : Ty) × Val t)} {us : List UInt64}
    (henv : EnvRefines vs us) : {ts : List Ty} → {args : Tup (Arg K) ts} → {vals : Tup Val ts} →
    evalArgs vs args = some vals → evalArgsU us args = encWordTup vals
  | [], (), (), _ => rfl
  | _ :: _, (a, as), (v, vs'), h => by
    dsimp only [evalArgs, Option.bind_eq_bind] at h
    cases ha : evalArg vs a with
    | none => rw [ha] at h; cases h
    | some va =>
      cases has : evalArgs vs as with
      | none => simp [ha, has] at h
      | some vas =>
        simp only [ha, has, Option.bind_some, Option.some.injEq] at h; cases h
        dsimp only [evalArgsU, encWordTup]
        rw [evalArgU_eq_enc henv ha, evalArgsU_eq_encWordTup henv has]
public theorem evalArgsListU_eq_encTup {vs : List ((t : Ty) × Val t)} {us : List UInt64}
    (henv : EnvRefines vs us) : {ts : List Ty} → {args : Tup (Arg K) ts} → {vals : Tup Val ts} →
    evalArgs vs args = some vals → evalArgsListU us args = encTup vals
  | [], (), (), _ => rfl
  | _ :: _, (a, as), (v, vs'), h => by
    dsimp only [evalArgs, Option.bind_eq_bind] at h
    cases ha : evalArg vs a with
    | none => rw [ha] at h; cases h
    | some va =>
      cases has : evalArgs vs as with
      | none => simp [ha, has] at h
      | some vas =>
        simp only [ha, has, Option.bind_some, Option.some.injEq] at h; cases h
        dsimp only [evalArgsListU, encTup, encVal_eq_enc]
        rw [evalArgU_eq_enc henv ha, evalArgsListU_eq_encTup henv has]

private theorem pushEncTup_eq_reverse_append : {ts : List Ty} → (xs : Tup Val ts) →
    (us0 : List UInt64) → pushEncTup (encWordTup xs) us0 = (encTup xs).reverse ++ us0
  | [], (), us0 => rfl
  | _ :: _, (x, xs), us0 => by
    dsimp only [encWordTup, pushEncTup, encTup, encVal_eq_enc]
    rw [pushEncTup_eq_reverse_append xs (enc _ x :: us0), List.reverse_cons,
      List.append_assoc, List.singleton_append]

public theorem envRefines_of_encTup :
    {as : List Ty} → (args : Tup Val as) → EnvRefines (pushTup args []) (encTup args).reverse
  | [], () => trivial
  | _ :: _, (a, as) => by
    have h2 := envRefines_pushTup as (envRefines_push (t := _) (v := a) (vs := []) (u := enc _ a)
      (us := []) rfl trivial)
    rw [pushTup_append, pushEncTup_eq_reverse_append] at h2
    dsimp only [pushTup, encTup, encVal_eq_enc]
    rw [pushTup_append, List.reverse_cons]; exact h2

/-! ## 3. Suffix Preservation and Label Stack Invariant (`FrameChainOk`) -/

/-- `sub` is a suffix of `full`. -/
@[expose] public def IsSuffixOf {α : Type} (sub full : List α) : Prop := ∃ pfx, full = pfx ++ sub
public theorem isSuffixOf_refl {α : Type} (xs : List α) : IsSuffixOf xs xs := ⟨[], rfl⟩
public theorem isSuffixOf_cons {α : Type} {sub full : List α} (x : α)
    (h : IsSuffixOf sub full) : IsSuffixOf sub (x :: full) :=
  let ⟨pfx, hp⟩ := h; ⟨x :: pfx, by rw [hp]; rfl⟩
public theorem isSuffixOf_trans {α : Type} {a b c : List α}
    (h1 : IsSuffixOf a b) (h2 : IsSuffixOf b c) : IsSuffixOf a c := by
  obtain ⟨p1, rfl⟩ := h1; obtain ⟨p2, rfl⟩ := h2; exact ⟨p2 ++ p1, by simp [List.append_assoc]⟩

public theorem envRefines_drop_suffix {vs_sub vs : List ((t : Ty) × Val t)} {us : List UInt64}
    {d : Nat} (henv : EnvRefines vs us) (hsuff : IsSuffixOf vs_sub vs) (hlen : vs_sub.length = d) :
    EnvRefines vs_sub (us.drop (us.length - d)) := by
  obtain ⟨pfx, rfl⟩ := hsuff
  have hlen_us := envRefines_length henv
  rw [List.length_append, hlen] at hlen_us
  rw [show us.length - d = pfx.length by omega]
  clear hlen hlen_us
  induction pfx generalizing us with
  | nil => simpa using henv
  | cons _ _ ih =>
    cases us with
    | nil => simp [EnvRefines] at henv
    | cons _ _ => dsimp only [List.cons_append, EnvRefines] at henv; exact ih henv.2

/-- Static metadata for one Tier-3 basic block. -/
public structure BlkSpec (rs : List Ty) where
  savedDepth : Nat
  argTys : List Ty
  body : TFlat rs
  visIds : List Nat

/-- Invariant linking `interpFlat`'s dynamic `GroupFrame` stack `ls` to the static block table. -/
public inductive FrameChainOk {rs : List Ty} (table : List (BlkSpec rs)) :
    List Nat → List ((t : Ty) × Val t) → List (GroupFrame rs) → Prop where
  | nil {vs} : FrameChainOk table [] vs []
  | cons {grpIds restIds : List Nat} {entries : List ((_ts : List Ty) × TFlat rs)}
      {vs_grp vs_cur : List ((t : Ty) × Val t)} {rest : List (GroupFrame rs)}
      (hrest : FrameChainOk table restIds vs_grp rest)
      (hsuff : IsSuffixOf vs_grp vs_cur)
      (hlen : grpIds.length = entries.length)
      (hentries : ∀ (k : Nat) (hk : k < grpIds.length),
        ∃ spec, table[grpIds[k]]? = some spec ∧
          spec.savedDepth = vs_grp.length ∧
          spec.visIds = grpIds ++ restIds ∧
          entries[k]'(hlen ▸ hk) = ⟨spec.argTys, spec.body⟩) :
      FrameChainOk table (grpIds ++ restIds) vs_cur (⟨entries, vs_grp⟩ :: rest)

public theorem frameChainOk_cons_vs {rs : List Ty} {table : List (BlkSpec rs)}
    {visIds : List Nat} {vs : List ((t : Ty) × Val t)} {ls : List (GroupFrame rs)}
    (v : (t : Ty) × Val t) (h : FrameChainOk table visIds vs ls) :
    FrameChainOk table visIds (v :: vs) ls := by
  cases h with
  | nil => exact .nil
  | cons hrest hsuff hlen hentries => exact .cons hrest (isSuffixOf_cons v hsuff) hlen hentries

public theorem frameChainOk_pushTup_vs {rs : List Ty} {table : List (BlkSpec rs)}
    {visIds : List Nat} : {ts : List Ty} → (xs : Tup Val ts) →
    {vs : List ((t : Ty) × Val t)} → {ls : List (GroupFrame rs)} →
    FrameChainOk table visIds vs ls →
    FrameChainOk table visIds (pushTup xs vs) ls
  | [], (), _, _, h => h
  | _ :: _, (x, xs'), _, _, h => frameChainOk_pushTup_vs xs' (frameChainOk_cons_vs ⟨_, x⟩ h)

private theorem listGet?_eq_getElem {α : Type} :
    ∀ (j : Nat) (xs : List α) (hj : j < xs.length), listGet? xs j = some xs[j]
  | 0, _ :: _, _ => rfl
  | j + 1, _ :: xs, hj => listGet?_eq_getElem j xs (Nat.lt_of_succ_lt_succ hj)

public theorem frameChainOk_lookupLabel {rs : List Ty} {table : List (BlkSpec rs)} :
    {visIds : List Nat} → {vs_cur : List ((t : Ty) × Val t)} → {ls : List (GroupFrame rs)} →
    FrameChainOk table visIds vs_cur ls →
    ∀ {j tgtId : Nat} {spec : BlkSpec rs},
    visIds[j]? = some tgtId → table[tgtId]? = some spec →
    ∃ vs_tgt ls_tgt,
      lookupLabel ls j = some ⟨spec.argTys, spec.body, vs_tgt, ls_tgt⟩ ∧
      vs_tgt.length = spec.savedDepth ∧
      IsSuffixOf vs_tgt vs_cur ∧
      FrameChainOk table spec.visIds vs_tgt ls_tgt
  | _, _, _, .nil, j, _, _, hvis, _ => by simp at hvis
  | _, vs_cur, _, @FrameChainOk.cons _ _ grpIds restIds entries vs_grp _ rest
      hrest hsuff hlen hentries, j, tgtId, spec, hvis, hspec => by
    dsimp only [lookupLabel]
    by_cases hj : j < grpIds.length
    · have hj_e : j < entries.length := hlen ▸ hj
      simp only [hj_e, ↓reduceIte]
      have hget_vis : (grpIds ++ restIds)[j]? = some grpIds[j] := by
        rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
      rw [hget_vis, Option.some.injEq] at hvis; subst hvis
      obtain ⟨spec', hspec', hdep, Hvis, he_eq⟩ := hentries j hj
      rw [hspec] at hspec'; cases hspec'
      rw [listGet?_eq_getElem j entries hj_e, he_eq]
      refine ⟨vs_grp, ⟨entries, vs_grp⟩ :: rest, rfl, hdep.symm, hsuff, ?_⟩
      rw [Hvis]; exact .cons hrest (isSuffixOf_refl vs_grp) hlen hentries
    · have hj_e : ¬ (j < entries.length) := by omega
      simp only [hj_e, ↓reduceIte]
      rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at hvis
      rw [← hlen]
      obtain ⟨vs_tgt, ls_tgt, hl, hdep, hsuff', hok'⟩ :=
        frameChainOk_lookupLabel hrest hvis hspec
      exact ⟨vs_tgt, ls_tgt, hl, hdep, isSuffixOf_trans hsuff' hsuff, hok'⟩

/-! ## 4. Loop Lifting (`T3PostCall`, `T3LoopMatchCall`, `runSafeLoop_of_rel`,
  `runSafeCallLoop_of_rel`) -/

/-- Block-body postcondition connecting `T3LoopOut` to `interpFlat` outcome, `.call`, and `Cont`. -/
@[expose] public def T3PostCall {rs : List Ty} {sz : UInt64} (res : Tup Val rs) (m' : Mem 64)
    (sz0 : Nat) (CallPre : String → List UInt64 → T3Mem sz → Prop)
    (CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop)
    (Cont : Nat → T3YieldState sz → Prop) (fuel : Nat)
    (out : T3LoopOut sz (T3YieldState sz)) : Prop :=
  match out with
  | .done resU memOut => resU = encTup res ∧ MemRefines memOut.mem m' ∧ memOut.mem.size = sz0
  | .trap => False
  | .yield s' => ∃ fuel_rem < fuel, Cont fuel_rem s'
  | .call fn args mem resume =>
    CallPre fn args mem ∧
    ∀ resU mem1, CallPost fn args mem resU mem1 →
      ∃ fuel_rem < fuel, Cont fuel_rem (resume resU mem1)

/-- Call-free specialization of `T3PostCall`. -/
public abbrev T3Post {rs : List Ty} {sz : UInt64} (res : Tup Val rs) (m' : Mem 64)
    (sz0 : Nat) (Cont : Nat → T3YieldState sz → Prop) (fuel : Nat)
    (out : T3LoopOut sz (T3YieldState sz)) : Prop :=
  T3PostCall res m' sz0 (fun _ _ _ => False) (fun _ _ _ _ _ => False) Cont fuel out

public theorem t3PostCall_mono {rs : List Ty} {sz : UInt64} {res : Tup Val rs} {m' : Mem 64}
    {sz0 : Nat} {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {Cont : Nat → T3YieldState sz → Prop} {f1 f2 : Nat} (hle : f1 ≤ f2)
    {out : T3LoopOut sz (T3YieldState sz)}
    (h : T3PostCall res m' sz0 CallPre CallPost Cont f1 out) :
    T3PostCall res m' sz0 CallPre CallPost Cont f2 out := by
  cases out with
  | done _ _ | trap => exact h
  | yield _ => obtain ⟨fr, hlt, hc⟩ := h; exact ⟨fr, Nat.lt_of_lt_of_le hlt hle, hc⟩
  | call _ _ _ _ =>
    exact ⟨h.1, fun r m1 hp =>
      let ⟨fr, hlt, hc⟩ := h.2 r m1 hp; ⟨fr, Nat.lt_of_lt_of_le hlt hle, hc⟩⟩

public theorem t3Post_mono {rs : List Ty} {sz : UInt64} {res : Tup Val rs} {m' : Mem 64}
    {sz0 : Nat} {Cont : Nat → T3YieldState sz → Prop} {f1 f2 : Nat} (hle : f1 ≤ f2)
    {out : T3LoopOut sz (T3YieldState sz)} (h : T3Post res m' sz0 Cont f1 out) :
    T3Post res m' sz0 Cont f2 out :=
  t3PostCall_mono hle h

/-- Strong-induction invariant for `go fuel_u64 ...`: allows `≤ fuel` yield at `fuel_u64 == 0`. -/
@[expose] public def T3LoopMatchCall {rs : List Ty} {sz : UInt64} (res : Tup Val rs) (m' : Mem 64)
    (sz0 : Nat) (CallPre : String → List UInt64 → T3Mem sz → Prop)
    (CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop)
    (Cont : Nat → T3YieldState sz → Prop) (fuel : Nat) (fuel_u64 : UInt64)
    (out : T3LoopOut sz (T3YieldState sz)) : Prop :=
  match out with
  | .done resU memOut => resU = encTup res ∧ MemRefines memOut.mem m' ∧ memOut.mem.size = sz0
  | .trap => False
  | .yield s' =>
    ∃ fuel_rem, (if fuel_u64 == 0 then fuel_rem ≤ fuel else fuel_rem < fuel) ∧ Cont fuel_rem s'
  | .call fn args mem resume =>
    CallPre fn args mem ∧
    ∀ resU mem1, CallPost fn args mem resU mem1 →
      ∃ fuel_rem, (if fuel_u64 == 0 then fuel_rem ≤ fuel else fuel_rem < fuel) ∧
        Cont fuel_rem (resume resU mem1)

/-- Call-free specialization of `T3LoopMatchCall`. -/
public abbrev T3LoopMatch {rs : List Ty} {sz : UInt64} (res : Tup Val rs) (m' : Mem 64)
    (sz0 : Nat) (Cont : Nat → T3YieldState sz → Prop) (fuel : Nat) (fuel_u64 : UInt64)
    (out : T3LoopOut sz (T3YieldState sz)) : Prop :=
  T3LoopMatchCall res m' sz0 (fun _ _ _ => False) (fun _ _ _ _ _ => False) Cont fuel fuel_u64 out

public theorem t3PostCall_of_loopMatch {rs : List Ty} {sz : UInt64} {res : Tup Val rs}
    {m' : Mem 64} {sz0 : Nat} {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {Cont : Nat → T3YieldState sz → Prop} {fuel1 fuel : Nat} (hlt : fuel1 < fuel)
    {fuel_u64 : UInt64} {out : T3LoopOut sz (T3YieldState sz)}
    (h : T3LoopMatchCall res m' sz0 CallPre CallPost Cont fuel1 fuel_u64 out) :
    T3PostCall res m' sz0 CallPre CallPost Cont fuel out := by
  cases out with
  | done _ _ | trap => exact h
  | yield _ =>
    obtain ⟨fr, hfr, hc⟩ := h
    cases hb : (fuel_u64 == 0) <;> rw [hb] at hfr
    · exact ⟨fr, Nat.lt_trans hfr hlt, hc⟩
    · exact ⟨fr, Nat.lt_of_le_of_lt hfr hlt, hc⟩
  | call _ _ _ _ =>
    refine ⟨h.1, fun r m1 hp => ?_⟩
    obtain ⟨fr, hfr, hc⟩ := h.2 r m1 hp
    cases hb : (fuel_u64 == 0) <;> rw [hb] at hfr
    · exact ⟨fr, Nat.lt_trans hfr hlt, hc⟩
    · exact ⟨fr, Nat.lt_of_le_of_lt hfr hlt, hc⟩

public theorem t3Post_of_loopMatch {rs : List Ty} {sz : UInt64} {res : Tup Val rs} {m' : Mem 64}
    {sz0 : Nat} {Cont : Nat → T3YieldState sz → Prop} {fuel1 fuel : Nat} (hlt : fuel1 < fuel)
    {fuel_u64 : UInt64} {out : T3LoopOut sz (T3YieldState sz)}
    (h : T3LoopMatch res m' sz0 Cont fuel1 fuel_u64 out) : T3Post res m' sz0 Cont fuel out :=
  t3PostCall_of_loopMatch hlt h

public theorem t3LoopMatchCall_of_post {rs : List Ty} {sz : UInt64} {res : Tup Val rs}
    {m' : Mem 64} {sz0 : Nat} {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {Cont : Nat → T3YieldState sz → Prop} {fuel : Nat} {fuel_u64 : UInt64}
    (hnz : ¬ (fuel_u64 == 0) = true) {out : T3LoopOut sz (T3YieldState sz)}
    (h : T3PostCall res m' sz0 CallPre CallPost Cont fuel out) :
    T3LoopMatchCall res m' sz0 CallPre CallPost Cont fuel fuel_u64 out := by
  cases out with
  | done _ _ | trap => exact h
  | yield _ =>
    obtain ⟨fr, hfr, hc⟩ := h
    exact ⟨fr, by rw [Bool.eq_false_iff.mpr hnz]; exact hfr, hc⟩
  | call _ _ _ _ =>
    refine ⟨h.1, fun r m1 hp => ?_⟩
    obtain ⟨fr, hfr, hc⟩ := h.2 r m1 hp
    exact ⟨fr, by rw [Bool.eq_false_iff.mpr hnz]; exact hfr, hc⟩

public theorem t3LoopMatch_of_post {rs : List Ty} {sz : UInt64} {res : Tup Val rs} {m' : Mem 64}
    {sz0 : Nat} {Cont : Nat → T3YieldState sz → Prop} {fuel : Nat} {fuel_u64 : UInt64}
    (hnz : ¬ (fuel_u64 == 0) = true) {out : T3LoopOut sz (T3YieldState sz)}
    (h : T3Post res m' sz0 Cont fuel out) : T3LoopMatch res m' sz0 Cont fuel fuel_u64 out :=
  t3LoopMatchCall_of_post hnz h

public theorem t3LoopMatchCall_yield_beq {rs : List Ty} {sz : UInt64} {res : Tup Val rs}
    {m' : Mem 64} {sz0 : Nat} {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {Cont : Nat → T3YieldState sz → Prop} {fuel : Nat} {fu : UInt64}
    {s' : T3YieldState sz} (hfuel : (fu == 0) = true) (hc : Cont fuel s') :
    T3LoopMatchCall res m' sz0 CallPre CallPost Cont fuel fu (.yield s') :=
  ⟨fuel, by rw [hfuel]; exact Nat.le_refl fuel, hc⟩

public theorem t3LoopMatch_yield_beq {rs : List Ty} {sz : UInt64} {res : Tup Val rs} {m' : Mem 64}
    {sz0 : Nat} {Cont : Nat → T3YieldState sz → Prop} {fuel : Nat} {fu : UInt64}
    {s' : T3YieldState sz} (hfuel : (fu == 0) = true) (hc : Cont fuel s') :
    T3LoopMatch res m' sz0 Cont fuel fu (.yield s') :=
  t3LoopMatchCall_yield_beq hfuel hc

public theorem t3PostCall_of_loopMatch_nz {rs : List Ty} {sz : UInt64} {res : Tup Val rs}
    {m' : Mem 64} {sz0 : Nat} {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {Cont : Nat → T3YieldState sz → Prop} {fuel : Nat} {fuel_u64 : UInt64}
    (hnz : ¬ (fuel_u64 == 0) = true) {out : T3LoopOut sz (T3YieldState sz)}
    (h : T3LoopMatchCall res m' sz0 CallPre CallPost Cont fuel fuel_u64 out) :
    T3PostCall res m' sz0 CallPre CallPost Cont fuel out := by
  cases out with
  | done _ _ | trap => exact h
  | yield _ =>
    obtain ⟨fr, hfr, hc⟩ := h; rw [Bool.eq_false_iff.mpr hnz] at hfr; exact ⟨fr, hfr, hc⟩
  | call _ _ _ _ =>
    refine ⟨h.1, fun r m1 hp => ?_⟩
    obtain ⟨fr, hfr, hc⟩ := h.2 r m1 hp
    rw [Bool.eq_false_iff.mpr hnz] at hfr; exact ⟨fr, hfr, hc⟩

public theorem t3Post_of_loopMatch_nz {rs : List Ty} {sz : UInt64} {res : Tup Val rs} {m' : Mem 64}
    {sz0 : Nat} {Cont : Nat → T3YieldState sz → Prop} {fuel : Nat} {fuel_u64 : UInt64}
    (hnz : ¬ (fuel_u64 == 0) = true) {out : T3LoopOut sz (T3YieldState sz)}
    (h : T3LoopMatch res m' sz0 Cont fuel fuel_u64 out) : T3Post res m' sz0 Cont fuel out :=
  t3PostCall_of_loopMatch_nz hnz h

/-- Decode the top `d` level-ordered register slots into newest-first `us`. -/
@[expose] public def usOfRegs (regs : List UInt64) (d : Nat) : List UInt64 := (regs.take d).reverse

/-- Generic per-yield-state invariant connecting `T3YieldState` to `interpFlat`. -/
@[expose] public def T3Inv {rs : List Ty} (table : List (BlkSpec rs)) (M : Module) (sz : UInt64)
    (res : Tup Val rs) (m' : Mem 64) (sz0 : Nat) (fuel : Nat) (s : T3YieldState sz) : Prop :=
  ∃ spec vs ls m,
    table[s.blk.toNat]? = some spec ∧ spec.savedDepth + spec.argTys.length ≤ s.regs.length ∧
    EnvRefines vs (usOfRegs s.regs (spec.savedDepth + spec.argTys.length)) ∧
    FrameChainOk table spec.visIds vs ls ∧ MemRefines s.mem.mem m ∧
    s.mem.mem.size = sz0 ∧ interpFlat M fuel ls vs spec.body m = .ok res m'

public theorem usOfRegs_map_range_getD {regs : List UInt64} {N d : Nat}
    (hd : d ≤ N) (hn : d ≤ regs.length) :
    usOfRegs ((List.range N).map (fun i => regs.getD i 0)) d = usOfRegs regs d := by
  dsimp only [usOfRegs]; congr 1
  apply List.ext_getElem
  · simp [List.length_take, Nat.min_eq_left hd, Nat.min_eq_left hn]
  · intro i h1 _; simp only [List.length_take, List.length_map, List.length_range] at h1
    have hi : i < d := Nat.lt_of_lt_of_le h1 (Nat.min_le_left _ _)
    rw [List.getElem_take, List.getElem_take, List.getElem_map, List.getElem_range]
    dsimp only [List.getD]; rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi hn)]; rfl

private theorem all_mem_true {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {i : Nat} {x : α}, xs.all p = true → xs[i]? = some x → p x = true
  | [], _, _, _, h => by simp at h
  | y :: ys, 0, x, ha, h => by
    simp only [List.all_cons, Bool.and_eq_true, List.getElem?_cons_zero, Option.some.injEq] at ha h
    exact h ▸ ha.1
  | _ :: ys, i + 1, x, ha, h => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    exact all_mem_true p ys ha.2 (by simpa using h)

public theorem blkTable_depth_le {rs : List Ty} {table : List (BlkSpec rs)} {N : Nat}
    (hall : table.all (fun sp => decide (sp.savedDepth + sp.argTys.length ≤ N)) = true)
    {i : Nat} {spec : BlkSpec rs} (h : table[i]? = some spec) :
    spec.savedDepth + spec.argTys.length ≤ N := of_decide_eq_true (all_mem_true _ table hall h)

private theorem runSafeLoop_unfold {sz : UInt64}
    (go : UInt64 → T3YieldState sz → T3LoopOut sz (T3YieldState sz))
    (s : T3YieldState sz) (f : ∀ y, T3ChunkStep go y s → T3Safe go y) :
    (match hgo : go 0xFFFFFFFFFFFFFFFF s with
      | .done resU memOut => .ok resU memOut | .trap => .trap
      | .yield s' => runSafeLoop go s' ((Acc.intro s f : T3Safe go s).inv hgo)
      | .call _ _ _ _ => .trap) =
      runSafeLoop go s (Acc.intro s f) := by
  dsimp only [runSafeLoop]
  split
  · next res mem h1 =>
    split
    · next res' mem' h2 => rw [h1] at h2; cases h2; rfl
    · next h2 => rw [h1] at h2; cases h2
    · next _ h2 => rw [h1] at h2; cases h2
    · next _ _ _ _ h2 => rw [h1] at h2; cases h2
  · next h1 =>
    split
    · next _ _ h2 => rw [h1] at h2; cases h2
    · rfl
    · next _ h2 => rw [h1] at h2; cases h2
    · next _ _ _ _ h2 => rw [h1] at h2; try cases h2
  · next _ h1 =>
    split
    · next _ _ h2 => rw [h1] at h2; cases h2
    · next h2 => rw [h1] at h2; cases h2
    · next _ h2 => rw [h1] at h2; cases h2; rfl
    · next _ _ _ _ h2 => rw [h1] at h2; cases h2
  · next _ _ _ _ h1 =>
    split
    · next _ _ h2 => rw [h1] at h2; cases h2
    · next h2 => rw [h1] at h2; try cases h2
    · next _ h2 => rw [h1] at h2; cases h2
    · rfl

/-- Lift a `T3Post` step theorem for `go 0xFFFFFFFFFFFFFFFF` into `T3Safe` + `runSafeLoop`. -/
public theorem runSafeLoop_of_rel {rs : List Ty} {sz : UInt64} {res : Tup Val rs} {m' : Mem 64}
    {sz0 : Nat} (go : UInt64 → T3YieldState sz → T3LoopOut sz (T3YieldState sz))
    (Inv : Nat → T3YieldState sz → Prop)
    (hstep : ∀ fuel s, Inv fuel s → T3Post res m' sz0 Inv fuel (go 0xFFFFFFFFFFFFFFFF s)) :
    ∀ fuel s, Inv fuel s → ∃ hSafe : T3Safe go s, match runSafeLoop go s hSafe with
      | .ok resU memOut => resU = encTup res ∧ MemRefines memOut.mem m' ∧ memOut.mem.size = sz0
      | .trap => False := by
  intro fuel; induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro s hs; have hp := hstep fuel s hs
    cases hgo : go 0xFFFFFFFFFFFFFFFF s with
    | done resU memOut =>
      rw [hgo] at hp
      let f : ∀ y, T3ChunkStep go y s → T3Safe go y := fun _ hch => by
        dsimp only [T3ChunkStep] at hch; rw [hgo] at hch; cases hch
      refine ⟨Acc.intro s f, ?_⟩
      have hu := (runSafeLoop_unfold go s f).symm; split at hu
      · next _ _ h => rw [hgo] at h; cases h; rw [hu]; exact hp
      · next h => rw [hgo] at h; cases h
      · next _ h => rw [hgo] at h; cases h
      · next _ _ _ _ h => rw [hgo] at h; cases h
    | trap => rw [hgo] at hp; exact False.elim hp
    | call _ _ _ _ => rw [hgo] at hp; exact False.elim hp.1
    | yield s' =>
      rw [hgo] at hp; obtain ⟨fuel_rem, hlt, hs'⟩ := hp
      obtain ⟨hSafe', hrun'⟩ := ih fuel_rem hlt s' hs'
      let f : ∀ y, T3ChunkStep go y s → T3Safe go y := fun _ hch => by
        dsimp only [T3ChunkStep] at hch; rw [hgo] at hch; cases hch; exact hSafe'
      refine ⟨Acc.intro s f, ?_⟩
      have hu := (runSafeLoop_unfold go s f).symm; split at hu
      · next _ _ h => rw [hgo] at h; cases h
      · next h => rw [hgo] at h; cases h
      · next _ h => rw [hgo] at h; cases h; rw [hu]; exact hrun'
      · next _ _ _ _ h => rw [hgo] at h; cases h

/-- Fast-path wrapper theorem: runs `go 0xFFFFFFFFFFFFFFFF s₀` unboxed with cold `.yield`
fallback into `runSafeLoop`. -/
public theorem fastEntry_of_rel {rs : List Ty} {sz : UInt64} {res : Tup Val rs} {m' : Mem 64}
    {sz0 : Nat} (go : UInt64 → T3YieldState sz → T3LoopOut sz (T3YieldState sz))
    (Inv : Nat → T3YieldState sz → Prop)
    (hstep : ∀ fuel s, Inv fuel s → T3Post res m' sz0 Inv fuel (go 0xFFFFFFFFFFFFFFFF s))
    {fuel0 : Nat} {s0 : T3YieldState sz} (hs0 : Inv fuel0 s0) :
    ∃ hSafe : T3Safe go s0, match (match hgo : go 0xFFFFFFFFFFFFFFFF s0 with
        | .done resU memOut => .ok resU memOut | .trap => .trap
        | .yield s' => runSafeLoop go s' (hSafe.inv hgo)
        | .call _ _ _ _ => .trap : T3Out sz) with
      | .ok resU memOut => resU = encTup res ∧ MemRefines memOut.mem m' ∧ memOut.mem.size = sz0
      | .trap => False := by
  obtain ⟨hSafe, hrun⟩ := runSafeLoop_of_rel go Inv hstep fuel0 s0 hs0
  dsimp only [T3Safe] at hSafe
  cases hSafe with
  | intro _ ih =>
    refine ⟨Acc.intro s0 ih, ?_⟩
    have h1 : ∀ x : T3Out sz, x = runSafeLoop go s0 (Acc.intro s0 ih) → match x with
        | .ok resU memOut => resU = encTup res ∧ MemRefines memOut.mem m' ∧ memOut.mem.size = sz0
        | .trap => False := fun _ hx => hx ▸ hrun
    exact h1 _ (runSafeLoop_unfold go s0 ih)

private theorem runSafeCallLoop_eq_step {sz : UInt64}
    (step : UInt64 → T3YieldState sz → T3LoopOut sz (T3YieldState sz))
    (CallPre : String → List UInt64 → T3Mem sz → Prop)
    (CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop)
    (onCall : (fn : String) → (args : List UInt64) → (mem : T3Mem sz) →
      CallPre fn args mem → T3Out sz)
    (hCall : ∀ fn args mem (hp : CallPre fn args mem),
      match onCall fn args mem hp with
      | .ok resU mem1 => CallPost fn args mem resU mem1
      | .trap => False)
    (s : T3YieldState sz) (hSafe : T3CallSafe step CallPre CallPost s)
    (out : T3LoopOut sz (T3YieldState sz)) (hout : out = step 0xFFFFFFFFFFFFFFFF s) :
    runCallEntry step CallPre CallPost onCall hCall s out hout hSafe =
      runSafeCallLoop step CallPre CallPost onCall hCall s hSafe := by
  rcases hSafe with ⟨⟨_, ih⟩, hpre⟩
  change runCallEntry step CallPre CallPost onCall hCall s out hout ⟨Acc.intro s ih, hpre⟩ =
    runSafeCallLoopAcc step CallPre CallPost onCall hCall s (Acc.intro s ih) hpre
  dsimp only [runCallEntry, runSafeCallLoop, runSafeCallLoopAcc]
  split
  · next res mem _ h1 =>
    split
    · next res' mem' h2 => rw [← h1] at h2; cases h2; rfl
    · next h2 => rw [← h1] at h2; cases h2
    · next _ h2 => rw [← h1] at h2; cases h2
    · next _ _ _ _ h2 => rw [← h1] at h2; cases h2
  · next _ h1 =>
    split
    · next _ _ h2 => rw [← h1] at h2; cases h2
    · rfl
    · next _ h2 => rw [← h1] at h2; cases h2
    · next _ _ _ _ h2 => rw [← h1] at h2; try cases h2
  · next s' _ h1 =>
    split
    · next _ _ h2 => rw [← h1] at h2; cases h2
    · next h2 => rw [← h1] at h2; cases h2
    · next s'' h2 =>
      have heq : s' = s'' := by rw [← h1] at h2; cases h2; rfl
      subst heq; rfl
    · next _ _ _ _ h2 => rw [← h1] at h2; cases h2
  · next fn args mem resume _ h1 =>
    split
    · next resU1 mem1 h3 =>
      split
      · next _ _ h2 => rw [← h1] at h2; cases h2
      · next h2 => rw [← h1] at h2; cases h2
      · next _ h2 => rw [← h1] at h2; cases h2
      · next fn' args' mem' resume' h2 =>
        have hEq : fn = fn' ∧ args = args' ∧ mem = mem' ∧ resume = resume' := by
          rw [← h1] at h2; cases h2; exact ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
        split
        · next resU2 mem2 h4 => rw [h3] at h4; cases h4; rfl
        · next h4 => rw [h3] at h4; cases h4
    · next h3 =>
      split
      · next _ _ h2 => rw [← h1] at h2; cases h2
      · rfl
      · next _ h2 => rw [← h1] at h2; cases h2
      · next fn' args' mem' resume' h2 =>
        have hEq : fn = fn' ∧ args = args' ∧ mem = mem' ∧ resume = resume' := by
          rw [← h1] at h2; cases h2; exact ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
        split
        · next _ _ h4 => rw [h3] at h4; cases h4
        · rfl

/-- Lift a `T3PostCall` step theorem into `T3CallSafe` + `runSafeCallLoop`. -/
public theorem runSafeCallLoop_of_rel {rs : List Ty} {sz : UInt64} {res : Tup Val rs}
    {m' : Mem 64} {sz0 : Nat} (step : UInt64 → T3YieldState sz → T3LoopOut sz (T3YieldState sz))
    (CallPre : String → List UInt64 → T3Mem sz → Prop)
    (CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop)
    (onCall : (fn : String) → (args : List UInt64) → (mem : T3Mem sz) →
      CallPre fn args mem → T3Out sz)
    (hCall : ∀ fn args mem (hp : CallPre fn args mem), match onCall fn args mem hp with
      | .ok resU mem1 => CallPost fn args mem resU mem1 | .trap => False)
    (Inv : Nat → T3YieldState sz → Prop)
    (hstep : ∀ fuel s, Inv fuel s →
      T3PostCall res m' sz0 CallPre CallPost Inv fuel (step 0xFFFFFFFFFFFFFFFF s)) :
    ∀ fuel s, Inv fuel s → ∃ hSafe : T3CallSafe step CallPre CallPost s,
      match runSafeCallLoop step CallPre CallPost onCall hCall s hSafe with
      | .ok resU memOut => resU = encTup res ∧ MemRefines memOut.mem m' ∧ memOut.mem.size = sz0
      | .trap => False := by
  intro fuel; induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro s hs; have hp := hstep fuel s hs
    cases hgo : step 0xFFFFFFFFFFFFFFFF s with
    | done resU memOut =>
      rw [hgo] at hp
      have hSafe : T3CallSafe step CallPre CallPost s :=
        ⟨Acc.intro s fun y hy => by
          rcases hy with hy | ⟨_, _, _, _, _, _, hc, _⟩ <;>
            first | (rw [hgo] at hy; cases hy) | (rw [hgo] at hc; cases hc),
         fun t ht => by
          cases ht with
          | refl => intro _ _ _ _ hc; rw [hgo] at hc; cases hc
          | head hy _ => rcases hy with hy | ⟨_, _, _, _, _, _, hc, _⟩ <;>
              first | (rw [hgo] at hy; cases hy) | (rw [hgo] at hc; cases hc)⟩
      refine ⟨hSafe, ?_⟩
      rw [← runSafeCallLoop_eq_step step CallPre CallPost onCall hCall s hSafe _ hgo.symm]
      dsimp only [runCallEntry]; exact hp
    | trap => rw [hgo] at hp; exact False.elim hp
    | yield s' =>
      rw [hgo] at hp; obtain ⟨fuel_rem, hlt, hs'⟩ := hp
      obtain ⟨hSafe', hrun'⟩ := ih fuel_rem hlt s' hs'
      have hSafe : T3CallSafe step CallPre CallPost s :=
        ⟨Acc.intro s fun y hy => by
          rcases hy with hy | ⟨_, _, _, _, _, _, hc, _⟩ <;>
            first | (rw [hgo] at hy; cases hy; exact hSafe'.acc) | (rw [hgo] at hc; cases hc),
         fun t ht => by
          cases ht with
          | refl => intro _ _ _ _ hc; rw [hgo] at hc; cases hc
          | head hy ht' => rcases hy with hy | ⟨_, _, _, _, _, _, hc, _⟩ <;>
              first | (rw [hgo] at hy; cases hy; exact hSafe'.pre t ht') |
                (rw [hgo] at hc; cases hc)⟩
      refine ⟨hSafe, ?_⟩
      rw [← runSafeCallLoop_eq_step step CallPre CallPost onCall hCall s hSafe _ hgo.symm]
      dsimp only [runCallEntry]; exact hrun'
    | call fn args mem resume =>
      rw [hgo] at hp; obtain ⟨hPre, hCont⟩ := hp
      have hSafe : T3CallSafe step CallPre CallPost s := by
        refine ⟨Acc.intro s fun y hy => ?_, fun t ht => ?_⟩
        · rcases hy with hy | ⟨_, _, _, _, resU, mem1, hc, _, hpost, rfl⟩ <;>
            first | (rw [hgo] at hy; cases hy) |
              (rw [hgo] at hc; cases hc; obtain ⟨fr, hlt, hs'⟩ := hCont resU mem1 hpost
               exact (ih fr hlt (resume resU mem1) hs').1.acc)
        · cases ht with
          | refl => intro _ _ _ _ hc; rw [hgo] at hc; cases hc; exact hPre
          | head hy ht' =>
            rcases hy with hy | ⟨_, _, _, _, resU, mem1, hc, _, hpost, rfl⟩ <;>
              first | (rw [hgo] at hy; cases hy) |
                (rw [hgo] at hc; cases hc; obtain ⟨fr, hlt, hs'⟩ := hCont resU mem1 hpost
                 exact (ih fr hlt (resume resU mem1) hs').1.pre t ht')
      refine ⟨hSafe, ?_⟩
      rw [← runSafeCallLoop_eq_step step CallPre CallPost onCall hCall s hSafe _ hgo.symm]
      dsimp only [runCallEntry]
      have hc := hCall fn args mem (hSafe.pre s .refl fn args mem resume hgo)
      split
      · next resU memOut hres =>
        split at hres
        · next resU1 mem1 h1 =>
          rw [h1] at hc; obtain ⟨fr, hlt, hs'⟩ := hCont resU1 mem1 hc
          have ih2 := (ih fr hlt (resume resU1 mem1) hs').2; rw [hres] at ih2; exact ih2
        · cases hres
      · next hres =>
        split at hres
        · next resU1 mem1 h1 =>
          rw [h1] at hc; obtain ⟨fr, hlt, hs'⟩ := hCont resU1 mem1 hc
          have ih2 := (ih fr hlt (resume resU1 mem1) hs').2; rw [hres] at ih2; exact ih2
        · next h1 => rw [h1] at hc; exact False.elim hc

/-- Fast-path wrapper theorem for call-escaping Tier-3 entries using `runCallEntry`. -/
public theorem fastCallEntry_of_rel {rs : List Ty} {sz : UInt64} {res : Tup Val rs}
    {m' : Mem 64} {sz0 : Nat}
    (step : UInt64 → T3YieldState sz → T3LoopOut sz (T3YieldState sz))
    (CallPre : String → List UInt64 → T3Mem sz → Prop)
    (CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop)
    (onCall : (fn : String) → (args : List UInt64) → (mem : T3Mem sz) →
      CallPre fn args mem → T3Out sz)
    (hCall : ∀ fn args mem (hp : CallPre fn args mem),
      match onCall fn args mem hp with
      | .ok resU mem1 => CallPost fn args mem resU mem1
      | .trap => False)
    (Inv : Nat → T3YieldState sz → Prop)
    (hstep : ∀ fuel s, Inv fuel s →
      T3PostCall res m' sz0 CallPre CallPost Inv fuel (step 0xFFFFFFFFFFFFFFFF s))
    {fuel0 : Nat} {s0 : T3YieldState sz} (hs0 : Inv fuel0 s0)
    (out : T3LoopOut sz (T3YieldState sz)) (hout : out = step 0xFFFFFFFFFFFFFFFF s0) :
    ∃ hSafe : T3CallSafe step CallPre CallPost s0,
      match runCallEntry step CallPre CallPost onCall hCall s0 out hout hSafe with
      | .ok resU memOut => resU = encTup res ∧ MemRefines memOut.mem m' ∧ memOut.mem.size = sz0
      | .trap => False := by
  obtain ⟨hSafe, hrun⟩ :=
    runSafeCallLoop_of_rel step CallPre CallPost onCall hCall Inv hstep fuel0 s0 hs0
  refine ⟨hSafe, ?_⟩
  rw [runSafeCallLoop_eq_step]
  exact hrun

/-! ## 5. Per-`TFlat`-Node Step Lemmas -/

public theorem t3_step_ret {M : Module} {fuel : Nat} {rs : List Ty} {ls : List (GroupFrame rs)}
    {vs : List ((t : Ty) × Val t)} {us : List UInt64} {vs' : Tup (Arg K) rs} {m : Mem 64}
    {sz : UInt64} {mem : T3Mem sz} {res : Tup Val rs} {m' : Mem 64} {sz0 : Nat}
    {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {Cont : Nat → T3YieldState sz → Prop}
    (hEnv : EnvRefines vs us) (hMem : MemRefines mem.mem m) (hsz : mem.mem.size = sz0)
    (hInterp : interpFlat M fuel ls vs (.ret vs') m = .ok res m') :
    T3PostCall res m' sz0 CallPre CallPost Cont fuel (.done (evalArgsListU us vs') mem) := by
  cases fuel with
  | zero => dsimp only [interpFlat] at hInterp; cases hInterp
  | succ _ =>
    dsimp only [interpFlat] at hInterp
    cases he : evalArgs vs vs' with
    | none => rw [he] at hInterp; cases hInterp
    | some _ =>
      rw [he] at hInterp; cases hInterp; exact ⟨evalArgsListU_eq_encTup hEnv he, hMem, hsz⟩

public theorem t3_step_hlt {M : Module} {fuel : Nat} {rs : List Ty} {ls : List (GroupFrame rs)}
    {vs : List ((t : Ty) × Val t)} {m : Mem 64} {res : Tup Val rs} {m' : Mem 64} {P : Prop}
    (hInterp : interpFlat M fuel ls vs .hlt m = .ok res m') : P := by
  cases fuel <;> dsimp only [interpFlat] at hInterp <;> cases hInterp

public theorem t3_step_exit {M : Module} {fuel : Nat} {rs : List Ty} {ls : List (GroupFrame rs)}
    {vs : List ((t : Ty) × Val t)} {fnm : Sym} {as : List Ty} {args : Tup (Arg K) as}
    {m : Mem 64} {res : Tup Val rs} {m' : Mem 64} {P : Prop}
    (hInterp : interpFlat M fuel ls vs (.exit fnm args) m = .ok res m') : P := by
  cases fuel with
  | zero => dsimp only [interpFlat] at hInterp; cases hInterp
  | succ _ =>
    dsimp only [interpFlat] at hInterp; cases he : evalArgs vs args <;> simp [he] at hInterp

public theorem t3_step_jnz {M : Module} {fuel : Nat} {rs : List Ty} {ls : List (GroupFrame rs)}
    {vs : List ((t : Ty) × Val t)} {us : List UInt64} {c : Arg K .bool} {t e : TFlat rs}
    {m : Mem 64} {sz : UInt64} {res : Tup Val rs} {m' : Mem 64} {sz0 : Nat}
    {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {Cont : Nat → T3YieldState sz → Prop} {tOut eOut : T3LoopOut sz (T3YieldState sz)}
    (hEnv : EnvRefines vs us) (hInterp : interpFlat M fuel ls vs (.jnz c t e) m = .ok res m')
    (ht : ∀ f, f < fuel → interpFlat M f ls vs t m = .ok res m' →
      T3PostCall res m' sz0 CallPre CallPost Cont f tOut)
    (he : ∀ f, f < fuel → interpFlat M f ls vs e m = .ok res m' →
      T3PostCall res m' sz0 CallPre CallPost Cont f eOut) :
    T3PostCall res m' sz0 CallPre CallPost Cont fuel
      (if (evalArgU us c != 0) then tOut else eOut) := by
  cases fuel with
  | zero => dsimp only [interpFlat] at hInterp; cases hInterp
  | succ f =>
    dsimp only [interpFlat] at hInterp
    cases hca : evalArg vs c with
    | none => rw [hca] at hInterp; cases hInterp
    | some b =>
      have hcU := evalArgU_eq_enc hEnv hca; rw [hca] at hInterp
      cases b with
      | true =>
        have hnz : (evalArgU us c != 0) = true := by rw [hcU]; rfl
        simp only [hnz, ↓reduceIte]
        exact t3PostCall_mono (Nat.le_succ f) (ht f (Nat.lt_succ_self f) hInterp)
      | false =>
        have hz : (evalArgU us c != 0) = false := by rw [hcU]; rfl
        simp only [hz, Bool.false_eq_true, ↓reduceIte]
        exact t3PostCall_mono (Nat.le_succ f) (he f (Nat.lt_succ_self f) hInterp)

public theorem t3_step_group {M : Module} {fuel : Nat} {rs : List Ty}
    {table : List (BlkSpec rs)} {visIds grpIds : List Nat} {ls : List (GroupFrame rs)}
    {vs : List ((t : Ty) × Val t)} {sig : List (List Ty)} {bodies : TBlocks rs sig}
    {k : TFlat rs} {m : Mem 64} {sz : UInt64} {res : Tup Val rs} {m' : Mem 64} {sz0 : Nat}
    {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {Cont : Nat → T3YieldState sz → Prop} {kOut : T3LoopOut sz (T3YieldState sz)}
    (hChain : FrameChainOk table visIds vs ls)
    (hlen : grpIds.length = (pushTBlocks bodies []).length)
    (hentries : ∀ (idx : Nat) (hk : idx < grpIds.length),
      ∃ spec, table[grpIds[idx]]? = some spec ∧ spec.savedDepth = vs.length ∧
        spec.visIds = grpIds ++ visIds ∧
        (pushTBlocks bodies [])[idx]'(hlen ▸ hk) = ⟨spec.argTys, spec.body⟩)
    (hInterp : interpFlat M fuel ls vs (.group bodies k) m = .ok res m')
    (hk : ∀ f, f < fuel →
      FrameChainOk table (grpIds ++ visIds) vs (GroupFrame.ofTBlocks bodies vs :: ls) →
      interpFlat M f (GroupFrame.ofTBlocks bodies vs :: ls) vs k m = .ok res m' →
      T3PostCall res m' sz0 CallPre CallPost Cont f kOut) :
    T3PostCall res m' sz0 CallPre CallPost Cont fuel kOut := by
  cases fuel with
  | zero => dsimp only [interpFlat] at hInterp; cases hInterp
  | succ f =>
    dsimp only [interpFlat] at hInterp
    have hChain' : FrameChainOk table (grpIds ++ visIds) vs
        (GroupFrame.ofTBlocks bodies vs :: ls) := .cons hChain (isSuffixOf_refl vs) hlen hentries
    exact t3PostCall_mono (Nat.le_succ f) (hk f (Nat.lt_succ_self f) hChain' hInterp)

public theorem t3_step_jump {M : Module} {fuel : Nat} {rs : List Ty} {table : List (BlkSpec rs)}
    {visIds : List Nat} {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
    {us : List UInt64} {ts : List Ty} {j tgtId : Nat} {args : Tup (Arg K) ts} {m : Mem 64}
    {sz : UInt64} {res : Tup Val rs} {m' : Mem 64} {sz0 : Nat}
    {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {Cont : Nat → T3YieldState sz → Prop} {out : T3LoopOut sz (T3YieldState sz)} {spec : BlkSpec rs}
    (hEnv : EnvRefines vs us) (hChain : FrameChainOk table visIds vs ls)
    (hvis : visIds[j]? = some tgtId) (hspec : table[tgtId]? = some spec) (hts : spec.argTys = ts)
    (hInterp : interpFlat M fuel ls vs (.jump j args) m = .ok res m')
    (hk : ∀ (f : Nat) (_hlt : f < fuel) (vargs : Tup Val ts)
        (vs_tgt : List ((t : Ty) × Val t)) (ls_tgt : List (GroupFrame rs)),
      let vs_next := pushTup (hts ▸ vargs) vs_tgt
      let us_next := pushEncTup (evalArgsU us args) (us.drop (us.length - spec.savedDepth))
      EnvRefines vs_next us_next → FrameChainOk table spec.visIds vs_next ls_tgt →
      interpFlat M f ls_tgt vs_next spec.body m = .ok res m' →
      T3PostCall res m' sz0 CallPre CallPost Cont fuel out) :
    T3PostCall res m' sz0 CallPre CallPost Cont fuel out := by
  subst hts
  cases fuel with
  | zero => dsimp only [interpFlat] at hInterp; cases hInterp
  | succ f =>
    dsimp only [interpFlat] at hInterp
    cases he : evalArgs vs args with
    | none => rw [he] at hInterp; cases hInterp
    | some vargs =>
      rw [he] at hInterp; dsimp only at hInterp
      obtain ⟨vs_tgt, ls_tgt, hlu, hdep, hsuff, hChain_tgt⟩ :=
        frameChainOk_lookupLabel hChain hvis hspec
      rw [hlu] at hInterp; dsimp only at hInterp
      cases hdec : listTyDecEq spec.argTys spec.argTys with
      | isFalse hne => exact absurd rfl hne
      | isTrue _ =>
        rw [hdec] at hInterp; dsimp only at hInterp
        have h1 := envRefines_pushTup vargs (envRefines_drop_suffix hEnv hsuff hdep)
        rw [← evalArgsU_eq_encWordTup hEnv he] at h1
        exact hk f (Nat.lt_succ_self f) vargs vs_tgt ls_tgt h1
          (frameChainOk_pushTup_vs vargs hChain_tgt) hInterp

/-! ## 6. Memory Load & Store Step Lemmas -/

private theorem enc_i64_eq_ofBitVec (a : BitVec 64) : enc i64 a = UInt64.ofBitVec a := by
  apply UInt64.toNat.inj; change (UInt64.ofNat a.toNat).toNat = a.toNat
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt a.isLt]

public theorem t3_step_load_bool {M : Module} {fuel : Nat} {rs : List Ty}
    {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)} {us : List UInt64}
    {a : Arg K i64} {k : TFlat rs} {m : Mem 64} {sz : UInt64} {mem : T3Mem sz}
    {res : Tup Val rs} {m' : Mem 64} {sz0 : Nat}
    {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {Cont : Nat → T3YieldState sz → Prop}
    {kOut : (v : UInt64) → T3LoopOut sz (T3YieldState sz)}
    (hEnv : EnvRefines vs us) (hMem : MemRefines mem.mem m)
    (hInterp : interpFlat M fuel ls vs (.load .bool a k) m = .ok res m')
    (hk : ∀ (x : UInt64) (b : Bool) (f : Nat) (_hlt : f < fuel),
      x = enc .bool b → x ≤ 1 → interpFlat M f ls (⟨.bool, b⟩ :: vs) k m = .ok res m' →
      T3PostCall res m' sz0 CallPre CallPost Cont f (kOut x)) :
    T3PostCall res m' sz0 CallPre CallPost Cont fuel (if hbd : evalArgU us a < lim1 sz then
      let v := t3Ld1 mem (evalArgU us a) hbd; if v ≤ 1 then kOut v else .trap else .trap) := by
  cases fuel with
  | zero => dsimp only [interpFlat] at hInterp; cases hInterp
  | succ f =>
    dsimp only [interpFlat] at hInterp
    cases ha : evalArg vs a with
    | none => rw [ha] at hInterp; cases hInterp
    | some a_val =>
      cases hl : loadVal m .bool a_val with
      | none => simp [ha, hl] at hInterp
      | some b =>
        simp only [ha, hl] at hInterp
        have haU : evalArgU us a = UInt64.ofBitVec a_val :=
          (evalArgU_eq_enc hEnv ha).trans (enc_i64_eq_ofBitVec a_val)
        obtain ⟨hfit_mem, htoUSize⟩ := memRefines_loadVal_bounds hMem mem.hfit (by decide) hl
        have hbd : evalArgU us a < lim1 sz := by
          apply lt_lim1_of_lt; rw [haU, ← mem.hsz]; exact hfit_mem
        have hb_ld : t3Ld1 mem (evalArgU us a) hbd = enc .bool b := by
          dsimp only [t3Ld1]; have hld := ldBool_of_loadVal hMem mem.hfit hl (htoUSize ▸ hfit_mem)
          have harg_us : (evalArgU us a).toUSize = (UInt64.ofBitVec a_val).toUSize := by rw [haU]
          have hld' : ld1 mem.mem (evalArgU us a).toUSize
              (by rw [harg_us, htoUSize]; exact hfit_mem) = if b then 1 else 0 := by
            simpa [harg_us] using hld
          exact hld'
        have hle : t3Ld1 mem (evalArgU us a) hbd ≤ 1 := by rw [hb_ld]; cases b <;> decide
        simp only [hbd, ↓reduceDIte, hle, ↓reduceIte]
        exact t3PostCall_mono (Nat.le_succ f)
          (hk _ b f (Nat.lt_succ_self f) hb_ld hle hInterp)

public theorem t3_step_load_bits {M : Module} {fuel : Nat} {rs : List Ty}
    {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)} {us : List UInt64}
    {n : Nat} {a : Arg K i64} {k : TFlat rs} {m : Mem 64} {sz : UInt64} {mem : T3Mem sz}
    {res : Tup Val rs} {m' : Mem 64} {sz0 : Nat}
    {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {Cont : Nat → T3YieldState sz → Prop}
    {bytes : Nat} (lim : UInt64 → UInt64)
    (ldFn : (mem : T3Mem sz) → (addr : UInt64) → addr < lim sz → UInt64)
    (hlim : ∀ addr : UInt64, addr.toNat + bytes ≤ sz.toNat → addr < lim sz)
    (hld : ∀ (a_val : BitVec 64) (v : BitVec n) (hbd : UInt64.ofBitVec a_val < lim sz),
      loadVal m (.bits n) a_val = some v →
      (ldFn mem (UInt64.ofBitVec a_val) hbd &&& mask64 n) = enc (.bits n) v)
    (hbytes1 : 1 ≤ bytes) (htb : (Ty.bits n).bytes = bytes)
    {kOut : (v : UInt64) → T3LoopOut sz (T3YieldState sz)}
    (hEnv : EnvRefines vs us) (hMem : MemRefines mem.mem m)
    (hInterp : interpFlat M fuel ls vs (.load (.bits n) a k) m = .ok res m')
    (hk : ∀ (x : UInt64) (v : BitVec n) (f : Nat) (_hlt : f < fuel),
      x = enc (.bits n) v → interpFlat M f ls (⟨.bits n, v⟩ :: vs) k m = .ok res m' →
      T3PostCall res m' sz0 CallPre CallPost Cont f (kOut x)) :
    T3PostCall res m' sz0 CallPre CallPost Cont fuel (if hbd : evalArgU us a < lim sz then
      let w := ldFn mem (evalArgU us a) hbd &&& mask64 n; kOut w else .trap) := by
  cases fuel with
  | zero => dsimp only [interpFlat] at hInterp; cases hInterp
  | succ f =>
    dsimp only [interpFlat] at hInterp
    cases ha : evalArg vs a with
    | none => rw [ha] at hInterp; cases hInterp
    | some a_val =>
      cases hl : loadVal m (.bits n) a_val with
      | none => simp [ha, hl] at hInterp
      | some v =>
        simp only [ha, hl] at hInterp
        have haU : evalArgU us a = UInt64.ofBitVec a_val :=
          (evalArgU_eq_enc hEnv ha).trans (enc_i64_eq_ofBitVec a_val)
        obtain ⟨hfit_mem, _⟩ := memRefines_loadVal_bounds hMem mem.hfit (htb ▸ hbytes1) hl
        have hbd : evalArgU us a < lim sz := by
          apply hlim; rw [haU, ← mem.hsz]; exact htb ▸ hfit_mem
        have hbd0 : UInt64.ofBitVec a_val < lim sz := haU ▸ hbd
        have hweq : ldFn mem (evalArgU us a) hbd &&& mask64 n = enc (.bits n) v := by
          have h1 := hld a_val v hbd0 hl
          have hc : ldFn mem (evalArgU us a) hbd = ldFn mem (UInt64.ofBitVec a_val) hbd0 := by
            congr 1
          rw [hc]; exact h1
        simp only [hbd, ↓reduceDIte]
        exact t3PostCall_mono (Nat.le_succ f) (hk _ v f (Nat.lt_succ_self f) hweq hInterp)

private theorem t3Ld_mask_aux {sz : UInt64} {mem : T3Mem sz} {m : Mem 64}
    (hMem : MemRefines mem.mem m) {n bytes : Nat} (hn : n ≤ 64)
    (htb : (Ty.bits n).bytes = bytes) (hb1 : 1 ≤ bytes) (a_val : BitVec 64) (v : BitVec n)
    (hl : loadVal m (.bits n) a_val = some v) (ldVal : UInt64)
    (hspec : (UInt64.ofBitVec a_val).toUSize.toNat = a_val.toNat →
      a_val.toNat + bytes ≤ mem.mem.size → ldVal.toNat % 2 ^ n = v.toNat) :
    (ldVal &&& mask64 n) = enc (.bits n) v := by
  obtain ⟨hfit_mem, htoU⟩ := memRefines_loadVal_bounds hMem mem.hfit (htb ▸ hb1) hl
  apply UInt64.toNat.inj; rw [and_mask64_toNat hn, enc_bits_toNat hn, hspec htoU (htb ▸ hfit_mem)]

public theorem t3Ld1_mask_eq {sz : UInt64} {mem : T3Mem sz} {m : Mem 64}
    (hMem : MemRefines mem.mem m) {n : Nat} (hn : n ≤ 64) (htb : (Ty.bits n).bytes = 1)
    (a : BitVec 64) (v : BitVec n) (hbd : UInt64.ofBitVec a < lim1 sz)
    (hl : loadVal m (.bits n) a = some v) :
    (t3Ld1 mem (UInt64.ofBitVec a) hbd &&& mask64 n) = enc (.bits n) v :=
  t3Ld_mask_aux hMem hn htb (Nat.le_refl 1) a v hl _ fun htoU h =>
    (ldK_of_loadVal_bits hMem mem.hfit hl).1 htb (htoU ▸ h)
public theorem t3Ld2_mask_eq {sz : UInt64} {mem : T3Mem sz} {m : Mem 64}
    (hMem : MemRefines mem.mem m) {n : Nat} (hn : n ≤ 64) (htb : (Ty.bits n).bytes = 2)
    (a : BitVec 64) (v : BitVec n) (hbd : UInt64.ofBitVec a < lim2 sz)
    (hl : loadVal m (.bits n) a = some v) :
    (t3Ld2 mem (UInt64.ofBitVec a) hbd &&& mask64 n) = enc (.bits n) v :=
  t3Ld_mask_aux hMem hn htb (by decide) a v hl _ fun htoU h =>
    (ldK_of_loadVal_bits hMem mem.hfit hl).2.1 htb (htoU ▸ h)
public theorem t3Ld4_mask_eq {sz : UInt64} {mem : T3Mem sz} {m : Mem 64}
    (hMem : MemRefines mem.mem m) {n : Nat} (hn : n ≤ 64) (htb : (Ty.bits n).bytes = 4)
    (a : BitVec 64) (v : BitVec n) (hbd : UInt64.ofBitVec a < lim4 sz)
    (hl : loadVal m (.bits n) a = some v) :
    (t3Ld4 mem (UInt64.ofBitVec a) hbd &&& mask64 n) = enc (.bits n) v :=
  t3Ld_mask_aux hMem hn htb (by decide) a v hl _ fun htoU h =>
    (ldK_of_loadVal_bits hMem mem.hfit hl).2.2.1 htb (htoU ▸ h)
public theorem t3Ld8_mask_eq {sz : UInt64} {mem : T3Mem sz} {m : Mem 64}
    (hMem : MemRefines mem.mem m) {n : Nat} (hn : n ≤ 64) (htb : (Ty.bits n).bytes = 8)
    (a : BitVec 64) (v : BitVec n) (hbd : UInt64.ofBitVec a < lim8 sz)
    (hl : loadVal m (.bits n) a = some v) :
    (t3Ld8 mem (UInt64.ofBitVec a) hbd &&& mask64 n) = enc (.bits n) v :=
  t3Ld_mask_aux hMem hn htb (by decide) a v hl _ fun htoU h =>
    (ldK_of_loadVal_bits hMem mem.hfit hl).2.2.2 htb (htoU ▸ h)

private theorem enc_eq_ofNat_toBits {t : Ty} (ht : t.wordSupported = true) (v : Val t) :
    UInt64.ofNat (toBits t v).toNat = enc t v := by
  cases t with
  | bool => cases v <;> rfl | bits _ => rfl | float _ => cases ht | pair _ _ => cases ht

public theorem t3_step_store {M : Module} {fuel : Nat} {rs : List Ty} {ls : List (GroupFrame rs)}
    {vs : List ((t : Ty) × Val t)} {us : List UInt64} {t : Ty} {v : Arg K t} {a : Arg K i64}
    {k : TFlat rs} {m : Mem 64} {sz : UInt64} {mem : T3Mem sz} {res : Tup Val rs} {m' : Mem 64}
    {sz0 : Nat}
    {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {Cont : Nat → T3YieldState sz → Prop} {bytes : Nat} (lim : UInt64 → UInt64)
    (stFn : (mem : T3Mem sz) → (addr val : UInt64) → addr < lim sz → T3Mem sz)
    (hlim : ∀ addr : UInt64, addr.toNat + bytes ≤ sz.toNat → addr < lim sz)
    (hst : ∀ (m0 : Mem 64) (mem0 : T3Mem sz) (a_val : BitVec 64) (v_val : Val t)
        (hbd : UInt64.ofBitVec a_val < lim sz), MemRefines mem0.mem m0 → storeOk m0 t a_val →
      (stFn mem0 (UInt64.ofBitVec a_val) (enc t v_val) hbd).mem.size = mem0.mem.size ∧
      MemRefines (stFn mem0 (UInt64.ofBitVec a_val) (enc t v_val) hbd).mem
        (storeMem m0 t a_val v_val))
    (hbytes1 : 1 ≤ bytes) (htb : t.bytes = bytes) {kOut : T3Mem sz → T3LoopOut sz (T3YieldState sz)}
    (hEnv : EnvRefines vs us) (hMem : MemRefines mem.mem m) (hsz : mem.mem.size = sz0)
    (hInterp : interpFlat M fuel ls vs (.store v a k) m = .ok res m')
    (hk : ∀ (mem1 : T3Mem sz) (v_val : Val t) (a_val : BitVec 64) (f : Nat) (_hlt : f < fuel),
      MemRefines mem1.mem (storeMem m t a_val v_val) → mem1.mem.size = sz0 →
      interpFlat M f ls vs k (storeMem m t a_val v_val) = .ok res m' →
      T3PostCall res m' sz0 CallPre CallPost Cont f (kOut mem1)) :
    T3PostCall res m' sz0 CallPre CallPost Cont fuel (if hbd : evalArgU us a < lim sz then
      let mem1 := stFn mem (evalArgU us a) (evalArgU us v) hbd; kOut mem1 else .trap) := by
  cases fuel with
  | zero => dsimp only [interpFlat] at hInterp; cases hInterp
  | succ f =>
    dsimp only [interpFlat] at hInterp
    cases hv : evalArg vs v with
    | none => rw [hv] at hInterp; cases hInterp
    | some v_val =>
      cases ha : evalArg vs a with
      | none => simp [hv, ha] at hInterp
      | some a_val =>
        cases hl : m.loadInt a_val t.bytes with
        | none => simp [hv, ha, hl] at hInterp
        | some i_old =>
          simp only [hv, ha, hl] at hInterp
          have hok : storeOk m t a_val := ⟨i_old, hl⟩
          have haU : evalArgU us a = UInt64.ofBitVec a_val :=
            (evalArgU_eq_enc hEnv ha).trans (enc_i64_eq_ofBitVec a_val)
          obtain ⟨hfit_mem, _⟩ := memRefines_storeMem_bounds hMem mem.hfit (htb ▸ hbytes1) hok
          have hbd : evalArgU us a < lim sz := by
            apply hlim; rw [haU, ← mem.hsz]; exact htb ▸ hfit_mem
          have hbd0 : UInt64.ofBitVec a_val < lim sz := haU ▸ hbd
          obtain ⟨hsz1, hMem1⟩ := hst m mem a_val v_val hbd0 hMem hok
          have hcongr : stFn mem (evalArgU us a) (evalArgU us v) hbd =
              stFn mem (UInt64.ofBitVec a_val) (enc t v_val) hbd0 := by
            have hvU : evalArgU us v = enc t v_val := evalArgU_eq_enc hEnv hv; congr 1
          simp only [hbd, ↓reduceDIte]; rw [← hcongr] at hsz1 hMem1
          exact t3PostCall_mono (Nat.le_succ f)
            (hk _ v_val a_val f (Nat.lt_succ_self f) hMem1 (hsz1.trans hsz) hInterp)

private theorem t3St_refines_aux {t : Ty} (ht : t.wordSupported = true) {bytes : Nat}
    (htb : t.bytes = bytes) (hb1 : 1 ≤ bytes) (m0 : Mem 64) {sz : UInt64} (mem0 : T3Mem sz)
    (a_val : BitVec 64) (v_val : Val t) (hMem : MemRefines mem0.mem m0) (hok : storeOk m0 t a_val)
    {outMem : ByteArray}
    (hst : (UInt64.ofBitVec a_val).toUSize.toNat = a_val.toNat →
      a_val.toNat + bytes ≤ mem0.mem.size → UInt64.ofNat (toBits t v_val).toNat = enc t v_val →
      outMem.size = mem0.mem.size ∧ MemRefines outMem (storeMem m0 t a_val v_val)) :
    outMem.size = mem0.mem.size ∧ MemRefines outMem (storeMem m0 t a_val v_val) := by
  obtain ⟨hfit_mem, htoU⟩ := memRefines_storeMem_bounds hMem mem0.hfit (htb ▸ hb1) hok
  exact hst htoU (htb ▸ hfit_mem) (enc_eq_ofNat_toBits ht v_val)

public theorem t3St1_refines {sz : UInt64} {t : Ty} (ht : t.wordSupported = true)
    (htb : t.bytes = 1) (htsz : t.size ≤ 64) (m0 : Mem 64) (mem0 : T3Mem sz) (a : BitVec 64)
    (v : Val t) (hbd : UInt64.ofBitVec a < lim1 sz) (hMem : MemRefines mem0.mem m0)
    (hok : storeOk m0 t a) : (t3St1 mem0 (UInt64.ofBitVec a) (enc t v) hbd).mem.size =
      mem0.mem.size ∧ MemRefines (t3St1 mem0 (UInt64.ofBitVec a) (enc t v) hbd).mem
      (storeMem m0 t a v) :=
  t3St_refines_aux ht htb (Nat.le_refl 1) m0 mem0 a v hMem hok fun htoU h henc => by
    have h1 := st1_of_storeMem (v := v) hMem mem0.hfit htb htsz hok (htoU ▸ h)
    dsimp only [t3St1]; rw [henc] at h1; exact h1
public theorem t3St2_refines {sz : UInt64} {t : Ty} (ht : t.wordSupported = true)
    (htb : t.bytes = 2) (htsz : t.size ≤ 64) (m0 : Mem 64) (mem0 : T3Mem sz) (a : BitVec 64)
    (v : Val t) (hbd : UInt64.ofBitVec a < lim2 sz) (hMem : MemRefines mem0.mem m0)
    (hok : storeOk m0 t a) : (t3St2 mem0 (UInt64.ofBitVec a) (enc t v) hbd).mem.size =
      mem0.mem.size ∧ MemRefines (t3St2 mem0 (UInt64.ofBitVec a) (enc t v) hbd).mem
      (storeMem m0 t a v) :=
  t3St_refines_aux ht htb (by decide) m0 mem0 a v hMem hok fun htoU h henc => by
    have h2 := st2_of_storeMem (v := v) hMem mem0.hfit htb htsz hok (htoU ▸ h)
    have hm := t3_lt_lim2_mask40 mem0 (UInt64.ofBitVec a) hbd
    dsimp only [t3St2]; simp only [hm, henc] at h2 ⊢; exact h2
public theorem t3St4_refines {sz : UInt64} {t : Ty} (ht : t.wordSupported = true)
    (htb : t.bytes = 4) (htsz : t.size ≤ 64) (m0 : Mem 64) (mem0 : T3Mem sz) (a : BitVec 64)
    (v : Val t) (hbd : UInt64.ofBitVec a < lim4 sz) (hMem : MemRefines mem0.mem m0)
    (hok : storeOk m0 t a) : (t3St4 mem0 (UInt64.ofBitVec a) (enc t v) hbd).mem.size =
      mem0.mem.size ∧ MemRefines (t3St4 mem0 (UInt64.ofBitVec a) (enc t v) hbd).mem
      (storeMem m0 t a v) :=
  t3St_refines_aux ht htb (by decide) m0 mem0 a v hMem hok fun htoU h henc => by
    have h4 := st4_of_storeMem (v := v) hMem mem0.hfit htb htsz hok (htoU ▸ h)
    have hm := t3_lt_lim4_mask40 mem0 (UInt64.ofBitVec a) hbd
    dsimp only [t3St4]; simp only [hm, henc] at h4 ⊢; exact h4
public theorem t3St8_refines {sz : UInt64} {t : Ty} (ht : t.wordSupported = true)
    (htb : t.bytes = 8) (htsz : t.size ≤ 64) (m0 : Mem 64) (mem0 : T3Mem sz) (a : BitVec 64)
    (v : Val t) (hbd : UInt64.ofBitVec a < lim8 sz) (hMem : MemRefines mem0.mem m0)
    (hok : storeOk m0 t a) : (t3St8 mem0 (UInt64.ofBitVec a) (enc t v) hbd).mem.size =
      mem0.mem.size ∧ MemRefines (t3St8 mem0 (UInt64.ofBitVec a) (enc t v) hbd).mem
      (storeMem m0 t a v) :=
  t3St_refines_aux ht htb (by decide) m0 mem0 a v hMem hok fun htoU h henc => by
    have h8 := st8_of_storeMem (v := v) hMem mem0.hfit htb htsz hok (htoU ▸ h)
    have hm := t3_lt_lim8_mask40 mem0 (UInt64.ofBitVec a) hbd
    dsimp only [t3St8]; simp only [hm, henc] at h8 ⊢; exact h8

/-! ## 7. `OpCode` Step Lemmas (`opSim`-backed) -/

public theorem t3_step_let_guarded {M : Module} {fuel : Nat} {rs : List Ty}
    {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)} {us : List UInt64}
    {ts : List Ty} {op : Op K ts} {k : TFlat rs} {m : Mem 64} {sz : UInt64}
    {res : Tup Val rs} {m' : Mem 64} {sz0 : Nat}
    {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {Cont : Nat → T3YieldState sz → Prop} {cond : Bool} (resU : Tup (fun _ : Ty => UInt64) ts)
    {kOut : T3LoopOut sz (T3YieldState sz)} (hsupp : op.code.wordSupported = true)
    (heval : evalWord op.code (evalArgsU us op.args) = if cond then some resU else none)
    (hEnv : EnvRefines vs us) (hInterp : interpFlat M fuel ls vs (.let_ op k) m = .ok res m')
    (hk : ∀ (r : Tup Val ts) (f : Nat) (_hlt : f < fuel),
      EnvRefines (pushTup r vs) (pushEncTup resU us) →
      interpFlat M f ls (pushTup r vs) k m = .ok res m' →
      T3PostCall res m' sz0 CallPre CallPost Cont f kOut) :
    T3PostCall res m' sz0 CallPre CallPost Cont fuel (if cond then kOut else .trap) := by
  cases fuel with
  | zero => dsimp only [interpFlat] at hInterp; cases hInterp
  | succ f =>
    dsimp only [interpFlat, evalOp, Option.bind_eq_bind] at hInterp
    cases ha : evalArgs vs op.args with
    | none => rw [ha] at hInterp; cases hInterp
    | some vargs =>
      cases hr : op.code.eval? vargs with
      | none => simp [ha, hr] at hInterp
      | some r =>
        simp only [ha, hr, Option.bind_some] at hInterp
        have hsim := opSim op.code hsupp vargs r hr
        rw [← evalArgsU_eq_encWordTup hEnv ha, heval] at hsim
        cases hcond : cond with
        | false => simp [hcond] at hsim
        | true =>
          simp only [hcond, ↓reduceIte, Option.some.injEq] at hsim
          have hEnv' := envRefines_pushTup r hEnv; rw [← hsim] at hEnv'
          exact t3PostCall_mono (Nat.le_succ f) (hk r f (Nat.lt_succ_self f) hEnv' hInterp)

public theorem t3_step_let_total {M : Module} {fuel : Nat} {rs : List Ty}
    {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)} {us : List UInt64}
    {ts : List Ty} {op : Op K ts} {k : TFlat rs} {m : Mem 64} {sz : UInt64} {res : Tup Val rs}
    {m' : Mem 64} {sz0 : Nat} {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {Cont : Nat → T3YieldState sz → Prop} (resU : Tup (fun _ : Ty => UInt64) ts)
    {kOut : T3LoopOut sz (T3YieldState sz)} (hsupp : op.code.wordSupported = true)
    (heval : evalWord op.code (evalArgsU us op.args) = some resU) (hEnv : EnvRefines vs us)
    (hInterp : interpFlat M fuel ls vs (.let_ op k) m = .ok res m')
    (hk : ∀ (r : Tup Val ts) (f : Nat) (_hlt : f < fuel),
      EnvRefines (pushTup r vs) (pushEncTup resU us) →
      interpFlat M f ls (pushTup r vs) k m = .ok res m' →
      T3PostCall res m' sz0 CallPre CallPost Cont f kOut) :
    T3PostCall res m' sz0 CallPre CallPost Cont fuel kOut :=
  t3_step_let_guarded (cond := true) resU hsupp heval hEnv hInterp hk

public theorem t3_step_let1_guarded {M : Module} {fuel : Nat} {rs : List Ty}
    {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)} {us : List UInt64} {t0 : Ty}
    {op : Op K [t0]} {k : TFlat rs} {m : Mem 64} {sz : UInt64} {res : Tup Val rs} {m' : Mem 64}
    {sz0 : Nat} {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {Cont : Nat → T3YieldState sz → Prop} {cond : Bool} (resU : UInt64)
    {kOut : UInt64 → T3LoopOut sz (T3YieldState sz)} (hsupp : op.code.wordSupported = true)
    (heval : evalWord op.code (evalArgsU us op.args) = if cond then some (resU, ()) else none)
    (hEnv : EnvRefines vs us) (hInterp : interpFlat M fuel ls vs (.let_ op k) m = .ok res m')
    (hk : ∀ (x : UInt64) (r : Tup Val [t0]) (f : Nat) (_hlt : f < fuel),
      EnvRefines (pushTup r vs) (x :: us) →
      interpFlat M f ls (pushTup r vs) k m = .ok res m' →
      T3PostCall res m' sz0 CallPre CallPost Cont f (kOut x)) :
    T3PostCall res m' sz0 CallPre CallPost Cont fuel
      (if cond then (let x := resU; kOut x) else .trap) :=
  t3_step_let_guarded (resU, ()) hsupp heval hEnv hInterp fun r f hlt hE hI => by
    dsimp only [pushEncTup] at hE; exact hk resU r f hlt hE hI

public theorem t3_step_let1_total {M : Module} {fuel : Nat} {rs : List Ty}
    {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)} {us : List UInt64} {t0 : Ty}
    {op : Op K [t0]} {k : TFlat rs} {m : Mem 64} {sz : UInt64} {res : Tup Val rs} {m' : Mem 64}
    {sz0 : Nat} {CallPre : String → List UInt64 → T3Mem sz → Prop}
    {CallPost : String → List UInt64 → T3Mem sz → List UInt64 → T3Mem sz → Prop}
    {Cont : Nat → T3YieldState sz → Prop} (resU : UInt64)
    {kOut : UInt64 → T3LoopOut sz (T3YieldState sz)} (hsupp : op.code.wordSupported = true)
    (heval : evalWord op.code (evalArgsU us op.args) = some (resU, ()))
    (hEnv : EnvRefines vs us) (hInterp : interpFlat M fuel ls vs (.let_ op k) m = .ok res m')
    (hk : ∀ (x : UInt64) (r : Tup Val [t0]) (f : Nat) (_hlt : f < fuel),
      EnvRefines (pushTup r vs) (x :: us) →
      interpFlat M f ls (pushTup r vs) k m = .ok res m' →
      T3PostCall res m' sz0 CallPre CallPost Cont f (kOut x)) :
    T3PostCall res m' sz0 CallPre CallPost Cont fuel (let x := resU; kOut x) :=
  t3_step_let1_guarded (cond := true) resU hsupp heval hEnv hInterp hk

/-! ## 8. Clean `evalWord` Reduction Helpers for Every Supported `OpCode` -/

public theorem evalWord_copy (t : Ty) (ht : t.wordSupported = true) (a : UInt64) :
    evalWord (.copy t) (a, ()) = some (a, ()) := by
  dsimp only [evalWord]; simp only [ht, ↓reduceIte]
public theorem evalWord_add (t : Ty) (ht : t.wordSupported = true) (a b : UInt64) :
    evalWord (.add t) (a, b, ()) = some ((a + b) &&& mask64 t.wordWidth, ()) := by
  dsimp only [evalWord]; simp only [ht, ↓reduceIte]
public theorem evalWord_sub (t : Ty) (ht : t.wordSupported = true) (a b : UInt64) :
    evalWord (.sub t) (a, b, ()) = some ((a - b) &&& mask64 t.wordWidth, ()) := by
  dsimp only [evalWord]; simp only [ht, ↓reduceIte]
public theorem evalWord_mul (t : Ty) (ht : t.wordSupported = true) (a b : UInt64) :
    evalWord (.mul t) (a, b, ()) = some ((a * b) &&& mask64 t.wordWidth, ()) := by
  dsimp only [evalWord]; simp only [ht, ↓reduceIte]
public theorem evalWord_neg (t : Ty) (ht : t.wordSupported = true) (a : UInt64) :
    evalWord (.neg t) (a, ()) = some ((0 - a) &&& mask64 t.wordWidth, ()) := by
  dsimp only [evalWord]; simp only [ht, ↓reduceIte]
public theorem evalWord_and (t : Ty) (ht : t.wordSupported = true) (a b : UInt64) :
    evalWord (.and t) (a, b, ()) = some (a &&& b, ()) := by
  dsimp only [evalWord]; simp only [ht, ↓reduceIte]
public theorem evalWord_or (t : Ty) (ht : t.wordSupported = true) (a b : UInt64) :
    evalWord (.or t) (a, b, ()) = some (a ||| b, ()) := by
  dsimp only [evalWord]; simp only [ht, ↓reduceIte]
public theorem evalWord_xor (t : Ty) (ht : t.wordSupported = true) (a b : UInt64) :
    evalWord (.xor t) (a, b, ()) = some (a ^^^ b, ()) := by
  dsimp only [evalWord]; simp only [ht, ↓reduceIte]
public theorem evalWord_not (t : Ty) (ht : t.wordSupported = true) (a : UInt64) :
    evalWord (.not t) (a, ()) = some ((~~~a) &&& mask64 t.wordWidth, ()) := by
  dsimp only [evalWord]; simp only [ht, ↓reduceIte]
public theorem evalWord_shl (t : Ty) (ht : t.wordSupported = true) (a b : UInt64) :
    evalWord (.shl t) (a, b, ()) = some (shlWord t.wordWidth a b, ()) := by
  dsimp only [evalWord]; simp only [ht, ↓reduceIte]
public theorem evalWord_lshr (t : Ty) (ht : t.wordSupported = true) (a b : UInt64) :
    evalWord (.lshr t) (a, b, ()) = some (lshrWord t.wordWidth a b, ()) := by
  dsimp only [evalWord]; simp only [ht, ↓reduceIte]
public theorem evalWord_ashr (t : Ty) (ht : t.wordSupported = true) (a b : UInt64) :
    evalWord (.ashr t) (a, b, ()) = some (ashrWord t.wordWidth a b, ()) := by
  dsimp only [evalWord]; simp only [ht, ↓reduceIte]
public theorem evalWord_rotl (t : Ty) (ht : t.wordSupported = true) (a b : UInt64) :
    evalWord (.rotl t) (a, b, ()) = some (rotlWord t.wordWidth a b, ()) := by
  dsimp only [evalWord]; simp only [ht, ↓reduceIte]
public theorem evalWord_rotr (t : Ty) (ht : t.wordSupported = true) (a b : UInt64) :
    evalWord (.rotr t) (a, b, ()) = some (rotrWord t.wordWidth a b, ()) := by
  dsimp only [evalWord]; simp only [ht, ↓reduceIte]
public theorem evalWord_bswap (t : Ty) (ht : t.wordSupported = true) (hb : t.bswapOk = true)
    (a : UInt64) : evalWord (.bswap t) (a, ()) = some (bswapWord t.wordWidth a, ()) := by
  dsimp only [evalWord]; simp only [ht, hb, Bool.and_self, ↓reduceIte]
public theorem evalWord_clz (n : Nat) (hn : n ≤ 64) (a : UInt64) :
    evalWord (.clz n) (a, ()) = some (clzAux n a &&& mask64 n, ()) := by
  dsimp only [evalWord]; simp only [hn, ↓reduceIte]
public theorem evalWord_ctz (n : Nat) (hn : n ≤ 64) (a : UInt64) :
    evalWord (.ctz n) (a, ()) = some (ctzAux n a &&& mask64 n, ()) := by
  dsimp only [evalWord]; simp only [hn, ↓reduceIte]
public theorem evalWord_popcnt (n : Nat) (hn : n ≤ 64) (a : UInt64) :
    evalWord (.popcnt n) (a, ()) = some (popcntAux n a &&& mask64 n, ()) := by
  dsimp only [evalWord]; simp only [hn, ↓reduceIte]
public theorem evalWord_cmp (o : CmpOp) (t m : Ty) (hm : m = t.mask)
    (ht : t.wordSupported = true) (a b : UInt64) :
    evalWord (.cmp o t m hm) (a, b, ()) = some (cmpWord o t.wordWidth a b, ()) := by
  dsimp only [evalWord]; simp only [ht, ↓reduceIte]
public theorem evalWord_select (t : Ty) (ht : t.wordSupported = true) (c a b : UInt64) :
    evalWord (.select t) (c, a, b, ()) = some (if c != 0 then a else b, ()) := by
  dsimp only [evalWord]; simp only [ht, ↓reduceIte]
public theorem evalWord_zext (m n : Nat) (hm : m ≤ 64) (hn : n ≤ 64) (hmn : m ≤ n) (a : UInt64) :
    evalWord (.zext m n) (a, ()) = some (a, ()) := by
  dsimp only [evalWord]; simp only [hm, hn, hmn, decide_true, Bool.and_self, ↓reduceIte]
public theorem evalWord_sext (m n : Nat) (hm : m ≤ 64) (hn : n ≤ 64) (hmn : m ≤ n) (a : UInt64) :
    evalWord (.sext m n) (a, ()) = some (sextWord m n a, ()) := by
  dsimp only [evalWord]; simp only [hm, hn, hmn, decide_true, Bool.and_self, ↓reduceIte]
public theorem evalWord_trunc (m n : Nat) (hm : m ≤ 64) (hn : n ≤ 64) (hnm : n ≤ m) (a : UInt64) :
    evalWord (.trunc m n) (a, ()) = some (a &&& mask64 n, ()) := by
  dsimp only [evalWord]; simp only [hm, hn, hnm, decide_true, Bool.and_self, ↓reduceIte]
public theorem evalWord_ofBool (n : Nat) (hn : n ≤ 64) (c : UInt64) :
    evalWord (.ofBool n) (c, ()) = some (c &&& mask64 n, ()) := by
  dsimp only [evalWord]; simp only [hn, ↓reduceIte]
public theorem evalWord_addc (n : Nat) (hn : n ≤ 64) (a b c : UInt64) :
    evalWord (.addc n) (a, b, c, ()) = some ((addcWord n a b c).1, (addcWord n a b c).2, ()) := by
  dsimp only [evalWord]; simp only [hn, ↓reduceIte]
public theorem evalWord_subb (n : Nat) (hn : n ≤ 64) (a b c : UInt64) :
    evalWord (.subb n) (a, b, c, ()) = some ((subbWord n a b c).1, (subbWord n a b c).2, ()) := by
  dsimp only [evalWord]; simp only [hn, ↓reduceIte]
public theorem evalWord_umulw (n : Nat) (hn : n ≤ 64) (a b : UInt64) :
    evalWord (.umulw n) (a, b, ()) = some ((a * b) &&& mask64 n, umulHiWord n a b, ()) := by
  dsimp only [evalWord]; simp only [hn, ↓reduceIte]
public theorem evalWord_smulw (n : Nat) (hn : n ≤ 64) (a b : UInt64) :
    evalWord (.smulw n) (a, b, ()) = some ((a * b) &&& mask64 n, smulHiWord n a b, ()) := by
  dsimp only [evalWord]; simp only [hn, ↓reduceIte]
public theorem evalWord_udiv (n : Nat) (hn : n ≤ 64) (a b : UInt64) :
    evalWord (.udiv n) (a, b, ()) = if b != 0 then some (a / b, ()) else none := by
  dsimp only [evalWord]; simp only [hn, decide_true, Bool.true_and]
public theorem evalWord_sdiv (n : Nat) (hn : n ≤ 64) (a b : UInt64) :
    evalWord (.sdiv n) (a, b, ()) =
      if sdivWordOk n a b then some (sdivWord n a b, ()) else none := by
  dsimp only [evalWord]; simp only [hn, decide_true, Bool.true_and]
public theorem evalWord_urem (n : Nat) (hn : n ≤ 64) (a b : UInt64) :
    evalWord (.urem n) (a, b, ()) = if b != 0 then some (a % b, ()) else none := by
  dsimp only [evalWord]; simp only [hn, decide_true, Bool.true_and]
public theorem evalWord_srem (n : Nat) (hn : n ≤ 64) (a b : UInt64) :
    evalWord (.srem n) (a, b, ()) =
      if sdivWordOk n a b then some (sremWord n a b, ()) else none := by
  dsimp only [evalWord]; simp only [hn, decide_true, Bool.true_and]
public theorem evalWord_udiv0 (n : Nat) (hn : n ≤ 64) (a b : UInt64) :
    evalWord (.udiv0 n) (a, b, ()) = some (if b == 0 then 0 else a / b, ()) := by
  dsimp only [evalWord]; simp only [hn, ↓reduceIte]
public theorem evalWord_sdiv0 (n : Nat) (hn : n ≤ 64) (a b : UInt64) :
    evalWord (.sdiv0 n) (a, b, ()) = some (if b == 0 then 0 else sdivWord n a b, ()) := by
  dsimp only [evalWord]; simp only [hn, ↓reduceIte]
public theorem evalWord_bitcast (t u : Ty) (h : t.size = u.size)
    (ht : t.wordSupported = true) (hu : u.wordSupported = true) (a : UInt64) :
    evalWord (.bitcast t u h) (a, ()) = some (a, ()) := by
  dsimp only [evalWord]; simp only [ht, hu, Bool.and_self, ↓reduceIte]

/-! ## 9. Verified `.call` Escape Hook (`T3ModuleCallPre`, `T3ModuleCallPost`,
  `t3_step_call_escape`) -/

/-- Level-ordered callee return words extracted from `resU : List UInt64`. -/
@[expose] public def callRetWords : List Ty → List UInt64 → List UInt64
  | [], _ => []
  | _ :: ts, resU => resU.headD 0 :: callRetWords ts (resU.drop 1)

/-- Push encoded callee return words onto a newest-first `List UInt64` matching `pushTup`. -/
@[expose] public def pushCallRets : List Ty → List UInt64 → List UInt64 → List UInt64
  | [], _, us => us
  | _ :: ts, resU, us => pushCallRets ts (resU.drop 1) (resU.headD 0 :: us)

private theorem callRetWords_length : (bs : List Ty) → (resU : List UInt64) →
    (callRetWords bs resU).length = bs.length
  | [], _ => rfl
  | _ :: ts, resU => by simp [callRetWords, callRetWords_length]

private theorem callRetWords_reverse_append :
    (bs : List Ty) → (resU us : List UInt64) →
    (callRetWords bs resU).reverse ++ us = pushCallRets bs resU us
  | [], _, _ => rfl
  | _ :: ts, resU, us => by
    dsimp only [callRetWords, pushCallRets]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact callRetWords_reverse_append ts (resU.drop 1) (resU.headD 0 :: us)

public theorem envRefines_pushCallRets :
    {bs : List Ty} → (rets : Tup Val bs) → {vs : List ((t : Ty) × Val t)} →
    {us resU : List UInt64} →
    resU = encTup rets → EnvRefines vs us →
    EnvRefines (pushTup rets vs) (pushCallRets bs resU us)
  | [], (), _, _, _, _, hEnv => hEnv
  | _ :: _, (r, rs), _, _, _, hEq, hEnv => by
    subst hEq; dsimp only [pushTup, pushCallRets, encTup, encVal_eq_enc, List.headD_cons,
      List.drop_succ_cons, List.drop_zero]
    exact envRefines_pushCallRets rs rfl (envRefines_push rfl hEnv)

public theorem envRefines_callResumeRegs {bs : List Ty} (rets : Tup Val bs)
    {vs : List ((t : Ty) × Val t)} {xs resU pad : List UInt64}
    (hresU : resU = encTup rets) (hEnv : EnvRefines vs xs.reverse) :
    EnvRefines (pushTup rets vs)
      (usOfRegs (xs ++ callRetWords bs resU ++ pad) (xs.length + bs.length)) := by
  dsimp only [usOfRegs]
  have hlen : (xs ++ callRetWords bs resU).length = xs.length + bs.length := by
    rw [List.length_append, callRetWords_length]
  rw [show xs ++ callRetWords bs resU ++ pad = (xs ++ callRetWords bs resU) ++ pad from rfl,
    List.take_left' hlen, List.reverse_append, callRetWords_reverse_append]
  exact envRefines_pushCallRets rets hresU hEnv

/-- Module-level call precondition: `(f, argsU, mem)` corresponds to a terminating `interpFlat`
callee execution in `M`. -/
@[expose] public def T3ModuleCallPre (M : Module) {sz : UInt64}
    (f : Sym) (argsU : List UInt64) (mem : T3Mem sz) : Prop :=
  ∃ (as bs : List Ty) (fuel : Nat) (calleeBody : Func as bs)
    (vargs : Tup Val as) (m : Mem 64) (rets : Tup Val bs) (m' : Mem 64),
    argsU = encTup vargs ∧ lookupFn M f as bs = some calleeBody ∧
    MemRefines mem.mem m ∧
    interpFlat M fuel [] (pushTup vargs []) (reifyFunc calleeBody) m = .ok rets m'

/-- Module-level call postcondition: `(resU, mem1)` refines every matching terminating `interpFlat`
callee execution in `M` and preserves `mem.mem.size`. -/
@[expose] public def T3ModuleCallPost (M : Module) {sz : UInt64}
    (f : Sym) (argsU : List UInt64) (mem : T3Mem sz)
    (resU : List UInt64) (mem1 : T3Mem sz) : Prop :=
  ∀ (as bs : List Ty) (fuel : Nat) (calleeBody : Func as bs)
    (vargs : Tup Val as) (m : Mem 64) (rets : Tup Val bs) (m' : Mem 64),
    argsU = encTup vargs → lookupFn M f as bs = some calleeBody →
    MemRefines mem.mem m →
    interpFlat M fuel [] (pushTup vargs []) (reifyFunc calleeBody) m = .ok rets m' →
    resU = encTup rets ∧ MemRefines mem1.mem m' ∧ mem1.mem.size = mem.mem.size

/-- Soundness contract for an `onCall` handler passed to a call-escaping Tier-3 function. -/
@[expose] public def T3CallHandlerOk (M : Module) {sz : UInt64}
    (onCall : (fn : String) → (args : List UInt64) → (mem : T3Mem sz) →
      T3ModuleCallPre M fn args mem → T3Out sz) : Prop :=
  ∀ fn args mem (hp : T3ModuleCallPre M fn args mem),
    match onCall fn args mem hp with
    | .ok resU mem1 => T3ModuleCallPost M fn args mem resU mem1
    | .trap => False

/-- Per-`.call`-node step lemma emitting `T3LoopOut.call` against `(T3ModuleCallPre M,
T3ModuleCallPost M)`. -/
public theorem t3_step_call_escape {M : Module} {fuel : Nat} {rs : List Ty}
    {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)} {us : List UInt64}
    {f : Sym} {as bs : List Ty} {args : Tup (Arg K) as} {k : TFlat rs} {m : Mem 64}
    {sz : UInt64} {mem : T3Mem sz} {res : Tup Val rs} {m' : Mem 64} {sz0 : Nat}
    {Cont : Nat → T3YieldState sz → Prop}
    {resume : List UInt64 → T3Mem sz → T3YieldState sz}
    (hEnv : EnvRefines vs us) (hMem : MemRefines mem.mem m) (hsz : mem.mem.size = sz0)
    (hInterp : interpFlat M fuel ls vs (.call f bs args k) m = .ok res m')
    (hk : ∀ (rets : Tup Val bs) (m1 : Mem 64) (f1 : Nat) (_hlt : f1 < fuel)
        (resU : List UInt64) (mem1 : T3Mem sz),
      resU = encTup rets → MemRefines mem1.mem m1 → mem1.mem.size = sz0 →
      interpFlat M f1 ls (pushTup rets vs) k m1 = .ok res m' →
      Cont f1 (resume resU mem1)) :
    T3PostCall res m' sz0 (T3ModuleCallPre M) (T3ModuleCallPost M) Cont fuel
      (.call f (evalArgsListU us args) mem resume) := by
  cases fuel with
  | zero => dsimp only [interpFlat] at hInterp; cases hInterp
  | succ f1 =>
    dsimp only [interpFlat] at hInterp
    cases ha : evalArgs vs args with
    | none => rw [ha] at hInterp; cases hInterp
    | some vargs =>
      rw [ha] at hInterp; dsimp only at hInterp
      cases hlu : lookupFn M f as bs with
      | none => rw [hlu] at hInterp; cases hInterp
      | some calleeBody =>
        rw [hlu] at hInterp; dsimp only at hInterp
        cases hcallee : interpFlat M f1 [] (pushTup vargs []) (reifyFunc calleeBody) m with
        | outOfFuel => rw [hcallee] at hInterp; cases hInterp
        | ub => rw [hcallee] at hInterp; cases hInterp
        | exit _ _ _ => rw [hcallee] at hInterp; cases hInterp
        | ok rets m1 =>
          rw [hcallee] at hInterp; dsimp only at hInterp
          have hargs : evalArgsListU us args = encTup vargs := evalArgsListU_eq_encTup hEnv ha
          refine ⟨⟨as, bs, f1, calleeBody, vargs, m, rets, m1, hargs, hlu, hMem, hcallee⟩, ?_⟩
          intro resU mem1 hpost
          have hs := hpost as bs f1 calleeBody vargs m rets m1 hargs hlu hMem hcallee
          exact ⟨f1, Nat.lt_succ_self f1, hk rets m1 f1 (Nat.lt_succ_self f1) resU mem1
            hs.1 hs.2.1 (hs.2.2.trans hsz) hInterp⟩

end LeanQbe.T.FastInterp.Tier3
