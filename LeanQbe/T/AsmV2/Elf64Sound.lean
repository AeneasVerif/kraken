/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.AsmV2.Elf64SoundBase
import Std.Data.HashMap.Lemmas

/-!
# Verified ELF64 `ET_REL` Serialization Soundness (`AsmV2.Elf64Sound`)

Kernel-verified (`<= std3`, `0` `sorry`) soundness proofs for `LeanQbe.T.Asm.serializeElf64`
and `LeanQbe.T.Asm.serializeCodeBlobElf64`:
1. **ELF64 Header (`Ehdr`)**: exact `0x7f "ELF"` magic, `ELFCLASS64`, `ELFDATA2LSB`,
   `ET_REL`, `EM_X86_64` (`62`) / `EM_AARCH64` (`183`), `e_ehsize = 64`, `e_shentsize = 64`,
   `e_shnum`, `e_shstrndx`, and 8-byte-aligned `e_shoff` with `shoff + 64 * shnum = elf.size`.
2. **Exact `.text`, `.rodata`, & `.data.rel.ro` Embedding & W^X**: `elf.extract 64 (64 +
   inp.text.size) = inp.text`, `.text` (`SHF_ALLOC | SHF_EXECINSTR` = `6`), optional `.rodata`
   (`SHF_ALLOC` = `2`), optional `.data.rel.ro` (`SHF_WRITE | SHF_ALLOC` = `3`), and
   `.note.GNU-stack` `sh_flags = 0` (non-executable stack).
3. **Relocation Tables (`.rela.text` & optional `.rela.data.rel.ro`)**: exact `24 * len` sizes,
   4-byte bounds for `.rela.text` (non-ABS64), 8-byte bounds for `.rela.data.rel.ro` (ABS64:
   `R_X86_64_64` / `R_AARCH64_ABS64`), machine compatibility, valid symbol indices, and exact
   24-byte `Elf64_Rela` records.
4. **Symbol & String Tables (`.symtab`, `.strtab`, `.shstrtab`)**: `STN_UNDEF` entry `0`,
   `STB_LOCAL` (`< sh_info`) before `STB_GLOBAL` (`≥ sh_info`), exact 24-byte `Elf64_Sym`
   encoding (`STT_FUNC` in `.text`, `STT_OBJECT` in `.rodata` / `.data.rel.ro`), and exact
   NUL-terminated names in `.strtab` and `.shstrtab`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.AsmV2.Elf64Sound

open LeanQbe.T.Asm
/-! ## 0. Opaque Peeling, Pure Nat, and Incremental `ByteArray` Helpers -/
private theorem jp_ite_throw {β : Type} {c : Bool} {msg : String}
    {jp : Unit → Except String β} {y : β} {R : Prop}
    (h : (if c = true then (do let __r ← throw msg; jp __r) else jp ()) = .ok y)
    (k : c = false → jp () = .ok y → R) : R := by
  cases c with | true => cases h | false => exact k rfl h
private theorem jp_ite1_plain {α β : Type} {c : Bool} {a b : α}
    {jp : Unit → α → Except String β} {y : β}
    (h : (if c = true then jp () a else jp () b) = .ok y) :
    jp () (if c = true then a else b) = .ok y := by
  cases c <;> exact h
private theorem jp_ite2_plain {α₁ α₂ β : Type} {c : Bool} {a1 b1 : α₁} {a2 b2 : α₂}
    {jp : Unit → α₁ → α₂ → Except String β} {y : β}
    (h : (if c = true then jp () a1 a2 else jp () b1 b2) = .ok y) :
    jp () (if c = true then a1 else b1) (if c = true then a2 else b2) = .ok y := by
  cases c <;> exact h
private theorem ex_ite_err {c : Bool} {msg : String} {α : Type} {t : Except String α} {y : α}
    (h : (if c = true then Except.error msg else t) = .ok y) : c = false ∧ t = .ok y := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩
private theorem ex_bind_elim {α β : Type} {x : Except String α} {f : α → Except String β}
    {y : β} {R : Prop} (h : (x >>= f) = .ok y) (k : ∀ a, x = .ok a → f a = .ok y → R) : R := by
  cases x with | error _ => cases h | ok a => exact k a rfl h
private theorem ex_bind_eq {α β : Type} {x x' : Except String α} {f : α → Except String β}
    {y : β} {R : Prop} (hx : x = x') (h : (x >>= f) = .ok y)
    (k : ∀ a, x' = .ok a → f a = .ok y → R) : R := by
  rw [hx] at h; exact ex_bind_elim h k
private theorem ex_bind_ok_val {α β : Type} {x : Except String α} {v : α}
    {f : α → Except String β} {y : β} {R : Prop} (hx : x = .ok v) (h : (x >>= f) = .ok y)
    (k : ∀ a, a = v → f a = .ok y → R) : R := by
  rw [hx] at h; exact k v rfl h
private theorem bool_of_not_false {b : Bool} (h : (!b) = false) : b = true := by
  cases b <;> first | rfl | cases h
private theorem bool_not_of_and_false {a b : Bool} (ha : a = true) (h : (a && b) = false) :
    b = false := by subst ha; exact h
private theorem bool_true_of_and_not_false {a b : Bool} (ha : a = true) (h : (a && !b) = false) :
    b = true := by subst ha; cases b <;> first | rfl | cases h
private theorem nat_le_of_and_gt_false {a : Bool} {x y : Nat} (ha : a = true)
    (h : (a && decide (x > y)) = false) : x ≤ y := by
  subst ha; exact Nat.le_of_not_lt (of_decide_eq_false h)
private theorem nat_eq_of_lt_succ_not_lt {i n : Nat} (hlt : i < n + 1) (hge : ¬ i < n) : i = n :=
  Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.le_of_not_lt hge)
private theorem nat_lt_add_right {a b c : Nat} (h : a < b) : a < b + c :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right b c)
private theorem nat_stride_sub {s j : Nat} : s * (j + 1) - s = s * j := by
  rw [Nat.mul_succ, Nat.add_sub_cancel]
private theorem nat_stride_add_sub {s j : Nat} : s * (j + 1) + s - s = s * j + s := by
  rw [Nat.add_sub_cancel, Nat.mul_succ]
private theorem nat_add_mul_ge (s j : Nat) : s ≤ s * (j + 1) := by
  rw [Nat.mul_succ]; exact Nat.le_add_left s (s * j)
private theorem mem_or_snoc_left {α : Type} {x a : α} {l1 l2 : List α} :
    (a = x ∨ (x ∈ l1 ∨ x ∈ l2)) ↔ (x ∈ l1 ∨ x = a) ∨ x ∈ l2 :=
  ⟨fun | .inl h => .inl (.inr h.symm) | .inr (.inl h) => .inl (.inl h) | .inr (.inr h) => .inr h,
   fun | .inl (.inl h) => .inr (.inl h) | .inl (.inr h) => .inl h.symm | .inr h => .inr (.inr h)⟩
private theorem mem_or_snoc_right {α : Type} {x a : α} {l1 l2 : List α} :
    (a = x ∨ (x ∈ l1 ∨ x ∈ l2)) ↔ x ∈ l1 ∨ (x ∈ l2 ∨ x = a) :=
  ⟨fun | .inl h => .inr (.inr h.symm) | .inr (.inl h) => .inl h | .inr (.inr h) => .inr (.inl h),
   fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inr (.inr h) | .inr (.inr h) => .inl h.symm⟩
/-! ## 1. `buildSymTab` Soundness -/
private theorem validateSymDef_ok {hasRodata hasDataRelRo : Bool}
    {textSize rodataSize dataRelRoSize : Nat} {s : ElfSymDef}
    (h : validateSymDef hasRodata hasDataRelRo textSize rodataSize dataRelRoSize s = .ok ()) :
    !s.name.isEmpty = true ∧
    (s.inRodata = true → s.inDataRelRo = false) ∧
    (s.inRodata = true →
      hasRodata = true ∧ s.isDefined = true ∧ s.isFunc = false ∧
      s.textOff + s.size ≤ rodataSize) ∧
    (s.inDataRelRo = true →
      hasDataRelRo = true ∧ s.isDefined = true ∧ s.isFunc = false ∧
      s.textOff + s.size ≤ dataRelRoSize) ∧
    (s.isDefined = true → s.inRodata = false → s.inDataRelRo = false →
      s.textOff + s.size ≤ textSize) := by
  unfold validateSymDef at h
  obtain ⟨h1, h⟩ := ex_ite_err h; obtain ⟨h2, h⟩ := ex_ite_err h
  obtain ⟨h3, h⟩ := ex_ite_err h; obtain ⟨h4, h⟩ := ex_ite_err h
  obtain ⟨h5, h⟩ := ex_ite_err h; obtain ⟨h6, h⟩ := ex_ite_err h
  obtain ⟨h7, h⟩ := ex_ite_err h; obtain ⟨h8, h⟩ := ex_ite_err h
  obtain ⟨h9, h⟩ := ex_ite_err h; obtain ⟨h10, h⟩ := ex_ite_err h
  obtain ⟨h11, _⟩ := ex_ite_err h
  refine ⟨by rw [h1]; rfl, fun hr => bool_not_of_and_false hr h2,
    fun hr => ⟨bool_true_of_and_not_false hr h3, bool_true_of_and_not_false hr h4,
      bool_not_of_and_false hr h5, nat_le_of_and_gt_false hr h6⟩,
    fun hdr => ⟨bool_true_of_and_not_false hdr h7, bool_true_of_and_not_false hdr h8,
      bool_not_of_and_false hdr h9, nat_le_of_and_gt_false hdr h10⟩,
    fun hd hnr hnd => by
      rw [hd, hnr, hnd] at h11
      exact Nat.le_of_not_lt (of_decide_eq_false h11)⟩
private def buildSymLoop1 (hasRodata hasDataRelRo : Bool)
    (textSize rodataSize dataRelRoSize : Nat) (syms : List ElfSymDef)
    (seen : Std.HashMap String Bool) (loc glob : List ElfSymDef) :
    Except String (Std.HashMap String Bool × List ElfSymDef × List ElfSymDef) :=
  match syms with
  | [] => .ok (seen, loc, glob)
  | s :: rest => do
    validateSymDef hasRodata hasDataRelRo textSize rodataSize dataRelRoSize s
    if seen.contains s.name then
      .error s!"Elf64: duplicate symbol '{s.name}'"
    else
      let seen' := seen.insert s.name true
      if s.isDefined && !s.isGlobal then
        buildSymLoop1 hasRodata hasDataRelRo textSize rodataSize dataRelRoSize rest
          seen' (loc ++ [s]) glob
      else
        buildSymLoop1 hasRodata hasDataRelRo textSize rodataSize dataRelRoSize rest
          seen' loc (glob ++ [s])
private def buildSymLoopRelocs (mach : ElfMach) (wantAbs64 : Bool) (relocs : List ElfReloc)
    (seen : Std.HashMap String Bool) (glob : List ElfSymDef) :
    Except String (Std.HashMap String Bool × List ElfSymDef) :=
  match relocs with
  | [] => .ok (seen, glob)
  | r :: rest => do
    validateRelocMach mach r.kind
    if r.kind.isAbs64 != wantAbs64 then
      .error (if wantAbs64 then "Elf64: non-ABS64 relocation not permitted in .rela.data.rel.ro"
        else "Elf64: 64-bit absolute relocation not permitted in .rela.text")
    else if r.sym.isEmpty then
      .error (if wantAbs64 then "Elf64: empty .data.rel.ro relocation symbol"
        else "Elf64: empty relocation symbol")
    else if !seen.contains r.sym then
      let seen' := seen.insert r.sym true
      let glob' := glob ++ [{ name := r.sym, textOff := 0, isGlobal := true, isDefined := false }]
      buildSymLoopRelocs mach wantAbs64 rest seen' glob'
    else
      buildSymLoopRelocs mach wantAbs64 rest seen glob
private def buildMapSymsLoop (ms : List ElfMapSym) (st : StrTab) (ents : Array SymEntry) :
    StrTab × Array SymEntry :=
  match ms with
  | [] => (st, ents)
  | m :: rest =>
    let (off, st') := st.intern m.name
    let ents' := ents.push {
      stName := off, stInfo := 0, stOther := 0, stShndx := 1,
      stValue := UInt64.ofNat m.textOff, stSize := 0
    }
    buildMapSymsLoop rest st' ents'
private def mkLocalSymEntry (hasRodata : Bool) (s : ElfSymDef) (off : Nat) : SymEntry :=
  { stName := off,
    stInfo := symDefType s,
    stOther := if s.isHidden = true then 2 else 0,
    stShndx := symDefShndxAt hasRodata s,
    stValue := UInt64.ofNat s.textOff,
    stSize := UInt64.ofNat s.size }
private def mkGlobalSymEntry (hasRodata : Bool) (s : ElfSymDef) (off : Nat) : SymEntry :=
  { stName := off,
    stInfo := ((1 : UInt8) <<< 4) ||| symDefType s,
    stOther := if (s.isHidden && s.isDefined) = true then 2 else 0,
    stShndx := symDefShndxAt hasRodata s,
    stValue := if s.isDefined = true then UInt64.ofNat s.textOff else 0,
    stSize := if s.isDefined = true then UInt64.ofNat s.size else 0 }
private def buildIndexedSymsLoop (mkEnt : ElfSymDef → Nat → SymEntry) (xs : List ElfSymDef)
    (st : StrTab) (ents : Array SymEntry) (idxMap : Std.HashMap String Nat) :
    StrTab × Array SymEntry × Std.HashMap String Nat :=
  match xs with
  | [] => (st, ents, idxMap)
  | s :: rest =>
    let (off, st') := st.intern s.name
    buildIndexedSymsLoop mkEnt rest st' (ents.push (mkEnt s off)) (idxMap.insert s.name ents.size)
private theorem forIn_loop1_eq (hasRodata hasDataRelRo : Bool)
    (textSize rodataSize dataRelRoSize : Nat)
    (syms : List ElfSymDef) (seen : Std.HashMap String Bool) (loc glob : List ElfSymDef) :
    (forIn (m := Except String) syms (seen, loc, glob) fun s __s => do
      validateSymDef hasRodata hasDataRelRo textSize rodataSize dataRelRoSize s
      if __s.fst.contains s.name = true then do
        throw s!"Elf64: duplicate symbol '{s.name}'"
        pure (ForInStep.yield (__s.fst, __s.snd.fst, __s.snd.snd))
      else if (s.isDefined && !s.isGlobal) = true then
        pure (ForInStep.yield (__s.fst.insert s.name true, __s.snd.fst ++ [s], __s.snd.snd))
      else
        pure (ForInStep.yield (__s.fst.insert s.name true, __s.snd.fst, __s.snd.snd ++ [s]))) =
      buildSymLoop1 hasRodata hasDataRelRo textSize rodataSize dataRelRoSize
        syms seen loc glob := by
  induction syms generalizing seen loc glob with
  | nil => rfl
  | cons s rest ih =>
    rw [List.forIn_cons]
    simp only [buildSymLoop1]
    cases hv : validateSymDef hasRodata hasDataRelRo textSize rodataSize dataRelRoSize s with
    | error e => simp [bind, Except.bind]
    | ok u =>
      simp only [bind, Except.bind]
      by_cases hc : seen.contains s.name = true
      · simp [hc, throw, throwThe, MonadExceptOf.throw]
      · simp only [hc]
        by_cases hlg : (s.isDefined && !s.isGlobal) = true
        · simp only [hlg, pure, Except.pure, ↓reduceIte]; exact ih _ _ _
        · simp only [hlg, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]; exact ih _ _ _
private theorem forIn_loopTextRelocs_eq (mach : ElfMach) (relocs : List ElfReloc)
    (seen : Std.HashMap String Bool) (glob : List ElfSymDef) :
    (forIn (m := Except String) relocs (seen, glob) fun r __s => do
      validateRelocMach mach r.kind
      if r.kind.isAbs64 = true then do
        throw "Elf64: 64-bit absolute relocation not permitted in .rela.text"
        if r.sym.isEmpty = true then do
          throw "Elf64: empty relocation symbol"
          if (!__s.fst.contains r.sym) = true then
            pure (ForInStep.yield (__s.fst.insert r.sym true,
              __s.snd ++ [{ name := r.sym, textOff := 0, isGlobal := true, isDefined := false }]))
          else pure (ForInStep.yield (__s.fst, __s.snd))
        else if (!__s.fst.contains r.sym) = true then
          pure (ForInStep.yield (__s.fst.insert r.sym true,
            __s.snd ++ [{ name := r.sym, textOff := 0, isGlobal := true, isDefined := false }]))
        else pure (ForInStep.yield (__s.fst, __s.snd))
      else if r.sym.isEmpty = true then do
        throw "Elf64: empty relocation symbol"
        if (!__s.fst.contains r.sym) = true then
          pure (ForInStep.yield (__s.fst.insert r.sym true,
            __s.snd ++ [{ name := r.sym, textOff := 0, isGlobal := true, isDefined := false }]))
        else pure (ForInStep.yield (__s.fst, __s.snd))
      else if (!__s.fst.contains r.sym) = true then
        pure (ForInStep.yield (__s.fst.insert r.sym true,
          __s.snd ++ [{ name := r.sym, textOff := 0, isGlobal := true, isDefined := false }]))
      else pure (ForInStep.yield (__s.fst, __s.snd))) =
      buildSymLoopRelocs mach false relocs seen glob := by
  induction relocs generalizing seen glob with
  | nil => rfl
  | cons r rest ih =>
    rw [List.forIn_cons]
    simp only [buildSymLoopRelocs]
    cases hv : validateRelocMach mach r.kind with
    | error e => simp [bind, Except.bind]
    | ok u =>
      simp only [bind, Except.bind]
      cases habs : r.kind.isAbs64 with
      | true => simp [throw, throwThe, MonadExceptOf.throw]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
        by_cases he : r.sym.isEmpty = true
        · simp [he, throw, throwThe, MonadExceptOf.throw]
        · simp only [he]
          by_cases hc : seen.contains r.sym = true
          · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
            exact ih _ _
          · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte, pure, Except.pure]
            exact ih _ _
private theorem forIn_loopRelRoRelocs_eq (mach : ElfMach) (relocs : List ElfReloc)
    (seen : Std.HashMap String Bool) (glob : List ElfSymDef) :
    (forIn (m := Except String) relocs (seen, glob) fun r __s => do
      validateRelocMach mach r.kind
      if (!r.kind.isAbs64) = true then do
        throw "Elf64: non-ABS64 relocation not permitted in .rela.data.rel.ro"
        if r.sym.isEmpty = true then do
          throw "Elf64: empty .data.rel.ro relocation symbol"
          if (!__s.fst.contains r.sym) = true then
            pure (ForInStep.yield (__s.fst.insert r.sym true,
              __s.snd ++ [{ name := r.sym, textOff := 0, isGlobal := true, isDefined := false }]))
          else pure (ForInStep.yield (__s.fst, __s.snd))
        else if (!__s.fst.contains r.sym) = true then
          pure (ForInStep.yield (__s.fst.insert r.sym true,
            __s.snd ++ [{ name := r.sym, textOff := 0, isGlobal := true, isDefined := false }]))
        else pure (ForInStep.yield (__s.fst, __s.snd))
      else if r.sym.isEmpty = true then do
        throw "Elf64: empty .data.rel.ro relocation symbol"
        if (!__s.fst.contains r.sym) = true then
          pure (ForInStep.yield (__s.fst.insert r.sym true,
            __s.snd ++ [{ name := r.sym, textOff := 0, isGlobal := true, isDefined := false }]))
        else pure (ForInStep.yield (__s.fst, __s.snd))
      else if (!__s.fst.contains r.sym) = true then
        pure (ForInStep.yield (__s.fst.insert r.sym true,
          __s.snd ++ [{ name := r.sym, textOff := 0, isGlobal := true, isDefined := false }]))
      else pure (ForInStep.yield (__s.fst, __s.snd))) =
      buildSymLoopRelocs mach true relocs seen glob := by
  induction relocs generalizing seen glob with
  | nil => rfl
  | cons r rest ih =>
    rw [List.forIn_cons]
    simp only [buildSymLoopRelocs]
    cases hv : validateRelocMach mach r.kind with
    | error e => simp [bind, Except.bind]
    | ok u =>
      simp only [bind, Except.bind]
      cases habs : r.kind.isAbs64 with
      | false => simp [throw, throwThe, MonadExceptOf.throw]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
        by_cases he : r.sym.isEmpty = true
        · simp [he, throw, throwThe, MonadExceptOf.throw]
        · simp only [he]
          by_cases hc : seen.contains r.sym = true
          · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
            exact ih _ _
          · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte, pure, Except.pure]
            exact ih _ _
private theorem forIn_mapSyms_eq (ms : List ElfMapSym) (st : StrTab) (ents : Array SymEntry) :
    (forIn (m := Except String) ms (st, ents) fun ms __s =>
      pure (ForInStep.yield ((__s.fst.intern ms.name).snd,
        __s.snd.push {
          stName := (__s.fst.intern ms.name).fst, stInfo := 0, stOther := 0, stShndx := 1,
          stValue := UInt64.ofNat ms.textOff, stSize := 0
        }))) =
      .ok (buildMapSymsLoop ms st ents) := by
  induction ms generalizing st ents with
  | nil => rfl
  | cons m rest ih =>
    rw [List.forIn_cons]
    simp only [buildMapSymsLoop, pure, Except.pure, bind, Except.bind]
    exact ih _ _
private theorem forIn_indexedSyms_eq (mkEnt : ElfSymDef → Nat → SymEntry) (xs : List ElfSymDef)
    (st : StrTab) (ents : Array SymEntry) (idxMap : Std.HashMap String Nat) :
    (forIn (m := Except String) xs (st, ents, idxMap) fun s __s =>
      pure (ForInStep.yield ((__s.fst.intern s.name).snd,
        __s.snd.fst.push (mkEnt s (__s.fst.intern s.name).fst),
        __s.snd.snd.insert s.name __s.snd.fst.size))) =
      .ok (buildIndexedSymsLoop mkEnt xs st ents idxMap) := by
  induction xs generalizing st ents idxMap with
  | nil => rfl
  | cons s rest ih =>
    rw [List.forIn_cons]
    simp only [buildIndexedSymsLoop, pure, Except.pure, bind, Except.bind]
    exact ih _ _ _
private theorem forIn_localSyms_eq (hasRodata : Bool) (ls : List ElfSymDef) (st : StrTab)
    (ents : Array SymEntry) (idxMap : Std.HashMap String Nat) :
    (forIn (m := Except String) ls (st, ents, idxMap) fun s __s =>
      pure (ForInStep.yield ((__s.fst.intern s.name).snd,
        __s.snd.fst.push {
          stName := (__s.fst.intern s.name).fst,
          stInfo := symDefType s,
          stOther := if s.isHidden = true then 2 else 0,
          stShndx := symDefShndxAt hasRodata s,
          stValue := UInt64.ofNat s.textOff,
          stSize := UInt64.ofNat s.size
        },
        __s.snd.snd.insert s.name __s.snd.fst.size))) =
      .ok (buildIndexedSymsLoop (mkLocalSymEntry hasRodata) ls st ents idxMap) :=
  forIn_indexedSyms_eq (mkLocalSymEntry hasRodata) ls st ents idxMap
private theorem forIn_globalSyms_eq (hasRodata : Bool) (gs : List ElfSymDef) (st : StrTab)
    (ents : Array SymEntry) (idxMap : Std.HashMap String Nat) :
    (forIn (m := Except String) gs (st, ents, idxMap) fun s __s =>
      pure (ForInStep.yield ((__s.fst.intern s.name).snd,
        __s.snd.fst.push {
          stName := (__s.fst.intern s.name).fst,
          stInfo := ((1 : UInt8) <<< 4) ||| symDefType s,
          stOther := if (s.isHidden && s.isDefined) = true then 2 else 0,
          stShndx := symDefShndxAt hasRodata s,
          stValue := if s.isDefined = true then UInt64.ofNat s.textOff else 0,
          stSize := if s.isDefined = true then UInt64.ofNat s.size else 0
        },
        __s.snd.snd.insert s.name __s.snd.fst.size))) =
      .ok (buildIndexedSymsLoop (mkGlobalSymEntry hasRodata) gs st ents idxMap) :=
  forIn_indexedSyms_eq (mkGlobalSymEntry hasRodata) gs st ents idxMap
private theorem forall_mem_snoc {α : Type} {P : α → Prop} {xs : List α} {x : α}
    (hxs : ∀ y ∈ xs, P y) (hx : P x) : ∀ y ∈ xs ++ [x], P y := by
  intro y hy
  rcases List.mem_append.mp hy with hl | hr
  · exact hxs y hl
  · rwa [List.mem_singleton.mp hr]
private theorem nodup_snoc_right {loc glob : List ElfSymDef} {s : ElfSymDef}
    (hNodup : (loc.map (·.name) ++ glob.map (·.name)).Nodup)
    (hnotmem : s.name ∉ loc.map (·.name) ++ glob.map (·.name)) :
    (loc.map (·.name) ++ (glob ++ [s]).map (·.name)).Nodup := by
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [← List.append_assoc, List.nodup_append]
  refine ⟨hNodup, by simp, fun a ha b hb heq => ?_⟩
  subst heq; simp only [List.mem_singleton] at hb; subst hb; exact hnotmem ha
private theorem buildSymLoop1_inv (hasRodata hasDataRelRo : Bool)
    (textSize rodataSize dataRelRoSize : Nat)
    (syms : List ElfSymDef)
    (seen seen' : Std.HashMap String Bool) (loc glob loc' glob' : List ElfSymDef)
    (hSeen : ∀ x, seen.contains x = true ↔ x ∈ loc.map (·.name) ++ glob.map (·.name))
    (hNodup : (loc.map (·.name) ++ glob.map (·.name)).Nodup)
    (hLoc : ∀ s ∈ loc, s.isDefined = true ∧ s.isGlobal = false)
    (hGlob : ∀ s ∈ glob, !(s.isDefined && !s.isGlobal) = true)
    (hSymNul : ∀ s ∈ syms, hasNulByte s.name = false)
    (hLocNul : ∀ s ∈ loc, hasNulByte s.name = false)
    (hGlobNul : ∀ s ∈ glob, hasNulByte s.name = false)
    (h : buildSymLoop1 hasRodata hasDataRelRo textSize rodataSize dataRelRoSize syms seen loc glob =
      .ok (seen', loc', glob')) :
    (∀ x, seen'.contains x = true ↔ x ∈ loc'.map (·.name) ++ glob'.map (·.name)) ∧
    (loc'.map (·.name) ++ glob'.map (·.name)).Nodup ∧
    (∀ s ∈ loc', s.isDefined = true ∧ s.isGlobal = false) ∧
    (∀ s ∈ glob', !(s.isDefined && !s.isGlobal) = true) ∧
    (∀ s ∈ syms, !s.name.isEmpty = true ∧
      (s.inRodata = true → s.inDataRelRo = false) ∧
      (s.inRodata = true →
        hasRodata = true ∧ s.isDefined = true ∧ s.isFunc = false ∧
        s.textOff + s.size ≤ rodataSize) ∧
      (s.inDataRelRo = true →
        hasDataRelRo = true ∧ s.isDefined = true ∧ s.isFunc = false ∧
        s.textOff + s.size ≤ dataRelRoSize) ∧
      (s.isDefined = true → s.inRodata = false → s.inDataRelRo = false →
        s.textOff + s.size ≤ textSize) ∧
      ((s.isDefined && !s.isGlobal) = true → s ∈ loc') ∧
      ((s.isDefined && !s.isGlobal) = false → s ∈ glob')) ∧
    (∀ s ∈ loc, s ∈ loc') ∧ (∀ s ∈ glob, s ∈ glob') ∧
    (∀ s ∈ loc', hasNulByte s.name = false) ∧ (∀ s ∈ glob', hasNulByte s.name = false) := by
  induction syms generalizing seen loc glob with
  | nil =>
    simp only [buildSymLoop1, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨hSeen, hNodup, hLoc, hGlob, fun _ hm => False.elim (List.not_mem_nil hm),
      fun _ h => h, fun _ h => h, hLocNul, hGlobNul⟩
  | cons s rest ih =>
    simp only [buildSymLoop1] at h
    have hsNul := hSymNul s List.mem_cons_self
    have hrNul : ∀ t ∈ rest, hasNulByte t.name = false :=
      fun t ht => hSymNul t (List.mem_cons_of_mem _ ht)
    cases hv : validateSymDef hasRodata hasDataRelRo textSize rodataSize dataRelRoSize s with
    | error e => simp [hv, bind, Except.bind] at h
    | ok u =>
      simp only [hv, bind, Except.bind] at h
      have ⟨hne, hdisj, hro, hdrr, htx⟩ := validateSymDef_ok hv
      by_cases hc : seen.contains s.name = true
      · simp [hc] at h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        have hnotmem : s.name ∉ loc.map (·.name) ++ glob.map (·.name) := by
          intro hm; exact hc ((hSeen s.name).mpr hm)
        by_cases hlg : (s.isDefined && !s.isGlobal) = true
        · simp only [hlg, ↓reduceIte] at h
          have hSeen1 : ∀ x, (seen.insert s.name true).contains x = true ↔
              x ∈ (loc ++ [s]).map (·.name) ++ glob.map (·.name) := by
            intro x
            rw [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, hSeen]
            simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
              List.mem_singleton]
            exact mem_or_snoc_left
          have hNodup1 : ((loc ++ [s]).map (·.name) ++ glob.map (·.name)).Nodup := by
            simp only [List.map_append, List.map_cons, List.map_nil]
            rw [List.append_assoc, List.nodup_append]
            refine ⟨(List.nodup_append.mp hNodup).1, ?_, ?_⟩
            · rw [List.singleton_append, List.nodup_cons]
              refine ⟨fun hm => hnotmem (List.mem_append_right _ hm),
                (List.nodup_append.mp hNodup).2.1⟩
            · intro a ha b hb heq
              subst heq
              rw [List.singleton_append] at hb
              rcases List.mem_cons.mp hb with rfl | hbg
              · exact hnotmem (List.mem_append_left _ ha)
              · exact (List.nodup_append.mp hNodup).2.2 a ha a hbg rfl
          have hLoc1 := forall_mem_snoc hLoc (by
            simpa only [Bool.and_eq_true, Bool.not_eq_true'] using hlg)
          have hLocNul1 := forall_mem_snoc hLocNul hsNul
          have ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ :=
            ih _ _ _ hSeen1 hNodup1 hLoc1 hGlob hrNul hLocNul1 hGlobNul h
          refine ⟨r1, r2, r3, r4, ?_, fun x hx => r6 x (List.mem_append_left _ hx), r7, r8, r9⟩
          intro t ht
          rcases List.mem_cons.mp ht with rfl | htl
          · exact ⟨hne, hdisj, hro, hdrr, htx,
              fun _ => r6 t (List.mem_append_right _ List.mem_cons_self),
              fun hf => absurd hlg (by simp [hf])⟩
          · exact r5 t htl
        · simp only [Bool.eq_false_iff.mpr hlg, Bool.false_eq_true, ↓reduceIte] at h
          have hSeen1 : ∀ x, (seen.insert s.name true).contains x = true ↔
              x ∈ loc.map (·.name) ++ (glob ++ [s]).map (·.name) := by
            intro x
            rw [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, hSeen]
            simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
              List.mem_singleton]
            exact mem_or_snoc_right
          have hNodup1 := nodup_snoc_right hNodup hnotmem
          have hGlob1 : ∀ t ∈ glob ++ [s], !(t.isDefined && !t.isGlobal) = true :=
            forall_mem_snoc hGlob (by simp [hlg])
          have hGlobNul1 := forall_mem_snoc hGlobNul hsNul
          have ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ :=
            ih _ _ _ hSeen1 hNodup1 hLoc hGlob1 hrNul hLocNul hGlobNul1 h
          refine ⟨r1, r2, r3, r4, ?_, r6, fun x hx => r7 x (List.mem_append_left _ hx), r8, r9⟩
          intro t ht
          rcases List.mem_cons.mp ht with rfl | htl
          · exact ⟨hne, hdisj, hro, hdrr, htx, fun ht' => absurd ht' hlg,
              fun _ => r7 t (List.mem_append_right _ List.mem_cons_self)⟩
          · exact r5 t htl
private theorem buildSymLoopRelocs_inv (mach : ElfMach) (wantAbs64 : Bool) (relocs : List ElfReloc)
    (loc : List ElfSymDef) (seen seen' : Std.HashMap String Bool) (glob glob' : List ElfSymDef)
    (hSeen : ∀ x, seen.contains x = true ↔ x ∈ loc.map (·.name) ++ glob.map (·.name))
    (hNodup : (loc.map (·.name) ++ glob.map (·.name)).Nodup)
    (hRelNul : ∀ r ∈ relocs, hasNulByte r.sym = false)
    (hGlobNul : ∀ s ∈ glob, hasNulByte s.name = false)
    (h : buildSymLoopRelocs mach wantAbs64 relocs seen glob = .ok (seen', glob')) :
    (∀ x, seen'.contains x = true ↔ x ∈ loc.map (·.name) ++ glob'.map (·.name)) ∧
    (loc.map (·.name) ++ glob'.map (·.name)).Nodup ∧
    (∀ s ∈ glob, s ∈ glob') ∧
    (∀ s ∈ glob', hasNulByte s.name = false) ∧
    (∀ r ∈ relocs, validateRelocMach mach r.kind = .ok () ∧
      r.kind.isAbs64 = wantAbs64 ∧ !r.sym.isEmpty = true ∧
      r.sym ∈ loc.map (·.name) ++ glob'.map (·.name)) := by
  induction relocs generalizing seen glob with
  | nil =>
    simp only [buildSymLoopRelocs, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hSeen, hNodup, fun _ hm => hm, hGlobNul,
      fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | cons r rest ih =>
    simp only [buildSymLoopRelocs] at h
    have hr0 := hRelNul r List.mem_cons_self
    have hrRest : ∀ q ∈ rest, hasNulByte q.sym = false :=
      fun q hq => hRelNul q (List.mem_cons_of_mem _ hq)
    cases hv : validateRelocMach mach r.kind with
    | error e => simp [hv, bind, Except.bind] at h
    | ok u =>
      simp only [hv, bind, Except.bind] at h
      by_cases habs : (r.kind.isAbs64 != wantAbs64) = true
      · simp [habs] at h
      · have habsEq : r.kind.isAbs64 = wantAbs64 := by
          cases h1 : r.kind.isAbs64 <;> cases h2 : wantAbs64 <;> simp [h1, h2] at habs ⊢
        simp only [Bool.eq_false_iff.mpr habs, Bool.false_eq_true, ↓reduceIte] at h
        by_cases he : r.sym.isEmpty = true
        · simp [he] at h
        · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hc : seen.contains r.sym = true
          · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have ⟨r1, r2, r3, rNul, r4⟩ := ih _ _ hSeen hNodup hrRest hGlobNul h
            refine ⟨r1, r2, r3, rNul, ?_⟩
            intro q hq
            rcases List.mem_cons.mp hq with rfl | htl
            · refine ⟨hv, habsEq, by simp [Bool.eq_false_iff.mpr he], ?_⟩
              rcases List.mem_append.mp ((hSeen q.sym).mp hc) with hl | hg
              · exact List.mem_append_left _ hl
              · rcases List.mem_map.mp hg with ⟨s, hs, hnm⟩
                exact List.mem_append_right _ (List.mem_map.mpr ⟨s, r3 s hs, hnm⟩)
            · exact r4 q htl
          · simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h
            have hnotmem : r.sym ∉ loc.map (·.name) ++ glob.map (·.name) := by
              intro hm; exact hc ((hSeen r.sym).mpr hm)
            let uSym : ElfSymDef :=
              { name := r.sym, textOff := 0, isGlobal := true, isDefined := false }
            have hSeen1 : ∀ x, (seen.insert r.sym true).contains x = true ↔
                x ∈ loc.map (·.name) ++ (glob ++ [uSym]).map (·.name) := by
              intro x
              rw [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, hSeen]
              simp only [uSym, List.map_append, List.map_cons, List.map_nil, List.mem_append,
                List.mem_singleton]
              exact mem_or_snoc_right
            have hNodup1 := nodup_snoc_right (s := uSym) hNodup hnotmem
            have hGlobNul1 : ∀ t ∈ glob ++ [uSym], hasNulByte t.name = false :=
              forall_mem_snoc (x := uSym) hGlobNul hr0
            have ⟨r1, r2, r3, rNul, r4⟩ := ih _ _ hSeen1 hNodup1 hrRest hGlobNul1 h
            refine ⟨r1, r2, fun s hs => r3 s (List.mem_append_left _ hs), rNul, ?_⟩
            intro q hq
            rcases List.mem_cons.mp hq with rfl | htl
            · refine ⟨hv, habsEq, by simp [Bool.eq_false_iff.mpr he], ?_⟩
              exact List.mem_append_right _
                (List.mem_map.mpr ⟨uSym, r3 uSym (List.mem_append_right _ List.mem_cons_self), rfl⟩)
            · exact r4 q htl
private theorem arr_getElem!_push_lt {α : Type} [Inhabited α] (a : Array α) (x : α) {i : Nat}
    (hi : i < a.size) : (a.push x)[i]! = a[i]! := by
  have hi' : i < (a.push x).size := by rw [Array.size_push]; exact Nat.lt_succ_of_lt hi
  rw [getElem!_pos _ i hi', getElem!_pos _ i hi, Array.getElem_push_lt hi]
private theorem arr_getElem!_push_eq {α : Type} [Inhabited α] (a : Array α) (x : α) :
    (a.push x)[a.size]! = x := by
  have hi' : a.size < (a.push x).size := by rw [Array.size_push]; exact Nat.lt_succ_self _
  rw [getElem!_pos _ a.size hi', Array.getElem_push_eq]
private theorem buildMapSymsLoop_inv (ms : List ElfMapSym) (st : StrTab) (ents : Array SymEntry)
    (hwf : StrTabWf st)
    (hLocal : ∀ i, i < ents.size → symBind ents[i]!.stInfo = 0 ∧
      ents[i]!.stName < st.bytes.size)
    (hNul : ∀ m ∈ ms, hasNulByte m.name = false) :
    let res := buildMapSymsLoop ms st ents
    StrTabWf res.1 ∧
    ents.size ≤ res.2.size ∧
    (∀ i, i < ents.size → res.2[i]! = ents[i]!) ∧
    (∀ i, i < res.2.size → symBind res.2[i]!.stInfo = 0 ∧
      res.2[i]!.stName < res.1.bytes.size) := by
  induction ms generalizing st ents with
  | nil => exact ⟨hwf, Nat.le_refl _, fun _ _ => rfl, hLocal⟩
  | cons m rest ih =>
    dsimp only [buildMapSymsLoop]
    have hInt := strTab_intern_sound st m.name hwf (hNul m List.mem_cons_self)
    rcases hInt with ⟨hwf', hcstr, ⟨tail, hbytes⟩, _⟩
    let e : SymEntry := {
      stName := (st.intern m.name).1, stInfo := 0, stOther := 0, stShndx := 1,
      stValue := UInt64.ofNat m.textOff, stSize := 0
    }
    have hLocal' : ∀ i (hi : i < (ents.push e).size),
        symBind (ents.push e)[i]!.stInfo = 0 ∧
        (ents.push e)[i]!.stName < (st.intern m.name).2.bytes.size := by
      intro i hi; rw [Array.size_push] at hi
      by_cases hlt : i < ents.size
      · rw [arr_getElem!_push_lt _ _ hlt]
        refine ⟨(hLocal i hlt).1, ?_⟩
        rw [hbytes, ba_size_append]; exact nat_lt_add_right (hLocal i hlt).2
      · have heq : i = ents.size := nat_eq_of_lt_succ_not_lt hi hlt
        subst heq; rw [arr_getElem!_push_eq]
        exact ⟨by dsimp only [symBind, e]; rfl,
          Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ _)) hcstr.1⟩
    have ⟨r1, r2, r3, r4⟩ := ih (st.intern m.name).2 (ents.push e) hwf' hLocal'
      (fun x hx => hNul x (List.mem_cons_of_mem _ hx))
    refine ⟨r1, ?_, ?_, r4⟩
    · change ents.size ≤ (buildMapSymsLoop rest (st.intern m.name).2 (ents.push e)).2.size
      rw [Array.size_push] at r2; exact Nat.le_of_succ_le r2
    · intro i hi
      change (buildMapSymsLoop rest (st.intern m.name).2 (ents.push e)).2[i]! = ents[i]!
      rw [r3 i (by rw [Array.size_push]; exact Nat.lt_succ_of_lt hi), arr_getElem!_push_lt _ _ hi]
private theorem buildIndexedSymsLoop_grow (mkEnt : ElfSymDef → Nat → SymEntry)
    (xs : List ElfSymDef) (st : StrTab) (ents : Array SymEntry)
    (idxMap : Std.HashMap String Nat) (hwf : StrTabWf st)
    (hNul : ∀ s ∈ xs, hasNulByte s.name = false) :
    ∃ tail, (buildIndexedSymsLoop mkEnt xs st ents idxMap).1.bytes = st.bytes ++ tail := by
  induction xs generalizing st ents idxMap with
  | nil => exact ⟨ByteArray.empty, (ba_append_empty _).symm⟩
  | cons t ts ih =>
    dsimp only [buildIndexedSymsLoop]
    have ⟨hw1, _, ⟨tl1, hb1⟩, _⟩ := strTab_intern_sound st t.name hwf (hNul t List.mem_cons_self)
    have ⟨tl2, hb2⟩ := ih (st.intern t.name).2 (ents.push (mkEnt t (st.intern t.name).1))
      (idxMap.insert t.name ents.size) hw1 (fun x hx => hNul x (List.mem_cons_of_mem _ hx))
    exact ⟨tl1 ++ tl2, by rw [hb2, hb1, ba_append_assoc]⟩
private theorem buildIndexedSymsLoop_inv (mkEnt : ElfSymDef → Nat → SymEntry) (bindVal : UInt8)
    (hName : ∀ s off, (mkEnt s off).stName = off)
    (hBind : ∀ s off, symBind (mkEnt s off).stInfo = bindVal)
    (xs : List ElfSymDef) (st : StrTab) (ents : Array SymEntry)
    (idxMap : Std.HashMap String Nat) (baseIdx : Nat)
    (hPos : 0 < ents.size) (hBase : baseIdx ≤ ents.size) (hwf : StrTabWf st)
    (hEnts : ∀ i, i < ents.size → ents[i]!.stName < st.bytes.size ∧
      (baseIdx ≤ i → symBind ents[i]!.stInfo = bindVal))
    (hMap : ∀ nm idx, idxMap.get? nm = some idx → 0 < idx ∧ idx < ents.size)
    (hNul : ∀ s ∈ xs, hasNulByte s.name = false)
    (hNodup : (xs.map (·.name)).Nodup) :
    let res := buildIndexedSymsLoop mkEnt xs st ents idxMap
    StrTabWf res.1 ∧
    ents.size ≤ res.2.1.size ∧
    (∀ i, i < ents.size → res.2.1[i]! = ents[i]!) ∧
    (∀ i, i < res.2.1.size → res.2.1[i]!.stName < res.1.bytes.size ∧
      (baseIdx ≤ i → symBind res.2.1[i]!.stInfo = bindVal)) ∧
    (∀ nm idx, res.2.2.get? nm = some idx → 0 < idx ∧ idx < res.2.1.size) ∧
    (∀ s ∈ xs, ∃ idx off, ents.size ≤ idx ∧ idx < res.2.1.size ∧
      res.2.2.get? s.name = some idx ∧
      res.2.1[idx]! = mkEnt s off ∧
      HasCStrAt res.1.bytes res.2.1[idx]!.stName s.name) ∧
    (∀ nm idx, idxMap.get? nm = some idx → nm ∉ xs.map (·.name) →
      res.2.2.get? nm = some idx) := by
  induction xs generalizing st ents idxMap with
  | nil =>
    exact ⟨hwf, Nat.le_refl _, fun _ _ => rfl, hEnts, hMap,
      fun _ hm => False.elim (List.not_mem_nil hm), fun _ _ hg _ => hg⟩
  | cons s rest ih =>
    dsimp only [buildIndexedSymsLoop]
    have ⟨hwf', hcstr, ⟨tail, hbytes⟩, _⟩ :=
      strTab_intern_sound st s.name hwf (hNul s List.mem_cons_self)
    have ⟨hNotInRest, hRestNodup⟩ := List.nodup_cons.mp hNodup
    let off := (st.intern s.name).1
    let st' := (st.intern s.name).2
    let e := mkEnt s off
    have hEnts' : ∀ i, i < (ents.push e).size →
        (ents.push e)[i]!.stName < st'.bytes.size ∧
        (baseIdx ≤ i → symBind (ents.push e)[i]!.stInfo = bindVal) := by
      intro i hi; rw [Array.size_push] at hi
      by_cases hlt : i < ents.size
      · rw [arr_getElem!_push_lt _ _ hlt]
        exact ⟨by rw [hbytes, ba_size_append]; exact nat_lt_add_right (hEnts i hlt).1,
          (hEnts i hlt).2⟩
      · have heq : i = ents.size := nat_eq_of_lt_succ_not_lt hi hlt
        subst heq; rw [arr_getElem!_push_eq]
        exact ⟨by dsimp only [e, off, st']; rw [hName]
                  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ _)) hcstr.1,
          fun _ => hBind s off⟩
    have hMap' : ∀ nm idx, (idxMap.insert s.name ents.size).get? nm = some idx →
        0 < idx ∧ idx < (ents.push e).size := by
      intro nm idx hg; rw [Std.HashMap.get?_insert] at hg
      split at hg
      · injection hg with h; subst h; rw [Array.size_push]; exact ⟨hPos, Nat.lt_succ_self _⟩
      · have hm := hMap nm idx hg; rw [Array.size_push]; exact ⟨hm.1, Nat.lt_succ_of_lt hm.2⟩
    have hRestNul : ∀ t ∈ rest, hasNulByte t.name = false :=
      fun t ht => hNul t (List.mem_cons_of_mem _ ht)
    have ⟨r1, r2, r3, r4, r5, r6, r7⟩ :=
      ih st' (ents.push e) (idxMap.insert s.name ents.size)
        (by rw [Array.size_push]; exact Nat.zero_lt_succ _)
        (by rw [Array.size_push]; exact Nat.le_succ_of_le hBase)
        hwf' hEnts' hMap' hRestNul hRestNodup
    have ⟨tl2, htl2⟩ := buildIndexedSymsLoop_grow mkEnt rest st' (ents.push e)
      (idxMap.insert s.name ents.size) hwf' hRestNul
    refine ⟨r1, by rw [Array.size_push] at r2; exact Nat.le_of_lt r2,
      fun i hi => by
        rw [r3 i (by rw [Array.size_push]; exact Nat.lt_succ_of_lt hi),
          arr_getElem!_push_lt _ _ hi],
      r4, r5, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | htl
      · have hltSz : ents.size < (ents.push e).size := by
          rw [Array.size_push]; exact Nat.lt_succ_self _
        have hAt : (buildIndexedSymsLoop mkEnt rest st' (ents.push e)
            (idxMap.insert t.name ents.size)).2.1[ents.size]! = e := by
          rw [r3 ents.size hltSz, arr_getElem!_push_eq]
        refine ⟨ents.size, off, Nat.le_refl _, Nat.lt_of_lt_of_le hltSz r2,
          r7 t.name ents.size (by rw [Std.HashMap.get?_insert]; simp) hNotInRest, hAt, ?_⟩
        rw [hAt, hName, htl2]; exact hasCStrAt_append hcstr
      · rcases r6 t htl with ⟨idx, off', hge', hlt', hget', hent', hcstr'⟩
        exact ⟨idx, off', by rw [Array.size_push] at hge'; exact Nat.le_of_succ_le hge',
          hlt', hget', hent', hcstr'⟩
    · intro nm idx hg hnm
      have hne : s.name ≠ nm := fun heq => hnm (by simp [heq])
      refine r7 nm idx ?_ (fun hm => hnm (List.mem_cons_of_mem _ hm))
      rw [Std.HashMap.get?_insert]
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact hg
private theorem symMatchesDefAt_mkLocal {hasRodata : Bool} {s : ElfSymDef} (off : Nat)
    (hDef : s.isDefined = true) (hGlob : s.isGlobal = false) :
    SymMatchesDefAt hasRodata s (mkLocalSymEntry hasRodata s off) := by
  unfold SymMatchesDefAt mkLocalSymEntry symBind symType
  simp only [hDef, hGlob, Bool.not_false, Bool.and_self, ↓reduceIte]
  cases hf : s.isFunc <;> cases hr : s.inRodata <;> cases hdrr : s.inDataRelRo <;>
    cases hh : s.isHidden <;> simp [symDefType, hDef, hf, hr, hdrr] <;> decide
private theorem symMatchesDefAt_mkGlobal {hasRodata : Bool} {s : ElfSymDef} (off : Nat)
    (hlgf : (s.isDefined && !s.isGlobal) = false) :
    SymMatchesDefAt hasRodata s (mkGlobalSymEntry hasRodata s off) := by
  unfold SymMatchesDefAt mkGlobalSymEntry symBind symType
  simp only [hlgf, Bool.false_eq_true, ↓reduceIte]
  cases hf : s.isFunc <;> cases hr : s.inRodata <;> cases hdrr : s.inDataRelRo <;>
    cases hd : s.isDefined <;> cases hh : s.isHidden <;>
    simp [symDefType, hf, hr, hdrr, hd] <;> decide
/-- Complete structural soundness of `buildSymTab`. -/
theorem buildSymTab_sound (inp : Elf64Input) (entries : Array SymEntry) (shInfo : Nat)
    (strtab : StrTab) (idxMap : Std.HashMap String Nat)
    (h : buildSymTab inp = .ok (entries, shInfo, strtab, idxMap)) :
    StrTabWf strtab ∧
    0 < shInfo ∧ shInfo ≤ entries.size ∧
    entries[0]! = { stName := 0, stInfo := 0, stOther := 0, stShndx := 0,
                    stValue := 0, stSize := 0 } ∧
    (∀ i, i < shInfo → symBind entries[i]!.stInfo = 0) ∧
    (∀ i, shInfo ≤ i → i < entries.size → symBind entries[i]!.stInfo = 1) ∧
    (∀ i, i < entries.size → entries[i]!.stName < strtab.bytes.size) ∧
    (∀ nm idx, idxMap.get? nm = some idx → 0 < idx ∧ idx < entries.size) ∧
    (∀ s ∈ inp.syms, !s.name.isEmpty = true ∧ hasNulByte s.name = false ∧
      ∃ idx < entries.size, idxMap.get? s.name = some idx ∧
        ((s.isDefined && !s.isGlobal) = true → idx < shInfo) ∧
        ((s.isDefined && !s.isGlobal) = false → shInfo ≤ idx) ∧
        SymMatchesDefAt (!inp.rodata.isEmpty) s entries[idx]! ∧
        HasCStrAt strtab.bytes entries[idx]!.stName s.name) ∧
    (∀ r ∈ inp.relocs, validateRelocMach inp.mach r.kind = .ok () ∧
      r.kind.isAbs64 = false ∧ !r.sym.isEmpty = true ∧ hasNulByte r.sym = false ∧
      ∃ idx, 0 < idx ∧ idx < entries.size ∧ idxMap.get? r.sym = some idx ∧
        HasCStrAt strtab.bytes entries[idx]!.stName r.sym) ∧
    (∀ r ∈ inp.dataRelRoRelocs, validateRelocMach inp.mach r.kind = .ok () ∧
      r.kind.isAbs64 = true ∧ !r.sym.isEmpty = true ∧ hasNulByte r.sym = false ∧
      ∃ idx, 0 < idx ∧ idx < entries.size ∧ idxMap.get? r.sym = some idx ∧
        HasCStrAt strtab.bytes entries[idx]!.stName r.sym) ∧
    (∀ ms ∈ inp.mapSyms,
      ms.name.isEmpty = false ∧ hasNulByte ms.name = false ∧ ms.textOff ≤ inp.text.size) ∧
    (∀ s ∈ inp.syms, s.inRodata = true →
      inp.rodata.isEmpty = false ∧ s.isDefined = true ∧ s.isFunc = false ∧
      s.inDataRelRo = false ∧ s.textOff + s.size ≤ inp.rodata.size) ∧
    (∀ s ∈ inp.syms, s.inDataRelRo = true →
      inp.dataRelRo.isEmpty = false ∧ s.isDefined = true ∧ s.isFunc = false ∧
      s.inRodata = false ∧ s.textOff + s.size ≤ inp.dataRelRo.size) ∧
    (∀ s ∈ inp.syms,
      s.isDefined = true → s.inRodata = false → s.inDataRelRo = false →
      s.textOff + s.size ≤ inp.text.size) ∧
    entries.size < 4294967296 ∧ strtab.bytes.size < 4294967296 := by
  unfold buildSymTab at h
  refine jp_ite_throw h fun hsn h => jp_ite_throw h fun hrn h =>
    jp_ite_throw h fun hdrn h => jp_ite_throw h fun hmn h => ?_
  have hSymNul : ∀ s ∈ inp.syms, hasNulByte s.name = false := fun s hs =>
    Bool.eq_false_iff.mpr fun ht =>
      Bool.false_ne_true (hsn.symm.trans (List.any_eq_true.mpr ⟨s, hs, ht⟩))
  have hRelNul : ∀ r ∈ inp.relocs, hasNulByte r.sym = false := fun r hr =>
    Bool.eq_false_iff.mpr fun ht =>
      Bool.false_ne_true (hrn.symm.trans (List.any_eq_true.mpr ⟨r, hr, ht⟩))
  have hDRelNul : ∀ r ∈ inp.dataRelRoRelocs, hasNulByte r.sym = false := fun r hr =>
    Bool.eq_false_iff.mpr fun ht =>
      Bool.false_ne_true (hdrn.symm.trans (List.any_eq_true.mpr ⟨r, hr, ht⟩))
  have hMapOk : ∀ ms ∈ inp.mapSyms,
      ms.name.isEmpty = false ∧ hasNulByte ms.name = false ∧ ms.textOff ≤ inp.text.size := by
    intro ms hms
    refine ⟨Bool.eq_false_iff.mpr fun ht =>
        Bool.false_ne_true (hmn.symm.trans (List.any_eq_true.mpr ⟨ms, hms, by simp [ht]⟩)),
      Bool.eq_false_iff.mpr fun ht =>
        Bool.false_ne_true (hmn.symm.trans (List.any_eq_true.mpr ⟨ms, hms, by simp [ht]⟩)),
      Nat.le_of_not_lt fun hgt =>
        Bool.false_ne_true (hmn.symm.trans (List.any_eq_true.mpr ⟨ms, hms, by simp [hgt]⟩))⟩
  let hasRodata := !inp.rodata.isEmpty
  let hasDataRelRo := !inp.dataRelRo.isEmpty
  refine ex_bind_eq (forIn_loop1_eq hasRodata hasDataRelRo inp.text.size inp.rodata.size
    inp.dataRelRo.size inp.syms {} [] []) h fun p1 hl1 h => ?_
  rcases p1 with ⟨seen1, loc, glob1⟩
  refine ex_bind_eq (forIn_loopTextRelocs_eq inp.mach inp.relocs seen1 glob1) h fun p2 hl2 h => ?_
  rcases p2 with ⟨seen2, glob2⟩
  refine ex_bind_eq (forIn_loopRelRoRelocs_eq inp.mach inp.dataRelRoRelocs seen2 glob2) h
    fun p3 hl3 h => ?_
  rcases p3 with ⟨seen3, glob3⟩
  extract_lets _ _ _ _ jpE at h
  have h := jp_ite1_plain h
  dsimp (config := { zeta := false }) only [jpE] at h
  let initEnts : Array SymEntry :=
    if inp.emitTextSectionSym = true then
      #[{ stName := 0, stInfo := 0, stOther := 0, stShndx := 0, stValue := 0, stSize := 0 }].push
        { stName := 0, stInfo := 3, stOther := 0, stShndx := 1, stValue := 0, stSize := 0 }
    else
      #[{ stName := 0, stInfo := 0, stOther := 0, stShndx := 0, stValue := 0, stSize := 0 }]
  refine ex_bind_ok_val (forIn_mapSyms_eq inp.mapSyms StrTab.empty initEnts) h fun r1 hr1 h => ?_
  rcases r1 with ⟨stM, entsM⟩
  refine ex_bind_ok_val (forIn_localSyms_eq hasRodata loc stM entsM {}) h fun r2 hr2 h => ?_
  rcases r2 with ⟨stL, entsL, mapL⟩
  refine ex_bind_ok_val (forIn_globalSyms_eq hasRodata glob3 stL entsL mapL) h fun r3 hr3 h => ?_
  rcases r3 with ⟨stG, entsG, mapG⟩
  refine jp_ite_throw h fun hU32F h => ?_
  have hU32P : entsG.size < 4294967296 ∧ stG.bytes.size < 4294967296 := by
    have hp := Bool.or_eq_false_iff.mp hU32F
    exact ⟨Nat.lt_of_not_le (of_decide_eq_false hp.1), Nat.lt_of_not_le (of_decide_eq_false hp.2)⟩
  have hEqFinal := Except.ok.inj h
  simp only [Prod.mk.injEq] at hEqFinal
  rcases hEqFinal with ⟨rfl, rfl, rfl, rfl⟩
  have ⟨hSeen1, hNodup1, hLoc1, _, hSyms1, _, _, hLocNul1, hGlobNul1⟩ :=
    buildSymLoop1_inv hasRodata hasDataRelRo inp.text.size inp.rodata.size inp.dataRelRo.size
      inp.syms {} seen1 [] [] loc glob1
      (fun x => by simp) List.nodup_nil (fun _ hm => by cases hm) (fun _ hm => by cases hm)
      hSymNul (fun _ hm => by cases hm) (fun _ hm => by cases hm) hl1
  have ⟨hSeen2, hNodup2, hGlobSub12, hGlobNul2, hRels2⟩ :=
    buildSymLoopRelocs_inv inp.mach false inp.relocs loc seen1 seen2 glob1 glob2
      hSeen1 hNodup1 hRelNul hGlobNul1 hl2
  have ⟨_, hNodup3, hGlobSub23, hGlobNul3, hRels3⟩ :=
    buildSymLoopRelocs_inv inp.mach true inp.dataRelRoRelocs loc seen2 seen3 glob2 glob3
      hSeen2 hNodup2 hDRelNul hGlobNul2 hl3
  have hLocNodup : (loc.map (·.name)).Nodup := (List.nodup_append.mp hNodup3).1
  have hGlobNodup : (glob3.map (·.name)).Nodup := (List.nodup_append.mp hNodup3).2.1
  have hDisj : ∀ nm, nm ∈ loc.map (·.name) → nm ∉ glob3.map (·.name) :=
    fun nm hl hg => (List.nodup_append.mp hNodup3).2.2 nm hl nm hg rfl
  have hInitSz : 0 < initEnts.size := by
    cases hts : inp.emitTextSectionSym <;> simp [initEnts, hts]
  have hInit0 : initEnts[0]! =
      { stName := 0, stInfo := 0, stOther := 0, stShndx := 0, stValue := 0, stSize := 0 } := by
    cases hts : inp.emitTextSectionSym <;> simp [initEnts, hts]
  have hInitLocal : ∀ i, i < initEnts.size → symBind initEnts[i]!.stInfo = 0 ∧
      initEnts[i]!.stName < StrTab.empty.bytes.size := by
    have hStSz : 0 < StrTab.empty.bytes.size := strTab_empty_wf.1
    cases hts : inp.emitTextSectionSym <;> intro i hi <;> simp [initEnts, hts] at hi
    · subst hi; exact ⟨by simp [initEnts, hts, symBind], by simpa [initEnts, hts] using hStSz⟩
    · cases i with
      | zero => exact ⟨by simp [initEnts, hts, symBind], by simpa [initEnts, hts] using hStSz⟩
      | succ i' =>
        cases i' with
        | zero => exact ⟨by simp [initEnts, hts, symBind], by simpa [initEnts, hts] using hStSz⟩
        | succ k =>
          exact absurd hi (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))
  have hMapInv := buildMapSymsLoop_inv inp.mapSyms StrTab.empty initEnts
    strTab_empty_wf hInitLocal (fun ms hms => (hMapOk ms hms).2.1)
  rw [← hr1] at hMapInv; rcases hMapInv with ⟨hwfM, hSzM, hPresM, hLocM⟩
  have hPosM : 0 < entsM.size := Nat.lt_of_lt_of_le hInitSz hSzM
  have hLocInv := buildIndexedSymsLoop_inv (mkLocalSymEntry hasRodata) 0 (fun _ _ => rfl)
    (fun s _ => by
      unfold symBind mkLocalSymEntry symDefType; dsimp only
      cases s.isDefined <;> cases s.isFunc <;> cases s.inRodata <;> cases s.inDataRelRo <;> decide)
    loc stM entsM {} 0 hPosM (Nat.zero_le _) hwfM
    (fun i hi => ⟨(hLocM i hi).2, fun _ => (hLocM i hi).1⟩)
    (fun _ _ hg => by simp at hg) hLocNul1 hLocNodup
  rw [← hr2] at hLocInv; rcases hLocInv with ⟨hwfL, hSzL, hPresL, hLocL, hMapL, hSymsL, _⟩
  have hPosL : 0 < entsL.size := Nat.lt_of_lt_of_le hPosM hSzL
  have hGlobInv := buildIndexedSymsLoop_inv (mkGlobalSymEntry hasRodata) 1 (fun _ _ => rfl)
    (fun s _ => by
      unfold symBind mkGlobalSymEntry symDefType; dsimp only
      cases s.isDefined <;> cases s.isFunc <;> cases s.inRodata <;> cases s.inDataRelRo <;> decide)
    glob3 stL entsL mapL entsL.size hPosL (Nat.le_refl _) hwfL
    (fun i hi => ⟨(hLocL i hi).1, fun hge => absurd hi (Nat.not_lt.mpr hge)⟩)
    hMapL hGlobNul3 hGlobNodup
  rw [← hr3] at hGlobInv
  rcases hGlobInv with ⟨hwfG, hSzG, hPresG, hEntsG, hMapG, hSymsG, hPresIdxG⟩
  have hGrowG := buildIndexedSymsLoop_grow (mkGlobalSymEntry hasRodata) glob3 stL entsL mapL
    hwfL hGlobNul3
  rw [← hr3] at hGrowG; rcases hGrowG with ⟨tlG, htlG⟩
  have hLookupMem : ∀ nm, nm ∈ loc.map (·.name) ++ glob3.map (·.name) →
      ∃ idx, 0 < idx ∧ idx < entsG.size ∧ mapG.get? nm = some idx ∧
        HasCStrAt stG.bytes entsG[idx]!.stName nm := by
    intro nm hmem
    rcases List.mem_append.mp hmem with hml | hmg
    · rcases List.mem_map.mp hml with ⟨s, hsl, rfl⟩
      rcases hSymsL s hsl with ⟨idx, _, hgeM, hidxL, hgetL, _, hcstrL⟩
      refine ⟨idx, Nat.lt_of_lt_of_le hPosM hgeM, Nat.lt_of_lt_of_le hidxL hSzG,
        hPresIdxG s.name idx hgetL (hDisj s.name hml), ?_⟩
      rw [hPresG idx hidxL, htlG]; exact hasCStrAt_append hcstrL
    · rcases List.mem_map.mp hmg with ⟨s, hsg, rfl⟩
      rcases hSymsG s hsg with ⟨idx, _, hge, hlt, hgetG, _, hcstrG⟩
      exact ⟨idx, Nat.lt_of_lt_of_le hPosL hge, hlt, hgetG, hcstrG⟩
  refine ⟨hwfG, hPosL, hSzG, ?_,
    fun i hi => by rw [hPresG i hi]; exact (hLocL i hi).2 (Nat.zero_le _),
    fun i hge hlt => (hEntsG i hlt).2 hge,
    fun i hlt => (hEntsG i hlt).1, hMapG, ?_, ?_, ?_, hMapOk,
    fun s hs hro => by
      have ht := (hSyms1 s hs).2.2.1 hro
      exact ⟨by simpa [hasRodata] using ht.1, ht.2.1, ht.2.2.1, (hSyms1 s hs).2.1 hro, ht.2.2.2⟩,
    fun s hs hdrr => by
      have ht := (hSyms1 s hs).2.2.2.1 hdrr
      have hnr : s.inRodata = false :=
        Bool.eq_false_iff.mpr fun hro =>
          Bool.false_ne_true (((hSyms1 s hs).2.1 hro).symm.trans hdrr)
      exact ⟨by simpa [hasDataRelRo] using ht.1, ht.2.1, ht.2.2.1, hnr, ht.2.2.2⟩,
    fun s hs hd hnr hnd => (hSyms1 s hs).2.2.2.2.1 hd hnr hnd,
    hU32P.1, hU32P.2⟩
  · rw [hPresG 0 hPosL, hPresL 0 hPosM, hPresM 0 hInitSz, hInit0]
  · intro s hs
    have ⟨hne, _, _, _, _, hInLoc, hInGlob⟩ := hSyms1 s hs
    refine ⟨hne, hSymNul s hs, ?_⟩
    by_cases hlg : (s.isDefined && !s.isGlobal) = true
    · have hsl := hInLoc hlg
      rcases hSymsL s hsl with ⟨idx, off, _, hidxL, hgetL, hentL, hcstrL⟩
      have ⟨hsDef, hsGlob⟩ := hLoc1 s hsl
      refine ⟨idx, Nat.lt_of_lt_of_le hidxL hSzG,
        hPresIdxG s.name idx hgetL (hDisj s.name (List.mem_map.mpr ⟨s, hsl, rfl⟩)),
        fun _ => hidxL, fun hf => absurd hlg (by simp [hf]), ?_, ?_⟩
      · rw [hPresG idx hidxL, hentL]; exact symMatchesDefAt_mkLocal off hsDef hsGlob
      · rw [hPresG idx hidxL, htlG]; exact hasCStrAt_append hcstrL
    · have hlgf := Bool.eq_false_iff.mpr hlg
      have hsg := hGlobSub23 s (hGlobSub12 s (hInGlob hlgf))
      rcases hSymsG s hsg with ⟨idx, off, hge, hlt, hgetG, hentG, hcG⟩
      exact ⟨idx, hlt, hgetG, fun ht => absurd ht hlg, fun _ => hge,
        hentG ▸ symMatchesDefAt_mkGlobal off hlgf, hcG⟩
  · intro r hr
    have ⟨hv, habs, hne, hmem⟩ := hRels2 r hr
    have hmem3 : r.sym ∈ loc.map (·.name) ++ glob3.map (·.name) := by
      rcases List.mem_append.mp hmem with hl | hg
      · exact List.mem_append_left _ hl
      · rcases List.mem_map.mp hg with ⟨s, hs, hnm⟩
        exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hGlobSub23 s hs, hnm⟩)
    exact ⟨hv, habs, hne, hRelNul r hr, hLookupMem r.sym hmem3⟩
  · intro r hr
    have ⟨hv, habs, hne, hmem⟩ := hRels3 r hr
    exact ⟨hv, habs, hne, hDRelNul r hr, hLookupMem r.sym hmem⟩
/-! ## 2. Serialization Loop Lemmas (`.rela.text`, `.rela.data.rel.ro`, `.symtab`, `shdrs`) -/
private def serializeRelasLoop (slotBytes secSize : Nat) (idxMap : Std.HashMap String Nat)
    (relocs : List ElfReloc) (acc : ByteArray) : Except String ByteArray :=
  match relocs with
  | [] => .ok acc
  | r :: rest =>
    if r.offset + slotBytes > secSize then
      .error (if slotBytes == 4 then
          s!"Elf64: reloc slot [{r.offset}, {r.offset + 4}) exceeds .text size {secSize}"
        else s!"Elf64: relro reloc slot [{r.offset}, {r.offset + 8}) exceeds .data.rel.ro size")
    else
      match idxMap.get? r.sym with
      | none => .error s!"Elf64: missing symbol index for '{r.sym}'"
      | some symIdx =>
        let rInfo : UInt64 := (UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode r.kind)
        let acc' := acc
          |> (pushU64LE · (UInt64.ofNat r.offset))
          |> (pushU64LE · rInfo)
          |> (pushI64LE · r.addend)
        serializeRelasLoop slotBytes secSize idxMap rest acc'
private theorem forIn_relas_text_eq (textSize : Nat) (idxMap : Std.HashMap String Nat)
    (relocs : List ElfReloc) (acc : ByteArray) :
    (forIn (m := Except String) relocs acc fun r __s =>
      if r.offset + 4 > textSize then do
        throw s!"Elf64: reloc slot [{r.offset}, {r.offset + 4}) exceeds .text size {textSize}"
        match idxMap.get? r.sym with
        | some symIdx =>
          pure (ForInStep.yield (pushI64LE (pushU64LE (pushU64LE __s (UInt64.ofNat r.offset))
            (UInt64.ofNat symIdx <<< 32 ||| UInt64.ofNat (relocTypeCode r.kind))) r.addend))
        | _ => do
          throw s!"Elf64: missing symbol index for '{r.sym}'"
          pure (ForInStep.yield __s)
      else
        match idxMap.get? r.sym with
        | some symIdx =>
          pure (ForInStep.yield (pushI64LE (pushU64LE (pushU64LE __s (UInt64.ofNat r.offset))
            (UInt64.ofNat symIdx <<< 32 ||| UInt64.ofNat (relocTypeCode r.kind))) r.addend))
        | _ => do
          throw s!"Elf64: missing symbol index for '{r.sym}'"
          pure (ForInStep.yield __s)) =
      serializeRelasLoop 4 textSize idxMap relocs acc := by
  induction relocs generalizing acc with
  | nil => rfl
  | cons r rest ih =>
    rw [List.forIn_cons]
    simp only [serializeRelasLoop]
    by_cases ho : r.offset + 4 > textSize
    · simp [ho, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · simp only [ho, ↓reduceIte]
      cases hg : idxMap.get? r.sym with
      | none => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      | some symIdx => simp only [pure, Except.pure, bind, Except.bind]; exact ih _
private theorem forIn_relas_relro_eq (relroSize : Nat) (idxMap : Std.HashMap String Nat)
    (relocs : List ElfReloc) (acc : ByteArray) :
    (forIn (m := Except String) relocs acc fun r __s =>
      if r.offset + 8 > relroSize then do
        throw s!"Elf64: relro reloc slot [{r.offset}, {r.offset + 8}) exceeds .data.rel.ro size"
        match idxMap.get? r.sym with
        | some symIdx =>
          pure (ForInStep.yield (pushI64LE (pushU64LE (pushU64LE __s (UInt64.ofNat r.offset))
            (UInt64.ofNat symIdx <<< 32 ||| UInt64.ofNat (relocTypeCode r.kind))) r.addend))
        | _ => do
          throw s!"Elf64: missing symbol index for '{r.sym}'"
          pure (ForInStep.yield __s)
      else
        match idxMap.get? r.sym with
        | some symIdx =>
          pure (ForInStep.yield (pushI64LE (pushU64LE (pushU64LE __s (UInt64.ofNat r.offset))
            (UInt64.ofNat symIdx <<< 32 ||| UInt64.ofNat (relocTypeCode r.kind))) r.addend))
        | _ => do
          throw s!"Elf64: missing symbol index for '{r.sym}'"
          pure (ForInStep.yield __s)) =
      serializeRelasLoop 8 relroSize idxMap relocs acc := by
  induction relocs generalizing acc with
  | nil => rfl
  | cons r rest ih =>
    rw [List.forIn_cons]
    simp only [serializeRelasLoop]
    by_cases ho : r.offset + 8 > relroSize
    · simp [ho, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · simp only [ho, ↓reduceIte]
      cases hg : idxMap.get? r.sym with
      | none => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      | some symIdx => simp only [pure, Except.pure, bind, Except.bind]; exact ih _
private theorem serializeRelasLoop_sound (slotBytes secSize : Nat)
    (idxMap : Std.HashMap String Nat) (relocs : List ElfReloc) (acc out : ByteArray)
    (h : serializeRelasLoop slotBytes secSize idxMap relocs acc = .ok out) :
    ∃ tail, out = acc ++ tail ∧ tail.size = 24 * relocs.length ∧
      ∀ (j : Nat) (hj : j < relocs.length),
        let r := relocs[j]
        r.offset + slotBytes ≤ secSize ∧
        ∃ symIdx, idxMap.get? r.sym = some symIdx ∧
          let rInfo : UInt64 :=
            (UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode r.kind)
          RelaEntryAt tail (24 * j) (UInt64.ofNat r.offset) rInfo r.addend := by
  induction relocs generalizing acc with
  | nil =>
    simp only [serializeRelasLoop, Except.ok.injEq] at h
    subst h
    exact ⟨ByteArray.empty, (ba_append_empty _).symm, rfl, fun j hj => by simp at hj⟩
  | cons r rest ih =>
    simp only [serializeRelasLoop] at h
    by_cases ho : r.offset + slotBytes > secSize
    · simp [ho] at h
    · simp only [ho, ↓reduceIte] at h
      cases hg : idxMap.get? r.sym with
      | none => simp only [hg] at h; cases h
      | some symIdx =>
        simp only [hg] at h
        let rInfo : UInt64 := (UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode r.kind)
        let entry := encodeRelaEntry (UInt64.ofNat r.offset) rInfo r.addend
        have hstep : pushI64LE (pushU64LE (pushU64LE acc (UInt64.ofNat r.offset)) rInfo)
            r.addend = acc ++ entry := by
          unfold entry encodeRelaEntry; dsimp only
          rw [pushU64LE_eq_append acc, pushU64LE_eq_append (acc ++ _),
            pushI64LE_eq_append (_ ++ _),
            pushU64LE_eq_append (pushU64LE ByteArray.empty _),
            pushI64LE_eq_append (_ ++ _)]
          simp only [ba_append_assoc]
        rw [hstep] at h
        rcases ih (acc ++ entry) h with ⟨tail, hout, htsz, hrest⟩
        have hesz : entry.size = 24 := encodeRelaEntry_size _ _ _
        refine ⟨entry ++ tail, by rw [hout, ba_append_assoc], ?_, ?_⟩
        · rw [ba_size_append, hesz, htsz, List.length_cons, Nat.mul_succ, Nat.add_comm]
        · intro j hj
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero]
            refine ⟨Nat.le_of_not_lt ho, symIdx, hg,
              by rw [ba_size_append, hesz, Nat.mul_zero, Nat.zero_add]; exact Nat.le_add_right 24 _,
              ?_⟩
            have h24 : 24 ≤ entry.size := by rw [hesz]; exact Nat.le_refl 24
            rw [Nat.mul_zero, Nat.zero_add, ba_extract_append_left h24]
            simpa [hesz] using ba_extract_self entry
          | succ j' =>
            have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
            have ⟨ho', sym', hg', hre⟩ := hrest j' hj'
            refine ⟨ho', sym', hg', ?_⟩
            rcases hre with ⟨hsz', hext'⟩
            refine ⟨by rw [ba_size_append, hesz, Nat.mul_succ, Nat.add_comm 24 tail.size,
              Nat.add_right_comm]; exact Nat.add_le_add_right hsz' 24, ?_⟩
            have hge : entry.size ≤ 24 * (j' + 1) := by rw [hesz]; exact nat_add_mul_ge 24 j'
            rw [ba_extract_append_right hge, hesz, nat_stride_sub, nat_stride_add_sub]
            exact hext'
private def serializeRecordsLoop {α : Type} (pushFn : ByteArray → α → ByteArray)
    (xs : List α) (acc : ByteArray) : ByteArray :=
  match xs with
  | [] => acc
  | x :: rest => serializeRecordsLoop pushFn rest (pushFn acc x)
private theorem forIn_records_eq {α : Type} (pushFn : ByteArray → α → ByteArray)
    (arr : Array α) (acc : ByteArray) :
    (forIn (m := Except String) arr acc fun x b => pure (ForInStep.yield (pushFn b x))) =
      .ok (serializeRecordsLoop pushFn arr.toList acc) := by
  have hlist : ∀ (xs : List α) (a : ByteArray),
      (forIn (m := Except String) xs a fun x b => pure (ForInStep.yield (pushFn b x))) =
        .ok (serializeRecordsLoop pushFn xs a) := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro a; rw [List.forIn_cons]
      simp only [serializeRecordsLoop, pure, Except.pure, bind, Except.bind]; exact ih _
  rw [← Array.forIn_toList]; exact hlist arr.toList acc
private theorem serializeRecordsLoop_sound {α : Type} (pushFn : ByteArray → α → ByteArray)
    (stride : Nat) (hApp : ∀ b x, pushFn b x = b ++ pushFn ByteArray.empty x)
    (hSz : ∀ x, (pushFn ByteArray.empty x).size = stride)
    (xs : List α) (acc : ByteArray) :
    ∃ tail, serializeRecordsLoop pushFn xs acc = acc ++ tail ∧
      tail.size = stride * xs.length ∧
      ∀ (i : Nat) (hi : i < xs.length),
        stride * i + stride ≤ tail.size ∧
        tail.extract (stride * i) (stride * i + stride) = pushFn ByteArray.empty xs[i] := by
  induction xs generalizing acc with
  | nil => exact ⟨ByteArray.empty, (ba_append_empty _).symm, rfl, fun _ hi => by simp at hi⟩
  | cons x rest ih =>
    simp only [serializeRecordsLoop, hApp acc x]
    rcases ih (acc ++ pushFn ByteArray.empty x) with ⟨tail, hout, htsz, hrest⟩
    have hxsz := hSz x
    refine ⟨pushFn ByteArray.empty x ++ tail, by rw [hout, ba_append_assoc],
      by rw [ba_size_append, hxsz, htsz, List.length_cons, Nat.mul_succ, Nat.add_comm],
      fun i hi => ?_⟩
    cases i with
    | zero =>
      refine ⟨by rw [ba_size_append, hxsz, Nat.mul_zero, Nat.zero_add]
                 exact Nat.le_add_right _ _, ?_⟩
      have hst : stride ≤ (pushFn ByteArray.empty x).size := by rw [hxsz]; exact Nat.le_refl stride
      rw [Nat.mul_zero, Nat.zero_add, ba_extract_append_left hst]
      simpa [hxsz] using ba_extract_self (pushFn ByteArray.empty x)
    | succ i' =>
      rcases hrest i' (Nat.lt_of_succ_lt_succ hi) with ⟨hsz', hext'⟩
      refine ⟨by rw [ba_size_append, hxsz, Nat.mul_succ, Nat.add_comm stride tail.size,
        Nat.add_right_comm]; exact Nat.add_le_add_right hsz' stride, ?_⟩
      have hge : (pushFn ByteArray.empty x).size ≤ stride * (i' + 1) := by
        rw [hxsz]; exact nat_add_mul_ge stride i'
      rw [ba_extract_append_right hge, hxsz, nat_stride_sub, nat_stride_add_sub]
      exact hext'
private theorem forIn_syms_eq (ents : Array SymEntry) (acc : ByteArray) :
    (forIn (m := Except String) ents acc fun e symBytes =>
      pure (ForInStep.yield (pushSymEntry symBytes e))) =
      .ok (serializeRecordsLoop pushSymEntry ents.toList acc) :=
  forIn_records_eq pushSymEntry ents acc
private theorem forIn_shdrs_eq (shdrs : Array Shdr) (acc : ByteArray) :
    (forIn (m := Except String) shdrs acc fun sh body =>
      pure (ForInStep.yield (pushShdr body sh))) =
      .ok (serializeRecordsLoop pushShdr shdrs.toList acc) :=
  forIn_records_eq pushShdr shdrs acc
/-! ## 3. Master ELF64 `ET_REL` Soundness Witness & Theorems -/
/-- Complete verified layout record for an ELF64 `ET_REL` object emitted by `serializeElf64`. -/
structure Elf64SoundWitness (inp : Elf64Input) (elf : ByteArray) where
  shnum : Nat
  shstrtabIdx : Nat
  shoff : Nat
  rodataOff : Nat
  relaOff : Nat
  symOff : Nat
  strOff : Nat
  shstrOff : Nat
  dataRelRoOff : Nat
  relaRelRoOff : Nat
  symEntries : Array SymEntry
  symShInfo : Nat
  strtabBytes : ByteArray
  shstrBytes : ByteArray
  shdrs : Array Shdr
  /-- Section count (`7`/`8` base + optional `.data.rel.ro` + optional `.rela.data.rel.ro`). -/
  shnum_eq :
    shnum = (if inp.rodata.isEmpty then 7 else 8) +
      (if inp.dataRelRo.isEmpty then 0 else 1) +
      (if inp.dataRelRoRelocs.isEmpty then 0 else 1)
  shstrtabIdx_eq : shstrtabIdx = if inp.rodata.isEmpty then 6 else 7
  shdrs_size : shdrs.size = shnum
  /-- Exact 8-byte-aligned section header table terminating `elf`. -/
  shoff_align : shoff % 8 = 0
  elf_size : elf.size = shoff + 64 * shnum
  /-- Exact ELF64 `ET_REL` header at `[0, 64)`. -/
  ehdr_ident : elf.extract 0 16 = elf64Ident
  ehdr_type : readU16LE elf 16 = 1
  ehdr_mach : readU16LE elf 18 = elfMachineCode inp.mach
  ehdr_version : readU32LE elf 20 = 1
  ehdr_entry : readU64LE elf 24 = 0
  ehdr_phoff : readU64LE elf 32 = 0
  ehdr_shoff : readU64LE elf 40 = UInt64.ofNat shoff
  ehdr_ehsize : readU16LE elf 52 = 64
  ehdr_phentsize : readU16LE elf 54 = 0
  ehdr_phnum : readU16LE elf 56 = 0
  ehdr_shentsize : readU16LE elf 58 = 64
  ehdr_shnum : readU16LE elf 60 = shnum
  ehdr_shstrndx : readU16LE elf 62 = shstrtabIdx
  /-- Exact `.text` byte embedding at `[64, 64 + inp.text.size)` and validated `.text` alignment. -/
  text_align_pow2 : isPow2Nat inp.textAlign = true
  text_align_le_64 : inp.textAlign ≤ 64
  text_off_align : 64 % inp.textAlign = 0
  text_bounds : 64 + inp.text.size ≤ shoff
  text_exact : elf.extract 64 (64 + inp.text.size) = inp.text
  /-- Optional `.rodata` (`shdrs[2]`): power-of-2 alignment, read-only `SHF_ALLOC`, verbatim. -/
  rodata_align_pow2 : inp.rodata.isEmpty = false → isPow2Nat inp.rodataAlign = true
  rodata_bounds :
    inp.rodata.isEmpty = false →
    64 + inp.text.size ≤ rodataOff ∧ rodataOff + inp.rodata.size ≤ relaOff
  rodata_off_align : inp.rodata.isEmpty = false → rodataOff % max 8 inp.rodataAlign = 0
  rodata_exact :
    inp.rodata.isEmpty = false → elf.extract rodataOff (rodataOff + inp.rodata.size) = inp.rodata
  rodata_shdr :
    inp.rodata.isEmpty = false →
    shdrs[2]! =
      { shName := shdrs[2]!.shName, shType := 1, shFlags := 2, shAddr := 0,
        shOffset := UInt64.ofNat rodataOff, shSize := UInt64.ofNat inp.rodata.size,
        shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat (max 8 inp.rodataAlign),
        shEntSize := 0 }
  /-- Every section header `i < shnum` is serialized verbatim at `shoff + 64 * i`. -/
  shdr_at : ∀ i (hi : i < shdrs.size), ShdrAt elf (shoff + 64 * i) shdrs[i]
  /-- `.text` section header (`shdrs[1]`): `SHT_PROGBITS`, `SHF_ALLOC | SHF_EXECINSTR` (W^X). -/
  text_shdr :
    shdrs[1]! =
      { shName := shdrs[1]!.shName, shType := 1, shFlags := 6, shAddr := 0,
        shOffset := 64, shSize := UInt64.ofNat inp.text.size,
        shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat (max 1 inp.textAlign),
        shEntSize := 0 }
  /-- `.note.GNU-stack` section has `shFlags = 0` (non-executable stack) and `shSize = 0`. -/
  note_nx_stack :
    let noteIdx := if inp.rodata.isEmpty then 2 else 3
    shdrs[noteIdx]!.shType = 1 ∧ shdrs[noteIdx]!.shFlags = 0 ∧ shdrs[noteIdx]!.shSize = 0
  /-- `.rela.text` section header and exact 24-byte `Elf64_Rela` entries. -/
  rela_shdr :
    let relaIdx := (if inp.rodata.isEmpty then 2 else 3) + 1
    let symtabIdx := (if inp.rodata.isEmpty then 2 else 3) + 2
    shdrs[relaIdx]!.shType = 4 ∧
    shdrs[relaIdx]!.shFlags = 0x40 ∧
    shdrs[relaIdx]!.shOffset = UInt64.ofNat relaOff ∧
    shdrs[relaIdx]!.shSize = UInt64.ofNat (24 * inp.relocs.length) ∧
    shdrs[relaIdx]!.shLink = symtabIdx ∧
    shdrs[relaIdx]!.shInfo = 1 ∧
    shdrs[relaIdx]!.shEntSize = 24
  rela_bounds : relaOff + 24 * inp.relocs.length ≤ symOff
  rela_entries :
    ∀ (j : Nat) (hj : j < inp.relocs.length),
      let r := inp.relocs[j]
      r.offset + 4 ≤ inp.text.size ∧
      validateRelocMach inp.mach r.kind = .ok () ∧
      ∃ symIdx < symEntries.size,
        0 < symIdx ∧
        SymEntryAt elf (symOff + 24 * symIdx) symEntries[symIdx]! ∧
        HasCStrAt strtabBytes symEntries[symIdx]!.stName r.sym ∧
        let rInfo : UInt64 :=
          (UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode r.kind)
        RelaEntryAt elf (relaOff + 24 * j) (UInt64.ofNat r.offset) rInfo r.addend
  /-- `.symtab` section header, `STN_UNDEF`, `STB_LOCAL` before `STB_GLOBAL` ABI invariant. -/
  sym_shdr :
    let symtabIdx := (if inp.rodata.isEmpty then 2 else 3) + 2
    let strtabIdx := (if inp.rodata.isEmpty then 2 else 3) + 3
    shdrs[symtabIdx]!.shType = 2 ∧
    shdrs[symtabIdx]!.shOffset = UInt64.ofNat symOff ∧
    shdrs[symtabIdx]!.shSize = UInt64.ofNat (24 * symEntries.size) ∧
    shdrs[symtabIdx]!.shLink = strtabIdx ∧
    shdrs[symtabIdx]!.shInfo = symShInfo ∧
    shdrs[symtabIdx]!.shEntSize = 24
  sym_bounds : symOff + 24 * symEntries.size = strOff
  sym_shinfo_bounds : 0 < symShInfo ∧ symShInfo ≤ symEntries.size
  sym_undef0 :
    symEntries[0]! = { stName := 0, stInfo := 0, stOther := 0, stShndx := 0,
                       stValue := 0, stSize := 0 }
  sym_local_lt : ∀ i, i < symShInfo → symBind symEntries[i]!.stInfo = 0
  sym_global_ge : ∀ i, symShInfo ≤ i → i < symEntries.size → symBind symEntries[i]!.stInfo = 1
  sym_entry_at : ∀ i (hi : i < symEntries.size), SymEntryAt elf (symOff + 24 * i) symEntries[i]
  /-- `.strtab` section bytes embedded verbatim at `[strOff, strOff + strtabBytes.size)`. -/
  str_bounds : strOff + strtabBytes.size = shstrOff
  str_exact : elf.extract strOff (strOff + strtabBytes.size) = strtabBytes
  /-- Every declared `s ∈ inp.syms` appears in `.symtab` with exact fields and `.strtab` name. -/
  sym_def_present :
    ∀ s ∈ inp.syms,
      ∃ idx < symEntries.size,
        ((s.isDefined && !s.isGlobal) = true → idx < symShInfo) ∧
        ((s.isDefined && !s.isGlobal) = false → symShInfo ≤ idx) ∧
        SymMatchesDef s symEntries[idx]! ∧
        SymEntryAt elf (symOff + 24 * idx) symEntries[idx]! ∧
        HasCStrAt strtabBytes symEntries[idx]!.stName s.name
  /-- Exact `hasRodata`-indexed symbol presence (fixing `.data.rel.ro` `st_shndx = 7`/`8`). -/
  sym_def_present_at :
    ∀ s ∈ inp.syms,
      ∃ idx < symEntries.size,
        ((s.isDefined && !s.isGlobal) = true → idx < symShInfo) ∧
        ((s.isDefined && !s.isGlobal) = false → symShInfo ≤ idx) ∧
        SymMatchesDefAt (!inp.rodata.isEmpty) s symEntries[idx]! ∧
        SymEntryAt elf (symOff + 24 * idx) symEntries[idx]! ∧
        HasCStrAt strtabBytes symEntries[idx]!.stName s.name
  /-- Every `.rodata` symbol (`s.inRodata = true`) is defined, non-func, and within `.rodata`. -/
  sym_rodata_wf :
    ∀ s ∈ inp.syms, s.inRodata = true →
      inp.rodata.isEmpty = false ∧ s.isDefined = true ∧ s.isFunc = false ∧
      s.textOff + s.size ≤ inp.rodata.size
  /-- Every `.data.rel.ro` symbol (`s.inDataRelRo = true`) is defined, non-func, in-bounds. -/
  sym_dataRelRo_wf :
    ∀ s ∈ inp.syms, s.inDataRelRo = true →
      inp.dataRelRo.isEmpty = false ∧ s.isDefined = true ∧ s.isFunc = false ∧
      s.inRodata = false ∧ s.textOff + s.size ≤ inp.dataRelRo.size
  /-- Every defined `.text` symbol lies within `[0, inp.text.size]`. -/
  sym_text_wf :
    ∀ s ∈ inp.syms,
      s.isDefined = true → s.inRodata = false → s.inDataRelRo = false →
      s.textOff + s.size ≤ inp.text.size
  /-- Every mapping symbol is non-empty, NUL-free, and within `[0, inp.text.size]`. -/
  mapSyms_wf :
    ∀ ms ∈ inp.mapSyms,
      ms.name.isEmpty = false ∧ hasNulByte ms.name = false ∧ ms.textOff ≤ inp.text.size
  /-- `.symtab` entry count and `.strtab` byte length fit without 32-bit truncation. -/
  symtab_u32_bounds : symEntries.size < 4294967296 ∧ strtabBytes.size < 4294967296
  /-- Every `.rela.text` relocation targeting `s ∈ inp.syms` resolves to `s`'s `.symtab` entry. -/
  rela_sym_matches :
    ∀ (j : Nat) (hj : j < inp.relocs.length),
      ∀ s ∈ inp.syms, inp.relocs[j].sym = s.name →
      ∃ symIdx < symEntries.size,
        0 < symIdx ∧
        SymEntryAt elf (symOff + 24 * symIdx) symEntries[symIdx]! ∧
        SymMatchesDef s symEntries[symIdx]! ∧
        HasCStrAt strtabBytes symEntries[symIdx]!.stName s.name ∧
        let r := inp.relocs[j]
        let rInfo : UInt64 :=
          (UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode r.kind)
        RelaEntryAt elf (relaOff + 24 * j) (UInt64.ofNat r.offset) rInfo r.addend
  /-- Optional `.data.rel.ro` (`shdrs[dataRelRoShndx (!inp.rodata.isEmpty)]`): `SHF_WRITE |
  SHF_ALLOC` (`3`), aligned to `max 8 inp.dataRelRoAlign`, byte-exact in `elf`. -/
  dataRelRo_align_pow2 :
    inp.dataRelRo.isEmpty = false → isPow2Nat inp.dataRelRoAlign = true
  dataRelRo_bounds :
    inp.dataRelRo.isEmpty = false →
    shstrOff + shstrBytes.size ≤ dataRelRoOff ∧ dataRelRoOff + inp.dataRelRo.size ≤ shoff
  dataRelRo_off_align :
    inp.dataRelRo.isEmpty = false → dataRelRoOff % max 8 inp.dataRelRoAlign = 0
  dataRelRo_exact :
    inp.dataRelRo.isEmpty = false →
    elf.extract dataRelRoOff (dataRelRoOff + inp.dataRelRo.size) = inp.dataRelRo
  dataRelRo_shdr :
    inp.dataRelRo.isEmpty = false →
    let idx := dataRelRoShndx (!inp.rodata.isEmpty)
    shdrs[idx]! =
      { shName := shdrs[idx]!.shName, shType := 1, shFlags := 3, shAddr := 0,
        shOffset := UInt64.ofNat dataRelRoOff, shSize := UInt64.ofNat inp.dataRelRo.size,
        shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat (max 8 inp.dataRelRoAlign),
        shEntSize := 0 }
  /-- Optional `.rela.data.rel.ro` (`R_X86_64_64` / `R_AARCH64_ABS64`), 8-byte slots in bounds. -/
  relaRelRo_requires_dataRelRo :
    inp.dataRelRoRelocs.isEmpty = false → inp.dataRelRo.isEmpty = false
  relaRelRo_shdr :
    inp.dataRelRoRelocs.isEmpty = false →
    let symtabIdx := (if inp.rodata.isEmpty then 2 else 3) + 2
    let dataRelRoIdx := dataRelRoShndx (!inp.rodata.isEmpty)
    let relaRelRoIdx := dataRelRoIdx + 1
    shdrs[relaRelRoIdx]!.shType = 4 ∧
    shdrs[relaRelRoIdx]!.shFlags = 0x40 ∧
    shdrs[relaRelRoIdx]!.shOffset = UInt64.ofNat relaRelRoOff ∧
    shdrs[relaRelRoIdx]!.shSize = UInt64.ofNat (24 * inp.dataRelRoRelocs.length) ∧
    shdrs[relaRelRoIdx]!.shLink = symtabIdx ∧
    shdrs[relaRelRoIdx]!.shInfo = dataRelRoIdx ∧
    shdrs[relaRelRoIdx]!.shEntSize = 24
  relaRelRo_bounds :
    inp.dataRelRoRelocs.isEmpty = false →
    relaRelRoOff + 24 * inp.dataRelRoRelocs.length ≤ shoff
  relaRelRo_entries :
    ∀ (j : Nat) (hj : j < inp.dataRelRoRelocs.length),
      let r := inp.dataRelRoRelocs[j]
      r.offset + 8 ≤ inp.dataRelRo.size ∧
      validateRelocMach inp.mach r.kind = .ok () ∧
      r.kind.isAbs64 = true ∧
      ∃ symIdx < symEntries.size,
        0 < symIdx ∧
        SymEntryAt elf (symOff + 24 * symIdx) symEntries[symIdx]! ∧
        HasCStrAt strtabBytes symEntries[symIdx]!.stName r.sym ∧
        let rInfo : UInt64 :=
          (UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode r.kind)
        RelaEntryAt elf (relaRelRoOff + 24 * j) (UInt64.ofNat r.offset) rInfo r.addend
  relaRelRo_sym_matches :
    ∀ (j : Nat) (hj : j < inp.dataRelRoRelocs.length),
      ∀ s ∈ inp.syms, inp.dataRelRoRelocs[j].sym = s.name →
      ∃ symIdx < symEntries.size,
        0 < symIdx ∧
        SymEntryAt elf (symOff + 24 * symIdx) symEntries[symIdx]! ∧
        SymMatchesDefAt (!inp.rodata.isEmpty) s symEntries[symIdx]! ∧
        HasCStrAt strtabBytes symEntries[symIdx]!.stName s.name ∧
        let r := inp.dataRelRoRelocs[j]
        let rInfo : UInt64 :=
          (UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode r.kind)
        RelaEntryAt elf (relaRelRoOff + 24 * j) (UInt64.ofNat r.offset) rInfo r.addend
  /-- `.shstrtab` embedded verbatim and resolves all section names. -/
  shstr_bounds : shstrOff + shstrBytes.size ≤ shoff
  shstr_exact : elf.extract shstrOff (shstrOff + shstrBytes.size) = shstrBytes
  shstr_text_name : HasCStrAt shstrBytes shdrs[1]!.shName ".text"
  shstr_rodata_name : inp.rodata.isEmpty = false → HasCStrAt shstrBytes shdrs[2]!.shName ".rodata"
  shstr_note_name :
    let noteIdx := if inp.rodata.isEmpty then 2 else 3
    HasCStrAt shstrBytes shdrs[noteIdx]!.shName ".note.GNU-stack"
  shstr_rela_name :
    let relaIdx := (if inp.rodata.isEmpty then 2 else 3) + 1
    HasCStrAt shstrBytes shdrs[relaIdx]!.shName ".rela.text"
  shstr_sym_name :
    let symtabIdx := (if inp.rodata.isEmpty then 2 else 3) + 2
    HasCStrAt shstrBytes shdrs[symtabIdx]!.shName ".symtab"
  shstr_str_name :
    let strtabIdx := (if inp.rodata.isEmpty then 2 else 3) + 3
    HasCStrAt shstrBytes shdrs[strtabIdx]!.shName ".strtab"
  shstr_shstr_name : HasCStrAt shstrBytes shdrs[shstrtabIdx]!.shName ".shstrtab"
  shstr_dataRelRo_name :
    inp.dataRelRo.isEmpty = false →
    HasCStrAt shstrBytes shdrs[dataRelRoShndx (!inp.rodata.isEmpty)]!.shName ".data.rel.ro"
  shstr_relaRelRo_name :
    inp.dataRelRoRelocs.isEmpty = false →
    HasCStrAt shstrBytes shdrs[dataRelRoShndx (!inp.rodata.isEmpty) + 1]!.shName ".rela.data.rel.ro"
private theorem shstr_names_sound (hasRodata hasDataRelRo hasRelaDataRelRo : Bool) :
    let (nmText, shstr1) := StrTab.empty.intern ".text"
    let (nmRodata, shstr2) := if hasRodata then shstr1.intern ".rodata" else (0, shstr1)
    let (nmNote, shstr3) := shstr2.intern ".note.GNU-stack"
    let (nmRela, shstr4) := shstr3.intern ".rela.text"
    let (nmSym, shstr5) := shstr4.intern ".symtab"
    let (nmStr, shstr6) := shstr5.intern ".strtab"
    let (nmShstr, shstr7) := shstr6.intern ".shstrtab"
    let (nmDataRelRo, shstr8) :=
      if hasDataRelRo then shstr7.intern ".data.rel.ro" else (0, shstr7)
    let (nmRelaRelRo, shstr9) :=
      if hasRelaDataRelRo then shstr8.intern ".rela.data.rel.ro" else (0, shstr8)
    HasCStrAt shstr9.bytes nmText ".text" ∧
    (hasRodata = true → HasCStrAt shstr9.bytes nmRodata ".rodata") ∧
    HasCStrAt shstr9.bytes nmNote ".note.GNU-stack" ∧
    HasCStrAt shstr9.bytes nmRela ".rela.text" ∧
    HasCStrAt shstr9.bytes nmSym ".symtab" ∧
    HasCStrAt shstr9.bytes nmStr ".strtab" ∧
    HasCStrAt shstr9.bytes nmShstr ".shstrtab" ∧
    (hasDataRelRo = true → HasCStrAt shstr9.bytes nmDataRelRo ".data.rel.ro") ∧
    (hasRelaDataRelRo = true → HasCStrAt shstr9.bytes nmRelaRelRo ".rela.data.rel.ro") := by
  let p1 := StrTab.empty.intern ".text"
  let p2 := if hasRodata then p1.2.intern ".rodata" else (0, p1.2)
  let p3 := p2.2.intern ".note.GNU-stack"
  let p4 := p3.2.intern ".rela.text"
  let p5 := p4.2.intern ".symtab"
  let p6 := p5.2.intern ".strtab"
  let p7 := p6.2.intern ".shstrtab"
  let p8 := if hasDataRelRo then p7.2.intern ".data.rel.ro" else (0, p7.2)
  let p9 := if hasRelaDataRelRo then p8.2.intern ".rela.data.rel.ro" else (0, p8.2)
  have ⟨hwf1, hc1, _, _⟩ := strTab_intern_sound StrTab.empty ".text" strTab_empty_wf (by decide)
  have ⟨hwf2, ⟨tl2, htl2⟩, hc2⟩ :
      StrTabWf p2.2 ∧ (∃ tl, p2.2.bytes = p1.2.bytes ++ tl) ∧
        (hasRodata = true → HasCStrAt p2.2.bytes p2.1 ".rodata") := by
    cases hasRodata with
    | false => exact ⟨hwf1, ⟨ByteArray.empty, (ba_append_empty _).symm⟩, fun h => by cases h⟩
    | true =>
      have hr := strTab_intern_sound p1.2 ".rodata" hwf1 (by decide)
      exact ⟨hr.1, hr.2.2.1, fun _ => hr.2.1⟩
  have ⟨hwf3, hc3, ⟨tl3, htl3⟩, _⟩ := strTab_intern_sound p2.2 ".note.GNU-stack" hwf2 (by decide)
  have ⟨hwf4, hc4, ⟨tl4, htl4⟩, _⟩ := strTab_intern_sound p3.2 ".rela.text" hwf3 (by decide)
  have ⟨hwf5, hc5, ⟨tl5, htl5⟩, _⟩ := strTab_intern_sound p4.2 ".symtab" hwf4 (by decide)
  have ⟨hwf6, hc6, ⟨tl6, htl6⟩, _⟩ := strTab_intern_sound p5.2 ".strtab" hwf5 (by decide)
  have ⟨hwf7, hc7, ⟨tl7, htl7⟩, _⟩ := strTab_intern_sound p6.2 ".shstrtab" hwf6 (by decide)
  have ⟨hwf8, ⟨tl8, htl8⟩, hc8⟩ :
      StrTabWf p8.2 ∧ (∃ tl, p8.2.bytes = p7.2.bytes ++ tl) ∧
        (hasDataRelRo = true → HasCStrAt p8.2.bytes p8.1 ".data.rel.ro") := by
    cases hasDataRelRo with
    | false => exact ⟨hwf7, ⟨ByteArray.empty, (ba_append_empty _).symm⟩, fun h => by cases h⟩
    | true =>
      have hr := strTab_intern_sound p7.2 ".data.rel.ro" hwf7 (by decide)
      exact ⟨hr.1, hr.2.2.1, fun _ => hr.2.1⟩
  have ⟨⟨tl9, htl9⟩, hc9⟩ :
      (∃ tl, p9.2.bytes = p8.2.bytes ++ tl) ∧
        (hasRelaDataRelRo = true → HasCStrAt p9.2.bytes p9.1 ".rela.data.rel.ro") := by
    cases hasRelaDataRelRo with
    | false => exact ⟨⟨ByteArray.empty, (ba_append_empty _).symm⟩, fun h => by cases h⟩
    | true =>
      have hr := strTab_intern_sound p8.2 ".rela.data.rel.ro" hwf8 (by decide)
      exact ⟨hr.2.2.1, fun _ => hr.2.1⟩
  change HasCStrAt p9.2.bytes p1.1 ".text" ∧
    (hasRodata = true → HasCStrAt p9.2.bytes p2.1 ".rodata") ∧
    HasCStrAt p9.2.bytes p3.1 ".note.GNU-stack" ∧ HasCStrAt p9.2.bytes p4.1 ".rela.text" ∧
    HasCStrAt p9.2.bytes p5.1 ".symtab" ∧ HasCStrAt p9.2.bytes p6.1 ".strtab" ∧
    HasCStrAt p9.2.bytes p7.1 ".shstrtab" ∧
    (hasDataRelRo = true → HasCStrAt p9.2.bytes p8.1 ".data.rel.ro") ∧
    (hasRelaDataRelRo = true → HasCStrAt p9.2.bytes p9.1 ".rela.data.rel.ro")
  have lift8 {off s} (h : HasCStrAt p7.2.bytes off s) : HasCStrAt p9.2.bytes off s := by
    rw [htl9, htl8]; exact hasCStrAt_append (hasCStrAt_append h)
  refine ⟨?_, fun hr => ?_, ?_, ?_, ?_, ?_, lift8 hc7,
    fun hd => by rw [htl9]; exact hasCStrAt_append (hc8 hd), hc9⟩
  · apply lift8; rw [htl7, htl6, htl5, htl4, htl3, htl2]
    exact hasCStrAt_append (hasCStrAt_append (hasCStrAt_append
      (hasCStrAt_append (hasCStrAt_append (hasCStrAt_append hc1)))))
  · apply lift8; rw [htl7, htl6, htl5, htl4, htl3]
    exact hasCStrAt_append (hasCStrAt_append (hasCStrAt_append
      (hasCStrAt_append (hasCStrAt_append (hc2 hr)))))
  · apply lift8; rw [htl7, htl6, htl5, htl4]
    exact hasCStrAt_append (hasCStrAt_append (hasCStrAt_append (hasCStrAt_append hc3)))
  · apply lift8; rw [htl7, htl6, htl5]
    exact hasCStrAt_append (hasCStrAt_append (hasCStrAt_append hc4))
  · apply lift8; rw [htl7, htl6]; exact hasCStrAt_append (hasCStrAt_append hc5)
  · apply lift8; rw [htl7]; exact hasCStrAt_append hc6
private theorem forIn_zeros64_except :
    (forIn (m := Except String) [:64] ByteArray.empty fun _ b =>
      pure (ForInStep.yield (b.push 0))) =
      .ok ((List.range' 0 64).foldl (fun b _ => b.push 0) ByteArray.empty) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.reduceAdd, Nat.add_one_sub_one, Nat.div_one]
  suffices ∀ (xs : List Nat) (buf : ByteArray),
      (forIn (m := Except String) xs buf fun _ b => pure (ForInStep.yield (b.push 0))) =
        .ok (xs.foldl (fun b _ => b.push 0) buf) from this _ _
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons _ rest ih =>
    intro buf
    rw [List.forIn_cons]
    simp only [pure, Except.pure, bind, Except.bind, List.foldl_cons]
    exact ih _
private theorem except_bind_ok {α β : Type} {a : α} {f : α → Except String β} :
    (Except.ok a >>= f) = f a := rfl
private theorem mod64_eq_zero_of_isPow2_le64 {a : Nat}
    (hp : isPow2Nat a = true) (hle : a ≤ 64) : 64 % a = 0 := by
  have hdec : ∀ n ≤ 64, isPow2Nat n = true → 64 % n = 0 := by decide
  exact hdec a hle hp
private def elfShdrs (hasRodata hasDataRelRo hasRelaDataRelRo : Bool)
    (inp : Elf64Input) (symShInfo : Nat) (nmText nmRodata nmNote nmRela nmSym nmStr nmShstr
      nmDataRelRo nmRelaRelRo : Nat)
    (textOff rodataOff noteOff relaOff relaSz symOff symSz strOff strSz shstrOff shstrSz
      dataRelRoOff relaRelRoOff relaRelRoSz : Nat) : Array Shdr :=
  let noteIdx := if hasRodata then 3 else 2
  let symtabIdx := noteIdx + 2
  let strtabIdx := noteIdx + 3
  let dataRelRoIdx := noteIdx + 5
  let s0 : Array Shdr := #[
    { shName := 0, shType := 0, shFlags := 0, shAddr := 0, shOffset := 0, shSize := 0,
      shLink := 0, shInfo := 0, shAddrAlign := 0, shEntSize := 0 },
    { shName := nmText, shType := 1, shFlags := 6, shAddr := 0,
      shOffset := UInt64.ofNat textOff, shSize := UInt64.ofNat inp.text.size,
      shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat (max 1 inp.textAlign),
      shEntSize := 0 }
  ]
  let s1 := if hasRodata then
    s0.push ({
      shName := nmRodata, shType := 1, shFlags := 2, shAddr := 0,
      shOffset := UInt64.ofNat rodataOff, shSize := UInt64.ofNat inp.rodata.size,
      shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat (max 8 inp.rodataAlign),
      shEntSize := 0
    })
  else s0
  let s2 := s1
    |>.push ({
      shName := nmNote, shType := 1, shFlags := 0, shAddr := 0,
      shOffset := UInt64.ofNat noteOff, shSize := 0,
      shLink := 0, shInfo := 0, shAddrAlign := 1, shEntSize := 0
    })
    |>.push ({
      shName := nmRela, shType := 4, shFlags := 0x40, shAddr := 0,
      shOffset := UInt64.ofNat relaOff, shSize := UInt64.ofNat relaSz,
      shLink := symtabIdx, shInfo := 1, shAddrAlign := 8, shEntSize := 24
    })
    |>.push ({
      shName := nmSym, shType := 2, shFlags := 0, shAddr := 0,
      shOffset := UInt64.ofNat symOff, shSize := UInt64.ofNat symSz,
      shLink := strtabIdx, shInfo := symShInfo, shAddrAlign := 8, shEntSize := 24
    })
    |>.push ({
      shName := nmStr, shType := 3, shFlags := 0, shAddr := 0,
      shOffset := UInt64.ofNat strOff, shSize := UInt64.ofNat strSz,
      shLink := 0, shInfo := 0, shAddrAlign := 1, shEntSize := 0
    })
    |>.push ({
      shName := nmShstr, shType := 3, shFlags := 0, shAddr := 0,
      shOffset := UInt64.ofNat shstrOff, shSize := UInt64.ofNat shstrSz,
      shLink := 0, shInfo := 0, shAddrAlign := 1, shEntSize := 0
    })
  let s3 := if hasDataRelRo then
    s2.push ({
      shName := nmDataRelRo, shType := 1, shFlags := 3, shAddr := 0,
      shOffset := UInt64.ofNat dataRelRoOff, shSize := UInt64.ofNat inp.dataRelRo.size,
      shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat (max 8 inp.dataRelRoAlign),
      shEntSize := 0
    })
  else s2
  if hasRelaDataRelRo then
    s3.push ({
      shName := nmRelaRelRo, shType := 4, shFlags := 0x40, shAddr := 0,
      shOffset := UInt64.ofNat relaRelRoOff, shSize := UInt64.ofNat relaRelRoSz,
      shLink := symtabIdx, shInfo := dataRelRoIdx, shAddrAlign := 8, shEntSize := 24
    })
  else s3
private theorem arr_push_if_props {α : Type} [Inhabited α] (c : Bool) (a : Array α) (x : α) :
    let a' := if c then a.push x else a
    a'.size = a.size + (if c then 1 else 0) ∧
    (∀ i, i < a.size → a'[i]! = a[i]!) ∧
    (c = true → a'[a.size]! = x) := by
  cases c with
  | false => exact ⟨rfl, fun _ _ => rfl, fun h => by cases h⟩
  | true =>
    exact ⟨Array.size_push .., fun _ hi => arr_getElem!_push_lt a x hi,
      fun _ => arr_getElem!_push_eq a x⟩
private theorem arr_push5_props {α : Type} [Inhabited α] (a : Array α) (x0 x1 x2 x3 x4 : α) :
    let a' := a.push x0 |>.push x1 |>.push x2 |>.push x3 |>.push x4
    a'.size = a.size + 5 ∧
    (∀ i, i < a.size → a'[i]! = a[i]!) ∧
    a'[a.size]! = x0 ∧ a'[a.size + 1]! = x1 ∧ a'[a.size + 2]! = x2 ∧
    a'[a.size + 3]! = x3 ∧ a'[a.size + 4]! = x4 := by
  have hs1 : (a.push x0).size = a.size + 1 := Array.size_push ..
  have hs2 : (a.push x0 |>.push x1).size = a.size + 2 := by rw [Array.size_push, hs1]
  have hs3 : (a.push x0 |>.push x1 |>.push x2).size = a.size + 3 := by rw [Array.size_push, hs2]
  have hs4 : (a.push x0 |>.push x1 |>.push x2 |>.push x3).size = a.size + 4 := by
    rw [Array.size_push, hs3]
  have hs5 : (a.push x0 |>.push x1 |>.push x2 |>.push x3 |>.push x4).size = a.size + 5 := by
    rw [Array.size_push, hs4]
  have hlt1 {i} (h : i < a.size) : i < (a.push x0).size := hs1 ▸ Nat.lt_succ_of_lt h
  have hlt2 {i} (h : i < a.size + 1) : i < (a.push x0 |>.push x1).size := hs2 ▸ Nat.lt_succ_of_lt h
  have hlt3 {i} (h : i < a.size + 2) : i < (a.push x0 |>.push x1 |>.push x2).size :=
    hs3 ▸ Nat.lt_succ_of_lt h
  have hlt4 {i} (h : i < a.size + 3) : i < (a.push x0 |>.push x1 |>.push x2 |>.push x3).size :=
    hs4 ▸ Nat.lt_succ_of_lt h
  refine ⟨hs5, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [arr_getElem!_push_lt _ x4 (hlt4 (Nat.lt_trans hi (Nat.lt_add_of_pos_right (by decide)))),
      arr_getElem!_push_lt _ x3 (hlt3 (Nat.lt_trans hi (Nat.lt_add_of_pos_right (by decide)))),
      arr_getElem!_push_lt _ x2 (hlt2 (Nat.lt_succ_of_lt hi)),
      arr_getElem!_push_lt _ x1 (hlt1 hi), arr_getElem!_push_lt _ x0 hi]
  · rw [arr_getElem!_push_lt _ x4 (hlt4 (Nat.lt_add_of_pos_right (by decide))),
      arr_getElem!_push_lt _ x3 (hlt3 (Nat.lt_add_of_pos_right (by decide))),
      arr_getElem!_push_lt _ x2 (hlt2 (Nat.lt_succ_self _)),
      arr_getElem!_push_lt _ x1 (hs1 ▸ Nat.lt_succ_self _), arr_getElem!_push_eq]
  · rw [arr_getElem!_push_lt _ x4 (hlt4 (Nat.add_lt_add_left (by decide : 1 < 3) _)),
      arr_getElem!_push_lt _ x3 (hlt3 (Nat.lt_succ_self _)),
      arr_getElem!_push_lt _ x2 (hs2 ▸ Nat.lt_succ_self _), ← hs1, arr_getElem!_push_eq]
  · rw [arr_getElem!_push_lt _ x4 (hlt4 (Nat.lt_succ_self _)),
      arr_getElem!_push_lt _ x3 (hs3 ▸ Nat.lt_succ_self _), ← hs2, arr_getElem!_push_eq]
  · rw [arr_getElem!_push_lt _ x4 (hs4 ▸ Nat.lt_succ_self _), ← hs3, arr_getElem!_push_eq]
  · rw [← hs4, arr_getElem!_push_eq]
private theorem elfShdrs_spec (hasRodata hasDataRelRo hasRelaDataRelRo : Bool)
    (inp : Elf64Input) (symShInfo nmText nmRodata nmNote nmRela nmSym nmStr nmShstr
      nmDataRelRo nmRelaRelRo textOff rodataOff noteOff relaOff relaSz symOff symSz
      strOff strSz shstrOff shstrSz dataRelRoOff relaRelRoOff relaRelRoSz : Nat) :
    let shdrs := elfShdrs hasRodata hasDataRelRo hasRelaDataRelRo inp symShInfo
      nmText nmRodata nmNote nmRela nmSym nmStr nmShstr nmDataRelRo nmRelaRelRo
      textOff rodataOff noteOff relaOff relaSz symOff symSz strOff strSz shstrOff shstrSz
      dataRelRoOff relaRelRoOff relaRelRoSz
    let noteIdx := if hasRodata then 3 else 2
    let shnum := noteIdx + 5 + (if hasDataRelRo then 1 else 0) +
      (if hasRelaDataRelRo then 1 else 0)
    shdrs.size = shnum ∧
    shdrs[1]! =
      { shName := nmText, shType := 1, shFlags := 6, shAddr := 0,
        shOffset := UInt64.ofNat textOff, shSize := UInt64.ofNat inp.text.size,
        shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat (max 1 inp.textAlign),
        shEntSize := 0 } ∧
    (hasRodata = true → shdrs[2]! =
      { shName := nmRodata, shType := 1, shFlags := 2, shAddr := 0,
        shOffset := UInt64.ofNat rodataOff, shSize := UInt64.ofNat inp.rodata.size,
        shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat (max 8 inp.rodataAlign),
        shEntSize := 0 }) ∧
    shdrs[noteIdx]! =
      { shName := nmNote, shType := 1, shFlags := 0, shAddr := 0,
        shOffset := UInt64.ofNat noteOff, shSize := 0, shLink := 0, shInfo := 0,
        shAddrAlign := 1, shEntSize := 0 } ∧
    shdrs[noteIdx + 1]! =
      { shName := nmRela, shType := 4, shFlags := 0x40, shAddr := 0,
        shOffset := UInt64.ofNat relaOff, shSize := UInt64.ofNat relaSz,
        shLink := noteIdx + 2, shInfo := 1, shAddrAlign := 8, shEntSize := 24 } ∧
    shdrs[noteIdx + 2]! =
      { shName := nmSym, shType := 2, shFlags := 0, shAddr := 0,
        shOffset := UInt64.ofNat symOff, shSize := UInt64.ofNat symSz,
        shLink := noteIdx + 3, shInfo := symShInfo, shAddrAlign := 8, shEntSize := 24 } ∧
    shdrs[noteIdx + 3]!.shName = nmStr ∧
    shdrs[noteIdx + 4]!.shName = nmShstr ∧
    (hasDataRelRo = true → shdrs[dataRelRoShndx hasRodata]! =
      { shName := nmDataRelRo, shType := 1, shFlags := 3, shAddr := 0,
        shOffset := UInt64.ofNat dataRelRoOff, shSize := UInt64.ofNat inp.dataRelRo.size,
        shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat (max 8 inp.dataRelRoAlign),
        shEntSize := 0 }) ∧
    (hasDataRelRo = true → hasRelaDataRelRo = true → shdrs[dataRelRoShndx hasRodata + 1]! =
      { shName := nmRelaRelRo, shType := 4, shFlags := 0x40, shAddr := 0,
        shOffset := UInt64.ofNat relaRelRoOff, shSize := UInt64.ofNat relaRelRoSz,
        shLink := noteIdx + 2, shInfo := noteIdx + 5, shAddrAlign := 8, shEntSize := 24 }) := by
  dsimp only [elfShdrs]
  have h1 := arr_push_if_props (α := Shdr) hasRodata
    #[{ shName := 0, shType := 0, shFlags := 0, shAddr := 0, shOffset := 0, shSize := 0,
        shLink := 0, shInfo := 0, shAddrAlign := 0, shEntSize := 0 },
      { shName := nmText, shType := 1, shFlags := 6, shAddr := 0,
        shOffset := UInt64.ofNat textOff, shSize := UInt64.ofNat inp.text.size,
        shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat (max 1 inp.textAlign),
        shEntSize := 0 }]
    { shName := nmRodata, shType := 1, shFlags := 2, shAddr := 0,
      shOffset := UInt64.ofNat rodataOff, shSize := UInt64.ofNat inp.rodata.size,
      shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat (max 8 inp.rodataAlign),
      shEntSize := 0 }
  generalize hs1Def : (if hasRodata = true then _ else _) = s1 at h1 ⊢
  rcases h1 with ⟨hs1Sz, hs1Pres, hs1Rod⟩
  have hNoteSz : s1.size = if hasRodata then 3 else 2 := by
    rw [hs1Sz]; cases hasRodata <;> rfl
  have h2 := arr_push5_props s1
    { shName := nmNote, shType := 1, shFlags := 0, shAddr := 0,
      shOffset := UInt64.ofNat noteOff, shSize := 0, shLink := 0, shInfo := 0,
      shAddrAlign := 1, shEntSize := 0 }
    { shName := nmRela, shType := 4, shFlags := 0x40, shAddr := 0,
      shOffset := UInt64.ofNat relaOff, shSize := UInt64.ofNat relaSz,
      shLink := (if hasRodata then 3 else 2) + 2, shInfo := 1, shAddrAlign := 8, shEntSize := 24 }
    { shName := nmSym, shType := 2, shFlags := 0, shAddr := 0,
      shOffset := UInt64.ofNat symOff, shSize := UInt64.ofNat symSz,
      shLink := (if hasRodata then 3 else 2) + 3, shInfo := symShInfo, shAddrAlign := 8,
      shEntSize := 24 }
    { shName := nmStr, shType := 3, shFlags := 0, shAddr := 0,
      shOffset := UInt64.ofNat strOff, shSize := UInt64.ofNat strSz,
      shLink := 0, shInfo := 0, shAddrAlign := 1, shEntSize := 0 }
    { shName := nmShstr, shType := 3, shFlags := 0, shAddr := 0,
      shOffset := UInt64.ofNat shstrOff, shSize := UInt64.ofNat shstrSz,
      shLink := 0, shInfo := 0, shAddrAlign := 1, shEntSize := 0 }
  generalize hs2Def : (s1.push _ |>.push _ |>.push _ |>.push _ |>.push _) = s2 at h2 ⊢
  rcases h2 with ⟨hs2Sz, hs2Pres, hs2Note, hs2Rela, hs2Sym, hs2Str, hs2Shstr⟩
  have h3 := arr_push_if_props hasDataRelRo s2
    { shName := nmDataRelRo, shType := 1, shFlags := 3, shAddr := 0,
      shOffset := UInt64.ofNat dataRelRoOff, shSize := UInt64.ofNat inp.dataRelRo.size,
      shLink := 0, shInfo := 0, shAddrAlign := UInt64.ofNat (max 8 inp.dataRelRoAlign),
      shEntSize := 0 }
  generalize hs3Def : (if hasDataRelRo = true then s2.push _ else s2) = s3 at h3 ⊢
  rcases h3 with ⟨hs3Sz, hs3Pres, hs3DR⟩
  have h4 := arr_push_if_props hasRelaDataRelRo s3
    { shName := nmRelaRelRo, shType := 4, shFlags := 0x40, shAddr := 0,
      shOffset := UInt64.ofNat relaRelRoOff, shSize := UInt64.ofNat relaRelRoSz,
      shLink := (if hasRodata then 3 else 2) + 2, shInfo := (if hasRodata then 3 else 2) + 5,
      shAddrAlign := 8, shEntSize := 24 }
  generalize hs4Def : (if hasRelaDataRelRo = true then s3.push _ else s3) = s4 at h4 ⊢
  rcases h4 with ⟨hs4Sz, hs4Pres, hs4RDR⟩
  have hPres24 : ∀ i, i < s2.size → s4[i]! = s2[i]! := fun i hi =>
    (hs4Pres i (hs3Sz.symm ▸ nat_lt_add_right hi)).trans (hs3Pres i hi)
  have hPres14 : ∀ i, i < s1.size → s4[i]! = s1[i]! := fun i hi =>
    (hPres24 i (hs2Sz.symm ▸ nat_lt_add_right hi)).trans (hs2Pres i hi)
  have h1LtS1 : 1 < s1.size := by rw [hNoteSz]; cases hasRodata <;> decide
  have hDRIdx : dataRelRoShndx hasRodata = s2.size := by
    rw [hs2Sz, hNoteSz]; cases hasRodata <;> rfl
  refine ⟨by rw [hs4Sz, hs3Sz, hs2Sz, hNoteSz],
    (hPres14 1 h1LtS1).trans (hs1Pres 1 (by simp)),
    fun hr => (hPres14 2 (by rw [hNoteSz, hr]; decide)).trans (hs1Rod hr),
    by have h := (hPres24 s1.size (hs2Sz ▸ Nat.lt_add_of_pos_right (by decide))).trans hs2Note
       rwa [hNoteSz] at h,
    by have h := (hPres24 (s1.size + 1) (hs2Sz ▸ Nat.add_lt_add_left (by decide) _)).trans hs2Rela
       rwa [hNoteSz] at h,
    by have h := (hPres24 (s1.size + 2) (hs2Sz ▸ Nat.add_lt_add_left (by decide) _)).trans hs2Sym
       rwa [hNoteSz] at h,
    by rw [← hNoteSz, hPres24 (s1.size + 3) (hs2Sz ▸ Nat.add_lt_add_left (by decide) _), hs2Str],
    by rw [← hNoteSz, hPres24 (s1.size + 4) (hs2Sz ▸ Nat.add_lt_add_left (by decide) _), hs2Shstr],
    fun hdr => by
      rw [hDRIdx, hs4Pres s2.size (by rw [hs3Sz, hdr]; exact Nat.lt_succ_self _), hs3DR hdr],
    fun hdr hrdr => by
      have hs3Eq : s3.size = dataRelRoShndx hasRodata + 1 := by rw [hs3Sz, hdr, hDRIdx]; rfl
      rw [← hs3Eq, hs4RDR hrdr]⟩
private theorem ba_step_l {full x a b c : ByteArray} (h1 : full = x ++ c) (h2 : x = a ++ b) :
    full = a ++ (b ++ c) := by rw [h1, h2, ba_append_assoc]
private theorem ba_cursor_step {elf pre seg rest : ByteArray} {off : Nat}
    (hEq : elf = pre ++ (seg ++ rest)) (hOff : pre.size = off) :
    elf.extract off (off + seg.size) = seg ∧
    ∃ pre', elf = pre' ++ rest ∧ pre'.size = off + seg.size :=
  ⟨by rw [← hOff]
      exact ba_extract_of_eq_mid (pre := pre) (post := rest)
        (by rw [hEq, ← ba_append_assoc]) rfl,
   pre ++ seg, by rw [hEq, ← ba_append_assoc], by rw [ba_size_append, hOff]⟩
private theorem ba_cursor_end {elf pre seg : ByteArray} {off : Nat}
    (hEq : elf = pre ++ seg) (hOff : pre.size = off) :
    elf.extract off (off + seg.size) = seg ∧ elf.size = off + seg.size :=
  ⟨by rw [← hOff]
      exact ba_extract_of_eq_mid (pre := pre) (post := ByteArray.empty)
        (by rw [hEq, ba_append_empty]) rfl,
   by rw [hEq, ba_size_append, hOff]⟩
private theorem nat_max1_of_max8 (a : Nat) : max 1 (max 8 a) = max 8 a :=
  Nat.max_eq_right (Nat.le_trans (by decide : 1 ≤ 8) (Nat.le_max_left 8 a))
private theorem serializeElf64_sound_core (inp : Elf64Input) (elf : ByteArray)
    (symEntries : Array SymEntry) (symShInfo : Nat) (strtab : StrTab)
    (idxMap : Std.HashMap String Nat) (relaTail relaRelRoTail : ByteArray)
    (hTextAlign : isPow2Nat inp.textAlign = true ∧ inp.textAlign ≤ 64)
    (hRelRoReq : inp.dataRelRoRelocs.isEmpty = false → inp.dataRelRo.isEmpty = false)
    (hRodPow2 : inp.rodata.isEmpty = false → isPow2Nat inp.rodataAlign = true)
    (hDRodPow2 : inp.dataRelRo.isEmpty = false → isPow2Nat inp.dataRelRoAlign = true)
    (hsym : buildSymTab inp = .ok (symEntries, symShInfo, strtab, idxMap))
    (hrel : serializeRelasLoop 4 inp.text.size idxMap inp.relocs ByteArray.empty = .ok relaTail)
    (hdrel : serializeRelasLoop 8 inp.dataRelRo.size idxMap inp.dataRelRoRelocs ByteArray.empty =
      .ok relaRelRoTail)
    (hBodyEq :
      let hasRodata := !inp.rodata.isEmpty
      let hasDataRelRo := !inp.dataRelRo.isEmpty
      let hasRelaDataRelRo := !inp.dataRelRoRelocs.isEmpty
      let effRodataAlign := max 8 inp.rodataAlign
      let effDataRelRoAlign := max 8 inp.dataRelRoAlign
      let noteIdx := if hasRodata then 3 else 2
      let shstrtabIdx := noteIdx + 4
      let shnum := noteIdx + 5 + (if hasDataRelRo then 1 else 0) +
        (if hasRelaDataRelRo then 1 else 0)
      let p1 := StrTab.empty.intern ".text"
      let p2 := if hasRodata then p1.2.intern ".rodata" else (0, p1.2)
      let p3 := p2.2.intern ".note.GNU-stack"
      let p4 := p3.2.intern ".rela.text"
      let p5 := p4.2.intern ".symtab"
      let p6 := p5.2.intern ".strtab"
      let p7 := p6.2.intern ".shstrtab"
      let p8 := if hasDataRelRo then p7.2.intern ".data.rel.ro" else (0, p7.2)
      let p9 := if hasRelaDataRelRo then p8.2.intern ".rela.data.rel.ro" else (0, p8.2)
      let z64 := (List.range' 0 64).foldl (fun b _ => b.push 0) ByteArray.empty
      let bText := z64 ++ inp.text
      let rodataOff := if hasRodata then (padToAlign effRodataAlign bText).size else 0
      let bRod := if hasRodata then padToAlign effRodataAlign bText ++ inp.rodata else bText
      let bRelaPre := padTo8 bRod
      let bRela := bRelaPre ++ relaTail
      let bSymPre := padTo8 bRela
      let symBytes := serializeRecordsLoop pushSymEntry symEntries.toList ByteArray.empty
      let bSym := bSymPre ++ symBytes
      let bStr := bSym ++ strtab.bytes
      let bShstr := bStr ++ p9.2.bytes
      let dataRelRoOff := if hasDataRelRo then (padToAlign effDataRelRoAlign bShstr).size else 0
      let bDR :=
        if hasDataRelRo then padToAlign effDataRelRoAlign bShstr ++ inp.dataRelRo else bShstr
      let relaRelRoOff := if hasRelaDataRelRo then (padTo8 bDR).size else 0
      let bRDR := if hasRelaDataRelRo then padTo8 bDR ++ relaRelRoTail else bDR
      let bShPre := padTo8 bRDR
      let shdrs := elfShdrs hasRodata hasDataRelRo hasRelaDataRelRo inp symShInfo
        p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 p7.1 p8.1 p9.1
        z64.size rodataOff bRod.size bRelaPre.size relaTail.size bSymPre.size symBytes.size
        bSym.size strtab.bytes.size bStr.size p9.2.bytes.size
        dataRelRoOff relaRelRoOff relaRelRoTail.size
      let bodyFull := serializeRecordsLoop pushShdr shdrs.toList bShPre
      let hdr := pushEhdr ByteArray.empty inp.mach (UInt64.ofNat bShPre.size) shnum shstrtabIdx
      hdr ++ bodyFull.extract 64 bodyFull.size = elf) :
    Nonempty (Elf64SoundWitness inp elf) := by
  let hasRodata := !inp.rodata.isEmpty
  let hasDataRelRo := !inp.dataRelRo.isEmpty
  let hasRelaDataRelRo := !inp.dataRelRoRelocs.isEmpty
  have hSymSnd := buildSymTab_sound inp symEntries symShInfo strtab idxMap hsym
  rcases hSymSnd with ⟨_, hShPos, hShLe, hUndef0, hLocLt, hGlobGe, _, hIdxBnd,
    hSymDefs, hRelSyms, hDRelSyms, hMapOk, hSymRo, hSymDRo, hSymTex, hSymEntU32, hStrU32⟩
  rcases serializeRelasLoop_sound 4 inp.text.size idxMap inp.relocs ByteArray.empty relaTail hrel
    with ⟨relaTail', hRelaEq, hRelaSz, hRelaAt⟩
  rw [ba_empty_append] at hRelaEq; subst hRelaEq
  rcases serializeRelasLoop_sound 8 inp.dataRelRo.size idxMap inp.dataRelRoRelocs ByteArray.empty
      relaRelRoTail hdrel
    with ⟨relaRelRoTail', hDRelaEq, hDRelaSz, hDRelaAt⟩
  rw [ba_empty_append] at hDRelaEq; subst hDRelaEq
  have ⟨symTail, hSymBytesEq, hSymBytesSz, hSymAt⟩ :=
    serializeRecordsLoop_sound pushSymEntry 24 pushSymEntry_eq_append
      (fun e => by simp only [pushSymEntry_size, ba_empty_size])
      symEntries.toList ByteArray.empty
  rw [ba_empty_append] at hSymBytesEq
  let z64 : ByteArray := (List.range' 0 64).foldl (fun b _ => b.push 0) ByteArray.empty
  have hz64 : z64.size = 64 := by decide
  let effRodataAlign := max 8 inp.rodataAlign
  let effDataRelRoAlign := max 8 inp.dataRelRoAlign
  let noteIdx := if hasRodata then 3 else 2
  let shstrtabIdx := noteIdx + 4
  let shnum := noteIdx + 5 + (if hasDataRelRo then 1 else 0) + (if hasRelaDataRelRo then 1 else 0)
  let p1 := StrTab.empty.intern ".text"
  let p2 := if hasRodata then p1.2.intern ".rodata" else (0, p1.2)
  let p3 := p2.2.intern ".note.GNU-stack"
  let p4 := p3.2.intern ".rela.text"
  let p5 := p4.2.intern ".symtab"
  let p6 := p5.2.intern ".strtab"
  let p7 := p6.2.intern ".shstrtab"
  let p8 := if hasDataRelRo then p7.2.intern ".data.rel.ro" else (0, p7.2)
  let p9 := if hasRelaDataRelRo then p8.2.intern ".rela.data.rel.ro" else (0, p8.2)
  let shstr := p9.2
  let bText := z64 ++ inp.text
  have hbTextSz : bText.size = 64 + inp.text.size := by rw [ba_size_append, hz64]
  let rodataOff := if hasRodata then (padToAlign effRodataAlign bText).size else 0
  rcases padToAlign_spec effRodataAlign bText with ⟨padR, _, hpadR, hRodMod⟩
  let bRod := if hasRodata then padToAlign effRodataAlign bText ++ inp.rodata else bText
  let rodSeg : ByteArray := if hasRodata then padR ++ inp.rodata else ByteArray.empty
  have hbRodEq : bRod = bText ++ rodSeg := by
    cases hhr : hasRodata <;> simp [bRod, rodSeg, hhr, hpadR, ba_append_assoc]
  rcases padTo8_spec bRod with ⟨padRela, _, hpadRela, _⟩
  let bRelaPre := padTo8 bRod; let relaOff := bRelaPre.size; let bRela := bRelaPre ++ relaTail
  rcases padTo8_spec bRela with ⟨padSym, _, hpadSym, _⟩
  let bSymPre := padTo8 bRela; let symOff := bSymPre.size; let bSym := bSymPre ++ symTail
  let strOff := bSym.size; let bStr := bSym ++ strtab.bytes
  let shstrOff := bStr.size; let bShstr := bStr ++ shstr.bytes
  rcases padToAlign_spec effDataRelRoAlign bShstr with ⟨padDR, _, hpadDR, hDRodMod⟩
  let dataRelRoOff := if hasDataRelRo then (padToAlign effDataRelRoAlign bShstr).size else 0
  let bDR : ByteArray :=
    if hasDataRelRo then padToAlign effDataRelRoAlign bShstr ++ inp.dataRelRo else bShstr
  let drSeg : ByteArray := if hasDataRelRo then padDR ++ inp.dataRelRo else ByteArray.empty
  have hbDREq : bDR = bShstr ++ drSeg := by
    cases hdr : hasDataRelRo <;> simp [bDR, drSeg, hdr, hpadDR, ba_append_assoc]
  rcases padTo8_spec bDR with ⟨padRDR, _, hpadRDR, _⟩
  let relaRelRoOff := if hasRelaDataRelRo then (padTo8 bDR).size else 0
  let bRDR : ByteArray := if hasRelaDataRelRo then padTo8 bDR ++ relaRelRoTail else bDR
  let rdrSeg : ByteArray := if hasRelaDataRelRo then padRDR ++ relaRelRoTail else ByteArray.empty
  have hbRDREq : bRDR = bDR ++ rdrSeg := by
    cases hrdr : hasRelaDataRelRo <;> simp [bRDR, rdrSeg, hrdr, hpadRDR, ba_append_assoc]
  rcases padTo8_spec bRDR with ⟨padSh, _, hpadSh, hshAlign⟩
  let bShPre := padTo8 bRDR; let shoff := bShPre.size
  let shdrs := elfShdrs hasRodata hasDataRelRo hasRelaDataRelRo inp symShInfo
    p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 p7.1 p8.1 p9.1
    z64.size rodataOff bRod.size relaOff relaTail.size symOff symTail.size
    strOff strtab.bytes.size shstrOff shstr.bytes.size
    dataRelRoOff relaRelRoOff relaRelRoTail.size
  have ⟨shTail, hShTailEq, hShTailSz, hShAt⟩ :=
    serializeRecordsLoop_sound pushShdr 64 pushShdr_eq_append
      (fun sh => by simp only [pushShdr_size, ba_empty_size]) shdrs.toList bShPre
  let hdr := pushEhdr ByteArray.empty inp.mach (UInt64.ofNat shoff) shnum shstrtabIdx
  have hBodyFull : serializeRecordsLoop pushShdr shdrs.toList bShPre =
      z64 ++ (inp.text ++ (rodSeg ++ (padRela ++ (relaTail ++ (padSym ++ (symTail ++
        (strtab.bytes ++ (shstr.bytes ++ (drSeg ++ (rdrSeg ++ (padSh ++ shTail))))))))))) :=
    ba_step_l (ba_step_l (ba_step_l (ba_step_l (ba_step_l (ba_step_l (ba_step_l (ba_step_l
      (ba_step_l (ba_step_l (ba_step_l hShTailEq hpadSh) hbRDREq) hbDREq)
      (rfl : bShstr = bStr ++ shstr.bytes)) (rfl : bStr = bSym ++ strtab.bytes))
      (rfl : bSym = bSymPre ++ symTail)) hpadSym) (rfl : bRela = bRelaPre ++ relaTail))
      hpadRela) hbRodEq) (rfl : bText = z64 ++ inp.text)
  have hElfEq : elf = hdr ++ (inp.text ++ (rodSeg ++ (padRela ++ (relaTail ++ (padSym ++
      (symTail ++ (strtab.bytes ++ (shstr.bytes ++
        (drSeg ++ (rdrSeg ++ (padSh ++ shTail))))))))))) := by
    rw [← show hdr ++ (serializeRecordsLoop pushShdr shdrs.toList bShPre).extract 64 _ = elf
        from by simpa only [hSymBytesEq] using hBodyEq,
      hBodyFull, ba_size_append, ← hz64, ba_extract_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, Nat.add_sub_cancel_left, ba_extract_self]
  have hHdrF := pushEhdr_fields inp.mach (UInt64.ofNat shoff) shnum shstrtabIdx
  have hHdrSz : hdr.size = 64 := hHdrF.1
  -- Step incrementally through the 12 post-header segments (`O(1)` per segment, `0` assoc blowup).
  obtain ⟨hTextExact, pText, hpText, hpTextSz⟩ := ba_cursor_step hElfEq hHdrSz
  have hpTextBText : pText.size = bText.size := hpTextSz.trans hbTextSz.symm
  obtain ⟨_, pRod, hpRod, hpRodSz⟩ := ba_cursor_step hpText hpTextBText
  have hpRodBRod : pRod.size = bRod.size :=
    hpRodSz.trans ((ba_size_append bText rodSeg).symm.trans (congrArg ByteArray.size hbRodEq.symm))
  obtain ⟨_, pRelaPre, hpRelaPre, hpRelaPreSz⟩ := ba_cursor_step hpRod hpRodBRod
  have hpRelaOff : pRelaPre.size = relaOff :=
    hpRelaPreSz.trans ((ba_size_append bRod padRela).symm.trans
      (congrArg ByteArray.size hpadRela.symm))
  obtain ⟨hElfRelaSlice, pRela, hpRela, hpRelaSz⟩ := ba_cursor_step hpRelaPre hpRelaOff
  have hpRelaBRela : pRela.size = bRela.size :=
    hpRelaSz.trans (ba_size_append bRelaPre relaTail).symm
  obtain ⟨_, pSymPre, hpSymPre, hpSymPreSz⟩ := ba_cursor_step hpRela hpRelaBRela
  have hpSymOff : pSymPre.size = symOff :=
    hpSymPreSz.trans ((ba_size_append bRela padSym).symm.trans
      (congrArg ByteArray.size hpadSym.symm))
  obtain ⟨hElfSymSlice, pSym, hpSym, hpSymSz⟩ := ba_cursor_step hpSymPre hpSymOff
  have hpStrOff : pSym.size = strOff := hpSymSz.trans (ba_size_append bSymPre symTail).symm
  obtain ⟨hElfStrSlice, pStr, hpStr, hpStrSz⟩ := ba_cursor_step hpSym hpStrOff
  have hpShstrOff : pStr.size = shstrOff := hpStrSz.trans (ba_size_append bSym strtab.bytes).symm
  obtain ⟨hElfShstrSlice, pShstr, hpShstr, hpShstrSz⟩ := ba_cursor_step hpStr hpShstrOff
  have hpBShstr : pShstr.size = bShstr.size :=
    hpShstrSz.trans (ba_size_append bStr shstr.bytes).symm
  obtain ⟨_, pDR, hpDR, hpDRSz⟩ := ba_cursor_step hpShstr hpBShstr
  have hpBDR : pDR.size = bDR.size :=
    hpDRSz.trans ((ba_size_append bShstr drSeg).symm.trans (congrArg ByteArray.size hbDREq.symm))
  obtain ⟨_, pRDR, hpRDR, hpRDRSz⟩ := ba_cursor_step hpDR hpBDR
  have hpBRDR : pRDR.size = bRDR.size :=
    hpRDRSz.trans ((ba_size_append bDR rdrSeg).symm.trans (congrArg ByteArray.size hbRDREq.symm))
  obtain ⟨_, pShPre, hpShPre, hpShPreSz⟩ := ba_cursor_step hpRDR hpBRDR
  have hpShoff : pShPre.size = shoff :=
    hpShPreSz.trans ((ba_size_append bRDR padSh).symm.trans (congrArg ByteArray.size hpadSh.symm))
  obtain ⟨hElfShSlice, hElfSz0⟩ := ba_cursor_end hpShPre hpShoff
  have hS := elfShdrs_spec hasRodata hasDataRelRo hasRelaDataRelRo inp symShInfo
    p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 p7.1 p8.1 p9.1 z64.size rodataOff bRod.size relaOff
    relaTail.size symOff symTail.size strOff strtab.bytes.size shstrOff shstr.bytes.size
    dataRelRoOff relaRelRoOff relaRelRoTail.size
  rcases hS with ⟨hShdrsSz, hShText, hShRod, hShNote, hShRela, hShSym, hShStrN, hShShstrN,
    hShDR, hShRDR⟩
  have hShnumEq : shnum = (if inp.rodata.isEmpty then 7 else 8) +
      (if inp.dataRelRo.isEmpty then 0 else 1) +
      (if inp.dataRelRoRelocs.isEmpty then 0 else 1) := by
    cases hro : inp.rodata.isEmpty <;> cases hdr : inp.dataRelRo.isEmpty <;>
      cases hrdr : inp.dataRelRoRelocs.isEmpty <;>
      simp [shnum, noteIdx, hasRodata, hasDataRelRo, hasRelaDataRelRo, hro, hdr, hrdr]
  have hShstrIdxEq : shstrtabIdx = if inp.rodata.isEmpty then 6 else 7 := by
    cases hro : inp.rodata.isEmpty <;> simp [shstrtabIdx, noteIdx, hasRodata, hro]
  have hShTailSz' : shTail.size = 64 * shnum := by rw [hShTailSz, Array.length_toList, hShdrsSz]
  have hElfSz : elf.size = shoff + 64 * shnum := hElfSz0.trans (congrArg (shoff + ·) hShTailSz')
  have hRelaLeSym : relaOff + relaTail.size ≤ symOff := by
    rw [← hpSymOff, hpSymPreSz, ← hpRelaBRela, hpRelaSz]; exact Nat.le_add_right _ _
  have hSymEqStr : symOff + symTail.size = strOff := hpSymSz.symm.trans hpStrOff
  have hStrEqShstr : strOff + strtab.bytes.size = shstrOff := hpStrSz.symm.trans hpShstrOff
  have hShstrLeShoff : shstrOff + shstr.bytes.size ≤ shoff := by
    rw [← hpShoff, hpShPreSz, ← hpBRDR, hpRDRSz, ← hpBDR, hpDRSz, ← hpBShstr, hpShstrSz]
    exact Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hSymLeElf : symOff + symTail.size ≤ elf.size :=
    Nat.le_trans (hSymEqStr ▸ Nat.le_trans (Nat.le_add_right _ _) (hStrEqShstr ▸
      Nat.le_trans (Nat.le_add_right _ _) hShstrLeShoff)) (hElfSz ▸ Nat.le_add_right _ _)
  have hRelaLeElf : relaOff + relaTail.size ≤ elf.size :=
    Nat.le_trans hRelaLeSym (Nat.le_trans (Nat.le_add_right _ _) hSymLeElf)
  have hTextLeRela : 64 + inp.text.size ≤ relaOff := by
    rw [← hpRelaOff, hpRelaPreSz, ← hpRodBRod, hpRodSz, ← hpTextBText, hpTextSz]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hTextLeShoff : 64 + inp.text.size ≤ shoff :=
    Nat.le_trans hTextLeRela (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hRelaLeSym
      (Nat.le_trans (Nat.le_add_right _ _) (hSymEqStr ▸ Nat.le_trans (Nat.le_add_right _ _)
        (hStrEqShstr ▸ Nat.le_trans (Nat.le_add_right _ _) hShstrLeShoff)))))
  have hShstrNames := shstr_names_sound hasRodata hasDataRelRo hasRelaDataRelRo
  have hRead16Elf (off : Nat) (ho : off + 2 ≤ 64) : readU16LE elf off = readU16LE hdr off := by
    rw [hElfEq, readU16LE_append_left (hHdrSz.symm ▸ ho)]
  have hRead32Elf (off : Nat) (ho : off + 4 ≤ 64) : readU32LE elf off = readU32LE hdr off := by
    rw [hElfEq, readU32LE_append_left (hHdrSz.symm ▸ ho)]
  have hRead64Elf (off : Nat) (ho : off + 8 ≤ 64) : readU64LE elf off = readU64LE hdr off := by
    rw [hElfEq, readU64LE_append_left (hHdrSz.symm ▸ ho)]
  have hSymEntryAt : ∀ i (hi : i < symEntries.size),
      SymEntryAt elf (symOff + 24 * i) symEntries[i] := fun i hi => by
    rcases hSymAt i (by simpa using hi) with ⟨hsz', hext'⟩
    exact ba_extract_entry_of_slice hElfSymSlice hSymLeElf hsz' hext'
  have hShnumLt : shnum < 65536 := by
    rw [hShnumEq]; cases inp.rodata.isEmpty <;> cases inp.dataRelRo.isEmpty <;>
      cases inp.dataRelRoRelocs.isEmpty <;> decide
  have hShstrLt : shstrtabIdx < 65536 := by rw [hShstrIdxEq]; cases inp.rodata.isEmpty <;> decide
  have hElfRelaRelRoSlice : inp.dataRelRoRelocs.isEmpty = false →
      elf.extract relaRelRoOff (relaRelRoOff + relaRelRoTail.size) = relaRelRoTail := fun hne => by
    have hrdr : hasRelaDataRelRo = true := by simp [hasRelaDataRelRo, hne]
    have h1 : elf = pDR ++ (padRDR ++ (relaRelRoTail ++ (padSh ++ shTail))) := by
      have h' := hpDR; dsimp only [rdrSeg] at h'
      rw [ite_eq_left hrdr, ba_append_assoc] at h'; exact h'
    obtain ⟨_, pDRPad, hpDRPad, hpDRPadSz⟩ := ba_cursor_step h1 hpBDR
    have hOffEq : pDRPad.size = relaRelRoOff := by
      rw [hpDRPadSz, ← ba_size_append, ← hpadRDR]; simp only [relaRelRoOff, hrdr, ↓reduceIte]
    exact (ba_cursor_step hpDRPad hOffEq).1
  have hRelaRelRoBnd : inp.dataRelRoRelocs.isEmpty = false →
      relaRelRoOff + relaRelRoTail.size ≤ shoff := fun hne => by
    have hrdr : hasRelaDataRelRo = true := by simp [hasRelaDataRelRo, hne]
    have h1 : relaRelRoOff = bDR.size + padRDR.size := by
      simp only [relaRelRoOff, hrdr, ↓reduceIte, hpadRDR, ba_size_append]
    have h2 : shoff = bDR.size + padRDR.size + relaRelRoTail.size + padSh.size := by
      rw [← hpShoff, hpShPreSz, ← hpBRDR, hpRDRSz]
      simp only [rdrSeg, hrdr, ↓reduceIte, ba_size_append, Nat.add_assoc]
    rw [h1, h2]; exact Nat.le_add_right _ _
  have hNoteIdx : (if inp.rodata.isEmpty then 2 else 3) = noteIdx := by
    cases h0 : inp.rodata.isEmpty <;> simp [noteIdx, hasRodata, h0]
  refine ⟨{
    shnum, shstrtabIdx, shoff, rodataOff, relaOff, symOff, strOff, shstrOff,
    dataRelRoOff, relaRelRoOff, symEntries, symShInfo,
    strtabBytes := strtab.bytes, shstrBytes := shstr.bytes, shdrs,
    shnum_eq := hShnumEq, shstrtabIdx_eq := hShstrIdxEq, shdrs_size := hShdrsSz,
    shoff_align := hshAlign, elf_size := hElfSz,
    ehdr_ident := by
      rw [hElfEq, ba_extract_append_left (hHdrSz.symm ▸ (by decide : 16 ≤ 64))]; exact hHdrF.2.1,
    ehdr_type := by rw [hRead16Elf 16 (by decide)]; exact hHdrF.2.2.1,
    ehdr_mach := by rw [hRead16Elf 18 (by decide)]; exact hHdrF.2.2.2.1,
    ehdr_version := by rw [hRead32Elf 20 (by decide)]; exact hHdrF.2.2.2.2.1,
    ehdr_entry := by rw [hRead64Elf 24 (by decide)]; exact hHdrF.2.2.2.2.2.1,
    ehdr_phoff := by rw [hRead64Elf 32 (by decide)]; exact hHdrF.2.2.2.2.2.2.1,
    ehdr_shoff := by rw [hRead64Elf 40 (by decide)]; exact hHdrF.2.2.2.2.2.2.2.1,
    ehdr_ehsize := by rw [hRead16Elf 52 (by decide)]; exact hHdrF.2.2.2.2.2.2.2.2.2.1,
    ehdr_phentsize := by rw [hRead16Elf 54 (by decide)]; exact hHdrF.2.2.2.2.2.2.2.2.2.2.1,
    ehdr_phnum := by rw [hRead16Elf 56 (by decide)]; exact hHdrF.2.2.2.2.2.2.2.2.2.2.2.1,
    ehdr_shentsize := by rw [hRead16Elf 58 (by decide)]; exact hHdrF.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ehdr_shnum := by
      rw [hRead16Elf 60 (by decide), hHdrF.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact Nat.mod_eq_of_lt hShnumLt,
    ehdr_shstrndx := by
      rw [hRead16Elf 62 (by decide), hHdrF.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      exact Nat.mod_eq_of_lt hShstrLt,
    text_align_pow2 := hTextAlign.1, text_align_le_64 := hTextAlign.2,
    text_off_align := mod64_eq_zero_of_isPow2_le64 hTextAlign.1 hTextAlign.2,
    text_bounds := hTextLeShoff, text_exact := hTextExact,
    rodata_align_pow2 := hRodPow2,
    rodata_bounds := fun hne => by
      have hro : hasRodata = true := by simp [hasRodata, hne]
      have h1 : rodataOff = 64 + inp.text.size + padR.size := by
        simp only [rodataOff, hro, ↓reduceIte, hpadR, ba_size_append, hbTextSz]
      have h2 : relaOff = 64 + inp.text.size + padR.size + inp.rodata.size + padRela.size := by
        rw [← hpRelaOff, hpRelaPreSz, ← hpRodBRod, hpRodSz]
        simp only [rodSeg, hro, ↓reduceIte, ba_size_append, hbTextSz, Nat.add_assoc]
      exact ⟨by rw [h1]; exact Nat.le_add_right _ _, by rw [h1, h2]; exact Nat.le_add_right _ _⟩,
    rodata_off_align := fun hne => by
      have hro : hasRodata = true := by simp [hasRodata, hne]
      dsimp only [rodataOff]; rw [ite_eq_left hro]
      simpa only [effRodataAlign, nat_max1_of_max8] using hRodMod,
    rodata_exact := fun hne => by
      have hro : hasRodata = true := by simp [hasRodata, hne]
      have h1 : elf = pText ++ (padR ++ (inp.rodata ++ (padRela ++ (relaTail ++ (padSym ++
          (symTail ++ (strtab.bytes ++ (shstr.bytes ++
            (drSeg ++ (rdrSeg ++ (padSh ++ shTail))))))))))) := by
        have h' := hpText; dsimp only [rodSeg] at h'
        rw [ite_eq_left hro, ba_append_assoc] at h'; exact h'
      obtain ⟨_, pTextPad, hpTP, hpTPSz⟩ := ba_cursor_step h1 hpTextBText
      have hOffEq : pTextPad.size = rodataOff := by
        rw [hpTPSz, ← ba_size_append, ← hpadR]; simp only [rodataOff, hro, ↓reduceIte]
      exact (ba_cursor_step hpTP hOffEq).1,
    rodata_shdr := fun hne => by
      have hro : hasRodata = true := by simp [hasRodata, hne]
      rw [hShRod hro],
    shdr_at := fun i hi => by
      rcases hShAt i (by simpa using hi) with ⟨hsz', hext'⟩
      exact ba_extract_entry_of_slice hElfShSlice (hElfSz0 ▸ Nat.le_refl _) hsz' hext',
    text_shdr := by rw [hShText, hz64]; rfl,
    note_nx_stack := by dsimp only; rw [hNoteIdx, hShNote]; exact ⟨rfl, rfl, rfl⟩,
    rela_shdr := by
      dsimp only; rw [hNoteIdx, hShRela, hRelaSz]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rela_bounds := hRelaSz ▸ hRelaLeSym,
    rela_entries := fun j hj => by
      have ⟨ho, symIdx, hg, hsz', hext'⟩ := hRelaAt j hj
      have ⟨hvm, _, _, _, idx', hpos', hlt', hg', hcstr'⟩ :=
        hRelSyms inp.relocs[j] (List.getElem_mem hj)
      cases Option.some.inj (hg.symm.trans hg')
      have heqEnt : symEntries[symIdx]! = symEntries[symIdx] := by simp [hlt']
      exact ⟨ho, hvm, symIdx, hlt', hpos', heqEnt ▸ hSymEntryAt symIdx hlt', hcstr',
        ba_extract_entry_of_slice hElfRelaSlice hRelaLeElf hsz' hext'⟩,
    sym_shdr := by
      dsimp only; rw [hNoteIdx, hShSym, hSymBytesSz]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    sym_bounds := by rw [← hSymEqStr, hSymBytesSz]; simp,
    sym_shinfo_bounds := ⟨hShPos, hShLe⟩, sym_undef0 := hUndef0,
    sym_local_lt := hLocLt, sym_global_ge := hGlobGe, sym_entry_at := hSymEntryAt,
    str_bounds := hStrEqShstr, str_exact := hElfStrSlice,
    sym_def_present := fun s hs => by
      rcases hSymDefs s hs with ⟨_, _, idx, hlt, _, hLocIdx, hGlobIdx, hMatch, hCStr⟩
      have heq : symEntries[idx]! = symEntries[idx] := by simp [hlt]
      exact ⟨idx, hlt, hLocIdx, hGlobIdx, ⟨!inp.rodata.isEmpty, hMatch⟩,
        heq ▸ hSymEntryAt idx hlt, hCStr⟩,
    sym_def_present_at := fun s hs => by
      rcases hSymDefs s hs with ⟨_, _, idx, hlt, _, hLocIdx, hGlobIdx, hMatch, hCStr⟩
      have heq : symEntries[idx]! = symEntries[idx] := by simp [hlt]
      exact ⟨idx, hlt, hLocIdx, hGlobIdx, hMatch, heq ▸ hSymEntryAt idx hlt, hCStr⟩,
    sym_rodata_wf := fun s hs hro =>
      let ⟨a, b, c, _, d⟩ := hSymRo s hs hro; ⟨a, b, c, d⟩,
    sym_dataRelRo_wf := hSymDRo, sym_text_wf := hSymTex, mapSyms_wf := hMapOk,
    symtab_u32_bounds := ⟨hSymEntU32, hStrU32⟩,
    rela_sym_matches := fun j hj s hs heq => by
      have ⟨_, symIdx, hg, hsz', hext'⟩ := hRelaAt j hj
      have ⟨_, _, idxS, hltS, hgS, _, _, hMatch, hCStrS⟩ := hSymDefs s hs
      have hpos := (hIdxBnd s.name idxS hgS).1
      rw [heq] at hg; cases Option.some.inj (hg.symm.trans hgS)
      have heqEnt : symEntries[symIdx]! = symEntries[symIdx] := by simp [hltS]
      exact ⟨symIdx, hltS, hpos, heqEnt ▸ hSymEntryAt symIdx hltS,
        ⟨!inp.rodata.isEmpty, hMatch⟩, hCStrS,
        ba_extract_entry_of_slice hElfRelaSlice hRelaLeElf hsz' hext'⟩,
    dataRelRo_align_pow2 := hDRodPow2,
    dataRelRo_bounds := fun hne => by
      have hdr : hasDataRelRo = true := by simp [hasDataRelRo, hne]
      have h1 : dataRelRoOff = shstrOff + shstr.bytes.size + padDR.size := by
        simp only [dataRelRoOff, hdr, ↓reduceIte, hpadDR, ba_size_append, ← hpBShstr, hpShstrSz]
      have h2 : shoff = shstrOff + shstr.bytes.size + padDR.size + inp.dataRelRo.size +
          rdrSeg.size + padSh.size := by
        rw [← hpShoff, hpShPreSz, ← hpBRDR, hpRDRSz, ← hpBDR, hpDRSz, ← hpBShstr, hpShstrSz]
        simp only [drSeg, hdr, ↓reduceIte, ba_size_append, Nat.add_assoc]
      exact ⟨by rw [h1]; exact Nat.le_add_right _ _, by
        rw [h1, h2]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩,
    dataRelRo_off_align := fun hne => by
      have hdr : hasDataRelRo = true := by simp [hasDataRelRo, hne]
      dsimp only [dataRelRoOff]; rw [ite_eq_left hdr]
      simpa only [effDataRelRoAlign, nat_max1_of_max8] using hDRodMod,
    dataRelRo_exact := fun hne => by
      have hhDR : hasDataRelRo = true := by simp [hasDataRelRo, hne]
      have h1 : elf = pShstr ++ (padDR ++ (inp.dataRelRo ++ (rdrSeg ++ (padSh ++ shTail)))) := by
        have h' := hpShstr; dsimp only [drSeg] at h'
        rw [ite_eq_left hhDR, ba_append_assoc] at h'; exact h'
      obtain ⟨_, pShPad, hpSP, hpSPSz⟩ := ba_cursor_step h1 hpBShstr
      have hOffEq : pShPad.size = dataRelRoOff := by
        rw [hpSPSz, ← ba_size_append, ← hpadDR]; simp only [dataRelRoOff, hhDR, ↓reduceIte]
      exact (ba_cursor_step hpSP hOffEq).1,
    dataRelRo_shdr := fun hne => by
      have hdr : hasDataRelRo = true := by simp [hasDataRelRo, hne]
      dsimp only; rw [show dataRelRoShndx (!inp.rodata.isEmpty) = dataRelRoShndx hasRodata from rfl,
        hShDR hdr],
    relaRelRo_requires_dataRelRo := hRelRoReq,
    relaRelRo_shdr := fun hne => by
      have hrdr : hasRelaDataRelRo = true := by simp [hasRelaDataRelRo, hne]
      have hdr : hasDataRelRo = true := by simp [hasDataRelRo, hRelRoReq hne]
      have hDRNote : noteIdx + 5 = dataRelRoShndx (!inp.rodata.isEmpty) := by
        cases h0 : inp.rodata.isEmpty <;> simp [noteIdx, hasRodata, dataRelRoShndx, h0]
      dsimp only; rw [show dataRelRoShndx (!inp.rodata.isEmpty) = dataRelRoShndx hasRodata from rfl,
        hShRDR hdr hrdr, hDRelaSz, hNoteIdx, hDRNote]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    relaRelRo_bounds := fun hne => hDRelaSz ▸ hRelaRelRoBnd hne,
    relaRelRo_entries := fun j hj => by
      have hne : inp.dataRelRoRelocs.isEmpty = false := by
        cases h0 : inp.dataRelRoRelocs with | nil => simp [h0] at hj | cons _ _ => rfl
      have ⟨ho, symIdx, hg, hsz', hext'⟩ := hDRelaAt j hj
      have ⟨hvm, habs, _, _, idx', hpos', hlt', hg', hcstr'⟩ :=
        hDRelSyms inp.dataRelRoRelocs[j] (List.getElem_mem hj)
      cases Option.some.inj (hg.symm.trans hg')
      have heqEnt : symEntries[symIdx]! = symEntries[symIdx] := by simp [hlt']
      have hbnd := Nat.le_trans (hRelaRelRoBnd hne) (hElfSz ▸ Nat.le_add_right _ _)
      exact ⟨ho, hvm, habs, symIdx, hlt', hpos', heqEnt ▸ hSymEntryAt symIdx hlt',
        hcstr', ba_extract_entry_of_slice (hElfRelaRelRoSlice hne) hbnd hsz' hext'⟩,
    relaRelRo_sym_matches := fun j hj s hs heq => by
      have hne : inp.dataRelRoRelocs.isEmpty = false := by
        cases h0 : inp.dataRelRoRelocs with | nil => simp [h0] at hj | cons _ _ => rfl
      have ⟨_, symIdx, hg, hsz', hext'⟩ := hDRelaAt j hj
      have ⟨_, _, idxS, hltS, hgS, _, _, hMatch, hCStrS⟩ := hSymDefs s hs
      have hpos := (hIdxBnd s.name idxS hgS).1
      rw [heq] at hg; cases Option.some.inj (hg.symm.trans hgS)
      have heqEnt : symEntries[symIdx]! = symEntries[symIdx] := by simp [hltS]
      have hbnd := Nat.le_trans (hRelaRelRoBnd hne) (hElfSz ▸ Nat.le_add_right _ _)
      exact ⟨symIdx, hltS, hpos, heqEnt ▸ hSymEntryAt symIdx hltS, hMatch, hCStrS,
        ba_extract_entry_of_slice (hElfRelaRelRoSlice hne) hbnd hsz' hext'⟩,
    shstr_bounds := hShstrLeShoff, shstr_exact := hElfShstrSlice,
    shstr_text_name := by rw [hShText]; exact hShstrNames.1,
    shstr_rodata_name := fun hne => by
      have hhr : hasRodata = true := by simp [hasRodata, hne]
      rw [hShRod hhr]; exact hShstrNames.2.1 hhr,
    shstr_note_name := by dsimp only; rw [hNoteIdx, hShNote]; exact hShstrNames.2.2.1,
    shstr_rela_name := by dsimp only; rw [hNoteIdx, hShRela]; exact hShstrNames.2.2.2.1,
    shstr_sym_name := by dsimp only; rw [hNoteIdx, hShSym]; exact hShstrNames.2.2.2.2.1,
    shstr_str_name := by dsimp only; rw [hNoteIdx, hShStrN]; exact hShstrNames.2.2.2.2.2.1,
    shstr_shstr_name := by
      rw [show shstrtabIdx = noteIdx + 4 from rfl, hShShstrN]
      exact hShstrNames.2.2.2.2.2.2.1,
    shstr_dataRelRo_name := fun hne => by
      have hhDR : hasDataRelRo = true := by simp [hasDataRelRo, hne]
      rw [hShDR hhDR]; exact hShstrNames.2.2.2.2.2.2.2.1 hhDR,
    shstr_relaRelRo_name := fun hne => by
      have hhRDR : hasRelaDataRelRo = true := by simp [hasRelaDataRelRo, hne]
      have hhDR : hasDataRelRo = true := by simp [hasDataRelRo, hRelRoReq hne]
      rw [hShRDR hhDR hhRDR]; exact hShstrNames.2.2.2.2.2.2.2.2 hhRDR
  }⟩
/-- Master soundness theorem for `LeanQbe.T.Asm.serializeElf64` (`<= std3`, `0` `sorry`). -/
theorem serializeElf64_sound (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) :
    Nonempty (Elf64SoundWitness inp elf) := by
  unfold serializeElf64 at h
  refine ex_bind_elim h fun _ htal h => ?_
  have hTextAlign : isPow2Nat inp.textAlign = true ∧ inp.textAlign ≤ 64 := by
    unfold validateTextAlign at htal
    obtain ⟨hbad, _⟩ := ex_ite_err htal
    have hp := Bool.or_eq_false_iff.mp hbad
    exact ⟨bool_of_not_false hp.1, Nat.le_of_not_lt (of_decide_eq_false hp.2)⟩
  refine jp_ite_throw h fun hbadRelRo h => ?_
  have hRelRoReq : inp.dataRelRoRelocs.isEmpty = false → inp.dataRelRo.isEmpty = false := fun hne =>
    by cases h0 : inp.dataRelRo.isEmpty with
       | false => rfl
       | true => rw [hne, h0] at hbadRelRo; cases hbadRelRo
  refine ex_bind_elim h fun _ hral h => ex_bind_elim h fun _ hdral h => ?_
  have hRodPow2 : inp.rodata.isEmpty = false → isPow2Nat inp.rodataAlign = true := fun hhr => by
    unfold validateRodataAlign at hral; obtain ⟨hf, _⟩ := ex_ite_err hral
    rw [hhr] at hf; exact bool_of_not_false hf
  have hDRodPow2 : inp.dataRelRo.isEmpty = false → isPow2Nat inp.dataRelRoAlign = true := fun hhr =>
    by unfold validateDataRelRoAlign at hdral; obtain ⟨hf, _⟩ := ex_ite_err hdral
       rw [hhr] at hf; exact bool_of_not_false hf
  refine ex_bind_elim h fun symRes hsym h => ?_
  rcases symRes with ⟨symEntries, symShInfo, strtab, idxMap⟩
  refine ex_bind_eq (forIn_relas_text_eq inp.text.size idxMap inp.relocs ByteArray.empty) h
    fun relaTail hrel h => ?_
  refine ex_bind_eq (forIn_relas_relro_eq inp.dataRelRo.size idxMap inp.dataRelRoRelocs
    ByteArray.empty) h fun relaRelRoTail hdrel h => ?_
  refine ex_bind_ok_val (forIn_syms_eq symEntries ByteArray.empty) h fun symBytes hSymEq h => ?_
  refine jp_ite_throw h fun _ h => ?_
  extract_lets sh0 at h
  dsimp (config := { zeta := false }) only at h
  refine ex_bind_ok_val forIn_zeros64_except h fun z64 hz64Eq h => ?_
  extract_lets at h; rename_i jp1 _ _ _
  have h := jp_ite2_plain h; dsimp (config := { zeta := false }) only [jp1] at h
  extract_lets at h; rename_i jp2 _ _ _
  have h := jp_ite2_plain h; dsimp (config := { zeta := false }) only [jp2] at h
  extract_lets at h; rename_i jp3 _ _ _
  have h := jp_ite2_plain h; dsimp (config := { zeta := false }) only [jp3] at h
  extract_lets at h; rename_i jp6 jp5 jp4
  have h := jp_ite1_plain h; dsimp (config := { zeta := false }) only [jp4] at h
  have h := jp_ite1_plain h; dsimp (config := { zeta := false }) only [jp5] at h
  have h := jp_ite1_plain h; dsimp (config := { zeta := false }) only [jp6] at h
  refine ex_bind_ok_val (forIn_shdrs_eq _ _) h fun bodyFull hBodyFullEq h => ?_
  have hFinal : _ = elf := Except.ok.inj h
  rw [hBodyFullEq] at hFinal; subst hSymEq hz64Eq
  exact serializeElf64_sound_core inp elf symEntries symShInfo strtab idxMap relaTail
    relaRelRoTail hTextAlign hRelRoReq hRodPow2 hDRodPow2 hsym hrel hdrel hFinal
/-! ## 4. Direct ELF64 Soundness Corollaries -/
private theorem witness_relaOff_le_elf {inp : Elf64Input} {elf : ByteArray}
    (w : Elf64SoundWitness inp elf) : w.relaOff ≤ elf.size := by
  have h1 : w.strOff ≤ w.shoff := Nat.le_trans (Nat.le_add_right _ _)
    (w.str_bounds ▸ Nat.le_trans (Nat.le_add_right _ _) w.shstr_bounds)
  have h2 : w.symOff ≤ w.shoff := Nat.le_trans (Nat.le_add_right _ _) (w.sym_bounds ▸ h1)
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans w.rela_bounds
    (Nat.le_trans h2 (w.elf_size ▸ Nat.le_add_right _ _)))
/-- Direct `.text` byte embedding corollary: `elf.extract 64 (64 + inp.text.size) = inp.text`. -/
theorem serializeElf64_text_exact (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) :
    64 + inp.text.size ≤ elf.size ∧ elf.extract 64 (64 + inp.text.size) = inp.text := by
  obtain ⟨w⟩ := serializeElf64_sound inp elf h
  exact ⟨Nat.le_trans w.text_bounds (w.elf_size ▸ Nat.le_add_right _ _), w.text_exact⟩
/-- Direct closed-module (`inp.relocs = []`) corollary: `.rela.text` has `sh_size = 0`. -/
theorem serializeElf64_no_relocs (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (hno : inp.relocs = []) :
    ∃ w : Elf64SoundWitness inp elf,
      let relaIdx := (if inp.rodata.isEmpty then 2 else 3) + 1
      w.shdrs[relaIdx]!.shSize = 0 := by
  obtain ⟨w⟩ := serializeElf64_sound inp elf h
  refine ⟨w, ?_⟩
  have hr := w.rela_shdr.2.2.2.1
  simp only [hno, List.length_nil, Nat.mul_zero] at hr
  exact hr
/-- Direct global-function export corollary: every defined global function symbol in `inp.syms`
appears in `.symtab` (`STB_GLOBAL`, `STT_FUNC`, `st_shndx = 1`) with its NUL-terminated name. -/
theorem serializeElf64_global_func_sym (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (s : ElfSymDef)
    (hmem : s ∈ inp.syms) (hdef : s.isDefined = true)
    (hglob : s.isGlobal = true) (hfunc : s.isFunc = true) :
    ∃ (w : Elf64SoundWitness inp elf) (idx : Nat),
      w.symShInfo ≤ idx ∧ idx < w.symEntries.size ∧
      symBind w.symEntries[idx]!.stInfo = 1 ∧
      symType w.symEntries[idx]!.stInfo = 2 ∧
      w.symEntries[idx]!.stShndx = 1 ∧
      w.symEntries[idx]!.stValue = UInt64.ofNat s.textOff ∧
      w.symEntries[idx]!.stSize = UInt64.ofNat s.size ∧
      SymEntryAt elf (w.symOff + 24 * idx) w.symEntries[idx]! ∧
      HasCStrAt w.strtabBytes w.symEntries[idx]!.stName s.name := by
  obtain ⟨w⟩ := serializeElf64_sound inp elf h
  rcases w.sym_def_present_at s hmem with ⟨idx, hlt, _, hge, hmatch, hat, hcstr⟩
  have hng : (s.isDefined && !s.isGlobal) = false := by simp [hdef, hglob]
  have hnotro : s.inRodata = false :=
    Bool.eq_false_iff.mpr fun hr =>
      Bool.false_ne_true ((w.sym_rodata_wf s hmem hr).2.2.1.symm.trans hfunc)
  have hnotdr : s.inDataRelRo = false :=
    Bool.eq_false_iff.mpr fun hdr =>
      Bool.false_ne_true ((w.sym_dataRelRo_wf s hmem hdr).2.2.1.symm.trans hfunc)
  unfold SymMatchesDefAt at hmatch
  simp only [hdef, hglob, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    symDefType, symDefShndxAt, hfunc, hnotro, hnotdr] at hmatch
  exact ⟨w, idx, hge hng, hlt, hmatch.1, hmatch.2.1, hmatch.2.2.2.1,
    hmatch.2.2.2.2.1, hmatch.2.2.2.2.2, hat, hcstr⟩
/-- Direct `.rodata` section soundness corollary (`inp.rodata.isEmpty = false`). -/
theorem serializeElf64_rodata_section (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (hne : inp.rodata.isEmpty = false) :
    ∃ w : Elf64SoundWitness inp elf,
      isPow2Nat inp.rodataAlign = true ∧
      64 + inp.text.size ≤ w.rodataOff ∧
      w.rodataOff + inp.rodata.size ≤ elf.size ∧
      w.rodataOff % max 8 inp.rodataAlign = 0 ∧
      elf.extract w.rodataOff (w.rodataOff + inp.rodata.size) = inp.rodata ∧
      w.shdrs[2]!.shType = 1 ∧
      w.shdrs[2]!.shFlags = 2 ∧
      w.shdrs[2]!.shOffset = UInt64.ofNat w.rodataOff ∧
      w.shdrs[2]!.shSize = UInt64.ofNat inp.rodata.size ∧
      w.shdrs[2]!.shAddrAlign = UInt64.ofNat (max 8 inp.rodataAlign) ∧
      HasCStrAt w.shstrBytes w.shdrs[2]!.shName ".rodata" := by
  obtain ⟨w⟩ := serializeElf64_sound inp elf h
  have hb := w.rodata_bounds hne
  have hshdr := w.rodata_shdr hne
  refine ⟨w, w.rodata_align_pow2 hne, hb.1, Nat.le_trans hb.2 (witness_relaOff_le_elf w),
    w.rodata_off_align hne, w.rodata_exact hne,
    by rw [hshdr], by rw [hshdr], by rw [hshdr], by rw [hshdr], by rw [hshdr],
    w.shstr_rodata_name hne⟩
/-- Direct `.rodata` symbol export corollary. -/
theorem serializeElf64_rodata_sym (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (s : ElfSymDef)
    (hmem : s ∈ inp.syms) (hro : s.inRodata = true) :
    ∃ (w : Elf64SoundWitness inp elf) (idx : Nat),
      inp.rodata.isEmpty = false ∧
      s.isDefined = true ∧ s.isFunc = false ∧ s.textOff + s.size ≤ inp.rodata.size ∧
      (s.isGlobal = false → idx < w.symShInfo) ∧
      (s.isGlobal = true → w.symShInfo ≤ idx) ∧
      idx < w.symEntries.size ∧
      symBind w.symEntries[idx]!.stInfo = (if s.isGlobal then 1 else 0) ∧
      symType w.symEntries[idx]!.stInfo = 1 ∧
      w.symEntries[idx]!.stOther = (if s.isHidden then 2 else 0) ∧
      w.symEntries[idx]!.stShndx = 2 ∧
      w.symEntries[idx]!.stValue = UInt64.ofNat s.textOff ∧
      w.symEntries[idx]!.stSize = UInt64.ofNat s.size ∧
      SymEntryAt elf (w.symOff + 24 * idx) w.symEntries[idx]! ∧
      HasCStrAt w.strtabBytes w.symEntries[idx]!.stName s.name ∧
      elf.extract (w.rodataOff + s.textOff) (w.rodataOff + s.textOff + s.size) =
        inp.rodata.extract s.textOff (s.textOff + s.size) := by
  obtain ⟨w⟩ := serializeElf64_sound inp elf h
  have ⟨hne, hdef, hnfunc, hsz⟩ := w.sym_rodata_wf s hmem hro
  rcases w.sym_def_present_at s hmem with ⟨idx, hlt, hloc, hglob, hmatch, hat, hcstr⟩
  have hsub := ba_extract_sub (a := elf) (s1 := w.rodataOff) (e1 := w.rodataOff + inp.rodata.size)
    (s2 := s.textOff) (e2 := s.textOff + s.size) (Nat.add_le_add_left hsz _)
  rw [w.rodata_exact hne] at hsub
  have hslice : elf.extract (w.rodataOff + s.textOff) (w.rodataOff + s.textOff + s.size) =
      inp.rodata.extract s.textOff (s.textOff + s.size) := by
    rw [Nat.add_assoc, ← hsub]
  unfold SymMatchesDefAt at hmatch
  cases hg : s.isGlobal <;>
    simp only [hdef, hg, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte, symDefType, symDefShndxAt, hnfunc, hro,
      Bool.true_or] at hmatch
  · exact ⟨w, idx, hne, hdef, hnfunc, hsz, fun _ => hloc (by simp [hdef, hg]),
      fun ht => absurd ht Bool.false_ne_true,
      hlt, by simp [hmatch.1], hmatch.2.1, hmatch.2.2.1, hmatch.2.2.2.1,
      hmatch.2.2.2.2.1, hmatch.2.2.2.2.2, hat, hcstr, hslice⟩
  · exact ⟨w, idx, hne, hdef, hnfunc, hsz,
      fun hf => absurd hf.symm Bool.false_ne_true, fun _ => hglob (by simp [hdef, hg]),
      hlt, by simp [hmatch.1], hmatch.2.1, hmatch.2.2.1, hmatch.2.2.2.1,
      hmatch.2.2.2.2.1, hmatch.2.2.2.2.2, hat, hcstr, hslice⟩
/-- Direct `.data.rel.ro` section soundness corollary (`inp.dataRelRo.isEmpty = false`):
aligned at `max 8 inp.dataRelRoAlign`, `SHF_WRITE | SHF_ALLOC` (`3`), and byte-exact in `elf`. -/
theorem serializeElf64_dataRelRo_section (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (hne : inp.dataRelRo.isEmpty = false) :
    ∃ w : Elf64SoundWitness inp elf,
      let idx := dataRelRoShndx (!inp.rodata.isEmpty)
      isPow2Nat inp.dataRelRoAlign = true ∧
      w.dataRelRoOff + inp.dataRelRo.size ≤ elf.size ∧
      w.dataRelRoOff % max 8 inp.dataRelRoAlign = 0 ∧
      elf.extract w.dataRelRoOff (w.dataRelRoOff + inp.dataRelRo.size) = inp.dataRelRo ∧
      w.shdrs[idx]!.shType = 1 ∧
      w.shdrs[idx]!.shFlags = 3 ∧
      w.shdrs[idx]!.shOffset = UInt64.ofNat w.dataRelRoOff ∧
      w.shdrs[idx]!.shSize = UInt64.ofNat inp.dataRelRo.size ∧
      w.shdrs[idx]!.shAddrAlign = UInt64.ofNat (max 8 inp.dataRelRoAlign) ∧
      HasCStrAt w.shstrBytes w.shdrs[idx]!.shName ".data.rel.ro" := by
  obtain ⟨w⟩ := serializeElf64_sound inp elf h
  have hb := w.dataRelRo_bounds hne
  have hshdr := w.dataRelRo_shdr hne
  refine ⟨w, w.dataRelRo_align_pow2 hne,
    Nat.le_trans hb.2 (w.elf_size ▸ Nat.le_add_right _ _), w.dataRelRo_off_align hne,
    w.dataRelRo_exact hne, by rw [hshdr], by rw [hshdr], by rw [hshdr], by rw [hshdr],
    by rw [hshdr], w.shstr_dataRelRo_name hne⟩
/-- Direct `.data.rel.ro` symbol export corollary: every `.data.rel.ro` symbol `s ∈ inp.syms`
appears in `.symtab` (`STT_OBJECT`, `st_shndx = dataRelRoShndx (!inp.rodata.isEmpty)`) and its
byte slice in `elf` matches `inp.dataRelRo` verbatim. -/
theorem serializeElf64_dataRelRo_sym (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (s : ElfSymDef)
    (hmem : s ∈ inp.syms) (hdrr : s.inDataRelRo = true) :
    ∃ (w : Elf64SoundWitness inp elf) (idx : Nat),
      inp.dataRelRo.isEmpty = false ∧
      s.isDefined = true ∧ s.isFunc = false ∧ s.textOff + s.size ≤ inp.dataRelRo.size ∧
      idx < w.symEntries.size ∧
      symBind w.symEntries[idx]!.stInfo = (if s.isGlobal then 1 else 0) ∧
      symType w.symEntries[idx]!.stInfo = 1 ∧
      w.symEntries[idx]!.stShndx = dataRelRoShndx (!inp.rodata.isEmpty) ∧
      w.symEntries[idx]!.stValue = UInt64.ofNat s.textOff ∧
      w.symEntries[idx]!.stSize = UInt64.ofNat s.size ∧
      SymEntryAt elf (w.symOff + 24 * idx) w.symEntries[idx]! ∧
      HasCStrAt w.strtabBytes w.symEntries[idx]!.stName s.name ∧
      elf.extract (w.dataRelRoOff + s.textOff) (w.dataRelRoOff + s.textOff + s.size) =
        inp.dataRelRo.extract s.textOff (s.textOff + s.size) := by
  obtain ⟨w⟩ := serializeElf64_sound inp elf h
  have ⟨hne, hdef, hnfunc, hnr, hsz⟩ := w.sym_dataRelRo_wf s hmem hdrr
  rcases w.sym_def_present_at s hmem with ⟨idx, hlt, _, _, hmatch, hat, hcstr⟩
  have hsub := ba_extract_sub (a := elf) (s1 := w.dataRelRoOff)
    (e1 := w.dataRelRoOff + inp.dataRelRo.size) (s2 := s.textOff) (e2 := s.textOff + s.size)
    (Nat.add_le_add_left hsz _)
  rw [w.dataRelRo_exact hne] at hsub
  have hslice : elf.extract (w.dataRelRoOff + s.textOff) (w.dataRelRoOff + s.textOff + s.size) =
      inp.dataRelRo.extract s.textOff (s.textOff + s.size) := by
    rw [Nat.add_assoc, ← hsub]
  unfold SymMatchesDefAt at hmatch
  cases hg : s.isGlobal <;>
    simp only [hdef, hg, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte, symDefType, symDefShndxAt, hnfunc, hnr, hdrr,
      Bool.false_or] at hmatch
  · exact ⟨w, idx, hne, hdef, hnfunc, hsz, hlt, by simp [hmatch.1], hmatch.2.1,
      hmatch.2.2.2.1, hmatch.2.2.2.2.1, hmatch.2.2.2.2.2, hat, hcstr, hslice⟩
  · exact ⟨w, idx, hne, hdef, hnfunc, hsz, hlt, by simp [hmatch.1], hmatch.2.1,
      hmatch.2.2.2.1, hmatch.2.2.2.2.1, hmatch.2.2.2.2.2, hat, hcstr, hslice⟩
/-- Direct `.rela.data.rel.ro` relocation-to-symbol binding corollary (`R_X86_64_64` /
`R_AARCH64_ABS64`). -/
theorem serializeElf64_dataRelRo_reloc_to_sym (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (j : Nat) (hj : j < inp.dataRelRoRelocs.length)
    (s : ElfSymDef) (hs : s ∈ inp.syms) (heq : inp.dataRelRoRelocs[j].sym = s.name) :
    ∃ (w : Elf64SoundWitness inp elf) (symIdx : Nat),
      0 < symIdx ∧ symIdx < w.symEntries.size ∧
      SymEntryAt elf (w.symOff + 24 * symIdx) w.symEntries[symIdx]! ∧
      SymMatchesDefAt (!inp.rodata.isEmpty) s w.symEntries[symIdx]! ∧
      HasCStrAt w.strtabBytes w.symEntries[symIdx]!.stName s.name ∧
      RelaEntryAt elf (w.relaRelRoOff + 24 * j) (UInt64.ofNat inp.dataRelRoRelocs[j].offset)
        ((UInt64.ofNat symIdx <<< 32) |||
          UInt64.ofNat (relocTypeCode inp.dataRelRoRelocs[j].kind))
        inp.dataRelRoRelocs[j].addend := by
  obtain ⟨w⟩ := serializeElf64_sound inp elf h
  rcases w.relaRelRo_sym_matches j hj s hs heq with
    ⟨symIdx, hlt, hpos, hsymAt, hmatch, hcstr, hrela⟩
  exact ⟨w, symIdx, hpos, hlt, hsymAt, hmatch, hcstr, hrela⟩
/-- Direct `.rela.text` relocation-to-symbol binding corollary. -/
theorem serializeElf64_reloc_to_sym (inp : Elf64Input) (elf : ByteArray)
    (h : serializeElf64 inp = .ok elf) (j : Nat) (hj : j < inp.relocs.length)
    (s : ElfSymDef) (hs : s ∈ inp.syms) (heq : inp.relocs[j].sym = s.name) :
    ∃ (w : Elf64SoundWitness inp elf) (symIdx : Nat),
      0 < symIdx ∧ symIdx < w.symEntries.size ∧
      SymEntryAt elf (w.symOff + 24 * symIdx) w.symEntries[symIdx]! ∧
      SymMatchesDef s w.symEntries[symIdx]! ∧
      HasCStrAt w.strtabBytes w.symEntries[symIdx]!.stName s.name ∧
      RelaEntryAt elf (w.relaOff + 24 * j) (UInt64.ofNat inp.relocs[j].offset)
        ((UInt64.ofNat symIdx <<< 32) ||| UInt64.ofNat (relocTypeCode inp.relocs[j].kind))
        inp.relocs[j].addend := by
  obtain ⟨w⟩ := serializeElf64_sound inp elf h
  rcases w.rela_sym_matches j hj s hs heq with
    ⟨symIdx, hlt, hpos, hsymAt, hmatch, hcstr, hrela⟩
  exact ⟨w, symIdx, hpos, hlt, hsymAt, hmatch, hcstr, hrela⟩
/-- Soundness corollary for `serializeCodeBlobElf64`: exact `.text = blob.bytes`, `0` relocs,
and exported global `STT_FUNC` symbol `symName` at offset `0` with `st_size = blob.bytes.size`. -/
theorem serializeCodeBlobElf64_sound (blob : CodeBlob) (symName : String) (textAlign : Nat)
    (elf : ByteArray) (h : serializeCodeBlobElf64 blob symName textAlign = .ok elf) :
    64 + blob.bytes.size ≤ elf.size ∧
    elf.extract 64 (64 + blob.bytes.size) = blob.bytes ∧
    readU16LE elf 16 = 1 ∧
    readU16LE elf 18 = elfMachineCode blob.arch.toElfMach := by
  unfold serializeCodeBlobElf64 at h
  by_cases he : symName.isEmpty = true
  · simp [he, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hnul : hasNulByte symName = true
    · simp only [hnul, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      cases h
    · simp only [hnul, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨w⟩ := serializeElf64_sound _ elf h
      exact ⟨Nat.le_trans w.text_bounds (w.elf_size ▸ Nat.le_add_right _ _),
        w.text_exact, w.ehdr_type, w.ehdr_mach⟩
end LeanQbe.T.AsmV2.Elf64Sound
