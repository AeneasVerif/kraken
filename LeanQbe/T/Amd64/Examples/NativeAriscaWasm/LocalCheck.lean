/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck

/-!
# Chunk-Local `DirChunkOk` Validator (`NativeAriscaWasm.LocalCheck`)

For >1 MiB `Nat`-literal images, evaluating `sliceOk textNat pc bs` on every instruction allocates
a fresh ~1 MiB shifted `Nat` in Lean's kernel WHNF cache per instruction (~3.5 GiB per chunk).
`checkDirsLocal` slices `textNat` **once** per chunk into the ~7 KiB chunk literal
`chunk = natSlice textNat pc0 (pc1 - pc0)` and validates each instruction against
`sliceOk chunk (pc - pc0) bs`, then `dirChunkOk_of_local` lifts the result back to
`ImageCheck.DirChunkOk` over the full `textNat` (`<= std3`, `0` sorry, `0` unsafe).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

open Kraken LeanQbe.T.Asm LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Native

/-- Chunk-local `checkDirs`: identical to `ImageCheck.checkDirs`, except byte checks read from
the pre-sliced `chunk` at local byte offset `pc - pcBase`. -/
@[expose] public def checkDirsLocal (rc : RelaxChoices) (t : LabelTree)
    (nLabels chunk pcBase : Nat) :
    List _root_.Directive → List Nat → Nat → Nat → Nat → List (String × Nat) →
    Option (Nat × Nat × Nat × List (String × Nat))
  | [], _, pc, brIdx, li, acc => some (pc, brIdx, li, acc)
  | .label l :: rest, hints, pc, brIdx, li, acc =>
    match t.get? li with
    | some e =>
      if e.off = pc ∧ e.rank ≤ nLabels ∧ (t.get? e.rank).map (·.sorted) = some li then
        checkDirsLocal rc t nLabels chunk pcBase rest hints pc brIdx (li + 1) ((l, li) :: acc)
      else none
    | none => none
  | .byteArray a :: rest, hints, pc, brIdx, li, acc =>
    if sliceOk chunk (pc - pcBase) a.data.toList then
      checkDirsLocal rc t nLabels chunk pcBase rest hints (pc + a.data.toList.length) brIdx li acc
    else none
  | .word w e :: rest, hints, pc, brIdx, li, acc =>
    match evalWordBytesX64 w e with
    | some bs =>
      if sliceOk chunk (pc - pcBase) bs then
        checkDirsLocal rc t nLabels chunk pcBase rest hints (pc + bs.length) brIdx li acc
      else none
    | none => none
  | .instr _ :: _, [], _, _, _, _ => none
  | .instr ins :: rest, h :: hints, pc, brIdx, li, acc =>
    match instrTarget ins with
    | some sym =>
      match (if h ≤ nLabels then t.get? h else none) with
      | some e =>
        match encodeDirectiveAt rc (fun _ => some e.off) pc brIdx (.instr ins) with
        | .ok (bs, brIdx') =>
          if sliceOk chunk (pc - pcBase) bs then
            checkDirsLocal rc t nLabels chunk pcBase rest hints
              (pc + bs.length) brIdx' li ((sym, h) :: acc)
          else none
        | .error _ => none
      | none => none
    | none =>
      match encodeDirectiveAt rc (hintLookup t nLabels h) pc brIdx (.instr ins) with
      | .ok (bs, brIdx') =>
        if sliceOk chunk (pc - pcBase) bs then
          checkDirsLocal rc t nLabels chunk pcBase rest hints (pc + bs.length) brIdx' li acc
        else none
      | .error _ => none

private theorem mod_mul_div_eq (q b m : Nat) (hb : 0 < b) :
    (q % (b * m)) / b = (q / b) % m := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hbm : 0 < b * m := Nat.mul_pos hb (Nat.pos_of_ne_zero hm)
    have hlt : (q % (b * m)) / b < m :=
      (Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.mul_comm m b]; exact Nat.mod_lt q hbm)
    have hq : q = b * (m * (q / (b * m))) + q % (b * m) := by
      have h := (Nat.div_add_mod q (b * m)).symm
      rw [Nat.mul_assoc] at h
      exact h
    have hdiv : q / b = m * (q / (b * m)) + (q % (b * m)) / b := by
      have h1 := congrArg (· / b) hq
      rw [Nat.mul_add_div hb] at h1
      exact h1
    rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem natSlice_natSlice (n pcBase pcEnd pc len : Nat)
    (h1 : pcBase ≤ pc) (h2 : pc + len ≤ pcEnd) :
    natSlice (natSlice n pcBase (pcEnd - pcBase)) (pc - pcBase) len = natSlice n pc len := by
  simp only [natSlice, Nat.shiftRight_eq_div_pow]
  have hab : 8 * pcBase + 8 * (pc - pcBase) = 8 * pc := by omega
  have hd : 8 * (pcEnd - pcBase) =
      8 * (pc - pcBase) + (8 * len + (8 * (pcEnd - pcBase) - (8 * (pc - pcBase) + 8 * len))) := by
    omega
  have hpowd : 2 ^ (8 * (pcEnd - pcBase)) =
      2 ^ (8 * (pc - pcBase)) *
        (2 ^ (8 * len) * 2 ^ (8 * (pcEnd - pcBase) - (8 * (pc - pcBase) + 8 * len))) := by
    rw [congrArg (2 ^ ·) hd, Nat.pow_add, Nat.pow_add]
  have hbpos : 0 < 2 ^ (8 * (pc - pcBase)) := Nat.pow_pos (by omega)
  rw [hpowd, mod_mul_div_eq _ _ _ hbpos, Nat.mod_mul_right_mod,
    Nat.div_div_eq_div_mul, ← Nat.pow_add, hab]

private theorem sliceOk_local_eq {n chunk pcBase pcEnd pc : Nat} {bs : List UInt8}
    (h1 : pcBase ≤ pc) (h2 : pc + bs.length ≤ pcEnd)
    (hchunk : natSlice n pcBase (pcEnd - pcBase) = chunk) :
    sliceOk chunk (pc - pcBase) bs = sliceOk n pc bs := by
  simp only [sliceOk, ← hchunk, natSlice_natSlice n pcBase pcEnd pc bs.length h1 h2]

private theorem checkDirsLocal_pc_le {rc t nLabels chunk pcBase}
    {ds : List _root_.Directive} {hints : List Nat}
    {pc brIdx li : Nat} {acc : List (String × Nat)}
    {pcEnd brEnd liEnd : Nat} {accEnd : List (String × Nat)}
    (h : checkDirsLocal rc t nLabels chunk pcBase ds hints pc brIdx li acc =
      some (pcEnd, brEnd, liEnd, accEnd)) : pc ≤ pcEnd := by
  induction ds generalizing hints pc brIdx li acc with
  | nil => simp only [checkDirsLocal, Option.some.injEq, Prod.mk.injEq] at h; omega
  | cons d rest ih =>
    cases d with
    | label l =>
      simp only [checkDirsLocal] at h
      cases ht : t.get? li with
      | none => rw [ht] at h; cases h
      | some e =>
        rw [ht] at h; dsimp only at h
        split at h
        · exact ih h
        · cases h
    | byteArray a =>
      simp only [checkDirsLocal] at h
      split at h
      · have := ih h; omega
      · cases h
    | word w e =>
      simp only [checkDirsLocal] at h
      cases hw : evalWordBytesX64 w e with
      | none => rw [hw] at h; cases h
      | some bs =>
        rw [hw] at h; dsimp only at h
        split at h
        · have := ih h; omega
        · cases h
    | instr ins =>
      cases hints with
      | nil => simp only [checkDirsLocal] at h; cases h
      | cons hd tl =>
        simp only [checkDirsLocal] at h
        cases hit : instrTarget ins with
        | some sym =>
          rw [hit] at h; dsimp only at h
          cases hg : (if hd ≤ nLabels then t.get? hd else none) with
          | none => rw [hg] at h; cases h
          | some e =>
            rw [hg] at h; dsimp only at h
            cases henc : encodeDirectiveAt rc (fun _ => some e.off) pc brIdx (.instr ins) with
            | error _ => rw [henc] at h; cases h
            | ok p =>
              rw [henc] at h; dsimp only at h
              split at h
              · have := ih h; omega
              · cases h
        | none =>
          rw [hit] at h; dsimp only at h
          cases henc : encodeDirectiveAt rc (hintLookup t nLabels hd) pc brIdx (.instr ins) with
          | error _ => rw [henc] at h; cases h
          | ok p =>
            rw [henc] at h; dsimp only at h
            split at h
            · have := ih h; omega
            · cases h

/-- Lift a validated `checkDirsLocal` walk over pre-sliced `chunk = natSlice n pcBase ...` back
to `ImageCheck.checkDirs` over the full image `n`. -/
public theorem checkDirs_eq_of_local {rc t nLabels n chunk pcBase}
    {ds : List _root_.Directive} {hints : List Nat}
    {pc brIdx li : Nat} {acc : List (String × Nat)}
    {pcEnd brEnd liEnd : Nat} {accEnd : List (String × Nat)}
    (hge : pcBase ≤ pc)
    (hchunk : natSlice n pcBase (pcEnd - pcBase) = chunk)
    (hloc : checkDirsLocal rc t nLabels chunk pcBase ds hints pc brIdx li acc =
      some (pcEnd, brEnd, liEnd, accEnd)) :
    checkDirs rc t nLabels n ds hints pc brIdx li acc =
      some (pcEnd, brEnd, liEnd, accEnd) := by
  induction ds generalizing hints pc brIdx li acc with
  | nil => simpa [checkDirs, checkDirsLocal] using hloc
  | cons d rest ih =>
    cases d with
    | label l =>
      simp only [checkDirsLocal] at hloc
      simp only [checkDirs]
      cases ht : t.get? li with
      | none => rw [ht] at hloc; cases hloc
      | some e =>
        rw [ht] at hloc; dsimp only at hloc ⊢
        split at hloc
        · rename_i hc; simp only [hc]; exact ih hge hloc
        · cases hloc
    | byteArray a =>
      simp only [checkDirsLocal] at hloc
      simp only [checkDirs]
      split at hloc
      · rename_i hsl
        have hle := checkDirsLocal_pc_le hloc
        have hsl' : sliceOk n pc a.data.toList = true := by
          rw [← sliceOk_local_eq hge hle hchunk]; exact hsl
        rw [hsl']; exact ih (by omega) hloc
      · cases hloc
    | word w e =>
      simp only [checkDirsLocal] at hloc
      simp only [checkDirs]
      cases hw : evalWordBytesX64 w e with
      | none => rw [hw] at hloc; cases hloc
      | some bs =>
        rw [hw] at hloc; dsimp only at hloc ⊢
        split at hloc
        · rename_i hsl
          have hle := checkDirsLocal_pc_le hloc
          have hsl' : sliceOk n pc bs = true := by
            rw [← sliceOk_local_eq hge hle hchunk]; exact hsl
          rw [hsl']; exact ih (by omega) hloc
        · cases hloc
    | instr ins =>
      cases hints with
      | nil => simp only [checkDirsLocal] at hloc; cases hloc
      | cons hd tl =>
        simp only [checkDirsLocal] at hloc
        simp only [checkDirs]
        cases hit : instrTarget ins with
        | some sym =>
          rw [hit] at hloc; dsimp only at hloc ⊢
          cases hg : (if hd ≤ nLabels then t.get? hd else none) with
          | none => rw [hg] at hloc; cases hloc
          | some e =>
            rw [hg] at hloc; dsimp only at hloc ⊢
            cases henc : encodeDirectiveAt rc (fun _ => some e.off) pc brIdx (.instr ins) with
            | error _ => rw [henc] at hloc; cases hloc
            | ok p =>
              rw [henc] at hloc; dsimp only at hloc ⊢
              split at hloc
              · rename_i hsl
                have hle := checkDirsLocal_pc_le hloc
                have hsl' : sliceOk n pc p.1 = true := by
                  rw [← sliceOk_local_eq hge hle hchunk]; exact hsl
                rw [hsl']; exact ih (by omega) hloc
              · cases hloc
        | none =>
          rw [hit] at hloc; dsimp only at hloc ⊢
          cases henc : encodeDirectiveAt rc (hintLookup t nLabels hd) pc brIdx (.instr ins) with
          | error _ => rw [henc] at hloc; cases hloc
          | ok p =>
            rw [henc] at hloc; dsimp only at hloc ⊢
            split at hloc
            · rename_i hsl
              have hle := checkDirsLocal_pc_le hloc
              have hsl' : sliceOk n pc p.1 = true := by
                rw [← sliceOk_local_eq hge hle hchunk]; exact hsl
              rw [hsl']; exact ih (by omega) hloc
            · cases hloc

/-- Build `ImageCheck.DirChunkOk` over full image `n` by checking `natSlice n pc0 (pc1 - pc0) =
chunk` once and running `checkDirsLocal` against the ~7 KiB `chunk`. -/
public theorem dirChunkOk_of_local {rc t nLabels n chunk ds hints pc0 pc1 br0 br1 li0 li1 syms}
    (hchunk : natSlice n pc0 (pc1 - pc0) = chunk)
    (hlen : hints.length = instrCount ds)
    (hloc : checkDirsLocal rc t nLabels chunk pc0 ds hints pc0 br0 li0 [] =
      some (pc1, br1, li1, ImageWitness.expectedOf t syms)) :
    DirChunkOk rc t nLabels n ds hints pc0 pc1 br0 br1 li0 li1 syms :=
  ⟨hlen, checkDirs_eq_of_local (Nat.le_refl pc0) hchunk hloc⟩

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck
