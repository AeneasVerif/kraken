/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.NatDivKernel

/-!
# Canonical Relocated `bn_divmod` Recognizer for `Pack64` (`LeanQbe.T.FastInterp.Pack64NatDiv`)

M1-clean (0 proof imports) relocation-invariant recognizer and decidable structural validator
(`checkBnDivModCanon`) matching the compiled, slot-allocated, fused 85-instruction `bn_divmod`
leaf bytecode slice at any function entry PC `info.entry`.

Used by `Pack64.packProg` and `Pack64.checkPacked` to attach `natDivOpcode` (`129`) to verified
`bn_divmod` functions automatically, with `Pack64NatDivLemmas` proving exact `VMStepRel` /
`PackStateRel` soundness against `natDivModBankStep` (`<= std3`, zero kernel `compile`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-- Relocate any intra-function jump/branch target in `ins` by adding `entry`. -/
@[expose] public def relocInstr (entry : UInt32) : Instr → Instr
  | .jmp t => .jmp (entry + t)
  | .jnz c t => .jnz c (entry + t)
  | .jeq a b t => .jeq a b (entry + t)
  | .jne a b t => .jne a b (entry + t)
  | .jult a b t => .jult a b (entry + t)
  | .juge a b t => .juge a b (entry + t)
  | .jeqI a v t => .jeqI a v (entry + t)
  | .jneI a v t => .jneI a v (entry + t)
  | .jtst a v t => .jtst a v (entry + t)
  | .jntst a v t => .jntst a v (entry + t)
  | .jvgt b i t => .jvgt b i (entry + t)
  | .jvge b i t => .jvge b i (entry + t)
  | .jsgt8 a t => .jsgt8 a (entry + t)
  | .jslt8 a t => .jslt8 a (entry + t)
  | .incjlt i lim t => .incjlt i lim (entry + t)
  | ins => ins

/-- Canonical 0-based 85-instruction bytecode slice for `bn_divmod` (compiled from `rtC0CoreMod`
with `bn_zero` and `bn_cmp_fixed` inlined, followed by `slotAlloc` + `fuse`, `numSlots = 17`). -/
@[expose] public def bnDivModCanonCode : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    -- [0..10]: na == 0 / nb == 0 / na == 1 && nb == 1 fast exits
    .jeqI 1 0 84,
    .jeqI 3 0 83,
    .jneI 1 1 11,
    .jneI 3 1 11,
    .ld8 0 0 m64,
    .ld8 1 2 m64,
    .udiv 2 0 1,
    .st8 2 4,
    .urem 0 0 1,
    .st8 0 5,
    .ret 0,
    -- [11..17]: zero q[0 .. na - 1]
    .jeqI 1 0 18,
    .movI 8 0,
    .shlI 9 8 3 m64,
    .addM 9 4 9 m64,
    .movI 7 0,
    .st8 7 9,
    .incjlt 8 1 13,
    -- [18..24]: zero r[0 .. nb - 1]
    .jeqI 3 0 25,
    .movI 8 0,
    .shlI 9 8 3 m64,
    .addM 9 5 9 m64,
    .movI 7 0,
    .st8 7 9,
    .incjlt 8 3 20,
    -- [25..26]: outer word-loop entry guard
    .jneI 1 0 27,
    .ret 0,
    -- [27..35]: outer word loop body (`w := w - 1; aw := a[w]; k := 64; qw := 0`) + bit extract
    .subI 1 1 1 m64,
    .shlI 16 1 3 m64,
    .addM 8 0 16 m64,
    .ld8 15 8 m64,
    .movI 11 64,
    .movI 8 0,
    .subI 11 11 1 m64,
    .lshr 9 15 11 64,
    .andI 9 9 1,
    -- [36..45]: shift-left r[0 .. nb - 1] by 1 with incoming bit in slot 9
    .jeqI 3 0 46,
    .movI 10 0,
    .shlI 12 10 3 m64,
    .addM 12 5 12 m64,
    .ld8 13 12 m64,
    .shlI 14 13 1 m64,
    .or 9 14 9,
    .st8 9 12,
    .lshrI 9 13 63,
    .incjlt 10 3 38,
    -- [46..56]: compare (cbit, r) vs b from top limb `nb - 1` down to `0`
    .jneI 9 0 57,
    .mov 9 3,
    .jeqI 9 0 57,
    .subI 9 9 1 m64,
    .shlI 12 9 3 m64,
    .addM 10 5 12 m64,
    .ld8 10 10 m64,
    .addM 12 2 12 m64,
    .ld8 12 12 m64,
    .jult 10 12 66,
    .juge 12 10 48,
    -- [57..67]: subtract dispatch (nb == 0 fallthrough), qw store, outer/inner loop backedges
    .jneI 3 0 68,
    .movI 6 1,
    .shlM 9 6 11 64 m64,
    .or 8 8 9,
    .jneI 11 0 33,
    .addM 9 4 16 m64,
    .st8 8 9,
    .jneI 1 0 27,
    .ret 0,
    .jneI 11 0 33,
    .jmp 62,
    -- [68..84]: `subb` loop `r := r - b`, set bit `1 << k` in `qw`, loop latches, early rets
    .movI 9 0,
    .movI 13 0,
    .shlI 12 9 3 m64,
    .addM 10 5 12 m64,
    .ld8 14 10 m64,
    .addM 12 2 12 m64,
    .ld8 12 12 m64,
    .subb 12 13 14 12 13 m64,
    .st8 12 10,
    .incjlt 9 3 70,
    .movI 6 1,
    .shlM 9 6 11 64 m64,
    .or 8 8 9,
    .jneI 11 0 33,
    .jmp 62,
    .ret 0,
    .ret 0
  ]

public theorem bnDivModCanonCode_size : bnDivModCanonCode.size = 85 := rfl

/-- Decidable check that `code[entry + idx .. entry + seg.size)` matches `relocInstr entry seg`. -/
@[expose] public def checkCodeSegRelocAux (code : Array Instr) (entry : UInt32)
    (seg : Array Instr) (hle : entry.toNat + seg.size ≤ code.size) (idx : Nat) : Bool :=
  if h : idx < seg.size then
    (code[entry.toNat + idx]'(by omega) == relocInstr entry (seg[idx]'h)) &&
      checkCodeSegRelocAux code entry seg hle (idx + 1)
  else
    true
termination_by seg.size - idx

/-- Decidable check that `code[entry .. entry + seg.size)` matches `relocInstr entry seg`. -/
@[expose] public def checkCodeSegReloc (code : Array Instr) (entry : UInt32)
    (seg : Array Instr) : Bool :=
  if hle : entry.toNat + seg.size ≤ code.size then
    checkCodeSegRelocAux code entry seg hle 0
  else
    false

private theorem checkCodeSegRelocAux_sound (code : Array Instr) (entry : UInt32)
    (seg : Array Instr) (hle : entry.toNat + seg.size ≤ code.size) :
    ∀ idx, checkCodeSegRelocAux code entry seg hle idx = true →
      ∀ i, idx ≤ i → (hi : i < seg.size) →
        code[entry.toNat + i]'(by omega) = relocInstr entry (seg[i]'hi)
  | idx, hchk, i, hle_i, hi => by
    unfold checkCodeSegRelocAux at hchk
    have hidx : idx < seg.size := Nat.lt_of_le_of_lt hle_i hi
    simp only [hidx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hchk
    by_cases heq : i = idx
    · subst heq; exact hchk.1
    · exact checkCodeSegRelocAux_sound code entry seg hle (idx + 1) hchk.2 i (by omega) hi
termination_by idx => seg.size - idx

public theorem checkCodeSegReloc_sound {code seg : Array Instr} {entry : UInt32}
    (h : checkCodeSegReloc code entry seg = true) :
    ∃ hle : entry.toNat + seg.size ≤ code.size,
      ∀ i (hi : i < seg.size),
        code[entry.toNat + i]'(by omega) = relocInstr entry (seg[i]'hi) := by
  unfold checkCodeSegReloc at h
  split at h
  · next hle =>
    exact ⟨hle, fun i hi =>
      checkCodeSegRelocAux_sound code entry seg hle 0 h i (Nat.zero_le _) hi⟩
  · cases h

/-- Decidable relocation-invariant validator checking that function `fnIdx` of `P` is the exact
canonical `bn_divmod` leaf bytecode (`arity = 6`, `retCount = 0`, `numSlots = 17`, `codeLen = 85`,
all 6 entry args live, and `fnIdx` uniquely owns `info.entry`). -/
@[expose] public def checkBnDivModCanon (P : Prog) (fnIdx : Nat) : Bool :=
  match P.fns[fnIdx]? with
  | none => false
  | some info =>
    info.arity == 6 &&
    info.retCount == 0 &&
    info.numSlots == 17 &&
    info.codeLen.toNat == bnDivModCanonCode.size &&
    decide (info.entry.toNat + bnDivModCanonCode.size < 2 ^ 32) &&
    checkCodeSegReloc P.code info.entry bnDivModCanonCode &&
    checkEntryArgsLive P fnIdx 6

public theorem checkBnDivModCanon_sound {P : Prog} {fnIdx : Nat}
    (h : checkBnDivModCanon P fnIdx = true) :
    ∃ (hfn : fnIdx < P.fns.size),
      let info := P.fns[fnIdx]'hfn
      info.arity = 6 ∧
      info.retCount = 0 ∧
      info.numSlots = 17 ∧
      info.codeLen.toNat = 85 ∧
      info.entry.toNat + 85 < 2 ^ 32 ∧
      (∃ hle : info.entry.toNat + 85 ≤ P.code.size,
        ∀ i (hi : i < 85),
          P.code[info.entry.toNat + i]'(by omega) =
            relocInstr info.entry (bnDivModCanonCode[i]'(bnDivModCanonCode_size ▸ hi))) ∧
      checkEntryArgsLive P fnIdx 6 = true := by
  unfold checkBnDivModCanon at h
  cases hf : P.fns[fnIdx]? with
  | none => rw [hf] at h; cases h
  | some info =>
    rw [hf] at h
    have hlt : fnIdx < P.fns.size := (Array.getElem?_eq_some_iff.mp hf).1
    have hinfo : P.fns[fnIdx]'hlt = info := (Array.getElem?_eq_some_iff.mp hf).2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨har, hrc⟩, hns⟩, hlen⟩, hfit⟩, hseg⟩, hlive⟩ := h
    obtain ⟨hle, hget⟩ := checkCodeSegReloc_sound hseg
    rw [bnDivModCanonCode_size] at hlen hfit hle
    refine ⟨hlt, ?_⟩
    dsimp only
    subst hinfo
    exact ⟨har, hrc, hns, hlen, hfit,
      ⟨hle, fun i hi => hget i (bnDivModCanonCode_size ▸ hi)⟩, hlive⟩

/-- Untrusted scanner locating all functions in `P` that pass `checkBnDivModCanon`. -/
public def findBnDivModFns (P : Prog) : Array Nat := Id.run do
  let mut acc : Array Nat := #[]
  for fnIdx in [:P.fns.size] do
    let fn := P.fns[fnIdx]!
    if fn.arity == 6 && fn.retCount == 0 && fn.numSlots == 17 &&
        fn.codeLen.toNat == bnDivModCanonCode.size then
      if checkBnDivModCanon P fnIdx then
        acc := acc.push fnIdx
  return acc

end LeanQbe.T.FastInterp
