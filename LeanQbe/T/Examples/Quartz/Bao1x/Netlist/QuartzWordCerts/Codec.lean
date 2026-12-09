/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.ModularFlatten

/-!
# `W2AG` v1 Symbolic `SizedBytes` & Parser Roundtrip Proofs (`QuartzWordCerts.Codec`)

Pure `<= std3` symbolic proofs for `Quartz.Backend.ModularFlatten`'s `W2AG` v1 binary codec:
1. `modWordOpWordsU32` & `modWordFnWordsU32`: computable 32-bit word-range guards.
2. `encodeModWordFnSized_valid`, `toList_encodeModWordFnSized`: exact equivalence between balanced
   `SizedBytes` encoding (`encodeModWordFnSized`) and `encodeModWordFn`.
3. `encodeModWordPkgSized`, `encodeModWordPkgSized_valid`, and
   **`parseModWordPkg_encodeModWordPkgSized`**: symbolic `O(1)`-instantiated proof that
   `parseModWordPkg (encodeModWordPkgSized pkg).toList = some pkg` without reducing the full
   concatenated byte stream in Lean's kernel!
4. `ModWordPkg.checkWf_of_forall` & `ModWordPkg.evalFn_eq_of_evalFnW_defeq`: compositional helpers
   for `baochip1xModWordPkg_wf` and `baochip1xModWordPkg_sound`.
-/

set_option autoImplicit false

namespace QuartzWordCerts

open LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend

@[expose] public section

/-! ## 1. Computable `u32` Range Predicates & Package `SizedBytes` Encoder -/

/-- Fast kernel-reducible `u32` bound check (`n < 2^32`, zero `Nat.pow` recomputation). -/
def u32Lt (n : Nat) : Bool := Nat.blt n 4294967296

/-- Fast decidable check that every 32-bit word emitted by `encodeModWordOpWords op` fits in `u32`
(skips limb expansion for `.const` since every limb is masked with `&&& 0xFFFFFFFF`). -/
def modWordOpWordsU32 : ModWordOp → Bool
  | .prim (.const w _) => u32Lt w
  | .prim (.not w a) => u32Lt w && u32Lt a
  | .prim (.and w a b) | .prim (.or w a b) | .prim (.xor w a b)
  | .prim (.add w a b) | .prim (.sub w a b) | .prim (.mul w a b)
  | .prim (.eq w a b) | .prim (.ult w a b) | .prim (.slt w a b) =>
      u32Lt w && u32Lt a && u32Lt b
  | .prim (.shl w nw a s) | .prim (.lshr w nw a s) | .prim (.ashr w nw a s) =>
      u32Lt w && u32Lt nw && u32Lt a && u32Lt s
  | .prim (.extract aw lo len a) => u32Lt aw && u32Lt lo && u32Lt len && u32Lt a
  | .prim (.concat w1 w2 hi lo) => u32Lt w1 && u32Lt w2 && u32Lt hi && u32Lt lo
  | .prim (.zext aw w' a) | .prim (.sext aw w' a) | .prim (.rep aw w' a) =>
      u32Lt aw && u32Lt w' && u32Lt a
  | .prim (.ite w c t f) => u32Lt w && u32Lt c && u32Lt t && u32Lt f
  | .call c inW outW argS => u32Lt c && u32Lt inW && u32Lt outW && u32Lt argS

/-- Decidable check that a `ModWordFn`'s header and all ops emit valid `u32` words. -/
def modWordFnWordsU32 (f : ModWordFn) : Bool :=
  u32Lt f.inW &&
  u32Lt f.outW &&
  u32Lt f.outSlot &&
  u32Lt f.stmts.size &&
  f.stmts.toList.all modWordOpWordsU32

/-- Canonical `W2AG` v1 package header (`12` bytes) as a `SizedBytes`. -/
def encodeModWordPkgHdrSized (nFns : Nat) : SizedBytes :=
  ⟨12, packWordsRev 1 [nFns, w2agVersion.toNat, w2agMagic.toNat]⟩

/-- Canonical `W2AG` v1 package `SizedBytes` built via per-module `encodeModWordFnSized` and
`O(k)` `FastEncode.sbConcatList`. -/
def encodeModWordPkgSized (pkg : ModWordPkg) : SizedBytes :=
  sbConcat (encodeModWordPkgHdrSized pkg.fns.size)
    (sbConcatList (pkg.fns.toList.map encodeModWordFnSized))

end

public section

/-! ## 2. `packWordsRev` & Balanced `sbConcatBalancedAux` Soundness -/

private theorem u8_and_ff (n : Nat) : (UInt8.ofNat (n &&& 0xFF)).toNat = n % 256 := by
  rw [show (0xFF : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    UInt8.toNat_ofNat', Nat.mod_mod]

private theorem littleEndian_u32LE {w : Nat} (hw : w < 2 ^ 32) :
    littleEndian (u32LE w) = w := by
  simp only [u32LE, littleEndian, u8_and_ff, Nat.shiftRight_eq_div_pow]; omega

private theorem u32sLE_length (xs : List Nat) : (u32sLE xs).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    unfold u32sLE at ih ⊢
    rw [List.flatMap_cons, List.length_append, show (u32LE _).length = 4 from rfl, ih]
    simp only [List.length_cons]; omega

private theorem packWordsRev_add (acc : Nat) : ∀ (ws : List Nat),
    packWordsRev acc ws = packWordsRev 0 ws + acc * 2 ^ (32 * ws.length)
  | [] => by simp [packWordsRev]
  | w :: xs => by
    dsimp only [packWordsRev]
    rw [packWordsRev_add ((acc <<< 32) + w) xs, packWordsRev_add ((0 <<< 32) + w) xs]
    simp only [Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_add, List.length_cons, Nat.mul_add,
      Nat.mul_one, Nat.pow_add, Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_comm (2 ^ 32) (2 ^ (32 * xs.length))]
    omega

private theorem packWordsRev_zero_eq_littleEndian : ∀ (rev : List Nat),
    (∀ w ∈ rev, w < 2 ^ 32) → packWordsRev 0 rev = littleEndian (u32sLE rev.reverse)
  | [], _ => rfl
  | w :: rest, hbd => by
    have hw := hbd w List.mem_cons_self
    have ih := packWordsRev_zero_eq_littleEndian rest fun x hx =>
      hbd x (List.mem_cons_of_mem _ hx)
    have hstep := packWordsRev_add w rest
    dsimp only [packWordsRev] at hstep ⊢
    simp only [Nat.zero_shiftLeft, Nat.zero_add] at hstep ⊢
    rw [hstep, ih]
    simp only [List.reverse_cons, u32sLE, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, littleEndian_append, littleEndian_u32LE hw]
    rw [← show u32sLE rest.reverse = rest.reverse.flatMap u32LE from rfl,
      u32sLE_length, List.length_reverse,
      show 8 * (4 * rest.length) = 32 * rest.length by omega,
      Nat.mul_comm _ w]

theorem sbPackWords_eq_ofList {ws : List Nat} (hbd : ∀ w ∈ ws, w < 2 ^ 32) :
    (⟨4 * ws.length, packWordsRev 1 ws.reverse⟩ : SizedBytes) = SizedBytes.ofList (u32sLE ws) := by
  simp only [SizedBytes.ofList, encodeBytes, SizedBytes.mk.injEq]
  refine ⟨(u32sLE_length ws).symm, ?_⟩
  have hrevBd : ∀ w ∈ ws.reverse, w < 2 ^ 32 := fun w hw => hbd w (List.mem_reverse.mp hw)
  rw [packWordsRev_add 1 ws.reverse, packWordsRev_zero_eq_littleEndian ws.reverse hrevBd,
    List.reverse_reverse, Nat.one_mul, u32sLE_length, List.length_reverse,
    show 8 * (4 * ws.length) = 32 * ws.length by omega]

private theorem sbPairPass_valid : ∀ (xs : List SizedBytes),
    (∀ x ∈ xs, x.Valid) → ∀ y ∈ sbPairPass xs, y.Valid
  | [], _, _, hy => nomatch hy
  | [a], h, y, hy => by
    simp only [sbPairPass, List.mem_singleton] at hy
    subst hy; exact h y List.mem_cons_self
  | a :: b :: rest, h, y, hy => by
    simp only [sbPairPass, List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact sbConcat_valid (h a List.mem_cons_self)
        (h b (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact sbPairPass_valid rest
        (fun x hx => h x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) y hy'

private theorem sbPairPass_flatten : ∀ (xs : List SizedBytes),
    (∀ x ∈ xs, x.Valid) →
    ((sbPairPass xs).map SizedBytes.toList).flatten = (xs.map SizedBytes.toList).flatten
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    have ha := h a List.mem_cons_self
    have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hrest : ∀ x ∈ rest, x.Valid :=
      fun x hx => h x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    dsimp only [sbPairPass]
    rw [List.map_cons, List.flatten_cons, toList_sbConcat ha hb,
      sbPairPass_flatten rest hrest, List.map_cons, List.map_cons,
      List.flatten_cons, List.flatten_cons, List.append_assoc]

theorem sbConcatBalancedAux_valid : ∀ (d : Nat) (xs : List SizedBytes),
    (∀ x ∈ xs, x.Valid) → (sbConcatBalancedAux d xs).Valid
  | 0, [], _ => sbEmpty_valid
  | _ + 1, [], _ => sbEmpty_valid
  | 0, [a], h => h a List.mem_cons_self
  | _ + 1, [a], h => h a List.mem_cons_self
  | 0, a :: b :: rest, h =>
    sbConcat_valid (h a List.mem_cons_self)
      (sbConcatList_valid (b :: rest) fun x hx => h x (List.mem_cons_of_mem _ hx))
  | d + 1, a :: b :: rest, h =>
    sbConcatBalancedAux_valid d (sbPairPass (a :: b :: rest))
      (sbPairPass_valid (a :: b :: rest) h)

theorem toList_sbConcatBalancedAux : ∀ (d : Nat) (xs : List SizedBytes),
    (∀ x ∈ xs, x.Valid) →
    (sbConcatBalancedAux d xs).toList = (xs.map SizedBytes.toList).flatten
  | 0, [], _ => rfl
  | _ + 1, [], _ => rfl
  | 0, [a], _ => by simp [sbConcatBalancedAux]
  | _ + 1, [a], _ => by simp [sbConcatBalancedAux]
  | 0, a :: b :: rest, h => by
    have ha := h a List.mem_cons_self
    have hbr : ∀ x ∈ b :: rest, x.Valid := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [sbConcatBalancedAux, toList_sbConcat ha (sbConcatList_valid _ hbr),
      toList_sbConcatList _ hbr, List.map_cons, List.flatten_cons]
  | d + 1, a :: b :: rest, h => by
    dsimp only [sbConcatBalancedAux]
    rw [toList_sbConcatBalancedAux d _ (sbPairPass_valid _ h), sbPairPass_flatten _ h]

private theorem flatten_map_u32sLE : ∀ (ops : List ModWordOp),
    (ops.map fun op => u32sLE (encodeModWordOpWords op)).flatten =
      u32sLE (ops.flatMap encodeModWordOpWords)
  | [] => rfl
  | op :: ops => by
    rw [List.map_cons, List.flatten_cons, List.flatMap_cons, flatten_map_u32sLE ops]
    unfold u32sLE
    rw [List.flatMap_append]

private theorem u32Lt_sound {n : Nat} (h : u32Lt n = true) : n < 2 ^ 32 := by
  simpa [u32Lt, Nat.blt_eq] using h

private theorem natToU32LimbsAux_lt (n : Nat) :
    ∀ (k off w : Nat), w ∈ natToU32LimbsAux n off k → w < 2 ^ 32
  | 0, _, _, hw => nomatch hw
  | k + 1, off, w, hw => by
    simp only [natToU32LimbsAux, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    · exact natToU32LimbsAux_lt n k (off + 1) w hw'

private theorem modWordOpWordsU32_sound {op : ModWordOp} (h : modWordOpWordsU32 op = true) :
    ∀ w ∈ encodeModWordOpWords op, w < 2 ^ 32 := by
  cases op with
  | call c inW outW argS =>
    simp only [modWordOpWordsU32, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    intro x hx
    simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide
    · exact u32Lt_sound h1
    · exact u32Lt_sound h2
    · exact u32Lt_sound h3
    · exact u32Lt_sound h4
  | prim wop =>
    cases wop with
    | const w val =>
      have hw : w < 2 ^ 32 := u32Lt_sound h
      intro x hx
      simp only [encodeModWordOpWords, List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx'
      · decide
      · exact hw
      · omega
      · exact natToU32LimbsAux_lt val.toNat _ 0 x hx'
    | not w a =>
      simp only [modWordOpWordsU32, Bool.and_eq_true] at h
      intro x hx
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · decide
      · exact u32Lt_sound h.1
      · exact u32Lt_sound h.2
    | and w a b | or w a b | xor w a b | add w a b | sub w a b | mul w a b
    | eq w a b | ult w a b | slt w a b | zext w a b | sext w a b | rep w a b =>
      simp only [modWordOpWordsU32, Bool.and_eq_true] at h
      rcases h with ⟨⟨h1, h2⟩, h3⟩
      intro x hx
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · decide
      · exact u32Lt_sound h1
      · exact u32Lt_sound h2
      · exact u32Lt_sound h3
    | shl w nw a s | lshr w nw a s | ashr w nw a s
    | extract w nw a s | concat w nw a s | ite w nw a s =>
      simp only [modWordOpWordsU32, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      intro x hx
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · decide
      · exact u32Lt_sound h1
      · exact u32Lt_sound h2
      · exact u32Lt_sound h3
      · exact u32Lt_sound h4

theorem encodeModWordOpSized_eq_ofList {op : ModWordOp} (h : modWordOpWordsU32 op = true) :
    encodeModWordOpSized op = SizedBytes.ofList (u32sLE (encodeModWordOpWords op)) :=
  sbPackWords_eq_ofList (modWordOpWordsU32_sound h)

theorem encodeModWordFnSized_valid {f : ModWordFn} (h : modWordFnWordsU32 f = true) :
    (encodeModWordFnSized f).Valid := by
  simp only [modWordFnWordsU32, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hIn, hOut⟩, hSlot⟩, hSz⟩, hOps⟩
  have hIn' := u32Lt_sound hIn; have hOut' := u32Lt_sound hOut
  have hSlot' := u32Lt_sound hSlot; have hSz' := u32Lt_sound hSz
  have hHdr :
      (⟨16, packWordsRev 1 [f.stmts.size, f.outSlot, f.outW, f.inW]⟩ : SizedBytes).Valid := by
    have heq := sbPackWords_eq_ofList (ws := [f.inW, f.outW, f.outSlot, f.stmts.size]) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption)
    change (⟨4 * [f.inW, f.outW, f.outSlot, f.stmts.size].length,
      packWordsRev 1 [f.inW, f.outW, f.outSlot, f.stmts.size].reverse⟩ : SizedBytes).Valid
    rw [heq]
    exact SizedBytes.ofList_valid _
  have hOpsV : ∀ x ∈ f.stmts.toList.map encodeModWordOpSized, x.Valid := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩
    rw [encodeModWordOpSized_eq_ofList (hOps op hop)]
    exact SizedBytes.ofList_valid _
  exact sbConcat_valid hHdr (sbConcatBalancedAux_valid 20 _ hOpsV)

theorem toList_encodeModWordFnSized {f : ModWordFn} (h : modWordFnWordsU32 f = true) :
    (encodeModWordFnSized f).toList = encodeModWordFn f := by
  simp only [modWordFnWordsU32, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hIn, hOut⟩, hSlot⟩, hSz⟩, hOps⟩
  have hIn' := u32Lt_sound hIn; have hOut' := u32Lt_sound hOut
  have hSlot' := u32Lt_sound hSlot; have hSz' := u32Lt_sound hSz
  have hHdrEq :
      (⟨16, packWordsRev 1 [f.stmts.size, f.outSlot, f.outW, f.inW]⟩ : SizedBytes) =
      SizedBytes.ofList (u32sLE [f.inW, f.outW, f.outSlot, f.stmts.size]) :=
    sbPackWords_eq_ofList (ws := [f.inW, f.outW, f.outSlot, f.stmts.size]) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption)
  have hHdrV :
      (⟨16, packWordsRev 1 [f.stmts.size, f.outSlot, f.outW, f.inW]⟩ : SizedBytes).Valid := by
    rw [hHdrEq]; exact SizedBytes.ofList_valid _
  have hOpsV : ∀ x ∈ f.stmts.toList.map encodeModWordOpSized, x.Valid := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩
    rw [encodeModWordOpSized_eq_ofList (hOps op hop)]
    exact SizedBytes.ofList_valid _
  unfold encodeModWordFnSized encodeModWordFn encodeModWordFnWords
  rw [toList_sbConcat hHdrV (sbConcatBalancedAux_valid 20 _ hOpsV), hHdrEq,
    SizedBytes.toList_ofList, toList_sbConcatBalancedAux 20 _ hOpsV]
  have hFlat : ((f.stmts.toList.map encodeModWordOpSized).map SizedBytes.toList).flatten =
      u32sLE (f.stmts.toList.flatMap encodeModWordOpWords) := by
    rw [List.map_map]
    have hMap : f.stmts.toList.map (SizedBytes.toList ∘ encodeModWordOpSized) =
        f.stmts.toList.map (fun op => u32sLE (encodeModWordOpWords op)) := by
      apply List.map_congr_left
      intro op hop
      dsimp only [Function.comp]
      rw [encodeModWordOpSized_eq_ofList (hOps op hop), SizedBytes.toList_ofList]
    rw [hMap, flatten_map_u32sLE]
  rw [hFlat]
  unfold u32sLE
  rw [List.flatMap_append]

theorem encodeModWordPkgHdrSized_eq_ofList {nFns : Nat} (hSz : nFns < 2 ^ 32) :
    encodeModWordPkgHdrSized nFns = SizedBytes.ofList (encodeModWordPkgHdr nFns) := by
  have hbd : ∀ w ∈ [w2agMagic.toNat, w2agVersion.toNat, nFns], w < 2 ^ 32 := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact UInt32.toNat_lt _
    · exact UInt32.toNat_lt _
    · exact hSz
  exact sbPackWords_eq_ofList hbd

theorem encodeModWordPkgSized_valid (pkg : ModWordPkg)
    (hSz : pkg.fns.size < 2 ^ 32)
    (hFns : ∀ f ∈ pkg.fns.toList, modWordFnWordsU32 f = true) :
    (encodeModWordPkgSized pkg).Valid := by
  have hHdrV : (encodeModWordPkgHdrSized pkg.fns.size).Valid := by
    rw [encodeModWordPkgHdrSized_eq_ofList hSz]; exact SizedBytes.ofList_valid _
  have hBodyV : ∀ x ∈ pkg.fns.toList.map encodeModWordFnSized, x.Valid := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨f, hf, rfl⟩
    exact encodeModWordFnSized_valid (hFns f hf)
  exact sbConcat_valid hHdrV (sbConcatList_valid _ hBodyV)

theorem toList_encodeModWordPkgSized (pkg : ModWordPkg)
    (hSz : pkg.fns.size < 2 ^ 32)
    (hFns : ∀ f ∈ pkg.fns.toList, modWordFnWordsU32 f = true) :
    (encodeModWordPkgSized pkg).toList = encodeModWordPkg pkg := by
  have hHdrV : (encodeModWordPkgHdrSized pkg.fns.size).Valid := by
    rw [encodeModWordPkgHdrSized_eq_ofList hSz]; exact SizedBytes.ofList_valid _
  have hBodyV : ∀ x ∈ pkg.fns.toList.map encodeModWordFnSized, x.Valid := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨f, hf, rfl⟩
    exact encodeModWordFnSized_valid (hFns f hf)
  unfold encodeModWordPkgSized encodeModWordPkg
  rw [toList_sbConcat hHdrV (sbConcatList_valid _ hBodyV),
    encodeModWordPkgHdrSized_eq_ofList hSz, SizedBytes.toList_ofList,
    toList_sbConcatList _ hBodyV, List.map_map]
  congr 2
  apply List.map_congr_left
  intro f hf
  exact toList_encodeModWordFnSized (hFns f hf)

/-! ## 3. Symbolic `parseModWordPkg (encodeModWordPkg pkg) = some pkg` Roundtrip -/

private theorem u8_toUInt32_and_ff (n : Nat) :
    (UInt8.ofNat (n &&& 0xFF)).toUInt32.toNat = n % 2 ^ 8 := by
  rw [UInt8.toNat_toUInt32, u8_and_ff]

private theorem rd32Stream_u32LE {w : Nat} (hw : w < 2 ^ 32) (rest : List UInt8) :
    rd32Stream (u32LE w ++ rest) = some (UInt32.ofNat w, rest) := by
  simp only [u32LE, List.cons_append, List.nil_append, rd32Stream, Option.some.injEq,
    Prod.mk.injEq, and_true]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (UInt8.toUInt32 _ ||| (UInt8.toUInt32 _ <<< 8) ||| (UInt8.toUInt32 _ <<< 16) |||
    (UInt8.toUInt32 _ <<< 24)).toNat = (UInt32.ofNat w).toNat
  apply Nat.eq_of_testBit_eq
  intro i
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or,
    UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft,
    UInt32.toNat_ofNat', Nat.mod_eq_of_lt hw]
  simp only [show (8 : UInt32).toNat % 32 = 8 from rfl,
    show (16 : UInt32).toNat % 32 = 16 from rfl,
    show (24 : UInt32).toNat % 32 = 24 from rfl,
    u8_toUInt32_and_ff, Nat.testBit_or, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h32 : i < 32
  · by_cases h8 : i < 8
    · simp [h8, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
    · by_cases h16 : i < 16
      · simp [h8, h32, show 8 ≤ i by omega, show i - 8 < 8 by omega,
          show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
          show 8 + (i - 8) = i by omega]
      · by_cases h24 : i < 24
        · simp [h8, h32, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
            show 16 ≤ i by omega, show i - 16 < 8 by omega, show ¬(24 ≤ i) by omega,
            show 16 + (i - 16) = i by omega]
        · simp [h8, h32, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
            show 16 ≤ i by omega, show ¬(i - 16 < 8) by omega,
            show 24 ≤ i by omega, show i - 24 < 8 by omega,
            show 24 + (i - 24) = i by omega]
  · have hw0 : w.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw
      (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h32, hw0]

private theorem rdNat32Stream_u32LE {w : Nat} (hw : w < 2 ^ 32) (rest : List UInt8) :
    rdNat32Stream (u32LE w ++ rest) = some (w, rest) := by
  unfold rdNat32Stream
  rw [rd32Stream_u32LE hw rest]
  simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hw]

private theorem u32sLE_cons_append (w : Nat) (ws : List Nat) (rest : List UInt8) :
    u32sLE (w :: ws) ++ rest = u32LE w ++ (u32sLE ws ++ rest) := by
  unfold u32sLE; rw [List.flatMap_cons, List.append_assoc]

private theorem u32sLE_nil_append (rest : List UInt8) : u32sLE [] ++ rest = rest := rfl

private theorem rdU32LimbsStream_natToU32LimbsAux (n : Nat) :
    ∀ (k off : Nat) (rest : List UInt8) (acc : List UInt32),
      rdU32LimbsStream k (u32sLE (natToU32LimbsAux n off k) ++ rest) acc =
        some (acc.reverse ++ (natToU32LimbsAux n off k).map UInt32.ofNat, rest)
  | 0, _, _, _ => by simp [natToU32LimbsAux, u32sLE, rdU32LimbsStream]
  | k + 1, off, rest, acc => by
    dsimp only [natToU32LimbsAux]
    rw [u32sLE_cons_append]
    have hLimbLt : ((n >>> (32 * off)) &&& 0xFFFFFFFF) < 2 ^ 32 := by
      rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    dsimp only [rdU32LimbsStream]
    rw [rd32Stream_u32LE hLimbLt]
    dsimp only
    rw [rdU32LimbsStream_natToU32LimbsAux n k (off + 1) rest]
    simp [List.reverse_cons, List.append_assoc]

private theorem testBit_add_shiftLeft32 (lo hi i : Nat) (hlo : lo < 2 ^ 32) :
    (lo + (hi <<< 32)).testBit i = if i < 32 then lo.testBit i else hi.testBit (i - 32) := by
  rw [Nat.shiftLeft_eq]
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h32 : i < 32
  · simp only [h32, ↓reduceIte]
    have hPow : 2 ^ 32 = 2 ^ i * 2 ^ (32 - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hDiv : (lo + hi * 2 ^ 32) / 2 ^ i = lo / 2 ^ i + hi * 2 ^ (32 - i) := by
      rw [hPow, ← Nat.mul_assoc, Nat.mul_comm hi (2 ^ i), Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    have hEven : (hi * 2 ^ (32 - i)) % 2 = 0 := by
      have hSub : 2 ^ (32 - i) = 2 * 2 ^ (32 - i - 1) := by
        conv => lhs; rw [show 32 - i = (32 - i - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [hSub, ← Nat.mul_assoc, Nat.mul_comm hi 2, Nat.mul_assoc, Nat.mul_mod_right]
    rw [hDiv, Nat.add_mod, hEven, Nat.add_zero, Nat.mod_mod]
  · simp only [h32, ↓reduceIte]
    have hPow : 2 ^ i = 2 ^ 32 * 2 ^ (i - 32) := by rw [← Nat.pow_add]; congr 1; omega
    have hDiv : (lo + hi * 2 ^ 32) / 2 ^ i = hi / 2 ^ (i - 32) := by
      rw [hPow, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos 32), Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [hDiv]

private theorem testBit_u32LimbsToNat_natToU32LimbsAux (n : Nat) (k : Nat) :
    ∀ (off i : Nat),
      (u32LimbsToNat ((natToU32LimbsAux n off k).map UInt32.ofNat)).testBit i =
        (decide (i < 32 * k) && n.testBit (32 * off + i)) := by
  induction k with
  | zero =>
    intro off i
    have h0 : u32LimbsToNat ((natToU32LimbsAux n off 0).map UInt32.ofNat) = 0 := rfl
    rw [h0, Nat.zero_testBit, Nat.mul_zero]
    simp
  | succ k ih =>
    intro off i
    have hUnf : u32LimbsToNat ((natToU32LimbsAux n off (k + 1)).map UInt32.ofNat) =
        (UInt32.ofNat ((n >>> (32 * off)) &&& 0xFFFFFFFF)).toNat +
        (u32LimbsToNat ((natToU32LimbsAux n (off + 1) k).map UInt32.ofNat) <<< 32) := rfl
    have hMask : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
    have hLimbLt : ((n >>> (32 * off)) &&& 0xFFFFFFFF) < 2 ^ 32 := by
      rw [hMask, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    rw [hUnf, testBit_add_shiftLeft32 _ _ i (UInt32.toNat_lt _),
      UInt32.toNat_ofNat', Nat.mod_eq_of_lt hLimbLt,
      hMask, Nat.and_two_pow_sub_one_eq_mod,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, ih (off + 1) (i - 32)]
    by_cases h32 : i < 32
    · simp [h32, show i < 32 * (k + 1) by omega]
    · simp [h32, show (i - 32 < 32 * k) ↔ (i < 32 * (k + 1)) by omega,
        show 32 * (off + 1) + (i - 32) = 32 * off + i by omega]

theorem parseModWordOp_encode (op : ModWordOp) (rest : List UInt8)
    (h : modWordOpWordsU32 op = true) :
    parseModWordOp (u32sLE (encodeModWordOpWords op) ++ rest) = some (op, rest) := by
  have h := modWordOpWordsU32_sound h
  cases op with
  | call c inW outW argS =>
    simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
      u32sLE_cons_append, u32sLE_nil_append]
    simp only [parseModWordOp, bind, Option.bind,
      rdNat32Stream_u32LE (by decide : 20 < 2 ^ 32),
      rdNat32Stream_u32LE (h c (by simp)), rdNat32Stream_u32LE (h inW (by simp)),
      rdNat32Stream_u32LE (h outW (by simp)), rdNat32Stream_u32LE (h argS (by simp))]
  | prim wop =>
    cases wop with
    | const w val =>
      simp only [encodeModWordOpWords, List.mem_cons] at h ⊢
      have hw : w < 2 ^ 32 := h w (Or.inr (Or.inl rfl))
      have hL : (w + 31) / 32 < 2 ^ 32 := h _ (Or.inr (Or.inr (Or.inl rfl)))
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 0 < 2 ^ 32),
        rdNat32Stream_u32LE hw, rdNat32Stream_u32LE hL, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, rdU32LimbsStream_natToU32LimbsAux,
        List.reverse_nil, List.nil_append, Option.some.injEq, Prod.mk.injEq,
        ModWordOp.prim.injEq, WordOp.const.injEq, true_and, and_true, heq_eq_eq]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_ofNat, testBit_u32LimbsToNat_natToU32LimbsAux]
      simp [hi, show i < 32 * ((w + 31) / 32) by omega, BitVec.getElem_eq_testBit_toNat]
    | not w a =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 1 < 2 ^ 32),
        rdNat32Stream_u32LE (h w (by simp)), rdNat32Stream_u32LE (h a (by simp))]
    | and w a b =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 2 < 2 ^ 32),
        rdNat32Stream_u32LE (h w (by simp)), rdNat32Stream_u32LE (h a (by simp)),
        rdNat32Stream_u32LE (h b (by simp))]
    | or w a b =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 3 < 2 ^ 32),
        rdNat32Stream_u32LE (h w (by simp)), rdNat32Stream_u32LE (h a (by simp)),
        rdNat32Stream_u32LE (h b (by simp))]
    | xor w a b =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 4 < 2 ^ 32),
        rdNat32Stream_u32LE (h w (by simp)), rdNat32Stream_u32LE (h a (by simp)),
        rdNat32Stream_u32LE (h b (by simp))]
    | add w a b =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 5 < 2 ^ 32),
        rdNat32Stream_u32LE (h w (by simp)), rdNat32Stream_u32LE (h a (by simp)),
        rdNat32Stream_u32LE (h b (by simp))]
    | sub w a b =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 6 < 2 ^ 32),
        rdNat32Stream_u32LE (h w (by simp)), rdNat32Stream_u32LE (h a (by simp)),
        rdNat32Stream_u32LE (h b (by simp))]
    | mul w a b =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 7 < 2 ^ 32),
        rdNat32Stream_u32LE (h w (by simp)), rdNat32Stream_u32LE (h a (by simp)),
        rdNat32Stream_u32LE (h b (by simp))]
    | shl w nw a s =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_cons_append, u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 8 < 2 ^ 32),
        rdNat32Stream_u32LE (h w (by simp)), rdNat32Stream_u32LE (h nw (by simp)),
        rdNat32Stream_u32LE (h a (by simp)), rdNat32Stream_u32LE (h s (by simp))]
    | lshr w nw a s =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_cons_append, u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 9 < 2 ^ 32),
        rdNat32Stream_u32LE (h w (by simp)), rdNat32Stream_u32LE (h nw (by simp)),
        rdNat32Stream_u32LE (h a (by simp)), rdNat32Stream_u32LE (h s (by simp))]
    | ashr w nw a s =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_cons_append, u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 10 < 2 ^ 32),
        rdNat32Stream_u32LE (h w (by simp)), rdNat32Stream_u32LE (h nw (by simp)),
        rdNat32Stream_u32LE (h a (by simp)), rdNat32Stream_u32LE (h s (by simp))]
    | eq w a b =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 11 < 2 ^ 32),
        rdNat32Stream_u32LE (h w (by simp)), rdNat32Stream_u32LE (h a (by simp)),
        rdNat32Stream_u32LE (h b (by simp))]
    | ult w a b =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 12 < 2 ^ 32),
        rdNat32Stream_u32LE (h w (by simp)), rdNat32Stream_u32LE (h a (by simp)),
        rdNat32Stream_u32LE (h b (by simp))]
    | slt w a b =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 13 < 2 ^ 32),
        rdNat32Stream_u32LE (h w (by simp)), rdNat32Stream_u32LE (h a (by simp)),
        rdNat32Stream_u32LE (h b (by simp))]
    | extract aw lo len a =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_cons_append, u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 14 < 2 ^ 32),
        rdNat32Stream_u32LE (h aw (by simp)), rdNat32Stream_u32LE (h lo (by simp)),
        rdNat32Stream_u32LE (h len (by simp)), rdNat32Stream_u32LE (h a (by simp))]
    | concat w1 w2 hi lo =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_cons_append, u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 15 < 2 ^ 32),
        rdNat32Stream_u32LE (h w1 (by simp)), rdNat32Stream_u32LE (h w2 (by simp)),
        rdNat32Stream_u32LE (h hi (by simp)), rdNat32Stream_u32LE (h lo (by simp))]
    | zext aw w' a =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 16 < 2 ^ 32),
        rdNat32Stream_u32LE (h aw (by simp)), rdNat32Stream_u32LE (h w' (by simp)),
        rdNat32Stream_u32LE (h a (by simp))]
    | sext aw w' a =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 17 < 2 ^ 32),
        rdNat32Stream_u32LE (h aw (by simp)), rdNat32Stream_u32LE (h w' (by simp)),
        rdNat32Stream_u32LE (h a (by simp))]
    | rep ew n a =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 18 < 2 ^ 32),
        rdNat32Stream_u32LE (h ew (by simp)), rdNat32Stream_u32LE (h n (by simp)),
        rdNat32Stream_u32LE (h a (by simp))]
    | ite w c t f =>
      simp only [encodeModWordOpWords, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rw [u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append, u32sLE_cons_append,
        u32sLE_cons_append, u32sLE_nil_append]
      simp only [parseModWordOp, bind, Option.bind,
        rdNat32Stream_u32LE (by decide : 19 < 2 ^ 32),
        rdNat32Stream_u32LE (h w (by simp)), rdNat32Stream_u32LE (h c (by simp)),
        rdNat32Stream_u32LE (h t (by simp)), rdNat32Stream_u32LE (h f (by simp))]

private theorem parseModWordOpsAux_encode :
    ∀ (ops : List ModWordOp) (rest : List UInt8) (acc : Array ModWordOp),
      (∀ op ∈ ops, modWordOpWordsU32 op = true) →
      parseModWordOpsAux ops.length (u32sLE (ops.flatMap encodeModWordOpWords) ++ rest) acc =
        some (acc ++ ops.toArray, rest)
  | [], rest, acc, _ => by
    simp [parseModWordOpsAux, u32sLE]
  | op :: ops, rest, acc, h => by
    have hop := h op List.mem_cons_self
    have hops : ∀ x ∈ ops, modWordOpWordsU32 x = true :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hSplit : u32sLE ((op :: ops).flatMap encodeModWordOpWords) ++ rest =
        u32sLE (encodeModWordOpWords op) ++
          (u32sLE (ops.flatMap encodeModWordOpWords) ++ rest) := by
      unfold u32sLE
      rw [List.flatMap_cons, List.flatMap_append, List.append_assoc]
    rw [hSplit]
    dsimp only [List.length_cons, parseModWordOpsAux]
    rw [parseModWordOp_encode op _ hop]
    dsimp only
    rw [parseModWordOpsAux_encode ops rest (acc.push op) hops]
    congr 2
    apply Array.ext'
    simp

theorem parseModWordFn_encode (f : ModWordFn) (rest : List UInt8)
    (h : modWordFnWordsU32 f = true) :
    parseModWordFn (encodeModWordFn f ++ rest) = some (f, rest) := by
  simp only [modWordFnWordsU32, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hIn, hOut⟩, hSlot⟩, hSz⟩, hOps⟩
  have hIn := u32Lt_sound hIn; have hOut := u32Lt_sound hOut
  have hSlot := u32Lt_sound hSlot; have hSz := u32Lt_sound hSz
  unfold encodeModWordFn encodeModWordFnWords parseModWordFn
  have hSplit :
      u32sLE ([f.inW, f.outW, f.outSlot, f.stmts.size] ++
        f.stmts.toList.flatMap encodeModWordOpWords) ++ rest =
      u32LE f.inW ++ (u32LE f.outW ++ (u32LE f.outSlot ++ (u32LE f.stmts.size ++
        (u32sLE (f.stmts.toList.flatMap encodeModWordOpWords) ++ rest)))) := by
    unfold u32sLE
    simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.append_assoc]
  rw [hSplit]
  simp only [bind, Option.bind, rdNat32Stream_u32LE hIn, rdNat32Stream_u32LE hOut,
    rdNat32Stream_u32LE hSlot, rdNat32Stream_u32LE hSz]
  have hLen : f.stmts.size = f.stmts.toList.length := by simp
  rw [hLen, parseModWordOpsAux_encode f.stmts.toList rest _ hOps]
  cases f with
  | mk inW outW stmts outSlot => simp

private theorem parseModWordFnsAux_encode :
    ∀ (fns : List ModWordFn) (rest : List UInt8) (acc : Array ModWordFn),
      (∀ f ∈ fns, modWordFnWordsU32 f = true) →
      parseModWordFnsAux fns.length ((fns.map encodeModWordFn).flatten ++ rest) acc =
        some (acc ++ fns.toArray, rest)
  | [], rest, acc, _ => by simp [parseModWordFnsAux]
  | f :: fns, rest, acc, h => by
    have hf := h f List.mem_cons_self
    have hfns : ∀ x ∈ fns, modWordFnWordsU32 x = true :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.append_assoc,
      parseModWordFnsAux]
    rw [parseModWordFn_encode f _ hf]
    dsimp only
    rw [parseModWordFnsAux_encode fns rest (acc.push f) hfns]
    congr 2
    apply Array.ext'
    simp

theorem parseModWordPkg_encodeModWordPkg (pkg : ModWordPkg)
    (hSz : pkg.fns.size < 2 ^ 32)
    (hFns : ∀ f ∈ pkg.fns.toList, modWordFnWordsU32 f = true) :
    parseModWordPkg (encodeModWordPkg pkg) = some pkg := by
  unfold encodeModWordPkg encodeModWordPkgHdr parseModWordPkg
  have hSplit :
      u32sLE [w2agMagic.toNat, w2agVersion.toNat, pkg.fns.size] ++
        (pkg.fns.toList.map encodeModWordFn).flatten =
      u32LE w2agMagic.toNat ++ (u32LE w2agVersion.toNat ++ (u32LE pkg.fns.size ++
        ((pkg.fns.toList.map encodeModWordFn).flatten ++ []))) := by
    unfold u32sLE
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [hSplit]
  have hMag : UInt32.ofNat w2agMagic.toNat = w2agMagic := UInt32.ofNat_toNat
  have hVer : UInt32.ofNat w2agVersion.toNat = w2agVersion := UInt32.ofNat_toNat
  simp only [bind, Option.bind,
    rd32Stream_u32LE (UInt32.toNat_lt w2agMagic),
    rd32Stream_u32LE (UInt32.toNat_lt w2agVersion),
    rdNat32Stream_u32LE hSz, hMag, hVer, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  have hLen : pkg.fns.size = pkg.fns.toList.length := by simp
  rw [hLen, parseModWordFnsAux_encode pkg.fns.toList [] _ hFns]
  cases pkg with
  | mk fns => simp

/-- **Symbolic `W2AG` v1 `SizedBytes` Parse Roundtrip (`<= std3`):**
Instantiates in `O(1)` for any `ModWordPkg` whose functions satisfy `modWordFnWordsU32`, with
zero kernel parsing of the concatenated byte buffer! -/
theorem parseModWordPkg_encodeModWordPkgSized (pkg : ModWordPkg)
    (hSz : pkg.fns.size < 2 ^ 32)
    (hFns : ∀ f ∈ pkg.fns.toList, modWordFnWordsU32 f = true) :
    parseModWordPkg (encodeModWordPkgSized pkg).toList = some pkg := by
  rw [toList_encodeModWordPkgSized pkg hSz hFns]
  exact parseModWordPkg_encodeModWordPkg pkg hSz hFns

/-! ## 4. Compositional `checkWf` & `evalFn` Helpers -/

theorem ModWordPkg.checkWf_of_forall (pkg : ModWordPkg)
    (h : ∀ (i : Nat) (hi : i < pkg.fns.size), (pkg.fns[i]).checkWf pkg i = true) :
    pkg.checkWf = true := by
  unfold ModWordPkg.checkWf
  rw [List.all_eq_true]
  intro i hi
  have hi' : i < pkg.fns.size := List.mem_range.mp hi
  rw [Array.getElem?_eq_getElem hi']
  exact h i hi'

theorem ModWordPkg.evalFn_eq_of_evalFnW_defeq (pkg : ModWordPkg) (idx : Nat)
    (inp : BitVec (pkg.fns.getD idx default).inW)
    (out : BitVec (pkg.fns.getD idx default).outW)
    (hW : pkg.evalFnW idx (pkg.fns.getD idx default).inW
            (pkg.fns.getD idx default).outW inp = out) :
    pkg.evalFn idx inp = out := by
  simpa [ModWordPkg.evalFnW] using hW

theorem flattenModQFnsOpt_inW {a b : QType} (callees : List (Option Nat))
    (fs : ∀ var fn, QFns var fn a b) :
    (flattenModQFnsOpt callees fs).inW = a.size := rfl

theorem flattenModQFnsOpt_outW {a b : QType} (callees : List (Option Nat))
    (fs : ∀ var fn, QFns var fn a b) :
    (flattenModQFnsOpt callees fs).outW = b.size := rfl

theorem flattenModQSeq_inW {In State Out : QType} (callees : List (Option Nat))
    (m : QSeqModule In State Out) :
    (flattenModQSeq callees m).inW = (QType.pair State In).size := rfl

theorem flattenModQSeq_outW {In State Out : QType} (callees : List (Option Nat))
    (m : QSeqModule In State Out) :
    (flattenModQSeq callees m).outW = (QType.pair State Out).size := rfl

theorem calleesOk_bindQFns_last {pkg : ModWordPkg} {myIdx c : Nat} {fa fb a b : QType}
    {sub : ∀ var fn, QFns var fn fa fb} (hSubWf : QFns.Wf sub)
    (cont : QType.interpFn fa fb → QFns QType.interp QType.interpFn a b)
    (hcLt : c < myIdx)
    (hCf : ∃ cf : ModWordFn, pkg.fns[c]? = some cf ∧ cf.inW = fa.size ∧ cf.outW = fb.size)
    (hSub : ∀ v : fa.interp,
      pkg.evalFnW c fa.size fb.size (fa.pack v) =
        fb.pack ((sub QType.interp QType.interpFn).interp v))
    (hCont : CalleesOk pkg myIdx [] (cont (sub QType.interp QType.interpFn).interp)) :
    CalleesOk pkg myIdx (bindCallee sub c)
      (bindQFns (sub QType.interp QType.interpFn) cont) := by
  have h := calleesOk_bindQFns hSubWf cont [] hcLt hCf hSub hCont
  rwa [List.append_nil] at h

/-- info: 'QuartzWordCerts.encodeModWordPkgSized_valid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encodeModWordPkgSized_valid

/-- info: 'QuartzWordCerts.parseModWordPkg_encodeModWordPkgSized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms parseModWordPkg_encodeModWordPkgSized

end

end QuartzWordCerts
