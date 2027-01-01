module

public import LeanQbe.T.Native.Image
public import LeanQbe.T.Amd64.AsmV2.CodeImageBridge
import LeanQbe.T.Amd64.AsmV2.InstrSound6

/-!
# x86-64 `Nat`-Literal Image Validator (`Amd64.AsmV2.ImageCheck`)

Pure, `HashMap`-free, arch-isolated (`0` Arm64, `0` legacy `Amd64/Asm/*`, `0` `@[extern]`,
`<= std3`) validator that closes the build equation of the in-process path: instead of assuming
`assembleX64CodeImage rc globals prog = .ok img`, the kernel evaluates `checkImage` on a
sentineled `Nat` image literal and `checkImage_loaded` yields `X64V2CodeLoaded` at every base.

- `checkImage rc prog w n len entries` walks `prog` once. Each directive is encoded with the
  verified encoder (`encodeDirectiveAt`) and compared against its slice of `n` by one native
  shift and modulus (`natSlice`). Nothing about the witness `w` is trusted.
- Labels live in a block-packed path-indexed binary tree (`LabelTree` of 32-label `LabelBlock`s:
  packed `labelKey` + 96/128-bit `(off, rank, sorted)` `Nat` literals per pure-ASCII block with
  zero-branch proof-irrelevant `asciiStrOfKey`, or fallback `LabelRaw16` string banks for non-ASCII
  UTF-8 labels; `O(log(n / 32))` lookup by 1-based program index). Every instruction carries one
  untrusted hint: the index of the label it references.
- No string is ever compared via `DecidableEq String` (a kernel `String` equality proof reduction
  is expensive). The walk only *collects* `(program string, label index)` pairs, and the validated
  statement is `checkImage … = some w.expected`, so the kernel compares each program string against
  `e.name : String` from the table by definitional equality (`Eq.refl`, proof-irrelevant on
  `IsValidUTF8`). RIP-relative label operands compare `Nat` keys (`labelKey`) in `hintLookup`.
- Label uniqueness (`Host.LabelsUnique`) comes from a rank permutation stored in the table and
  strictly increasing `Nat` keys of the label names (`labelKey`, `sortedFrom`), not `String.lt`.
- `checkImage_loaded` / `checkImage_hostsImage`: soundness, reusing
  `encodeDirectiveAt_instr_sound` (Intel XED decode relation) per instruction.
- §7 holds untrusted kernel-evaluable helpers for `ImageCheckElab`.

Measured in the kernel on the full x86-64 `LratBytes` image (5,105 B, 1,265 instructions,
157 labels): 3.4 s, about 2.7 ms per instruction.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false

namespace LeanQbe.T.Amd64.AsmV2.ImageCheck

open Kraken (Labels Layout)
open LeanQbe.T
open LeanQbe.T.Asm Kraken.X64
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Native

/-! ## 1. Label Table, Witness and Validator -/

/-- One unpacked label record returned by `LabelTree.get?`: its name, byte offset, rank in the
key-sorted order, and (unrelated to this label) the program index of the label whose rank is this
slot's index. -/
public structure LabelEntry where
  name : String
  off : Nat
  rank : Nat
  sorted : Nat

/-- Unpack up to `fuel` length-sentineled ASCII bytes (`< 128`) from `n` (`encodeBytes`). -/
@[expose] public def decAsciiBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, n =>
    bif Nat.ble n 1 then []
    else UInt8.ofNat (n % 128) :: decAsciiBytes fuel (n >>> 8)

private def asciiCharOfLt (k : Nat) (hk : k < 128) : Char :=
  ⟨UInt32.ofNatLT k (Nat.lt_trans hk (by decide)), Or.inl (Nat.lt_trans hk (by decide))⟩

private theorem asciiChar_utf8 (k : Nat) (hk : k < 128) :
    String.utf8EncodeChar (asciiCharOfLt k hk) = [UInt8.ofNat k] := by
  have hsz : (asciiCharOfLt k hk).utf8Size = 1 := by
    dsimp only [Char.utf8Size, asciiCharOfLt]
    have hle : UInt32.ofNatLT k (Nat.lt_trans hk (by decide)) ≤
        UInt32.ofNatLT 127 (by decide) := Nat.le_of_lt_succ hk
    simp only [hle, ↓reduceIte]
  rw [String.utf8EncodeChar_eq_singleton hsz]
  have hval : (asciiCharOfLt k hk).val.toUInt8 = UInt8.ofNat k := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change k % 256 = k % 256
    rfl
  rw [hval]

private def decAsciiChars : Nat → Nat → List Char
  | 0, _ => []
  | fuel + 1, n =>
    bif Nat.ble n 1 then []
    else asciiCharOfLt (n % 128) (Nat.mod_lt _ (by decide)) :: decAsciiChars fuel (n >>> 8)

private theorem decAsciiChars_encode :
    ∀ (fuel n : Nat),
      (decAsciiChars fuel n).flatMap String.utf8EncodeChar = decAsciiBytes fuel n
  | 0, _ => rfl
  | fuel + 1, n => by
    dsimp only [decAsciiChars, decAsciiBytes]
    cases Nat.ble n 1 with
    | true => rfl
    | false =>
      dsimp only [Bool.cond_false]
      rw [List.flatMap_cons, asciiChar_utf8, List.singleton_append,
        decAsciiChars_encode fuel (n >>> 8)]

/-- Every byte list unpacked by `decAsciiBytes` is unconditionally valid UTF-8. -/
public theorem decAsciiBytes_isValidUTF8 (fuel n : Nat) :
    (ByteArray.mk ⟨decAsciiBytes fuel n⟩).IsValidUTF8 :=
  ⟨decAsciiChars fuel n, by
    dsimp only [List.utf8Encode]
    rw [decAsciiChars_encode]⟩

/-- Proof-irrelevant `O(|s|)` ASCII string reconstruction from a sentineled `labelKey`. -/
@[expose] public def asciiStrOfKey (fuel k : Nat) : String :=
  String.ofByteArray ⟨⟨decAsciiBytes fuel k⟩⟩ (decAsciiBytes_isValidUTF8 fuel k)

/-- Fallback 16-string literal bank for blocks containing non-ASCII UTF-8 label names. -/
public inductive LabelRaw16 where
  | mk (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 : String)

/-- Name stored in slot `i` (`0 ≤ i < 16`) of a `LabelRaw16`. -/
@[expose] public def LabelRaw16.nameAt (b : LabelRaw16) (i : Nat) : String :=
  LabelRaw16.casesOn b fun s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 =>
    bif Nat.blt i 8 then
      bif Nat.blt i 4 then
        bif Nat.blt i 2 then bif Nat.beq i 0 then s0 else s1
        else bif Nat.beq i 2 then s2 else s3
      else
        bif Nat.blt i 6 then bif Nat.beq i 4 then s4 else s5
        else bif Nat.beq i 6 then s6 else s7
    else
      bif Nat.blt i 12 then
        bif Nat.blt i 10 then bif Nat.beq i 8 then s8 else s9
        else bif Nat.beq i 10 then s10 else s11
      else
        bif Nat.blt i 14 then bif Nat.beq i 12 then s12 else s13
        else bif Nat.beq i 14 then s14 else s15

/-- Packed block of up to 32 consecutive labels (`sorted = 0` marks an unoccupied slot):
- `ascii offBits maxBytes keyBits infos keys`: 32 pure-ASCII labels (`offBits`-bit `off` +
  32-bit `rank` + 32-bit `sorted` records in `infos` and `keyBits`-bit `labelKey`s in `keys`).
- `raw32 infos lo hi`: 32 arbitrary UTF-8 labels (`128`-bit `infos` + two 16-string banks). -/
public inductive LabelBlock where
  | ascii (offBits maxBytes keyBits infos keys : Nat)
  | raw32 (infos : Nat) (lo hi : LabelRaw16)

/-- Unpack slot `i` (`0 ≤ i < 32`) of a `LabelBlock` (`none` when `sorted = 0`). -/
@[expose] public def LabelBlock.get? (b : LabelBlock) (i : Nat) : Option LabelEntry :=
  LabelBlock.casesOn b
    (fun offBits maxBytes keyBits infos keys =>
      let w := infos >>> ((offBits + 64) * i)
      let sorted := (w >>> (offBits + 32)) % (2 ^ 32)
      bif Nat.beq sorted 0 then none
      else
        let k := (keys >>> (keyBits * i)) % (2 ^ keyBits)
        some ⟨asciiStrOfKey maxBytes k, w % (2 ^ offBits), (w >>> offBits) % (2 ^ 32), sorted⟩)
    (fun infos lo hi =>
      let w := infos >>> (128 * i)
      let sorted := (w >>> 96) % (2 ^ 32)
      bif Nat.beq sorted 0 then none
      else
        let nm := bif Nat.blt i 16 then lo.nameAt i else hi.nameAt (i - 16)
        some ⟨nm, w % (2 ^ 64), (w >>> 64) % (2 ^ 32), sorted⟩)

/-- Path-indexed binary tree of 32-label blocks: block `1` is the root, and block `b > 1` lives in
the left (`b` even) or right (`b` odd) subtree under block `b / 2`. -/
public inductive LabelTree where
  | leaf
  | node (l : LabelTree) (b : LabelBlock) (r : LabelTree)

/-- Block with 1-based block index `b` (`none` for `b = 0` and for indices outside the tree). -/
@[expose] public def LabelTree.getBlock? : LabelTree → Nat → Option LabelBlock
  | .leaf, _ => none
  | .node l b r, k =>
    bif Nat.beq k 1 then some b
    else bif Nat.beq (k % 2) 0 then l.getBlock? (k / 2)
    else r.getBlock? (k / 2)

/-- Entry with 1-based label index `k` (`none` for `k = 0` and for indices outside the tree). -/
@[expose] public def LabelTree.get? (t : LabelTree) (k : Nat) : Option LabelEntry :=
  bif Nat.beq k 0 then none
  else
    let k0 := k - 1
    Option.casesOn (t.getBlock? (k0 / 32 + 1)) none fun b => b.get? (k0 % 32)

/-- Injective `Nat` sort key of a label name: its UTF-8 bytes, length-sentineled (`encodeBytes`). -/
@[expose] public def labelKey (s : String) : Nat := encodeBytes s.toByteArray.data.toList

/-- Name of the label with index `k`. -/
@[expose] public def LabelTree.name (t : LabelTree) (k : Nat) : String :=
  Option.casesOn (t.get? k) "" fun e => e.name

/-- Untrusted witness accompanying an image literal. -/
public structure ImageWitness where
  labels : LabelTree
  nLabels : Nat
  hints : List Nat
  entryHints : List Nat
  syms : List Nat

/-- Unpack `n` consecutive little-endian 32-bit unsigned integers from `p` onto `tl`. -/
@[expose] public def unpackNat32Onto : Nat → Nat → List Nat → List Nat
  | 0, _, tl => tl
  | n + 1, p, tl => (p % (2 ^ 32)) :: unpackNat32Onto n (p >>> 32) tl

/-- Label resolver of one instruction: only the label with index `h` resolves. -/
@[expose] public def hintLookup (t : LabelTree) (nLabels h : Nat) (sym : String) : Option Nat :=
  if h ≤ nLabels then
    Option.casesOn (t.get? h) none fun e =>
      bif Nat.beq (labelKey sym) (labelKey e.name) then some e.off else none
  else none

/-- Compare bytes `[pc, pc + bs.length)` of the image literal `n` against `bs`. -/
@[expose] public def sliceOk (n pc : Nat) (bs : List UInt8) : Bool :=
  natSlice n pc bs.length == littleEndian bs

/-- The label targeted by a relative branch or call. -/
@[expose] public def instrTarget (ins : Kraken.X64.Instr) : Option String :=
  Option.casesOn (isRelBranchInstr ins)
    (Option.casesOn (isRelCallInstr ins) none fun res =>
      Except.casesOn res (fun _ => none) fun tgt => Sum.casesOn tgt some (fun _ => none))
    (fun b =>
      Except.casesOn b.2.2 (fun _ => none) fun tgt => Sum.casesOn tgt some (fun _ => none))

/-- Walk the program against the image literal `n`. State: byte offset, branch index, index of
the next label, collected `(program string, label index)` pairs. -/
@[expose] public def checkDirs (rc : RelaxChoices) (t : LabelTree) (nLabels n : Nat) :
    List Kraken.X64.Directive → List Nat → Nat → Nat → Nat → List (String × Nat) →
    Option (Nat × Nat × Nat × List (String × Nat))
  | [], _, pc, brIdx, li, acc => some (pc, brIdx, li, acc)
  | .label l :: rest, hints, pc, brIdx, li, acc =>
    Option.casesOn (t.get? li) none fun e =>
      if e.off = pc ∧ e.rank ≤ nLabels ∧ (t.get? e.rank).map (·.sorted) = some li then
        checkDirs rc t nLabels n rest hints pc brIdx (li + 1) ((l, li) :: acc)
      else none
  | .byteArray a :: rest, hints, pc, brIdx, li, acc =>
    if sliceOk n pc a.data.toList then
      checkDirs rc t nLabels n rest hints (pc + a.data.toList.length) brIdx li acc
    else none
  | .word w e :: rest, hints, pc, brIdx, li, acc =>
    Option.casesOn (evalWordBytesX64 w e) none fun bs =>
      if sliceOk n pc bs then checkDirs rc t nLabels n rest hints (pc + bs.length) brIdx li acc
      else none
  | .align _ _ :: _, _, _, _, _, _ | .nop _ :: _, _, _, _, _, _ | .nops _ :: _, _, _, _, _, _ =>
    none
  | .instr _ :: _, [], _, _, _, _ => none
  | .instr ins :: rest, h :: hints, pc, brIdx, li, acc =>
    Option.casesOn (instrTarget ins)
      (Except.casesOn (encodeDirectiveAt rc (hintLookup t nLabels h) pc brIdx (.instr ins))
        (fun _ => none)
        (fun r =>
          if sliceOk n pc r.1 then
            checkDirs rc t nLabels n rest hints (pc + r.1.length) r.2 li acc
          else none))
      (fun sym =>
        Option.casesOn (if h ≤ nLabels then t.get? h else none) none fun e =>
          Except.casesOn (encodeDirectiveAt rc (fun _ => some e.off) pc brIdx (.instr ins))
            (fun _ => none)
            (fun r =>
              if sliceOk n pc r.1 then
                checkDirs rc t nLabels n rest hints (pc + r.1.length) r.2 li ((sym, h) :: acc)
              else none))

/-- Keys along the sorted order are strictly increasing from rank `r` for `fuel` steps. -/
@[expose] public def sortedFrom (t : LabelTree) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, r, prev =>
    Option.casesOn (t.get? r) false fun a =>
      Option.casesOn (t.get? a.sorted) false fun e =>
        let k := labelKey e.name
        Nat.blt prev k && sortedFrom t fuel (r + 1) k

/-- Pairs contributed by the exported entries. -/
@[expose] public def entryPairs : List (String × Nat) → List Nat → List (String × Nat)
  | e :: es, h :: hs => (e.1, h) :: entryPairs es hs
  | _, _ => []

/-- Every exported entry is a label of the table. -/
@[expose] public def entriesOk (t : LabelTree) (nLabels : Nat) :
    List (String × Nat) → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | e :: es, h :: hs =>
    decide (h ≤ nLabels) && (t.get? h).map (·.off) == some e.2 && entriesOk t nLabels es hs

/-- Expected pairs for a list of label indices. -/
@[expose] public def ImageWitness.expectedOf (t : LabelTree) (ks : List Nat) :
    List (String × Nat) :=
  ks.map fun k => (t.name k, k)

/-- Expected pairs. -/
@[expose] public def ImageWitness.expected (w : ImageWitness) : List (String × Nat) :=
  ImageWitness.expectedOf w.labels w.syms

/-- Number of `.instr` directives in a program. -/
@[expose] public def instrCount : Kraken.X64.Program → Nat
  | [] => 0
  | .instr _ :: ds => instrCount ds + 1
  | _ :: ds => instrCount ds

/-- Key of the label at rank `r` in `t` (`0` if missing). -/
@[expose] public def sortedLastKey (t : LabelTree) (r : Nat) : Nat :=
  Option.casesOn (t.get? r) 0 fun a =>
    Option.casesOn (t.get? a.sorted) 0 fun e => labelKey e.name

/-- Per-chunk validation witness: `ds` consumes `hs` hints and runs `checkDirs` from
`(pc₀, br₀, li₀, [])` to `(pc₁, br₁, li₁, ImageWitness.expectedOf t syms)`. -/
public structure DirChunkOk (rc : RelaxChoices) (t : LabelTree) (nL n : Nat)
    (ds : Kraken.X64.Program) (hs : List Nat) (pc₀ pc₁ br₀ br₁ li₀ li₁ : Nat)
    (syms : List Nat) : Prop where
  lenOk : hs.length = instrCount ds
  dirsOk : checkDirs rc t nL n ds hs pc₀ br₀ li₀ [] =
    some (pc₁, br₁, li₁, ImageWitness.expectedOf t syms)

/-- Composable `Prop`-only chain of validated program chunks from `(pc₀, br₀, li₀)` to
`(pc₁, br₁, li₁)`. -/
@[expose] public def DirChainOk (rc : RelaxChoices) (t : LabelTree) (nL n : Nat) :
    List Kraken.X64.Program → Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | [], pc₀, pc₁, br₀, br₁, li₀, li₁ => pc₀ = pc₁ ∧ br₀ = br₁ ∧ li₀ = li₁
  | ds :: rest, pc₀, pc₁, br₀, br₁, li₀, li₁ =>
    ∃ hs syms pcMid brMid liMid,
      DirChunkOk rc t nL n ds hs pc₀ pcMid br₀ brMid li₀ liMid syms ∧
      DirChainOk rc t nL n rest pcMid pc₁ brMid br₁ liMid li₁

/-- The image validator. -/
@[expose] public def checkImage (rc : RelaxChoices) (prog : Kraken.X64.Program) (w : ImageWitness)
    (n len : Nat) (entries : List (String × Nat)) : Option (List (String × Nat)) :=
  if (decide (n >>> (8 * len) = 1) && decide (len < 2 ^ 64) &&
      sortedFrom w.labels w.nLabels 1 0 &&
      entriesOk w.labels w.nLabels entries w.entryHints) = true then
    Option.casesOn
      (checkDirs rc w.labels w.nLabels n prog w.hints 0 0 1 (entryPairs entries w.entryHints))
      none
      (fun r => if r.1 = len ∧ r.2.2.1 = w.nLabels + 1 then some r.2.2.2 else none)
  else none


/-! ## 2. Label Table Lemmas -/

private theorem get?_zero (t : LabelTree) : t.get? 0 = none := rfl

private theorem labelKey_injective {s t : String} (h : labelKey s = labelKey t) : s = t :=
  String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (encodeBytes_injective h)))

private theorem sortedFrom_spec (t : LabelTree) :
    ∀ (fuel r prev : Nat), sortedFrom t fuel r prev = true →
      ∀ r', r ≤ r' → r' < r + fuel →
        ∃ a e, t.get? r' = some a ∧ t.get? a.sorted = some e ∧
          prev < labelKey e.name ∧
          ∀ r'', r' < r'' → r'' < r + fuel →
            ∃ a' e', t.get? r'' = some a' ∧ t.get? a'.sorted = some e' ∧
              labelKey e.name < labelKey e'.name := by
  intro fuel
  induction fuel with
  | zero => intro r prev _ r' h1 h2; omega
  | succ fuel ih =>
    intro r prev h r' h1 h2
    unfold sortedFrom at h
    cases ha : t.get? r with
    | none => rw [ha] at h; cases h
    | some a =>
      rw [ha] at h; dsimp only at h
      cases he : t.get? a.sorted with
      | none => rw [he] at h; cases h
      | some e =>
        rw [he] at h
        simp only [Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨hprev, hrest⟩ := h
        have ih' := ih (r + 1) (labelKey e.name) hrest
        by_cases hr : r' = r
        · subst hr
          refine ⟨a, e, ha, he, hprev, fun r'' h3 h4 => ?_⟩
          obtain ⟨a', e', ha', he', hlt, _⟩ := ih' r'' (by omega) (by omega)
          exact ⟨a', e', ha', he', hlt⟩
        · obtain ⟨a', e', ha', he', hlt, hnext⟩ := ih' r' (by omega) (by omega)
          refine ⟨a', e', ha', he', Nat.lt_trans hprev hlt, fun r'' h3 h4 => ?_⟩
          exact hnext r'' h3 (by omega)

/-- Split `sortedFrom t (f₁ + f₂) r prev` at `f₁ > 0` for chunked label-order checks. -/
public theorem sortedFrom_add (t : LabelTree) (f₁ f₂ : Nat) (hf₁ : 0 < f₁) (r prev : Nat) :
    sortedFrom t (f₁ + f₂) r prev =
      (sortedFrom t f₁ r prev &&
        sortedFrom t f₂ (r + f₁) (sortedLastKey t (r + f₁ - 1))) := by
  induction f₁ generalizing r prev with
  | zero => omega
  | succ f₁' ih =>
    rw [Nat.add_right_comm]
    cases f₁' with
    | zero =>
      simp only [Nat.zero_add, Nat.add_sub_cancel]
      dsimp only [sortedFrom, sortedLastKey]
      cases t.get? r with
      | none => rfl
      | some a =>
        dsimp only
        cases t.get? a.sorted with
        | none => rfl
        | some e => dsimp only; simp only [Bool.and_true]
    | succ k =>
      change sortedFrom t (k + 1 + f₂ + 1) r prev =
        (sortedFrom t (k + 1 + 1) r prev && sortedFrom t f₂ (r + (k + 1 + 1)) _)
      dsimp only [sortedFrom]
      cases t.get? r with
      | none => rfl
      | some a =>
        dsimp only
        cases t.get? a.sorted with
        | none => rfl
        | some e =>
          dsimp only
          have ih' := ih (by omega) (r + 1) (labelKey e.name)
          dsimp only [sortedFrom] at ih'
          rw [ih', show r + 1 + (k + 1) = r + (k + 1 + 1) from by omega, ← Bool.and_assoc]

/-- Combine two adjacent `sortedFrom` slices into `sortedFrom t (f₁ + f₂) r prev = true`. -/
public theorem sortedFrom_add_of {t : LabelTree} {f₁ f₂ : Nat} (hf₁ : 0 < f₁) {r prev : Nat}
    (h₁ : sortedFrom t f₁ r prev = true)
    (h₂ : sortedFrom t f₂ (r + f₁) (sortedLastKey t (r + f₁ - 1)) = true) :
    sortedFrom t (f₁ + f₂) r prev = true := by
  rw [sortedFrom_add t f₁ f₂ hf₁ r prev, h₁, h₂]; rfl

/-- Two table entries with the same name are the same entry. -/
private theorem label_index_unique {t : LabelTree} {N : Nat} (hs : sortedFrom t N 1 0 = true)
    {k₁ k₂ : Nat} {e₁ e₂ : LabelEntry} (hk₁ : t.get? k₁ = some e₁) (hk₂ : t.get? k₂ = some e₂)
    (hr₁ : e₁.rank ≤ N) (hr₂ : e₂.rank ≤ N)
    (hb₁ : (t.get? e₁.rank).map (·.sorted) = some k₁)
    (hb₂ : (t.get? e₂.rank).map (·.sorted) = some k₂)
    (hname : e₁.name = e₂.name) : k₁ = k₂ := by
  have hpos : ∀ {e : LabelEntry} {k : Nat}, (t.get? e.rank).map (·.sorted) = some k →
      1 ≤ e.rank := by
    intro e k hb
    rcases Nat.eq_zero_or_pos e.rank with h0 | h0
    · rw [h0, get?_zero] at hb; cases hb
    · exact h0
  have hat : ∀ {e : LabelEntry} {k : Nat}, t.get? k = some e → e.rank ≤ N →
      (t.get? e.rank).map (·.sorted) = some k →
      ∀ r'', e.rank < r'' → r'' < 1 + N → ∀ {e' : LabelEntry} {k' : Nat},
        t.get? k' = some e' → (t.get? r'').map (·.sorted) = some k' →
        labelKey e.name < labelKey e'.name := by
    intro e k hk hr hb
    obtain ⟨a, e0, ha, he0, _, hnext⟩ :=
      sortedFrom_spec t N 1 0 hs e.rank (hpos hb) (by omega)
    rw [ha] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    rw [hb, hk] at he0
    cases he0
    intro r'' h1 h2 e' k' hk' hb'
    obtain ⟨a', e0', ha', he0', hlt⟩ := hnext r'' h1 h2
    rw [ha'] at hb'
    simp only [Option.map_some, Option.some.injEq] at hb'
    rw [hb', hk'] at he0'
    cases he0'
    exact hlt
  have hn₁ := hat hk₁ hr₁ hb₁
  have hn₂ := hat hk₂ hr₂ hb₂
  rcases Nat.lt_trichotomy e₁.rank e₂.rank with hlt | heq | hgt
  · have := hn₁ e₂.rank hlt (by omega) hk₂ hb₂
    rw [hname] at this; omega
  · rw [heq, hb₂] at hb₁; exact (Option.some.inj hb₁).symm
  · have := hn₂ e₁.rank hgt (by omega) hk₁ hb₁
    rw [hname] at this; omega

/-! ## 3. Label Counting -/

/-- `true` exactly on label directives. -/
private def isLabel : Kraken.X64.Directive → Bool
  | .label _ => true
  | _ => false

/-- Index (from `1`) that the walk assigns to a label at directive index `j`. -/
private def lblIdx (prog : List Kraken.X64.Directive) (j : Nat) : Nat :=
  (prog.take j).countP isLabel + 1

private theorem lblIdx_succ {prog : List Kraken.X64.Directive} {j : Nat} {d : Kraken.X64.Directive}
    (h : prog[j]? = some d) :
    lblIdx prog (j + 1) = lblIdx prog j + (if isLabel d then 1 else 0) := by
  simp only [lblIdx, List.take_add_one, h, Option.toList_some, List.countP_append,
    List.countP_singleton]
  omega

private theorem lblIdx_mono (prog : List Kraken.X64.Directive) {j k : Nat} (h : j ≤ k) :
    lblIdx prog j ≤ lblIdx prog k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [lblIdx, List.take_add, List.countP_append]
  omega

private theorem lblIdx_lt {prog : List Kraken.X64.Directive} {j k : Nat} {l : String}
    (hj : prog[j]? = some (.label l)) (h : j < k) : lblIdx prog j < lblIdx prog k := by
  have h1 : lblIdx prog (j + 1) = lblIdx prog j + 1 := by rw [lblIdx_succ hj]; rfl
  have h2 := lblIdx_mono prog (show j + 1 ≤ k from h)
  omega

private theorem lblIdx_surj (prog : List Kraken.X64.Directive) :
    ∀ (m k : Nat), 1 ≤ k → k < lblIdx prog m →
      ∃ j l, j < m ∧ prog[j]? = some (.label l) ∧ lblIdx prog j = k := by
  intro m
  induction m with
  | zero => intro k h1 h2; simp [lblIdx] at h2; omega
  | succ m ih =>
    intro k h1 h2
    cases hd : prog[m]? with
    | none =>
      have hle : prog.length ≤ m := by
        rcases Nat.lt_or_ge m prog.length with h | h
        · rw [List.getElem?_eq_getElem h] at hd; cases hd
        · exact h
      have heq : lblIdx prog (m + 1) = lblIdx prog m := by
        simp only [lblIdx, List.take_of_length_le hle,
          List.take_of_length_le (Nat.le_succ_of_le hle)]
      rw [heq] at h2
      obtain ⟨j, l, hj, hgj, hk⟩ := ih k h1 h2
      exact ⟨j, l, Nat.lt_succ_of_lt hj, hgj, hk⟩
    | some d =>
      have hs := lblIdx_succ hd
      cases d with
      | label l =>
        simp only [isLabel, ↓reduceIte] at hs
        by_cases hk : k = lblIdx prog m
        · exact ⟨m, l, Nat.lt_succ_self m, hd, hk.symm⟩
        · obtain ⟨j, l', hj, hgj, hk'⟩ := ih k h1 (by omega)
          exact ⟨j, l', Nat.lt_succ_of_lt hj, hgj, hk'⟩
      | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ =>
        simp only [isLabel, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs
        obtain ⟨j, l', hj, hgj, hk'⟩ := ih k h1 (by omega)
        exact ⟨j, l', Nat.lt_succ_of_lt hj, hgj, hk'⟩

/-! ## 4. Per-Directive Layout Facts -/

/-- Byte offset of directive `j` in the layout of `prog` at `base`. -/
private abbrev offAt (rc : RelaxChoices) (prog : Program) (base : Int64) (j : Nat) : Nat :=
  ((mkX64V2Layout rc prog base).apply prog).sizeBefore j

private theorem sizeBefore_succ' (rc : RelaxChoices) (prog : Kraken.X64.Program) (base : Int64)
    {i : Nat} {d : Kraken.X64.Directive} (hgi : prog[i]? = some d) :
    offAt rc prog base (i + 1) = offAt rc prog base i +
      (mkX64V2Layout rc prog base).size d i :=
  Kraken.Executable.sizeBefore_succ _
    (c := ⟨d, (mkX64V2Layout rc prog base).size d i⟩)
    (by rw [Kraken.LayoutSpec.apply_getElem?, hgi]; rfl)

private theorem brIdxAt_succ' {prog : Kraken.X64.Program} {i : Nat} {d : Kraken.X64.Directive}
    (hgi : prog[i]? = some d) : brIdxAt prog (i + 1) 0 = brIdxStep d (brIdxAt prog i 0) := by
  obtain ⟨hi, hd⟩ := List.getElem?_eq_some_iff.mp hgi
  rw [brIdxAt_succ prog i 0 hi, hd]

private theorem instr_size {rc : RelaxChoices} {prog : Kraken.X64.Program} (base : Int64)
    {i : Nat} {ins : Kraken.X64.Instr} {bs : List UInt8} {br' pc : Nat} {L : String → Option Nat}
    (hgi : prog[i]? = some (.instr ins))
    (hemit : encodeDirectiveAt rc L pc (brIdxAt prog i 0) (.instr ins) = .ok (bs, br')) :
    (mkX64V2Layout rc prog base).size (.instr ins) i =
      bs.length ∧ br' = brIdxAt prog (i + 1) 0 := by
  have hst := (encodeDirectiveAt_instr_sound (lookup := L) (0 : Int64)
    (labels := fun sym => match L sym with
      | some tpc => (0 : Int64) + Int64.ofNat tpc | none => 0)
    (fun sym tpc h => by simp [h]) hemit).1
  have hne : bs.length ≠ 0 := by have := hst.2.1; omega
  refine ⟨?_, ?_⟩
  · change v2InstrSize rc prog i = bs.length
    dsimp only [v2InstrSize]; rw [hgi]; dsimp only; rw [hst.1]; simp [hne]
  · rw [brIdxAt_succ' hgi]; exact dirByteLen_brIdx hst.1

private theorem word_length {w : Nat} {e : ConstExpr} {bs : List UInt8}
    (hew : evalWordBytesX64 w e = some bs) : bs.length = w := by
  dsimp only [evalWordBytesX64] at hew
  split at hew
  · cases hew
  · cases hev : evalConstInt e with
    | error _ => rw [hev] at hew; cases hew
    | ok v =>
      rw [hev] at hew; simp only [Option.some.injEq] at hew
      rw [← hew, Int.toBytes_length]

/-- For a label-targeted branch or call, the encoding depends on the resolver only through its
value at the target. -/
private theorem encodeDirectiveAt_target_congr {rc : RelaxChoices} {L L' : String → Option Nat}
    {pc br : Nat} {ins : Kraken.X64.Instr} {sym : String}
    (ht : instrTarget ins = some sym) (hL : L sym = L' sym) :
    encodeDirectiveAt rc L pc br (.instr ins) = encodeDirectiveAt rc L' pc br (.instr ins) := by
  unfold instrTarget at ht
  unfold encodeDirectiveAt
  cases hbr : isRelBranchInstr ins with
  | some b =>
    rcases b with ⟨isJcc, cc, res⟩
    rw [hbr] at ht
    cases res with
    | error _ => cases ht
    | ok tgt =>
      cases tgt with
      | inr _ => cases ht
      | inl s =>
        simp only [Option.some.injEq] at ht
        subst ht
        simp only [hbr, bind, Except.bind]
        rw [hL]
  | none =>
    rw [hbr] at ht; dsimp only at ht ⊢
    cases hc : isRelCallInstr ins with
    | none => rw [hc] at ht; cases ht
    | some res =>
      rw [hc] at ht
      cases res with
      | error _ => cases ht
      | ok tgt =>
        cases tgt with
        | inr _ => cases ht
        | inl s =>
          simp only [Option.some.injEq] at ht
          subst ht
          simp only [hbr, bind, Except.bind]
          rw [hL]

/-! ## 5. Soundness of the Walk -/

/-- What a successful walk establishes about directive `d` at index `j`. -/
private def DirFact (rc : RelaxChoices) (prog : Kraken.X64.Program) (base : Int64)
    (t : LabelTree) (N n j : Nat) : Kraken.X64.Directive → Prop
  | .label l => ∃ e, t.get? (lblIdx prog j) = some e ∧ l = e.name ∧
      e.off = offAt rc prog base j ∧ e.rank ≤ N ∧
      (t.get? e.rank).map (·.sorted) = some (lblIdx prog j)
  | .byteArray a => sliceOk n (offAt rc prog base j) a.data.toList = true
  | .word w e => ∃ bs, evalWordBytesX64 w e = some bs ∧
      sliceOk n (offAt rc prog base j) bs = true
  | .align _ _ | .nop _ | .nops _ => False
  | .instr ins => ∃ h bs br',
      encodeDirectiveAt rc (hintLookup t N h) (offAt rc prog base j) (brIdxAt prog j 0)
        (.instr ins) = .ok (bs, br') ∧
      sliceOk n (offAt rc prog base j) bs = true

private theorem checkDirs_sound (rc : RelaxChoices) (prog : Kraken.X64.Program) (base : Int64)
    (t : LabelTree) (N n pcF brF liF : Nat) (colF : List (String × Nat))
    (hcol : ∀ p ∈ colF, p.1 = t.name p.2) :
    ∀ (rest : List Kraken.X64.Directive) (hints : List Nat) (i pc br li : Nat)
      (acc : List (String × Nat)),
      i ≤ prog.length → rest = prog.drop i → pc = offAt rc prog base i →
      br = brIdxAt prog i 0 → li = lblIdx prog i →
      checkDirs rc t N n rest hints pc br li acc = some (pcF, brF, liF, colF) →
      pcF = offAt rc prog base prog.length ∧ liF = lblIdx prog prog.length ∧
      (∀ p ∈ acc, p ∈ colF) ∧
      ∀ j d, i ≤ j → prog[j]? = some d → DirFact rc prog base t N n j d := by
  intro rest
  induction rest with
  | nil =>
    intro hints i pc br li acc hi hdrop hpc _ hli h
    have heq : i = prog.length := Nat.le_antisymm hi (List.drop_eq_nil_iff.mp hdrop.symm)
    subst heq
    dsimp only [checkDirs] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, rfl, rfl⟩ := h
    refine ⟨hpc, hli, fun p hp => hp, fun j d hj hd => ?_⟩
    rw [List.getElem?_eq_none hj] at hd; cases hd
  | cons d rest' ih =>
    intro hints i pc br li acc hi hdrop hpc hbr hli h
    have hi_lt : i < prog.length := by
      rcases Nat.lt_or_ge i prog.length with h' | h'
      · exact h'
      · rw [List.drop_of_length_le h'] at hdrop; cases hdrop
    rw [List.drop_eq_getElem_cons hi_lt] at hdrop
    injection hdrop with hdi hdrop'
    have hgi : prog[i]? = some d := by rw [List.getElem?_eq_getElem hi_lt, hdi]
    have hsb := sizeBefore_succ' rc prog base hgi
    have hbrS := brIdxAt_succ' hgi
    have hliS := lblIdx_succ hgi
    have fin : ∀ (acc' : List (String × Nat)),
        (pcF = offAt rc prog base prog.length ∧ liF = lblIdx prog prog.length ∧
          (∀ p ∈ acc', p ∈ colF) ∧
          ∀ j d', i + 1 ≤ j → prog[j]? = some d' → DirFact rc prog base t N n j d') →
        (∀ p ∈ acc, p ∈ acc') →
        ((∀ p ∈ acc', p ∈ colF) → DirFact rc prog base t N n i d) →
        pcF = offAt rc prog base prog.length ∧ liF = lblIdx prog prog.length ∧
          (∀ p ∈ acc, p ∈ colF) ∧
          ∀ j d', i ≤ j → prog[j]? = some d' → DirFact rc prog base t N n j d' := by
      intro acc' ⟨h1, h2, h3, h4⟩ hsub hfact
      refine ⟨h1, h2, fun p hp => h3 p (hsub p hp), fun j d' hj hd' => ?_⟩
      by_cases hji : j = i
      · subst hji; rw [hgi] at hd'; cases hd'; exact hfact h3
      · exact h4 j d' (by omega) hd'
    cases d with
    | label l =>
      dsimp only [checkDirs] at h
      cases he : t.get? li with
      | none => rw [he] at h; cases h
      | some e =>
        rw [he] at h; dsimp only at h
        split at h
        · next hc =>
          obtain ⟨hoff, hrank, hback⟩ := hc
          refine fin ((l, li) :: acc)
            (ih hints (i + 1) pc br (li + 1) ((l, li) :: acc) (Nat.succ_le_of_lt hi_lt) hdrop'
              (by rw [hsb, hpc]; rfl) (by rw [hbrS, hbr]; rfl)
              (by rw [hliS, hli]; rfl) h)
            (fun p hp => List.mem_cons_of_mem _ hp) (fun h3 => ?_)
          have hname : l = t.name li := hcol (l, li) (h3 _ List.mem_cons_self)
          dsimp only [LabelTree.name] at hname
          rw [he] at hname
          exact ⟨e, hli ▸ he, hname, hoff.trans hpc, hrank, hli ▸ hback⟩
        · cases h
    | byteArray a =>
      dsimp only [checkDirs] at h
      split at h
      · next hsl =>
        refine fin acc
          (ih hints (i + 1) _ br li acc (Nat.succ_le_of_lt hi_lt) hdrop'
            (by rw [hsb, hpc]; rfl) (by rw [hbrS, hbr]; rfl)
            (by rw [hliS, hli]; rfl) h)
          (fun p hp => hp) (fun _ => ?_)
        show sliceOk n (offAt rc prog base i) a.data.toList = true
        rw [← hpc]; exact hsl
      · cases h
    | word w e =>
      dsimp only [checkDirs] at h
      cases hew : evalWordBytesX64 w e with
      | none => rw [hew] at h; cases h
      | some bs =>
        rw [hew] at h; dsimp only at h
        split at h
        · next hsl =>
          refine fin acc
            (ih hints (i + 1) _ br li acc (Nat.succ_le_of_lt hi_lt) hdrop'
              (by rw [hsb, hpc, word_length hew]; rfl) (by rw [hbrS, hbr]; rfl)
              (by rw [hliS, hli]; rfl) h)
            (fun p hp => hp) (fun _ => ?_)
          exact ⟨bs, hew, hpc ▸ hsl⟩
        · cases h
    | align _ _ | nop _ | nops _ => dsimp only [checkDirs] at h; cases h
    | instr ins =>
      cases hints with
      | nil => dsimp only [checkDirs] at h; cases h
      | cons hh hints' =>
        dsimp only [checkDirs] at h
        cases ht : instrTarget ins with
        | none =>
          rw [ht] at h; dsimp only at h
          cases hemit : encodeDirectiveAt rc (hintLookup t N hh) pc br (.instr ins) with
          | error _ => rw [hemit] at h; cases h
          | ok r =>
            rcases r with ⟨bs, br'⟩
            rw [hemit] at h; dsimp only at h
            split at h
            · next hsl =>
              obtain ⟨hsz, hbr'⟩ := instr_size base hgi (hbr ▸ hemit)
              refine fin acc
                (ih hints' (i + 1) _ br' li acc (Nat.succ_le_of_lt hi_lt) hdrop'
                  (by rw [hsb, hpc, hsz]) hbr' (by rw [hliS, hli]; rfl) h)
                (fun p hp => hp) (fun _ => ?_)
              exact ⟨hh, bs, br', by rw [← hpc, ← hbr]; exact hemit, hpc ▸ hsl⟩
            · cases h
        | some sym =>
          rw [ht] at h; dsimp only at h
          cases hg : (if hh ≤ N then t.get? hh else none) with
          | none => rw [hg] at h; cases h
          | some e =>
            rw [hg] at h; dsimp only at h
            cases hemit : encodeDirectiveAt rc (fun _ => some e.off) pc br (.instr ins) with
            | error _ => rw [hemit] at h; cases h
            | ok r =>
              rcases r with ⟨bs, br'⟩
              rw [hemit] at h; dsimp only at h
              split at h
              · next hsl =>
                obtain ⟨hsz, hbr'⟩ := instr_size base hgi (hbr ▸ hemit)
                refine fin ((sym, hh) :: acc)
                  (ih hints' (i + 1) _ br' li ((sym, hh) :: acc) (Nat.succ_le_of_lt hi_lt) hdrop'
                    (by rw [hsb, hpc, hsz]) hbr' (by rw [hliS, hli]; rfl) h)
                  (fun p hp => List.mem_cons_of_mem _ hp) (fun h3 => ?_)
                have hname : sym = t.name hh := hcol (sym, hh) (h3 _ List.mem_cons_self)
                have hle : hh ≤ N := by
                  by_cases hle : hh ≤ N
                  · exact hle
                  · simp [hle] at hg
                have hget : t.get? hh = some e := by simpa [hle] using hg
                dsimp only [LabelTree.name] at hname
                rw [hget] at hname
                have hL : hintLookup t N hh sym = (fun _ : String => some e.off) sym := by
                  dsimp only [hintLookup]; simp only [hle, ↓reduceIte, hget, hname, Nat.beq_refl,
                    Bool.cond_true]
                refine ⟨hh, bs, br', ?_, hpc ▸ hsl⟩
                rw [← hpc, ← hbr, encodeDirectiveAt_target_congr (L' := fun _ => some e.off) ht hL]
                exact hemit
              · cases h

/-! ## 6. Soundness of `checkImage` and Chunked Chains -/

/-- Every pair produced by `ImageWitness.expectedOf t ks` names row `p.2` in `t`. -/
public theorem ImageWitness.mem_expectedOf (t : LabelTree) (ks : List Nat) :
    ∀ p ∈ ImageWitness.expectedOf t ks, p.1 = t.name p.2 := by
  intro p hp
  simp only [ImageWitness.expectedOf, List.mem_map] at hp
  obtain ⟨k, _, rfl⟩ := hp
  rfl

private theorem expected_name (w : ImageWitness) :
    ∀ p ∈ w.expected, p.1 = w.labels.name p.2 :=
  ImageWitness.mem_expectedOf w.labels w.syms

private theorem checkDirs_cons_some (rc : RelaxChoices) (t : LabelTree) (nL n : Nat)
    {d : Kraken.X64.Directive} {rest : Kraken.X64.Program} {hs : List Nat} {pc br li : Nat}
    {acc : List (String × Nat)} {out : Nat × Nat × Nat × List (String × Nat)}
    (h : checkDirs rc t nL n (d :: rest) hs pc br li acc = some out) :
    ∃ (hs' : List Nat) (pc' br' li' : Nat) (ps : List (String × Nat)),
      checkDirs rc t nL n rest hs' pc' br' li' (ps ++ acc) = some out ∧
      (∀ ds₂ acc₂, checkDirs rc t nL n (d :: ds₂) hs pc br li acc₂ =
        checkDirs rc t nL n ds₂ hs' pc' br' li' (ps ++ acc₂)) ∧
      (∀ hs₂, hs.length = instrCount (d :: rest) →
        hs'.length = instrCount rest ∧
        ∀ ds₂ acc₂, checkDirs rc t nL n (d :: ds₂) (hs ++ hs₂) pc br li acc₂ =
          checkDirs rc t nL n ds₂ (hs' ++ hs₂) pc' br' li' (ps ++ acc₂)) := by
  cases d with
  | label l =>
    dsimp only [checkDirs] at h
    cases hg : t.get? li with
    | none => rw [hg] at h; cases h
    | some e =>
      rw [hg] at h; dsimp only at h
      split at h
      · next hc =>
        have hstep (hs₂ ds₂ acc₂) :
            checkDirs rc t nL n (.label l :: ds₂) hs₂ pc br li acc₂ =
              checkDirs rc t nL n ds₂ hs₂ pc br (li + 1) ([(l, li)] ++ acc₂) := by
          dsimp only [checkDirs, List.cons_append, List.nil_append]; rw [hg]; dsimp only
          simp only [hc, and_self, ↓reduceIte]
        exact ⟨hs, pc, br, li + 1, [(l, li)], h, hstep hs,
          fun hs₂ hlen => ⟨hlen, hstep (hs ++ hs₂)⟩⟩
      · cases h
  | byteArray a =>
    dsimp only [checkDirs] at h
    split at h
    · next hsl =>
      exact ⟨hs, pc + a.data.toList.length, br, li, [], h,
        fun _ _ => by dsimp only [checkDirs, List.nil_append]; simp only [hsl, ↓reduceIte],
        fun _ hlen => ⟨hlen,
          fun _ _ => by dsimp only [checkDirs, List.nil_append]; simp only [hsl, ↓reduceIte]⟩⟩
    · cases h
  | word w e =>
    dsimp only [checkDirs] at h
    cases hew : evalWordBytesX64 w e with
    | none => rw [hew] at h; cases h
    | some bs =>
      rw [hew] at h; dsimp only at h
      split at h
      · next hsl =>
        exact ⟨hs, pc + bs.length, br, li, [], h,
          fun _ _ => by
            dsimp only [checkDirs, List.nil_append]; rw [hew]; dsimp only
            simp only [hsl, ↓reduceIte],
          fun _ hlen => ⟨hlen, fun _ _ => by
            dsimp only [checkDirs, List.nil_append]; rw [hew]; dsimp only
            simp only [hsl, ↓reduceIte]⟩⟩
      · cases h
  | align _ _ | nop _ | nops _ => dsimp only [checkDirs] at h; cases h
  | instr ins =>
    cases hs with
    | nil => dsimp only [checkDirs] at h; cases h
    | cons hh hs' =>
      dsimp only [checkDirs] at h
      cases ht : instrTarget ins with
      | some sym =>
        rw [ht] at h; dsimp only at h
        cases hg : (if hh ≤ nL then t.get? hh else none) with
        | none => rw [hg] at h; cases h
        | some e =>
          rw [hg] at h; dsimp only at h
          cases henc : encodeDirectiveAt rc (fun _ => some e.off) pc br (.instr ins) with
          | error _ => rw [henc] at h; cases h
          | ok r =>
            rcases r with ⟨bs, br'⟩; rw [henc] at h; dsimp only at h
            split at h
            · next hsl =>
              have hstep (hs₂ ds₂ acc₂) :
                  checkDirs rc t nL n (.instr ins :: ds₂) (hh :: hs₂) pc br li acc₂ =
                    checkDirs rc t nL n ds₂ hs₂ (pc + bs.length) br' li ((sym, hh) :: acc₂) := by
                dsimp only [checkDirs]; rw [ht]; dsimp only; rw [hg]; dsimp only
                rw [henc]; dsimp only; simp only [hsl, ↓reduceIte]
              exact ⟨hs', pc + bs.length, br', li, [(sym, hh)], h, hstep hs',
                fun hs₂ hlen => ⟨Nat.succ.inj hlen, hstep (hs' ++ hs₂)⟩⟩
            · cases h
      | none =>
        rw [ht] at h; dsimp only at h
        cases henc : encodeDirectiveAt rc (hintLookup t nL hh) pc br (.instr ins) with
        | error _ => rw [henc] at h; cases h
        | ok r =>
          rcases r with ⟨bs, br'⟩; rw [henc] at h; dsimp only at h
          split at h
          · next hsl =>
            have hstep (hs₂ ds₂ acc₂) :
                checkDirs rc t nL n (.instr ins :: ds₂) (hh :: hs₂) pc br li acc₂ =
                  checkDirs rc t nL n ds₂ hs₂ (pc + bs.length) br' li acc₂ := by
              dsimp only [checkDirs]; rw [ht]; dsimp only; rw [henc]; dsimp only
              simp only [hsl, ↓reduceIte]
            exact ⟨hs', pc + bs.length, br', li, [], h, hstep hs',
              fun hs₂ hlen => ⟨Nat.succ.inj hlen, hstep (hs' ++ hs₂)⟩⟩
          · cases h

/-- Shifting the initial accumulator `acc₁` of `checkDirs` by `++ acc₂` appends `++ acc₂` to the
output list. -/
public theorem checkDirs_acc_shift (rc : RelaxChoices) (t : LabelTree) (nL n : Nat) :
    ∀ (ds : Kraken.X64.Program) (hs : List Nat) (pc br li : Nat)
      (acc₁ acc₂ col : List (String × Nat)) {pc' br' li' : Nat},
      checkDirs rc t nL n ds hs pc br li acc₁ = some (pc', br', li', col) →
      checkDirs rc t nL n ds hs pc br li (acc₁ ++ acc₂) = some (pc', br', li', col ++ acc₂) := by
  intro ds; induction ds with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _ h
    dsimp only [checkDirs] at h ⊢; simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons _ rest ih =>
    intro _ _ _ _ acc₁ acc₂ col _ _ _ h
    obtain ⟨hs', pc', br', li', ps, h₁, heq, _⟩ := checkDirs_cons_some rc t nL n h
    rw [heq rest (acc₁ ++ acc₂), ← List.append_assoc]
    exact ih hs' pc' br' li' (ps ++ acc₁) acc₂ col h₁

/-- Starting `checkDirs` from `acc` instead of `[]` appends `acc` onto the collected pairs. -/
public theorem checkDirs_acc (rc : RelaxChoices) (t : LabelTree) (nL n : Nat)
    (ds : Kraken.X64.Program) (hs : List Nat) (pc br li : Nat)
    (acc col : List (String × Nat)) {pc' br' li' : Nat}
    (h : checkDirs rc t nL n ds hs pc br li [] = some (pc', br', li', col)) :
    checkDirs rc t nL n ds hs pc br li acc = some (pc', br', li', col ++ acc) :=
  checkDirs_acc_shift rc t nL n ds hs pc br li [] acc col h

/-- Append composition for `checkDirs` when `hs₁.length = instrCount ds₁`. -/
public theorem checkDirs_append_of (rc : RelaxChoices) (t : LabelTree) (nL n : Nat) :
    ∀ {ds₁ ds₂ : Kraken.X64.Program} {hs₁ hs₂ : List Nat},
      hs₁.length = instrCount ds₁ →
      ∀ {pc₀ pc₁ pc₂ br₀ br₁ br₂ li₀ li₁ li₂ : Nat} {acc col₁ col₂ : List (String × Nat)},
        checkDirs rc t nL n ds₁ hs₁ pc₀ br₀ li₀ acc = some (pc₁, br₁, li₁, col₁) →
        checkDirs rc t nL n ds₂ hs₂ pc₁ br₁ li₁ col₁ = some (pc₂, br₂, li₂, col₂) →
        checkDirs rc t nL n (ds₁ ++ ds₂) (hs₁ ++ hs₂) pc₀ br₀ li₀ acc =
          some (pc₂, br₂, li₂, col₂) := by
  intro ds₁; induction ds₁ with
  | nil =>
    intro _ hs₁ _ hlen _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂
    have hnil : hs₁ = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
    dsimp only [checkDirs] at h₁; simp only [Option.some.injEq, Prod.mk.injEq] at h₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h₁; exact h₂
  | cons _ rest ih =>
    intro ds₂ _ hs₂ hlen _ _ _ _ _ _ _ _ _ acc _ _ h₁ h₂
    obtain ⟨hs', _, _, _, _, h₁', _, happ⟩ := checkDirs_cons_some rc t nL n h₁
    obtain ⟨hlen', heq⟩ := happ hs₂ hlen
    rw [List.cons_append, heq (rest ++ ds₂) acc]
    exact ih hlen' h₁' h₂

private theorem dirChainOk_sound (rc : RelaxChoices) (t : LabelTree) (nL n : Nat) :
    ∀ (chunks : List Kraken.X64.Program) (pc₀ pc₁ br₀ br₁ li₀ li₁ : Nat)
      (acc : List (String × Nat)),
      (∀ p ∈ acc, p.1 = t.name p.2) →
      DirChainOk rc t nL n chunks pc₀ pc₁ br₀ br₁ li₀ li₁ →
      ∃ hs col,
        checkDirs rc t nL n chunks.flatten hs pc₀ br₀ li₀ acc = some (pc₁, br₁, li₁, col) ∧
        ∀ p ∈ col, p.1 = t.name p.2
  | [], pc₀, pc₁, br₀, br₁, li₀, li₁, acc, hacc, ⟨hpc, hbr, hli⟩ => by
    subst hpc hbr hli
    exact ⟨[], acc, rfl, hacc⟩
  | ds :: rest, pc₀, pc₁, br₀, br₁, li₀, li₁, acc, hacc,
      ⟨hs, syms, pcMid, brMid, liMid, hchunk, hrest⟩ => by
    have h₁ : checkDirs rc t nL n ds hs pc₀ br₀ li₀ acc =
        some (pcMid, brMid, liMid, ImageWitness.expectedOf t syms ++ acc) :=
      checkDirs_acc rc t nL n ds hs pc₀ br₀ li₀ acc _ hchunk.dirsOk
    have hacc' : ∀ p ∈ ImageWitness.expectedOf t syms ++ acc, p.1 = t.name p.2 := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact ImageWitness.mem_expectedOf t syms p hp
      · exact hacc p hp
    obtain ⟨hsRest, col, h₂, hcol⟩ :=
      dirChainOk_sound rc t nL n rest pcMid pc₁ brMid br₁ liMid li₁
        (ImageWitness.expectedOf t syms ++ acc) hacc' hrest
    exact ⟨hs ++ hsRest, col,
      checkDirs_append_of rc t nL n hchunk.lenOk h₁ h₂, hcol⟩

private theorem checkImage_parts {rc : RelaxChoices} {prog : Kraken.X64.Program} {w : ImageWitness}
    {n len : Nat} {entries : List (String × Nat)}
    (h : checkImage rc prog w n len entries = some w.expected) :
    n >>> (8 * len) = 1 ∧ len < 2 ^ 64 ∧ sortedFrom w.labels w.nLabels 1 0 = true ∧
    entriesOk w.labels w.nLabels entries w.entryHints = true ∧
    ∃ br, checkDirs rc w.labels w.nLabels n prog w.hints 0 0 1
        (entryPairs entries w.entryHints) = some (len, br, w.nLabels + 1, w.expected) := by
  unfold checkImage at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hsh, hlen⟩, hsorted⟩, hent⟩ := hc
    refine ⟨hsh, hlen, hsorted, hent, ?_⟩
    cases hw : checkDirs rc w.labels w.nLabels n prog w.hints 0 0 1
        (entryPairs entries w.entryHints) with
    | none => rw [hw] at h; cases h
    | some r =>
      rcases r with ⟨pc, br, li, col⟩
      rw [hw] at h; dsimp only at h
      split at h
      · next hc2 =>
        obtain ⟨rfl, rfl⟩ := hc2
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨br, rfl⟩
      · cases h
  · cases h

private theorem entriesOk_spec {t : LabelTree} {N : Nat} :
    ∀ (es : List (String × Nat)) (hs : List Nat), entriesOk t N es hs = true →
      ∀ e ∈ es, ∃ h en, (e.1, h) ∈ entryPairs es hs ∧ h ≤ N ∧ t.get? h = some en ∧
        en.off = e.2
  | [], _, _, e, he => by cases he
  | _ :: _, [], h, _, _ => by cases h
  | e0 :: es, h0 :: hs, h, e, he => by
    dsimp only [entriesOk] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hle, hoff⟩, hrest⟩ := h
    rcases List.mem_cons.mp he with rfl | he'
    · cases hg : t.get? h0 with
      | none => rw [hg] at hoff; cases hoff
      | some en =>
        rw [hg] at hoff
        simp only [Option.map_some, Option.some.injEq] at hoff
        exact ⟨h0, en, List.mem_cons_self, hle, hg, hoff⟩
    · obtain ⟨h', en, hm, hle', hg, ho⟩ := entriesOk_spec es hs hrest e he'
      exact ⟨h', en, List.mem_cons_of_mem _ hm, hle', hg, ho⟩

private theorem labels_unique_of_facts {rc : RelaxChoices} {prog : Program} {base : Int64}
    {t : LabelTree} {N n : Nat} (hs : sortedFrom t N 1 0 = true)
    (hfacts : ∀ j d, prog[j]? = some d → DirFact rc prog base t N n j d) :
    ∀ (i j : Nat) (l : String),
      prog[i]? = some (.label l) → prog[j]? = some (.label l) → i = j := by
  intro i j l hi hj
  obtain ⟨e₁, hk₁, hn₁, _, hr₁, hb₁⟩ := hfacts i _ hi
  obtain ⟨e₂, hk₂, hn₂, _, hr₂, hb₂⟩ := hfacts j _ hj
  have hidx := label_index_unique hs hk₁ hk₂ hr₁ hr₂ hb₁ hb₂ (hn₁.symm.trans hn₂)
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := lblIdx_lt hi h; omega
  · exact h
  · have := lblIdx_lt hj h; omega

private theorem resolve_of_facts {rc : RelaxChoices} {prog : Kraken.X64.Program} {base : Int64}
    {t : LabelTree} {N n : Nat}
    (hfacts : ∀ j d, prog[j]? = some d → DirFact rc prog base t N n j d)
    (hN : lblIdx prog prog.length = N + 1) {hh : Nat} {sym : String} {tpc : Nat}
    (hl : hintLookup t N hh sym = some tpc) :
    ∃ k, prog[k]? = some (.label sym) ∧ offAt rc prog base k = tpc := by
  unfold hintLookup at hl
  split at hl
  · next hle =>
    cases hg : t.get? hh with
    | none => rw [hg] at hl; cases hl
    | some e =>
      rw [hg] at hl; dsimp only at hl
      cases hk : Nat.beq (labelKey sym) (labelKey e.name) with
      | false => rw [hk, Bool.cond_false] at hl; cases hl
      | true =>
        rw [hk, Bool.cond_true] at hl
        have hsym : sym = e.name := labelKey_injective (Nat.eq_of_beq_eq_true hk)
        have hoff : e.off = tpc := Option.some.inj hl
        have hpos : 1 ≤ hh := by
          rcases Nat.eq_zero_or_pos hh with h0 | h0
          · rw [h0, get?_zero] at hg; cases hg
          · exact h0
        obtain ⟨j, l, _, hgj, hlj⟩ := lblIdx_surj prog prog.length hh hpos (by omega)
        obtain ⟨e', hk', hn', ho', _, _⟩ := hfacts j _ hgj
        rw [hlj, hg] at hk'
        cases hk'
        exact ⟨j, by rw [hgj, hn', hsym], ho'.symm.trans hoff⟩
  · cases hl

private theorem sliceOk_extract {n len pc : Nat} {bs : List UInt8}
    (entries : List (String × Nat)) (hsh : n >>> (8 * len) = 1)
    (h : sliceOk n pc bs = true) (hle : pc + bs.length ≤ len) :
    ((CodeImage.ofNat .x86_64 n entries).text.extract pc (pc + bs.length)).data.toList = bs := by
  rw [byteArray_toList_extract, Nat.add_sub_cancel_left]
  exact (CodeImage.ofNat_text_slice_eq_iff .x86_64 n entries bs
    (by rw [byteLen_of_shiftRight_eq_one hsh]; exact hle)).mpr (by simpa [sliceOk] using h)

/-- Existential walk witness factored out of `CheckImageOk` to avoid duplicating the quantified
type across structure eliminators. -/
@[expose] public def CheckImageWalkOk (rc : RelaxChoices) (prog : Kraken.X64.Program)
    (t : LabelTree) (nL n len : Nat) (entries : List (String × Nat)) : Prop :=
  ∃ (entryHints hints : List Nat) (brFinal : Nat) (col : List (String × Nat)),
    entriesOk t nL entries entryHints = true ∧
    checkDirs rc t nL n prog hints 0 0 1 (entryPairs entries entryHints) =
      some (len, brFinal, nL + 1, col) ∧
    ∀ p ∈ col, p.1 = t.name p.2

/-- Prop-level summary of a validated image (from either single-shot `checkImage` or a chunked
`DirChainOk`). -/
public structure CheckImageOk (rc : RelaxChoices) (prog : Kraken.X64.Program)
    (t : LabelTree) (nL n len : Nat) (entries : List (String × Nat)) : Prop where
  shift_ok : n >>> (8 * len) = 1
  len_lt : len < 2 ^ 64
  sorted_ok : sortedFrom t nL 1 0 = true
  walk_exists : CheckImageWalkOk rc prog t nL n len entries

/-- Build `CheckImageOk` from a single-shot `checkImage` certificate. -/
public theorem CheckImageOk.of_checkImage {rc : RelaxChoices} {prog : Kraken.X64.Program}
    {w : ImageWitness} {n len : Nat} {entries : List (String × Nat)}
    (h : checkImage rc prog w n len entries = some w.expected) :
    CheckImageOk rc prog w.labels w.nLabels n len entries :=
  let ⟨hsh, hlen, hsort, hent, br, hwalk⟩ := checkImage_parts h
  ⟨hsh, hlen, hsort, ⟨w.entryHints, w.hints, br, w.expected, hent, hwalk, expected_name w⟩⟩

/-- Build `CheckImageOk` from a chunked `DirChainOk` certificate. -/
public theorem CheckImageOk.of_chain {rc : RelaxChoices} {prog : Kraken.X64.Program}
    {chunks : List Kraken.X64.Program} {t : LabelTree} {nL n len br₁ : Nat}
    {entries : List (String × Nat)} {entryHints : List Nat}
    (hprog : prog = chunks.flatten)
    (hsh : n >>> (8 * len) = 1) (hlen : len < 2 ^ 64)
    (hsort : sortedFrom t nL 1 0 = true)
    (hent : entriesOk t nL entries entryHints = true)
    (hentNames : entryPairs entries entryHints = ImageWitness.expectedOf t entryHints)
    (hchain : DirChainOk rc t nL n chunks 0 len 0 br₁ 1 (nL + 1)) :
    CheckImageOk rc prog t nL n len entries := by
  have hacc0 : ∀ p ∈ entryPairs entries entryHints, p.1 = t.name p.2 := by
    rw [hentNames]; exact ImageWitness.mem_expectedOf t entryHints
  obtain ⟨hs, col, hwalk, hcol⟩ :=
    dirChainOk_sound rc t nL n chunks 0 len 0 br₁ 1 (nL + 1) _ hacc0 hchain
  exact ⟨hsh, hlen, hsort, ⟨entryHints, hs, br₁, col, hent, hprog ▸ hwalk, hcol⟩⟩

private theorem checkImageOk_facts {rc : RelaxChoices} {prog : Kraken.X64.Program} {t : LabelTree}
    {nL n len : Nat} {entries : List (String × Nat)}
    (hc : CheckImageOk rc prog t nL n len entries) (base : Int64) :
    n >>> (8 * len) = 1 ∧ len < 2 ^ 64 ∧ offAt rc prog base prog.length = len ∧
    (∀ j d, prog[j]? = some d → DirFact rc prog base t nL n j d) ∧
    (∀ (i j : Nat) (l : String),
      prog[i]? = some (.label l) → prog[j]? = some (.label l) → i = j) ∧
    (∀ hh sym tpc, hintLookup t nL hh sym = some tpc →
      ∃ k, prog[k]? = some (.label sym) ∧ offAt rc prog base k = tpc) ∧
    (∀ e ∈ entries, ∃ k, prog[k]? = some (.label e.1) ∧ offAt rc prog base k = e.2) := by
  obtain ⟨entryHints, hs, br₁, col, hent, hwalk, hacc⟩ := hc.walk_exists
  obtain ⟨hpcF, hliF, hmem, hfacts⟩ := checkDirs_sound rc prog base t nL n len br₁
    (nL + 1) col hacc prog hs 0 0 0 1 _ (Nat.zero_le _) rfl
    (by simp [offAt, Kraken.Executable.sizeBefore]) (by cases prog <;> rfl) (by simp [lblIdx])
    hwalk
  have hfacts' : ∀ j d, prog[j]? = some d → DirFact rc prog base t nL n j d :=
    fun j d hd => hfacts j d (Nat.zero_le _) hd
  have hres : ∀ hh sym tpc, hintLookup t nL hh sym = some tpc →
      ∃ k, prog[k]? = some (.label sym) ∧ offAt rc prog base k = tpc :=
    fun hh sym tpc hl => resolve_of_facts hfacts' hliF.symm hl
  refine ⟨hc.shift_ok, hc.len_lt, hpcF.symm, hfacts', labels_unique_of_facts hc.sorted_ok hfacts',
    hres, fun e he => ?_⟩
  obtain ⟨hint, en, hmem', hle, hg, hoff⟩ := entriesOk_spec entries entryHints hent e he
  have hname : e.1 = t.name hint := hacc (e.1, hint) (hmem _ hmem')
  dsimp only [LabelTree.name] at hname; rw [hg] at hname
  exact hres hint e.1 e.2 (by
    dsimp only [hintLookup]
    simp only [hle, ↓reduceIte, hg, hname, Nat.beq_refl, Bool.cond_true, hoff])

/-- The layout of a `CheckImageOk` program is smaller than `2 ^ 64` bytes at every base. -/
public theorem checkImageOk_small {rc : RelaxChoices} {prog : Kraken.X64.Program} {t : LabelTree}
    {nL n len : Nat} {entries : List (String × Nat)}
    (hc : CheckImageOk rc prog t nL n len entries) (base : Int64) :
    ((mkX64V2Layout rc prog base).apply prog).sizeBefore prog.length < 2 ^ 64 := by
  obtain ⟨_, hlen, hsz, _⟩ := checkImageOk_facts hc base
  show offAt rc prog base prog.length < 2 ^ 64
  rw [hsz]; exact hlen

/-- The Kraken x86-64 `Host` family of any `CheckImageOk` validated image. -/
@[expose, instance_reducible] public noncomputable def x64V2HostOfOk {rc : RelaxChoices}
    {prog : Kraken.X64.Program} {t : LabelTree} {nL n len : Nat} {entries : List (String × Nat)}
    (hc : CheckImageOk rc prog t nL n len entries) (base : Int64) : _root_.Host :=
  mkX64V2Host prog (mkX64V2Layout rc prog base) (checkImageOk_small hc base)

private theorem checkImageOk_refines {rc : RelaxChoices} {prog : Kraken.X64.Program} {t : LabelTree}
    {nL n len : Nat} {entries : List (String × Nat)}
    (hc : CheckImageOk rc prog t nL n len entries) (base : Int64) :
    @_root_.Host.LabelsUnique (x64V2HostOfOk hc base) ∧
    CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf prog
      (mkX64V2Layout rc prog base)
      (CodeBlob.mkChecked .x86_64 (CodeImage.ofNat .x86_64 n entries).text) := by
  obtain ⟨hsh, hlen, hsz, hfacts, hu0, hres, _⟩ := checkImageOk_facts hc base
  have hu : @_root_.Host.LabelsUnique (x64V2HostOfOk hc base) :=
    fun i j l hi hj => hu0 i j l hi hj
  have hlbl : ∀ hh sym tpc, hintLookup t nL hh sym = some tpc →
      x64LabelsOf ((mkX64V2Layout rc prog base).apply prog) sym =
        base + Int64.ofNat tpc := by
    intro hh sym tpc hl
    obtain ⟨k, hk, hoff⟩ := hres hh sym tpc hl
    have hlab := x64V2Host_label_eq_addrOf_of_unique prog (mkX64V2Layout rc prog base)
      (checkImageOk_small hc base) hu hk
    rw [hlab, Kraken.Executable.addrOf, ← hoff]
    rfl
  refine ⟨hu, ?_, checkImageOk_small hc base, fun i hi => ?_⟩
  · change (CodeImage.ofNat .x86_64 n entries).text.size = _
    rw [CodeImage.ofNat_text_size_of_shiftRight hc.shift_ok]; exact hsz.symm
  have hgi : prog[i]? = some prog[i] := List.getElem?_eq_getElem hi
  have hf := hfacts i _ hgi
  have hsb := sizeBefore_succ' rc prog base hgi
  have hle : offAt rc prog base (i + 1) ≤ len :=
    hsz ▸ Kraken.Executable.sizeBefore_mono _ (Nat.succ_le_of_lt hi)
  dsimp only
  cases hd : prog[i] with
  | label l => rfl
  | byteArray a =>
    rw [hd] at hf hsb hgi
    have hlen' : a.data.toList.length = a.size := Array.length_toList
    have hext := sliceOk_extract entries hsh hf (by rw [hlen']; exact hsb ▸ hle)
    rw [hlen'] at hext
    exact hext
  | word wd e =>
    rw [hd] at hf hsb hgi
    obtain ⟨bs, hew, hsl⟩ := hf
    have hwl := word_length hew
    have hext := sliceOk_extract entries hsh hsl (by rw [hwl]; exact hsb ▸ hle)
    rw [hwl] at hext
    exact ⟨bs, hew, hext⟩
  | align _ _ | nop _ | nops _ => rw [hd] at hf; exact hf
  | instr ins =>
    rw [hd] at hf hsb hgi
    obtain ⟨hh, bs, br', henc, hsl⟩ := hf
    obtain ⟨hszI, _⟩ := instr_size base hgi henc
    have hins := encodeDirectiveAt_instr_sound base (hlbl hh) henc
    have hext := sliceOk_extract entries hsh hsl (by rw [← hszI]; exact hsb ▸ hle)
    rw [← hszI] at hext
    refine ⟨by rw [hszI]; exact hins.1.2.1, by rw [hszI]; exact hins.1.2.2, fun tail => ?_⟩
    dsimp only [CodeBlob.mkChecked, Kraken.Executable.addrOf]
    rw [hext, hszI]
    exact hins.2 tail

private theorem checkImageOk_loaded {rc : RelaxChoices} {prog : Kraken.X64.Program} {t : LabelTree}
    {nL n len : Nat} {entries : List (String × Nat)}
    (hc : CheckImageOk rc prog t nL n len entries) (base : Int64)
    (hfit : base.toUInt64.toNat + (CodeImage.ofNat .x86_64 n entries).text.size < 2 ^ 64) :
    (x64V2HostOfOk hc base).prog = prog ∧
    (x64V2HostOfOk hc base).layout.toSpec = mkX64V2Layout rc prog base ∧
    X64V2CodeLoaded XedKrakenDecodeRel (CodeImage.ofNat .x86_64 n entries) base
      (x64V2HostOfOk hc base) := by
  obtain ⟨hu, href⟩ := checkImageOk_refines hc base
  obtain ⟨_, _, _, _, _, _, hentries⟩ := checkImageOk_facts hc base
  refine ⟨rfl, rfl, {
    arch_eq := rfl
    blob_digest_ok := CodeBlob.verifyDigest_mkChecked .x86_64 _
    fits_addr := hfit
    layout_start := rfl
    labels_unique := hu
    refines_prog := href
    entry_addr := fun e he => ?_ }⟩
  obtain ⟨k, hk, hoff⟩ := hentries e he
  have hlab : (letI := x64V2HostOfOk hc base;
      Labels.label! e.1 = (x64V2HostOfOk hc base).addrOf k) := by
    letI : _root_.Host := x64V2HostOfOk hc base
    exact _root_.Host.label!_eq_addrOf_of_unique hu hk
  have haddr : (x64V2HostOfOk hc base).addrOf k = base + Int64.ofNat e.2 := by
    change base + Int64.ofNat (offAt rc prog base k) = _
    rw [hoff]
  exact ⟨k, hk, hoff, hlab.trans haddr⟩

private theorem checkImageOk_hostsImage {rc : RelaxChoices} {prog : Program} {t : LabelTree}
    {nL n len : Nat} {entries : List (String × Nat)}
    (hc : CheckImageOk rc prog t nL n len entries) :
    ∀ base : Int64,
      base.toUInt64.toNat + (CodeImage.ofNat .x86_64 n entries).text.size < 2 ^ 64 →
      prog.IsInfixAt (x64V2HostOfOk hc base).prog 0 ∧
      X64V2CodeLoaded XedKrakenDecodeRel (CodeImage.ofNat .x86_64 n entries) base
        (x64V2HostOfOk hc base) := by
  intro base hfit
  obtain ⟨hprog, _, hload⟩ := checkImageOk_loaded hc base hfit
  refine ⟨?_, hload⟩
  rw [hprog]; exact List.prefix_refl _

/-- A validated image literal has exactly `len` bytes. -/
public theorem checkImage_text_size {rc : RelaxChoices} {prog : Kraken.X64.Program}
    {w : ImageWitness} {n len : Nat} {entries : List (String × Nat)}
    (h : checkImage rc prog w n len entries = some w.expected) (arch : NativeArch) :
    (CodeImage.ofNat arch n entries).text.size = len :=
  CodeImage.ofNat_text_size_of_shiftRight (checkImage_parts h).1

/-- The layout of a validated program is smaller than `2 ^ 64` bytes at every base. -/
public theorem checkImage_small {rc : RelaxChoices} {prog : Kraken.X64.Program} {w : ImageWitness}
    {n len : Nat} {entries : List (String × Nat)}
    (h : checkImage rc prog w n len entries = some w.expected) (base : Int64) :
    ((mkX64V2Layout rc prog base).apply prog).sizeBefore prog.length < 2 ^ 64 :=
  checkImageOk_small (CheckImageOk.of_checkImage h) base

/-- The Kraken x86-64 `Host` family of a validated image: `prog` laid out by `mkX64V2Layout` at
each base address. -/
@[expose, instance_reducible] public noncomputable def x64V2HostOfCheck {rc : RelaxChoices}
    {prog : Kraken.X64.Program} {w : ImageWitness} {n len : Nat} {entries : List (String × Nat)}
    (h : checkImage rc prog w n len entries = some w.expected) (base : Int64) : _root_.Host :=
  x64V2HostOfOk (CheckImageOk.of_checkImage h) base

/-- The bytes of a validated image literal refine `prog` under the Intel XED decode relation, at
every base address. -/
public theorem checkImage_refines {rc : RelaxChoices} {prog : Kraken.X64.Program} {w : ImageWitness}
    {n len : Nat} {entries : List (String × Nat)}
    (h : checkImage rc prog w n len entries = some w.expected) (base : Int64) :
    @_root_.Host.LabelsUnique (x64V2HostOfCheck h base) ∧
    CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf prog
      (mkX64V2Layout rc prog base)
      (CodeBlob.mkChecked .x86_64 (CodeImage.ofNat .x86_64 n entries).text) :=
  checkImageOk_refines (CheckImageOk.of_checkImage h) base

/-- **Soundness of `checkImage`** (closes the build equation): a validated `Nat` image literal,
loaded at any non-wrapping base address, is `X64V2CodeLoaded` for the host `x64V2HostOfCheck`,
with the decode relation grounded in the Intel XED blocks. No assembler run is assumed. -/
public theorem checkImage_loaded {rc : RelaxChoices} {prog : Kraken.X64.Program} {w : ImageWitness}
    {n len : Nat} {entries : List (String × Nat)}
    (h : checkImage rc prog w n len entries = some w.expected) (base : Int64)
    (hfit : base.toUInt64.toNat + (CodeImage.ofNat .x86_64 n entries).text.size < 2 ^ 64) :
    (x64V2HostOfCheck h base).prog = prog ∧
    (x64V2HostOfCheck h base).layout.toSpec = mkX64V2Layout rc prog base ∧
    X64V2CodeLoaded XedKrakenDecodeRel (CodeImage.ofNat .x86_64 n entries) base
      (x64V2HostOfCheck h base) :=
  checkImageOk_loaded (CheckImageOk.of_checkImage h) base hfit

/-- `checkImage_loaded` with the fit condition stated on the literal length `len`. -/
public theorem checkImage_loaded_of_len {rc : RelaxChoices} {prog : Kraken.X64.Program}
    {w : ImageWitness} {n len : Nat} {entries : List (String × Nat)}
    (h : checkImage rc prog w n len entries = some w.expected) (base : Int64)
    (hfit : base.toUInt64.toNat + len < 2 ^ 64) :
    X64V2CodeLoaded XedKrakenDecodeRel (CodeImage.ofNat .x86_64 n entries) base
      (x64V2HostOfCheck h base) :=
  (checkImage_loaded h base (by rw [checkImage_text_size h]; exact hfit)).2.2

/-- `checkImage_loaded` in the shape consumed by `Amd64.Native.realize`: at every non-wrapping
base, `prog` is the host program and the image literal is loaded. -/
public theorem checkImage_hostsImage {rc : RelaxChoices} {prog : Kraken.X64.Program}
    {w : ImageWitness} {n len : Nat} {entries : List (String × Nat)}
    (h : checkImage rc prog w n len entries = some w.expected) :
    ∀ base : Int64,
      base.toUInt64.toNat + (CodeImage.ofNat .x86_64 n entries).text.size < 2 ^ 64 →
      prog.IsInfixAt (x64V2HostOfCheck h base).prog 0 ∧
      X64V2CodeLoaded XedKrakenDecodeRel (CodeImage.ofNat .x86_64 n entries) base
        (x64V2HostOfCheck h base) :=
  checkImageOk_hostsImage (CheckImageOk.of_checkImage h)

/-- The Kraken x86-64 `Host` family of a chunked-validated image (`DirChainOk`). -/
@[expose, instance_reducible] public noncomputable def x64V2HostOfChain
    {rc : RelaxChoices} {prog : Kraken.X64.Program} {chunks : List Kraken.X64.Program}
    {t : LabelTree} {nL n len br₁ : Nat}
    {entries : List (String × Nat)} {entryHints : List Nat}
    (hprog : prog = chunks.flatten)
    (hsh : n >>> (8 * len) = 1) (hlen : len < 2 ^ 64)
    (hsort : sortedFrom t nL 1 0 = true)
    (hent : entriesOk t nL entries entryHints = true)
    (hentNames : entryPairs entries entryHints = ImageWitness.expectedOf t entryHints)
    (hchain : DirChainOk rc t nL n chunks 0 len 0 br₁ 1 (nL + 1))
    (base : Int64) : _root_.Host :=
  x64V2HostOfOk (CheckImageOk.of_chain hprog hsh hlen hsort hent hentNames hchain) base

/-- The program of `x64V2HostOfChain` is `prog`. -/
public theorem x64V2HostOfChain_prog
    {rc : RelaxChoices} {prog : Kraken.X64.Program} {chunks : List Kraken.X64.Program}
    {t : LabelTree} {nL n len br₁ : Nat}
    {entries : List (String × Nat)} {entryHints : List Nat}
    (hprog : prog = chunks.flatten)
    (hsh : n >>> (8 * len) = 1) (hlen : len < 2 ^ 64)
    (hsort : sortedFrom t nL 1 0 = true)
    (hent : entriesOk t nL entries entryHints = true)
    (hentNames : entryPairs entries entryHints = ImageWitness.expectedOf t entryHints)
    (hchain : DirChainOk rc t nL n chunks 0 len 0 br₁ 1 (nL + 1))
    (base : Int64) :
    (x64V2HostOfChain hprog hsh hlen hsort hent hentNames hchain base).prog = prog :=
  rfl

/-- **Soundness of chunked `DirChainOk`** in the shape consumed by `Amd64.Native.realize`:
at every non-wrapping base, `prog` is the host program and the image literal is loaded. -/
public theorem checkImage_hostsImage_of_chain
    {rc : RelaxChoices} {prog : Kraken.X64.Program} {chunks : List Kraken.X64.Program}
    {t : LabelTree} {nL n len br₁ : Nat}
    {entries : List (String × Nat)} {entryHints : List Nat}
    (hprog : prog = chunks.flatten)
    (hsh : n >>> (8 * len) = 1) (hlen : len < 2 ^ 64)
    (hsort : sortedFrom t nL 1 0 = true)
    (hent : entriesOk t nL entries entryHints = true)
    (hentNames : entryPairs entries entryHints = ImageWitness.expectedOf t entryHints)
    (hchain : DirChainOk rc t nL n chunks 0 len 0 br₁ 1 (nL + 1)) :
    ∀ base : Int64,
      base.toUInt64.toNat + (CodeImage.ofNat .x86_64 n entries).text.size < 2 ^ 64 →
      prog.IsInfixAt
        (x64V2HostOfChain hprog hsh hlen hsort hent hentNames hchain base).prog 0 ∧
      X64V2CodeLoaded XedKrakenDecodeRel (CodeImage.ofNat .x86_64 n entries) base
        (x64V2HostOfChain hprog hsh hlen hsort hent hentNames hchain base) :=
  checkImageOk_hostsImage (CheckImageOk.of_chain hprog hsh hlen hsort hent hentNames hchain)

/-! ## 7. Untrusted Witness Helpers

Kernel-evaluable summaries used by `ImageCheckElab` to build the image literal and its witness
without compiled evaluation of the program term. No theorem depends on them: whatever they
return, the result is accepted only if `checkImage` validates it. -/

/-- Untrusted Pass-1 sketch metadata emitted by `x64_sketch_shard`. -/
public structure X64ChunkSketch where
  byteLen : Nat
  brCount : Nat
  labels : List (String × Nat)

/-- Label named by a RIP-relative operand of a non-branch instruction, if any (best effort). -/
@[expose] public def ripLabel (ins : Kraken.X64.Instr) : Option String :=
  Except.casesOn
    (encodeNonBranchPacket (fun _ disp =>
      Option.casesOn (extractRelLabel? disp) (.ok 0#32) .error) ins)
    some (fun _ => none)

/-- Summary `kind + 8 * val` of one directive at branch index `br`, independent of all label
offsets. Kinds: `0` label; `1` final bytes (`val = encodeBytes bs`); `2` final bytes of a
label-free relative branch; `3` branch to a label (`val` = byte length); `4` call to a label;
`5` other instruction that needs a label offset; `6` unsupported. -/
@[expose] public def dirSketch (rc : RelaxChoices) (br : Nat) (d : Kraken.X64.Directive) : Nat :=
  Kraken.Directive.casesOn d
    (fun ins =>
      Option.casesOn (instrTarget ins)
        (Except.casesOn (encodeDirectiveAt rc (fun _ => none) 0 br (.instr ins))
          (fun _ =>
            Except.casesOn (dirByteLen rc br (.instr ins))
              (fun _ => 6) (fun r => 5 + 8 * r.1))
          (fun r => (if r.2 = br then 1 else 2) + 8 * encodeBytes r.1))
        (fun _ =>
          Except.casesOn (dirByteLen rc br (.instr ins))
            (fun _ => 6) (fun r => (if r.2 = br then 4 else 3) + 8 * r.1)))
    (fun _ => 0)
    (fun a => 1 + 8 * encodeBytes a.data.toList)
    (fun w e =>
      Option.casesOn (evalWordBytesX64 w e) 6 fun bs => 1 + 8 * encodeBytes bs)
    (fun _ _ => 6)
    (fun _ => 6)
    (fun _ => 6)

/-- `encodeBytes` of an instruction's encoding at `pc` once its label resolves to `off`
(`0` on failure). -/
@[expose] public def instrBytesAt (rc : RelaxChoices) (off pc br : Nat) (ins : Kraken.X64.Instr) :
    Nat :=
  Except.casesOn (encodeDirectiveAt rc (fun _ => some off) pc br (.instr ins))
    (fun _ => 0) (fun r => encodeBytes r.1)

end LeanQbe.T.Amd64.AsmV2.ImageCheck
