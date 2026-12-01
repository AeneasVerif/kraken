module

public import LeanQbe.T.Native.Image
public import LeanQbe.T.Amd64.AsmV2.NativeBridge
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
- Labels live in a path-indexed binary tree (`LabelTree`, `O(log n)` access by program index).
  Every instruction carries one untrusted hint: the index of the label it references.
- No string is ever compared by evaluation (a kernel `String` comparison costs milliseconds).
  The walk only *collects* `(program string, label index)` pairs, and the validated statement is
  `checkImage … = some w.expected`, so the kernel compares each program string against the name
  rebuilt from the table (`strOf codes`) by definitional equality when it checks `Eq.refl`.
  The one exception is a RIP-relative label operand, which goes through `hintLookup`.
- Label uniqueness (`Host.LabelsUnique`) comes from a rank permutation stored in the table and
  strictly increasing `Nat` keys of the code lists (`sortedFrom`), not from `String.lt`.
- `checkImage_loaded` / `checkImage_hostsImage`: soundness, reusing
  `encodeDirectiveAt_instr_sound` (Intel XED decode relation) per instruction.
- §7 holds untrusted kernel-evaluable helpers for `ImageCheckElab`.

Measured in the kernel on the full x86-64 `LratBytes` image (5,105 B, 1,265 instructions,
157 labels): 3.4 s, about 2.7 ms per instruction.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2.ImageCheck

open Kraken
open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Native

/-! ## 1. Label Table, Witness and Validator -/

/-- One label of the program: the Unicode scalar values of its name, its byte offset, its rank
in the key-sorted order, and (unrelated to this label) the program index of the label whose rank
is this node's index. -/
public structure LabelEntry where
  codes : List Nat
  off : Nat
  rank : Nat
  sorted : Nat

/-- Path-indexed binary tree: the node with index `1` is the root, and index `k > 1` lives in the
left (`k` even) or right (`k` odd) subtree under index `k / 2`. -/
public inductive LabelTree where
  | leaf
  | node (l : LabelTree) (e : LabelEntry) (r : LabelTree)

/-- Entry with index `k` (`none` for `k = 0` and for indices outside the tree). -/
@[expose] public def LabelTree.get? : LabelTree → Nat → Option LabelEntry
  | .leaf, _ => none
  | .node l e r, k =>
    if k = 1 then some e else if k % 2 = 0 then l.get? (k / 2) else r.get? (k / 2)

/-- The string with the given Unicode scalar values. -/
@[expose] public def strOf (cs : List Nat) : String := String.ofList (cs.map Char.ofNat)

/-- Sort key of a label name. -/
@[expose] public def codeKey (cs : List Nat) : Nat := cs.foldl (fun acc c => acc * 0x110000 + c) 1

/-- Name of the label with index `k`. -/
@[expose] public def LabelTree.name (t : LabelTree) (k : Nat) : String :=
  match t.get? k with
  | some e => strOf e.codes
  | none => ""

/-- Untrusted witness accompanying an image literal. -/
public structure ImageWitness where
  labels : LabelTree
  nLabels : Nat
  hints : List Nat
  entryHints : List Nat
  syms : List Nat

/-- Label resolver of one instruction: only the label with index `h` resolves. -/
@[expose] public def hintLookup (t : LabelTree) (nLabels h : Nat) (sym : String) : Option Nat :=
  if h ≤ nLabels then
    match t.get? h with
    | some e => if sym = strOf e.codes then some e.off else none
    | none => none
  else none

/-- Compare bytes `[pc, pc + bs.length)` of the image literal `n` against `bs`. -/
@[expose] public def sliceOk (n pc : Nat) (bs : List UInt8) : Bool :=
  natSlice n pc bs.length == littleEndian bs

/-- The label targeted by a relative branch or call. -/
@[expose] public def instrTarget (ins : _root_.Instr) : Option String :=
  match isRelBranchInstr ins with
  | some (_, _, .ok (.inl sym)) => some sym
  | some _ => none
  | none =>
    match isRelCallInstr ins with
    | some (.ok (.inl sym)) => some sym
    | _ => none

/-- Walk the program against the image literal `n`. State: byte offset, branch index, index of
the next label, collected `(program string, label index)` pairs. -/
@[expose] public def checkDirs (rc : RelaxChoices) (t : LabelTree) (nLabels n : Nat) :
    List _root_.Directive → List Nat → Nat → Nat → Nat → List (String × Nat) →
    Option (Nat × Nat × Nat × List (String × Nat))
  | [], _, pc, brIdx, li, acc => some (pc, brIdx, li, acc)
  | .label l :: rest, hints, pc, brIdx, li, acc =>
    match t.get? li with
    | some e =>
      if e.off = pc ∧ e.rank ≤ nLabels ∧ (t.get? e.rank).map (·.sorted) = some li then
        checkDirs rc t nLabels n rest hints pc brIdx (li + 1) ((l, li) :: acc)
      else none
    | none => none
  | .byteArray a :: rest, hints, pc, brIdx, li, acc =>
    if sliceOk n pc a.data.toList then
      checkDirs rc t nLabels n rest hints (pc + a.data.toList.length) brIdx li acc
    else none
  | .word w e :: rest, hints, pc, brIdx, li, acc =>
    match evalWordBytesX64 w e with
    | some bs =>
      if sliceOk n pc bs then checkDirs rc t nLabels n rest hints (pc + bs.length) brIdx li acc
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
          if sliceOk n pc bs then
            checkDirs rc t nLabels n rest hints (pc + bs.length) brIdx' li ((sym, h) :: acc)
          else none
        | .error _ => none
      | none => none
    | none =>
      match encodeDirectiveAt rc (hintLookup t nLabels h) pc brIdx (.instr ins) with
      | .ok (bs, brIdx') =>
        if sliceOk n pc bs then
          checkDirs rc t nLabels n rest hints (pc + bs.length) brIdx' li acc
        else none
      | .error _ => none

/-- Keys along the sorted order are strictly increasing from rank `r` for `fuel` steps. -/
@[expose] public def sortedFrom (t : LabelTree) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, r, prev =>
    match t.get? r with
    | some a =>
      match t.get? a.sorted with
      | some e =>
        e.codes.all (fun c => decide c.isValidChar) && decide (prev < codeKey e.codes) &&
          sortedFrom t fuel (r + 1) (codeKey e.codes)
      | none => false
    | none => false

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

/-- Expected pairs. -/
@[expose] public def ImageWitness.expected (w : ImageWitness) : List (String × Nat) :=
  w.syms.map fun k => (w.labels.name k, k)

/-- The image validator. -/
@[expose] public def checkImage (rc : RelaxChoices) (prog : _root_.Program) (w : ImageWitness)
    (n len : Nat) (entries : List (String × Nat)) : Option (List (String × Nat)) :=
  if (decide (n >>> (8 * len) = 1) && decide (len < 2 ^ 64) &&
      sortedFrom w.labels w.nLabels 1 0 &&
      entriesOk w.labels w.nLabels entries w.entryHints) = true then
    match checkDirs rc w.labels w.nLabels n prog w.hints 0 0 1
        (entryPairs entries w.entryHints) with
    | some (pc, _, li, col) => if pc = len ∧ li = w.nLabels + 1 then some col else none
    | none => none
  else none


/-! ## 2. Label Table Lemmas -/

private theorem get?_zero (t : LabelTree) : t.get? 0 = none := by
  induction t with
  | leaf => rfl
  | node l e r ihl _ => simp [LabelTree.get?, ihl]

private theorem toNat_ofNat_of_valid {c : Nat} (h : c.isValidChar) : (Char.ofNat c).toNat = c := by
  simp [Char.ofNat, h, Char.ofNatAux, Char.toNat]

private theorem strOf_injective {c₁ c₂ : List Nat} (h₁ : ∀ c ∈ c₁, c.isValidChar)
    (h₂ : ∀ c ∈ c₂, c.isValidChar) (h : strOf c₁ = strOf c₂) : c₁ = c₂ := by
  have key : ∀ cs : List Nat, (∀ c ∈ cs, c.isValidChar) →
      (cs.map Char.ofNat).map Char.toNat = cs := by
    intro cs hcs
    rw [List.map_map]
    conv => rhs; rw [← List.map_id cs]
    exact List.map_congr_left fun c hc => toNat_ofNat_of_valid (hcs c hc)
  have hm := congrArg (List.map Char.toNat) (String.ofList_injective h)
  rwa [key c₁ h₁, key c₂ h₂] at hm

private theorem sortedFrom_spec (t : LabelTree) :
    ∀ (fuel r prev : Nat), sortedFrom t fuel r prev = true →
      ∀ r', r ≤ r' → r' < r + fuel →
        ∃ a e, t.get? r' = some a ∧ t.get? a.sorted = some e ∧
          (∀ c ∈ e.codes, c.isValidChar) ∧ prev < codeKey e.codes ∧
          ∀ r'', r' < r'' → r'' < r + fuel →
            ∃ a' e', t.get? r'' = some a' ∧ t.get? a'.sorted = some e' ∧
              codeKey e.codes < codeKey e'.codes := by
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
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hval, hprev⟩, hrest⟩ := h
        have ih' := ih (r + 1) (codeKey e.codes) hrest
        by_cases hr : r' = r
        · subst hr
          refine ⟨a, e, ha, he, hval, hprev, fun r'' h3 h4 => ?_⟩
          obtain ⟨a', e', ha', he', _, hlt, _⟩ := ih' r'' (by omega) (by omega)
          exact ⟨a', e', ha', he', hlt⟩
        · obtain ⟨a', e', ha', he', hval', hlt, hnext⟩ := ih' r' (by omega) (by omega)
          refine ⟨a', e', ha', he', hval', Nat.lt_trans hprev hlt, fun r'' h3 h4 => ?_⟩
          exact hnext r'' h3 (by omega)

/-- Two table entries with the same name are the same entry. -/
private theorem label_index_unique {t : LabelTree} {N : Nat} (hs : sortedFrom t N 1 0 = true)
    {k₁ k₂ : Nat} {e₁ e₂ : LabelEntry} (hk₁ : t.get? k₁ = some e₁) (hk₂ : t.get? k₂ = some e₂)
    (hr₁ : e₁.rank ≤ N) (hr₂ : e₂.rank ≤ N)
    (hb₁ : (t.get? e₁.rank).map (·.sorted) = some k₁)
    (hb₂ : (t.get? e₂.rank).map (·.sorted) = some k₂)
    (hname : strOf e₁.codes = strOf e₂.codes) : k₁ = k₂ := by
  have hpos : ∀ {e : LabelEntry} {k : Nat}, (t.get? e.rank).map (·.sorted) = some k →
      1 ≤ e.rank := by
    intro e k hb
    rcases Nat.eq_zero_or_pos e.rank with h0 | h0
    · rw [h0, get?_zero] at hb; cases hb
    · exact h0
  have hat : ∀ {e : LabelEntry} {k : Nat}, t.get? k = some e → e.rank ≤ N →
      (t.get? e.rank).map (·.sorted) = some k →
      (∀ c ∈ e.codes, c.isValidChar) ∧
      ∀ r'', e.rank < r'' → r'' < 1 + N → ∀ {e' : LabelEntry} {k' : Nat},
        t.get? k' = some e' → (t.get? r'').map (·.sorted) = some k' →
        codeKey e.codes < codeKey e'.codes := by
    intro e k hk hr hb
    obtain ⟨a, e0, ha, he0, hval, _, hnext⟩ :=
      sortedFrom_spec t N 1 0 hs e.rank (hpos hb) (by omega)
    rw [ha] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    rw [hb, hk] at he0
    cases he0
    refine ⟨hval, fun r'' h1 h2 e' k' hk' hb' => ?_⟩
    obtain ⟨a', e0', ha', he0', hlt⟩ := hnext r'' h1 h2
    rw [ha'] at hb'
    simp only [Option.map_some, Option.some.injEq] at hb'
    rw [hb', hk'] at he0'
    cases he0'
    exact hlt
  obtain ⟨hv₁, hn₁⟩ := hat hk₁ hr₁ hb₁
  obtain ⟨hv₂, hn₂⟩ := hat hk₂ hr₂ hb₂
  have hcodes : e₁.codes = e₂.codes := strOf_injective hv₁ hv₂ hname
  rcases Nat.lt_trichotomy e₁.rank e₂.rank with hlt | heq | hgt
  · have := hn₁ e₂.rank hlt (by omega) hk₂ hb₂
    rw [hcodes] at this; omega
  · rw [heq, hb₂] at hb₁; exact (Option.some.inj hb₁).symm
  · have := hn₂ e₁.rank hgt (by omega) hk₁ hb₁
    rw [hcodes] at this; omega

/-! ## 3. Label Counting -/

/-- `true` exactly on label directives. -/
private def isLabel : _root_.Directive → Bool
  | .label _ => true
  | _ => false

/-- Index (from `1`) that the walk assigns to a label at directive index `j`. -/
private def lblIdx (prog : List _root_.Directive) (j : Nat) : Nat :=
  (prog.take j).countP isLabel + 1

private theorem lblIdx_succ {prog : List _root_.Directive} {j : Nat} {d : _root_.Directive}
    (h : prog[j]? = some d) :
    lblIdx prog (j + 1) = lblIdx prog j + (if isLabel d then 1 else 0) := by
  simp only [lblIdx, List.take_add_one, h, Option.toList_some, List.countP_append,
    List.countP_singleton]
  omega

private theorem lblIdx_mono (prog : List _root_.Directive) {j k : Nat} (h : j ≤ k) :
    lblIdx prog j ≤ lblIdx prog k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [lblIdx, List.take_add, List.countP_append]
  omega

private theorem lblIdx_lt {prog : List _root_.Directive} {j k : Nat} {l : String}
    (hj : prog[j]? = some (.label l)) (h : j < k) : lblIdx prog j < lblIdx prog k := by
  have h1 : lblIdx prog (j + 1) = lblIdx prog j + 1 := by rw [lblIdx_succ hj]; rfl
  have h2 := lblIdx_mono prog (show j + 1 ≤ k from h)
  omega

private theorem lblIdx_surj (prog : List _root_.Directive) :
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
      | instr _ | byteArray _ | word _ _ =>
        simp only [isLabel, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs
        obtain ⟨j, l', hj, hgj, hk'⟩ := ih k h1 (by omega)
        exact ⟨j, l', Nat.lt_succ_of_lt hj, hgj, hk'⟩

/-! ## 4. Per-Directive Layout Facts -/

/-- Byte offset of directive `j` in the layout of `prog` at `base`. -/
private abbrev offAt (rc : RelaxChoices) (prog : _root_.Program) (base : Int64) (j : Nat) : Nat :=
  (Kraken.Layout.apply (mkX64V2Layout rc prog base) prog).sizeBefore j

private theorem sizeBefore_succ' (rc : RelaxChoices) (prog : _root_.Program) (base : Int64)
    {i : Nat} {d : _root_.Directive} (hgi : prog[i]? = some d) :
    offAt rc prog base (i + 1) = offAt rc prog base i +
      @Kraken.Layout.size _root_.Instr ConstExpr (mkX64V2Layout rc prog base) d i :=
  Kraken.Executable.sizeBefore_succ _
    (c := ⟨d, @Kraken.Layout.size _root_.Instr ConstExpr (mkX64V2Layout rc prog base) d i⟩)
    (by rw [@_root_.Layout.apply_getElem? (mkX64V2Layout rc prog base), hgi]; rfl)

private theorem brIdxAt_succ' {prog : _root_.Program} {i : Nat} {d : _root_.Directive}
    (hgi : prog[i]? = some d) : brIdxAt prog (i + 1) 0 = brIdxStep d (brIdxAt prog i 0) := by
  obtain ⟨hi, hd⟩ := List.getElem?_eq_some_iff.mp hgi
  rw [brIdxAt_succ prog i 0 hi, hd]

private theorem instr_size {rc : RelaxChoices} {prog : _root_.Program} (base : Int64)
    {i : Nat} {ins : _root_.Instr} {bs : List UInt8} {br' pc : Nat} {L : String → Option Nat}
    (hgi : prog[i]? = some (.instr ins))
    (hemit : encodeDirectiveAt rc L pc (brIdxAt prog i 0) (.instr ins) = .ok (bs, br')) :
    @Kraken.Layout.size _root_.Instr ConstExpr (mkX64V2Layout rc prog base) (.instr ins) i =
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
    {pc br : Nat} {ins : _root_.Instr} {sym : String}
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
private def DirFact (rc : RelaxChoices) (prog : _root_.Program) (base : Int64) (t : LabelTree)
    (N n j : Nat) : _root_.Directive → Prop
  | .label l => ∃ e, t.get? (lblIdx prog j) = some e ∧ l = strOf e.codes ∧
      e.off = offAt rc prog base j ∧ e.rank ≤ N ∧
      (t.get? e.rank).map (·.sorted) = some (lblIdx prog j)
  | .byteArray a => sliceOk n (offAt rc prog base j) a.data.toList = true
  | .word w e => ∃ bs, evalWordBytesX64 w e = some bs ∧
      sliceOk n (offAt rc prog base j) bs = true
  | .instr ins => ∃ h bs br',
      encodeDirectiveAt rc (hintLookup t N h) (offAt rc prog base j) (brIdxAt prog j 0)
        (.instr ins) = .ok (bs, br') ∧
      sliceOk n (offAt rc prog base j) bs = true

private theorem checkDirs_sound (rc : RelaxChoices) (prog : _root_.Program) (base : Int64)
    (t : LabelTree) (N n pcF brF liF : Nat) (colF : List (String × Nat))
    (hcol : ∀ p ∈ colF, p.1 = t.name p.2) :
    ∀ (rest : List _root_.Directive) (hints : List Nat) (i pc br li : Nat)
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
    simp only [checkDirs, Option.some.injEq, Prod.mk.injEq] at h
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
      simp only [checkDirs] at h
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
          rw [LabelTree.name, he] at hname
          exact ⟨e, hli ▸ he, hname, hoff.trans hpc, hrank, hli ▸ hback⟩
        · cases h
    | byteArray a =>
      simp only [checkDirs] at h
      split at h
      · next hsl =>
        refine fin acc
          (ih hints (i + 1) _ br li acc (Nat.succ_le_of_lt hi_lt) hdrop'
            (by rw [hsb, hpc]; simp [Kraken.Layout.size]) (by rw [hbrS, hbr]; rfl)
            (by rw [hliS, hli]; rfl) h)
          (fun p hp => hp) (fun _ => ?_)
        show sliceOk n (offAt rc prog base i) a.data.toList = true
        rw [← hpc]; exact hsl
      · cases h
    | word w e =>
      simp only [checkDirs] at h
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
    | instr ins =>
      cases hints with
      | nil => simp only [checkDirs] at h; cases h
      | cons hh hints' =>
        simp only [checkDirs] at h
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
                rw [LabelTree.name, hget] at hname
                have hL : hintLookup t N hh sym = (fun _ : String => some e.off) sym := by
                  simp [hintLookup, hle, hget, hname]
                refine ⟨hh, bs, br', ?_, hpc ▸ hsl⟩
                rw [← hpc, ← hbr, encodeDirectiveAt_target_congr (L' := fun _ => some e.off) ht hL]
                exact hemit
              · cases h

/-! ## 6. Soundness of `checkImage` -/

private theorem expected_name (w : ImageWitness) :
    ∀ p ∈ w.expected, p.1 = w.labels.name p.2 := by
  intro p hp
  simp only [ImageWitness.expected, List.mem_map] at hp
  obtain ⟨k, _, rfl⟩ := hp
  rfl

private theorem checkImage_parts {rc : RelaxChoices} {prog : _root_.Program} {w : ImageWitness}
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
  | _ :: _, [], h, _, _ => by simp [entriesOk] at h
  | e0 :: es, h0 :: hs, h, e, he => by
    simp only [entriesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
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

private theorem labels_unique_of_facts {rc : RelaxChoices} {prog : _root_.Program} {base : Int64}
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

private theorem resolve_of_facts {rc : RelaxChoices} {prog : _root_.Program} {base : Int64}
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
      split at hl
      · next hsym =>
        have hoff : e.off = tpc := Option.some.inj hl
        have hpos : 1 ≤ hh := by
          rcases Nat.eq_zero_or_pos hh with h0 | h0
          · rw [h0, get?_zero] at hg; cases hg
          · exact h0
        obtain ⟨j, l, _, hgj, hk⟩ := lblIdx_surj prog prog.length hh hpos (by omega)
        obtain ⟨e', hk', hn', ho', _, _⟩ := hfacts j _ hgj
        rw [hk, hg] at hk'
        cases hk'
        exact ⟨j, by rw [hgj, hn', hsym], ho'.symm.trans hoff⟩
      · cases hl
  · cases hl

private theorem sliceOk_extract {n len pc : Nat} {bs : List UInt8}
    (entries : List (String × Nat)) (hsh : n >>> (8 * len) = 1)
    (h : sliceOk n pc bs = true) (hle : pc + bs.length ≤ len) :
    ((CodeImage.ofNat .x86_64 n entries).text.extract pc (pc + bs.length)).data.toList = bs := by
  rw [byteArray_toList_extract, Nat.add_sub_cancel_left]
  exact (CodeImage.ofNat_text_slice_eq_iff .x86_64 n entries bs
    (by rw [byteLen_of_shiftRight_eq_one hsh]; exact hle)).mpr (by simpa [sliceOk] using h)

/-- Everything a successful `checkImage` establishes, at one base address. -/
private theorem checkImage_facts {rc : RelaxChoices} {prog : _root_.Program} {w : ImageWitness}
    {n len : Nat} {entries : List (String × Nat)}
    (h : checkImage rc prog w n len entries = some w.expected) (base : Int64) :
    n >>> (8 * len) = 1 ∧ len < 2 ^ 64 ∧ offAt rc prog base prog.length = len ∧
    (∀ j d, prog[j]? = some d → DirFact rc prog base w.labels w.nLabels n j d) ∧
    (∀ (i j : Nat) (l : String),
      prog[i]? = some (.label l) → prog[j]? = some (.label l) → i = j) ∧
    (∀ hh sym tpc, hintLookup w.labels w.nLabels hh sym = some tpc →
      ∃ k, prog[k]? = some (.label sym) ∧ offAt rc prog base k = tpc) ∧
    (∀ e ∈ entries, ∃ k, prog[k]? = some (.label e.1) ∧ offAt rc prog base k = e.2) := by
  obtain ⟨hsh, hlen, hsorted, hent, br, hwalk⟩ := checkImage_parts h
  obtain ⟨hpcF, hliF, hacc, hfacts⟩ := checkDirs_sound rc prog base w.labels w.nLabels n len br
    (w.nLabels + 1) w.expected (expected_name w) prog w.hints 0 0 0 1 _ (Nat.zero_le _) rfl
    (by simp [offAt, Kraken.Executable.sizeBefore]) (by cases prog <;> rfl) (by simp [lblIdx])
    hwalk
  have hfacts' : ∀ j d, prog[j]? = some d → DirFact rc prog base w.labels w.nLabels n j d :=
    fun j d hd => hfacts j d (Nat.zero_le _) hd
  have hres : ∀ hh sym tpc, hintLookup w.labels w.nLabels hh sym = some tpc →
      ∃ k, prog[k]? = some (.label sym) ∧ offAt rc prog base k = tpc :=
    fun hh sym tpc hl => resolve_of_facts hfacts' hliF.symm hl
  refine ⟨hsh, hlen, hpcF.symm, hfacts', labels_unique_of_facts hsorted hfacts', hres,
    fun e he => ?_⟩
  obtain ⟨hint, en, hmem, hle, hg, hoff⟩ := entriesOk_spec entries w.entryHints hent e he
  have hname : e.1 = w.labels.name hint := expected_name w (e.1, hint) (hacc _ hmem)
  rw [LabelTree.name, hg] at hname
  exact hres hint e.1 e.2 (by simp [hintLookup, hle, hg, hname, hoff])

/-- A validated image literal has exactly `len` bytes. -/
public theorem checkImage_text_size {rc : RelaxChoices} {prog : _root_.Program}
    {w : ImageWitness} {n len : Nat} {entries : List (String × Nat)}
    (h : checkImage rc prog w n len entries = some w.expected) (arch : NativeArch) :
    (CodeImage.ofNat arch n entries).text.size = len :=
  CodeImage.ofNat_text_size_of_shiftRight (checkImage_parts h).1

/-- The layout of a validated program is smaller than `2 ^ 64` bytes at every base. -/
public theorem checkImage_small {rc : RelaxChoices} {prog : _root_.Program} {w : ImageWitness}
    {n len : Nat} {entries : List (String × Nat)}
    (h : checkImage rc prog w n len entries = some w.expected) (base : Int64) :
    (Kraken.Layout.apply (mkX64V2Layout rc prog base) prog).sizeBefore prog.length < 2 ^ 64 := by
  obtain ⟨_, hlen, hsz, _⟩ := checkImage_facts h base
  show offAt rc prog base prog.length < 2 ^ 64
  rw [hsz]; exact hlen

/-- The Kraken x86-64 `Host` family of a validated image: `prog` laid out by `mkX64V2Layout` at
each base address. -/
@[expose, instance_reducible] public noncomputable def x64V2HostOfCheck {rc : RelaxChoices}
    {prog : _root_.Program} {w : ImageWitness} {n len : Nat} {entries : List (String × Nat)}
    (h : checkImage rc prog w n len entries = some w.expected) (base : Int64) : _root_.Host :=
  mkX64V2Host prog (mkX64V2Layout rc prog base) (checkImage_small h base)

/-- The bytes of a validated image literal refine `prog` under the Intel XED decode relation, at
every base address. -/
public theorem checkImage_refines {rc : RelaxChoices} {prog : _root_.Program} {w : ImageWitness}
    {n len : Nat} {entries : List (String × Nat)}
    (h : checkImage rc prog w n len entries = some w.expected) (base : Int64) :
    @_root_.Host.LabelsUnique (x64V2HostOfCheck h base) ∧
    CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf prog
      (mkX64V2Layout rc prog base)
      (CodeBlob.mkChecked .x86_64 (CodeImage.ofNat .x86_64 n entries).text) := by
  obtain ⟨hsh, hlen, hsz, hfacts, hu0, hres, _⟩ := checkImage_facts h base
  have hu : @_root_.Host.LabelsUnique (x64V2HostOfCheck h base) :=
    fun i j l hi hj => hu0 i j l hi hj
  have hlbl : ∀ hh sym tpc, hintLookup w.labels w.nLabels hh sym = some tpc →
      x64LabelsOf (Kraken.Layout.apply (mkX64V2Layout rc prog base) prog) sym =
        base + Int64.ofNat tpc := by
    intro hh sym tpc hl
    obtain ⟨k, hk, hoff⟩ := hres hh sym tpc hl
    have hlab := x64V2Host_label_eq_addrOf_of_unique prog (mkX64V2Layout rc prog base)
      (checkImage_small h base) hu hk
    rw [hlab, Kraken.Executable.addrOf, ← hoff]
    rfl
  refine ⟨hu, ?_, checkImage_small h base, fun i hi => ?_⟩
  · change (CodeImage.ofNat .x86_64 n entries).text.size = _
    rw [checkImage_text_size h]; exact hsz.symm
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
    have hext := sliceOk_extract entries hsh hf
      (by rw [hlen']; exact hsb ▸ hle)
    rw [hlen'] at hext
    exact hext
  | word wd e =>
    rw [hd] at hf hsb hgi
    obtain ⟨bs, hew, hsl⟩ := hf
    have hwl := word_length hew
    have hext := sliceOk_extract entries hsh hsl (by rw [hwl]; exact hsb ▸ hle)
    rw [hwl] at hext
    exact ⟨bs, hew, hext⟩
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

/-- **Soundness of `checkImage`** (closes the build equation): a validated `Nat` image literal,
loaded at any non-wrapping base address, is `X64V2CodeLoaded` for the host `x64V2HostOfCheck`,
with the decode relation grounded in the Intel XED blocks. No assembler run is assumed. -/
public theorem checkImage_loaded {rc : RelaxChoices} {prog : _root_.Program} {w : ImageWitness}
    {n len : Nat} {entries : List (String × Nat)}
    (h : checkImage rc prog w n len entries = some w.expected) (base : Int64)
    (hfit : base.toUInt64.toNat + (CodeImage.ofNat .x86_64 n entries).text.size < 2 ^ 64) :
    (x64V2HostOfCheck h base).prog = prog ∧
    (x64V2HostOfCheck h base).layout = mkX64V2Layout rc prog base ∧
    X64V2CodeLoaded XedKrakenDecodeRel (CodeImage.ofNat .x86_64 n entries) base
      (x64V2HostOfCheck h base) := by
  obtain ⟨hu, href⟩ := checkImage_refines h base
  obtain ⟨_, _, _, _, _, _, hentries⟩ := checkImage_facts h base
  refine ⟨rfl, rfl, {
    arch_eq := rfl
    blob_digest_ok := CodeBlob.verifyDigest_mkChecked .x86_64 _
    fits_addr := hfit
    layout_start := rfl
    labels_unique := hu
    refines_prog := href
    entry_addr := fun e he => ?_ }⟩
  obtain ⟨k, hk, hoff⟩ := hentries e he
  have hlab : (letI := x64V2HostOfCheck h base;
      Labels.label e.1 = (x64V2HostOfCheck h base).addrOf k) := by
    letI : _root_.Host := x64V2HostOfCheck h base
    exact _root_.Host.label_eq_addrOf_of_unique hu hk
  have haddr : (x64V2HostOfCheck h base).addrOf k = base + Int64.ofNat e.2 := by
    change base + Int64.ofNat (offAt rc prog base k) = _
    rw [hoff]
  exact ⟨k, hk, hoff, hlab.trans haddr⟩

/-- `checkImage_loaded` with the fit condition stated on the literal length `len`. -/
public theorem checkImage_loaded_of_len {rc : RelaxChoices} {prog : _root_.Program}
    {w : ImageWitness} {n len : Nat} {entries : List (String × Nat)}
    (h : checkImage rc prog w n len entries = some w.expected) (base : Int64)
    (hfit : base.toUInt64.toNat + len < 2 ^ 64) :
    X64V2CodeLoaded XedKrakenDecodeRel (CodeImage.ofNat .x86_64 n entries) base
      (x64V2HostOfCheck h base) :=
  (checkImage_loaded h base (by rw [checkImage_text_size h]; exact hfit)).2.2

/-- `checkImage_loaded` in the shape consumed by `Amd64.Native.realize`: at every non-wrapping
base, `prog` is the host program and the image literal is loaded. -/
public theorem checkImage_hostsImage {rc : RelaxChoices} {prog : _root_.Program}
    {w : ImageWitness} {n len : Nat} {entries : List (String × Nat)}
    (h : checkImage rc prog w n len entries = some w.expected) :
    ∀ base : Int64,
      base.toUInt64.toNat + (CodeImage.ofNat .x86_64 n entries).text.size < 2 ^ 64 →
      prog.IsInfixAt (x64V2HostOfCheck h base).prog 0 ∧
      X64V2CodeLoaded XedKrakenDecodeRel (CodeImage.ofNat .x86_64 n entries) base
        (x64V2HostOfCheck h base) := by
  intro base hfit
  obtain ⟨hprog, _, hload⟩ := checkImage_loaded h base hfit
  refine ⟨?_, hload⟩
  rw [hprog]; exact List.prefix_refl _

/-! ## 7. Untrusted Witness Helpers

Kernel-evaluable summaries used by `ImageCheckElab` to build the image literal and its witness
without compiled evaluation of the program term. No theorem depends on them: whatever they
return, the result is accepted only if `checkImage` validates it. -/

/-- Label named by a RIP-relative operand of a non-branch instruction, if any (best effort). -/
@[expose] public def ripLabel (ins : _root_.Instr) : Option String :=
  match encodeNonBranchPacket (fun _ disp =>
      match extractRelLabel? disp with
      | some s => .error s
      | none => .ok 0#32) ins with
  | .error s => some s
  | .ok _ => none

/-- Summary `kind + 8 * val` of one directive at branch index `br`, independent of all label
offsets. Kinds: `0` label; `1` final bytes (`val = encodeBytes bs`); `2` final bytes of a
label-free relative branch; `3` branch to a label (`val` = byte length); `4` call to a label;
`5` other instruction that needs a label offset; `6` unsupported. -/
@[expose] public def dirSketch (rc : RelaxChoices) (br : Nat) : _root_.Directive → Nat
  | .label _ => 0
  | .byteArray a => 1 + 8 * encodeBytes a.data.toList
  | .word w e =>
    match evalWordBytesX64 w e with
    | some bs => 1 + 8 * encodeBytes bs
    | none => 6
  | .instr ins =>
    match instrTarget ins with
    | some _ =>
      match dirByteLen rc br (.instr ins) with
      | .ok (len, br') => (if br' = br then 4 else 3) + 8 * len
      | .error _ => 6
    | none =>
      match encodeDirectiveAt rc (fun _ => none) 0 br (.instr ins) with
      | .ok (bs, br') => (if br' = br then 1 else 2) + 8 * encodeBytes bs
      | .error _ =>
        match dirByteLen rc br (.instr ins) with
        | .ok (len, _) => 5 + 8 * len
        | .error _ => 6

/-- `encodeBytes` of an instruction's encoding at `pc` once its label resolves to `off`
(`0` on failure). -/
@[expose] public def instrBytesAt (rc : RelaxChoices) (off pc br : Nat) (ins : _root_.Instr) :
    Nat :=
  match encodeDirectiveAt rc (fun _ => some off) pc br (.instr ins) with
  | .ok (bs, _) => encodeBytes bs
  | .error _ => 0

end LeanQbe.T.Amd64.AsmV2.ImageCheck
