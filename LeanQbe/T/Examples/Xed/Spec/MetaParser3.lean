/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Xed.Spec.Ast
public import LeanQbe.T.Examples.Xed.Spec.Lex
public import LeanQbe.T.Examples.Xed.Spec.MetaParser1
public import LeanQbe.T.Examples.Xed.Spec.MetaParser2

/-!
# Intel XED Metadata Parsers (Part 3: `MetaParser3.lean`)

Total recursive-descent parsers, pretty-printers, and structural lossless
round-trip theorems (`parse (pretty ast) = .ok ast`, `<= std3`) for:
- `all-cpuid.txt` (`CpuidEntry`)
- `all-map-descriptions.txt` (`MapDesc`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Spec.MetaParser3

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.Lex
open LeanQbe.T.Examples.Xed.Spec.MetaParser1
open LeanQbe.T.Examples.Xed.Spec.MetaParser2

-- ============================================================================
-- 1. Small Local Helpers
-- ============================================================================

private theorem safeTok_decide {s : String} (h : isSafeTok s = true) : SafeTok s :=
  safeTok_of_isSafeTok h

private theorem safeTok_append2 {a b : String} (ha : SafeTok a) (hb : SafeTok b) :
    SafeTok (a ++ b) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro h; apply ha.1.1
    have hlen := congrArg (fun x : String => x.toList.length) h
    rw [String.toList_append, List.length_append] at hlen
    have hlen' : a.toList.length + b.toList.length = 0 := by simpa using hlen
    have h0 : a.toList.length = 0 := by omega
    cases hal : a.toList with
    | nil => rw [← String.ofList_toList (s := a), hal]
    | cons _ _ => rw [hal] at h0; cases h0
  · intro x hx; rw [String.toList_append, List.mem_append] at hx
    rcases hx with hx1 | hx2
    · exact ha.1.2 x hx1
    · exact hb.1.2 x hx2
  · intro hm; rw [String.toList_append, List.mem_append] at hm
    rcases hm with hm1 | hm2
    · exact ha.2.1 hm1
    · exact hb.2.1 hm2
  · intro hm; rw [String.toList_append, List.mem_append] at hm
    rcases hm with hm1 | hm2
    · exact ha.2.2 hm1
    · exact hb.2.2 hm2

private theorem getLast_append_some {α : Type} (xs : List α) {y : α} (ys : List α)
    (hy : ys.getLast? = some y) : (xs ++ ys).getLast? = some y := by
  rw [List.getLast?_append, hy]; rfl

private theorem head_append_some {α : Type} {x : α} (xs ys : List α)
    (hx : xs.head? = some x) : (xs ++ ys).head? = some x := by
  cases xs with
  | nil => cases hx
  | cons _ _ => simpa using hx

private theorem safeTok_bounds3 {s : String} (hs : SafeTok s) :
    (∀ c, s.toList.head? = some c → isAsciiWs c = false) ∧
    (∀ d, s.toList.getLast? = some d → isAsciiWs d = false ∧ d ≠ '\\') := by
  refine ⟨fun c hc => hs.1.2 c (List.mem_of_head? hc), fun d hd => ?_⟩
  have hm := List.mem_of_getLast? hd
  exact ⟨hs.1.2 d hm, fun eq => hs.2.2 (eq ▸ hm)⟩

private theorem trimAscii_bounds {s : String} (hne : s ≠ "")
    (hhead : ∀ c, s.toList.head? = some c → isAsciiWs c = false)
    (hlast : ∀ d, s.toList.getLast? = some d → isAsciiWs d = false) :
    trimAscii s = s := by
  unfold trimAscii dropTrailingWs
  cases hsl : s.toList with
  | nil => exact False.elim (hne (by rw [← String.ofList_toList (s := s), hsl]))
  | cons c cs =>
    rw [dropLeadingWs_of_hd (hhead c (by rw [hsl]; rfl))]
    cases hrev : (c :: cs).reverse with
    | nil => have := congrArg List.reverse hrev; simp at this
    | cons d rs =>
      have hgl : s.toList.getLast? = some d := by
        rw [hsl, List.getLast?_eq_head?_reverse, hrev]; rfl
      rw [dropLeadingWs_of_hd (hlast d hgl), ← hrev, List.reverse_reverse, ← hsl,
        String.ofList_toList]

private theorem joinSpaces_getLast_safe (ts : List String) (hne : ts ≠ [])
    (hsafe : ∀ t ∈ ts, SafeTok t) :
    ∀ d, (joinWith " " ts).toList.getLast? = some d → isAsciiWs d = false ∧ d ≠ '\\' := by
  induction ts with
  | nil => exact False.elim (hne rfl)
  | cons t ts ih =>
    cases ts with
    | nil =>
      intro d hd; simp only [joinWith] at hd
      exact (safeTok_bounds3 (hsafe t List.mem_cons_self)).2 d hd
    | cons u us =>
      intro d hd
      have hjw : joinWith " " (t :: u :: us) = t ++ " " ++ joinWith " " (u :: us) := rfl
      have hsub : (joinWith " " (t :: u :: us)).toList =
          t.toList ++ " ".toList ++ (joinWith " " (u :: us)).toList := by
        rw [hjw, String.toList_append, String.toList_append]
      rw [hsub, List.append_assoc, List.getLast?_append] at hd
      cases hgl : (joinWith " " (u :: us)).toList.getLast? with
      | none =>
        exfalso
        have hu := (joinSpaces_canonicalLine (by simp)
          (fun z hz => hsafe z (List.mem_cons_of_mem t hz))).1
        have hnil : (joinWith " " (u :: us)).toList = [] := List.getLast?_eq_none_iff.mp hgl
        exact hu (by rw [← String.ofList_toList (s := joinWith " " (u :: us)), hnil])
      | some y =>
        rw [List.getLast?_append, hgl] at hd
        have hd' : some y = some d := hd
        injection hd' with hyd; subst hyd
        exact ih (by simp) (fun z hz => hsafe z (List.mem_cons_of_mem t hz)) y hgl

private theorem mapM_except_eq {α β : Type} (f : α → Except String β) (g : α → β)
    (xs : List α) (h : ∀ x ∈ xs, f x = .ok (g x)) :
    xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.mapM_cons, hx, hxs, List.map_cons, bind, Except.bind, pure, Except.pure]

private theorem tokSplit_space_join (ts : List String) (hs : ∀ t ∈ ts, SafeTok t) :
    tokSplit (" " ++ joinWith " " ts) = ts := by
  have hws : (" " ++ joinWith " " ts).toList = ' ' :: (joinWith " " ts).toList := by
    rw [String.toList_append]; simp
  unfold tokSplit
  rw [hws]
  simp only [tokSplitChars, show isAsciiWs ' ' = true by decide, ↓reduceIte]
  exact tokSplit_join_canonical ts (fun t ht => (hs t ht).1)

-- ============================================================================
-- 2. CPUID Parser (`all-cpuid.txt`)
-- ============================================================================

/-- Parse a `feat.leaf.subleaf.reg(.bit | [bit] | [hi:lo]=val)` token. -/
@[expose] public def parseCpuidRec (tok : String) : Except String CpuidRec := do
  match splitOnChar '.' tok with
  | [feat, leaf, subleaf, reg, bitStr] =>
    match parseNat? bitStr with
    | some b => .ok ⟨feat, leaf, subleaf, reg, .dotBit b⟩
    | none => .error s!"invalid cpuid bit index in {tok}"
  | [feat, leaf, subleaf, tail] =>
    match splitFirstStr "[" tail with
    | none => .error s!"missing '[' in cpuid record: {tok}"
    | some (reg, rest) =>
      match splitFirstStr "]=" rest with
      | some (rng, valStr) =>
        match splitFirstStr ":" rng with
        | some (hiStr, loStr) =>
          match parseNat? hiStr, parseNat? loStr, parseNat? valStr with
          | some hi, some lo, some v => .ok ⟨feat, leaf, subleaf, reg, .rangeEq hi lo v⟩
          | _, _, _ => .error s!"invalid cpuid range/value in {tok}"
        | none => .error s!"invalid cpuid range (missing ':'): {tok}"
      | none =>
        match stripSuffixStr "]" rest with
        | some bitStr =>
          match parseNat? bitStr with
          | some b => .ok ⟨feat, leaf, subleaf, reg, .bracketBit b⟩
          | none => .error s!"invalid cpuid bracket bit in {tok}"
        | none => .error s!"missing ']' in cpuid record: {tok}"
  | _ => .error s!"invalid cpuid record segment count: {tok}"

/-- Pretty-print a `CpuidRec`. -/
@[expose] public def prettyCpuidRec (r : CpuidRec) : String :=
  let base := r.feat ++ "." ++ r.leaf ++ "." ++ r.subleaf ++ "." ++ r.reg
  match r.bits with
  | .dotBit b => base ++ "." ++ prettyNat b
  | .bracketBit b => base ++ "[" ++ prettyNat b ++ "]"
  | .rangeEq hi lo v => base ++ "[" ++ prettyNat hi ++ ":" ++ prettyNat lo ++ "]=" ++ prettyNat v

/-- Parse optional `, AVX10` / `, FBIT` flag in `all-cpuid.txt` LHS. -/
@[expose] public def parseCpuidFlag (s : String) : Except String CpuidFlag :=
  match s with
  | "FBIT" => .ok .fbit
  | "AVX10" => .ok .avx10
  | _ => .error s!"invalid cpuid flag '{s}'"

/-- Parse one preprocessed line from `all-cpuid.txt`. -/
@[expose] public def parseCpuidLine (line : String) : Except String CpuidEntry := do
  match splitFirstStr ":" line with
  | none => .error s!"missing ':' in cpuid line: {line}"
  | some (lhsRaw, rhsRaw) =>
    let lhs := trimAscii lhsRaw
    let (isaSet, flag) ←
      match splitFirstStr "," lhs with
      | none => .ok (lhs, none)
      | some (a, b) => do
        let fl ← parseCpuidFlag (trimAscii b)
        .ok (trimAscii a, some fl)
    if isaSet.isEmpty then .error s!"empty isaSet in cpuid line: {line}"
    else
      let toks := tokSplit rhsRaw
      if toks == ["n/a"] then .ok ⟨isaSet, flag, []⟩
      else if toks.isEmpty then .error s!"empty rhs in cpuid line: {line}"
      else
        let recs ← toks.mapM parseCpuidRec
        .ok ⟨isaSet, flag, recs⟩

/-- Pretty-print LHS of a `CpuidEntry`. -/
@[expose] public def prettyCpuidLhs (isaSet : String) : Option CpuidFlag → String
  | none => isaSet
  | some .fbit => isaSet ++ ", FBIT"
  | some .avx10 => isaSet ++ ", AVX10"

/-- Pretty-print one `CpuidEntry`. -/
@[expose] public def prettyCpuidEntry (e : CpuidEntry) : String :=
  let lhs := prettyCpuidLhs e.isaSet e.flag
  if e.recs.isEmpty then lhs ++ ": n/a"
  else lhs ++ ": " ++ joinWith " " (e.recs.map prettyCpuidRec)

/-- Parse `all-cpuid.txt` text. -/
@[expose] public def parseCpuidEntries (s : String) : Except String (List CpuidEntry) :=
  parseLineList parseCpuidLine (preprocessString false s)

/-- Parse `all-cpuid.txt` raw bytes. -/
@[expose] public def parseCpuidEntriesBytes (raw : ByteArray) :
    Except String (List CpuidEntry) := do
  parseLineList parseCpuidLine (← preprocessBytes false raw)

/-- Pretty-print a list of `CpuidEntry` items. -/
@[expose] public def prettyCpuidEntries (es : List CpuidEntry) : String :=
  joinWith "\n" (es.map prettyCpuidEntry)

@[expose] public def CpuidPartWf (s : String) : Prop :=
  SafePlainTok s ∧ '.' ∉ s.toList ∧ '[' ∉ s.toList ∧ ']' ∉ s.toList ∧ '=' ∉ s.toList

@[expose] public def CpuidRecWf (r : CpuidRec) : Prop :=
  CpuidPartWf r.feat ∧ CpuidPartWf r.leaf ∧ CpuidPartWf r.subleaf ∧ CpuidPartWf r.reg

@[expose] public def CpuidEntryWf (e : CpuidEntry) : Prop :=
  SafePlainTok e.isaSet ∧ ',' ∉ e.isaSet.toList ∧ ∀ r ∈ e.recs, CpuidRecWf r

private theorem prettyNat_no_char_aux (n : Nat) :
    '.' ∉ (prettyNat n).toList ∧ '[' ∉ (prettyNat n).toList ∧
    ']' ∉ (prettyNat n).toList ∧ '=' ∉ (prettyNat n).toList := by
  have hc := prettyNat_chars n
  have hd_ne : ∀ d, digitChar d ≠ '.' ∧ digitChar d ≠ '[' ∧
      digitChar d ≠ ']' ∧ digitChar d ≠ '=' := by
    intro d
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
    | _ + 10 => change '9' ≠ '.' ∧ '9' ≠ '[' ∧ '9' ≠ ']' ∧ '9' ≠ '='; decide
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨d, hd⟩ := hc '.' hm; exact (hd_ne d).1 hd.symm
  · obtain ⟨d, hd⟩ := hc '[' hm; exact (hd_ne d).2.1 hd.symm
  · obtain ⟨d, hd⟩ := hc ']' hm; exact (hd_ne d).2.2.1 hd.symm
  · obtain ⟨d, hd⟩ := hc '=' hm; exact (hd_ne d).2.2.2 hd.symm

private theorem splitOnChar_dot_4 (a b c d : String)
    (ha : '.' ∉ a.toList) (hb : '.' ∉ b.toList) (hc : '.' ∉ c.toList) (hd : '.' ∉ d.toList) :
    splitOnChar '.' (a ++ "." ++ b ++ "." ++ c ++ "." ++ d) = [a, b, c, d] := by
  unfold splitOnChar
  have hl : (a ++ "." ++ b ++ "." ++ c ++ "." ++ d).toList =
      a.toList ++ '.' :: (b.toList ++ '.' :: (c.toList ++ '.' :: d.toList)) := by
    simp only [String.toList_append]; simp [List.append_assoc]
  rw [hl, splitOnChar_go_cons_sep '.' _ _ ha, splitOnChar_go_cons_sep '.' _ _ hb,
    splitOnChar_go_cons_sep '.' _ _ hc, splitOnChar_go_nil '.' _ hd]
  simp [String.ofList_toList]

private theorem splitOnChar_dot_5 (a b c d e : String)
    (ha : '.' ∉ a.toList) (hb : '.' ∉ b.toList) (hc : '.' ∉ c.toList)
    (hd : '.' ∉ d.toList) (he : '.' ∉ e.toList) :
    splitOnChar '.' (a ++ "." ++ b ++ "." ++ c ++ "." ++ d ++ "." ++ e) = [a, b, c, d, e] := by
  unfold splitOnChar
  have hl : (a ++ "." ++ b ++ "." ++ c ++ "." ++ d ++ "." ++ e).toList =
      a.toList ++ '.' :: (b.toList ++ '.' :: (c.toList ++ '.' ::
        (d.toList ++ '.' :: e.toList))) := by
    simp only [String.toList_append]; simp [List.append_assoc]
  rw [hl, splitOnChar_go_cons_sep '.' _ _ ha, splitOnChar_go_cons_sep '.' _ _ hb,
    splitOnChar_go_cons_sep '.' _ _ hc, splitOnChar_go_cons_sep '.' _ _ hd,
    splitOnChar_go_nil '.' _ he]
  simp [String.ofList_toList]

private theorem parseCpuidRec_pretty (r : CpuidRec) (hr : CpuidRecWf r) :
    parseCpuidRec (prettyCpuidRec r) = .ok r ∧ SafeTok (prettyCpuidRec r) ∧
      prettyCpuidRec r ≠ "n/a" := by
  obtain ⟨hf, hl, hs, hrg⟩ := hr
  have hn_na : ∀ (mid : String),
      '.' ∈ (r.feat ++ "." ++ mid).toList → r.feat ++ "." ++ mid ≠ "n/a" := by
    intro mid hm heq
    rw [heq] at hm; revert hm; decide
  have hdot : ∀ (mid : String), '.' ∈ (r.feat ++ "." ++ mid).toList := by
    intro mid; rw [String.toList_append, String.toList_append]; simp
  rcases r with ⟨feat, leaf, subleaf, reg, bits⟩
  dsimp only at hf hl hs hrg
  have hbase_safe : SafeTok (feat ++ "." ++ leaf ++ "." ++ subleaf ++ "." ++ reg) :=
    safeTok_append2
      (safeTok_append2
        (safeTok_append2
          (safeTok_append2
            (safeTok_append2
              (safeTok_append2 hf.1.1 (safeTok_decide (by decide)))
              hl.1.1)
            (safeTok_decide (by decide)))
          hs.1.1)
        (safeTok_decide (by decide)))
      hrg.1.1
  cases bits with
  | dotBit b =>
    have hb_safe := (prettyNat_safe b).1
    have hsafe : SafeTok (prettyCpuidRec ⟨feat, leaf, subleaf, reg, .dotBit b⟩) := by
      unfold prettyCpuidRec; dsimp only
      exact safeTok_append2 (safeTok_append2 hbase_safe (safeTok_decide (by decide))) hb_safe
    have hne_na : prettyCpuidRec ⟨feat, leaf, subleaf, reg, .dotBit b⟩ ≠ "n/a" := by
      unfold prettyCpuidRec; dsimp only
      have hre : feat ++ "." ++ leaf ++ "." ++ subleaf ++ "." ++ reg ++ "." ++ prettyNat b =
          feat ++ "." ++ (leaf ++ "." ++ subleaf ++ "." ++ reg ++ "." ++ prettyNat b) := by
        simp [String.append_assoc]
      rw [hre]; exact hn_na _ (hdot _)
    have hparse : parseCpuidRec (prettyCpuidRec ⟨feat, leaf, subleaf, reg, .dotBit b⟩) =
        .ok ⟨feat, leaf, subleaf, reg, .dotBit b⟩ := by
      unfold prettyCpuidRec parseCpuidRec; dsimp only
      rw [splitOnChar_dot_5 feat leaf subleaf reg (prettyNat b) hf.2.1 hl.2.1 hs.2.1 hrg.2.1
        (prettyNat_no_char_aux b).1]
      dsimp only
      rw [parseNat_prettyNat b]
    exact ⟨hparse, hsafe, hne_na⟩
  | bracketBit b =>
    have hb_safe := (prettyNat_safe b).1
    have hb_nc := prettyNat_no_char_aux b
    have hsafe : SafeTok (prettyCpuidRec ⟨feat, leaf, subleaf, reg, .bracketBit b⟩) := by
      unfold prettyCpuidRec; dsimp only
      exact safeTok_append2
        (safeTok_append2 (safeTok_append2 hbase_safe (safeTok_decide (by decide))) hb_safe)
        (safeTok_decide (by decide))
    have hne_na : prettyCpuidRec ⟨feat, leaf, subleaf, reg, .bracketBit b⟩ ≠ "n/a" := by
      unfold prettyCpuidRec; dsimp only
      have hre : feat ++ "." ++ leaf ++ "." ++ subleaf ++ "." ++ reg ++ "[" ++ prettyNat b ++ "]" =
          feat ++ "." ++ (leaf ++ "." ++ subleaf ++ "." ++ reg ++ "[" ++ prettyNat b ++ "]") := by
        simp [String.append_assoc]
      rw [hre]; exact hn_na _ (hdot _)
    have hparse : parseCpuidRec (prettyCpuidRec ⟨feat, leaf, subleaf, reg, .bracketBit b⟩) =
        .ok ⟨feat, leaf, subleaf, reg, .bracketBit b⟩ := by
      unfold prettyCpuidRec parseCpuidRec; dsimp only
      have hre : feat ++ "." ++ leaf ++ "." ++ subleaf ++ "." ++ reg ++ "[" ++ prettyNat b ++ "]" =
          feat ++ "." ++ leaf ++ "." ++ subleaf ++ "." ++ (reg ++ "[" ++ prettyNat b ++ "]") := by
        simp [String.append_assoc]
      rw [hre]
      have hndot : '.' ∉ (reg ++ "[" ++ prettyNat b ++ "]").toList := by
        rw [String.toList_append, String.toList_append, String.toList_append]
        simp [hrg.2.1, hb_nc.1]
      rw [splitOnChar_dot_4 feat leaf subleaf _ hf.2.1 hl.2.1 hs.2.1 hndot]
      dsimp only
      have hbr : reg ++ "[" ++ prettyNat b ++ "]" =
          reg ++ String.ofList ['['] ++ (prettyNat b ++ "]") := by
        rw [show String.ofList ['['] = "[" by decide]; simp [String.append_assoc]
      have hsp1 : splitFirstStr "[" (reg ++ "[" ++ prettyNat b ++ "]") =
          some (reg, prettyNat b ++ "]") := by
        rw [hbr, show ("[" : String) = String.ofList ['['] by decide]
        exact splitFirstStr_single_hit '[' reg (prettyNat b ++ "]") hrg.2.2.1
      rw [hsp1]; dsimp only
      have hno_eq : splitFirstStr "]=" (prettyNat b ++ "]") = none := by
        unfold splitFirstStr
        have hnone_aux : ∀ xs : List Char, '=' ∉ xs → splitFirstChars [']', '='] [] xs = none := by
          intro xs hxs
          have hgen : ∀ acc : List Char, splitFirstChars [']', '='] acc xs = none := by
            intro acc
            induction xs generalizing acc with
            | nil => rfl
            | cons c cs ih =>
              have hc_ne : c ≠ '=' := fun h => hxs (h ▸ List.mem_cons_self)
              have hcs : '=' ∉ cs := fun h => hxs (List.mem_cons_of_mem c h)
              simp only [splitFirstChars]
              have hif : ((c :: cs).take [']', '='].length == [']', '=']) = false := by
                apply beq_false_of_ne; intro htake
                cases cs with
                | nil => have := congrArg List.length htake; simp at this
                | cons d ds =>
                  simp only [List.length_cons, List.take_succ_cons] at htake
                  injection htake with _ h2; injection h2 with hd
                  exact hcs (hd ▸ List.mem_cons_self)
              rw [hif]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hcs (c :: acc)
          exact hgen []
        have he1 : ("]=" : String).isEmpty = false := by decide
        rw [he1]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show ("]=" : String).toList = [']', '='] by decide]
        apply hnone_aux
        rw [String.toList_append]; simp [hb_nc.2.2.2]
      rw [hno_eq]; dsimp only
      rw [stripSuffixStr_eq (prettyNat b) "]"]
      dsimp only
      rw [parseNat_prettyNat b]
    exact ⟨hparse, hsafe, hne_na⟩
  | rangeEq hi lo v =>
    have hi_nc := prettyNat_no_char_aux hi
    have lo_nc := prettyNat_no_char_aux lo
    have v_nc := prettyNat_no_char_aux v
    have hsafe : SafeTok (prettyCpuidRec ⟨feat, leaf, subleaf, reg, .rangeEq hi lo v⟩) := by
      unfold prettyCpuidRec; dsimp only
      exact safeTok_append2
        (safeTok_append2
          (safeTok_append2
            (safeTok_append2
              (safeTok_append2
                (safeTok_append2 hbase_safe (safeTok_decide (by decide)))
                (prettyNat_safe hi).1)
              (safeTok_decide (by decide)))
            (prettyNat_safe lo).1)
          (safeTok_decide (by decide)))
        (prettyNat_safe v).1
    have hne_na : prettyCpuidRec ⟨feat, leaf, subleaf, reg, .rangeEq hi lo v⟩ ≠ "n/a" := by
      unfold prettyCpuidRec; dsimp only
      have hre : feat ++ "." ++ leaf ++ "." ++ subleaf ++ "." ++ reg ++ "[" ++ prettyNat hi ++
          ":" ++ prettyNat lo ++ "]=" ++ prettyNat v =
          feat ++ "." ++ (leaf ++ "." ++ subleaf ++ "." ++ reg ++ "[" ++ prettyNat hi ++ ":" ++
            prettyNat lo ++ "]=" ++ prettyNat v) := by
        simp [String.append_assoc]
      rw [hre]; exact hn_na _ (hdot _)
    have hparse : parseCpuidRec (prettyCpuidRec ⟨feat, leaf, subleaf, reg, .rangeEq hi lo v⟩) =
        .ok ⟨feat, leaf, subleaf, reg, .rangeEq hi lo v⟩ := by
      unfold prettyCpuidRec parseCpuidRec; dsimp only
      have hre : feat ++ "." ++ leaf ++ "." ++ subleaf ++ "." ++ reg ++ "[" ++ prettyNat hi ++
          ":" ++ prettyNat lo ++ "]=" ++ prettyNat v =
          feat ++ "." ++ leaf ++ "." ++ subleaf ++ "." ++
            (reg ++ "[" ++ prettyNat hi ++ ":" ++ prettyNat lo ++ "]=" ++ prettyNat v) := by
        simp [String.append_assoc]
      rw [hre]
      have hndot : '.' ∉ (reg ++ "[" ++ prettyNat hi ++ ":" ++ prettyNat lo ++ "]=" ++
          prettyNat v).toList := by
        simp only [String.toList_append, List.mem_append, not_or]
        exact ⟨⟨⟨⟨⟨⟨hrg.2.1, by decide⟩, hi_nc.1⟩, by decide⟩, lo_nc.1⟩, by decide⟩, v_nc.1⟩
      rw [splitOnChar_dot_4 feat leaf subleaf _ hf.2.1 hl.2.1 hs.2.1 hndot]
      dsimp only
      have hsp1 : splitFirstStr "["
          (reg ++ "[" ++ prettyNat hi ++ ":" ++ prettyNat lo ++ "]=" ++ prettyNat v) =
          some (reg, prettyNat hi ++ ":" ++ prettyNat lo ++ "]=" ++ prettyNat v) := by
        have h1 : reg ++ "[" ++ prettyNat hi ++ ":" ++ prettyNat lo ++ "]=" ++ prettyNat v =
            reg ++ String.ofList ['['] ++
              (prettyNat hi ++ ":" ++ prettyNat lo ++ "]=" ++ prettyNat v) := by
          rw [show String.ofList ['['] = "[" by decide]; simp [String.append_assoc]
        rw [h1, show ("[" : String) = String.ofList ['['] by decide]
        exact splitFirstStr_single_hit '[' reg _ hrg.2.2.1
      rw [hsp1]; dsimp only
      have hsp2 : splitFirstStr "]="
          (prettyNat hi ++ ":" ++ prettyNat lo ++ "]=" ++ prettyNat v) =
          some (prettyNat hi ++ ":" ++ prettyNat lo, prettyNat v) := by
        have hno_rb : ']' ∉ (prettyNat hi ++ ":" ++ prettyNat lo).toList := by
          simp only [String.toList_append, List.mem_append, not_or]
          exact ⟨⟨hi_nc.2.2.1, by decide⟩, lo_nc.2.2.1⟩
        unfold splitFirstStr
        have he1 : ("]=" : String).isEmpty = false := by decide
        rw [he1]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show ("]=" : String).toList = [']', '='] by decide]
        have hl2 : (prettyNat hi ++ ":" ++ prettyNat lo ++ "]=" ++ prettyNat v).toList =
            (prettyNat hi ++ ":" ++ prettyNat lo).toList ++ [']', '='] ++ (prettyNat v).toList := by
          simp only [String.toList_append, show ("]=" : String).toList = [']', '='] by decide,
            List.append_assoc]
        rw [hl2]
        have hhit := splitFirstChars_hit_exact [']', '=']
          (prettyNat hi ++ ":" ++ prettyNat lo).toList (prettyNat v).toList (by simp)
          (fun i hi_lt heq => by
            rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_lt hi_lt)] at heq
            have hhead :
                ((prettyNat hi ++ ":" ++ prettyNat lo).toList.drop i ++
                  ([']', '='] ++ (prettyNat v).toList)).head? =
                some ((prettyNat hi ++ ":" ++ prettyNat lo).toList[i]) := by
              rw [List.head?_eq_getElem?]
              rw [List.getElem?_append_left (by rw [List.length_drop]; omega)]
              rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hi_lt]
            have hf0 := congrArg List.head? heq
            simp only [List.head?_take] at hf0
            rw [hhead] at hf0
            injection hf0 with hc
            exact hno_rb (hc ▸ List.getElem_mem hi_lt))
        simpa [String.ofList_toList, String.append_assoc] using hhit
      rw [hsp2]; dsimp only
      have hsp3 : splitFirstStr ":" (prettyNat hi ++ ":" ++ prettyNat lo) =
          some (prettyNat hi, prettyNat lo) := by
        rw [show (":" : String) = String.ofList [':'] by decide]
        exact splitFirstStr_single_hit ':' (prettyNat hi) (prettyNat lo) (prettyNat_safe hi).2.2
      rw [hsp3]; dsimp only
      rw [parseNat_prettyNat hi, parseNat_prettyNat lo, parseNat_prettyNat v]
    exact ⟨hparse, hsafe, hne_na⟩

private theorem parseCpuidLine_pretty (e : CpuidEntry) (he : CpuidEntryWf e) :
    parseCpuidLine (prettyCpuidEntry e) = .ok e ∧ CanonicalLine (prettyCpuidEntry e) := by
  obtain ⟨hisa, hcomma, hrecs⟩ := he
  have hisa_ne := hisa.1.1.1
  have hisa_trim := trimAscii_of_no_ws hisa.1.1.2
  have hisa_col : ':' ∉ e.isaSet.toList := hisa.2.2
  rcases e with ⟨isa, flag, recs⟩
  dsimp only at hisa hcomma hrecs hisa_ne hisa_trim hisa_col
  have hlhs_props :
      (':' ∉ (prettyCpuidLhs isa flag).toList) ∧
      (trimAscii (prettyCpuidLhs isa flag) = prettyCpuidLhs isa flag) ∧
      ('#' ∉ (prettyCpuidLhs isa flag).toList) ∧
      ('\n' ∉ (prettyCpuidLhs isa flag).toList) ∧
      ('\r' ∉ (prettyCpuidLhs isa flag).toList) ∧
      (prettyCpuidLhs isa flag ≠ "") ∧
      (∀ c, (prettyCpuidLhs isa flag).toList.head? = some c → isAsciiWs c = false) ∧
      (match flag with
        | none => splitFirstStr "," (prettyCpuidLhs isa flag) = none
        | some .fbit =>
          splitFirstStr "," (prettyCpuidLhs isa flag) = some (isa, " FBIT")
        | some .avx10 =>
          splitFirstStr "," (prettyCpuidLhs isa flag) = some (isa, " AVX10")) := by
    have hnl : '\n' ∉ isa.toList := fun hm => by
      have := hisa.1.1.2 '\n' hm; revert this; decide
    have hcr : '\r' ∉ isa.toList := fun hm => by
      have := hisa.1.1.2 '\r' hm; revert this; decide
    cases hisal : isa.toList with
    | nil => exact False.elim (hisa_ne (by rw [← String.ofList_toList (s := isa), hisal]))
    | cons ic ics =>
      have hih : isa.toList.head? = some ic := by rw [hisal]; rfl
      cases flag with
      | none =>
        refine ⟨hisa_col, hisa_trim, hisa.1.2.1, hnl, hcr, hisa_ne,
          fun c hc => (safeTok_bounds3 hisa.1).1 c hc, ?_⟩
        unfold prettyCpuidLhs splitFirstStr
        have he1 : ("," : String).isEmpty = false := by decide
        rw [he1]; simp only [Bool.false_eq_true, ↓reduceIte,
          show ("," : String).toList = [','] by decide]
        have hgo : ∀ (xs acc : List Char), ',' ∉ xs → splitFirstChars [','] acc xs = none := by
          intro xs acc hxs
          induction xs generalizing acc with
          | nil => rfl
          | cons c cs ih =>
            have hne : c ≠ ',' := fun h => hxs (h ▸ List.mem_cons_self)
            have hcs : ',' ∉ cs := fun hm => hxs (List.mem_cons_of_mem c hm)
            have hif : ((c :: cs).take [','].length == [',']) = false := by
              simp [List.take, beq_false_of_ne hne]
            simp only [splitFirstChars]
            rw [hif]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih (c :: acc) hcs
        exact hgo isa.toList [] hcomma
      | some fl =>
        have hfl_props : ∀ (tag : String) (htag : SafePlainTok tag ∧ ',' ∉ tag.toList),
            (':' ∉ (isa ++ ", " ++ tag).toList) ∧
            (trimAscii (isa ++ ", " ++ tag) = isa ++ ", " ++ tag) ∧
            ('#' ∉ (isa ++ ", " ++ tag).toList) ∧
            ('\n' ∉ (isa ++ ", " ++ tag).toList) ∧
            ('\r' ∉ (isa ++ ", " ++ tag).toList) ∧
            (isa ++ ", " ++ tag ≠ "") ∧
            (∀ c, (isa ++ ", " ++ tag).toList.head? = some c → isAsciiWs c = false) ∧
            splitFirstStr "," (isa ++ ", " ++ tag) = some (isa, " " ++ tag) := by
          intro tag htag
          have htag_nl : '\n' ∉ tag.toList := fun hm => by
            have := htag.1.1.1.2 '\n' hm; revert this; decide
          have htag_cr : '\r' ∉ tag.toList := fun hm => by
            have := htag.1.1.1.2 '\r' hm; revert this; decide
          have hne_s : isa ++ ", " ++ tag ≠ "" := by
            intro h; have := congrArg (fun x : String => x.toList.length) h
            rw [String.toList_append, String.toList_append] at this; simp at this
          have hhd_s : ∀ c, (isa ++ ", " ++ tag).toList.head? = some c → isAsciiWs c = false := by
            intro c hc
            rw [String.toList_append, String.toList_append, List.append_assoc,
              head_append_some _ _ hih] at hc
            exact (safeTok_bounds3 hisa.1).1 c (hih.trans hc)
          have hlast_s :
              ∀ d, (isa ++ ", " ++ tag).toList.getLast? = some d → isAsciiWs d = false := by
            intro d hd
            cases htl : tag.toList with
            | nil =>
              exact False.elim (htag.1.1.1.1 (by rw [← String.ofList_toList (s := tag), htl]))
            | cons tc tcs =>
              cases hrev : (tc :: tcs).reverse with
              | nil => have := congrArg List.reverse hrev; simp at this
              | cons td tds =>
                have htgl : tag.toList.getLast? = some td := by
                  rw [htl, List.getLast?_eq_head?_reverse, hrev]; rfl
                rw [String.toList_append, getLast_append_some _ _ htgl] at hd
                injection hd with eq; subst eq
                exact (safeTok_bounds3 htag.1.1).2 td htgl |>.1
          have hsp : splitFirstStr "," (isa ++ ", " ++ tag) = some (isa, " " ++ tag) := by
            have h1 : isa ++ ", " ++ tag = isa ++ String.ofList [','] ++ (" " ++ tag) := by
              rw [show String.ofList [','] = "," by decide]
              simp only [show (", " : String) = "," ++ " " from rfl, String.append_assoc]
            rw [h1, show ("," : String) = String.ofList [','] by decide]
            exact splitFirstStr_single_hit ',' isa (" " ++ tag) hcomma
          refine ⟨?_, trimAscii_bounds hne_s hhd_s hlast_s, ?_, ?_, ?_, hne_s, hhd_s, hsp⟩
          · rw [String.toList_append, String.toList_append]
            simp [hisa_col, htag.1.2.2]
          · rw [String.toList_append, String.toList_append]
            simp [hisa.1.2.1, htag.1.1.2.1]
          · rw [String.toList_append, String.toList_append]; simp [hnl, htag_nl]
          · rw [String.toList_append, String.toList_append]; simp [hcr, htag_cr]
        cases fl with
        | fbit =>
          have hfbit : SafePlainTok "FBIT" ∧ ',' ∉ ("FBIT" : String).toList :=
            ⟨⟨safeTok_decide (by decide), by decide, by decide⟩, by decide⟩
          have hp := hfl_props "FBIT" hfbit
          rw [String.append_assoc] at hp
          simpa [prettyCpuidLhs] using hp
        | avx10 =>
          have havx : SafePlainTok "AVX10" ∧ ',' ∉ ("AVX10" : String).toList :=
            ⟨⟨safeTok_decide (by decide), by decide, by decide⟩, by decide⟩
          have hp := hfl_props "AVX10" havx
          rw [String.append_assoc] at hp
          simpa [prettyCpuidLhs] using hp
  obtain ⟨hl_col, hl_trim, hl_hh, hl_hn, hl_hr, hl_ne, hl_hd, hl_sp⟩ := hlhs_props
  have hparse_lhs : ∀ rhs : String,
      splitFirstStr ":" (prettyCpuidLhs isa flag ++ ": " ++ rhs) =
        some (prettyCpuidLhs isa flag, " " ++ rhs) := by
    intro rhs
    have h1 : prettyCpuidLhs isa flag ++ ": " ++ rhs =
        prettyCpuidLhs isa flag ++ String.ofList [':'] ++ (" " ++ rhs) := by
      rw [show String.ofList [':'] = ":" by decide]
      simp only [show (": " : String) = ":" ++ " " from rfl, String.append_assoc]
    rw [h1, show (":" : String) = String.ofList [':'] by decide]
    exact splitFirstStr_single_hit ':' (prettyCpuidLhs isa flag) (" " ++ rhs) hl_col
  cases recs with
  | nil =>
    have hparse : parseCpuidLine (prettyCpuidEntry ⟨isa, flag, []⟩) = .ok ⟨isa, flag, []⟩ := by
      unfold prettyCpuidEntry parseCpuidLine
      simp only [List.isEmpty_nil, ↓reduceIte]
      have h1 : prettyCpuidLhs isa flag ++ ": n/a" = prettyCpuidLhs isa flag ++ ": " ++ "n/a" := by
        rw [show (": n/a" : String) = ": " ++ "n/a" from rfl, String.append_assoc]
      rw [h1, hparse_lhs "n/a"]; dsimp only
      rw [hl_trim]
      have hts : tokSplit " n/a" = ["n/a"] := by decide
      cases flag with
      | none =>
        rw [hl_sp]; simp only [prettyCpuidLhs, bind, Except.bind]
        simp [String.isEmpty_eq_false_iff.mpr hisa_ne, hts]
      | some fl =>
        cases fl with
        | fbit =>
          rw [hl_sp]; dsimp only [prettyCpuidLhs]
          have htr : trimAscii " FBIT" = "FBIT" := by decide
          rw [htr, hisa_trim]
          simp [parseCpuidFlag, bind, Except.bind,
            String.isEmpty_eq_false_iff.mpr hisa_ne, hts]
        | avx10 =>
          rw [hl_sp]; dsimp only [prettyCpuidLhs]
          have htr : trimAscii " AVX10" = "AVX10" := by decide
          rw [htr, hisa_trim]
          simp [parseCpuidFlag, bind, Except.bind,
            String.isEmpty_eq_false_iff.mpr hisa_ne, hts]
    have hcan : CanonicalLine (prettyCpuidEntry ⟨isa, flag, []⟩) := by
      unfold prettyCpuidEntry; simp only [List.isEmpty_nil, ↓reduceIte]
      cases hlhs : (prettyCpuidLhs isa flag).toList with
      | nil =>
        exact False.elim
          (hl_ne (by rw [← String.ofList_toList (s := prettyCpuidLhs isa flag), hlhs]))
      | cons c0 cs0 =>
        have hh0 : (prettyCpuidLhs isa flag).toList.head? = some c0 := by rw [hlhs]; rfl
        apply canonicalLine_of_bounds
        · intro h; have := congrArg (fun x : String => x.toList.length) h
          rw [String.toList_append] at this; simp at this
        · rw [String.toList_append]; simp [hl_hh]
        · rw [String.toList_append]; simp [hl_hn]
        · rw [String.toList_append]; simp [hl_hr]
        · intro c hc; rw [String.toList_append, head_append_some _ _ hh0] at hc
          exact hl_hd c (hh0.trans hc)
        · intro d hd
          have hl : (prettyCpuidLhs isa flag ++ ": n/a").toList.getLast? = some 'a' := by
            rw [String.toList_append]; exact getLast_append_some _ _ (by decide)
          rw [hl] at hd; injection hd with eq; subst eq; decide
    exact ⟨hparse, hcan⟩
  | cons r rs =>
    let toks := (r :: rs).map prettyCpuidRec
    have htoks_ne : toks ≠ [] := by simp [toks]
    have htoks_safe : ∀ t ∈ toks, SafeTok t := by
      intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      exact (parseCpuidRec_pretty x (hrecs x hx)).2.1
    have hcan_rhs := joinSpaces_canonicalLine htoks_ne htoks_safe
    have hsplit_rhs : tokSplit (" " ++ joinWith " " toks) = toks :=
      tokSplit_space_join toks htoks_safe
    have hnot_na : (toks == ["n/a"]) = false := by
      apply beq_false_of_ne; intro heq
      have h0 : prettyCpuidRec r = "n/a" := by
        have := congrArg List.head? heq
        simp only [toks, List.map_cons, List.head?_cons, Option.some.injEq] at this
        exact this
      exact (parseCpuidRec_pretty r (hrecs r List.mem_cons_self)).2.2 h0
    have hparse : parseCpuidLine (prettyCpuidEntry ⟨isa, flag, r :: rs⟩) =
        .ok ⟨isa, flag, r :: rs⟩ := by
      unfold prettyCpuidEntry parseCpuidLine
      dsimp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      change parseCpuidLine (prettyCpuidLhs isa flag ++ ": " ++ joinWith " " toks) =
        .ok ⟨isa, flag, r :: rs⟩
      unfold parseCpuidLine
      rw [hparse_lhs (joinWith " " toks)]; dsimp only
      rw [hl_trim]
      have hm : toks.mapM parseCpuidRec = .ok (r :: rs) := by
        have hok : (r :: rs).mapM (fun x => parseCpuidRec (prettyCpuidRec x)) =
            .ok ((r :: rs).map id) :=
          mapM_except_eq (fun x => parseCpuidRec (prettyCpuidRec x)) id (r :: rs)
            (fun x hx => (parseCpuidRec_pretty x (hrecs x hx)).1)
        have hmap : toks.mapM parseCpuidRec =
            (r :: rs).mapM (fun x => parseCpuidRec (prettyCpuidRec x)) := by
          simp only [toks, List.mapM_map]; rfl
        rw [hmap, hok]; simp
      cases flag with
      | none =>
        rw [hl_sp]; simp only [prettyCpuidLhs, bind, Except.bind]
        rw [hsplit_rhs, hnot_na, hm]
        simp [String.isEmpty_eq_false_iff.mpr hisa_ne, htoks_ne]
      | some fl =>
        cases fl with
        | fbit =>
          rw [hl_sp]; dsimp only [prettyCpuidLhs]
          have htr : trimAscii " FBIT" = "FBIT" := by decide
          rw [htr, hisa_trim]
          simp only [parseCpuidFlag, bind, Except.bind]
          rw [hsplit_rhs, hnot_na, hm]
          simp [String.isEmpty_eq_false_iff.mpr hisa_ne, htoks_ne]
        | avx10 =>
          rw [hl_sp]; dsimp only [prettyCpuidLhs]
          have htr : trimAscii " AVX10" = "AVX10" := by decide
          rw [htr, hisa_trim]
          simp only [parseCpuidFlag, bind, Except.bind]
          rw [hsplit_rhs, hnot_na, hm]
          simp [String.isEmpty_eq_false_iff.mpr hisa_ne, htoks_ne]
    have hcan : CanonicalLine (prettyCpuidEntry ⟨isa, flag, r :: rs⟩) := by
      unfold prettyCpuidEntry; dsimp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      change CanonicalLine (prettyCpuidLhs isa flag ++ ": " ++ joinWith " " toks)
      obtain ⟨hr_ne, hr_hh, hr_hn, hr_hr, _, _⟩ := hcan_rhs
      cases hlhs : (prettyCpuidLhs isa flag).toList with
      | nil =>
        exact False.elim
          (hl_ne (by rw [← String.ofList_toList (s := prettyCpuidLhs isa flag), hlhs]))
      | cons c0 cs0 =>
        have hh0 : (prettyCpuidLhs isa flag).toList.head? = some c0 := by rw [hlhs]; rfl
        apply canonicalLine_of_bounds
        · intro h; have := congrArg (fun x : String => x.toList.length) h
          rw [String.toList_append, String.toList_append] at this; simp at this
        · rw [String.toList_append, String.toList_append]; simp [hl_hh, hr_hh]
        · rw [String.toList_append, String.toList_append]; simp [hl_hn, hr_hn]
        · rw [String.toList_append, String.toList_append]; simp [hl_hr, hr_hr]
        · intro c hc
          rw [String.toList_append, String.toList_append, List.append_assoc,
            head_append_some _ _ hh0] at hc
          exact hl_hd c (hh0.trans hc)
        · intro d hd
          rw [String.toList_append, List.getLast?_append] at hd
          cases hgl : (joinWith " " toks).toList.getLast? with
          | none =>
            exfalso; apply hr_ne
            have hnil : (joinWith " " toks).toList = [] := List.getLast?_eq_none_iff.mp hgl
            rw [← String.ofList_toList (s := joinWith " " toks), hnil]
          | some y =>
            rw [hgl] at hd
            have hd' : some y = some d := hd
            injection hd' with hyd; subst hyd
            exact joinSpaces_getLast_safe toks htoks_ne htoks_safe y hgl
    exact ⟨hparse, hcan⟩

public theorem parseCpuidEntries_pretty (es : List CpuidEntry)
    (hes : ∀ e ∈ es, CpuidEntryWf e) :
    parseCpuidEntries (prettyCpuidEntries es) = .ok es := by
  apply parseLineList_pretty CpuidEntryWf parseCpuidLine prettyCpuidEntry
  · intro e he; exact (parseCpuidLine_pretty e he).1
  · intro e he; exact (parseCpuidLine_pretty e he).2
  · exact hes

-- ============================================================================
-- 3. Opcode Map Description Parser (`all-map-descriptions.txt`)
-- ============================================================================

@[expose] public def parseMapSpace : String → Except String MapSpace
  | "legacy" => .ok .legacy
  | "vex" => .ok .vex
  | "evex" => .ok .evex
  | "xop" => .ok .xop
  | s => .error s!"invalid map space: {s}"

@[expose] public def prettyMapSpace : MapSpace → String
  | .legacy => "legacy"
  | .vex => "vex"
  | .evex => "evex"
  | .xop => "xop"

@[expose] public def parseMapNo (s : String) : Except String MapNo :=
  if s == "AMD3DNOW" then .ok .amd3dnow
  else if startsWithStr s "0x" || startsWithStr s "0X" then
    match parseHexNat? s with
    | some n => .ok (.num n true)
    | none => .error s!"invalid hex mapNo: {s}"
  else
    match parseNat? s with
    | some n => .ok (.num n false)
    | none => .error s!"invalid mapNo: {s}"

@[expose] public def prettyMapNo : MapNo → String
  | .amd3dnow => "AMD3DNOW"
  | .num n true => prettyHexNat n
  | .num n false => prettyNat n

@[expose] public def parseMapModrmHint : String → Except String MapModrmHint
  | "var" => .ok .var
  | "yes" => .ok .yes
  | "no" => .ok .no
  | s => .error s!"invalid modrm hint: {s}"

@[expose] public def prettyMapModrmHint : MapModrmHint → String
  | .var => "var"
  | .yes => "yes"
  | .no => "no"

@[expose] public def parseMapDispHint : String → Except String MapDispHint
  | "var" => .ok .var
  | "no" => .ok .no
  | s => .error s!"invalid disp hint: {s}"

@[expose] public def prettyMapDispHint : MapDispHint → String
  | .var => "var"
  | .no => "no"

@[expose] public def parseMapImmHint (s : String) : Except String MapImmHint :=
  if s == "var" then .ok .var
  else
    match parseNat? s with
    | some n => .ok (.const n)
    | none => .error s!"invalid imm hint: {s}"

@[expose] public def prettyMapImmHint : MapImmHint → String
  | .var => "var"
  | .const n => prettyNat n

/-- Parse one preprocessed line from `all-map-descriptions.txt`. -/
@[expose] public def parseMapDescLine (line : String) : Except String MapDesc := do
  match ← shlexSplit line with
  | [nm, spS, escS, moS, mnS, mdS, dpS, imS, posS, pat] => do
    let sp ← parseMapSpace spS
    let esc := if escS == "N/A" then none else some escS
    let mo := if moS == "N/A" then none else some moS
    let mn ← parseMapNo mnS
    let md ← parseMapModrmHint mdS
    let dp ← parseMapDispHint dpS
    let im ← parseMapImmHint imS
    let pos ←
      match parseInt? posS with
      | some i => .ok i
      | none => .error s!"invalid opc_pos: {posS}"
    .ok ⟨nm, sp, esc, mo, mn, md, dp, im, pos, pat⟩
  | toks => .error s!"expected 10 fields in map description, got {toks.length}: {line}"

/-- Pretty-print one `MapDesc`. -/
@[expose] public def prettyMapDesc (m : MapDesc) : String :=
  joinWith " "
    [ m.name
    , prettyMapSpace m.space
    , m.esc.getD "N/A"
    , m.mapOpc.getD "N/A"
    , prettyMapNo m.mapNo
    , prettyMapModrmHint m.modrm
    , prettyMapDispHint m.disp
    , prettyMapImmHint m.imm
    , prettyInt m.opcPos
    , "'" ++ m.pattern ++ "'" ]

/-- Parse `all-map-descriptions.txt` text. -/
@[expose] public def parseMapDescs (s : String) : Except String (List MapDesc) :=
  parseLineList parseMapDescLine (preprocessString false s)

/-- Parse `all-map-descriptions.txt` raw bytes. -/
@[expose] public def parseMapDescsBytes (raw : ByteArray) : Except String (List MapDesc) := do
  parseLineList parseMapDescLine (← preprocessBytes false raw)

/-- Pretty-print a list of `MapDesc`s. -/
@[expose] public def prettyMapDescs (ms : List MapDesc) : String :=
  joinWith "\n" (ms.map prettyMapDesc)

@[expose] public def ShlexPlainTok (s : String) : Prop :=
  SafeTok s ∧ '\'' ∉ s.toList ∧ '"' ∉ s.toList

@[expose] public def MapDescWf (m : MapDesc) : Prop :=
  ShlexPlainTok m.name ∧
  (∀ e, m.esc = some e → ShlexPlainTok e ∧ e ≠ "N/A") ∧
  (∀ o, m.mapOpc = some o → ShlexPlainTok o ∧ o ≠ "N/A") ∧
  '\'' ∉ m.pattern.toList ∧ '#' ∉ m.pattern.toList ∧
  '\n' ∉ m.pattern.toList ∧ '\r' ∉ m.pattern.toList

private theorem shlexChars_plain_acc (cs rest cur : List Char) (acc : List String)
    (hcs : ∀ c ∈ cs, isAsciiWs c = false ∧ c ≠ '\'' ∧ c ≠ '"') :
    shlexChars .normal true cur acc (cs ++ ' ' :: rest) =
      shlexChars .normal false []
        (String.ofList (cs.reverse ++ cur).reverse :: acc) rest := by
  induction cs generalizing cur with
  | nil =>
    simp [shlexChars, show isAsciiWs ' ' = true by decide]
  | cons c cs ih =>
    have hc := hcs c List.mem_cons_self
    simp only [List.cons_append, shlexChars, hc.1, Bool.false_eq_true, ↓reduceIte,
      beq_false_of_ne hc.2.1, beq_false_of_ne hc.2.2]
    rw [ih (c :: cur) (fun x hx => hcs x (List.mem_cons_of_mem c hx))]
    simp [List.append_assoc]

private theorem shlexChars_plain_tok (tok : String) (rest : List Char)
    (acc : List String) (ht : ShlexPlainTok tok) :
    shlexChars .normal false [] acc (tok.toList ++ ' ' :: rest) =
      shlexChars .normal false [] (tok :: acc) rest := by
  cases htl : tok.toList with
  | nil => exact False.elim (ht.1.1.1 (by rw [← String.ofList_toList (s := tok), htl]))
  | cons c cs =>
    have hc_mem : c ∈ tok.toList := by rw [htl]; exact List.mem_cons_self
    have hc_ws : isAsciiWs c = false := ht.1.1.2 c hc_mem
    have hc_q1 : c ≠ '\'' := fun eq => ht.2.1 (eq ▸ hc_mem)
    have hc_q2 : c ≠ '"' := fun eq => ht.2.2 (eq ▸ hc_mem)
    simp only [List.cons_append, shlexChars, hc_ws, Bool.false_eq_true, ↓reduceIte,
      beq_false_of_ne hc_q1, beq_false_of_ne hc_q2]
    rw [shlexChars_plain_acc cs rest [c] acc (fun x hx => by
      have hm : x ∈ tok.toList := by rw [htl]; exact List.mem_cons_of_mem c hx
      exact ⟨ht.1.1.2 x hm, fun eq => ht.2.1 (eq ▸ hm), fun eq => ht.2.2 (eq ▸ hm)⟩)]
    have hrev : String.ofList (cs.reverse ++ [c]).reverse = tok := by
      rw [List.reverse_append, List.reverse_reverse, List.reverse_singleton,
        List.singleton_append, ← htl, String.ofList_toList]
    rw [hrev]

private theorem shlexChars_inSingle_end (cs cur : List Char) (acc : List String)
    (hcs : '\'' ∉ cs) :
    shlexChars .inSingle true cur acc (cs ++ ['\'']) =
      .ok (String.ofList (cs.reverse ++ cur).reverse :: acc).reverse := by
  induction cs generalizing cur with
  | nil => simp [shlexChars]
  | cons c cs ih =>
    have hc : c ≠ '\'' := fun eq => hcs (eq ▸ List.mem_cons_self)
    simp only [List.cons_append, shlexChars, beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
    rw [ih (c :: cur) (fun hm => hcs (List.mem_cons_of_mem c hm))]
    simp [List.append_assoc]

private theorem shlexChars_single_end (p : String) (acc : List String) (hp : '\'' ∉ p.toList) :
    shlexChars .normal false [] acc ('\'' :: p.toList ++ ['\'']) =
      .ok (p :: acc).reverse := by
  have hws : isAsciiWs '\'' = false := by decide
  simp only [List.cons_append, shlexChars, hws, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  rw [shlexChars_inSingle_end p.toList [] acc hp]
  simp

private theorem shlexChars_space_list (toks : List String) (lastP : String)
    (htoks : ∀ t ∈ toks, ShlexPlainTok t) (hlast : '\'' ∉ lastP.toList) :
    shlexSplit (joinWith " " (toks ++ ["'" ++ lastP ++ "'"])) = .ok (toks ++ [lastP]) := by
  unfold shlexSplit
  have hgo : ∀ (ts : List String) (acc : List String),
      (∀ t ∈ ts, ShlexPlainTok t) →
      shlexChars .normal false [] acc (joinWith " " (ts ++ ["'" ++ lastP ++ "'"])).toList =
        .ok (acc.reverse ++ ts ++ [lastP]) := by
    intro ts acc hts
    induction ts generalizing acc with
    | nil =>
      simp only [List.nil_append, joinWith, String.toList_append]
      have hl : ("'".toList ++ lastP.toList ++ "'".toList) = '\'' :: lastP.toList ++ ['\''] := by
        simp
      rw [hl, shlexChars_single_end lastP acc hlast]
      simp
    | cons t ts ih =>
      have hjw : joinWith " " ((t :: ts) ++ ["'" ++ lastP ++ "'"]) =
          t ++ " " ++ joinWith " " (ts ++ ["'" ++ lastP ++ "'"]) := by
        cases ts with
        | nil => rfl
        | cons _ _ => rfl
      rw [hjw, String.toList_append, String.toList_append]
      have hws : (" ".toList ++ (joinWith " " (ts ++ ["'" ++ lastP ++ "'"])).toList) =
          ' ' :: (joinWith " " (ts ++ ["'" ++ lastP ++ "'"])).toList := by simp
      rw [List.append_assoc, hws]
      rw [shlexChars_plain_tok t _ acc (hts t List.mem_cons_self)]
      rw [ih (t :: acc) (fun x hx => hts x (List.mem_cons_of_mem t hx))]
      simp
  simpa using hgo toks [] htoks

private theorem shlexPlain_of_decide {s : String}
    (h1 : isSafeTok s = true) (h2 : '\'' ∉ s.toList) (h3 : '"' ∉ s.toList) :
    ShlexPlainTok s :=
  ⟨safeTok_of_isSafeTok h1, h2, h3⟩

private theorem shlexPlain_nat (n : Nat) : ShlexPlainTok (prettyNat n) := by
  refine ⟨(prettyNat_safe n).1, fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨d, hd⟩ := prettyNat_chars n '\'' hm
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => cases hd
    | _ + 10 => cases hd
  · obtain ⟨d, hd⟩ := prettyNat_chars n '"' hm
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => cases hd
    | _ + 10 => cases hd

private theorem shlexPlain_int (i : Int) : ShlexPlainTok (prettyInt i) := by
  refine ⟨(prettyInt_safe i).1, fun hm => ?_, fun hm => ?_⟩
  · unfold prettyInt at hm; split at hm
    · rw [String.toList_append] at hm
      simp only [List.mem_append, show ("-" : String).toList = ['-'] by decide,
        List.mem_singleton] at hm
      rcases hm with h | h
      · cases h
      · exact (shlexPlain_nat i.natAbs).2.1 h
    · exact (shlexPlain_nat i.toNat).2.1 hm
  · unfold prettyInt at hm; split at hm
    · rw [String.toList_append] at hm
      simp only [List.mem_append, show ("-" : String).toList = ['-'] by decide,
        List.mem_singleton] at hm
      rcases hm with h | h
      · cases h
      · exact (shlexPlain_nat i.natAbs).2.2 h
    · exact (shlexPlain_nat i.toNat).2.2 hm

private theorem parseMapNo_pretty (mn : MapNo) :
    parseMapNo (prettyMapNo mn) = .ok mn ∧ ShlexPlainTok (prettyMapNo mn) := by
  cases mn with
  | amd3dnow =>
    refine ⟨rfl, shlexPlain_of_decide (by decide) (by decide) (by decide)⟩
  | num n isHex =>
    cases isHex with
    | true =>
      have hs := prettyHexNat_safe n
      refine ⟨?_, ⟨hs.1.1, hs.2.1, hs.2.2⟩⟩
      unfold prettyMapNo parseMapNo; dsimp only
      have hne_amd : (prettyHexNat n == "AMD3DNOW") = false := by
        apply beq_false_of_ne; intro h
        have hhd := congrArg (fun x : String => x.toList.head?) h
        unfold prettyHexNat at hhd; simp at hhd
      have hpre : startsWithStr (prettyHexNat n) "0x" = true := by
        unfold prettyHexNat startsWithStr; simp
      rw [hne_amd]; simp only [Bool.false_eq_true, ↓reduceIte, hpre, Bool.true_or]
      rw [parseHexNat_prettyHexNat n]
    | false =>
      have hn := shlexPlain_nat n
      refine ⟨?_, hn⟩
      unfold prettyMapNo parseMapNo; dsimp only
      have hc := prettyNat_chars n
      have hnot_amd : (prettyNat n == "AMD3DNOW") = false := by
        apply beq_false_of_ne; intro h
        have hm : 'A' ∈ (prettyNat n).toList := by rw [h]; decide
        obtain ⟨d, hd⟩ := hc 'A' hm
        match d with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => cases hd
        | _ + 10 => cases hd
      have hnot_0x : startsWithStr (prettyNat n) "0x" = false := by
        unfold startsWithStr; apply beq_false_of_ne; intro h
        have hm : 'x' ∈ (prettyNat n).toList := by
          have := List.mem_of_mem_take (h ▸ (by decide : 'x' ∈ ("0x" : String).toList))
          exact this
        obtain ⟨d, hd⟩ := hc 'x' hm
        match d with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => cases hd
        | _ + 10 => cases hd
      have hnot_0X : startsWithStr (prettyNat n) "0X" = false := by
        unfold startsWithStr; apply beq_false_of_ne; intro h
        have hm : 'X' ∈ (prettyNat n).toList := by
          have := List.mem_of_mem_take (h ▸ (by decide : 'X' ∈ ("0X" : String).toList))
          exact this
        obtain ⟨d, hd⟩ := hc 'X' hm
        match d with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => cases hd
        | _ + 10 => cases hd
      rw [hnot_amd, hnot_0x, hnot_0X]
      simp only [Bool.false_eq_true, Bool.or_self, ↓reduceIte, parseNat_prettyNat n]

private theorem parseMapDescLine_pretty (m : MapDesc) (hm : MapDescWf m) :
    parseMapDescLine (prettyMapDesc m) = .ok m ∧ CanonicalLine (prettyMapDesc m) := by
  obtain ⟨hnm, hesc, hmo, hpq, hph, hpn, hpr⟩ := hm
  rcases m with ⟨nm, sp, esc, mo, mn, md, dp, im, pos, pat⟩
  dsimp only at hnm hesc hmo hpq hph hpn hpr
  let t0 := nm
  let t1 := prettyMapSpace sp
  let t2 := esc.getD "N/A"
  let t3 := mo.getD "N/A"
  let t4 := prettyMapNo mn
  let t5 := prettyMapModrmHint md
  let t6 := prettyMapDispHint dp
  let t7 := prettyMapImmHint im
  let t8 := prettyInt pos
  let toks := [t0, t1, t2, t3, t4, t5, t6, t7, t8]
  have ht1 : ShlexPlainTok t1 := by
    cases sp <;> exact shlexPlain_of_decide (by decide) (by decide) (by decide)
  have ht2 : ShlexPlainTok t2 := by
    cases esc with
    | none => exact shlexPlain_of_decide (by decide) (by decide) (by decide)
    | some e => exact (hesc e rfl).1
  have ht3 : ShlexPlainTok t3 := by
    cases mo with
    | none => exact shlexPlain_of_decide (by decide) (by decide) (by decide)
    | some o => exact (hmo o rfl).1
  have ht4 : ShlexPlainTok t4 := (parseMapNo_pretty mn).2
  have ht5 : ShlexPlainTok t5 := by
    cases md <;> exact shlexPlain_of_decide (by decide) (by decide) (by decide)
  have ht6 : ShlexPlainTok t6 := by
    cases dp <;> exact shlexPlain_of_decide (by decide) (by decide) (by decide)
  have ht7 : ShlexPlainTok t7 := by
    cases im with
    | var => exact shlexPlain_of_decide (by decide) (by decide) (by decide)
    | const n => exact shlexPlain_nat n
  have ht8 : ShlexPlainTok t8 := shlexPlain_int pos
  have htoks_shlex : ∀ t ∈ toks, ShlexPlainTok t := by
    intro t ht
    simp only [toks, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnm
    · exact ht1
    · exact ht2
    · exact ht3
    · exact ht4
    · exact ht5
    · exact ht6
    · exact ht7
    · exact ht8
  have hpretty_eq : prettyMapDesc ⟨nm, sp, esc, mo, mn, md, dp, im, pos, pat⟩ =
      joinWith " " (toks ++ ["'" ++ pat ++ "'"]) := rfl
  have hshlex := shlexChars_space_list toks pat htoks_shlex hpq
  have hparse : parseMapDescLine (prettyMapDesc ⟨nm, sp, esc, mo, mn, md, dp, im, pos, pat⟩) =
      .ok ⟨nm, sp, esc, mo, mn, md, dp, im, pos, pat⟩ := by
    rw [hpretty_eq]
    unfold parseMapDescLine
    rw [hshlex]
    simp only [toks, List.cons_append, List.nil_append, bind, Except.bind]
    have hsp : parseMapSpace t1 = .ok sp := by cases sp <;> rfl
    have hesc' : (if t2 == "N/A" then none else some t2) = esc := by
      cases esc with
      | none => rfl
      | some e =>
        have hne : (e == "N/A") = false := beq_false_of_ne (hesc e rfl).2
        simp [t2, hne]
    have hmo' : (if t3 == "N/A" then none else some t3) = mo := by
      cases mo with
      | none => rfl
      | some o =>
        have hne : (o == "N/A") = false := beq_false_of_ne (hmo o rfl).2
        simp [t3, hne]
    have hmn' : parseMapNo t4 = .ok mn := (parseMapNo_pretty mn).1
    have hmd' : parseMapModrmHint t5 = .ok md := by cases md <;> rfl
    have hdp' : parseMapDispHint t6 = .ok dp := by cases dp <;> rfl
    have him' : parseMapImmHint t7 = .ok im := by
      cases im with
      | var => rfl
      | const n =>
        unfold t7 prettyMapImmHint parseMapImmHint
        have hne : (prettyNat n == "var") = false := by
          apply beq_false_of_ne; intro h
          have hm : 'v' ∈ (prettyNat n).toList := by rw [h]; decide
          obtain ⟨d, hd⟩ := prettyNat_chars n 'v' hm
          match d with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => cases hd
          | _ + 10 => cases hd
        simp [hne, parseNat_prettyNat n]
    have hpos' : parseInt? t8 = some pos := parseInt_prettyInt pos
    simp only [hsp, hmn', hmd', hdp', him', hpos', hesc', hmo']
    rfl
  have hcan : CanonicalLine (prettyMapDesc ⟨nm, sp, esc, mo, mn, md, dp, im, pos, pat⟩) := by
    have htoks_safe : ∀ t ∈ toks, SafeTok t := fun t ht => (htoks_shlex t ht).1
    have hcan_pre := joinSpaces_canonicalLine (by simp [toks]) htoks_safe
    have hjw : joinWith " " (toks ++ ["'" ++ pat ++ "'"]) =
        joinWith " " toks ++ (" '" ++ pat ++ "'") := by
      simp only [toks, List.cons_append, List.nil_append, joinWith, String.append_assoc]; rfl
    rw [hpretty_eq, hjw]
    obtain ⟨_, h2, h3, h4, _, _⟩ := hcan_pre
    cases hnml : nm.toList with
    | nil => exact False.elim (hnm.1.1.1 (by rw [← String.ofList_toList (s := nm), hnml]))
    | cons nc ncs =>
      have hnh : nm.toList.head? = some nc := by rw [hnml]; rfl
      have hhead_pre : (joinWith " " toks).toList.head? = some nc := by
        have ht : joinWith " " toks =
            t0 ++ " " ++ joinWith " " [t1, t2, t3, t4, t5, t6, t7, t8] := rfl
        rw [ht, String.toList_append, String.toList_append, List.append_assoc]
        exact head_append_some _ _ hnh
      apply canonicalLine_of_bounds
      · intro h; have := congrArg (fun x : String => x.toList.length) h
        rw [String.toList_append, String.toList_append] at this; simp at this
      · rw [String.toList_append, String.toList_append, String.toList_append]
        simp [h2, hph]
      · rw [String.toList_append, String.toList_append, String.toList_append]
        simp [h3, hpn]
      · rw [String.toList_append, String.toList_append, String.toList_append]
        simp [h4, hpr]
      · intro c hc
        rw [String.toList_append] at hc
        exact (safeTok_bounds3 hnm.1).1 c
          (hnh.trans (head_append_some _ _ hhead_pre |>.symm.trans hc))
      · intro d hd
        have hl : (joinWith " " toks ++ (" '" ++ pat ++ "'")).toList.getLast? = some '\'' := by
          rw [String.toList_append]; apply getLast_append_some
          rw [String.toList_append, String.toList_append]
          exact getLast_append_some _ _ (by decide)
        rw [hl] at hd; injection hd with eq; subst eq; decide
  exact ⟨hparse, hcan⟩

public theorem parseMapDescs_pretty (ms : List MapDesc) (hms : ∀ m ∈ ms, MapDescWf m) :
    parseMapDescs (prettyMapDescs ms) = .ok ms := by
  apply parseLineList_pretty MapDescWf parseMapDescLine prettyMapDesc
  · intro m hm; exact (parseMapDescLine_pretty m hm).1
  · intro m hm; exact (parseMapDescLine_pretty m hm).2
  · exact hms

end LeanQbe.T.Examples.Xed.Spec.MetaParser3
