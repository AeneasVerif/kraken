/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Xed.Spec.Ast
public import LeanQbe.T.Examples.Xed.Db.Types

/-!
# Intel XED Abstract Form Signatures & Pairwise Disjointness Checker (`Db/DisjointSig.lean`)

Computable abstract bit-stream/field-guard signatures (`FormSig`), bit-trie
bucketing, and `checkFormsDisjoint` used by `Db/Semantics.lean` to discharge
`XedDb.Wf` constructively (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Db.Semantics

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Db

/-- Decoder-skip (`DS` in `all-fields.txt`) fields are encoder-side annotations, not dec guards. -/
@[expose] public def isDecSkipField (fld : String) : Bool :=
  fld == "SKIP_OSZ" || fld == "NOREX2" || fld == "NEED_SIB" || fld == "ENC_DELETE"

/-- Convert `v` into an MSB-first fixed-width `List Bool` of length `w`. -/
@[expose] public def natToBools (w v : Nat) : List Bool :=
  match w with
  | 0 => []
  | k + 1 => natToBools k (v / 2) ++ [v % 2 == 1]

/-- Convert a `BitVal` to `Option Bool` (`none` for wildcards). -/
@[expose] public def bitValToOptBool : BitVal → Option Bool
  | .b0 => some false
  | .b1 => some true
  | .wild _ => none

/-- Extract the numeric operand checked by `evalGuard`, if any. -/
@[expose] public def guardValNum? : GuardVal → Option Nat
  | .num v _ => some v
  | .invalid => some 0
  | _ => none

/-- Byte-length / bit-width rule for immediate and displacement pattern nonterminals. -/
public inductive ImmLenRule where
  | fixed (nBytes widthVal : Nat)
  | zEosz
  | vEosz
  | vEasz
  deriving DecidableEq, Repr

/-- Unified static classification of XED pattern nonterminals. -/
public inductive NtKind where
  | modrm
  | readImm (valField widthField : String) (rule : ImmLenRule)
  | df64
  | force64
  | one
  | noop
  | unknown
  deriving DecidableEq, Repr

/-- Classify a pattern nonterminal once for both `evalPatternNt` and `DisjointSig`. -/
@[expose] public def classifyNt (nm : String) : NtKind :=
  match nm with
  | "MODRM" | "MODRM64alt32" | "MODRM32" | "MODRM16"
  | "VMODRM_XMM" | "VMODRM_YMM"
  | "UISA_VMODRM_XMM" | "UISA_VMODRM_YMM" | "UISA_VMODRM_ZMM" => .modrm
  | "DF64" => .df64
  | "FORCE64" => .force64
  | "ONE" => .one
  | "SIMM8" | "UIMM8" | "SE_IMM8" => .readImm "UIMM0" "IMM_WIDTH" (.fixed 1 8)
  | "UIMM8_1" => .readImm "UIMM1" "IMM1_BYTES" (.fixed 1 1)
  | "UIMM16" => .readImm "UIMM0" "IMM_WIDTH" (.fixed 2 16)
  | "UIMM32" => .readImm "UIMM0" "IMM_WIDTH" (.fixed 4 32)
  | "SIMMz" => .readImm "UIMM0" "IMM_WIDTH" .zEosz
  | "UIMMv" => .readImm "UIMM0" "IMM_WIDTH" .vEosz
  | "BRDISP8" | "MEMDISP8" => .readImm "DISP" "DISP_WIDTH" (.fixed 1 8)
  | "MEMDISP16" => .readImm "DISP" "DISP_WIDTH" (.fixed 2 16)
  | "BRDISP32" | "MEMDISP32" => .readImm "DISP" "DISP_WIDTH" (.fixed 4 32)
  | "BRDISPz" => .readImm "DISP" "DISP_WIDTH" .zEosz
  | "BRDISP64" => .readImm "DISP" "DISP_WIDTH" (.fixed 8 64)
  | "MEMDISP" | "MEMDISPv" => .readImm "DISP" "DISP_WIDTH" .vEasz
  | "IMMUNE66" | "IMMUNE66_LOOP64" | "IMMUNE_REXW" | "IGNORE66"
  | "BRANCH_HINT" | "CET_NO_TRACK" | "REMOVE_SEGMENT" | "CR_WIDTH"
  | "OSZ_NONTERM" | "ASZ_NONTERM" | "REFINING66" | "PREFIX66"
  | "FIX_ROUND_LEN128" | "FIX_ROUND_LEN512" | "EVAPX" | "EVAPX_SCC"
  | "NELEM_FULL" | "NELEM_HALF" | "NELEM_FULLMEM" | "NELEM_TUPLE1"
  | "NELEM_TUPLE2" | "NELEM_TUPLE4" | "NELEM_TUPLE8" | "NELEM_MOVDDUP"
  | "NELEM_GSCAT" | "NELEM_MEM128" | "NELEM_OCTUPLE" | "NELEM_QUARTERMEM"
  | "NELEM_HALFMEM" | "NELEM_TUPLE1_4X" | "NELEM_TUPLE1_BYTE"
  | "NELEM_TUPLE1_WORD" | "NELEM_TUPLE1_SCALAR"
  | "NELEM_EIGHTHMEM" | "NELEM_ONE" | "NELEM_QUARTER"
  | "AVX512_ROUND" | "SAE" | "EVEXR4_ONE" | "OVERRIDE_SEG0" | "OVERRIDE_SEG1"
  | "ESIZE_4_BITS" | "ESIZE_8_BITS" | "ESIZE_16_BITS" | "ESIZE_32_BITS"
  | "ESIZE_64_BITS" | "ESIZE_128_BITS" => .noop
  | _ => .unknown

/-- True iff `nm` is a ModRM nonterminal dispatched to `evalModrmTail`. -/
@[expose] public def isModrmNt (nm : String) : Bool :=
  match classifyNt nm with
  | .modrm => true
  | _ => false

/-- True iff `nm` is a zero-byte pattern nonterminal in `classifyPatternNt`. -/
@[expose] public def isZeroWidthNt (nm : String) : Bool :=
  match classifyNt nm with
  | .df64 | .force64 | .one | .noop => true
  | _ => false

/-- True iff `nm` is a variable-byte pattern nonterminal in `classifyPatternNt`. -/
@[expose] public def isVarLenNt (nm : String) : Bool :=
  match classifyNt nm with
  | .modrm | .readImm .. => true
  | _ => false

/-- Fields that `evalPatternNt bytes off env nm` may write in `FieldEnv`. -/
@[expose] public def evalNtModifies (nm : String) : List String :=
  match classifyNt nm with
  | .modrm => ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"]
  | .readImm vf wf _ => [vf, wf]
  | .df64 => ["DF64", "EOSZ"]
  | .force64 => ["EOSZ"]
  | .one => ["UIMM0"]
  | .noop | .unknown => []

@[expose] public def assocLookup? {α : Type} : List (String × α) → String → Option α
  | [], _ => none
  | (k', v) :: rest, k => if k == k' then some v else assocLookup? rest k

@[expose] public def assocErase {α : Type} (k : String) :
    List (String × α) → List (String × α)
  | [] => []
  | (k', v) :: rest => if k == k' then assocErase k rest else (k', v) :: assocErase k rest

@[expose] public def assocInsert {α : Type} (k : String) (v : α)
    (xs : List (String × α)) : List (String × α) :=
  (k, v) :: assocErase k xs

@[expose] public def envNeqHas (xs : List (String × Nat)) (k : String) (v : Nat) : Bool :=
  xs.any fun p => p.1 == k && p.2 == v

/-- Refine wildcard/consistent bits in `bs` starting at bit index `start`. -/
@[expose] public def setBitsAt :
    List (Option Bool) → Nat → List Bool → Option (List (Option Bool))
  | bs, _, [] => some bs
  | [], _, _ :: _ => none
  | ob :: rest, 0, v :: vs =>
    match ob with
    | some b =>
      if b == v then
        match setBitsAt rest 0 vs with
        | some tl => some (some v :: tl)
        | none => none
      else none
    | none =>
      match setBitsAt rest 0 vs with
      | some tl => some (some v :: tl)
      | none => none
  | ob :: rest, k + 1, v :: vs =>
    match setBitsAt rest k (v :: vs) with
    | some tl => some (ob :: tl)
    | none => none

/-- Check whether `merged` forces every bit in `vs` starting at bit index `start`. -/
@[expose] public def bitsMatchExact (merged : List (Option Bool)) (start : Nat) :
    List Bool → Bool
  | [] => true
  | v :: vs =>
    match merged[start]? with
    | some (some b) => (b == v) && bitsMatchExact merged (start + 1) vs
    | _ => false

/-- Abstract bit-stream and field-guard signature extracted from a `LoweredForm`. -/
public structure FormSig where
  space : XedSpace
  mapNo : Nat
  unsat : Bool := false
  bits : List (Option Bool) := []
  notBits : List (Nat × List Bool) := []
  envEq : List (String × Nat) := []
  envNeq : List (String × Nat) := []
  preModrmLen? : Option Nat := none
  modCap? : Option (Nat × Nat) := none
  rmCap? : Option (Nat × Nat) := none
  easzClean : Bool := false
  postModrmBits : List (Option Bool) := []
  deriving DecidableEq, Repr, Inhabited

/-- Accumulator state for symbolic abstract execution of `LoweredForm.pattern`. -/
public structure SigAcc where
  unsat : Bool := false
  stoppedBits : Bool := false
  bits : List (Option Bool) := []
  notBits : List (Nat × List Bool) := []
  envEq : List (String × Nat) := []
  envNeq : List (String × Nat) := []
  dirty : List String := []
  caps : List (String × Nat × Nat) := []
  inPostModrm : Bool := false
  preModrmLen? : Option Nat := none
  modCap? : Option (Nat × Nat) := none
  rmCap? : Option (Nat × Nat) := none
  easzClean : Bool := false
  postModrmBits : List (Option Bool) := []
  deriving DecidableEq, Repr, Inhabited

/-- Incorporate a single guard `(fld, op, gv)` into `acc`. -/
@[expose] public def applyGuardToAcc (acc : SigAcc) (fld : String) (op : GuardOp)
    (gv : GuardVal) : SigAcc :=
  if acc.unsat || isDecSkipField fld then acc
  else
    match guardValNum? gv with
    | none => acc
    | some v =>
      match assocLookup? acc.caps fld with
      | some (start, w) =>
        if v < 2 ^ w then
          match op with
          | .eq =>
            match setBitsAt acc.bits start (natToBools w v) with
            | some bits' => { acc with bits := bits' }
            | none => { acc with unsat := true }
          | .neq => { acc with notBits := (start, natToBools w v) :: acc.notBits }
        else
          match op with
          | .eq => { acc with unsat := true }
          | .neq => acc
      | none =>
        if acc.dirty.contains fld then acc
        else
          match op with
          | .eq =>
            let conflict :=
              match assocLookup? acc.envEq fld with
              | some v' => v' != v
              | none => false
            if conflict || envNeqHas acc.envNeq fld v then { acc with unsat := true }
            else { acc with envEq := assocInsert fld v acc.envEq }
          | .neq =>
            let conflict :=
              match assocLookup? acc.envEq fld with
              | some v' => v' == v
              | none => false
            if conflict then { acc with unsat := true }
            else { acc with envNeq := (fld, v) :: acc.envNeq }

/-- Step symbolic signature accumulator `acc` across one `PatTok`. -/
@[expose] public def stepSigTok (acc : SigAcc) (tok : PatTok) : SigAcc :=
  if acc.unsat then acc
  else
    match tok with
    | .bits bs =>
      let optBs := bs.map bitValToOptBool
      if !acc.stoppedBits then
        { acc with bits := acc.bits ++ optBs }
      else if acc.inPostModrm then
        { acc with postModrmBits := acc.postModrmBits ++ optBs }
      else acc
    | .capture fld bs =>
      let dirty1 := if fld == "MOD" then "MOD3" :: fld :: acc.dirty else fld :: acc.dirty
      let baseCaps := if fld == "MOD" then assocErase "MOD3" acc.caps else acc.caps
      if !acc.stoppedBits then
        let start := acc.bits.length
        { acc with
          bits := acc.bits ++ bs.map bitValToOptBool
          dirty := dirty1
          caps := assocInsert fld (start, bs.length) baseCaps }
      else
        { acc with
          inPostModrm := false
          dirty := dirty1
          caps := assocErase fld baseCaps }
    | .captureEq fld bs op gv =>
      let dirty1 := fld :: acc.dirty
      let acc1 :=
        if !acc.stoppedBits then
          let start := acc.bits.length
          { acc with
            bits := acc.bits ++ bs.map bitValToOptBool
            dirty := dirty1
            caps := assocInsert fld (start, bs.length) acc.caps }
        else
          { acc with
            inPostModrm := false
            dirty := dirty1
            caps := assocErase fld acc.caps }
      applyGuardToAcc acc1 fld op gv
    | .guard fld op gv =>
      applyGuardToAcc acc fld op gv
    | .ntCall nm _ =>
      if !acc.stoppedBits && acc.bits.length % 8 != 0 then
        { acc with unsat := true }
      else if !isZeroWidthNt nm && !isVarLenNt nm then
        { acc with unsat := true }
      else
        let mods := evalNtModifies nm
        let dirty1 := mods ++ acc.dirty
        let caps1 := mods.foldl (fun cs m => assocErase m cs) acc.caps
        if isZeroWidthNt nm then
          { acc with dirty := dirty1, caps := caps1 }
        else if isModrmNt nm && !acc.stoppedBits then
          let modC := assocLookup? acc.caps "MOD"
          let rmC := assocLookup? acc.caps "RM"
          if !acc.dirty.contains "EASZ" && modC.isSome && rmC.isSome then
            { acc with
              stoppedBits := true
              inPostModrm := true
              preModrmLen? := some (acc.bits.length / 8)
              modCap? := modC
              rmCap? := rmC
              easzClean := true
              postModrmBits := []
              dirty := dirty1
              caps := caps1 }
          else
            { acc with
              stoppedBits := true, inPostModrm := false, dirty := dirty1, caps := caps1 }
        else
          { acc with
            stoppedBits := true, inPostModrm := false, dirty := dirty1, caps := caps1 }
    | .range .. | .macro .. | .otherwise | .reset | .encDelete =>
      { acc with unsat := true }

/-- Extract a sound abstract `FormSig` directly from `f.space`, `f.mapNo`, and `f.pattern`. -/
@[expose] public def extractFormSig (f : LoweredForm) : FormSig :=
  let acc := f.pattern.foldl stepSigTok {}
  let unsatTail := !acc.stoppedBits && acc.bits.length % 8 != 0
  let unsatNot := acc.notBits.any fun nb => bitsMatchExact acc.bits nb.1 nb.2
  { space := f.space
  , mapNo := f.mapNo
  , unsat := acc.unsat || unsatTail || unsatNot
  , bits := acc.bits
  , notBits := acc.notBits
  , envEq := acc.envEq
  , envNeq := acc.envNeq
  , preModrmLen? := acc.preModrmLen?
  , modCap? := acc.modCap?
  , rmCap? := acc.rmCap?
  , easzClean := acc.easzClean
  , postModrmBits := acc.postModrmBits }

@[expose] public def envCompat (eq1 neq1 eq2 neq2 : List (String × Nat)) : Bool :=
  eq1.all (fun p =>
    (match assocLookup? eq2 p.1 with | some v => v == p.2 | none => true) &&
    !envNeqHas neq2 p.1 p.2) &&
  eq2.all (fun p => !envNeqHas neq1 p.1 p.2)

@[expose] public def mergeOptBits? :
    List (Option Bool) → List (Option Bool) → Option (List (Option Bool))
  | [], bs => some bs
  | as, [] => some as
  | a :: as, b :: bs =>
    let head? : Option (Option Bool) :=
      match a, b with
      | some x, some y => if x == y then some (some x) else none
      | some x, none => some (some x)
      | none, some y => some (some y)
      | none, none => some none
    match head?, mergeOptBits? as bs with
    | some h, some tl => some (h :: tl)
    | _, _ => none

@[expose] public def optBitsCompat : List (Option Bool) → List (Option Bool) → Bool
  | [], _ => true
  | _, [] => true
  | a :: as, b :: bs =>
    (match a, b with
     | some x, some y => x == y
     | _, _ => true) && optBitsCompat as bs

/-- Decidable compatibility test for two abstract `FormSig`s (soundness: `false` ⇒ disjoint). -/
@[expose] public def sigsOverlap (s₁ s₂ : FormSig) : Bool :=
  if s₁.unsat || s₂.unsat then false
  else if s₁.space != s₂.space || s₁.mapNo != s₂.mapNo then false
  else if !envCompat s₁.envEq s₁.envNeq s₂.envEq s₂.envNeq then false
  else
    match mergeOptBits? s₁.bits s₂.bits with
    | none => false
    | some merged =>
      if !(s₁.notBits ++ s₂.notBits).all (fun nb => !bitsMatchExact merged nb.1 nb.2) then
        false
      else
        match s₁.preModrmLen?, s₂.preModrmLen?, s₁.modCap?, s₂.modCap?,
              s₁.rmCap?, s₂.rmCap?, s₁.easzClean, s₂.easzClean with
        | some k1, some k2, some m1, some m2, some r1, some r2, true, true =>
          if k1 == k2 && m1 == m2 && r1 == r2 then
            optBitsCompat s₁.postModrmBits s₂.postModrmBits
          else true
        | _, _, _, _, _, _, _, _ => true

public structure FormEntry where
  form : LoweredForm
  sig : FormSig
  deriving DecidableEq, Repr, Inhabited

@[expose] public def checkPairwise : List FormEntry → Bool
  | [] => true
  | e :: rest =>
    rest.all (fun e' => !sigsOverlap e.sig e'.sig || e.form == e'.form) &&
    checkPairwise rest

@[expose] public def checkCross (xs ys : List FormEntry) : Bool :=
  xs.all fun x => ys.all fun y => !sigsOverlap x.sig y.sig || x.form == y.form

@[expose] public def splitAtBitAux (d : Nat)
    (w b0 b1 : List FormEntry) :
    List FormEntry → List FormEntry × List FormEntry × List FormEntry
  | [] => (w, b0, b1)
  | e :: rest =>
    match e.sig.bits[d]? with
    | some (some false) => splitAtBitAux d w (e :: b0) b1 rest
    | some (some true) => splitAtBitAux d w b0 (e :: b1) rest
    | _ => splitAtBitAux d (e :: w) b0 b1 rest

@[expose] public def checkBitTrieDisjoint (d : Nat) : Nat → List FormEntry → Bool
  | 0, es => checkPairwise es
  | fuel + 1, es =>
    if es.length ≤ 16 then checkPairwise es
    else
      let (wild, b0, b1) := splitAtBitAux d [] [] [] es
      if b0.isEmpty && b1.isEmpty then
        checkBitTrieDisjoint (d + 1) fuel es
      else
        checkBitTrieDisjoint (d + 1) fuel wild &&
        checkCross wild b0 &&
        checkCross wild b1 &&
        checkBitTrieDisjoint (d + 1) fuel b0 &&
        checkBitTrieDisjoint (d + 1) fuel b1

@[expose] public def insertMapBucket (mp : Nat) (e : FormEntry) :
    List (Nat × List FormEntry) → List (Nat × List FormEntry)
  | [] => [(mp, [e])]
  | (k, es) :: rest =>
    if k == mp then (k, e :: es) :: rest
    else (k, es) :: insertMapBucket mp e rest

@[expose] public def groupByMapAux :
    List (Nat × List FormEntry) → List FormEntry → List (Nat × List FormEntry)
  | acc, [] => acc
  | acc, e :: rest => groupByMapAux (insertMapBucket e.sig.mapNo e acc) rest

@[expose] public def splitBySpaceAux
    (leg vex evex xop : List FormEntry) :
    List FormEntry →
    List FormEntry × List FormEntry × List FormEntry × List FormEntry
  | [] => (leg, vex, evex, xop)
  | e :: rest =>
    if e.sig.unsat then splitBySpaceAux leg vex evex xop rest
    else
      match e.sig.space with
      | .legacy => splitBySpaceAux (e :: leg) vex evex xop rest
      | .vex => splitBySpaceAux leg (e :: vex) evex xop rest
      | .evex => splitBySpaceAux leg vex (e :: evex) xop rest
      | .xop => splitBySpaceAux leg vex evex (e :: xop) rest

@[expose] public def mkFormEntriesAux (acc : List FormEntry) :
    List LoweredForm → List FormEntry
  | [] => acc
  | f :: rest => mkFormEntriesAux ({ form := f, sig := extractFormSig f } :: acc) rest

/-- Decidable pairwise disjointness checker for any `List LoweredForm` (`<= std3`). -/
@[expose] public def checkFormsDisjoint (fs : List LoweredForm) : Bool :=
  let entries := mkFormEntriesAux [] fs
  let (leg, vex, evex, xop) := splitBySpaceAux [] [] [] [] entries
  let checkSpace (es : List FormEntry) : Bool :=
    (groupByMapAux [] es).all fun (_, bucket) => checkBitTrieDisjoint 0 24 bucket
  checkSpace leg && checkSpace vex && checkSpace evex && checkSpace xop

public theorem natToBools_length (w v : Nat) : (natToBools w v).length = w := by
  induction w generalizing v with
  | zero => rfl
  | succ k ih => simp [natToBools, ih]

public theorem assocLookup?_mem {α : Type} :
    ∀ {xs : List (String × α)} {k : String} {v : α},
      assocLookup? xs k = some v → (k, v) ∈ xs
  | [], _, _, h => by cases h
  | (k', v') :: rest, k, v, h => by
    unfold assocLookup? at h
    cases hk : (k == k')
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (assocLookup?_mem h)
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      have heq := beq_iff_eq.mp hk
      subst heq h
      exact List.mem_cons_self

public theorem assocLookup?_erase_eq {α : Type} (k : String) (xs : List (String × α)) :
    assocLookup? (assocErase k xs) k = none := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    unfold assocErase
    cases h : (k == p.1)
    · simp [assocLookup?, h, ih]
    · exact ih

public theorem assocLookup?_erase_ne {α : Type} {k₁ k₂ : String} (hne : k₁ ≠ k₂)
    (xs : List (String × α)) :
    assocLookup? (assocErase k₁ xs) k₂ = assocLookup? xs k₂ := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    unfold assocErase
    cases h1 : (k₁ == p.1)
    · simp only [Bool.false_eq_true, ↓reduceIte, assocLookup?]
      cases h2 : (k₂ == p.1) <;> simp [ih]
    · have hk : p.1 = k₁ := (beq_iff_eq.mp h1).symm
      rw [← hk] at hne
      simp [assocLookup?, beq_eq_false_iff_ne.mpr hne.symm, ih]

public theorem assocLookup?_insert_eq {α : Type} (k : String) (v : α)
    (xs : List (String × α)) :
    assocLookup? (assocInsert k v xs) k = some v := by
  simp [assocInsert, assocLookup?]

public theorem assocLookup?_insert_ne {α : Type} {k₁ k₂ : String} (hne : k₁ ≠ k₂)
    (v : α) (xs : List (String × α)) :
    assocLookup? (assocInsert k₁ v xs) k₂ = assocLookup? xs k₂ := by
  have h : (k₂ == k₁) = false := beq_eq_false_iff_ne.mpr hne.symm
  simp only [assocInsert, assocLookup?, h, Bool.false_eq_true, ↓reduceIte,
    assocLookup?_erase_ne hne]

public theorem assocErase_mem_subset {α : Type} {k : String} {p : String × α}
    {xs : List (String × α)} (hp : p ∈ assocErase k xs) : p ∈ xs := by
  induction xs with
  | nil => cases hp
  | cons x rest ih =>
    unfold assocErase at hp
    split at hp
    · exact List.mem_cons_of_mem _ (ih hp)
    · rcases List.mem_cons.mp hp with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hrest)

public theorem foldl_assocErase_mem {α : Type} (mods : List String)
    (cs : List (String × α)) {k : String} (hk : k ∈ mods) :
    assocLookup? (mods.foldl (fun acc m => assocErase m acc) cs) k = none := by
  induction mods generalizing cs with
  | nil => cases hk
  | cons m rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hk with rfl | hrest
    · have hnone : ∀ (ms : List String) (acc : List (String × α)),
          assocLookup? acc k = none →
          assocLookup? (ms.foldl (fun a x => assocErase x a) acc) k = none := by
        intro ms
        induction ms with
        | nil => intro acc h; exact h
        | cons x rs ih' =>
          intro acc h
          simp only [List.foldl_cons]
          apply ih'
          by_cases he : x = k
          · subst he; exact assocLookup?_erase_eq x acc
          · rw [assocLookup?_erase_ne he]; exact h
      exact hnone rest _ (assocLookup?_erase_eq k cs)
    · exact ih _ hrest

public theorem foldl_assocErase_not_mem {α : Type} (mods : List String)
    (cs : List (String × α)) {k : String} (hk : k ∉ mods) :
    assocLookup? (mods.foldl (fun acc m => assocErase m acc) cs) k = assocLookup? cs k := by
  induction mods generalizing cs with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.foldl_cons, List.mem_cons, not_or] at hk ⊢
    rw [ih _ hk.2, assocLookup?_erase_ne (Ne.symm hk.1)]

public theorem splitAtBitAux_sound (d : Nat) :
    ∀ (w b0 b1 es : List FormEntry),
      (∀ x ∈ b0, x.sig.bits[d]? = some (some false)) →
      (∀ x ∈ b1, x.sig.bits[d]? = some (some true)) →
      let res := splitAtBitAux d w b0 b1 es
      (∀ x ∈ w ++ b0 ++ b1 ++ es, x ∈ res.1 ∨ x ∈ res.2.1 ∨ x ∈ res.2.2) ∧
      (∀ x ∈ res.2.1, x.sig.bits[d]? = some (some false)) ∧
      (∀ x ∈ res.2.2, x.sig.bits[d]? = some (some true))
  | w, b0, b1, [], hb0, hb1 => by
    refine ⟨?_, hb0, hb1⟩
    intro x hx
    simp only [List.append_nil, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  | w, b0, b1, e :: rest, hb0, hb1 => by
    unfold splitAtBitAux
    cases hbit : e.sig.bits[d]? with
    | none =>
      have ih := splitAtBitAux_sound d (e :: w) b0 b1 rest hb0 hb1
      refine ⟨?_, ih.2.1, ih.2.2⟩
      intro x hx
      apply ih.1
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with ((hx | hx) | hx) | (rfl | hx)
      · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
      · exact Or.inl (Or.inl (Or.inr hx))
      · exact Or.inl (Or.inr hx)
      · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
      · exact Or.inr hx
    | some ob =>
      cases ob with
      | none =>
        have ih := splitAtBitAux_sound d (e :: w) b0 b1 rest hb0 hb1
        refine ⟨?_, ih.2.1, ih.2.2⟩
        intro x hx
        apply ih.1
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with ((hx | hx) | hx) | (rfl | hx)
        · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
        · exact Or.inl (Or.inl (Or.inr hx))
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
        · exact Or.inr hx
      | some b =>
        cases b with
        | false =>
          have hb0' : ∀ x ∈ e :: b0, x.sig.bits[d]? = some (some false) := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hrest
            · exact hbit
            · exact hb0 x hrest
          have ih := splitAtBitAux_sound d w (e :: b0) b1 rest hb0' hb1
          refine ⟨?_, ih.2.1, ih.2.2⟩
          intro x hx
          apply ih.1
          simp only [List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with ((hx | hx) | hx) | (rfl | hx)
          · exact Or.inl (Or.inl (Or.inl hx))
          · exact Or.inl (Or.inl (Or.inr (Or.inr hx)))
          · exact Or.inl (Or.inr hx)
          · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
          · exact Or.inr hx
        | true =>
          have hb1' : ∀ x ∈ e :: b1, x.sig.bits[d]? = some (some true) := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hrest
            · exact hbit
            · exact hb1 x hrest
          have ih := splitAtBitAux_sound d w b0 (e :: b1) rest hb0 hb1'
          refine ⟨?_, ih.2.1, ih.2.2⟩
          intro x hx
          apply ih.1
          simp only [List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with ((hx | hx) | hx) | (rfl | hx)
          · exact Or.inl (Or.inl (Or.inl hx))
          · exact Or.inl (Or.inl (Or.inr hx))
          · exact Or.inl (Or.inr (Or.inr hx))
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr hx

public def bucketOf (mp : Nat) : List (Nat × List FormEntry) → List FormEntry
  | [] => []
  | (k, es) :: rest => if k == mp then es else bucketOf mp rest

public theorem bucketOf_mem (mp : Nat) :
    ∀ (acc : List (Nat × List FormEntry)) (x : FormEntry),
      x ∈ bucketOf mp acc → (mp, bucketOf mp acc) ∈ acc
  | [], _, hx => by cases hx
  | (k, es) :: rest, x, hx => by
    unfold bucketOf at hx ⊢
    by_cases hkm : k = mp
    · subst hkm
      simp only [beq_self_eq_true, ↓reduceIte] at hx ⊢
      exact List.mem_cons_self
    · have hbf : (k == mp) = false := beq_eq_false_iff_ne.mpr hkm
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      exact List.mem_cons_of_mem _ (bucketOf_mem mp rest x hx)

public theorem bucketOf_insertMapBucket (k mp : Nat) (e : FormEntry) :
    ∀ acc : List (Nat × List FormEntry),
      bucketOf k (insertMapBucket mp e acc) =
        if k == mp then e :: bucketOf k acc else bucketOf k acc
  | [] => by
    unfold insertMapBucket
    by_cases hkm : k = mp
    · subst hkm; simp [bucketOf]
    · have hbf : (k == mp) = false := beq_eq_false_iff_ne.mpr hkm
      have hbf2 : (mp == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hkm)
      simp [bucketOf, hbf, hbf2]
  | (k0, es0) :: rest => by
    unfold insertMapBucket
    by_cases h0 : k0 = mp
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, bucketOf]
      by_cases hk : k = k0
      · subst hk; simp
      · have hbf : (k == k0) = false := beq_eq_false_iff_ne.mpr hk
        have hbf2 : (k0 == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hk)
        simp [hbf, hbf2]
    · have hbf0 : (k0 == mp) = false := beq_eq_false_iff_ne.mpr h0
      simp only [hbf0, Bool.false_eq_true, ↓reduceIte, bucketOf]
      by_cases hk0 : k0 = k
      · subst hk0
        have hkm : (k0 == mp) = false := hbf0
        simp [hkm]
      · have hbfk : (k0 == k) = false := beq_eq_false_iff_ne.mpr hk0
        simp only [hbfk, Bool.false_eq_true, ↓reduceIte]
        exact bucketOf_insertMapBucket k mp e rest

public theorem groupByMapAux_bucketOf :
    ∀ (acc : List (Nat × List FormEntry)) (es : List FormEntry) (x : FormEntry),
      (x ∈ bucketOf x.sig.mapNo acc ∨ x ∈ es) →
      x ∈ bucketOf x.sig.mapNo (groupByMapAux acc es)
  | acc, [], x, hx => by
    rcases hx with hx | hx
    · exact hx
    · cases hx
  | acc, e :: rest, x, hx => by
    unfold groupByMapAux
    apply groupByMapAux_bucketOf
    rw [bucketOf_insertMapBucket]
    rcases hx with hx | hmem
    · left; split <;> simp [hx]
    · rcases List.mem_cons.mp hmem with rfl | hrest
      · left; simp
      · right; exact hrest

public theorem splitBySpaceAux_sound :
    ∀ (leg vex evex xop es : List FormEntry),
      let res := splitBySpaceAux leg vex evex xop es
      (∀ e ∈ leg, e ∈ res.1) ∧
      (∀ e ∈ vex, e ∈ res.2.1) ∧
      (∀ e ∈ evex, e ∈ res.2.2.1) ∧
      (∀ e ∈ xop, e ∈ res.2.2.2) ∧
      (∀ e ∈ es, e.sig.unsat = false →
        match e.sig.space with
        | .legacy => e ∈ res.1
        | .vex => e ∈ res.2.1
        | .evex => e ∈ res.2.2.1
        | .xop => e ∈ res.2.2.2)
  | leg, vex, evex, xop, [] =>
    ⟨(fun _ h => h), (fun _ h => h), (fun _ h => h), (fun _ h => h),
     (fun _ h => absurd h (by simp))⟩
  | leg, vex, evex, xop, e :: rest => by
    unfold splitBySpaceAux
    by_cases hu : e.sig.unsat = true
    · simp only [hu, ↓reduceIte]
      have ih := splitBySpaceAux_sound leg vex evex xop rest
      refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ?_⟩
      intro x hx hsat
      rcases List.mem_cons.mp hx with rfl | hrest
      · rw [hu] at hsat; cases hsat
      · exact ih.2.2.2.2 x hrest hsat
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      cases hsp : e.sig.space
      · have ih := splitBySpaceAux_sound (e :: leg) vex evex xop rest
        refine ⟨(fun x hx => ih.1 x (List.mem_cons_of_mem _ hx)), ih.2.1, ih.2.2.1,
          ih.2.2.2.1, ?_⟩
        intro x hx hsat
        rcases List.mem_cons.mp hx with rfl | hrest
        · simp [hsp]; exact ih.1 x List.mem_cons_self
        · exact ih.2.2.2.2 x hrest hsat
      · have ih := splitBySpaceAux_sound leg (e :: vex) evex xop rest
        refine ⟨ih.1, (fun x hx => ih.2.1 x (List.mem_cons_of_mem _ hx)), ih.2.2.1,
          ih.2.2.2.1, ?_⟩
        intro x hx hsat
        rcases List.mem_cons.mp hx with rfl | hrest
        · simp [hsp]; exact ih.2.1 x List.mem_cons_self
        · exact ih.2.2.2.2 x hrest hsat
      · have ih := splitBySpaceAux_sound leg vex (e :: evex) xop rest
        refine ⟨ih.1, ih.2.1, (fun x hx => ih.2.2.1 x (List.mem_cons_of_mem _ hx)),
          ih.2.2.2.1, ?_⟩
        intro x hx hsat
        rcases List.mem_cons.mp hx with rfl | hrest
        · simp [hsp]; exact ih.2.2.1 x List.mem_cons_self
        · exact ih.2.2.2.2 x hrest hsat
      · have ih := splitBySpaceAux_sound leg vex evex (e :: xop) rest
        refine ⟨ih.1, ih.2.1, ih.2.2.1,
          (fun x hx => ih.2.2.2.1 x (List.mem_cons_of_mem _ hx)), ?_⟩
        intro x hx hsat
        rcases List.mem_cons.mp hx with rfl | hrest
        · simp [hsp]; exact ih.2.2.2.1 x List.mem_cons_self
        · exact ih.2.2.2.2 x hrest hsat

public theorem mkFormEntriesAux_sound :
    ∀ (acc : List FormEntry) (fs : List LoweredForm),
      (∀ e ∈ acc, e ∈ mkFormEntriesAux acc fs) ∧
      (∀ f ∈ fs, { form := f, sig := extractFormSig f } ∈ mkFormEntriesAux acc fs)
  | acc, [] => ⟨(fun _ h => h), (fun _ h => absurd h (by simp))⟩
  | acc, f :: rest => by
    unfold mkFormEntriesAux
    have ih := mkFormEntriesAux_sound ({ form := f, sig := extractFormSig f } :: acc) rest
    refine ⟨(fun e he => ih.1 e (List.mem_cons_of_mem _ he)), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ih.1 _ List.mem_cons_self
    · exact ih.2 x hrest

end LeanQbe.T.Examples.Xed.Db.Semantics
