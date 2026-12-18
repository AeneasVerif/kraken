import P384AArch64.FieldAddSub
import P384AArch64.FieldMulMont
import P384AArch64.FieldSqrMont
import P384AArch64.OrdMulMont
import P384AArch64.OrdSqrMont
import P384AArch64.SelectW5
import P384AArch64.SelectW6
import P384AArch64.PointDouble
import P384AArch64.PointAddAffine
import P384AArch64.PointAdd

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536

open Std.ExtHashMap
open Kraken (Layout WellFormedLayout Labels label!)
open Kraken.AArch64
open Kraken.AArch64.Stack
open Kraken.AArch64.AAPCS64
open P384AArch64.Asm (fullProg)
open P384.OrdSpec
open P384.SelectW5 (select1 JacTableAt)
open P384.SelectW6 (AffTableAt)
open P384.FieldAddSub (slice_getElem?)
open P384.PointCommon

namespace P384.Linked

/-! ### 1. Exact decomposition of `fullProg` into `.rodata` + all 20 function slices -/

private def concatProg : Program :=
  Asm.rodataProg ++
  Asm.ecp_nistz384_mul_mont ++
  Asm.ecp_nistz384_sqr_mont ++
  Asm.ecp_nistz384_div_by_2 ++
  Asm.ecp_nistz384_mul_by_2 ++
  Asm.ecp_nistz384_mul_by_3 ++
  Asm.ecp_nistz384_sub ++
  Asm.ecp_nistz384_neg ++
  Asm.__ecp_nistz384_mul_mont ++
  Asm.__ecp_nistz384_sqr_mont ++
  Asm.__ecp_nistz384_add_to ++
  Asm.__ecp_nistz384_sub_from ++
  Asm.__ecp_nistz384_sub_morf ++
  Asm.__ecp_nistz384_div_by_2 ++
  Asm.ecp_nistz384_point_double ++
  Asm.ecp_nistz384_point_add ++
  Asm.ecp_nistz384_point_add_affine ++
  Asm.ecp_nistz384_ord_mul_mont ++
  Asm.ecp_nistz384_ord_sqr_mont ++
  Asm.ecp_nistz384_select_w5 ++
  Asm.ecp_nistz384_select_w6

private theorem fullProg_eq_concat : fullProg = concatProg := rfl

private theorem slice_append_left {p a b : Program} {k : Nat}
    (h : (p.drop k).take (a ++ b).length = a ++ b) :
    (p.drop k).take a.length = a := by
  have h1 := congrArg (List.take a.length) h
  rw [List.take_take, List.length_append, Nat.min_eq_left (Nat.le_add_right _ _),
      List.take_left] at h1
  exact h1

private theorem slice_append_right {p a b : Program} {k : Nat}
    (h : (p.drop k).take (a ++ b).length = a ++ b) :
    (p.drop (k + a.length)).take b.length = b := by
  have h1 := congrArg (List.drop a.length) h
  rw [List.drop_take, List.length_append, Nat.add_sub_cancel_left,
      List.drop_left, List.drop_drop] at h1
  exact h1

private theorem slice_split {p sub : Program} {k : Nat}
    (h : (p.drop k).take sub.length = sub) :
    (p.take k ++ sub) ++ p.drop (k + sub.length) = p := by
  have h1 : sub ++ p.drop (k + sub.length) = p.drop k := by
    rw [← List.drop_drop]
    exact congrArg (· ++ _) h.symm |>.trans (List.take_append_drop sub.length (p.drop k))
  rw [List.append_assoc, h1, List.take_append_drop]

private abbrev HasSlice (sub : Program) : Prop :=
  ∃ k, (fullProg.drop k).take sub.length = sub

private structure FullSlices : Prop where
  hk_rodata   : HasSlice Asm.rodataProg
  hk_mul      : HasSlice Asm.ecp_nistz384_mul_mont
  hk_sqr      : HasSlice Asm.ecp_nistz384_sqr_mont
  hk_div2     : HasSlice Asm.ecp_nistz384_div_by_2
  hk_mul2     : HasSlice Asm.ecp_nistz384_mul_by_2
  hk_mul3     : HasSlice Asm.ecp_nistz384_mul_by_3
  hk_sub      : HasSlice Asm.ecp_nistz384_sub
  hk_neg      : HasSlice Asm.ecp_nistz384_neg
  hk_imul     : HasSlice Asm.__ecp_nistz384_mul_mont
  hk_isqr     : HasSlice Asm.__ecp_nistz384_sqr_mont
  hk_iadd     : HasSlice Asm.__ecp_nistz384_add_to
  hk_isf      : HasSlice Asm.__ecp_nistz384_sub_from
  hk_ism      : HasSlice Asm.__ecp_nistz384_sub_morf
  hk_idiv2    : HasSlice Asm.__ecp_nistz384_div_by_2
  hk_dbl      : HasSlice Asm.ecp_nistz384_point_double
  hk_padd     : HasSlice Asm.ecp_nistz384_point_add
  hk_paff     : HasSlice Asm.ecp_nistz384_point_add_affine
  hk_ord_mul  : HasSlice Asm.ecp_nistz384_ord_mul_mont
  hk_ord_sqr  : HasSlice Asm.ecp_nistz384_ord_sqr_mont
  hk_w5       : HasSlice Asm.ecp_nistz384_select_w5
  hk_w6       : HasSlice Asm.ecp_nistz384_select_w6

private theorem fullSlices : FullSlices := by
  have h : (fullProg.drop 0).take concatProg.length = concatProg := by
    rw [fullProg_eq_concat, List.drop_zero, List.take_length]
  dsimp only [concatProg] at h
  have hk_w6      := slice_append_right h; have h := slice_append_left h
  have hk_w5      := slice_append_right h; have h := slice_append_left h
  have hk_ord_sqr := slice_append_right h; have h := slice_append_left h
  have hk_ord_mul := slice_append_right h; have h := slice_append_left h
  have hk_paff    := slice_append_right h; have h := slice_append_left h
  have hk_padd    := slice_append_right h; have h := slice_append_left h
  have hk_dbl     := slice_append_right h; have h := slice_append_left h
  have hk_idiv2   := slice_append_right h; have h := slice_append_left h
  have hk_ism     := slice_append_right h; have h := slice_append_left h
  have hk_isf     := slice_append_right h; have h := slice_append_left h
  have hk_iadd    := slice_append_right h; have h := slice_append_left h
  have hk_isqr    := slice_append_right h; have h := slice_append_left h
  have hk_imul    := slice_append_right h; have h := slice_append_left h
  have hk_neg     := slice_append_right h; have h := slice_append_left h
  have hk_sub     := slice_append_right h; have h := slice_append_left h
  have hk_mul3    := slice_append_right h; have h := slice_append_left h
  have hk_mul2    := slice_append_right h; have h := slice_append_left h
  have hk_div2    := slice_append_right h; have h := slice_append_left h
  have hk_sqr     := slice_append_right h; have h := slice_append_left h
  have hk_mul     := slice_append_right h; have h := slice_append_left h
  exact ⟨⟨_, h⟩, ⟨_, hk_mul⟩, ⟨_, hk_sqr⟩, ⟨_, hk_div2⟩, ⟨_, hk_mul2⟩, ⟨_, hk_mul3⟩,
    ⟨_, hk_sub⟩, ⟨_, hk_neg⟩, ⟨_, hk_imul⟩, ⟨_, hk_isqr⟩, ⟨_, hk_iadd⟩, ⟨_, hk_isf⟩,
    ⟨_, hk_ism⟩, ⟨_, hk_idiv2⟩, ⟨_, hk_dbl⟩, ⟨_, hk_padd⟩, ⟨_, hk_paff⟩,
    ⟨_, hk_ord_mul⟩, ⟨_, hk_ord_sqr⟩, ⟨_, hk_w5⟩, ⟨_, hk_w6⟩⟩

private theorem mem_labels_of_slice {p sub : Program} {k : Nat} {entry : Label}
    (hdrop : (p.drop k).take sub.length = sub)
    (h : entry ∈ Kraken.Program.labels sub) :
    entry ∈ Kraken.Program.labels p := by
  rw [← slice_split hdrop]
  simp only [Kraken.Program.labels, List.filterMap_append, List.mem_append]
  exact Or.inl (Or.inr h)

private theorem mem_labels_of_hasSlice {sub : Program} {entry : Label}
    (hs : HasSlice sub) (hhead : sub[0]? = some (.label entry)) :
    entry ∈ Kraken.Program.labels fullProg := by
  rcases hs with ⟨_, hk⟩
  exact mem_labels_of_slice hk (Kraken.Program.mem_labels_of_getElem? (j := 0) hhead)

private theorem callSpec_of_slice [WellFormedLayout fullProg]
    {sub : Program} {entry : Label} {ra : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {hmem : entry ∈ Kraken.Program.labels fullProg}
    {hsub : entry ∈ Kraken.Program.labels sub}
    (hs : HasSlice sub)
    (hspec : ∀ [WellFormedLayout sub],
      CallSpec sub ra Pre Post (some entry) hsub fullProg.toExecutable.labels) :
    CallSpec fullProg ra Pre Post (some entry) hmem := by
  rcases hs with ⟨_, hk⟩
  exact CallSpec.of_slice hk (fun _ => hspec)

private theorem callSpec_of_slice_sub [WellFormedLayout fullProg]
    {sub : Program} {entry : Label} {ra : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {hmem : entry ∈ Kraken.Program.labels fullProg}
    {hsub : entry ∈ Kraken.Program.labels sub}
    (hs : HasSlice sub)
    (hspec : ∀ [WellFormedLayout sub],
      sub.toExecutable.labels ⊆ fullProg.toExecutable.labels →
      CallSpec sub ra Pre Post (some entry) hsub fullProg.toExecutable.labels) :
    CallSpec fullProg ra Pre Post (some entry) hmem := by
  rcases hs with ⟨_, hk⟩
  exact CallSpec.of_slice hk hspec

/-! ### 2. Proven `.rodata` memory (`fullRodata` & `fullRodata_eq`) -/

private theorem rodata_getElem? {i : Nat} (hi : i < Asm.rodataProg.length) :
    fullProg[i]? = some Asm.rodataProg[i] := by
  have hk := fullSlices.hk_rodata.choose_spec
  -- Note `fullSlices.hk_rodata` has `k = 0` by construction of `concatProg`!
  have h0 : (fullProg.drop 0).take Asm.rodataProg.length = Asm.rodataProg := by
    have h : (fullProg.drop 0).take concatProg.length = concatProg := by
      rw [fullProg_eq_concat, List.drop_zero, List.take_length]
    dsimp only [concatProg] at h
    repeat (first | exact h | (have h := slice_append_left h))
  simpa using slice_getElem? h0 (List.getElem?_eq_getElem hi)

private theorem rodata_word_at {i : Nat} {d : Directive}
    (h : Asm.rodataProg[i]? = some d) : fullProg[i]? = some d := by
  have hi : i < Asm.rodataProg.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
  rw [rodata_getElem? hi]
  simpa [List.getElem?_eq_getElem hi] using h

private def directiveSize : Directive → Option Nat
  | .label _ => some 0
  | .word bytes _ => some bytes
  | _ => none

private def rodataSpanBytes (i : Nat) : Nat → Option Nat
  | 0 => some 0
  | n + 1 =>
    match Asm.rodataProg[i]? with
    | none => none
    | some d =>
      match directiveSize d, rodataSpanBytes (i + 1) n with
      | some s, some rest => some (s + rest)
      | _, _ => none

private theorem addrOf_rodata_add [Layout fullProg] {i n bytes : Nat}
    (h : rodataSpanBytes i n = some bytes) :
    fullProg.toExecutable.addrOf (i + n) = fullProg.toExecutable.addrOf i + .ofNat bytes := by
  induction n generalizing i bytes with
  | zero =>
    simp only [rodataSpanBytes, Option.some.injEq] at h
    subst h
    simp
  | succ n ih =>
    simp only [rodataSpanBytes] at h
    cases hd : Asm.rodataProg[i]? with
    | none => simp [hd] at h
    | some d =>
      simp only [hd] at h
      cases hs : directiveSize d with
      | none => simp [hs] at h
      | some s =>
        simp only [hs] at h
        cases hrest : rodataSpanBytes (i + 1) n with
        | none => simp [hrest] at h
        | some rest =>
          simp only [hrest, Option.some.injEq] at h
          subst h
          have hfull : fullProg[i]? = some d := rodata_word_at hd
          have hstep : fullProg.toExecutable.addrOf (i + 1) = fullProg.toExecutable.addrOf i + .ofNat s := by
            cases d with
            | label l =>
              simp only [directiveSize, Option.some.injEq] at hs; subst hs
              simpa using fullProg.toExecutable.addrOf_succ (c := ⟨.label l, 0⟩)
                (by simp [Kraken.Layout.apply_getElem?, hfull, Kraken.Layout.size])
            | word b e =>
              simp only [directiveSize, Option.some.injEq] at hs; subst hs
              exact fullProg.toExecutable.addrOf_succ (c := ⟨.word b e, b⟩)
                (by simp [Kraken.Layout.apply_getElem?, hfull, Kraken.Layout.size])
            | _ => simp [directiveSize] at hs
          have hadd : Int64.ofNat s + Int64.ofNat rest = Int64.ofNat (s + rest) :=
            Int64.toBitVec_inj.mp (by simp)
          rw [show i + (n + 1) = (i + 1) + n by omega, ih hrest, hstep, Int64.add_assoc, hadd]

private theorem addrOf_rodata_zero [Layout fullProg] {i n : Nat}
    (h : rodataSpanBytes i n = some 0) :
    fullProg.toExecutable.addrOf (i + n) = fullProg.toExecutable.addrOf i := by
  rw [addrOf_rodata_add h]
  exact Int64.add_zero _

private theorem label?_lone_mont [WellFormedLayout fullProg] :
    fullProg.toExecutable.labels.label? ".Lone_mont" = some (fullProg.toExecutable.addrOf 1) :=
  Kraken.label?_of_getElem? (rodata_word_at (i := 1) (d := .label ".Lone_mont") (by decide))

private theorem label?_lordc [WellFormedLayout fullProg] :
    fullProg.toExecutable.labels.label? ".LordC" = some (fullProg.toExecutable.addrOf 8) :=
  Kraken.label?_of_getElem? (rodata_word_at (i := 8) (d := .label ".LordC") (by decide))

private theorem label?_lordk [WellFormedLayout fullProg] :
    fullProg.toExecutable.labels.label? ".LordK" = some (fullProg.toExecutable.addrOf 12) :=
  Kraken.label?_of_getElem? (rodata_word_at (i := 12) (d := .label ".LordK") (by decide))

def wordDirectiveMem (prog : Program) [Layout prog] (i : Nat) : DataMem → Prop :=
  match prog[i]? with
  | some (.word bytes (.int64 v)) =>
    Eq ((Int.toBytes bytes v.toInt).At (prog.toExecutable.addrOf i).toBitVec)
  | _ => fun _ => False

def wordSpanMem (prog : Program) [Layout prog] (start : Nat) : Nat → DataMem → Prop
  | 0 => fun m => m = ∅
  | 1 => wordDirectiveMem prog start
  | n + 2 => wordDirectiveMem prog start ⋆ wordSpanMem prog (start + 1) (n + 1)

/-- The complete `.rodata` memory footprint of `p384-armv8-asm-linux.s`
    (`.Lone_mont` at indices `2..7`, `.LordC` at `9..11`, `.LordK` at `13`). -/
def fullRodata [Layout fullProg] : DataMem → Prop :=
  wordSpanMem fullProg 2 6 ⋆
  wordSpanMem fullProg 9 3 ⋆
  wordSpanMem fullProg 13 1

private theorem wordSpanMem_lone_mont [WellFormedLayout fullProg] :
    wordSpanMem fullProg 2 6 = LONE_montAt (fullProg.toExecutable.addrOf 1).toBitVec := by
  simp only [wordSpanMem, wordDirectiveMem,
    rodata_word_at (i := 2) (d := .word 8 (.int64 (-4294967295))) (by decide),
    rodata_word_at (i := 3) (d := .word 8 (.int64 4294967295)) (by decide),
    rodata_word_at (i := 4) (d := .word 8 (.int64 1)) (by decide),
    rodata_word_at (i := 5) (d := .word 8 (.int64 0)) (by decide),
    rodata_word_at (i := 6) (d := .word 8 (.int64 0)) (by decide),
    rodata_word_at (i := 7) (d := .word 8 (.int64 0)) (by decide),
    addrOf_rodata_zero (i := 1) (n := 1) (by decide),
    addrOf_rodata_add (i := 1) (n := 2) (bytes := 8) (by decide),
    addrOf_rodata_add (i := 1) (n := 3) (bytes := 16) (by decide),
    addrOf_rodata_add (i := 1) (n := 4) (bytes := 24) (by decide),
    addrOf_rodata_add (i := 1) (n := 5) (bytes := 32) (by decide),
    addrOf_rodata_add (i := 1) (n := 6) (bytes := 40) (by decide),
    LONE_montAt, Limbs6At, Limbs6.LONE_mont, Word64At, Int64.toBitVec_add, sep_assoc]
  rfl

private theorem wordSpanMem_ordConsts [WellFormedLayout fullProg] :
    wordSpanMem fullProg 9 3 ⋆ wordSpanMem fullProg 13 1 =
      OrdConstsAt (fullProg.toExecutable.addrOf 8).toBitVec := by
  simp only [wordSpanMem, wordDirectiveMem,
    rodata_word_at (i := 9)  (d := .word 8 (.int64 1374695839762142861)) (by decide),
    rodata_word_at (i := 10) (d := .word 8 (.int64 (-6348401684107011963))) (by decide),
    rodata_word_at (i := 11) (d := .word 8 (.int64 4079331616924160544)) (by decide),
    rodata_word_at (i := 13) (d := .word 8 (.int64 7986114184663260229)) (by decide),
    addrOf_rodata_zero (i := 8) (n := 1) (by decide),
    addrOf_rodata_add (i := 8) (n := 2) (bytes := 8) (by decide),
    addrOf_rodata_add (i := 8) (n := 3) (bytes := 16) (by decide),
    addrOf_rodata_add (i := 8) (n := 5) (bytes := 24) (by decide),
    OrdConstsAt, LordCAt, LordKAt, nC0, nC1, nC2, nK_bv, Word64At, Int64.toBitVec_add, sep_assoc]
  rfl

private theorem fullRodata_unfold [WellFormedLayout fullProg] :
    fullRodata =
      LONE_montAt (fullProg.toExecutable.addrOf 1).toBitVec ⋆
      OrdConstsAt (fullProg.toExecutable.addrOf 8).toBitVec := by
  dsimp only [fullRodata]
  rw [sep_assoc, wordSpanMem_lone_mont, wordSpanMem_ordConsts]

/-- Exact `.rodata` equivalence tying the bytes assembled in `fullProg` to
    the mathematical constant memory predicates at `.Lone_mont` and `.LordC` (`.LordK = .LordC + 24`). -/
theorem fullRodata_eq [WellFormedLayout fullProg] :
    let := fullProg.toExecutable.labels
    fullRodata =
      LONE_montAt (label! ".Lone_mont").toBitVec ⋆
      OrdConstsAt (label! ".LordC").toBitVec := by
  dsimp only
  rw [fullRodata_unfold,
      Labels.label!_of_label? label?_lone_mont,
      Labels.label!_of_label? label?_lordc]

/-! ### 3. Entry label membership proofs for all 20 functions in `fullProg` -/

theorem mem_mul_mont : "ecp_nistz384_mul_mont" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_mul rfl
theorem mem_sqr_mont : "ecp_nistz384_sqr_mont" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_sqr rfl
theorem mem_div_by_2 : "ecp_nistz384_div_by_2" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_div2 rfl
theorem mem_mul_by_2 : "ecp_nistz384_mul_by_2" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_mul2 rfl
theorem mem_mul_by_3 : "ecp_nistz384_mul_by_3" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_mul3 rfl
theorem mem_sub : "ecp_nistz384_sub" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_sub rfl
theorem mem_neg : "ecp_nistz384_neg" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_neg rfl
theorem mem_imul_mont : "__ecp_nistz384_mul_mont" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_imul rfl
theorem mem_isqr_mont : "__ecp_nistz384_sqr_mont" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_isqr rfl
theorem mem_iadd_to : "__ecp_nistz384_add_to" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_iadd rfl
theorem mem_isub_from : "__ecp_nistz384_sub_from" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_isf rfl
theorem mem_isub_morf : "__ecp_nistz384_sub_morf" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_ism rfl
theorem mem_idiv_by_2 : "__ecp_nistz384_div_by_2" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_idiv2 rfl
theorem mem_point_double : "ecp_nistz384_point_double" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_dbl rfl
theorem mem_point_add : "ecp_nistz384_point_add" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_padd rfl
theorem mem_point_add_affine : "ecp_nistz384_point_add_affine" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_paff rfl
theorem mem_ord_mul_mont : "ecp_nistz384_ord_mul_mont" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_ord_mul rfl
theorem mem_ord_sqr_mont : "ecp_nistz384_ord_sqr_mont" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_ord_sqr rfl
theorem mem_select_w5 : "ecp_nistz384_select_w5" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_w5 rfl
theorem mem_select_w6 : "ecp_nistz384_select_w6" ∈ Kraken.Program.labels fullProg :=
  mem_labels_of_hasSlice fullSlices.hk_w6 rfl

/-! ### 4. Linked specifications for all 6 internal field helpers -/

theorem __ecp_nistz384_add_to_linked [WellFormedLayout fullProg]
    (a b old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun s => a.Canonical ∧ b.Canonical ∧ RegLimbs s.regs = a ∧ AltLimbs s.regs = b ∧
        s.regs.X30.toBitVec = ra.toBitVec ∧ s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R)
      (fun s s' => ∃ res : Limbs6, res.Canonical ∧ res.toFp = a.toFp + b.toFp ∧
        RegLimbs s'.regs = res ∧ InternalCC.SavedAddSub s s' ∧
        s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R)
      (some "__ecp_nistz384_add_to") mem_iadd_to :=
  callSpec_of_slice fullSlices.hk_iadd
    (FieldAddSub.__ecp_nistz384_add_to_spec fullProg.toExecutable.labels a b old ra R)

theorem __ecp_nistz384_sub_from_linked [WellFormedLayout fullProg]
    (a b old : Limbs6) (ra : Int64) (P R_b R_out : DataMem → Prop) :
    CallSpec fullProg ra
      (fun s => a.Canonical ∧ b.Canonical ∧ RegLimbs s.regs = a ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
        P s.dmem ∧ (∀ m, P m → m =⋆ Limbs6At s.regs.X2.toBitVec b ⋆ R_b) ∧
        (∀ m, P m → m =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R_out))
      (fun s s' => ∃ res : Limbs6, res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧
        RegLimbs s'.regs = res ∧ InternalCC.SavedAddSub s s' ∧
        s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R_out)
      (some "__ecp_nistz384_sub_from") mem_isub_from :=
  callSpec_of_slice fullSlices.hk_isf
    (FieldAddSub.__ecp_nistz384_sub_from_spec_general fullProg.toExecutable.labels a b old ra P R_b R_out)

theorem __ecp_nistz384_sub_morf_linked [WellFormedLayout fullProg]
    (a b old : Limbs6) (ra : Int64) (P R_a R_out : DataMem → Prop) :
    CallSpec fullProg ra
      (fun s => a.Canonical ∧ b.Canonical ∧ RegLimbs s.regs = b ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
        P s.dmem ∧ (∀ m, P m → m =⋆ Limbs6At s.regs.X2.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R_out))
      (fun s s' => ∃ res : Limbs6, res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧
        RegLimbs s'.regs = res ∧ InternalCC.SavedAddSub s s' ∧
        s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R_out)
      (some "__ecp_nistz384_sub_morf") mem_isub_morf :=
  callSpec_of_slice fullSlices.hk_ism
    (FieldAddSub.__ecp_nistz384_sub_morf_spec_general fullProg.toExecutable.labels a b old ra P R_a R_out)

theorem __ecp_nistz384_div_by_2_linked [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun s => a.Canonical ∧ RegLimbs s.regs = a ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
        s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R)
      (fun s s' => ∃ res : Limbs6, res.Canonical ∧ 2 * res.toFp = a.toFp ∧
        RegLimbs s'.regs = res ∧ InternalCC.SavedAddSub s s' ∧
        s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R)
      (some "__ecp_nistz384_div_by_2") mem_idiv_by_2 :=
  callSpec_of_slice fullSlices.hk_idiv2
    (FieldAddSub.__ecp_nistz384_div_by_2_spec fullProg.toExecutable.labels a old ra R)

theorem __ecp_nistz384_sqr_mont_linked [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun s => a.Canonical ∧ ArgLimbs s.regs = a ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
        s.dmem =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R)
      (fun s s' => ∃ res : Limbs6, res.Canonical ∧ res.toFpMont = a.toFpMont * a.toFpMont ∧
        RegLimbs s'.regs = res ∧ InternalCC.SavedSqr s s' ∧
        s'.dmem =⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R)
      (some "__ecp_nistz384_sqr_mont") mem_isqr_mont :=
  callSpec_of_slice fullSlices.hk_isqr
    (FieldSqrMont.__ecp_nistz384_sqr_mont_spec fullProg.toExecutable.labels a old ra R)

theorem __ecp_nistz384_mul_mont_linked [WellFormedLayout fullProg]
    (a b old : Limbs6) (ra : Int64) (P R_b R_out : DataMem → Prop) :
    CallSpec fullProg ra
      (fun s => a.Canonical ∧ b.Canonical ∧ EntryAligned s ∧
        ArgLimbs s.regs = a ∧ s.regs.X3.toBitVec = b.l0 ∧ s.regs.X30.toBitVec = ra.toBitVec ∧
        (s.dmem =⋆ Owned 48 s.regs.SP.toBitVec ⋆ P) ∧
        (∀ m, P m → m =⋆ Limbs6At s.regs.X2.toBitVec b ⋆ R_b) ∧
        (∀ m, P m → m =⋆ Limbs6At s.regs.X0.toBitVec old ⋆ R_out))
      (fun s s' => ∃ res : Limbs6, res.Canonical ∧ res.toFpMont = a.toFpMont * b.toFpMont ∧
        RegLimbs s'.regs = res ∧ InternalCC.SavedMul s s' ∧
        s'.dmem =⋆ Owned 48 s.regs.SP.toBitVec ⋆ Limbs6At s.regs.X0.toBitVec res ⋆ R_out)
      (some "__ecp_nistz384_mul_mont") mem_imul_mont :=
  callSpec_of_slice fullSlices.hk_imul
    (FieldMulMont.__ecp_nistz384_mul_mont_spec_general fullProg.toExecutable.labels a b old ra P R_b R_out)

private theorem fullFieldOps [WellFormedLayout fullProg] :
    FieldOps (L := fullProg.toExecutable.labels) (prog := fullProg) :=
  fieldOps_of_specs
    (hmem_add := mem_iadd_to) (hmem_sf := mem_isub_from) (hmem_sm := mem_isub_morf)
    (hmem_div := mem_idiv_by_2) (hmem_sqr := mem_isqr_mont) (hmem_mul := mem_imul_mont)
    rfl rfl rfl rfl rfl rfl
    __ecp_nistz384_add_to_linked __ecp_nistz384_sub_from_linked __ecp_nistz384_sub_morf_linked
    __ecp_nistz384_div_by_2_linked __ecp_nistz384_sqr_mont_linked __ecp_nistz384_mul_mont_linked

/-! ### 5. Linked AAPCS64 specifications for all 7 exported field operations -/

theorem ecp_nistz384_neg_linked [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (P R_a R_out : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ AAPCS64.Call 0 P ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6, res.Canonical ∧ res.toFp = -a.toFp ∧
        FullRet 0 (Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      (some "ecp_nistz384_neg") mem_neg :=
  callSpec_of_slice fullSlices.hk_neg
    (FieldAddSub.ecp_nistz384_neg_spec_general fullProg.toExecutable.labels a old ra P R_a R_out)

theorem ecp_nistz384_div_by_2_linked [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (P R_a R_out : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ AAPCS64.Call 64 P ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6, res.Canonical ∧ 2 * res.toFp = a.toFp ∧
        FullRet 64 (Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      (some "ecp_nistz384_div_by_2") mem_div_by_2 :=
  FieldAddSub.ecp_nistz384_div_by_2_spec_general fullSlices.hk_div2.choose_spec
    (hmem_entry := mem_div_by_2) (hmem_callee := mem_idiv_by_2) rfl
    __ecp_nistz384_div_by_2_linked a old ra P R_a R_out

theorem ecp_nistz384_mul_by_2_linked [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (P R_a R_out : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ AAPCS64.Call 64 P ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6, res.Canonical ∧ res.toFp = 2 * a.toFp ∧
        FullRet 64 (Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      (some "ecp_nistz384_mul_by_2") mem_mul_by_2 :=
  FieldAddSub.ecp_nistz384_mul_by_2_spec_general fullSlices.hk_mul2.choose_spec
    (hmem_entry := mem_mul_by_2) (hmem_callee := mem_iadd_to) rfl
    __ecp_nistz384_add_to_linked a old ra P R_a R_out

theorem ecp_nistz384_mul_by_3_linked [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (P R_a R_out : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ AAPCS64.Call 64 P ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6, res.Canonical ∧ res.toFp = 3 * a.toFp ∧
        FullRet 64 (Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      (some "ecp_nistz384_mul_by_3") mem_mul_by_3 :=
  FieldAddSub.ecp_nistz384_mul_by_3_spec_general fullSlices.hk_mul3.choose_spec
    (hmem_entry := mem_mul_by_3) (hmem_callee := mem_iadd_to) rfl
    __ecp_nistz384_add_to_linked a old ra P R_a R_out

theorem ecp_nistz384_sub_linked [WellFormedLayout fullProg]
    (a b old : Limbs6) (ra : Int64) (P R_a R_b R_out : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ b.Canonical ∧ AAPCS64.Call 64 P ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X2.toBitVec b ⋆ R_b) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6, res.Canonical ∧ res.toFp = a.toFp - b.toFp ∧
        FullRet 64 (Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      (some "ecp_nistz384_sub") mem_sub :=
  FieldAddSub.ecp_nistz384_sub_spec_general fullSlices.hk_sub.choose_spec
    (hmem_entry := mem_sub) (hmem_callee := mem_isub_from) rfl
    __ecp_nistz384_sub_from_linked a b old ra P R_a R_b R_out

theorem ecp_nistz384_mul_mont_linked [WellFormedLayout fullProg]
    (a b old : Limbs6) (ra : Int64) (P R_a R_b R_out : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ b.Canonical ∧ AAPCS64.Call 112 P ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X2.toBitVec b ⋆ R_b) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6, res.Canonical ∧ res.toFpMont = a.toFpMont * b.toFpMont ∧
        FullRet 112 (Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      (some "ecp_nistz384_mul_mont") mem_mul_mont :=
  FieldMulMont.ecp_nistz384_mul_mont_spec_general fullSlices.hk_mul.choose_spec
    (hmem_entry := mem_mul_mont) (hmem_callee := mem_imul_mont) rfl
    __ecp_nistz384_mul_mont_linked a b old ra P R_a R_b R_out

theorem ecp_nistz384_sqr_mont_linked [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (P R_a R_out : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ AAPCS64.Call 64 P ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6, res.Canonical ∧ res.toFpMont = a.toFpMont * a.toFpMont ∧
        FullRet 64 (Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      (some "ecp_nistz384_sqr_mont") mem_sqr_mont :=
  FieldSqrMont.ecp_nistz384_sqr_mont_spec_general fullSlices.hk_sqr.choose_spec
    (hmem_entry := mem_sqr_mont) (hmem_callee := mem_isqr_mont) rfl
    __ecp_nistz384_sqr_mont_linked a old ra P R_a R_out

/-! ### 6. Linked AAPCS64 specifications for scalar (group order `n`) arithmetic -/

theorem ecp_nistz384_ord_mul_mont_linked [WellFormedLayout fullProg]
    (a b old : Limbs6) (ra : Int64) (P R_a R_b R_out : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧
        AAPCS64.Call 96 (fullRodata ⋆ P) ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X2.toBitVec b ⋆ R_b) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6, res.CanonicalOrd ∧ res.toFqMont = a.toFqMont * b.toFqMont ∧
        FullRet 96 (fullRodata ⋆ Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      (some "ecp_nistz384_ord_mul_mont") mem_ord_mul_mont := by
  intro t ⟨ha, hb, ⟨hsp, hlr, hmem⟩, hPa, hPb, hPout⟩
  let L1 := LONE_montAt (fullProg.toExecutable.addrOf 1).toBitVec
  have hspec := callSpec_of_slice (hmem := mem_ord_mul_mont) fullSlices.hk_ord_mul
    (OrdMulMont.ecp_nistz384_ord_mul_mont_spec_general fullProg.toExecutable.labels
      a b old (fullProg.toExecutable.addrOf 8) ra (L1 ⋆ P) (L1 ⋆ R_a) (L1 ⋆ R_b) (L1 ⋆ R_out) label?_lordc)
  refine eventually_weaken _ _ _ _ ?_ (hspec t ⟨ha, hb,
    ⟨hsp, hlr, by rw [fullRodata_unfold] at hmem; dsimp only [L1]; ecancel using hmem⟩,
    fun m hm => by have := sep_lift_right hPa (by ecancel using hm); ecancel using this,
    fun m hm => by have := sep_lift_right hPb (by ecancel using hm); ecancel using this,
    fun m hm => by have := sep_lift_right hPout (by ecancel using hm); ecancel using this⟩)
  rintro ⟨st, pc⟩ ⟨hpc, res, hcan, hfq, ⟨hsp', hregs, hmem'⟩, hv⟩
  refine ⟨hpc, res, hcan, hfq, ⟨hsp', hregs, ?_⟩, hv⟩
  rw [fullRodata_unfold]; dsimp only [L1] at hmem'; ecancel using hmem'

theorem ecp_nistz384_ord_sqr_mont_linked [WellFormedLayout fullProg]
    (a old : Limbs6) (rep : Nat) (ra : Int64) (P R_a R_out : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.CanonicalOrd ∧ 1 ≤ rep ∧ rep < 2 ^ 64 ∧
        t.regs.X2.toBitVec = BitVec.ofNat 64 rep ∧
        AAPCS64.Call 96 (fullRodata ⋆ P) ra t ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X1.toBitVec a ⋆ R_a) ∧
        (∀ m, P m → m =⋆ Limbs6At t.regs.X0.toBitVec old ⋆ R_out))
      (fun t st => ∃ res : Limbs6, res.CanonicalOrd ∧ res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
        FullRet 96 (fullRodata ⋆ Limbs6At t.regs.X0.toBitVec res ⋆ R_out) ra t st)
      (some "ecp_nistz384_ord_sqr_mont") mem_ord_sqr_mont := by
  intro t ⟨ha, hr1, hrlt, hx2, ⟨hsp, hlr, hmem⟩, hPa, hPout⟩
  let L1 := LONE_montAt (fullProg.toExecutable.addrOf 1).toBitVec
  have hspec := callSpec_of_slice_sub (hmem := mem_ord_sqr_mont) fullSlices.hk_ord_sqr
    (fun hsub => OrdSqrMont.ecp_nistz384_ord_sqr_mont_spec_general fullProg.toExecutable.labels
      hsub a old rep (fullProg.toExecutable.addrOf 8) ra (L1 ⋆ P) (L1 ⋆ R_a) (L1 ⋆ R_out) label?_lordc)
  refine eventually_weaken _ _ _ _ ?_ (hspec t ⟨ha, hr1, hrlt, hx2,
    ⟨hsp, hlr, by rw [fullRodata_unfold] at hmem; dsimp only [L1]; ecancel using hmem⟩,
    fun m hm => by have := sep_lift_right hPa (by ecancel using hm); ecancel using this,
    fun m hm => by have := sep_lift_right hPout (by ecancel using hm); ecancel using this⟩)
  rintro ⟨st, pc⟩ ⟨hpc, res, hcan, hfq, ⟨hsp', hregs, hmem'⟩, hv⟩
  refine ⟨hpc, res, hcan, hfq, ⟨hsp', hregs, ?_⟩, hv⟩
  rw [fullRodata_unfold]; dsimp only [L1] at hmem'; ecancel using hmem'

/-! ### 7. Linked AAPCS64 specifications for NEON table selection (`select_w5`, `select_w6`) -/

theorem ecp_nistz384_select_w5_linked [WellFormedLayout fullProg]
    (tbl : List RawJacobianPoint) (old : RawJacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => tbl.length = 16 ∧
        AAPCS64.Call 0 (JacTableAt t.regs.X1.toBitVec tbl ⋆ JacAt t.regs.X0.toBitVec old ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.X2.toBitVec.take 32).toNat
        FullRet 0 (JacTableAt t.regs.X1.toBitVec tbl ⋆
          JacAt t.regs.X0.toBitVec (select1 .zero tbl idx) ⋆ R) ra t st)
      (some "ecp_nistz384_select_w5") mem_select_w5 :=
  callSpec_of_slice_sub fullSlices.hk_w5
    (fun hsub => SelectW5.ecp_nistz384_select_w5_spec fullProg.toExecutable.labels hsub tbl old ra R)

theorem ecp_nistz384_select_w6_linked [WellFormedLayout fullProg]
    (tbl : List RawAffinePoint) (old : RawAffinePoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => tbl.length = 32 ∧
        AAPCS64.Call 0 (AffTableAt t.regs.X1.toBitVec tbl ⋆ AffAt t.regs.X0.toBitVec old ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.X2.toBitVec.take 32).toNat
        FullRet 0 (AffTableAt t.regs.X1.toBitVec tbl ⋆
          AffAt t.regs.X0.toBitVec (select1 .zero tbl idx) ⋆ R) ra t st)
      (some "ecp_nistz384_select_w6") mem_select_w6 :=
  callSpec_of_slice_sub fullSlices.hk_w6
    (fun hsub => SelectW6.ecp_nistz384_select_w6_spec fullProg.toExecutable.labels hsub tbl old ra R)

/-! ### 8. Linked AAPCS64 specifications for all 3 elliptic curve point operations -/

theorem ecp_nistz384_point_double_linked [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧
        AAPCS64.Call 336 (JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X0.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + P) ∧
        FullRet 336 (JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X0.toBitVec raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_double") mem_point_double :=
  PointDouble.ecp_nistz384_point_double_spec fullSlices.hk_dbl.choose_spec
    (hmem_entry := mem_point_double) fullFieldOps raw1 old P ra R

theorem ecp_nistz384_point_double_inplace_linked [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ t.regs.X0 = t.regs.X1 ∧
        AAPCS64.Call 336 (JacAt t.regs.X0.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + P) ∧
        FullRet 336 (JacAt t.regs.X0.toBitVec raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_double") mem_point_double :=
  PointDouble.ecp_nistz384_point_double_inplace_spec fullSlices.hk_dbl.choose_spec
    (hmem_entry := mem_point_double) fullFieldOps raw1 P ra R

theorem ecp_nistz384_point_add_affine_linked [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (raw2 : RawAffinePoint) (P : JacobianPoint) (Q : AffinePoint)
    (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        AAPCS64.Call 624
          (fullRodata ⋆ AffAt t.regs.X2.toBitVec raw2 ⋆
           JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X0.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + Q.toJacobian) ∧
        FullRet 624
          (fullRodata ⋆ AffAt t.regs.X2.toBitVec raw2 ⋆
           JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X0.toBitVec raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_add_affine") mem_point_add_affine := by
  intro t ⟨h1, h2, hpre, hsp, hlr, hmem⟩
  let OC := OrdConstsAt (fullProg.toExecutable.addrOf 8).toBitVec
  have hspec := PointAddAffine.ecp_nistz384_point_add_affine_spec fullSlices.hk_paff.choose_spec
    (hmem_entry := mem_point_add_affine) label?_lone_mont fullFieldOps raw1 old raw2 P Q ra (OC ⋆ R)
  refine eventually_weaken _ _ _ _ ?_ (hspec t ⟨h1, h2, hpre, hsp, hlr,
    by rw [fullRodata_unfold] at hmem; dsimp only [OC]; ecancel using hmem⟩)
  rintro ⟨st, pc⟩ ⟨hpc, raw3, hrep3, ⟨hsp', hregs, hmem'⟩, hv⟩
  refine ⟨hpc, raw3, hrep3, ⟨hsp', hregs, ?_⟩, hv⟩
  rw [fullRodata_unfold]; dsimp only [OC] at hmem'; ecancel using hmem'

theorem ecp_nistz384_point_add_affine_inplace_linked [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 : RawJacobianPoint) (raw2 : RawAffinePoint) (P : JacobianPoint) (Q : AffinePoint)
    (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧ t.regs.X0 = t.regs.X1 ∧
        AAPCS64.Call 624
          (fullRodata ⋆ AffAt t.regs.X2.toBitVec raw2 ⋆
           JacAt t.regs.X0.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + Q.toJacobian) ∧
        FullRet 624
          (fullRodata ⋆ AffAt t.regs.X2.toBitVec raw2 ⋆
           JacAt t.regs.X0.toBitVec raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_add_affine") mem_point_add_affine := by
  intro t ⟨h1, h2, hpre, heq, hsp, hlr, hmem⟩
  let OC := OrdConstsAt (fullProg.toExecutable.addrOf 8).toBitVec
  have hspec := PointAddAffine.ecp_nistz384_point_add_affine_inplace_spec fullSlices.hk_paff.choose_spec
    (hmem_entry := mem_point_add_affine) label?_lone_mont fullFieldOps raw1 raw2 P Q ra (OC ⋆ R)
  refine eventually_weaken _ _ _ _ ?_ (hspec t ⟨h1, h2, hpre, heq, hsp, hlr,
    by rw [fullRodata_unfold] at hmem; dsimp only [OC]; ecancel using hmem⟩)
  rintro ⟨st, pc⟩ ⟨hpc, raw3, hrep3, ⟨hsp', hregs, hmem'⟩, hv⟩
  refine ⟨hpc, raw3, hrep3, ⟨hsp', hregs, ?_⟩, hv⟩
  rw [fullRodata_unfold]; dsimp only [OC] at hmem'; ecancel using hmem'

private theorem label?_add_proceed [WellFormedLayout fullProg] :
    fullProg.toExecutable.labels.label? ".Ladd_proceed" =
      some (fullProg.toExecutable.addrOf (fullSlices.hk_padd.choose + 114)) :=
  Kraken.label?_of_getElem? (slice_getElem? fullSlices.hk_padd.choose_spec (i := 114) rfl)

private theorem label?_double_shortcut [WellFormedLayout fullProg] :
    fullProg.toExecutable.labels.label? ".Ldouble_shortcut" =
      some (fullProg.toExecutable.addrOf (fullSlices.hk_dbl.choose + 9)) :=
  Kraken.label?_of_getElem? (slice_getElem? fullSlices.hk_dbl.choose_spec (i := 9) rfl)

theorem ecp_nistz384_point_add_linked [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 raw2 old : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧
        AAPCS64.Call 720 (JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X2.toBitVec raw2 ⋆
          JacAt t.regs.X0.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + Q) ∧
        FullRet 720 (JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X2.toBitVec raw2 ⋆
          JacAt t.regs.X0.toBitVec raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_add") mem_point_add :=
  PointAdd.ecp_nistz384_point_add_spec fullSlices.hk_padd.choose_spec fullSlices.hk_dbl.choose_spec
    (hmem_entry := mem_point_add) label?_add_proceed label?_double_shortcut
    fullFieldOps raw1 raw2 old P Q ra R

theorem ecp_nistz384_point_add_ra_linked [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.X0 = t.regs.X1 ∧
        AAPCS64.Call 720 (JacAt t.regs.X0.toBitVec raw1 ⋆ JacAt t.regs.X2.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + Q) ∧
        FullRet 720 (JacAt t.regs.X0.toBitVec raw3 ⋆ JacAt t.regs.X2.toBitVec raw2 ⋆ R) ra t st)
      (some "ecp_nistz384_point_add") mem_point_add :=
  PointAdd.ecp_nistz384_point_add_ra_spec fullSlices.hk_padd.choose_spec fullSlices.hk_dbl.choose_spec
    (hmem_entry := mem_point_add) label?_add_proceed label?_double_shortcut
    fullFieldOps raw1 raw2 P Q ra R

theorem ecp_nistz384_point_add_rb_linked [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.X0 = t.regs.X2 ∧
        AAPCS64.Call 720 (JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X0.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + Q) ∧
        FullRet 720 (JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X0.toBitVec raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_add") mem_point_add :=
  PointAdd.ecp_nistz384_point_add_rb_spec fullSlices.hk_padd.choose_spec fullSlices.hk_dbl.choose_spec
    (hmem_entry := mem_point_add) label?_add_proceed label?_double_shortcut
    fullFieldOps raw1 raw2 P Q ra R

theorem ecp_nistz384_point_add_ab_linked [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ t.regs.X1 = t.regs.X2 ∧
        AAPCS64.Call 720 (JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X0.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + P) ∧
        FullRet 720 (JacAt t.regs.X1.toBitVec raw1 ⋆ JacAt t.regs.X0.toBitVec raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_add") mem_point_add :=
  PointAdd.ecp_nistz384_point_add_ab_spec fullSlices.hk_padd.choose_spec fullSlices.hk_dbl.choose_spec
    (hmem_entry := mem_point_add) label?_add_proceed label?_double_shortcut
    fullFieldOps raw1 old P ra R

theorem ecp_nistz384_point_add_all_eq_linked [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ t.regs.X0 = t.regs.X1 ∧ t.regs.X1 = t.regs.X2 ∧
        AAPCS64.Call 720 (JacAt t.regs.X0.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ raw3 : RawJacobianPoint, JacobianRep raw3 (P + P) ∧
        FullRet 720 (JacAt t.regs.X0.toBitVec raw3 ⋆ R) ra t st)
      (some "ecp_nistz384_point_add") mem_point_add :=
  PointAdd.ecp_nistz384_point_add_all_eq_spec fullSlices.hk_padd.choose_spec fullSlices.hk_dbl.choose_spec
    (hmem_entry := mem_point_add) label?_add_proceed label?_double_shortcut
    fullFieldOps raw1 P ra R

end P384.Linked
