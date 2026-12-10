import P384.FieldAddSub
import P384.FieldMulMontADX
import P384.FieldMulMontNohw
import P384.FieldSqrMontADX
import P384.FieldSqrMontNohw
import P384.OrdMulMontADX
import P384.OrdMulMontNohw
import P384.OrdSqrMontADX
import P384.OrdSqrMontNohw
import P384.SelectW5
import P384.SelectW6
import P384.PointDouble
import P384.PointAddAffine
import P384.PointAdd

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536

open Std.ExtHashMap
open Kraken (Layout WellFormedLayout Labels label!)
open Kraken.X64
open Kraken.X64.Stack
open P384.Asm (fullProg)
open P384.MontCommon
open P384.OrdSpec
open P384.AvxRules
open P384.SelectW5 (select1)

namespace P384.Linked

private def align32 : Directive := .instr (.regular .W64 .W64 (.nopalign 32 none))

private def rodataProg : Program := fullProg.take 48

private def concatProg : Program :=
  rodataProg ++ [align32] ++
  Asm.ecp_nistz384_neg ++ [align32] ++
  AsmC.ord_mul_mont_nohw ++ [align32] ++
  AsmC.ord_sqr_mont_nohw ++ [align32] ++
  AsmC.ord_mul_mont_adx ++ [align32] ++
  AsmC.ord_sqr_mont_adx ++ [align32] ++
  AsmB.mul_mont_nohw ++ [align32] ++
  AsmB.mul_montq ++ [align32] ++
  AsmB.sqr_mont_nohw ++ [align32] ++
  AsmB.sqr_montq ++ [align32] ++
  AsmB.mul_mont_adx ++ [align32] ++
  AsmB.mul_montx ++ [align32] ++
  AsmB.sqr_mont_adx ++ [align32] ++
  AsmB.sqr_montx ++ [align32] ++
  AsmD.select_w5_nohw ++ [align32] ++
  AsmD.select_w6_nohw ++ [align32] ++
  AsmD.select_w5_avx2 ++ [align32] ++
  AsmD.select_w6_avx2 ++ [align32] ++
  Asm.add_toq ++ [align32] ++
  Asm.sub_fromq ++ [align32] ++
  Asm.subq ++ [align32] ++
  Asm.mul_by_2q ++ [align32] ++
  AsmE.point_double_nohw ++ [align32] ++
  AsmE.point_add_nohw ++ [align32] ++
  AsmE.point_add_affine_nohw ++ [align32] ++
  Asm.add_tox ++ [align32] ++
  Asm.sub_fromx ++ [align32] ++
  Asm.subx ++ [align32] ++
  Asm.mul_by_2x ++ [align32] ++
  AsmE.point_double_adx ++ [align32] ++
  AsmE.point_add_adx ++ [align32] ++
  AsmE.point_add_affine_adx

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
  hk_neg       : HasSlice Asm.ecp_nistz384_neg
  hk_ord_mul_q : HasSlice AsmC.ord_mul_mont_nohw
  hk_ord_sqr_q : HasSlice AsmC.ord_sqr_mont_nohw
  hk_ord_mul_x : HasSlice AsmC.ord_mul_mont_adx
  hk_ord_sqr_x : HasSlice AsmC.ord_sqr_mont_adx
  hk_mul_nohw  : HasSlice AsmB.mul_mont_nohw
  hk_mul_q     : HasSlice AsmB.mul_montq
  hk_sqr_nohw  : HasSlice AsmB.sqr_mont_nohw
  hk_sqr_q     : HasSlice AsmB.sqr_montq
  hk_mul_adx   : HasSlice AsmB.mul_mont_adx
  hk_mul_x     : HasSlice AsmB.mul_montx
  hk_sqr_adx   : HasSlice AsmB.sqr_mont_adx
  hk_sqr_x     : HasSlice AsmB.sqr_montx
  hk_w5_nohw   : HasSlice AsmD.select_w5_nohw
  hk_w6_nohw   : HasSlice AsmD.select_w6_nohw
  hk_w5_avx2   : HasSlice AsmD.select_w5_avx2
  hk_w6_avx2   : HasSlice AsmD.select_w6_avx2
  hk_add_q     : HasSlice Asm.add_toq
  hk_sf_q      : HasSlice Asm.sub_fromq
  hk_sub_q     : HasSlice Asm.subq
  hk_m2_q      : HasSlice Asm.mul_by_2q
  hk_dbl_q     : HasSlice AsmE.point_double_nohw
  hk_padd_q    : HasSlice AsmE.point_add_nohw
  hk_paff_q    : HasSlice AsmE.point_add_affine_nohw
  hk_add_x     : HasSlice Asm.add_tox
  hk_sf_x      : HasSlice Asm.sub_fromx
  hk_sub_x     : HasSlice Asm.subx
  hk_m2_x      : HasSlice Asm.mul_by_2x
  hk_dbl_x     : HasSlice AsmE.point_double_adx
  hk_padd_x    : HasSlice AsmE.point_add_adx
  hk_paff_x    : HasSlice AsmE.point_add_affine_adx

private theorem fullSlices : FullSlices := by
  have h : (fullProg.drop 0).take concatProg.length = concatProg := by
    rw [fullProg_eq_concat, List.drop_zero, List.take_length]
  dsimp only [concatProg] at h
  have hk_paff_x := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_padd_x := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_dbl_x := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_m2_x := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_sub_x := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_sf_x := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_add_x := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_paff_q := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_padd_q := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_dbl_q := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_m2_q := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_sub_q := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_sf_q := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_add_q := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_w6_avx2 := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_w5_avx2 := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_w6_nohw := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_w5_nohw := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_sqr_x := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_sqr_adx := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_mul_x := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_mul_adx := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_sqr_q := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_sqr_nohw := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_mul_q := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_mul_nohw := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_ord_sqr_x := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_ord_mul_x := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_ord_sqr_q := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_ord_mul_q := slice_append_right h; have h := slice_append_left h
  have h := slice_append_left h; have hk_neg := slice_append_right h
  exact ⟨⟨_, hk_neg⟩, ⟨_, hk_ord_mul_q⟩, ⟨_, hk_ord_sqr_q⟩, ⟨_, hk_ord_mul_x⟩, ⟨_, hk_ord_sqr_x⟩,
    ⟨_, hk_mul_nohw⟩, ⟨_, hk_mul_q⟩, ⟨_, hk_sqr_nohw⟩, ⟨_, hk_sqr_q⟩,
    ⟨_, hk_mul_adx⟩, ⟨_, hk_mul_x⟩, ⟨_, hk_sqr_adx⟩, ⟨_, hk_sqr_x⟩,
    ⟨_, hk_w5_nohw⟩, ⟨_, hk_w6_nohw⟩, ⟨_, hk_w5_avx2⟩, ⟨_, hk_w6_avx2⟩,
    ⟨_, hk_add_q⟩, ⟨_, hk_sf_q⟩, ⟨_, hk_sub_q⟩, ⟨_, hk_m2_q⟩,
    ⟨_, hk_dbl_q⟩, ⟨_, hk_padd_q⟩, ⟨_, hk_paff_q⟩,
    ⟨_, hk_add_x⟩, ⟨_, hk_sf_x⟩, ⟨_, hk_sub_x⟩, ⟨_, hk_m2_x⟩,
    ⟨_, hk_dbl_x⟩, ⟨_, hk_padd_x⟩, ⟨_, hk_paff_x⟩⟩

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

private theorem rodata_getElem? {i : Nat} (hi : i < rodataProg.length) :
    fullProg[i]? = some rodataProg[i] := by
  have h : rodataProg[i]? = some rodataProg[i] := List.getElem?_eq_getElem hi
  have hlt : i < 48 := by
    have : rodataProg.length ≤ 48 := List.length_take_le 48 fullProg
    omega
  dsimp only [rodataProg] at h
  rwa [List.getElem?_take_of_lt hlt] at h

private theorem rodata_word_at {i : Nat} {d : Directive}
    (h : rodataProg[i]? = some d) : fullProg[i]? = some d := by
  have hi : i < rodataProg.length := by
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
    match rodataProg[i]? with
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
    cases hd : rodataProg[i]? with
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
              simp only [directiveSize, Option.some.injEq] at hs
              subst hs
              simpa using fullProg.toExecutable.addrOf_succ (c := ⟨.label l, 0⟩)
                (by simp [Kraken.Layout.apply_getElem?, hfull, Kraken.Layout.size])
            | word b e =>
              simp only [directiveSize, Option.some.injEq] at hs
              subst hs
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

private theorem label?_lpoly [WellFormedLayout fullProg] :
    fullProg.toExecutable.labels.label? ".Lpoly" = some (fullProg.toExecutable.addrOf 2) :=
  Kraken.label?_of_getElem? (rodata_getElem? (i := 2) (by decide))

private theorem label?_lone [WellFormedLayout fullProg] :
    fullProg.toExecutable.labels.label? ".LOne" = some (fullProg.toExecutable.addrOf 10) :=
  Kraken.label?_of_getElem? (rodata_getElem? (i := 10) (by decide))

private theorem label?_ltwo [WellFormedLayout fullProg] :
    fullProg.toExecutable.labels.label? ".LTwo" = some (fullProg.toExecutable.addrOf 19) :=
  Kraken.label?_of_getElem? (rodata_getElem? (i := 19) (by decide))

private theorem label?_lone_mont [WellFormedLayout fullProg] :
    fullProg.toExecutable.labels.label? ".LONE_mont" = some (fullProg.toExecutable.addrOf 28) :=
  Kraken.label?_of_getElem? (rodata_getElem? (i := 28) (by decide))

private theorem label?_lord [WellFormedLayout fullProg] :
    fullProg.toExecutable.labels.label? ".Lord" = some (fullProg.toExecutable.addrOf 35) :=
  Kraken.label?_of_getElem? (rodata_getElem? (i := 35) (by decide))

private theorem label?_lordc [WellFormedLayout fullProg] :
    fullProg.toExecutable.labels.label? ".LordC" = some (fullProg.toExecutable.addrOf 42) :=
  Kraken.label?_of_getElem? (rodata_getElem? (i := 42) (by decide))

private theorem label?_lordk [WellFormedLayout fullProg] :
    fullProg.toExecutable.labels.label? ".LordK" = some (fullProg.toExecutable.addrOf 46) :=
  Kraken.label?_of_getElem? (rodata_getElem? (i := 46) (by decide))

private theorem callSpec_of_split_aux {prog sub callee : Program} [WellFormedLayout prog]
    {k k_c : Nat} {entry calleeEntry : Label} {ra lpoly : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {hmem : entry ∈ Kraken.Program.labels prog}
    (hk : (prog.drop k).take sub.length = sub)
    (hk_c : (prog.drop k_c).take callee.length = callee)
    (hhead_c : callee[0]? = some (.label calleeEntry))
    (hlpoly : prog.toExecutable.labels.label? ".Lpoly" = some lpoly)
    (hf : ∀ (pre post : Program) [WellFormedLayout ((pre ++ sub) ++ post)],
      (((pre ++ sub) ++ post).drop k_c).take callee.length = callee →
      calleeEntry ∈ Kraken.Program.labels ((pre ++ sub) ++ post) →
      ((pre ++ sub) ++ post).toExecutable.labels.label? ".Lpoly" = some lpoly →
      ∀ hmem' : entry ∈ Kraken.Program.labels ((pre ++ sub) ++ post),
      CallSpec ((pre ++ sub) ++ post) ra Pre Post (some entry) hmem') :
    CallSpec prog ra Pre Post (some entry) hmem := by
  have hsplit := slice_split hk
  revert hmem hk_c hlpoly
  generalize hpre : prog.take k = pre
  generalize hpost : prog.drop (k + sub.length) = post
  rw [hpre, hpost] at hsplit
  subst hsplit
  intro hmem hk_c hlpoly
  exact hf pre post hk_c
    (mem_labels_of_slice hk_c (Kraken.Program.mem_labels_of_getElem? (j := 0) hhead_c))
    hlpoly hmem

private theorem callSpec_of_split [WellFormedLayout fullProg]
    {sub callee : Program} {entry calleeEntry : Label} {ra : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {hmem : entry ∈ Kraken.Program.labels fullProg}
    (hs : HasSlice sub) (hs_c : HasSlice callee)
    (hhead_c : callee[0]? = some (.label calleeEntry))
    (hf : ∀ (pre post : Program) [WellFormedLayout ((pre ++ sub) ++ post)],
      (∀ {entry' : Label} {ra' : Int64} {Pre' : MachineData → Prop} {Post' : MachineData → MachineData → Prop}
        {hsub' : entry' ∈ Kraken.Program.labels callee}
        {hmem' : entry' ∈ Kraken.Program.labels ((pre ++ sub) ++ post)},
        (∀ [WellFormedLayout callee],
          CallSpec callee ra' Pre' Post' (some entry') hsub' ((pre ++ sub) ++ post).toExecutable.labels) →
        CallSpec ((pre ++ sub) ++ post) ra' Pre' Post' (some entry') hmem') →
      calleeEntry ∈ Kraken.Program.labels ((pre ++ sub) ++ post) →
      ((pre ++ sub) ++ post).toExecutable.labels.label? ".Lpoly" =
        some (fullProg.toExecutable.addrOf 2) →
      ∀ hmem' : entry ∈ Kraken.Program.labels ((pre ++ sub) ++ post),
      CallSpec ((pre ++ sub) ++ post) ra Pre Post (some entry) hmem') :
    CallSpec fullProg ra Pre Post (some entry) hmem := by
  rcases hs with ⟨_, hk⟩
  rcases hs_c with ⟨_, hk_c⟩
  exact callSpec_of_split_aux hk hk_c hhead_c label?_lpoly
    (fun pre post [WellFormedLayout _] hk_c' hmem_c hlpoly hmem' =>
      hf pre post (fun h => CallSpec.of_slice hk_c' (fun _ => h)) hmem_c hlpoly hmem')

private theorem fullFieldOpsNohw [WellFormedLayout fullProg] :
    PointCommon.FieldOps (L := fullProg.toExecutable.labels) (prog := fullProg)
      PointCommon.variantNohw (fullProg.toExecutable.addrOf 2) (fullProg.toExecutable.addrOf 28) :=
  PointCommon.fieldOpsNohw fullSlices.hk_m2_q.choose_spec fullSlices.hk_add_q.choose_spec
    fullSlices.hk_sf_q.choose_spec fullSlices.hk_sub_q.choose_spec
    fullSlices.hk_mul_q.choose_spec fullSlices.hk_sqr_q.choose_spec
    label?_lpoly label?_lone_mont

private theorem fullFieldOpsAdx [WellFormedLayout fullProg] :
    PointCommon.FieldOps (L := fullProg.toExecutable.labels) (prog := fullProg)
      PointCommon.variantAdx (fullProg.toExecutable.addrOf 2) (fullProg.toExecutable.addrOf 28) :=
  PointCommon.fieldOpsAdx fullSlices.hk_m2_x.choose_spec fullSlices.hk_add_x.choose_spec
    fullSlices.hk_sf_x.choose_spec fullSlices.hk_sub_x.choose_spec
    fullSlices.hk_mul_x.choose_spec fullSlices.hk_sqr_x.choose_spec
    label?_lpoly label?_lone_mont

def wordDirectiveMem (prog : Program) [Layout prog] (i : Nat) : DataMem → Prop :=
  match prog[i]? with
  | some (.word bytes (.int64 v)) =>
    Eq ((Int.toBytes bytes v.toInt).At (prog.toExecutable.addrOf i).toBitVec)
  | _ => fun _ => False

def wordSpanMem (prog : Program) [Layout prog] (start : Nat) : Nat → DataMem → Prop
  | 0 => fun m => m = ∅
  | 1 => wordDirectiveMem prog start
  | n + 2 => wordDirectiveMem prog start ⋆ wordSpanMem prog (start + 1) (n + 1)

def fullRodata [Layout fullProg] : DataMem → Prop :=
  wordSpanMem fullProg 3 6 ⋆
  wordSpanMem fullProg 11 8 ⋆
  wordSpanMem fullProg 20 8 ⋆
  wordSpanMem fullProg 29 6 ⋆
  wordSpanMem fullProg 36 6 ⋆
  wordSpanMem fullProg 43 3 ⋆
  wordSpanMem fullProg 47 1

private theorem wordSpanMem_limbs6 [Layout fullProg] (lbl : Nat) (v : Limbs6)
    (h1 : rodataProg[lbl + 1]? = some (.word 8 (.int64 (.ofBitVec v.l0))) := by decide)
    (h2 : rodataProg[lbl + 2]? = some (.word 8 (.int64 (.ofBitVec v.l1))) := by decide)
    (h3 : rodataProg[lbl + 3]? = some (.word 8 (.int64 (.ofBitVec v.l2))) := by decide)
    (h4 : rodataProg[lbl + 4]? = some (.word 8 (.int64 (.ofBitVec v.l3))) := by decide)
    (h5 : rodataProg[lbl + 5]? = some (.word 8 (.int64 (.ofBitVec v.l4))) := by decide)
    (h6 : rodataProg[lbl + 6]? = some (.word 8 (.int64 (.ofBitVec v.l5))) := by decide)
    (ha1 : rodataSpanBytes lbl 1 = some 0 := by decide)
    (ha2 : rodataSpanBytes lbl 2 = some 8 := by decide)
    (ha3 : rodataSpanBytes lbl 3 = some 16 := by decide)
    (ha4 : rodataSpanBytes lbl 4 = some 24 := by decide)
    (ha5 : rodataSpanBytes lbl 5 = some 32 := by decide)
    (ha6 : rodataSpanBytes lbl 6 = some 40 := by decide) :
    wordSpanMem fullProg (lbl + 1) 6 = Limbs6At (fullProg.toExecutable.addrOf lbl).toBitVec v := by
  simp only [wordSpanMem, wordDirectiveMem,
    rodata_word_at h1, rodata_word_at h2, rodata_word_at h3,
    rodata_word_at h4, rodata_word_at h5, rodata_word_at h6,
    show lbl + 1 + 1 = lbl + 2 by omega, show lbl + 2 + 1 = lbl + 3 by omega,
    show lbl + 3 + 1 = lbl + 4 by omega, show lbl + 4 + 1 = lbl + 5 by omega,
    show lbl + 5 + 1 = lbl + 6 by omega,
    addrOf_rodata_zero ha1, addrOf_rodata_add ha2, addrOf_rodata_add ha3,
    addrOf_rodata_add ha4, addrOf_rodata_add ha5, addrOf_rodata_add ha6,
    Limbs6At, Word64At, Int64.toBitVec_add, sep_assoc]
  rfl

private theorem wordSpanMem_word32x8 [Layout fullProg] (lbl : Nat) (v : Int64) (bv : BitVec 256)
    (h1 : rodataProg[lbl + 1]? = some (.word 4 (.int64 v)) := by decide)
    (h2 : rodataProg[lbl + 2]? = some (.word 4 (.int64 v)) := by decide)
    (h3 : rodataProg[lbl + 3]? = some (.word 4 (.int64 v)) := by decide)
    (h4 : rodataProg[lbl + 4]? = some (.word 4 (.int64 v)) := by decide)
    (h5 : rodataProg[lbl + 5]? = some (.word 4 (.int64 v)) := by decide)
    (h6 : rodataProg[lbl + 6]? = some (.word 4 (.int64 v)) := by decide)
    (h7 : rodataProg[lbl + 7]? = some (.word 4 (.int64 v)) := by decide)
    (h8 : rodataProg[lbl + 8]? = some (.word 4 (.int64 v)) := by decide)
    (ha1 : rodataSpanBytes lbl 1 = some 0 := by decide)
    (ha2 : rodataSpanBytes lbl 2 = some 4 := by decide)
    (ha3 : rodataSpanBytes lbl 3 = some 8 := by decide)
    (ha4 : rodataSpanBytes lbl 4 = some 12 := by decide)
    (ha5 : rodataSpanBytes lbl 5 = some 16 := by decide)
    (ha6 : rodataSpanBytes lbl 6 = some 20 := by decide)
    (ha7 : rodataSpanBytes lbl 7 = some 24 := by decide)
    (ha8 : rodataSpanBytes lbl 8 = some 28 := by decide)
    (hbytes : Int.toBytes 32 bv.toInt =
      Int.toBytes 4 v.toInt ++ Int.toBytes 4 v.toInt ++ Int.toBytes 4 v.toInt ++ Int.toBytes 4 v.toInt ++
      Int.toBytes 4 v.toInt ++ Int.toBytes 4 v.toInt ++ Int.toBytes 4 v.toInt ++ Int.toBytes 4 v.toInt := by decide) :
    wordSpanMem fullProg (lbl + 1) 8 = Word256At (fullProg.toExecutable.addrOf lbl).toBitVec bv := by
  simp only [wordSpanMem, wordDirectiveMem,
    rodata_word_at h1, rodata_word_at h2, rodata_word_at h3, rodata_word_at h4,
    rodata_word_at h5, rodata_word_at h6, rodata_word_at h7, rodata_word_at h8,
    show lbl + 1 + 1 = lbl + 2 by omega, show lbl + 2 + 1 = lbl + 3 by omega,
    show lbl + 3 + 1 = lbl + 4 by omega, show lbl + 4 + 1 = lbl + 5 by omega,
    show lbl + 5 + 1 = lbl + 6 by omega, show lbl + 6 + 1 = lbl + 7 by omega,
    show lbl + 7 + 1 = lbl + 8 by omega,
    addrOf_rodata_zero ha1, addrOf_rodata_add ha2, addrOf_rodata_add ha3, addrOf_rodata_add ha4,
    addrOf_rodata_add ha5, addrOf_rodata_add ha6, addrOf_rodata_add ha7, addrOf_rodata_add ha8,
    Int64.toBitVec_add, Word256At]
  rw [hbytes]
  have h4len : (Int.toBytes 4 v.toInt).length = 4 := Int.toBytes_length 4 _
  repeat rw [List.append_assoc]
  repeat rw [eq_At_append_sep (by simp [h4len])]
  simp only [h4len, BitVec.add_assoc]
  rfl

private theorem wordSpanMem_lordc [WellFormedLayout fullProg] :
    wordSpanMem fullProg 43 3 = LordCAt (fullProg.toExecutable.addrOf 42).toBitVec := by
  simp only [wordSpanMem, wordDirectiveMem,
    rodata_word_at (i := 43) (d := .word 8 (.int64 1374695839762142861)) (by decide),
    rodata_word_at (i := 44) (d := .word 8 (.int64 (-6348401684107011963))) (by decide),
    rodata_word_at (i := 45) (d := .word 8 (.int64 4079331616924160544)) (by decide),
    addrOf_rodata_zero (i := 42) (n := 1) (by decide),
    addrOf_rodata_add (i := 42) (n := 2) (bytes := 8) (by decide),
    addrOf_rodata_add (i := 42) (n := 3) (bytes := 16) (by decide),
    LordCAt, nC0, nC1, nC2, Word64At, Int64.toBitVec_add, sep_assoc]
  rfl

private theorem wordSpanMem_lordk [WellFormedLayout fullProg] :
    wordSpanMem fullProg 47 1 = LordKAt (fullProg.toExecutable.addrOf 46).toBitVec := by
  simp only [wordSpanMem, wordDirectiveMem,
    rodata_word_at (i := 47) (d := .word 8 (.int64 7986114184663260229)) (by decide),
    addrOf_rodata_zero (i := 46) (n := 1) (by decide),
    LordKAt, nK_bv, Word64At]
  rfl

private theorem fullRodata_unfold [WellFormedLayout fullProg] :
    fullRodata =
      (LpolyAt (fullProg.toExecutable.addrOf 2).toBitVec ⋆
       LOne256At (fullProg.toExecutable.addrOf 10).toBitVec ⋆
       LTwo256At (fullProg.toExecutable.addrOf 19).toBitVec ⋆
       LONE_montAt (fullProg.toExecutable.addrOf 28).toBitVec ⋆
       LordAt (fullProg.toExecutable.addrOf 35).toBitVec ⋆
       LordCAt (fullProg.toExecutable.addrOf 42).toBitVec ⋆
       LordKAt (fullProg.toExecutable.addrOf 46).toBitVec) := by
  dsimp only [fullRodata, LpolyAt, LOne256At, LTwo256At, LONE_montAt, LordAt]
  rw [wordSpanMem_limbs6 2 Limbs6.Lpoly,
      wordSpanMem_word32x8 10 1 (broadcast8 1#32),
      wordSpanMem_word32x8 19 2 (broadcast8 2#32),
      wordSpanMem_limbs6 28 Limbs6.LONE_mont,
      wordSpanMem_limbs6 35 Limbs6.Lord,
      wordSpanMem_lordc, wordSpanMem_lordk]

theorem fullRodata_eq [WellFormedLayout fullProg] :
    let := fullProg.toExecutable.labels
    fullRodata =
      (LpolyAt (label! ".Lpoly").toBitVec ⋆
       LOne256At (label! ".LOne").toBitVec ⋆
       LTwo256At (label! ".LTwo").toBitVec ⋆
       LONE_montAt (label! ".LONE_mont").toBitVec ⋆
       LordAt (label! ".Lord").toBitVec ⋆
       LordCAt (label! ".LordC").toBitVec ⋆
       LordKAt (label! ".LordK").toBitVec) := by
  dsimp only
  rw [fullRodata_unfold,
      Labels.label!_of_label? label?_lpoly,
      Labels.label!_of_label? label?_lone,
      Labels.label!_of_label? label?_ltwo,
      Labels.label!_of_label? label?_lone_mont,
      Labels.label!_of_label? label?_lord,
      Labels.label!_of_label? label?_lordc,
      Labels.label!_of_label? label?_lordk]

private theorem lone_align_of_label! [WellFormedLayout fullProg] {n : Nat}
    (h : (let := fullProg.toExecutable.labels; (label! ".LOne").toBitVec.toNat % n = 0)) :
    (fullProg.toExecutable.addrOf 10).toBitVec.toNat % n = 0 := by
  dsimp only at h
  rwa [Labels.label!_of_label? label?_lone] at h

private theorem ltwo_align_of_lone_align [WellFormedLayout fullProg]
    (h : (fullProg.toExecutable.addrOf 10).toBitVec.toNat % 32 = 0) :
    (fullProg.toExecutable.addrOf 19).toBitVec.toNat % 32 = 0 := by
  rw [addrOf_rodata_add (i := 10) (n := 9) (bytes := 32) (by decide), Int64.toBitVec_add]
  exact aligned32_add h (by decide)

private theorem lone_mont_align_of_lone_align [WellFormedLayout fullProg]
    (h : (fullProg.toExecutable.addrOf 10).toBitVec.toNat % 16 = 0) :
    (fullProg.toExecutable.addrOf 28).toBitVec.toNat % 16 = 0 := by
  rw [addrOf_rodata_add (i := 10) (n := 18) (bytes := 64) (by decide), Int64.toBitVec_add]
  exact aligned16_add h (by decide)

private abbrev roRestLpoly [WellFormedLayout fullProg] : DataMem → Prop :=
  LOne256At (fullProg.toExecutable.addrOf 10).toBitVec ⋆
  LTwo256At (fullProg.toExecutable.addrOf 19).toBitVec ⋆
  LONE_montAt (fullProg.toExecutable.addrOf 28).toBitVec ⋆
  LordAt (fullProg.toExecutable.addrOf 35).toBitVec ⋆
  LordCAt (fullProg.toExecutable.addrOf 42).toBitVec ⋆
  LordKAt (fullProg.toExecutable.addrOf 46).toBitVec

private abbrev roRestOrd [WellFormedLayout fullProg] : DataMem → Prop :=
  LpolyAt (fullProg.toExecutable.addrOf 2).toBitVec ⋆
  LOne256At (fullProg.toExecutable.addrOf 10).toBitVec ⋆
  LTwo256At (fullProg.toExecutable.addrOf 19).toBitVec ⋆
  LONE_montAt (fullProg.toExecutable.addrOf 28).toBitVec

private abbrev roRestLOne128 [WellFormedLayout fullProg] : DataMem → Prop :=
  LpolyAt (fullProg.toExecutable.addrOf 2).toBitVec ⋆
  LOne128At ((fullProg.toExecutable.addrOf 10).toBitVec + 16#64) ⋆
  LTwo256At (fullProg.toExecutable.addrOf 19).toBitVec ⋆
  LONE_montAt (fullProg.toExecutable.addrOf 28).toBitVec ⋆
  LordAt (fullProg.toExecutable.addrOf 35).toBitVec ⋆
  LordCAt (fullProg.toExecutable.addrOf 42).toBitVec ⋆
  LordKAt (fullProg.toExecutable.addrOf 46).toBitVec

private abbrev roRestLOneLTwo [WellFormedLayout fullProg] : DataMem → Prop :=
  LpolyAt (fullProg.toExecutable.addrOf 2).toBitVec ⋆
  LONE_montAt (fullProg.toExecutable.addrOf 28).toBitVec ⋆
  LordAt (fullProg.toExecutable.addrOf 35).toBitVec ⋆
  LordCAt (fullProg.toExecutable.addrOf 42).toBitVec ⋆
  LordKAt (fullProg.toExecutable.addrOf 46).toBitVec

private abbrev roRestField [WellFormedLayout fullProg] : DataMem → Prop :=
  LOne256At (fullProg.toExecutable.addrOf 10).toBitVec ⋆
  LTwo256At (fullProg.toExecutable.addrOf 19).toBitVec ⋆
  LordAt (fullProg.toExecutable.addrOf 35).toBitVec ⋆
  LordCAt (fullProg.toExecutable.addrOf 42).toBitVec ⋆
  LordKAt (fullProg.toExecutable.addrOf 46).toBitVec

private theorem fullRodata_lpoly [WellFormedLayout fullProg] :
    fullRodata = (LpolyAt (fullProg.toExecutable.addrOf 2).toBitVec ⋆ roRestLpoly) := by
  dsimp only [roRestLpoly]; rw [fullRodata_unfold]; ac_rfl

private theorem fullRodata_ord [WellFormedLayout fullProg] :
    fullRodata = (OrdConstsAt (fullProg.toExecutable.addrOf 35).toBitVec
      (fullProg.toExecutable.addrOf 42).toBitVec (fullProg.toExecutable.addrOf 46).toBitVec ⋆ roRestOrd) := by
  dsimp only [OrdConstsAt, roRestOrd]; rw [fullRodata_unfold]; ac_rfl

private theorem fullRodata_lone128 [WellFormedLayout fullProg] :
    fullRodata = (LOne128At (fullProg.toExecutable.addrOf 10).toBitVec ⋆ roRestLOne128) := by
  dsimp only [roRestLOne128]
  rw [fullRodata_unfold, lOne256At_split]
  funext m
  exact propext ⟨fun h => by ecancel using h, fun h => by ecancel using h⟩

private theorem fullRodata_lone_ltwo [WellFormedLayout fullProg] :
    fullRodata = ((LOne256At (fullProg.toExecutable.addrOf 10).toBitVec ⋆
      LTwo256At (fullProg.toExecutable.addrOf 19).toBitVec) ⋆ roRestLOneLTwo) := by
  dsimp only [roRestLOneLTwo]; rw [fullRodata_unfold]; ac_rfl

private theorem fullRodata_field [WellFormedLayout fullProg] :
    fullRodata = ((LpolyAt (fullProg.toExecutable.addrOf 2).toBitVec ⋆
      LONE_montAt (fullProg.toExecutable.addrOf 28).toBitVec) ⋆ roRestField) := by
  dsimp only [roRestField]; rw [fullRodata_unfold]; ac_rfl

private theorem sysv_call_ro {n : Nat} {ra : Int64} {A B C IO P R : DataMem → Prop} {t : MachineData}
    (hro : A = B ⋆ C) (h : SysV.Call n (A ⋆ IO ⋆ R) ra t)
    (heq : (B ⋆ IO ⋆ (C ⋆ R)) = P := by simp only [sep_assoc]) :
    SysV.Call n P ra t := by
  subst heq
  rcases h with ⟨ha, hdf, hm⟩
  exact ⟨ha, hdf, by rw [hro] at hm; ecancel using hm⟩

private theorem sysv_ret_ro {n : Nat} {ra : Int64} {A B C IO P R : DataMem → Prop} {t st : MachineData}
    (hro : A = B ⋆ C) (h : SysV.Ret n P ra t st)
    (heq : P = (B ⋆ IO ⋆ (C ⋆ R)) := by simp only [sep_assoc]) :
    SysV.Ret n (A ⋆ IO ⋆ R) ra t st := by
  subst heq
  rcases h with ⟨hrsp, hdf, hsaved, hm⟩
  exact ⟨hrsp, hdf, hsaved, by rw [hro]; ecancel using hm⟩

private theorem link_call [WellFormedLayout fullProg] {entry : Label} {ra : Int64}
    {Pre Pre' : MachineData → Prop} {Post Post' : MachineData → MachineData → Prop}
    {hmem : entry ∈ Kraken.Program.labels fullProg}
    (hspec : CallSpec fullProg ra Pre' Post' (some entry) hmem)
    (hpre : ∀ t, Pre t → Pre' t)
    (hpost : ∀ t st, Post' t st → Post t st) :
    CallSpec fullProg ra Pre Post (some entry) hmem := fun t ht =>
  eventually_weaken _ _ _ _ (fun st ⟨hpc, h⟩ => ⟨hpc, hpost t st.data h⟩) (hspec t (hpre t ht))

local macro "link_ro" spec:term "," hro:term : tactic =>
  `(tactic| (
    refine link_call $spec ?_ ?_
    · intro _ h
      repeat (first | exact sysv_call_ro $hro h | rcases h with ⟨h1, h⟩; refine ⟨h1, ?_⟩)
    · intro _ _ h
      first
      | exact sysv_ret_ro $hro h
      | (rcases h with ⟨res, h⟩
         refine ⟨res, ?_⟩
         repeat (first | exact sysv_ret_ro $hro h | rcases h with ⟨h1, h⟩; refine ⟨h1, ?_⟩))))

local macro "link_ro_align" spec:term "," hro:term "," halign:term : tactic =>
  `(tactic| (
    refine link_call $spec ?_ ?_
    · rintro _ ⟨h1, h2, h⟩
      refine ⟨h1, h2, ?_⟩
      first
      | (rcases h with ⟨h3, hc⟩; exact ⟨h3, $halign, sysv_call_ro $hro hc⟩)
      | (rcases h with ⟨h3, h4, hc⟩; exact ⟨h3, h4, $halign, sysv_call_ro $hro hc⟩)
    · rintro _ _ ⟨res, hr, hret⟩
      exact ⟨res, hr, sysv_ret_ro $hro hret⟩))

theorem ecp_nistz384_neg_spec [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧
        SysV.Call 16 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧ res.toFpMont = -a.toFpMont ∧
        SysV.Ret 16 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_neg" (mem_labels_of_hasSlice fullSlices.hk_neg rfl) := by
  link_ro (callSpec_of_slice fullSlices.hk_neg
    (FieldAddSub.ecp_nistz384_neg_spec _ a old _ ra (roRestLpoly ⋆ R) label?_lpoly)), fullRodata_lpoly

theorem ecp_nistz384_neg_inplace_spec [WellFormedLayout fullProg]
    (a : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 16 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧ res.toFpMont = -a.toFpMont ∧
        SysV.Ret 16 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_neg" (mem_labels_of_hasSlice fullSlices.hk_neg rfl) := by
  link_ro (callSpec_of_slice fullSlices.hk_neg
    (FieldAddSub.ecp_nistz384_neg_inplace_spec _ a _ ra (roRestLpoly ⋆ R) label?_lpoly)), fullRodata_lpoly

theorem ecp_nistz384_mul_mont_nohw_spec [WellFormedLayout fullProg]
    (a b old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ b.Canonical ∧
        SysV.Call 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_nohw" (mem_labels_of_hasSlice fullSlices.hk_mul_nohw rfl) := by
  link_ro (callSpec_of_split fullSlices.hk_mul_nohw fullSlices.hk_mul_q rfl
    fun pre post [WellFormedLayout _] hk_q hmem_q hlpoly _ =>
      FieldMulMontNohw.ecp_nistz384_mul_mont_nohw_spec _ pre post a b old _ ra (roRestLpoly ⋆ R) hmem_q rfl
        (fun ra' R' => hk_q (FieldMulMontNohw.mul_montq_spec _ a b old _ ra' R' hlpoly))),
    fullRodata_lpoly

theorem ecp_nistz384_mul_mont_nohw_inplace_a_spec [WellFormedLayout fullProg]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 112 (fullRodata ⋆ (Limbs6At t.regs.rdi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ (Limbs6At t.regs.rdi.toBitVec res ⋆
          Limbs6At t.regs.rdx.toBitVec b) ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_nohw" (mem_labels_of_hasSlice fullSlices.hk_mul_nohw rfl) := by
  link_ro (callSpec_of_split fullSlices.hk_mul_nohw fullSlices.hk_mul_q rfl
    fun pre post [WellFormedLayout _] hk_q hmem_q hlpoly _ =>
      FieldMulMontNohw.ecp_nistz384_mul_mont_nohw_inplace_a_spec _ pre post a b _ ra (roRestLpoly ⋆ R) hmem_q rfl
        (fun ra' R' => hk_q (FieldMulMontNohw.mul_montq_inplace_a_spec _ a b _ ra' R' hlpoly))),
    fullRodata_lpoly

theorem ecp_nistz384_mul_mont_nohw_inplace_b_spec [WellFormedLayout fullProg]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec b) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_nohw" (mem_labels_of_hasSlice fullSlices.hk_mul_nohw rfl) := by
  link_ro (callSpec_of_split fullSlices.hk_mul_nohw fullSlices.hk_mul_q rfl
    fun pre post [WellFormedLayout _] hk_q hmem_q hlpoly _ =>
      FieldMulMontNohw.ecp_nistz384_mul_mont_nohw_inplace_b_spec _ pre post a b _ ra (roRestLpoly ⋆ R) hmem_q rfl
        (fun ra' R' => hk_q (FieldMulMontNohw.mul_montq_inplace_b_spec _ a b _ ra' R' hlpoly))),
    fullRodata_lpoly

theorem ecp_nistz384_mul_mont_nohw_alias_ab_spec [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_nohw" (mem_labels_of_hasSlice fullSlices.hk_mul_nohw rfl) := by
  link_ro (callSpec_of_split fullSlices.hk_mul_nohw fullSlices.hk_mul_q rfl
    fun pre post [WellFormedLayout _] hk_q hmem_q hlpoly _ =>
      FieldMulMontNohw.ecp_nistz384_mul_mont_nohw_alias_ab_spec _ pre post a old _ ra (roRestLpoly ⋆ R) hmem_q rfl
        (fun ra' R' => hk_q (FieldMulMontNohw.mul_montq_alias_ab_spec _ a old _ ra' R' hlpoly))),
    fullRodata_lpoly

theorem ecp_nistz384_mul_mont_nohw_inplace_ab_spec [WellFormedLayout fullProg]
    (a : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 112 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_nohw" (mem_labels_of_hasSlice fullSlices.hk_mul_nohw rfl) := by
  link_ro (callSpec_of_split fullSlices.hk_mul_nohw fullSlices.hk_mul_q rfl
    fun pre post [WellFormedLayout _] hk_q hmem_q hlpoly _ =>
      FieldMulMontNohw.ecp_nistz384_mul_mont_nohw_inplace_ab_spec _ pre post a _ ra (roRestLpoly ⋆ R) hmem_q rfl
        (fun ra' R' => hk_q (FieldMulMontNohw.mul_montq_inplace_ab_spec _ a _ ra' R' hlpoly))),
    fullRodata_lpoly

theorem ecp_nistz384_mul_mont_adx_spec [WellFormedLayout fullProg]
    (a b old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ b.Canonical ∧
        SysV.Call 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_adx" (mem_labels_of_hasSlice fullSlices.hk_mul_adx rfl) := by
  link_ro (callSpec_of_split fullSlices.hk_mul_adx fullSlices.hk_mul_x rfl
    fun pre post [WellFormedLayout _] hk_x hmem_x hlpoly _ =>
      FieldMulMontADX.ecp_nistz384_mul_mont_adx_spec _ pre post a b old _ ra (roRestLpoly ⋆ R) hmem_x rfl
        (fun ra' R' => hk_x (FieldMulMontADX.mul_montx_spec _ a b old _ ra' R' hlpoly))),
    fullRodata_lpoly

theorem ecp_nistz384_mul_mont_adx_inplace_a_spec [WellFormedLayout fullProg]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 112 (fullRodata ⋆ (Limbs6At t.regs.rdi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ (Limbs6At t.regs.rdi.toBitVec res ⋆
          Limbs6At t.regs.rdx.toBitVec b) ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_adx" (mem_labels_of_hasSlice fullSlices.hk_mul_adx rfl) := by
  link_ro (callSpec_of_split fullSlices.hk_mul_adx fullSlices.hk_mul_x rfl
    fun pre post [WellFormedLayout _] hk_x hmem_x hlpoly _ =>
      FieldMulMontADX.ecp_nistz384_mul_mont_adx_inplace_a_spec _ pre post a b _ ra (roRestLpoly ⋆ R) hmem_x rfl
        (fun ra' R' => hk_x (FieldMulMontADX.mul_montx_inplace_a_spec _ a b _ ra' R' hlpoly))),
    fullRodata_lpoly

theorem ecp_nistz384_mul_mont_adx_inplace_b_spec [WellFormedLayout fullProg]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec b) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_adx" (mem_labels_of_hasSlice fullSlices.hk_mul_adx rfl) := by
  link_ro (callSpec_of_split fullSlices.hk_mul_adx fullSlices.hk_mul_x rfl
    fun pre post [WellFormedLayout _] hk_x hmem_x hlpoly _ =>
      FieldMulMontADX.ecp_nistz384_mul_mont_adx_inplace_b_spec _ pre post a b _ ra (roRestLpoly ⋆ R) hmem_x rfl
        (fun ra' R' => hk_x (FieldMulMontADX.mul_montx_inplace_b_spec _ a b _ ra' R' hlpoly))),
    fullRodata_lpoly

theorem ecp_nistz384_mul_mont_adx_alias_ab_spec [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_adx" (mem_labels_of_hasSlice fullSlices.hk_mul_adx rfl) := by
  link_ro (callSpec_of_split fullSlices.hk_mul_adx fullSlices.hk_mul_x rfl
    fun pre post [WellFormedLayout _] hk_x hmem_x hlpoly _ =>
      FieldMulMontADX.ecp_nistz384_mul_mont_adx_alias_ab_spec _ pre post a old _ ra (roRestLpoly ⋆ R) hmem_x rfl
        (fun ra' R' => hk_x (FieldMulMontADX.mul_montx_alias_ab_spec _ a old _ ra' R' hlpoly))),
    fullRodata_lpoly

theorem ecp_nistz384_mul_mont_adx_inplace_ab_spec [WellFormedLayout fullProg]
    (a : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 112 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_mul_mont_adx" (mem_labels_of_hasSlice fullSlices.hk_mul_adx rfl) := by
  link_ro (callSpec_of_split fullSlices.hk_mul_adx fullSlices.hk_mul_x rfl
    fun pre post [WellFormedLayout _] hk_x hmem_x hlpoly _ =>
      FieldMulMontADX.ecp_nistz384_mul_mont_adx_inplace_ab_spec _ pre post a _ ra (roRestLpoly ⋆ R) hmem_x rfl
        (fun ra' R' => hk_x (FieldMulMontADX.mul_montx_inplace_ab_spec _ a _ ra' R' hlpoly))),
    fullRodata_lpoly

theorem ecp_nistz384_sqr_mont_nohw_spec [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧
        SysV.Call 160 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 160 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_sqr_mont_nohw" (mem_labels_of_hasSlice fullSlices.hk_sqr_nohw rfl) := by
  link_ro (callSpec_of_split fullSlices.hk_sqr_nohw fullSlices.hk_sqr_q rfl
    fun pre post [WellFormedLayout _] hk_q hmem_q hlpoly _ =>
      FieldSqrMontNohw.ecp_nistz384_sqr_mont_nohw_spec _ pre post a old _ ra (roRestLpoly ⋆ R) hmem_q rfl
        (fun ra' R' => hk_q (FieldSqrMontNohw.sqr_montq_spec _ a old _ ra' R' hlpoly))),
    fullRodata_lpoly

theorem ecp_nistz384_sqr_mont_nohw_inplace_spec [WellFormedLayout fullProg]
    (a : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 160 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 160 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_sqr_mont_nohw" (mem_labels_of_hasSlice fullSlices.hk_sqr_nohw rfl) := by
  link_ro (callSpec_of_split fullSlices.hk_sqr_nohw fullSlices.hk_sqr_q rfl
    fun pre post [WellFormedLayout _] hk_q hmem_q hlpoly _ =>
      FieldSqrMontNohw.ecp_nistz384_sqr_mont_nohw_inplace_spec _ pre post a _ ra (roRestLpoly ⋆ R) hmem_q rfl
        (fun ra' R' => hk_q (FieldSqrMontNohw.sqr_montq_spec _ a a _ ra' R' hlpoly))),
    fullRodata_lpoly

theorem ecp_nistz384_sqr_mont_adx_spec [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧
        SysV.Call 160 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 160 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_sqr_mont_adx" (mem_labels_of_hasSlice fullSlices.hk_sqr_adx rfl) := by
  link_ro (callSpec_of_split fullSlices.hk_sqr_adx fullSlices.hk_sqr_x rfl
    fun pre post [WellFormedLayout _] hk_x hmem_x hlpoly _ =>
      FieldSqrMontADX.ecp_nistz384_sqr_mont_adx_spec _ pre post a old _ ra (roRestLpoly ⋆ R) hmem_x rfl
        (fun ra' R' => hk_x (FieldSqrMontADX.sqr_montx_spec _ a old _ ra' R' hlpoly))),
    fullRodata_lpoly

theorem ecp_nistz384_sqr_mont_adx_inplace_spec [WellFormedLayout fullProg]
    (a : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 160 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 160 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_sqr_mont_adx" (mem_labels_of_hasSlice fullSlices.hk_sqr_adx rfl) := by
  link_ro (callSpec_of_split fullSlices.hk_sqr_adx fullSlices.hk_sqr_x rfl
    fun pre post [WellFormedLayout _] hk_x hmem_x hlpoly _ =>
      FieldSqrMontADX.ecp_nistz384_sqr_mont_adx_inplace_spec _ pre post a _ ra (roRestLpoly ⋆ R) hmem_x rfl
        (fun ra' R' => hk_x (FieldSqrMontADX.sqr_montx_spec _ a a _ ra' R' hlpoly))),
    fullRodata_lpoly

theorem ecp_nistz384_ord_mul_mont_nohw_spec [WellFormedLayout fullProg]
    (a b old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧
        SysV.Call 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_nohw" (mem_labels_of_hasSlice fullSlices.hk_ord_mul_q rfl) := by
  link_ro (callSpec_of_slice fullSlices.hk_ord_mul_q
    (OrdMulMontNohw.ecp_nistz384_ord_mul_mont_nohw_spec _ a b old _ _ _ ra (roRestOrd ⋆ R)
      label?_lord label?_lordc label?_lordk)), fullRodata_ord

theorem ecp_nistz384_ord_mul_mont_nohw_inplace_a_spec [WellFormedLayout fullProg]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 48 (fullRodata ⋆ (Limbs6At t.regs.rdi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ (Limbs6At t.regs.rdi.toBitVec res ⋆
          Limbs6At t.regs.rdx.toBitVec b) ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_nohw" (mem_labels_of_hasSlice fullSlices.hk_ord_mul_q rfl) := by
  link_ro (callSpec_of_slice fullSlices.hk_ord_mul_q
    (OrdMulMontNohw.ecp_nistz384_ord_mul_mont_nohw_inplace_a_spec _ a b _ _ _ ra (roRestOrd ⋆ R)
      label?_lord label?_lordc label?_lordk)), fullRodata_ord

theorem ecp_nistz384_ord_mul_mont_nohw_inplace_b_spec [WellFormedLayout fullProg]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec b) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_nohw" (mem_labels_of_hasSlice fullSlices.hk_ord_mul_q rfl) := by
  link_ro (callSpec_of_slice fullSlices.hk_ord_mul_q
    (OrdMulMontNohw.ecp_nistz384_ord_mul_mont_nohw_inplace_b_spec _ a b _ _ _ ra (roRestOrd ⋆ R)
      label?_lord label?_lordc label?_lordk)), fullRodata_ord

theorem ecp_nistz384_ord_mul_mont_nohw_alias_ab_spec [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.CanonicalOrd ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * a.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_nohw" (mem_labels_of_hasSlice fullSlices.hk_ord_mul_q rfl) := by
  link_ro (callSpec_of_slice fullSlices.hk_ord_mul_q
    (OrdMulMontNohw.ecp_nistz384_ord_mul_mont_nohw_alias_ab_spec _ a old _ _ _ ra (roRestOrd ⋆ R)
      label?_lord label?_lordc label?_lordk)), fullRodata_ord

theorem ecp_nistz384_ord_mul_mont_nohw_inplace_ab_spec [WellFormedLayout fullProg]
    (a : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * a.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_nohw" (mem_labels_of_hasSlice fullSlices.hk_ord_mul_q rfl) := by
  link_ro (callSpec_of_slice fullSlices.hk_ord_mul_q
    (OrdMulMontNohw.ecp_nistz384_ord_mul_mont_nohw_inplace_ab_spec _ a _ _ _ ra (roRestOrd ⋆ R)
      label?_lord label?_lordc label?_lordk)), fullRodata_ord

theorem ecp_nistz384_ord_mul_mont_adx_spec [WellFormedLayout fullProg]
    (a b old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧
        SysV.Call 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_adx" (mem_labels_of_hasSlice fullSlices.hk_ord_mul_x rfl) := by
  link_ro (callSpec_of_slice fullSlices.hk_ord_mul_x
    (OrdMulMontADX.ecp_nistz384_ord_mul_mont_adx_spec _ a b old _ _ _ ra (roRestOrd ⋆ R)
      label?_lord label?_lordc label?_lordk)), fullRodata_ord

theorem ecp_nistz384_ord_mul_mont_adx_inplace_a_spec [WellFormedLayout fullProg]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 48 (fullRodata ⋆ (Limbs6At t.regs.rdi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ (Limbs6At t.regs.rdi.toBitVec res ⋆
          Limbs6At t.regs.rdx.toBitVec b) ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_adx" (mem_labels_of_hasSlice fullSlices.hk_ord_mul_x rfl) := by
  link_ro (callSpec_of_slice fullSlices.hk_ord_mul_x
    (OrdMulMontADX.ecp_nistz384_ord_mul_mont_adx_inplace_a_spec _ a b _ _ _ ra (roRestOrd ⋆ R)
      label?_lord label?_lordc label?_lordk)), fullRodata_ord

theorem ecp_nistz384_ord_mul_mont_adx_inplace_b_spec [WellFormedLayout fullProg]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec b) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_adx" (mem_labels_of_hasSlice fullSlices.hk_ord_mul_x rfl) := by
  link_ro (callSpec_of_slice fullSlices.hk_ord_mul_x
    (OrdMulMontADX.ecp_nistz384_ord_mul_mont_adx_inplace_b_spec _ a b _ _ _ ra (roRestOrd ⋆ R)
      label?_lord label?_lordc label?_lordk)), fullRodata_ord

theorem ecp_nistz384_ord_mul_mont_adx_alias_ab_spec [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.CanonicalOrd ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * a.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_adx" (mem_labels_of_hasSlice fullSlices.hk_ord_mul_x rfl) := by
  link_ro (callSpec_of_slice fullSlices.hk_ord_mul_x
    (OrdMulMontADX.ecp_nistz384_ord_mul_mont_adx_alias_ab_spec _ a old _ _ _ ra (roRestOrd ⋆ R)
      label?_lord label?_lordc label?_lordk)), fullRodata_ord

theorem ecp_nistz384_ord_mul_mont_adx_inplace_ab_spec [WellFormedLayout fullProg]
    (a : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => a.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * a.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_ord_mul_mont_adx" (mem_labels_of_hasSlice fullSlices.hk_ord_mul_x rfl) := by
  link_ro (callSpec_of_slice fullSlices.hk_ord_mul_x
    (OrdMulMontADX.ecp_nistz384_ord_mul_mont_adx_inplace_ab_spec _ a _ _ _ ra (roRestOrd ⋆ R)
      label?_lord label?_lordc label?_lordk)), fullRodata_ord

theorem ecp_nistz384_ord_sqr_mont_nohw_spec [WellFormedLayout fullProg]
    (a old : Limbs6) (rep : ℕ) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => 1 ≤ rep ∧ rep < 2 ^ 64 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 rep ∧
        a.CanonicalOrd ∧
        SysV.Call 152 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
        SysV.Ret 152 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_ord_sqr_mont_nohw" (mem_labels_of_hasSlice fullSlices.hk_ord_sqr_q rfl) := by
  link_ro (callSpec_of_slice_sub fullSlices.hk_ord_sqr_q fun hL =>
    OrdSqrMontNohw.ecp_nistz384_ord_sqr_mont_nohw_spec _ hL a old rep _ _ _ ra (roRestOrd ⋆ R)
      label?_lord label?_lordc label?_lordk), fullRodata_ord

theorem ecp_nistz384_ord_sqr_mont_nohw_inplace_spec [WellFormedLayout fullProg]
    (a : Limbs6) (rep : ℕ) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => 1 ≤ rep ∧ rep < 2 ^ 64 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 rep ∧
        a.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 152 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
        SysV.Ret 152 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_ord_sqr_mont_nohw" (mem_labels_of_hasSlice fullSlices.hk_ord_sqr_q rfl) := by
  link_ro (callSpec_of_slice_sub fullSlices.hk_ord_sqr_q fun hL =>
    OrdSqrMontNohw.ecp_nistz384_ord_sqr_mont_nohw_inplace_spec _ hL a rep _ _ _ ra (roRestOrd ⋆ R)
      label?_lord label?_lordc label?_lordk), fullRodata_ord

theorem ecp_nistz384_ord_sqr_mont_adx_spec [WellFormedLayout fullProg]
    (a old : Limbs6) (rep : ℕ) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => 1 ≤ rep ∧ rep < 2 ^ 64 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 rep ∧
        a.CanonicalOrd ∧
        SysV.Call 152 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
        SysV.Ret 152 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_ord_sqr_mont_adx" (mem_labels_of_hasSlice fullSlices.hk_ord_sqr_x rfl) := by
  link_ro (callSpec_of_slice_sub fullSlices.hk_ord_sqr_x fun hL =>
    OrdSqrMontADX.ecp_nistz384_ord_sqr_mont_adx_spec _ hL a old rep _ _ _ ra (roRestOrd ⋆ R)
      label?_lord label?_lordc label?_lordk), fullRodata_ord

theorem ecp_nistz384_ord_sqr_mont_adx_inplace_spec [WellFormedLayout fullProg]
    (a : Limbs6) (rep : ℕ) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => 1 ≤ rep ∧ rep < 2 ^ 64 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 rep ∧
        a.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 152 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
        SysV.Ret 152 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_ord_sqr_mont_adx" (mem_labels_of_hasSlice fullSlices.hk_ord_sqr_x rfl) := by
  link_ro (callSpec_of_slice_sub fullSlices.hk_ord_sqr_x fun hL =>
    OrdSqrMontADX.ecp_nistz384_ord_sqr_mont_adx_inplace_spec _ hL a rep _ _ _ ra (roRestOrd ⋆ R)
      label?_lord label?_lordc label?_lordk), fullRodata_ord

theorem ecp_nistz384_select_w5_nohw_spec [WellFormedLayout fullProg]
    (tbl : List RawJacobianPoint) (old : RawJacobianPoint) (ra : Int64) (R : DataMem → Prop)
    (hlone_align : (let := fullProg.toExecutable.labels; (label! ".LOne").toBitVec.toNat % 16 = 0)) :
    CallSpec fullProg ra
      (fun t => tbl.length = 16 ∧ t.regs.rsi.toBitVec.toNat % 16 = 0 ∧
        SysV.Call 0 (fullRodata ⋆ (JacTableAt t.regs.rsi.toBitVec tbl ⋆
          JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.rdx.toBitVec.take 32).toNat
        SysV.Ret 0 (fullRodata ⋆ (JacTableAt t.regs.rsi.toBitVec tbl ⋆
          JacAt t.regs.rdi.toBitVec (select1 .zero tbl idx)) ⋆ R) ra t st)
      "ecp_nistz384_select_w5_nohw" (mem_labels_of_hasSlice fullSlices.hk_w5_nohw rfl) := by
  link_ro (callSpec_of_slice_sub fullSlices.hk_w5_nohw fun hL =>
    SelectW5.ecp_nistz384_select_w5_nohw_spec _ hL tbl old _ ra (roRestLOne128 ⋆ R)
      label?_lone (lone_align_of_label! hlone_align)), fullRodata_lone128

theorem ecp_nistz384_select_w5_avx2_spec [WellFormedLayout fullProg]
    (tbl : List RawJacobianPoint) (old : RawJacobianPoint) (ra : Int64) (R : DataMem → Prop)
    (hlone_align : (let := fullProg.toExecutable.labels; (label! ".LOne").toBitVec.toNat % 32 = 0)) :
    CallSpec fullProg ra
      (fun t => tbl.length = 16 ∧
        SysV.Call 0 (fullRodata ⋆ (JacTableAt t.regs.rsi.toBitVec tbl ⋆
          JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.rdx.toBitVec.take 32).toNat
        SysV.Ret 0 (fullRodata ⋆ (JacTableAt t.regs.rsi.toBitVec tbl ⋆
          JacAt t.regs.rdi.toBitVec (select1 .zero tbl idx)) ⋆ R) ra t st)
      "ecp_nistz384_select_w5_avx2" (mem_labels_of_hasSlice fullSlices.hk_w5_avx2 rfl) := by
  link_ro (callSpec_of_slice_sub fullSlices.hk_w5_avx2 fun hL =>
    SelectW5.ecp_nistz384_select_w5_avx2_spec _ hL tbl old _ _ ra (roRestLOneLTwo ⋆ R)
      label?_lone label?_ltwo (lone_align_of_label! hlone_align)
      (ltwo_align_of_lone_align (lone_align_of_label! hlone_align))), fullRodata_lone_ltwo

theorem ecp_nistz384_select_w6_nohw_spec [WellFormedLayout fullProg]
    (tbl : List RawAffinePoint) (old : RawAffinePoint) (ra : Int64) (R : DataMem → Prop)
    (hlone_align : (let := fullProg.toExecutable.labels; (label! ".LOne").toBitVec.toNat % 16 = 0)) :
    CallSpec fullProg ra
      (fun t => tbl.length = 32 ∧ t.regs.rsi.toBitVec.toNat % 16 = 0 ∧
        SysV.Call 0 (fullRodata ⋆ (AffTableAt t.regs.rsi.toBitVec tbl ⋆
          AffAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.rdx.toBitVec.take 32).toNat
        SysV.Ret 0 (fullRodata ⋆ (AffTableAt t.regs.rsi.toBitVec tbl ⋆
          AffAt t.regs.rdi.toBitVec (select1 .zero tbl idx)) ⋆ R) ra t st)
      "ecp_nistz384_select_w6_nohw" (mem_labels_of_hasSlice fullSlices.hk_w6_nohw rfl) := by
  link_ro (callSpec_of_slice_sub fullSlices.hk_w6_nohw fun hL =>
    SelectW6.ecp_nistz384_select_w6_nohw_spec _ hL tbl old _ ra (roRestLOne128 ⋆ R)
      label?_lone (lone_align_of_label! hlone_align)), fullRodata_lone128

theorem ecp_nistz384_select_w6_avx2_spec [WellFormedLayout fullProg]
    (tbl : List RawAffinePoint) (old : RawAffinePoint) (ra : Int64) (R : DataMem → Prop)
    (hlone_align : (let := fullProg.toExecutable.labels; (label! ".LOne").toBitVec.toNat % 32 = 0)) :
    CallSpec fullProg ra
      (fun t => tbl.length = 32 ∧ t.regs.rsi.toBitVec.toNat % 32 = 0 ∧
        SysV.Call 0 (fullRodata ⋆ (AffTableAt t.regs.rsi.toBitVec tbl ⋆
          AffAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.rdx.toBitVec.take 32).toNat
        SysV.Ret 0 (fullRodata ⋆ (AffTableAt t.regs.rsi.toBitVec tbl ⋆
          AffAt t.regs.rdi.toBitVec (select1 .zero tbl idx)) ⋆ R) ra t st)
      "ecp_nistz384_select_w6_avx2" (mem_labels_of_hasSlice fullSlices.hk_w6_avx2 rfl) := by
  link_ro (callSpec_of_slice_sub fullSlices.hk_w6_avx2 fun hL =>
    SelectW6.ecp_nistz384_select_w6_avx2_spec _ hL tbl old _ _ ra (roRestLOneLTwo ⋆ R)
      label?_lone label?_ltwo (lone_align_of_label! hlone_align)
      (ltwo_align_of_lone_align (lone_align_of_label! hlone_align))), fullRodata_lone_ltwo

theorem ecp_nistz384_point_double_nohw_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧
        SysV.Call 400 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 400 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_point_double_nohw" (mem_labels_of_hasSlice fullSlices.hk_dbl_q rfl) := by
  link_ro (PointDouble.ecp_nistz384_point_double_nohw_spec fullSlices.hk_dbl_q.choose_spec fullFieldOpsNohw
    raw1 old P ra (roRestField ⋆ R)), fullRodata_field

theorem ecp_nistz384_point_double_nohw_inplace_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 400 (fullRodata ⋆ JacAt t.regs.rdi.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 400 (fullRodata ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_double_nohw" (mem_labels_of_hasSlice fullSlices.hk_dbl_q rfl) := by
  link_ro (PointDouble.ecp_nistz384_point_double_nohw_inplace_spec fullSlices.hk_dbl_q.choose_spec fullFieldOpsNohw
    raw1 P ra (roRestField ⋆ R)), fullRodata_field

theorem ecp_nistz384_point_double_adx_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧
        SysV.Call 400 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 400 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_point_double_adx" (mem_labels_of_hasSlice fullSlices.hk_dbl_x rfl) := by
  link_ro (PointDouble.ecp_nistz384_point_double_adx_spec fullSlices.hk_dbl_x.choose_spec fullFieldOpsAdx
    raw1 old P ra (roRestField ⋆ R)), fullRodata_field

theorem ecp_nistz384_point_double_adx_inplace_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 400 (fullRodata ⋆ JacAt t.regs.rdi.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 400 (fullRodata ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_double_adx" (mem_labels_of_hasSlice fullSlices.hk_dbl_x rfl) := by
  link_ro (PointDouble.ecp_nistz384_point_double_adx_inplace_spec fullSlices.hk_dbl_x.choose_spec fullFieldOpsAdx
    raw1 P ra (roRestField ⋆ R)), fullRodata_field

theorem ecp_nistz384_point_add_affine_nohw_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (ra : Int64) (R : DataMem → Prop)
    (hlone_align : (let := fullProg.toExecutable.labels; (label! ".LOne").toBitVec.toNat % 16 = 0)) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        SysV.Call 880 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          AffAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q.toJacobian) ∧
        SysV.Ret 880 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          AffAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_point_add_affine_nohw" (mem_labels_of_hasSlice fullSlices.hk_paff_q rfl) := by
  link_ro_align (PointAddAffine.ecp_nistz384_point_add_affine_nohw_spec fullSlices.hk_paff_q.choose_spec
    fullFieldOpsNohw.toAffineFieldOps raw1 old raw2 P Q ra (roRestField ⋆ R)), fullRodata_field,
    lone_mont_align_of_lone_align (lone_align_of_label! hlone_align)

theorem ecp_nistz384_point_add_affine_nohw_inplace_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (ra : Int64) (R : DataMem → Prop)
    (hlone_align : (let := fullProg.toExecutable.labels; (label! ".LOne").toBitVec.toNat % 16 = 0)) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        SysV.Call 880 (fullRodata ⋆ (JacAt t.regs.rdi.toBitVec raw1 ⋆
          AffAt t.regs.rdx.toBitVec raw2) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q.toJacobian) ∧
        SysV.Ret 880 (fullRodata ⋆ (JacAt t.regs.rdi.toBitVec res ⋆
          AffAt t.regs.rdx.toBitVec raw2) ⋆ R) ra t st)
      "ecp_nistz384_point_add_affine_nohw" (mem_labels_of_hasSlice fullSlices.hk_paff_q rfl) := by
  link_ro_align (PointAddAffine.ecp_nistz384_point_add_affine_nohw_inplace_spec fullSlices.hk_paff_q.choose_spec
    fullFieldOpsNohw.toAffineFieldOps raw1 raw2 P Q ra (roRestField ⋆ R)), fullRodata_field,
    lone_mont_align_of_lone_align (lone_align_of_label! hlone_align)

theorem ecp_nistz384_point_add_affine_adx_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (ra : Int64) (R : DataMem → Prop)
    (hlone_align : (let := fullProg.toExecutable.labels; (label! ".LOne").toBitVec.toNat % 16 = 0)) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        SysV.Call 880 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          AffAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q.toJacobian) ∧
        SysV.Ret 880 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          AffAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_point_add_affine_adx" (mem_labels_of_hasSlice fullSlices.hk_paff_x rfl) := by
  link_ro_align (PointAddAffine.ecp_nistz384_point_add_affine_adx_spec fullSlices.hk_paff_x.choose_spec
    fullFieldOpsAdx.toAffineFieldOps raw1 old raw2 P Q ra (roRestField ⋆ R)), fullRodata_field,
    lone_mont_align_of_lone_align (lone_align_of_label! hlone_align)

theorem ecp_nistz384_point_add_affine_adx_inplace_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (ra : Int64) (R : DataMem → Prop)
    (hlone_align : (let := fullProg.toExecutable.labels; (label! ".LOne").toBitVec.toNat % 16 = 0)) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        SysV.Call 880 (fullRodata ⋆ (JacAt t.regs.rdi.toBitVec raw1 ⋆
          AffAt t.regs.rdx.toBitVec raw2) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q.toJacobian) ∧
        SysV.Ret 880 (fullRodata ⋆ (JacAt t.regs.rdi.toBitVec res ⋆
          AffAt t.regs.rdx.toBitVec raw2) ⋆ R) ra t st)
      "ecp_nistz384_point_add_affine_adx" (mem_labels_of_hasSlice fullSlices.hk_paff_x rfl) := by
  link_ro_align (PointAddAffine.ecp_nistz384_point_add_affine_adx_inplace_spec fullSlices.hk_paff_x.choose_spec
    fullFieldOpsAdx.toAffineFieldOps raw1 raw2 P Q ra (roRestField ⋆ R)), fullRodata_field,
    lone_mont_align_of_lone_align (lone_align_of_label! hlone_align)

theorem ecp_nistz384_point_add_nohw_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 raw2 old : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧
        SysV.Call 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_point_add_nohw" (mem_labels_of_hasSlice fullSlices.hk_padd_q rfl) := by
  link_ro (PointAdd.ecp_nistz384_point_add_nohw_spec fullSlices.hk_padd_q.choose_spec
    fullSlices.hk_dbl_q.choose_spec fullFieldOpsNohw raw1 raw2 old P Q ra (roRestField ⋆ R)), fullRodata_field

theorem ecp_nistz384_point_add_nohw_inplace_a_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 1024 (fullRodata ⋆ (JacAt t.regs.rdi.toBitVec raw1 ⋆
          JacAt t.regs.rdx.toBitVec raw2) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (fullRodata ⋆ (JacAt t.regs.rdi.toBitVec res ⋆
          JacAt t.regs.rdx.toBitVec raw2) ⋆ R) ra t st)
      "ecp_nistz384_point_add_nohw" (mem_labels_of_hasSlice fullSlices.hk_padd_q rfl) := by
  link_ro (PointAdd.ecp_nistz384_point_add_nohw_inplace_a_spec fullSlices.hk_padd_q.choose_spec
    fullSlices.hk_dbl_q.choose_spec fullFieldOpsNohw raw1 raw2 P Q ra (roRestField ⋆ R)), fullRodata_field

theorem ecp_nistz384_point_add_nohw_inplace_b_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec raw2) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_point_add_nohw" (mem_labels_of_hasSlice fullSlices.hk_padd_q rfl) := by
  link_ro (PointAdd.ecp_nistz384_point_add_nohw_inplace_b_spec fullSlices.hk_padd_q.choose_spec
    fullSlices.hk_dbl_q.choose_spec fullFieldOpsNohw raw1 raw2 P Q ra (roRestField ⋆ R)), fullRodata_field

theorem ecp_nistz384_point_add_nohw_alias_ab_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_point_add_nohw" (mem_labels_of_hasSlice fullSlices.hk_padd_q rfl) := by
  link_ro (PointAdd.ecp_nistz384_point_add_nohw_alias_ab_spec fullSlices.hk_padd_q.choose_spec
    fullSlices.hk_dbl_q.choose_spec fullFieldOpsNohw raw1 old P ra (roRestField ⋆ R)), fullRodata_field

theorem ecp_nistz384_point_add_nohw_inplace_ab_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (fullRodata ⋆ JacAt t.regs.rdi.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (fullRodata ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_nohw" (mem_labels_of_hasSlice fullSlices.hk_padd_q rfl) := by
  link_ro (PointAdd.ecp_nistz384_point_add_nohw_inplace_ab_spec fullSlices.hk_padd_q.choose_spec
    fullSlices.hk_dbl_q.choose_spec fullFieldOpsNohw raw1 P ra (roRestField ⋆ R)), fullRodata_field

theorem ecp_nistz384_point_add_adx_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 raw2 old : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧
        SysV.Call 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_point_add_adx" (mem_labels_of_hasSlice fullSlices.hk_padd_x rfl) := by
  link_ro (PointAdd.ecp_nistz384_point_add_adx_spec fullSlices.hk_padd_x.choose_spec
    fullSlices.hk_dbl_x.choose_spec fullFieldOpsAdx raw1 raw2 old P Q ra (roRestField ⋆ R)), fullRodata_field

theorem ecp_nistz384_point_add_adx_inplace_a_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 1024 (fullRodata ⋆ (JacAt t.regs.rdi.toBitVec raw1 ⋆
          JacAt t.regs.rdx.toBitVec raw2) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (fullRodata ⋆ (JacAt t.regs.rdi.toBitVec res ⋆
          JacAt t.regs.rdx.toBitVec raw2) ⋆ R) ra t st)
      "ecp_nistz384_point_add_adx" (mem_labels_of_hasSlice fullSlices.hk_padd_x rfl) := by
  link_ro (PointAdd.ecp_nistz384_point_add_adx_inplace_a_spec fullSlices.hk_padd_x.choose_spec
    fullSlices.hk_dbl_x.choose_spec fullFieldOpsAdx raw1 raw2 P Q ra (roRestField ⋆ R)), fullRodata_field

theorem ecp_nistz384_point_add_adx_inplace_b_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec raw2) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_point_add_adx" (mem_labels_of_hasSlice fullSlices.hk_padd_x rfl) := by
  link_ro (PointAdd.ecp_nistz384_point_add_adx_inplace_b_spec fullSlices.hk_padd_x.choose_spec
    fullSlices.hk_dbl_x.choose_spec fullFieldOpsAdx raw1 raw2 P Q ra (roRestField ⋆ R)), fullRodata_field

theorem ecp_nistz384_point_add_adx_alias_ab_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      "ecp_nistz384_point_add_adx" (mem_labels_of_hasSlice fullSlices.hk_padd_x rfl) := by
  link_ro (PointAdd.ecp_nistz384_point_add_adx_alias_ab_spec fullSlices.hk_padd_x.choose_spec
    fullSlices.hk_dbl_x.choose_spec fullFieldOpsAdx raw1 old P ra (roRestField ⋆ R)), fullRodata_field

theorem ecp_nistz384_point_add_adx_inplace_ab_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (fullRodata ⋆ JacAt t.regs.rdi.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (fullRodata ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_adx" (mem_labels_of_hasSlice fullSlices.hk_padd_x rfl) := by
  link_ro (PointAdd.ecp_nistz384_point_add_adx_inplace_ab_spec fullSlices.hk_padd_x.choose_spec
    fullSlices.hk_dbl_x.choose_spec fullFieldOpsAdx raw1 P ra (roRestField ⋆ R)), fullRodata_field

end P384.Linked
