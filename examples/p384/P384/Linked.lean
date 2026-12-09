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
open Kraken.X64.Parser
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

private structure AllInfixes where
  hk_rodata    : rodataProg.IsInfixAt fullProg 0
  k_neg        : Nat
  hk_neg       : Asm.ecp_nistz384_neg.IsInfixAt fullProg k_neg
  k_ord_mul_q  : Nat
  hk_ord_mul_q : AsmC.ord_mul_mont_nohw.IsInfixAt fullProg k_ord_mul_q
  k_ord_sqr_q  : Nat
  hk_ord_sqr_q : AsmC.ord_sqr_mont_nohw.IsInfixAt fullProg k_ord_sqr_q
  k_ord_mul_x  : Nat
  hk_ord_mul_x : AsmC.ord_mul_mont_adx.IsInfixAt fullProg k_ord_mul_x
  k_ord_sqr_x  : Nat
  hk_ord_sqr_x : AsmC.ord_sqr_mont_adx.IsInfixAt fullProg k_ord_sqr_x
  k_mul_nohw   : Nat
  hk_mul_nohw  : AsmB.mul_mont_nohw.IsInfixAt fullProg k_mul_nohw
  k_mul_q      : Nat
  hk_mul_q     : AsmB.mul_montq.IsInfixAt fullProg k_mul_q
  k_sqr_nohw   : Nat
  hk_sqr_nohw  : AsmB.sqr_mont_nohw.IsInfixAt fullProg k_sqr_nohw
  k_sqr_q      : Nat
  hk_sqr_q     : AsmB.sqr_montq.IsInfixAt fullProg k_sqr_q
  k_mul_adx    : Nat
  hk_mul_adx   : AsmB.mul_mont_adx.IsInfixAt fullProg k_mul_adx
  k_mul_x      : Nat
  hk_mul_x     : AsmB.mul_montx.IsInfixAt fullProg k_mul_x
  k_sqr_adx    : Nat
  hk_sqr_adx   : AsmB.sqr_mont_adx.IsInfixAt fullProg k_sqr_adx
  k_sqr_x      : Nat
  hk_sqr_x     : AsmB.sqr_montx.IsInfixAt fullProg k_sqr_x
  k_w5_nohw    : Nat
  hk_w5_nohw   : AsmD.select_w5_nohw.IsInfixAt fullProg k_w5_nohw
  k_w6_nohw    : Nat
  hk_w6_nohw   : AsmD.select_w6_nohw.IsInfixAt fullProg k_w6_nohw
  k_w5_avx2    : Nat
  hk_w5_avx2   : AsmD.select_w5_avx2.IsInfixAt fullProg k_w5_avx2
  k_w6_avx2    : Nat
  hk_w6_avx2   : AsmD.select_w6_avx2.IsInfixAt fullProg k_w6_avx2
  k_add_q      : Nat
  hk_add_q     : Asm.add_toq.IsInfixAt fullProg k_add_q
  k_sf_q       : Nat
  hk_sf_q      : Asm.sub_fromq.IsInfixAt fullProg k_sf_q
  k_sub_q      : Nat
  hk_sub_q     : Asm.subq.IsInfixAt fullProg k_sub_q
  k_m2_q       : Nat
  hk_m2_q      : Asm.mul_by_2q.IsInfixAt fullProg k_m2_q
  k_dbl_q      : Nat
  hk_dbl_q     : AsmE.point_double_nohw.IsInfixAt fullProg k_dbl_q
  k_padd_q     : Nat
  hk_padd_q    : AsmE.point_add_nohw.IsInfixAt fullProg k_padd_q
  k_paff_q     : Nat
  hk_paff_q    : AsmE.point_add_affine_nohw.IsInfixAt fullProg k_paff_q
  k_add_x      : Nat
  hk_add_x     : Asm.add_tox.IsInfixAt fullProg k_add_x
  k_sf_x       : Nat
  hk_sf_x      : Asm.sub_fromx.IsInfixAt fullProg k_sf_x
  k_sub_x      : Nat
  hk_sub_x     : Asm.subx.IsInfixAt fullProg k_sub_x
  k_m2_x       : Nat
  hk_m2_x      : Asm.mul_by_2x.IsInfixAt fullProg k_m2_x
  k_dbl_x      : Nat
  hk_dbl_x     : AsmE.point_double_adx.IsInfixAt fullProg k_dbl_x
  k_padd_x     : Nat
  hk_padd_x    : AsmE.point_add_adx.IsInfixAt fullProg k_padd_x
  k_paff_x     : Nat
  hk_paff_x    : AsmE.point_add_affine_adx.IsInfixAt fullProg k_paff_x

private def allInfixes : AllInfixes := by
  have h : concatProg.IsInfixAt fullProg 0 := by rw [fullProg_eq_concat]; exact List.prefix_rfl
  dsimp only [concatProg] at h
  have ⟨h, hk_paff_x⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_padd_x⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_dbl_x⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_m2_x⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_sub_x⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_sf_x⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_add_x⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_paff_q⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_padd_q⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_dbl_q⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_m2_q⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_sub_q⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_sf_q⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_add_q⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_w6_avx2⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_w5_avx2⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_w6_nohw⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_w5_nohw⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_sqr_x⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_sqr_adx⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_mul_x⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_mul_adx⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_sqr_q⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_sqr_nohw⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_mul_q⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_mul_nohw⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_ord_sqr_x⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_ord_mul_x⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_ord_sqr_q⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_ord_mul_q⟩ := h.append
  have ⟨h, _⟩ := h.append; have ⟨h, hk_neg⟩ := h.append
  have ⟨hk_rodata, _⟩ := h.append
  exact ⟨hk_rodata, _, hk_neg, _, hk_ord_mul_q, _, hk_ord_sqr_q, _, hk_ord_mul_x, _, hk_ord_sqr_x,
    _, hk_mul_nohw, _, hk_mul_q, _, hk_sqr_nohw, _, hk_sqr_q,
    _, hk_mul_adx, _, hk_mul_x, _, hk_sqr_adx, _, hk_sqr_x,
    _, hk_w5_nohw, _, hk_w6_nohw, _, hk_w5_avx2, _, hk_w6_avx2,
    _, hk_add_q, _, hk_sf_q, _, hk_sub_q, _, hk_m2_q,
    _, hk_dbl_q, _, hk_padd_q, _, hk_paff_q,
    _, hk_add_x, _, hk_sf_x, _, hk_sub_x, _, hk_m2_x,
    _, hk_dbl_x, _, hk_padd_x, _, hk_paff_x⟩

private theorem rodata_getElem? {i : Nat} (hi : i < rodataProg.length) :
    fullProg[i]? = some rodataProg[i] := by
  have := (List.isInfixAt_iff_getElem?.mp allInfixes.hk_rodata) i hi
  simpa using this

private theorem addrOf_word_succ [Layout fullProg] {i bytes : Nat} {e : ConstExpr}
    (hi : fullProg[i]? = some (.word bytes e)) :
    fullProg.toExecutable.addrOf (i + 1) = fullProg.toExecutable.addrOf i + .ofNat bytes :=
  fullProg.toExecutable.addrOf_succ (c := ⟨.word bytes e, bytes⟩)
    (by simp [Kraken.Layout.apply_getElem?, hi, Kraken.Layout.size])

private theorem addrOf_label_succ [Layout fullProg] {i : Nat} {l : Label}
    (hi : fullProg[i]? = some (.label l)) :
    fullProg.toExecutable.addrOf (i + 1) = fullProg.toExecutable.addrOf i := by
  rw [fullProg.toExecutable.addrOf_succ (c := ⟨.label l, 0⟩)
    (by simp [Kraken.Layout.apply_getElem?, hi, Kraken.Layout.size])]
  simp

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

private theorem wordSpanMem_lpoly [WellFormedLayout fullProg] :
    wordSpanMem fullProg 3 6 = LpolyAt (fullProg.toExecutable.addrOf 2).toBitVec := by
  have h2 : fullProg[2]? = some (.label ".Lpoly") := rodata_getElem? (i := 2) (by decide)
  have h3 : fullProg[3]? = some (.word 8 (.int64 4294967295)) := rodata_getElem? (i := 3) (by decide)
  have h4 : fullProg[4]? = some (.word 8 (.int64 (-4294967296))) := rodata_getElem? (i := 4) (by decide)
  have h5 : fullProg[5]? = some (.word 8 (.int64 (-2))) := rodata_getElem? (i := 5) (by decide)
  have h6 : fullProg[6]? = some (.word 8 (.int64 (-1))) := rodata_getElem? (i := 6) (by decide)
  have h7 : fullProg[7]? = some (.word 8 (.int64 (-1))) := rodata_getElem? (i := 7) (by decide)
  have h8 : fullProg[8]? = some (.word 8 (.int64 (-1))) := rodata_getElem? (i := 8) (by decide)
  have ha3 : fullProg.toExecutable.addrOf 3 = fullProg.toExecutable.addrOf 2 := addrOf_label_succ h2
  have ha4 : fullProg.toExecutable.addrOf 4 = fullProg.toExecutable.addrOf 2 + 8 := by rw [addrOf_word_succ h3, ha3]; rfl
  have ha5 : fullProg.toExecutable.addrOf 5 = fullProg.toExecutable.addrOf 2 + 16 := by rw [addrOf_word_succ h4, ha4]; grind
  have ha6 : fullProg.toExecutable.addrOf 6 = fullProg.toExecutable.addrOf 2 + 24 := by rw [addrOf_word_succ h5, ha5]; grind
  have ha7 : fullProg.toExecutable.addrOf 7 = fullProg.toExecutable.addrOf 2 + 32 := by rw [addrOf_word_succ h6, ha6]; grind
  have ha8 : fullProg.toExecutable.addrOf 8 = fullProg.toExecutable.addrOf 2 + 40 := by rw [addrOf_word_succ h7, ha7]; grind
  simp only [wordSpanMem, wordDirectiveMem, h3, h4, h5, h6, h7, h8, ha3, ha4, ha5, ha6, ha7, ha8,
    LpolyAt, Limbs6At, Limbs6.Lpoly, Word64At, Int64.toBitVec_add, sep_assoc]
  rfl

private theorem wordSpanMem_lone_mont [WellFormedLayout fullProg] :
    wordSpanMem fullProg 29 6 = LONE_montAt (fullProg.toExecutable.addrOf 28).toBitVec := by
  have h28 : fullProg[28]? = some (.label ".LONE_mont") := rodata_getElem? (i := 28) (by decide)
  have h29 : fullProg[29]? = some (.word 8 (.int64 (-4294967295))) := rodata_getElem? (i := 29) (by decide)
  have h30 : fullProg[30]? = some (.word 8 (.int64 4294967295)) := rodata_getElem? (i := 30) (by decide)
  have h31 : fullProg[31]? = some (.word 8 (.int64 1)) := rodata_getElem? (i := 31) (by decide)
  have h32 : fullProg[32]? = some (.word 8 (.int64 0)) := rodata_getElem? (i := 32) (by decide)
  have h33 : fullProg[33]? = some (.word 8 (.int64 0)) := rodata_getElem? (i := 33) (by decide)
  have h34 : fullProg[34]? = some (.word 8 (.int64 0)) := rodata_getElem? (i := 34) (by decide)
  have ha29 : fullProg.toExecutable.addrOf 29 = fullProg.toExecutable.addrOf 28 := addrOf_label_succ h28
  have ha30 : fullProg.toExecutable.addrOf 30 = fullProg.toExecutable.addrOf 28 + 8 := by rw [addrOf_word_succ h29, ha29]; rfl
  have ha31 : fullProg.toExecutable.addrOf 31 = fullProg.toExecutable.addrOf 28 + 16 := by rw [addrOf_word_succ h30, ha30]; grind
  have ha32 : fullProg.toExecutable.addrOf 32 = fullProg.toExecutable.addrOf 28 + 24 := by rw [addrOf_word_succ h31, ha31]; grind
  have ha33 : fullProg.toExecutable.addrOf 33 = fullProg.toExecutable.addrOf 28 + 32 := by rw [addrOf_word_succ h32, ha32]; grind
  have ha34 : fullProg.toExecutable.addrOf 34 = fullProg.toExecutable.addrOf 28 + 40 := by rw [addrOf_word_succ h33, ha33]; grind
  simp only [wordSpanMem, wordDirectiveMem, h29, h30, h31, h32, h33, h34, ha29, ha30, ha31, ha32, ha33, ha34,
    LONE_montAt, Limbs6At, Limbs6.LONE_mont, Word64At, Int64.toBitVec_add, sep_assoc]
  rfl

private theorem wordSpanMem_lord [WellFormedLayout fullProg] :
    wordSpanMem fullProg 36 6 = LordAt (fullProg.toExecutable.addrOf 35).toBitVec := by
  have h35 : fullProg[35]? = some (.label ".Lord") := rodata_getElem? (i := 35) (by decide)
  have h36 : fullProg[36]? = some (.word 8 (.int64 (-1374695839762142861))) := rodata_getElem? (i := 36) (by decide)
  have h37 : fullProg[37]? = some (.word 8 (.int64 6348401684107011962)) := rodata_getElem? (i := 37) (by decide)
  have h38 : fullProg[38]? = some (.word 8 (.int64 (-4079331616924160545))) := rodata_getElem? (i := 38) (by decide)
  have h39 : fullProg[39]? = some (.word 8 (.int64 (-1))) := rodata_getElem? (i := 39) (by decide)
  have h40 : fullProg[40]? = some (.word 8 (.int64 (-1))) := rodata_getElem? (i := 40) (by decide)
  have h41 : fullProg[41]? = some (.word 8 (.int64 (-1))) := rodata_getElem? (i := 41) (by decide)
  have ha36 : fullProg.toExecutable.addrOf 36 = fullProg.toExecutable.addrOf 35 := addrOf_label_succ h35
  have ha37 : fullProg.toExecutable.addrOf 37 = fullProg.toExecutable.addrOf 35 + 8 := by rw [addrOf_word_succ h36, ha36]; rfl
  have ha38 : fullProg.toExecutable.addrOf 38 = fullProg.toExecutable.addrOf 35 + 16 := by rw [addrOf_word_succ h37, ha37]; grind
  have ha39 : fullProg.toExecutable.addrOf 39 = fullProg.toExecutable.addrOf 35 + 24 := by rw [addrOf_word_succ h38, ha38]; grind
  have ha40 : fullProg.toExecutable.addrOf 40 = fullProg.toExecutable.addrOf 35 + 32 := by rw [addrOf_word_succ h39, ha39]; grind
  have ha41 : fullProg.toExecutable.addrOf 41 = fullProg.toExecutable.addrOf 35 + 40 := by rw [addrOf_word_succ h40, ha40]; grind
  simp only [wordSpanMem, wordDirectiveMem, h36, h37, h38, h39, h40, h41, ha36, ha37, ha38, ha39, ha40, ha41,
    LordAt, Limbs6At, Limbs6.Lord, Word64At, Int64.toBitVec_add, sep_assoc]
  rfl

private theorem wordSpanMem_lordc [WellFormedLayout fullProg] :
    wordSpanMem fullProg 43 3 = LordCAt (fullProg.toExecutable.addrOf 42).toBitVec := by
  have h42 : fullProg[42]? = some (.label ".LordC") := rodata_getElem? (i := 42) (by decide)
  have h43 : fullProg[43]? = some (.word 8 (.int64 1374695839762142861)) := rodata_getElem? (i := 43) (by decide)
  have h44 : fullProg[44]? = some (.word 8 (.int64 (-6348401684107011963))) := rodata_getElem? (i := 44) (by decide)
  have h45 : fullProg[45]? = some (.word 8 (.int64 4079331616924160544)) := rodata_getElem? (i := 45) (by decide)
  have ha43 : fullProg.toExecutable.addrOf 43 = fullProg.toExecutable.addrOf 42 := addrOf_label_succ h42
  have ha44 : fullProg.toExecutable.addrOf 44 = fullProg.toExecutable.addrOf 42 + 8 := by rw [addrOf_word_succ h43, ha43]; rfl
  have ha45 : fullProg.toExecutable.addrOf 45 = fullProg.toExecutable.addrOf 42 + 16 := by rw [addrOf_word_succ h44, ha44]; grind
  simp only [wordSpanMem, wordDirectiveMem, h43, h44, h45, ha43, ha44, ha45,
    LordCAt, nC0, nC1, nC2, Word64At, Int64.toBitVec_add, sep_assoc]
  rfl

private theorem wordSpanMem_lordk [WellFormedLayout fullProg] :
    wordSpanMem fullProg 47 1 = LordKAt (fullProg.toExecutable.addrOf 46).toBitVec := by
  have h46 : fullProg[46]? = some (.label ".LordK") := rodata_getElem? (i := 46) (by decide)
  have h47 : fullProg[47]? = some (.word 8 (.int64 7986114184663260229)) := rodata_getElem? (i := 47) (by decide)
  have ha47 : fullProg.toExecutable.addrOf 47 = fullProg.toExecutable.addrOf 46 := addrOf_label_succ h46
  simp only [wordSpanMem, wordDirectiveMem, h47, ha47, LordKAt, nK_bv, Word64At]
  rfl

private theorem eq_At_word32x8 (a : BitVec 64) (v : Int64) (bv : BitVec 256)
    (hbytes : Int.toBytes 32 bv.toInt =
      Int.toBytes 4 v.toInt ++ Int.toBytes 4 v.toInt ++ Int.toBytes 4 v.toInt ++ Int.toBytes 4 v.toInt ++
      Int.toBytes 4 v.toInt ++ Int.toBytes 4 v.toInt ++ Int.toBytes 4 v.toInt ++ Int.toBytes 4 v.toInt) :
    (Eq ((Int.toBytes 4 v.toInt).At a) ⋆
     (Eq ((Int.toBytes 4 v.toInt).At (a + 4#64)) ⋆
      (Eq ((Int.toBytes 4 v.toInt).At (a + 8#64)) ⋆
       (Eq ((Int.toBytes 4 v.toInt).At (a + 12#64)) ⋆
        (Eq ((Int.toBytes 4 v.toInt).At (a + 16#64)) ⋆
         (Eq ((Int.toBytes 4 v.toInt).At (a + 20#64)) ⋆
          (Eq ((Int.toBytes 4 v.toInt).At (a + 24#64)) ⋆
           Eq ((Int.toBytes 4 v.toInt).At (a + 28#64))))))))) = Word256At a bv := by
  dsimp only [Word256At]
  rw [hbytes]
  have h4 : (Int.toBytes 4 v.toInt).length = 4 := Int.toBytes_length 4 _
  repeat rw [List.append_assoc]
  rw [eq_At_append_sep (by simp [h4])]
  rw [eq_At_append_sep (by simp [h4])]
  rw [eq_At_append_sep (by simp [h4])]
  rw [eq_At_append_sep (by simp [h4])]
  rw [eq_At_append_sep (by simp [h4])]
  rw [eq_At_append_sep (by simp [h4])]
  rw [eq_At_append_sep (by simp [h4])]
  simp only [h4, BitVec.add_assoc]
  rfl

private theorem wordSpanMem_lone [WellFormedLayout fullProg] :
    wordSpanMem fullProg 11 8 = LOne256At (fullProg.toExecutable.addrOf 10).toBitVec := by
  have h10 : fullProg[10]? = some (.label ".LOne") := rodata_getElem? (i := 10) (by decide)
  have h11 : fullProg[11]? = some (.word 4 (.int64 1)) := rodata_getElem? (i := 11) (by decide)
  have h12 : fullProg[12]? = some (.word 4 (.int64 1)) := rodata_getElem? (i := 12) (by decide)
  have h13 : fullProg[13]? = some (.word 4 (.int64 1)) := rodata_getElem? (i := 13) (by decide)
  have h14 : fullProg[14]? = some (.word 4 (.int64 1)) := rodata_getElem? (i := 14) (by decide)
  have h15 : fullProg[15]? = some (.word 4 (.int64 1)) := rodata_getElem? (i := 15) (by decide)
  have h16 : fullProg[16]? = some (.word 4 (.int64 1)) := rodata_getElem? (i := 16) (by decide)
  have h17 : fullProg[17]? = some (.word 4 (.int64 1)) := rodata_getElem? (i := 17) (by decide)
  have h18 : fullProg[18]? = some (.word 4 (.int64 1)) := rodata_getElem? (i := 18) (by decide)
  have ha11 : fullProg.toExecutable.addrOf 11 = fullProg.toExecutable.addrOf 10 := addrOf_label_succ h10
  have ha12 : fullProg.toExecutable.addrOf 12 = fullProg.toExecutable.addrOf 10 + 4 := by rw [addrOf_word_succ h11, ha11]; rfl
  have ha13 : fullProg.toExecutable.addrOf 13 = fullProg.toExecutable.addrOf 10 + 8 := by rw [addrOf_word_succ h12, ha12]; grind
  have ha14 : fullProg.toExecutable.addrOf 14 = fullProg.toExecutable.addrOf 10 + 12 := by rw [addrOf_word_succ h13, ha13]; grind
  have ha15 : fullProg.toExecutable.addrOf 15 = fullProg.toExecutable.addrOf 10 + 16 := by rw [addrOf_word_succ h14, ha14]; grind
  have ha16 : fullProg.toExecutable.addrOf 16 = fullProg.toExecutable.addrOf 10 + 20 := by rw [addrOf_word_succ h15, ha15]; grind
  have ha17 : fullProg.toExecutable.addrOf 17 = fullProg.toExecutable.addrOf 10 + 24 := by rw [addrOf_word_succ h16, ha16]; grind
  have ha18 : fullProg.toExecutable.addrOf 18 = fullProg.toExecutable.addrOf 10 + 28 := by rw [addrOf_word_succ h17, ha17]; grind
  simp only [wordSpanMem, wordDirectiveMem, h11, h12, h13, h14, h15, h16, h17, h18,
    ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, Int64.toBitVec_add]
  exact eq_At_word32x8 _ 1 (broadcast8 1#32) (by decide)

private theorem wordSpanMem_ltwo [WellFormedLayout fullProg] :
    wordSpanMem fullProg 20 8 = LTwo256At (fullProg.toExecutable.addrOf 19).toBitVec := by
  have h19 : fullProg[19]? = some (.label ".LTwo") := rodata_getElem? (i := 19) (by decide)
  have h20 : fullProg[20]? = some (.word 4 (.int64 2)) := rodata_getElem? (i := 20) (by decide)
  have h21 : fullProg[21]? = some (.word 4 (.int64 2)) := rodata_getElem? (i := 21) (by decide)
  have h22 : fullProg[22]? = some (.word 4 (.int64 2)) := rodata_getElem? (i := 22) (by decide)
  have h23 : fullProg[23]? = some (.word 4 (.int64 2)) := rodata_getElem? (i := 23) (by decide)
  have h24 : fullProg[24]? = some (.word 4 (.int64 2)) := rodata_getElem? (i := 24) (by decide)
  have h25 : fullProg[25]? = some (.word 4 (.int64 2)) := rodata_getElem? (i := 25) (by decide)
  have h26 : fullProg[26]? = some (.word 4 (.int64 2)) := rodata_getElem? (i := 26) (by decide)
  have h27 : fullProg[27]? = some (.word 4 (.int64 2)) := rodata_getElem? (i := 27) (by decide)
  have ha20 : fullProg.toExecutable.addrOf 20 = fullProg.toExecutable.addrOf 19 := addrOf_label_succ h19
  have ha21 : fullProg.toExecutable.addrOf 21 = fullProg.toExecutable.addrOf 19 + 4 := by rw [addrOf_word_succ h20, ha20]; rfl
  have ha22 : fullProg.toExecutable.addrOf 22 = fullProg.toExecutable.addrOf 19 + 8 := by rw [addrOf_word_succ h21, ha21]; grind
  have ha23 : fullProg.toExecutable.addrOf 23 = fullProg.toExecutable.addrOf 19 + 12 := by rw [addrOf_word_succ h22, ha22]; grind
  have ha24 : fullProg.toExecutable.addrOf 24 = fullProg.toExecutable.addrOf 19 + 16 := by rw [addrOf_word_succ h23, ha23]; grind
  have ha25 : fullProg.toExecutable.addrOf 25 = fullProg.toExecutable.addrOf 19 + 20 := by rw [addrOf_word_succ h24, ha24]; grind
  have ha26 : fullProg.toExecutable.addrOf 26 = fullProg.toExecutable.addrOf 19 + 24 := by rw [addrOf_word_succ h25, ha25]; grind
  have ha27 : fullProg.toExecutable.addrOf 27 = fullProg.toExecutable.addrOf 19 + 28 := by rw [addrOf_word_succ h26, ha26]; grind
  simp only [wordSpanMem, wordDirectiveMem, h20, h21, h22, h23, h24, h25, h26, h27,
    ha20, ha21, ha22, ha23, ha24, ha25, ha26, ha27, Int64.toBitVec_add]
  exact eq_At_word32x8 _ 2 (broadcast8 2#32) (by decide)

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
  dsimp only [fullRodata]
  rw [wordSpanMem_lpoly, wordSpanMem_lone, wordSpanMem_ltwo, wordSpanMem_lone_mont,
      wordSpanMem_lord, wordSpanMem_lordc, wordSpanMem_lordk,
      Labels.label!_of_label? label?_lpoly,
      Labels.label!_of_label? label?_lone,
      Labels.label!_of_label? label?_ltwo,
      Labels.label!_of_label? label?_lone_mont,
      Labels.label!_of_label? label?_lord,
      Labels.label!_of_label? label?_lordc,
      Labels.label!_of_label? label?_lordk]

private theorem ltwo_addr_eq [WellFormedLayout fullProg] :
    fullProg.toExecutable.addrOf 19 = fullProg.toExecutable.addrOf 10 + 32 := by
  have h10 : fullProg[10]? = some (.label ".LOne") := rodata_getElem? (i := 10) (by decide)
  have h11 : fullProg[11]? = some (.word 4 (.int64 1)) := rodata_getElem? (i := 11) (by decide)
  have h12 : fullProg[12]? = some (.word 4 (.int64 1)) := rodata_getElem? (i := 12) (by decide)
  have h13 : fullProg[13]? = some (.word 4 (.int64 1)) := rodata_getElem? (i := 13) (by decide)
  have h14 : fullProg[14]? = some (.word 4 (.int64 1)) := rodata_getElem? (i := 14) (by decide)
  have h15 : fullProg[15]? = some (.word 4 (.int64 1)) := rodata_getElem? (i := 15) (by decide)
  have h16 : fullProg[16]? = some (.word 4 (.int64 1)) := rodata_getElem? (i := 16) (by decide)
  have h17 : fullProg[17]? = some (.word 4 (.int64 1)) := rodata_getElem? (i := 17) (by decide)
  have h18 : fullProg[18]? = some (.word 4 (.int64 1)) := rodata_getElem? (i := 18) (by decide)
  rw [addrOf_word_succ h18, addrOf_word_succ h17, addrOf_word_succ h16, addrOf_word_succ h15,
      addrOf_word_succ h14, addrOf_word_succ h13, addrOf_word_succ h12, addrOf_word_succ h11,
      addrOf_label_succ h10]
  grind

private theorem ltwo_align_of_lone_align [WellFormedLayout fullProg]
    (h : (fullProg.toExecutable.addrOf 10).toBitVec.toNat % 32 = 0) :
    (fullProg.toExecutable.addrOf 19).toBitVec.toNat % 32 = 0 := by
  rw [ltwo_addr_eq, Int64.toBitVec_add]
  exact aligned32_add h (by decide)

private theorem lone_mont_addr_eq [WellFormedLayout fullProg] :
    fullProg.toExecutable.addrOf 28 = fullProg.toExecutable.addrOf 10 + 64 := by
  have h19 : fullProg[19]? = some (.label ".LTwo") := rodata_getElem? (i := 19) (by decide)
  have h20 : fullProg[20]? = some (.word 4 (.int64 2)) := rodata_getElem? (i := 20) (by decide)
  have h21 : fullProg[21]? = some (.word 4 (.int64 2)) := rodata_getElem? (i := 21) (by decide)
  have h22 : fullProg[22]? = some (.word 4 (.int64 2)) := rodata_getElem? (i := 22) (by decide)
  have h23 : fullProg[23]? = some (.word 4 (.int64 2)) := rodata_getElem? (i := 23) (by decide)
  have h24 : fullProg[24]? = some (.word 4 (.int64 2)) := rodata_getElem? (i := 24) (by decide)
  have h25 : fullProg[25]? = some (.word 4 (.int64 2)) := rodata_getElem? (i := 25) (by decide)
  have h26 : fullProg[26]? = some (.word 4 (.int64 2)) := rodata_getElem? (i := 26) (by decide)
  have h27 : fullProg[27]? = some (.word 4 (.int64 2)) := rodata_getElem? (i := 27) (by decide)
  rw [addrOf_word_succ h27, addrOf_word_succ h26, addrOf_word_succ h25, addrOf_word_succ h24,
      addrOf_word_succ h23, addrOf_word_succ h22, addrOf_word_succ h21, addrOf_word_succ h20,
      addrOf_label_succ h19, ltwo_addr_eq]
  grind

private theorem lone_mont_align_of_lone_align [WellFormedLayout fullProg]
    (h : (fullProg.toExecutable.addrOf 10).toBitVec.toNat % 16 = 0) :
    (fullProg.toExecutable.addrOf 28).toBitVec.toNat % 16 = 0 := by
  rw [lone_mont_addr_eq, Int64.toBitVec_add]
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
  dsimp only [fullRodata, roRestLpoly]
  rw [wordSpanMem_lpoly, wordSpanMem_lone, wordSpanMem_ltwo, wordSpanMem_lone_mont,
      wordSpanMem_lord, wordSpanMem_lordc, wordSpanMem_lordk]
  sep_ac

private theorem fullRodata_ord [WellFormedLayout fullProg] :
    fullRodata = (OrdConstsAt (fullProg.toExecutable.addrOf 35).toBitVec
      (fullProg.toExecutable.addrOf 42).toBitVec (fullProg.toExecutable.addrOf 46).toBitVec ⋆ roRestOrd) := by
  dsimp only [fullRodata, OrdConstsAt, roRestOrd]
  rw [wordSpanMem_lpoly, wordSpanMem_lone, wordSpanMem_ltwo, wordSpanMem_lone_mont,
      wordSpanMem_lord, wordSpanMem_lordc, wordSpanMem_lordk]
  sep_ac

private theorem fullRodata_lone128 [WellFormedLayout fullProg] :
    fullRodata = (LOne128At (fullProg.toExecutable.addrOf 10).toBitVec ⋆ roRestLOne128) := by
  dsimp only [fullRodata, roRestLOne128]
  rw [wordSpanMem_lpoly, wordSpanMem_lone, wordSpanMem_ltwo, wordSpanMem_lone_mont,
      wordSpanMem_lord, wordSpanMem_lordc, wordSpanMem_lordk, lOne256At_split]
  sep_ac

private theorem fullRodata_lone_ltwo [WellFormedLayout fullProg] :
    fullRodata = ((LOne256At (fullProg.toExecutable.addrOf 10).toBitVec ⋆
      LTwo256At (fullProg.toExecutable.addrOf 19).toBitVec) ⋆ roRestLOneLTwo) := by
  dsimp only [fullRodata, roRestLOneLTwo]
  rw [wordSpanMem_lpoly, wordSpanMem_lone, wordSpanMem_ltwo, wordSpanMem_lone_mont,
      wordSpanMem_lord, wordSpanMem_lordc, wordSpanMem_lordk]
  sep_ac

private theorem fullRodata_field [WellFormedLayout fullProg] :
    fullRodata = ((LpolyAt (fullProg.toExecutable.addrOf 2).toBitVec ⋆
      LONE_montAt (fullProg.toExecutable.addrOf 28).toBitVec) ⋆ roRestField) := by
  dsimp only [fullRodata, roRestField]
  rw [wordSpanMem_lpoly, wordSpanMem_lone, wordSpanMem_ltwo, wordSpanMem_lone_mont,
      wordSpanMem_lord, wordSpanMem_lordc, wordSpanMem_lordk]
  sep_ac

private theorem sysv_call_ro {n : Nat} {ra : Int64} {A B C IO R : DataMem → Prop} {t : MachineData}
    (hro : A = B ⋆ C) (h : SysV.Call n (A ⋆ IO ⋆ R) ra t) :
    SysV.Call n (B ⋆ IO ⋆ (C ⋆ R)) ra t := by
  rcases h with ⟨ha, hdf, hm⟩
  exact ⟨ha, hdf, by rw [hro] at hm; exact sep_mp (by sep_ac) hm⟩

private theorem sysv_ret_ro {n : Nat} {ra : Int64} {A B C IO R : DataMem → Prop} {t st : MachineData}
    (hro : A = B ⋆ C) (h : SysV.Ret n (B ⋆ IO ⋆ (C ⋆ R)) ra t st) :
    SysV.Ret n (A ⋆ IO ⋆ R) ra t st := by
  rcases h with ⟨hrsp, hdf, hsaved, hm⟩
  exact ⟨hrsp, hdf, hsaved, by rw [hro]; exact sep_mp (by sep_ac) hm⟩

private theorem sysv_call_ro2 {n : Nat} {ra : Int64} {A B1 B2 C IO R : DataMem → Prop} {t : MachineData}
    (hro : A = (B1 ⋆ B2) ⋆ C) (h : SysV.Call n (A ⋆ IO ⋆ R) ra t) :
    SysV.Call n (B1 ⋆ B2 ⋆ IO ⋆ (C ⋆ R)) ra t := by
  rcases h with ⟨ha, hdf, hm⟩
  exact ⟨ha, hdf, by rw [hro] at hm; exact sep_mp (by sep_ac) hm⟩

private theorem sysv_ret_ro2 {n : Nat} {ra : Int64} {A B1 B2 C IO R : DataMem → Prop} {t st : MachineData}
    (hro : A = (B1 ⋆ B2) ⋆ C) (h : SysV.Ret n (B1 ⋆ B2 ⋆ IO ⋆ (C ⋆ R)) ra t st) :
    SysV.Ret n (A ⋆ IO ⋆ R) ra t st := by
  rcases h with ⟨hrsp, hdf, hsaved, hm⟩
  exact ⟨hrsp, hdf, hsaved, by rw [hro]; exact sep_mp (by sep_ac) hm⟩

private theorem link_call [WellFormedLayout fullProg] {entry : Label} {ra : Int64}
    {Pre Pre' : MachineData → Prop} {Post Post' : MachineData → MachineData → Prop}
    {hmem : entry ∈ Kraken.Program.labels fullProg}
    (hspec : CallSpec fullProg entry ra Pre' Post' hmem)
    (hpre : ∀ t, Pre t → Pre' t)
    (hpost : ∀ t st, Post' t st → Post t st) :
    CallSpec fullProg entry ra Pre Post hmem := fun t ht =>
  eventually_weaken _ _ _ _ (fun st ⟨hpc, h⟩ => ⟨hpc, hpost t st.data h⟩) (hspec t (hpre t ht))

theorem ecp_nistz384_neg_spec [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_neg" ra
      (fun t => a.Canonical ∧
        SysV.Call 16 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧ res.toFpMont = -a.toFpMont ∧
        SysV.Ret 16 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_neg (by decide) rfl) :=
  link_call (FieldAddSub.ecp_nistz384_neg_spec allInfixes.hk_neg a old _ ra (roRestLpoly ⋆ R) label?_lpoly)
    (fun _ ⟨ha, hc⟩ => ⟨ha, by simpa [sep_assoc] using sysv_call_ro fullRodata_lpoly hc⟩)
    (fun _ _ ⟨res, hc, hfp, hfm, hr⟩ => ⟨res, hc, hfp, hfm, sysv_ret_ro fullRodata_lpoly (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_neg_inplace_spec [WellFormedLayout fullProg]
    (a : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_neg" ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 16 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = -a.toFp ∧ res.toFpMont = -a.toFpMont ∧
        SysV.Ret 16 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_neg (by decide) rfl) :=
  link_call (FieldAddSub.ecp_nistz384_neg_inplace_spec allInfixes.hk_neg a _ ra (roRestLpoly ⋆ R) label?_lpoly)
    (fun _ ⟨ha, heq, hc⟩ => ⟨ha, heq, sysv_call_ro fullRodata_lpoly hc⟩)
    (fun _ _ ⟨res, hc, hfp, hfm, hr⟩ => ⟨res, hc, hfp, hfm, sysv_ret_ro fullRodata_lpoly hr⟩)

theorem ecp_nistz384_mul_mont_nohw_spec [WellFormedLayout fullProg]
    (a b old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_mul_mont_nohw" ra
      (fun t => a.Canonical ∧ b.Canonical ∧
        SysV.Call 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_mul_nohw (by decide) rfl) :=
  link_call (FieldMulMontNohw.ecp_nistz384_mul_mont_nohw_spec allInfixes.hk_mul_nohw allInfixes.hk_mul_q a b old _ ra (roRestLpoly ⋆ R) label?_lpoly)
    (fun _ ⟨ha, hb, hc⟩ => ⟨ha, hb, by simpa [sep_assoc] using sysv_call_ro fullRodata_lpoly hc⟩)
    (fun _ _ ⟨res, hc, hfp, hfm, hr⟩ => ⟨res, hc, hfp, hfm, sysv_ret_ro fullRodata_lpoly (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_mul_mont_nohw_inplace_a_spec [WellFormedLayout fullProg]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_mul_mont_nohw" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 112 (fullRodata ⋆ (Limbs6At t.regs.rdi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ (Limbs6At t.regs.rdi.toBitVec res ⋆
          Limbs6At t.regs.rdx.toBitVec b) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_mul_nohw (by decide) rfl) :=
  link_call (FieldMulMontNohw.ecp_nistz384_mul_mont_nohw_inplace_a_spec allInfixes.hk_mul_nohw allInfixes.hk_mul_q a b _ ra (roRestLpoly ⋆ R) label?_lpoly)
    (fun _ ⟨ha, hb, heq, hc⟩ => ⟨ha, hb, heq, by simpa [sep_assoc] using sysv_call_ro fullRodata_lpoly hc⟩)
    (fun _ _ ⟨res, hc, hfp, hfm, hr⟩ => ⟨res, hc, hfp, hfm, sysv_ret_ro fullRodata_lpoly (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_mul_mont_nohw_inplace_b_spec [WellFormedLayout fullProg]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_mul_mont_nohw" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec b) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_mul_nohw (by decide) rfl) :=
  link_call (FieldMulMontNohw.ecp_nistz384_mul_mont_nohw_inplace_b_spec allInfixes.hk_mul_nohw allInfixes.hk_mul_q a b _ ra (roRestLpoly ⋆ R) label?_lpoly)
    (fun _ ⟨ha, hb, heq, hc⟩ => ⟨ha, hb, heq, by simpa [sep_assoc] using sysv_call_ro fullRodata_lpoly hc⟩)
    (fun _ _ ⟨res, hc, hfp, hfm, hr⟩ => ⟨res, hc, hfp, hfm, sysv_ret_ro fullRodata_lpoly (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_mul_mont_nohw_inplace_ab_spec [WellFormedLayout fullProg]
    (a : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_mul_mont_nohw" ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 112 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_mul_nohw (by decide) rfl) :=
  link_call (FieldMulMontNohw.ecp_nistz384_mul_mont_nohw_inplace_ab_spec allInfixes.hk_mul_nohw allInfixes.hk_mul_q a _ ra (roRestLpoly ⋆ R) label?_lpoly)
    (fun _ ⟨ha, heq1, heq2, hc⟩ => ⟨ha, heq1, heq2, sysv_call_ro fullRodata_lpoly hc⟩)
    (fun _ _ ⟨res, hc, hfp, hfm, hr⟩ => ⟨res, hc, hfp, hfm, sysv_ret_ro fullRodata_lpoly hr⟩)

theorem ecp_nistz384_mul_mont_adx_spec [WellFormedLayout fullProg]
    (a b old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_mul_mont_adx" ra
      (fun t => a.Canonical ∧ b.Canonical ∧
        SysV.Call 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_mul_adx (by decide) rfl) :=
  link_call (FieldMulMontADX.ecp_nistz384_mul_mont_adx_spec allInfixes.hk_mul_adx allInfixes.hk_mul_x a b old _ ra (roRestLpoly ⋆ R) label?_lpoly)
    (fun _ ⟨ha, hb, hc⟩ => ⟨ha, hb, by simpa [sep_assoc] using sysv_call_ro fullRodata_lpoly hc⟩)
    (fun _ _ ⟨res, hc, hfp, hfm, hr⟩ => ⟨res, hc, hfp, hfm, sysv_ret_ro fullRodata_lpoly (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_mul_mont_adx_inplace_a_spec [WellFormedLayout fullProg]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_mul_mont_adx" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 112 (fullRodata ⋆ (Limbs6At t.regs.rdi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ (Limbs6At t.regs.rdi.toBitVec res ⋆
          Limbs6At t.regs.rdx.toBitVec b) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_mul_adx (by decide) rfl) :=
  link_call (FieldMulMontADX.ecp_nistz384_mul_mont_adx_inplace_a_spec allInfixes.hk_mul_adx allInfixes.hk_mul_x a b _ ra (roRestLpoly ⋆ R) label?_lpoly)
    (fun _ ⟨ha, hb, heq, hc⟩ => ⟨ha, hb, heq, by simpa [sep_assoc] using sysv_call_ro fullRodata_lpoly hc⟩)
    (fun _ _ ⟨res, hc, hfp, hfm, hr⟩ => ⟨res, hc, hfp, hfm, sysv_ret_ro fullRodata_lpoly (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_mul_mont_adx_inplace_b_spec [WellFormedLayout fullProg]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_mul_mont_adx" ra
      (fun t => a.Canonical ∧ b.Canonical ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec b) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * b.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * b.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_mul_adx (by decide) rfl) :=
  link_call (FieldMulMontADX.ecp_nistz384_mul_mont_adx_inplace_b_spec allInfixes.hk_mul_adx allInfixes.hk_mul_x a b _ ra (roRestLpoly ⋆ R) label?_lpoly)
    (fun _ ⟨ha, hb, heq, hc⟩ => ⟨ha, hb, heq, by simpa [sep_assoc] using sysv_call_ro fullRodata_lpoly hc⟩)
    (fun _ _ ⟨res, hc, hfp, hfm, hr⟩ => ⟨res, hc, hfp, hfm, sysv_ret_ro fullRodata_lpoly (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_mul_mont_adx_inplace_ab_spec [WellFormedLayout fullProg]
    (a : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_mul_mont_adx" ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 112 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 112 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_mul_adx (by decide) rfl) :=
  link_call (FieldMulMontADX.ecp_nistz384_mul_mont_adx_inplace_ab_spec allInfixes.hk_mul_adx allInfixes.hk_mul_x a _ ra (roRestLpoly ⋆ R) label?_lpoly)
    (fun _ ⟨ha, heq1, heq2, hc⟩ => ⟨ha, heq1, heq2, sysv_call_ro fullRodata_lpoly hc⟩)
    (fun _ _ ⟨res, hc, hfp, hfm, hr⟩ => ⟨res, hc, hfp, hfm, sysv_ret_ro fullRodata_lpoly hr⟩)

theorem ecp_nistz384_sqr_mont_nohw_spec [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_sqr_mont_nohw" ra
      (fun t => a.Canonical ∧
        SysV.Call 160 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 160 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_sqr_nohw (by decide) rfl) :=
  link_call (FieldSqrMontNohw.ecp_nistz384_sqr_mont_nohw_spec allInfixes.hk_sqr_nohw allInfixes.hk_sqr_q a old _ ra (roRestLpoly ⋆ R) label?_lpoly)
    (fun _ ⟨ha, hc⟩ => ⟨ha, by simpa [sep_assoc] using sysv_call_ro fullRodata_lpoly hc⟩)
    (fun _ _ ⟨res, hc, hfp, hfm, hr⟩ => ⟨res, hc, hfp, hfm, sysv_ret_ro fullRodata_lpoly (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_sqr_mont_nohw_inplace_spec [WellFormedLayout fullProg]
    (a : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_sqr_mont_nohw" ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 160 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 160 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_sqr_nohw (by decide) rfl) :=
  link_call (FieldSqrMontNohw.ecp_nistz384_sqr_mont_nohw_inplace_spec allInfixes.hk_sqr_nohw allInfixes.hk_sqr_q a _ ra (roRestLpoly ⋆ R) label?_lpoly)
    (fun _ ⟨ha, heq, hc⟩ => ⟨ha, heq, sysv_call_ro fullRodata_lpoly hc⟩)
    (fun _ _ ⟨res, hc, hfp, hfm, hr⟩ => ⟨res, hc, hfp, hfm, sysv_ret_ro fullRodata_lpoly hr⟩)

theorem ecp_nistz384_sqr_mont_adx_spec [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_sqr_mont_adx" ra
      (fun t => a.Canonical ∧
        SysV.Call 160 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 160 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_sqr_adx (by decide) rfl) :=
  link_call (FieldSqrMontADX.ecp_nistz384_sqr_mont_adx_spec allInfixes.hk_sqr_adx allInfixes.hk_sqr_x a old _ ra (roRestLpoly ⋆ R) label?_lpoly)
    (fun _ ⟨ha, hc⟩ => ⟨ha, by simpa [sep_assoc] using sysv_call_ro fullRodata_lpoly hc⟩)
    (fun _ _ ⟨res, hc, hfp, hfm, hr⟩ => ⟨res, hc, hfp, hfm, sysv_ret_ro fullRodata_lpoly (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_sqr_mont_adx_inplace_spec [WellFormedLayout fullProg]
    (a : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_sqr_mont_adx" ra
      (fun t => a.Canonical ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 160 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.Canonical ∧ res.toFp = a.toFp * a.toFp * (R_inv_p : Fp) ∧
        res.toFpMont = a.toFpMont * a.toFpMont ∧
        SysV.Ret 160 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_sqr_adx (by decide) rfl) :=
  link_call (FieldSqrMontADX.ecp_nistz384_sqr_mont_adx_inplace_spec allInfixes.hk_sqr_adx allInfixes.hk_sqr_x a _ ra (roRestLpoly ⋆ R) label?_lpoly)
    (fun _ ⟨ha, heq, hc⟩ => ⟨ha, heq, sysv_call_ro fullRodata_lpoly hc⟩)
    (fun _ _ ⟨res, hc, hfp, hfm, hr⟩ => ⟨res, hc, hfp, hfm, sysv_ret_ro fullRodata_lpoly hr⟩)

theorem ecp_nistz384_ord_mul_mont_nohw_spec [WellFormedLayout fullProg]
    (a b old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_ord_mul_mont_nohw" ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧
        SysV.Call 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_ord_mul_q (by decide) rfl) :=
  link_call (OrdMulMontNohw.ecp_nistz384_ord_mul_mont_nohw_spec allInfixes.hk_ord_mul_q a b old _ _ _ ra (roRestOrd ⋆ R) label?_lord label?_lordc label?_lordk)
    (fun _ ⟨ha, hb, hc⟩ => ⟨ha, hb, by simpa [sep_assoc] using sysv_call_ro fullRodata_ord hc⟩)
    (fun _ _ ⟨res, hc, hfq, hfm, hr⟩ => ⟨res, hc, hfq, hfm, sysv_ret_ro fullRodata_ord (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_ord_mul_mont_nohw_inplace_a_spec [WellFormedLayout fullProg]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_ord_mul_mont_nohw" ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 48 (fullRodata ⋆ (Limbs6At t.regs.rdi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ (Limbs6At t.regs.rdi.toBitVec res ⋆
          Limbs6At t.regs.rdx.toBitVec b) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_ord_mul_q (by decide) rfl) :=
  link_call (OrdMulMontNohw.ecp_nistz384_ord_mul_mont_nohw_inplace_a_spec allInfixes.hk_ord_mul_q a b _ _ _ ra (roRestOrd ⋆ R) label?_lord label?_lordc label?_lordk)
    (fun _ ⟨ha, hb, heq, hc⟩ => ⟨ha, hb, heq, by simpa [sep_assoc] using sysv_call_ro fullRodata_ord hc⟩)
    (fun _ _ ⟨res, hc, hfq, hfm, hr⟩ => ⟨res, hc, hfq, hfm, sysv_ret_ro fullRodata_ord (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_ord_mul_mont_nohw_inplace_b_spec [WellFormedLayout fullProg]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_ord_mul_mont_nohw" ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec b) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_ord_mul_q (by decide) rfl) :=
  link_call (OrdMulMontNohw.ecp_nistz384_ord_mul_mont_nohw_inplace_b_spec allInfixes.hk_ord_mul_q a b _ _ _ ra (roRestOrd ⋆ R) label?_lord label?_lordc label?_lordk)
    (fun _ ⟨ha, hb, heq, hc⟩ => ⟨ha, hb, heq, by simpa [sep_assoc] using sysv_call_ro fullRodata_ord hc⟩)
    (fun _ _ ⟨res, hc, hfq, hfm, hr⟩ => ⟨res, hc, hfq, hfm, sysv_ret_ro fullRodata_ord (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_ord_mul_mont_nohw_alias_ab_spec [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_ord_mul_mont_nohw" ra
      (fun t => a.CanonicalOrd ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * a.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_ord_mul_q (by decide) rfl) :=
  link_call (OrdMulMontNohw.ecp_nistz384_ord_mul_mont_nohw_alias_ab_spec allInfixes.hk_ord_mul_q a old _ _ _ ra (roRestOrd ⋆ R) label?_lord label?_lordc label?_lordk)
    (fun _ ⟨ha, heq, hc⟩ => ⟨ha, heq, by simpa [sep_assoc] using sysv_call_ro fullRodata_ord hc⟩)
    (fun _ _ ⟨res, hc, hfq, hfm, hr⟩ => ⟨res, hc, hfq, hfm, sysv_ret_ro fullRodata_ord (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_ord_mul_mont_nohw_inplace_ab_spec [WellFormedLayout fullProg]
    (a : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_ord_mul_mont_nohw" ra
      (fun t => a.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * a.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_ord_mul_q (by decide) rfl) :=
  link_call (OrdMulMontNohw.ecp_nistz384_ord_mul_mont_nohw_inplace_ab_spec allInfixes.hk_ord_mul_q a _ _ _ ra (roRestOrd ⋆ R) label?_lord label?_lordc label?_lordk)
    (fun _ ⟨ha, heq1, heq2, hc⟩ => ⟨ha, heq1, heq2, sysv_call_ro fullRodata_ord hc⟩)
    (fun _ _ ⟨res, hc, hfq, hfm, hr⟩ => ⟨res, hc, hfq, hfm, sysv_ret_ro fullRodata_ord hr⟩)

theorem ecp_nistz384_ord_mul_mont_adx_spec [WellFormedLayout fullProg]
    (a b old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_ord_mul_mont_adx" ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧
        SysV.Call 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b ⋆ Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_ord_mul_x (by decide) rfl) :=
  link_call (OrdMulMontADX.ecp_nistz384_ord_mul_mont_adx_spec allInfixes.hk_ord_mul_x a b old _ _ _ ra (roRestOrd ⋆ R) label?_lord label?_lordc label?_lordk)
    (fun _ ⟨ha, hb, hc⟩ => ⟨ha, hb, by simpa [sep_assoc] using sysv_call_ro fullRodata_ord hc⟩)
    (fun _ _ ⟨res, hc, hfq, hfm, hr⟩ => ⟨res, hc, hfq, hfm, sysv_ret_ro fullRodata_ord (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_ord_mul_mont_adx_inplace_a_spec [WellFormedLayout fullProg]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_ord_mul_mont_adx" ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 48 (fullRodata ⋆ (Limbs6At t.regs.rdi.toBitVec a ⋆
          Limbs6At t.regs.rdx.toBitVec b) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ (Limbs6At t.regs.rdi.toBitVec res ⋆
          Limbs6At t.regs.rdx.toBitVec b) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_ord_mul_x (by decide) rfl) :=
  link_call (OrdMulMontADX.ecp_nistz384_ord_mul_mont_adx_inplace_a_spec allInfixes.hk_ord_mul_x a b _ _ _ ra (roRestOrd ⋆ R) label?_lord label?_lordc label?_lordk)
    (fun _ ⟨ha, hb, heq, hc⟩ => ⟨ha, hb, heq, by simpa [sep_assoc] using sysv_call_ro fullRodata_ord hc⟩)
    (fun _ _ ⟨res, hc, hfq, hfm, hr⟩ => ⟨res, hc, hfq, hfm, sysv_ret_ro fullRodata_ord (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_ord_mul_mont_adx_inplace_b_spec [WellFormedLayout fullProg]
    (a b : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_ord_mul_mont_adx" ra
      (fun t => a.CanonicalOrd ∧ b.CanonicalOrd ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec b) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * b.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * b.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_ord_mul_x (by decide) rfl) :=
  link_call (OrdMulMontADX.ecp_nistz384_ord_mul_mont_adx_inplace_b_spec allInfixes.hk_ord_mul_x a b _ _ _ ra (roRestOrd ⋆ R) label?_lord label?_lordc label?_lordk)
    (fun _ ⟨ha, hb, heq, hc⟩ => ⟨ha, hb, heq, by simpa [sep_assoc] using sysv_call_ro fullRodata_ord hc⟩)
    (fun _ _ ⟨res, hc, hfq, hfm, hr⟩ => ⟨res, hc, hfq, hfm, sysv_ret_ro fullRodata_ord (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_ord_mul_mont_adx_alias_ab_spec [WellFormedLayout fullProg]
    (a old : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_ord_mul_mont_adx" ra
      (fun t => a.CanonicalOrd ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * a.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_ord_mul_x (by decide) rfl) :=
  link_call (OrdMulMontADX.ecp_nistz384_ord_mul_mont_adx_alias_ab_spec allInfixes.hk_ord_mul_x a old _ _ _ ra (roRestOrd ⋆ R) label?_lord label?_lordc label?_lordk)
    (fun _ ⟨ha, heq, hc⟩ => ⟨ha, heq, by simpa [sep_assoc] using sysv_call_ro fullRodata_ord hc⟩)
    (fun _ _ ⟨res, hc, hfq, hfm, hr⟩ => ⟨res, hc, hfq, hfm, sysv_ret_ro fullRodata_ord (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_ord_mul_mont_adx_inplace_ab_spec [WellFormedLayout fullProg]
    (a : Limbs6) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_ord_mul_mont_adx" ra
      (fun t => a.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 48 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFq = a.toFq * a.toFq * (R_inv_n : Fq) ∧
        res.toFqMont = a.toFqMont * a.toFqMont ∧
        SysV.Ret 48 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_ord_mul_x (by decide) rfl) :=
  link_call (OrdMulMontADX.ecp_nistz384_ord_mul_mont_adx_inplace_ab_spec allInfixes.hk_ord_mul_x a _ _ _ ra (roRestOrd ⋆ R) label?_lord label?_lordc label?_lordk)
    (fun _ ⟨ha, heq1, heq2, hc⟩ => ⟨ha, heq1, heq2, sysv_call_ro fullRodata_ord hc⟩)
    (fun _ _ ⟨res, hc, hfq, hfm, hr⟩ => ⟨res, hc, hfq, hfm, sysv_ret_ro fullRodata_ord hr⟩)

theorem ecp_nistz384_ord_sqr_mont_nohw_spec [WellFormedLayout fullProg]
    (a old : Limbs6) (rep : ℕ) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_ord_sqr_mont_nohw" ra
      (fun t => 1 ≤ rep ∧ rep < 2 ^ 64 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 rep ∧
        a.CanonicalOrd ∧
        SysV.Call 152 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
        SysV.Ret 152 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_ord_sqr_q (by decide) rfl) :=
  link_call (OrdSqrMontNohw.ecp_nistz384_ord_sqr_mont_nohw_spec allInfixes.hk_ord_sqr_q a old rep _ _ _ ra (roRestOrd ⋆ R) label?_lord label?_lordc label?_lordk)
    (fun _ ⟨h1, h2, h3, ha, hc⟩ => ⟨h1, h2, h3, ha, by simpa [sep_assoc] using sysv_call_ro fullRodata_ord hc⟩)
    (fun _ _ ⟨res, hc, hfm, hr⟩ => ⟨res, hc, hfm, sysv_ret_ro fullRodata_ord (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_ord_sqr_mont_nohw_inplace_spec [WellFormedLayout fullProg]
    (a : Limbs6) (rep : ℕ) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_ord_sqr_mont_nohw" ra
      (fun t => 1 ≤ rep ∧ rep < 2 ^ 64 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 rep ∧
        a.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 152 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
        SysV.Ret 152 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_ord_sqr_q (by decide) rfl) :=
  link_call (OrdSqrMontNohw.ecp_nistz384_ord_sqr_mont_nohw_inplace_spec allInfixes.hk_ord_sqr_q a rep _ _ _ ra (roRestOrd ⋆ R) label?_lord label?_lordc label?_lordk)
    (fun _ ⟨h1, h2, h3, ha, heq, hc⟩ => ⟨h1, h2, h3, ha, heq, sysv_call_ro fullRodata_ord hc⟩)
    (fun _ _ ⟨res, hc, hfm, hr⟩ => ⟨res, hc, hfm, sysv_ret_ro fullRodata_ord hr⟩)

theorem ecp_nistz384_ord_sqr_mont_adx_spec [WellFormedLayout fullProg]
    (a old : Limbs6) (rep : ℕ) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_ord_sqr_mont_adx" ra
      (fun t => 1 ≤ rep ∧ rep < 2 ^ 64 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 rep ∧
        a.CanonicalOrd ∧
        SysV.Call 152 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
        SysV.Ret 152 (fullRodata ⋆ (Limbs6At t.regs.rsi.toBitVec a ⋆
          Limbs6At t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_ord_sqr_x (by decide) rfl) :=
  link_call (OrdSqrMontADX.ecp_nistz384_ord_sqr_mont_adx_spec allInfixes.hk_ord_sqr_x a old rep _ _ _ ra (roRestOrd ⋆ R) label?_lord label?_lordc label?_lordk)
    (fun _ ⟨h1, h2, h3, ha, hc⟩ => ⟨h1, h2, h3, ha, by simpa [sep_assoc] using sysv_call_ro fullRodata_ord hc⟩)
    (fun _ _ ⟨res, hc, hfm, hr⟩ => ⟨res, hc, hfm, sysv_ret_ro fullRodata_ord (by simpa [sep_assoc] using hr)⟩)

theorem ecp_nistz384_ord_sqr_mont_adx_inplace_spec [WellFormedLayout fullProg]
    (a : Limbs6) (rep : ℕ) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_ord_sqr_mont_adx" ra
      (fun t => 1 ≤ rep ∧ rep < 2 ^ 64 ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 rep ∧
        a.CanonicalOrd ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 152 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec a ⋆ R) ra t)
      (fun t st => ∃ res : Limbs6,
        res.CanonicalOrd ∧ res.toFqMont = a.toFqMont ^ (2 ^ rep) ∧
        SysV.Ret 152 (fullRodata ⋆ Limbs6At t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_ord_sqr_x (by decide) rfl) :=
  link_call (OrdSqrMontADX.ecp_nistz384_ord_sqr_mont_adx_inplace_spec allInfixes.hk_ord_sqr_x a rep _ _ _ ra (roRestOrd ⋆ R) label?_lord label?_lordc label?_lordk)
    (fun _ ⟨h1, h2, h3, ha, heq, hc⟩ => ⟨h1, h2, h3, ha, heq, sysv_call_ro fullRodata_ord hc⟩)
    (fun _ _ ⟨res, hc, hfm, hr⟩ => ⟨res, hc, hfm, sysv_ret_ro fullRodata_ord hr⟩)

theorem ecp_nistz384_select_w5_nohw_spec [WellFormedLayout fullProg]
    (tbl : List RawJacobianPoint) (old : RawJacobianPoint) (ra : Int64) (R : DataMem → Prop)
    (hlone_align : (let := fullProg.toExecutable.labels; (label! ".LOne").toBitVec.toNat % 16 = 0)) :
    CallSpec fullProg "ecp_nistz384_select_w5_nohw" ra
      (fun t => tbl.length = 16 ∧ t.regs.rsi.toBitVec.toNat % 16 = 0 ∧
        SysV.Call 0 (fullRodata ⋆ (JacTableAt t.regs.rsi.toBitVec tbl ⋆
          JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.rdx.toBitVec.take 32).toNat
        SysV.Ret 0 (fullRodata ⋆ (JacTableAt t.regs.rsi.toBitVec tbl ⋆
          JacAt t.regs.rdi.toBitVec (select1 .zero tbl idx)) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_w5_nohw (by decide) rfl) :=
  link_call (SelectW5.ecp_nistz384_select_w5_nohw_spec allInfixes.hk_w5_nohw tbl old _ ra (roRestLOne128 ⋆ R)
      label?_lone (by dsimp only at hlone_align; rwa [Labels.label!_of_label? label?_lone] at hlone_align))
    (fun _ ⟨hl, ha, hc⟩ => ⟨hl, ha, by simpa [sep_assoc] using sysv_call_ro fullRodata_lone128 hc⟩)
    (fun _ _ hr => sysv_ret_ro fullRodata_lone128 (by simpa [sep_assoc] using hr))

theorem ecp_nistz384_select_w5_avx2_spec [WellFormedLayout fullProg]
    (tbl : List RawJacobianPoint) (old : RawJacobianPoint) (ra : Int64) (R : DataMem → Prop)
    (hlone_align : (let := fullProg.toExecutable.labels; (label! ".LOne").toBitVec.toNat % 32 = 0)) :
    CallSpec fullProg "ecp_nistz384_select_w5_avx2" ra
      (fun t => tbl.length = 16 ∧
        SysV.Call 0 (fullRodata ⋆ (JacTableAt t.regs.rsi.toBitVec tbl ⋆
          JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.rdx.toBitVec.take 32).toNat
        SysV.Ret 0 (fullRodata ⋆ (JacTableAt t.regs.rsi.toBitVec tbl ⋆
          JacAt t.regs.rdi.toBitVec (select1 .zero tbl idx)) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_w5_avx2 (by decide) rfl) :=
  link_call (SelectW5.ecp_nistz384_select_w5_avx2_spec allInfixes.hk_w5_avx2 tbl old _ _ ra (roRestLOneLTwo ⋆ R)
      label?_lone label?_ltwo
      (by dsimp only at hlone_align; rwa [Labels.label!_of_label? label?_lone] at hlone_align)
      (ltwo_align_of_lone_align (by dsimp only at hlone_align; rwa [Labels.label!_of_label? label?_lone] at hlone_align)))
    (fun _ ⟨hl, hc⟩ => ⟨hl, by simpa [sep_assoc] using sysv_call_ro2 fullRodata_lone_ltwo hc⟩)
    (fun _ _ hr => sysv_ret_ro2 fullRodata_lone_ltwo (by simpa [sep_assoc] using hr))

theorem ecp_nistz384_select_w6_nohw_spec [WellFormedLayout fullProg]
    (tbl : List RawAffinePoint) (old : RawAffinePoint) (ra : Int64) (R : DataMem → Prop)
    (hlone_align : (let := fullProg.toExecutable.labels; (label! ".LOne").toBitVec.toNat % 16 = 0)) :
    CallSpec fullProg "ecp_nistz384_select_w6_nohw" ra
      (fun t => tbl.length = 32 ∧ t.regs.rsi.toBitVec.toNat % 16 = 0 ∧
        SysV.Call 0 (fullRodata ⋆ (AffTableAt t.regs.rsi.toBitVec tbl ⋆
          AffAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.rdx.toBitVec.take 32).toNat
        SysV.Ret 0 (fullRodata ⋆ (AffTableAt t.regs.rsi.toBitVec tbl ⋆
          AffAt t.regs.rdi.toBitVec (select1 .zero tbl idx)) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_w6_nohw (by decide) rfl) :=
  link_call (SelectW6.ecp_nistz384_select_w6_nohw_spec allInfixes.hk_w6_nohw tbl old _ ra (roRestLOne128 ⋆ R)
      label?_lone (by dsimp only at hlone_align; rwa [Labels.label!_of_label? label?_lone] at hlone_align))
    (fun _ ⟨hl, ha, hc⟩ => ⟨hl, ha, by simpa [sep_assoc] using sysv_call_ro fullRodata_lone128 hc⟩)
    (fun _ _ hr => sysv_ret_ro fullRodata_lone128 (by simpa [sep_assoc] using hr))

theorem ecp_nistz384_select_w6_avx2_spec [WellFormedLayout fullProg]
    (tbl : List RawAffinePoint) (old : RawAffinePoint) (ra : Int64) (R : DataMem → Prop)
    (hlone_align : (let := fullProg.toExecutable.labels; (label! ".LOne").toBitVec.toNat % 32 = 0)) :
    CallSpec fullProg "ecp_nistz384_select_w6_avx2" ra
      (fun t => tbl.length = 32 ∧ t.regs.rsi.toBitVec.toNat % 32 = 0 ∧
        SysV.Call 0 (fullRodata ⋆ (AffTableAt t.regs.rsi.toBitVec tbl ⋆
          AffAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st =>
        let idx := (t.regs.rdx.toBitVec.take 32).toNat
        SysV.Ret 0 (fullRodata ⋆ (AffTableAt t.regs.rsi.toBitVec tbl ⋆
          AffAt t.regs.rdi.toBitVec (select1 .zero tbl idx)) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_w6_avx2 (by decide) rfl) :=
  link_call (SelectW6.ecp_nistz384_select_w6_avx2_spec allInfixes.hk_w6_avx2 tbl old _ _ ra (roRestLOneLTwo ⋆ R)
      label?_lone label?_ltwo
      (by dsimp only at hlone_align; rwa [Labels.label!_of_label? label?_lone] at hlone_align)
      (ltwo_align_of_lone_align (by dsimp only at hlone_align; rwa [Labels.label!_of_label? label?_lone] at hlone_align)))
    (fun _ ⟨hl, ha, hc⟩ => ⟨hl, ha, by simpa [sep_assoc] using sysv_call_ro2 fullRodata_lone_ltwo hc⟩)
    (fun _ _ hr => sysv_ret_ro2 fullRodata_lone_ltwo (by simpa [sep_assoc] using hr))

theorem ecp_nistz384_point_double_nohw_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_point_double_nohw" ra
      (fun t => JacobianRep raw1 P ∧
        SysV.Call 400 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 400 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_dbl_q (by decide) rfl) :=
  link_call (PointDouble.ecp_nistz384_point_double_nohw_spec allInfixes.hk_dbl_q
      allInfixes.hk_m2_q allInfixes.hk_add_q allInfixes.hk_sf_q allInfixes.hk_sub_q
      allInfixes.hk_mul_q allInfixes.hk_sqr_q raw1 old P _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, hc⟩ => ⟨h1, by simpa [sep_assoc] using sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field (by simpa [sep_assoc] using hret)⟩)

theorem ecp_nistz384_point_double_nohw_inplace_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_point_double_nohw" ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 400 (fullRodata ⋆ JacAt t.regs.rdi.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 400 (fullRodata ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_dbl_q (by decide) rfl) :=
  link_call (PointDouble.ecp_nistz384_point_double_nohw_inplace_spec allInfixes.hk_dbl_q
      allInfixes.hk_m2_q allInfixes.hk_add_q allInfixes.hk_sf_q allInfixes.hk_sub_q
      allInfixes.hk_mul_q allInfixes.hk_sqr_q raw1 P _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, heq, hc⟩ => ⟨h1, heq, sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field hret⟩)

theorem ecp_nistz384_point_double_adx_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_point_double_adx" ra
      (fun t => JacobianRep raw1 P ∧
        SysV.Call 400 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 400 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_dbl_x (by decide) rfl) :=
  link_call (PointDouble.ecp_nistz384_point_double_adx_spec allInfixes.hk_dbl_x
      allInfixes.hk_m2_x allInfixes.hk_add_x allInfixes.hk_sf_x allInfixes.hk_sub_x
      allInfixes.hk_mul_x allInfixes.hk_sqr_x raw1 old P _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, hc⟩ => ⟨h1, by simpa [sep_assoc] using sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field (by simpa [sep_assoc] using hret)⟩)

theorem ecp_nistz384_point_double_adx_inplace_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_point_double_adx" ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 400 (fullRodata ⋆ JacAt t.regs.rdi.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 400 (fullRodata ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_dbl_x (by decide) rfl) :=
  link_call (PointDouble.ecp_nistz384_point_double_adx_inplace_spec allInfixes.hk_dbl_x
      allInfixes.hk_m2_x allInfixes.hk_add_x allInfixes.hk_sf_x allInfixes.hk_sub_x
      allInfixes.hk_mul_x allInfixes.hk_sqr_x raw1 P _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, heq, hc⟩ => ⟨h1, heq, sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field hret⟩)

theorem ecp_nistz384_point_add_affine_nohw_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (ra : Int64) (R : DataMem → Prop)
    (hlone_align : (let := fullProg.toExecutable.labels; (label! ".LOne").toBitVec.toNat % 16 = 0)) :
    CallSpec fullProg "ecp_nistz384_point_add_affine_nohw" ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        SysV.Call 880 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          AffAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q.toJacobian) ∧
        SysV.Ret 880 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          AffAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_paff_q (by decide) rfl) :=
  link_call (PointAddAffine.ecp_nistz384_point_add_affine_nohw_spec allInfixes.hk_paff_q
      allInfixes.hk_sf_q allInfixes.hk_sub_q allInfixes.hk_mul_q allInfixes.hk_sqr_q
      raw1 old raw2 P Q _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, h2, hne, hc⟩ => ⟨h1, h2, hne,
      lone_mont_align_of_lone_align (by dsimp only at hlone_align; rwa [Labels.label!_of_label? label?_lone] at hlone_align),
      by simpa [sep_assoc] using sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field (by simpa [sep_assoc] using hret)⟩)

theorem ecp_nistz384_point_add_affine_nohw_inplace_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (ra : Int64) (R : DataMem → Prop)
    (hlone_align : (let := fullProg.toExecutable.labels; (label! ".LOne").toBitVec.toNat % 16 = 0)) :
    CallSpec fullProg "ecp_nistz384_point_add_affine_nohw" ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        SysV.Call 880 (fullRodata ⋆ (JacAt t.regs.rdi.toBitVec raw1 ⋆
          AffAt t.regs.rdx.toBitVec raw2) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q.toJacobian) ∧
        SysV.Ret 880 (fullRodata ⋆ (JacAt t.regs.rdi.toBitVec res ⋆
          AffAt t.regs.rdx.toBitVec raw2) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_paff_q (by decide) rfl) :=
  link_call (PointAddAffine.ecp_nistz384_point_add_affine_nohw_inplace_spec allInfixes.hk_paff_q
      allInfixes.hk_sf_q allInfixes.hk_sub_q allInfixes.hk_mul_q allInfixes.hk_sqr_q
      raw1 raw2 P Q _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, h2, heq, hne, hc⟩ => ⟨h1, h2, heq, hne,
      lone_mont_align_of_lone_align (by dsimp only at hlone_align; rwa [Labels.label!_of_label? label?_lone] at hlone_align),
      by simpa [sep_assoc] using sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field (by simpa [sep_assoc] using hret)⟩)

theorem ecp_nistz384_point_add_affine_adx_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (ra : Int64) (R : DataMem → Prop)
    (hlone_align : (let := fullProg.toExecutable.labels; (label! ".LOne").toBitVec.toNat % 16 = 0)) :
    CallSpec fullProg "ecp_nistz384_point_add_affine_adx" ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        SysV.Call 880 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          AffAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q.toJacobian) ∧
        SysV.Ret 880 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          AffAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_paff_x (by decide) rfl) :=
  link_call (PointAddAffine.ecp_nistz384_point_add_affine_adx_spec allInfixes.hk_paff_x
      allInfixes.hk_sf_x allInfixes.hk_sub_x allInfixes.hk_mul_x allInfixes.hk_sqr_x
      raw1 old raw2 P Q _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, h2, hne, hc⟩ => ⟨h1, h2, hne,
      lone_mont_align_of_lone_align (by dsimp only at hlone_align; rwa [Labels.label!_of_label? label?_lone] at hlone_align),
      by simpa [sep_assoc] using sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field (by simpa [sep_assoc] using hret)⟩)

theorem ecp_nistz384_point_add_affine_adx_inplace_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 : RawJacobianPoint) (raw2 : RawAffinePoint)
    (P : JacobianPoint) (Q : AffinePoint) (ra : Int64) (R : DataMem → Prop)
    (hlone_align : (let := fullProg.toExecutable.labels; (label! ".LOne").toBitVec.toNat % 16 = 0)) :
    CallSpec fullProg "ecp_nistz384_point_add_affine_adx" ra
      (fun t => JacobianRep raw1 P ∧ AffineRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        (P = Q.toJacobian → P = 0 ∨ P + P = 0) ∧
        SysV.Call 880 (fullRodata ⋆ (JacAt t.regs.rdi.toBitVec raw1 ⋆
          AffAt t.regs.rdx.toBitVec raw2) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q.toJacobian) ∧
        SysV.Ret 880 (fullRodata ⋆ (JacAt t.regs.rdi.toBitVec res ⋆
          AffAt t.regs.rdx.toBitVec raw2) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_paff_x (by decide) rfl) :=
  link_call (PointAddAffine.ecp_nistz384_point_add_affine_adx_inplace_spec allInfixes.hk_paff_x
      allInfixes.hk_sf_x allInfixes.hk_sub_x allInfixes.hk_mul_x allInfixes.hk_sqr_x
      raw1 raw2 P Q _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, h2, heq, hne, hc⟩ => ⟨h1, h2, heq, hne,
      lone_mont_align_of_lone_align (by dsimp only at hlone_align; rwa [Labels.label!_of_label? label?_lone] at hlone_align),
      by simpa [sep_assoc] using sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field (by simpa [sep_assoc] using hret)⟩)

theorem ecp_nistz384_point_add_nohw_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 raw2 old : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_point_add_nohw" ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧
        SysV.Call 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_padd_q (by decide) rfl) :=
  link_call (PointAdd.ecp_nistz384_point_add_nohw_spec allInfixes.hk_padd_q allInfixes.hk_dbl_q
      allInfixes.hk_m2_q allInfixes.hk_add_q allInfixes.hk_sf_q allInfixes.hk_sub_q
      allInfixes.hk_mul_q allInfixes.hk_sqr_q raw1 raw2 old P Q _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, h2, hc⟩ => ⟨h1, h2, by simpa [sep_assoc] using sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field (by simpa [sep_assoc] using hret)⟩)

theorem ecp_nistz384_point_add_nohw_inplace_a_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_point_add_nohw" ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 1024 (fullRodata ⋆ (JacAt t.regs.rdi.toBitVec raw1 ⋆
          JacAt t.regs.rdx.toBitVec raw2) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (fullRodata ⋆ (JacAt t.regs.rdi.toBitVec res ⋆
          JacAt t.regs.rdx.toBitVec raw2) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_padd_q (by decide) rfl) :=
  link_call (PointAdd.ecp_nistz384_point_add_nohw_inplace_a_spec allInfixes.hk_padd_q allInfixes.hk_dbl_q
      allInfixes.hk_m2_q allInfixes.hk_add_q allInfixes.hk_sf_q allInfixes.hk_sub_q
      allInfixes.hk_mul_q allInfixes.hk_sqr_q raw1 raw2 P Q _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, h2, heq, hc⟩ => ⟨h1, h2, heq, by simpa [sep_assoc] using sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field (by simpa [sep_assoc] using hret)⟩)

theorem ecp_nistz384_point_add_nohw_inplace_b_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_point_add_nohw" ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec raw2) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_padd_q (by decide) rfl) :=
  link_call (PointAdd.ecp_nistz384_point_add_nohw_inplace_b_spec allInfixes.hk_padd_q allInfixes.hk_dbl_q
      allInfixes.hk_m2_q allInfixes.hk_add_q allInfixes.hk_sf_q allInfixes.hk_sub_q
      allInfixes.hk_mul_q allInfixes.hk_sqr_q raw1 raw2 P Q _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, h2, heq, hc⟩ => ⟨h1, h2, heq, by simpa [sep_assoc] using sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field (by simpa [sep_assoc] using hret)⟩)

theorem ecp_nistz384_point_add_nohw_alias_ab_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_point_add_nohw" ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_padd_q (by decide) rfl) :=
  link_call (PointAdd.ecp_nistz384_point_add_nohw_alias_ab_spec allInfixes.hk_padd_q allInfixes.hk_dbl_q
      allInfixes.hk_m2_q allInfixes.hk_add_q allInfixes.hk_sf_q allInfixes.hk_sub_q
      allInfixes.hk_mul_q allInfixes.hk_sqr_q raw1 old P _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, heq, hc⟩ => ⟨h1, heq, by simpa [sep_assoc] using sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field (by simpa [sep_assoc] using hret)⟩)

theorem ecp_nistz384_point_add_nohw_inplace_ab_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_point_add_nohw" ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (fullRodata ⋆ JacAt t.regs.rdi.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (fullRodata ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_padd_q (by decide) rfl) :=
  link_call (PointAdd.ecp_nistz384_point_add_nohw_inplace_ab_spec allInfixes.hk_padd_q allInfixes.hk_dbl_q
      allInfixes.hk_m2_q allInfixes.hk_add_q allInfixes.hk_sf_q allInfixes.hk_sub_q
      allInfixes.hk_mul_q allInfixes.hk_sqr_q raw1 P _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, heq1, heq2, hc⟩ => ⟨h1, heq1, heq2, sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field hret⟩)

theorem ecp_nistz384_point_add_adx_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 raw2 old : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_point_add_adx" ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧
        SysV.Call 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_padd_x (by decide) rfl) :=
  link_call (PointAdd.ecp_nistz384_point_add_adx_spec allInfixes.hk_padd_x allInfixes.hk_dbl_x
      allInfixes.hk_m2_x allInfixes.hk_add_x allInfixes.hk_sf_x allInfixes.hk_sub_x
      allInfixes.hk_mul_x allInfixes.hk_sqr_x raw1 raw2 old P Q _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, h2, hc⟩ => ⟨h1, h2, by simpa [sep_assoc] using sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field (by simpa [sep_assoc] using hret)⟩)

theorem ecp_nistz384_point_add_adx_inplace_a_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_point_add_adx" ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 1024 (fullRodata ⋆ (JacAt t.regs.rdi.toBitVec raw1 ⋆
          JacAt t.regs.rdx.toBitVec raw2) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (fullRodata ⋆ (JacAt t.regs.rdi.toBitVec res ⋆
          JacAt t.regs.rdx.toBitVec raw2) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_padd_x (by decide) rfl) :=
  link_call (PointAdd.ecp_nistz384_point_add_adx_inplace_a_spec allInfixes.hk_padd_x allInfixes.hk_dbl_x
      allInfixes.hk_m2_x allInfixes.hk_add_x allInfixes.hk_sf_x allInfixes.hk_sub_x
      allInfixes.hk_mul_x allInfixes.hk_sqr_x raw1 raw2 P Q _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, h2, heq, hc⟩ => ⟨h1, h2, heq, by simpa [sep_assoc] using sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field (by simpa [sep_assoc] using hret)⟩)

theorem ecp_nistz384_point_add_adx_inplace_b_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_point_add_adx" ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec raw2) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_padd_x (by decide) rfl) :=
  link_call (PointAdd.ecp_nistz384_point_add_adx_inplace_b_spec allInfixes.hk_padd_x allInfixes.hk_dbl_x
      allInfixes.hk_m2_x allInfixes.hk_add_x allInfixes.hk_sf_x allInfixes.hk_sub_x
      allInfixes.hk_mul_x allInfixes.hk_sqr_x raw1 raw2 P Q _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, h2, heq, hc⟩ => ⟨h1, h2, heq, by simpa [sep_assoc] using sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field (by simpa [sep_assoc] using hret)⟩)

theorem ecp_nistz384_point_add_adx_alias_ab_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_point_add_adx" ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec old) ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (fullRodata ⋆ (JacAt t.regs.rsi.toBitVec raw1 ⋆
          JacAt t.regs.rdi.toBitVec res) ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_padd_x (by decide) rfl) :=
  link_call (PointAdd.ecp_nistz384_point_add_adx_alias_ab_spec allInfixes.hk_padd_x allInfixes.hk_dbl_x
      allInfixes.hk_m2_x allInfixes.hk_add_x allInfixes.hk_sf_x allInfixes.hk_sub_x
      allInfixes.hk_mul_x allInfixes.hk_sqr_x raw1 old P _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, heq, hc⟩ => ⟨h1, heq, by simpa [sep_assoc] using sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field (by simpa [sep_assoc] using hret)⟩)

theorem ecp_nistz384_point_add_adx_inplace_ab_spec [WellFormedLayout fullProg] [Fact p.Prime]
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop) :
    CallSpec fullProg "ecp_nistz384_point_add_adx" ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (fullRodata ⋆ JacAt t.regs.rdi.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (fullRodata ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      (Kraken.Program.mem_labels_of_infix allInfixes.hk_padd_x (by decide) rfl) :=
  link_call (PointAdd.ecp_nistz384_point_add_adx_inplace_ab_spec allInfixes.hk_padd_x allInfixes.hk_dbl_x
      allInfixes.hk_m2_x allInfixes.hk_add_x allInfixes.hk_sf_x allInfixes.hk_sub_x
      allInfixes.hk_mul_x allInfixes.hk_sqr_x raw1 P _ _ ra (roRestField ⋆ R) label?_lpoly label?_lone_mont)
    (fun _ ⟨h1, heq1, heq2, hc⟩ => ⟨h1, heq1, heq2, sysv_call_ro2 fullRodata_field hc⟩)
    (fun _ _ ⟨res, hr, hret⟩ => ⟨res, hr, sysv_ret_ro2 fullRodata_field hret⟩)

end P384.Linked
