/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_solve_bytes_seeded
public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_extend
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_check_model
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.ModelSound
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Alignment, Region-Restore & SAT Extension Helpers (`Proofs.Search.SolveBytesHelpers`)

Provides pure alignment/DIMACS-variable lemmas, workspace region-restoration adapters (`region hp
1152 ⋆ region (hp - 2304#64) 2304 ⋆ ArrSet h' ArrayFieldTag.all vs' ⋆ Pad → region work_ptr
wlen`), and the `r = 10#64` SAT extension + `kissat_check_model` tail lemma for
`kissat_solve_bytes_seeded` (`set_option framecalc.check true`, zero `Proof.*` imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Search

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Search

/-! ## 1. Alignment, Byte Array, and DIMACS Variable Bridges -/

/-- Alignment byte padding modulo `8` computed by `(8 - (p & 7)) & 7`. -/
@[expose] public def alignPad (p : BitVec 64) : Nat := (8 - p.toNat % 8) % 8

public theorem alignPad_lt8 (p : BitVec 64) : alignPad p < 8 :=
  Nat.mod_lt _ (by decide)

public theorem align_pad_bv_eq (p : BitVec 64) :
    (((8 - (p &&& 7)) &&& 7 : Val i64)) = BitVec.ofNat 64 (alignPad p) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (p &&& 7#64).toNat = p.toNat % 8 := by
    have h7 : (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 := rfl
    rw [BitVec.toNat_and, h7, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (8#64 - (p &&& 7#64)).toNat = 8 - p.toNat % 8 := by
    rw [BitVec.toNat_sub, h1]
    have : p.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [h8]
    omega
  have h3 : (((8#64 - (p &&& 7#64)) &&& 7#64)).toNat = (8 - p.toNat % 8) % 8 := by
    have h7 : (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 := rfl
    rw [BitVec.toNat_and, h2, h7, Nat.and_two_pow_sub_one_eq_mod]
  change (((8#64 - (p &&& 7#64)) &&& 7#64)).toNat = (BitVec.ofNat 64 (alignPad p)).toNat
  rw [h3, BitVec.toNat_ofNat]
  unfold alignPad
  omega

public theorem bv_sub_not0_le {p : BitVec 64} {n : Nat} (h : p.toNat + n < 2 ^ 64) :
    BitVec.ofNat 64 n ≤ ~~~0#64 - p := by
  rw [BitVec.le_def]
  have hmax : (~~~(0#64 : BitVec 64)).toNat = 2 ^ 64 - 1 := by decide
  rw [BitVec.toNat_sub, hmax, BitVec.toNat_ofNat]
  have hp : p.toNat < 2 ^ 64 := p.isLt
  omega

private theorem int_toBytes1_bv8 (v : BitVec 8) :
    Int.toBytes i8.bytes (BitVec.setWidth (8 * i8.bytes) (toBits i8 v)).toInt =
      [UInt8.ofBitVec v] := by
  change Int.toBytes 1 v.toInt = [UInt8.ofBitVec v]
  rw [Int.toBytes.eq_2, Int.toBytes.eq_1]
  congr 1
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [Int.take, BitVec.toInt]
  have hv := v.isLt
  split <;> omega

private theorem bytesOf_i8 (xs : List (BitVec 8)) :
    bytesOf (t := i8) xs = xs.map UInt8.ofBitVec := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    unfold bytesOf at ih ⊢
    rw [List.flatMap_cons, List.map_cons, int_toBytes1_bv8, ih]
    rfl

public theorem array_i8_to_bytes {a : BitVec 64} {xs : List (BitVec 8)}
    (hlen : xs.length ≤ 2 ^ 64) {m : Mem 64} (h : array (t := i8) a xs m) :
    bytes a (xs.map UInt8.ofBitVec) m := by
  have hm := array_eq_bytesOf (t := i8) a xs (by change 1 * xs.length ≤ 2 ^ 64; omega) h
  rw [bytesOf_i8] at hm
  exact hm.symm

private theorem parseClauseAux_vars_pos : ∀ (fuel mv : Nat) (acc : List (Literal Nat))
    (bs : List UInt8) (cl : CNF.Clause Nat) (rest : List UInt8),
    (∀ l ∈ acc, 1 ≤ l.1) →
    Ref.parseClauseAux fuel mv acc bs = some (cl, rest) →
    ∀ l ∈ cl.literals, 1 ≤ l.1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ k ih =>
    intro mv acc bs cl rest hacc h
    dsimp only [Ref.parseClauseAux] at h
    rw [Dimacs.parseClauseAux.eq_2,
      show Dimacs.skipWsComments = Ref.skipWsComments from rfl,
      show Dimacs.parseNat = Ref.parseNat from rfl] at h
    cases hsk : Ref.skipWsComments bs with
    | nil => simp [hsk] at h
    | cons b bs1 =>
      simp only [hsk] at h
      by_cases hb : b = 45
      · subst hb
        cases hpn : Ref.parseNat bs1 with
        | none => simp [hpn] at h
        | some vr =>
          rcases vr with ⟨v, r1⟩
          simp only [hpn] at h
          split at h
          · rename_i hcnd
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcnd
            exact ih mv ((v, false) :: acc) r1 cl rest
              (fun l hl => by
                rcases List.mem_cons.mp hl with rfl | hl'
                · exact hcnd.1
                · exact hacc l hl') h
          · cases h
      · have hne : ∀ rest', b :: bs1 ≠ 45 :: rest' := fun _ heq => hb (List.cons.inj heq).1
        split at h
        · cases h
        · rename_i heq
          exact absurd heq (hne _)
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          cases hpn : Ref.parseNat (b :: bs1) with
          | none => simp [hpn] at h
          | some vr =>
            rcases vr with ⟨v, r1⟩
            rw [hpn] at h
            cases v with
            | zero =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              intro l hl
              rw [Std.Internal.Sat.CNF.Clause.literals_ofLiterals] at hl
              exact hacc l (List.mem_reverse.mp hl)
            | succ v' =>
              simp only at h
              split at h
              · exact ih mv ((v' + 1, true) :: acc) r1 cl rest
                  (fun l hl => by
                    rcases List.mem_cons.mp hl with rfl | hl'
                    · omega
                    · exact hacc l hl') h
              · cases h

private theorem parseClauses_vars_pos : ∀ (nc mv : Nat) (cnf0 : CNF Nat) (bs : List UInt8)
    (cnf : CNF Nat), Ref.CnfVarsPos cnf0 →
    Ref.parseClauses mv nc cnf0 bs = some cnf → Ref.CnfVarsPos cnf := by
  intro nc
  induction nc with
  | zero =>
    intro mv cnf0 bs cnf h0 h
    dsimp only [Ref.parseClauses] at h
    rw [Dimacs.parseClauses.eq_1, show Dimacs.skipWsComments = Ref.skipWsComments from rfl] at h
    split at h
    · cases h; exact h0
    · cases h
  | succ k ih =>
    intro mv cnf0 bs cnf h0 h
    dsimp only [Ref.parseClauses] at h
    rw [Dimacs.parseClauses.eq_2, show Dimacs.parseClause = Ref.parseClause from rfl] at h
    cases hpc : Ref.parseClause mv bs with
    | none => simp [hpc] at h
    | some cr =>
      rcases cr with ⟨cl, bs'⟩
      simp only [hpc, Bind.bind, Option.bind] at h
      have hcl : ∀ l ∈ cl.literals, 1 ≤ l.1 :=
        parseClauseAux_vars_pos (bs.length + 1) mv [] bs cl bs' (fun _ hl => by cases hl) hpc
      exact ih mv (cnf0.add cl) bs' cnf (Ref.cnfVarsPos_add h0 hcl) h

public theorem parseDimacs_cnfVarsPos {bs : List UInt8} {cnf : CNF Nat}
    (h : Ref.parseDimacs bs = some cnf) : Ref.CnfVarsPos cnf := by
  unfold Ref.parseDimacs at h
  cases hh : Ref.parseHeader bs with
  | none => simp [hh] at h
  | some t =>
    rcases t with ⟨mv, nc, rest⟩
    simp only [hh, Bind.bind, Option.bind] at h
    exact parseClauses_vars_pos nc mv Std.Internal.Sat.CNF.empty rest cnf Ref.cnfVarsPos_empty h

public theorem fullFixedBytes_ge_1472 (mv : Nat) : 1472 ≤ fullFixedBytes mv := by
  unfold fullFixedBytes; omega

/-! ## 2. Region Restoration & `kissat_check_model` Splitting -/

private theorem hdrAt_to_region {h : FullHdr} {hp : BitVec 64} {m : Mem 64}
    (hm : Eq (h.At hp) m) : region hp 1152 m := by
  have hr : region hp h.toBytes.length m := bytes_to_region hm
  simpa only [FullHdr.toBytes_length] using hr

private theorem ext_to_region {hp : BitVec 64} {ext : List (BitVec 64)} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hm : array64 (hp - 2304#64) ext m) :
    region (hp - 2304#64) 2304 m := by
  rw [array64_eq_array] at hm
  have hr := array_to_region (t := i64) (by rw [hm6.len]; decide) hm
  simpa only [Ty.bytes, Ty.size, hm6.len] using hr

public theorem restore_work_region {work_ptr : BitVec 64} {wlen : Nat}
    {h0 h' : FullHdr} {ext' : List (BitVec 64)} {vs' : ArrVals}
    {Pad R : Mem 64 → Prop} {cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {m : Mem 64}
    (hwlen : wlen ≤ 2 ^ 64) (hfit : alignPad work_ptr ≤ wlen)
    (hmd0 : h0.min_depth.toNat ≤ 1000)
    (hm6' : M6Geom (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
      ext')
    (hc' : CompactCfgCompat h0 h') (hb' : SearchHdrBounds h')
    (hl' : ArrLensOk h' ArrayFieldTag.all vs')
    (hreg : ∀ m_body,
      (region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
        1152 ⋆
       region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
         2304#64) 2304 ⋆ ArrRegionSet h0 ArrayFieldTag.all ⋆ Pad) m_body →
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) (wlen - alignPad work_ptr) m_body)
    (hm : (bytes cnf_ptr cnfBytes ⋆
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
        1152 ⋆
      array64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
        2304#64) ext' ⋆ ArrSet h' ArrayFieldTag.all vs' ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆ R) m) :
    (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m := by
  let work_base := work_ptr + BitVec.ofNat 64 (alignPad work_ptr)
  let hp := work_base + BitVec.ofNat 64 fullM6ExtBytes
  have harr : ∀ m_a, ArrSet h' ArrayFieldTag.all vs' m_a →
      ArrRegionSet h0 ArrayFieldTag.all m_a := by
    intro m_a ha
    have ha' := arrSet_to_arrRegionSet ArrayFieldTag.all hl'
      (expectedArrLen_mul_bytes_le hb' (hc'.min_depth_eq ▸ hmd0)) m_a ha
    rwa [ArrRegionSet.congr_compat hc' ArrayFieldTag.all] at ha'
  have hext : ∀ m_e, array64 (hp - 2304#64) ext' m_e → region (hp - 2304#64) 2304 m_e :=
    fun _ => ext_to_region hm6'
  have hm_pre : ((region hp 1152 ⋆ region (hp - 2304#64) 2304 ⋆
      ArrRegionSet h0 ArrayFieldTag.all ⋆ Pad) ⋆
      (region work_ptr (alignPad work_ptr) ⋆ bytes cnf_ptr cnfBytes ⋆ R)) m := by
    change (bytes cnf_ptr cnfBytes ⋆ region hp 1152 ⋆ array64 (hp - 2304#64) ext' ⋆
      ArrSet h' ArrayFieldTag.all vs' ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R) m at hm
    sep_frame hm using [hext, harr]
  have hm_wb : ((region work_ptr (alignPad work_ptr) ⋆
      region work_base (wlen - alignPad work_ptr)) ⋆
      (bytes cnf_ptr cnfBytes ⋆ R)) m := by
    have ht := sep_mono hreg hm_pre
    change (region work_base (wlen - alignPad work_ptr) ⋆
      (region work_ptr (alignPad work_ptr) ⋆ bytes cnf_ptr cnfBytes ⋆ R)) m at ht
    fperm ht
  dsimp only [work_base] at hm_wb
  rw [region_merge_eq (by omega) hwlen] at hm_wb
  fperm hm_wb

public theorem restore_work_region_from_hdr {work_ptr : BitVec 64} {wlen : Nat}
    {h0 h' hh : FullHdr} {ext' : List (BitVec 64)} {vs' : ArrVals}
    {Pad R : Mem 64 → Prop} {cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {m : Mem 64}
    (hwlen : wlen ≤ 2 ^ 64) (hfit : alignPad work_ptr ≤ wlen)
    (hmd0 : h0.min_depth.toNat ≤ 1000)
    (hm6' : M6Geom (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
      ext')
    (hc' : CompactCfgCompat h0 h') (hb' : SearchHdrBounds h')
    (hl' : ArrLensOk h' ArrayFieldTag.all vs')
    (hreg : ∀ m_body,
      (region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
        1152 ⋆
       region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
         2304#64) 2304 ⋆ ArrRegionSet h0 ArrayFieldTag.all ⋆ Pad) m_body →
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) (wlen - alignPad work_ptr) m_body)
    (hm : (bytes cnf_ptr cnfBytes ⋆
      Eq (hh.At (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)) ⋆
      array64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
        2304#64) ext' ⋆ ArrSet h' ArrayFieldTag.all vs' ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆ R) m) :
    (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m := by
  let hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes
  have hhdr : ∀ m_h, Eq (hh.At hp) m_h → region hp 1152 m_h := fun _ => hdrAt_to_region
  refine restore_work_region hwlen hfit hmd0 hm6' hc' hb' hl' hreg ?_
  change (bytes cnf_ptr cnfBytes ⋆ Eq (hh.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
    ArrSet h' ArrayFieldTag.all vs' ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R) m at hm
  change (bytes cnf_ptr cnfBytes ⋆ region hp 1152 ⋆ array64 (hp - 2304#64) ext' ⋆
    ArrSet h' ArrayFieldTag.all vs' ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R) m
  sep_frame hm using [hhdr]

private theorem arrVals_to_region_all {h : FullHdr} {vs : ArrVals}
    (hb : SearchHdrBounds h) (hmd : h.min_depth.toNat ≤ 1000)
    (hl : ArrLensOk h ArrayFieldTag.all vs) {m : Mem 64}
    (hm : (bytes h.values (vs.values.map UInt8.ofBitVec) ⋆
      ArrSet h (ArrayFieldTag.all.filter (· ≠ .values)) vs) m) :
    ArrRegionSet h ArrayFieldTag.all m := by
  have hfit := expectedArrLen_mul_bytes_le hb hmd
  have hvlen : vs.values.length = expectedArrLen h .values := hl .values (ArrayFieldTag.mem_all _)
  have hv_reg : ∀ m1, bytes h.values (vs.values.map UInt8.ofBitVec) m1 →
      region h.values (expectedArrLen h .values * ArrayFieldTag.values.elemTy.bytes) m1 := by
    intro m1 hm1
    have hr := bytes_to_region hm1
    have hln : (vs.values.map UInt8.ofBitVec).length =
        expectedArrLen h .values * ArrayFieldTag.values.elemTy.bytes := by
      simp [List.length_map, hvlen, arrset_simp, Ty.bytes, Ty.size]
    rwa [hln] at hr
  have hrest_reg : ∀ m2, ArrSet h (ArrayFieldTag.all.filter (· ≠ .values)) vs m2 →
      ArrRegionSet h (ArrayFieldTag.all.filter (· ≠ .values)) m2 :=
    arrSet_to_arrRegionSet _ (fun a ha => hl a (List.mem_filter.mp ha).1)
      (fun a ha => hfit a (List.mem_filter.mp ha).1)
  have hm_reg : (region h.values (expectedArrLen h .values * ArrayFieldTag.values.elemTy.bytes) ⋆
      ArrRegionSet h (ArrayFieldTag.all.filter (· ≠ .values))) m :=
    sep_mono2 hv_reg hrest_reg m hm
  have hall_eq : ArrayFieldTag.all = .values :: ArrayFieldTag.all.filter (· ≠ .values) := by
    decide
  unfold ArrRegionSet
  rw [hall_eq, List.map_cons, ArrSet.sepL]
  exact hm_reg

public theorem restore_work_region_from_vals {work_ptr : BitVec 64} {wlen : Nat}
    {h0 h' : FullHdr} {ext' : List (BitVec 64)} {vs' : ArrVals} {d' : KissatDimacs}
    {Pad R : Mem 64 → Prop} {cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {m : Mem 64}
    (hwlen : wlen ≤ 2 ^ 64) (hfit : alignPad work_ptr ≤ wlen)
    (hmd0 : h0.min_depth.toNat ≤ 1000)
    (hm6' : M6Geom (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
      ext')
    (hc' : CompactCfgCompat h0 h') (hb' : SearchHdrBounds h')
    (hl' : ArrLensOk h' ArrayFieldTag.all vs')
    (hreg : ∀ m_body,
      (region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
        1152 ⋆
       region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
         2304#64) 2304 ⋆ ArrRegionSet h0 ArrayFieldTag.all ⋆ Pad) m_body →
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) (wlen - alignPad work_ptr) m_body)
    (hm : (bytes cnf_ptr cnfBytes ⋆
      Eq (d'.At (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)) ⋆
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes +
        32#64) 1120 ⋆
      bytes h'.values (vs'.values.map UInt8.ofBitVec) ⋆
      array64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
        2304#64) ext' ⋆
      ArrSet h' (ArrayFieldTag.all.filter (· ≠ .values)) vs' ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆ R) m) :
    (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m := by
  let work_base := work_ptr + BitVec.ofNat 64 (alignPad work_ptr)
  let hp := work_base + BitVec.ofNat 64 fullM6ExtBytes
  have hhdr : ∀ m_h, (Eq (d'.At hp) ⋆ region (hp + 32#64) 1120) m_h → region hp 1152 m_h := by
    intro m_h hm_h
    have hd : ∀ m_d, Eq (d'.At hp) m_d → region hp 32 m_d := fun _ hd' => by
      have hr := bytes_to_region hd'
      simpa only [KissatDimacs.toBytes_length] using hr
    have hsp := region_split (a := hp) (n1 := 32) (n2 := 1120) (by decide)
    change region hp (32 + 1120) m_h
    rw [hsp]
    exact sep_mono hd hm_h
  have harr : ∀ m_a, (bytes h'.values (vs'.values.map UInt8.ofBitVec) ⋆
      ArrSet h' (ArrayFieldTag.all.filter (· ≠ .values)) vs') m_a →
      ArrRegionSet h0 ArrayFieldTag.all m_a := by
    intro m_a ha
    have ha' := arrVals_to_region_all hb' (hc'.min_depth_eq ▸ hmd0) hl' ha
    rwa [ArrRegionSet.congr_compat hc' ArrayFieldTag.all] at ha'
  have hext : ∀ m_e, array64 (hp - 2304#64) ext' m_e → region (hp - 2304#64) 2304 m_e :=
    fun _ => ext_to_region hm6'
  have hm_pre : ((region hp 1152 ⋆ region (hp - 2304#64) 2304 ⋆
      ArrRegionSet h0 ArrayFieldTag.all ⋆ Pad) ⋆
      (region work_ptr (alignPad work_ptr) ⋆ bytes cnf_ptr cnfBytes ⋆ R)) m := by
    have hm1 : (((Eq (d'.At hp) ⋆ region (hp + 32#64) 1120) ⋆ (array64 (hp - 2304#64) ext' ⋆
        ((bytes h'.values (vs'.values.map UInt8.ofBitVec) ⋆
          ArrSet h' (ArrayFieldTag.all.filter (· ≠ .values)) vs') ⋆ Pad))) ⋆
        (region work_ptr (alignPad work_ptr) ⋆ bytes cnf_ptr cnfBytes ⋆ R)) m := by
      change (bytes cnf_ptr cnfBytes ⋆ Eq (d'.At hp) ⋆ region (hp + 32#64) 1120 ⋆
        bytes h'.values (vs'.values.map UInt8.ofBitVec) ⋆ array64 (hp - 2304#64) ext' ⋆
        ArrSet h' (ArrayFieldTag.all.filter (· ≠ .values)) vs' ⋆ Pad ⋆
        region work_ptr (alignPad work_ptr) ⋆ R) m at hm
      fperm hm
    have hm2 : ((region hp 1152 ⋆ (region (hp - 2304#64) 2304 ⋆
        (ArrRegionSet h0 ArrayFieldTag.all ⋆ Pad))) ⋆
        (region work_ptr (alignPad work_ptr) ⋆ bytes cnf_ptr cnfBytes ⋆ R)) m :=
      sep_mono (fun _ ha =>
        sep_mono2 hhdr (fun _ hb => sep_mono2 hext (sep_mono2 harr (fun _ x => x)) _ hb) _ ha) hm1
    fperm hm2
  have hm_wb : ((region work_ptr (alignPad work_ptr) ⋆
      region work_base (wlen - alignPad work_ptr)) ⋆
      (bytes cnf_ptr cnfBytes ⋆ R)) m := by
    have ht := sep_mono hreg hm_pre
    change (region work_base (wlen - alignPad work_ptr) ⋆
      (region work_ptr (alignPad work_ptr) ⋆ bytes cnf_ptr cnfBytes ⋆ R)) m at ht
    fperm ht
  dsimp only [work_base] at hm_wb
  rw [region_merge_eq (by omega) hwlen] at hm_wb
  fperm hm_wb

public abbrev solveBytesL30Expr (cnf_ptr cend h mv0 seed r : Val i64) : Expr Val Cont [i64] :=
  .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var r, Arg.imm 10, ())) fun p25 =>
    .jnz (Arg.var p25.fst)
      (.call (as := [i64]) (bs := []) "kissat_extend" (Arg.var h, ()) fun _ =>
        .store (t := i64) (Arg.var mv0) (Arg.var h)
          (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 768)) fun p27 =>
            .load i64 (Arg.var p27.fst) fun ld1 =>
              .let_ (op2 (.sub i64) (Arg.var ld1) (Arg.var mv0)) fun p28 =>
                .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 784)) fun p29 =>
                  .store (t := i64) (Arg.var p28.fst) (Arg.var p29.fst)
                    (.let_ (Op.mk (.sext 32 64) (Arg.imm 63, ())) fun p30 =>
                      .let_ (op2 (.lshr i64) (Arg.var seed) (Arg.var p30.fst)) fun p31 =>
                        .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                          (Arg.var p31.fst, Arg.imm 0, ())) fun p32 =>
                          .jnz (Arg.var p32.fst)
                            (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 64)) fun p33 =>
                              .load i64 (Arg.var p33.fst) fun ld2 =>
                                .call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                                  "kissat_check_model"
                                  (Arg.var cnf_ptr, Arg.var cend, Arg.var h,
                                    Arg.var ld2, Arg.var mv0, ()) fun p =>
                                  .group (sig := [[i64]])
                                    (fun _ =>
                                      Blocks.cons (fun p => .ret (Arg.var p.fst, ())) .nil)
                                    (fun Js =>
                                      .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                        (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                                        .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 10, ()))
                                          (.jump Js.fst (Arg.imm 0, ()))))
                            (.ret (Arg.imm 10, ())))))
      (.ret (Arg.var r, ()))

private theorem cfgEq_restore_mv {h0 h : FullHdr} (hc : CompactCfgCompat h0 h)
    (hb0 : SearchHdrBounds h0) :
    h0.CfgEq ((h.set_d (h.d.set_mv h0.d.mv)).set_bva_cap (h.max_vars - h0.d.mv)) := by
  have hbva : h.max_vars - h0.d.mv = h0.bva_cap := by
    apply BitVec.eq_of_toNat_eq
    have hmvh := hc.max_vars_eq
    have hsum := hb0.bva_sum
    have hmx := hb0.dense.max_vars_lt
    unfold dimacsBound at hmx
    rw [BitVec.toNat_sub, hmvh]
    omega
  rw [hbva]
  exact hc.cfg_eq

/-- Dual SAT+UNSAT FrameCalc WP proof for the `L30` SAT-extension and optional
`kissat_check_model` tail of `kissat_solve_bytes_seeded`. -/
public theorem solve_bytes_l30_dual_wp {Γ : Env}
    (hExtend : Γ.Has "kissat_extend" extendSpec)
    (hCheck : Γ.Has "kissat_check_model" kissatCheckModelSpec)
    {cnf_ptr work_ptr : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {Pad R : Mem 64 → Prop} {h0 h1 : FullHdr} {ext1 : List (BitVec 64)} {vs1 : ArrVals}
    {cnf : CNF Nat} {seed r : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_w : alignPad work_ptr ≤ wlen) (hwlen : wlen ≤ 2 ^ 64)
    (hmd0 : h0.min_depth.toNat ≤ 1000) (hb0 : SearchHdrBounds h0)
    (hparse : Ref.parseDimacs cnfBytes = some cnf)
    (hm61 : M6Geom
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes) ext1)
    (hc1 : CompactCfgCompat h0 h1) (hb1 : SearchHdrBounds h1)
    (hl1 : ArrLensOk h1 ArrayFieldTag.all vs1) (hr : r = 0#64 ∨ r = 10#64 ∨ r = 20#64)
    (h20 : r = 20#64 → (Ref.shiftDownCnf cnf).Unsat)
    (h10 : r = 10#64 → h1.extend_len.toNat ≤ h1.extend_cap.toNat)
    (hreg : ∀ m_body,
      (region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
        1152 ⋆
       region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
         2304#64) 2304 ⋆ ArrRegionSet h0 ArrayFieldTag.all ⋆ Pad) m_body →
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) (wlen - alignPad work_ptr) m_body)
    (hm : (bytes cnf_ptr cnfBytes ⋆
      Eq (h1.At (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)) ⋆
      array64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
        2304#64) ext1 ⋆ ArrSet h1 ArrayFieldTag.all vs1 ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆ R) m)
    (hk : ∀ r' m', (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf', Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Unsat) →
      (seed >>> 63#64 = 0#64 → r' = 10#64 →
        ∃ cnf' α, Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Sat α) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' → Q (r', ()) m') :
    wp Γ Q X (solveBytesL30Expr cnf_ptr (cnf_ptr + BitVec.ofNat 64 cnfBytes.length)
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
      h0.d.mv seed r) m := by
  let hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes
  have hk_done : (∀ r' m', (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf', Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Unsat) →
      (seed >>> 63#64 = 0#64 → r' = 10#64 →
        ∃ cnf' α, Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Sat α) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' → Q (r', ()) m') ∧ True :=
    ⟨hk, trivial⟩
  clear hk
  dsimp only [solveBytesL30Expr]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have heq10 : r = 10#64 := by assumption
        have hmx1 := hb1.dense.max_vars_lt
        have hex1 := hb1.extend_cap_lt
        unfold dimacsBound at hmx1 hex1
        have hok_ext : ExtendStackOk h1 vs1.values vs1.flags vs1.extend_stk :=
          { vals_len := hl1 .values (ArrayFieldTag.mem_all _)
            fl_len := hl1 .flags (ArrayFieldTag.mem_all _)
            ext_len := hl1 .extend_stk (ArrayFieldTag.mem_all _)
            el_le := h10 heq10
            mv_bound := by omega
            ec_bound := by omega }
        rw [ArrSet.carve [.values, .flags, .extend_stk]
          (by decide : [.values, .flags, .extend_stk] ⊆ ArrayFieldTag.all)
          ArrayFieldTag.all_nodup
          (by decide : ([.values, .flags, .extend_stk] : List ArrayFieldTag).Nodup)] at hm
        have hm_ext : (Eq (h1.At hp) ⋆ array (t := i8) h1.values vs1.values ⋆
            array (t := i32) h1.flags vs1.flags ⋆ array (t := i32) h1.extend_stk vs1.extend_stk ⋆
            (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
              ArrSet h1 (ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk])) vs1 ⋆
              Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R)) m := by
          change (bytes cnf_ptr cnfBytes ⋆ Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
            (ArrSet h1 [.values, .flags, .extend_stk] vs1 ⋆
              ArrSet h1 (ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk])) vs1) ⋆
            Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R) m at hm
          simp only [ArrSet.cons, ArrSet.nil, sep_emp, arrset_simp] at hm
          fperm hm
        refine wp_call_of_spec _ _ ?_
        dsimp only [vals, Arg.val]
        apply hExtend
        refine ⟨h1, vs1.values, vs1.flags, vs1.extend_stk,
          bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
            ArrSet h1 (ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk])) vs1 ⋆
            Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R,
          hok_ext, hm_ext, ?_⟩
        intro vals2 m2 hlen2 hm2
        let vs2 := vs1.set .values vals2
        have hl2 : ArrLensOk h1 ArrayFieldTag.all vs2 := by
          intro a ha
          cases a <;> first | exact hl1 _ ha | exact hlen2.trans (hl1 .values ha)
        have hrest_eq :
            ArrSet h1 (ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk])) vs1 =
            ArrSet h1 (ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk])) vs2 :=
          ArrSet.set_of_not_mem
            (as := ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk]))
            (a := .values) (by decide) vals2
        have hm2_all : (bytes cnf_ptr cnfBytes ⋆ Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
            ArrSet h1 ArrayFieldTag.all vs2 ⋆ Pad ⋆
            region work_ptr (alignPad work_ptr) ⋆ R) m2 := by
          rw [ArrSet.carve [.values, .flags, .extend_stk]
            (by decide : [.values, .flags, .extend_stk] ⊆ ArrayFieldTag.all)
            ArrayFieldTag.all_nodup
            (by decide : ([.values, .flags, .extend_stk] : List ArrayFieldTag).Nodup)]
          rw [← hrest_eq]
          simp only [ArrSet.cons, ArrSet.nil, sep_emp, arrset_simp, vs2]
          change (Eq (h1.At hp) ⋆ array (t := i8) h1.values vals2 ⋆
            array (t := i32) h1.flags vs1.flags ⋆ array (t := i32) h1.extend_stk vs1.extend_stk ⋆
            (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
              ArrSet h1 (ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk])) vs1 ⋆
              Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R)) m2 at hm2
          fperm hm2
        clear hm2
        have hvl2 : vs2.values.length = expectedArrLen h1 .values :=
          hl2 .values (ArrayFieldTag.mem_all _)
        let h_mv := (h1.set_d_mv h0.d.mv).set_bva_cap (h1.max_vars - h0.d.mv)
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hvals_raw_le : vs2.values.length ≤ 2 ^ 64 := by
                have hmx := hb1.dense.max_vars_lt
                unfold dimacsBound at hmx
                rw [hvl2]
                change 2 * h1.max_vars.toNat ≤ 2 ^ 64
                omega
              have hvals_ge : 2 * h0.d.mv.toNat ≤ (vs2.values.map UInt8.ofBitVec).length := by
                rw [List.length_map, hvl2]
                have hsum0 := hb0.bva_sum
                have hmx_eq : h1.max_vars.toNat = h0.max_vars.toNat :=
                  congrArg BitVec.toNat hc1.max_vars_eq
                change h0.d.mv.toNat + h0.bva_cap.toNat = h0.max_vars.toNat at hsum0
                change 2 * h0.d.mv.toNat ≤ 2 * h1.max_vars.toNat
                omega
              have hvals_le : (vs2.values.map UInt8.ofBitVec).length ≤ 2 ^ 64 := by
                rw [List.length_map]; exact hvals_raw_le
              refine wp_call_of_spec _ _ ?_
              dsimp only [vals, Arg.val]
              apply hCheck
              refine ⟨h_mv.d, cnfBytes, vs2.values.map UInt8.ofBitVec,
                region (hp + 32#64) 1120 ⋆ array64 (hp - 2304#64) ext1 ⋆
                  ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                  Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R,
                rfl, hfit_cnf, hvals_ge, hvals_le, ?_, ?_⟩
              · have hval_b : ∀ m_v, arrAtom h1 .values vs2 m_v →
                    bytes h1.values (vs2.values.map UInt8.ofBitVec) m_v :=
                  fun _ hv => array_i8_to_bytes hvals_raw_le hv
                have hhdr_split : ∀ m_h, Eq (h_mv.At hp) m_h →
                    (Eq (h_mv.d.At hp) ⋆ region (hp + 32#64) 1120) m_h := by
                  intro m_h hh
                  have htake : h_mv.toBytes.take 32 = h_mv.d.toBytes := FullHdr.slice_d h_mv
                  have hlen : h_mv.toBytes.length = 1152 := FullHdr.toBytes_length h_mv
                  have hsep := Mem.At_append_sep (h_mv.toBytes.take 32) (h_mv.toBytes.drop 32)
                    hp (by simp [hlen])
                  rw [List.take_append_drop, htake, KissatDimacs.toBytes_length] at hsep
                  exact sep_mono_r (fun _ ht => by simpa [hlen] using bytes_to_region ht)
                    ((congrFun hsep m_h).mp hh)
                dsimp only [hp]
                rw [ArrSet.extract_filter (ArrayFieldTag.mem_all .values) ArrayFieldTag.all_nodup]
                  at *
                have hconv : ∀ m_x,
                    (Eq (h_mv.At hp) ⋆ (arrAtom h1 .values vs2 ⋆
                      (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
                        ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                        Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R))) m_x →
                    (bytes cnf_ptr cnfBytes ⋆ Eq (h_mv.d.At hp) ⋆
                      bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆
                      (region (hp + 32#64) 1120 ⋆ array64 (hp - 2304#64) ext1 ⋆
                        ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                        Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R)) m_x := by
                  intro m_x hm_x
                  have hm' : ((Eq (h_mv.d.At hp) ⋆ region (hp + 32#64) 1120) ⋆
                      (bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆
                      (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
                        ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                        Pad ⋆ region work_ptr (alignPad work_ptr) ⋆ R))) m_x :=
                    sep_mono2 hhdr_split (fun _ hv => sep_mono hval_b hv) m_x hm_x
                  fperm hm'
                refine hconv _ ?_
                dsimp only [hp, h_mv]
                framecalc
              intro rchk d' m_chk hrchk hm_chk
              dsimp only [hp] at hm_chk
              have hm_reg : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m_chk :=
                restore_work_region_from_vals hwlen hfit_w hmd0 hm61 hc1 hb1 hl2 hreg
                  (by fperm hm_chk)
              refine wp_join_state (fun rv : BitVec 64 => (rv, ()))
                (fun rv m'' => m'' = m_chk ∧ (rv = 0#64 ∨ (rv = 10#64 ∧ rchk = 1#64))) ?_ ?_
              · intro _ rv m'' ⟨hm'', hrv⟩
                rw [hm'']
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rcases hrv with rfl | ⟨rfl, hrchk1⟩
                    · exact hk_done.1 0#64 m_chk (.inl rfl)
                        (fun h => absurd h (by decide))
                        (fun _ h => absurd h (by decide)) hm_reg
                    · refine hk_done.1 10#64 m_chk (.inr (.inl rfl))
                        (fun h => absurd h (by decide)) (fun _ _ => ?_) hm_reg
                      have hrun : Spec.Dimacs.runKissatCheckModel cnfBytes
                          (vs2.values.map UInt8.ofBitVec) h_mv.d.mv.toNat = true := by
                        dsimp only [h_mv] at *
                        by_cases ht : Spec.Dimacs.runKissatCheckModel cnfBytes
                            (vs2.values.map UInt8.ofBitVec) h0.d.mv.toNat = true
                        · exact ht
                        · rw [hrchk1, ite_eq_right_of_eq_false _ _ (eq_false ht)] at hrchk
                          exact absurd hrchk (by decide)
                      obtain ⟨cnf', _mv', hpd', _hcm, _hnu, α, hsat'⟩ :=
                        Proofs.Dimacs.runKissatCheckModel_sound hrun
                      exact ⟨cnf', α, hpd', hsat'⟩
              · intro _ _
                sym =>
                  fsteps_nogrp
                  · ftactic => exact ⟨rfl, .inr ⟨rfl, by assumption⟩⟩
                  · ftactic => exact ⟨rfl, .inl rfl⟩
          · ftactic =>
              refine hk_done.1 10#64 _ (.inr (.inl rfl)) (fun h => absurd h (by decide))
                (fun hs0 _ => by
                  exfalso
                  have hs0' : seed >>> (63#64 : BitVec 64).toNat = 0#64 := hs0
                  simp_all) ?_
              refine restore_work_region_from_hdr (hh := h_mv)
                hwlen hfit_w hmd0 hm61 hc1 hb1 hl2 hreg ?_
              dsimp only [h_mv]
              framecalc
    · ftactic =>
        exact hk_done.1 r m hr
          (fun eq20 =>
            ⟨cnf, hparse, Ref.shiftDownCnf_unsat (parseDimacs_cnfVarsPos hparse) (h20 eq20)⟩)
          (fun _ h10 => absurd h10 (by assumption))
          (restore_work_region_from_hdr hwlen hfit_w hmd0 hm61 hc1 hb1 hl1 hreg hm)

/-- FrameCalc WP proof for the `L30` SAT-extension and optional `kissat_check_model` tail of
`kissat_solve_bytes_seeded`. -/
public theorem solve_bytes_l30_wp {Γ : Env}
    (hExtend : Γ.Has "kissat_extend" extendSpec)
    (hCheck : Γ.Has "kissat_check_model" kissatCheckModelSpec)
    {cnf_ptr work_ptr : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {Pad R : Mem 64 → Prop} {h0 h1 : FullHdr} {ext1 : List (BitVec 64)} {vs1 : ArrVals}
    {cnf : CNF Nat} {seed r : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_w : alignPad work_ptr ≤ wlen) (hwlen : wlen ≤ 2 ^ 64)
    (hmd0 : h0.min_depth.toNat ≤ 1000) (hb0 : SearchHdrBounds h0)
    (hparse : Ref.parseDimacs cnfBytes = some cnf)
    (hm61 : M6Geom
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes) ext1)
    (hc1 : CompactCfgCompat h0 h1) (hb1 : SearchHdrBounds h1)
    (hl1 : ArrLensOk h1 ArrayFieldTag.all vs1) (hr : r = 0#64 ∨ r = 10#64 ∨ r = 20#64)
    (h20 : r = 20#64 → (Ref.shiftDownCnf cnf).Unsat)
    (h10 : r = 10#64 → h1.extend_len.toNat ≤ h1.extend_cap.toNat)
    (hreg : ∀ m_body,
      (region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
        1152 ⋆
       region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
         2304#64) 2304 ⋆ ArrRegionSet h0 ArrayFieldTag.all ⋆ Pad) m_body →
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) (wlen - alignPad work_ptr) m_body)
    (hm : (bytes cnf_ptr cnfBytes ⋆
      Eq (h1.At (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)) ⋆
      array64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
        2304#64) ext1 ⋆ ArrSet h1 ArrayFieldTag.all vs1 ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆ R) m)
    (hk : ∀ r' m', (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf', Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Unsat) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' → Q (r', ()) m') :
    wp Γ Q X (solveBytesL30Expr cnf_ptr (cnf_ptr + BitVec.ofNat 64 cnfBytes.length)
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
      h0.d.mv seed r) m :=
  solve_bytes_l30_dual_wp hExtend hCheck hfit_cnf hfit_w hwlen hmd0 hb0 hparse hm61 hc1 hb1
    hl1 hr h20 h10 hreg hm (fun r' m' hr' h20' _ => hk r' m' hr' h20')

end LeanQbe.T.Examples.Kissat.Proofs.Search
