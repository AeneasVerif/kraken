/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FastInterp.SolverInstances
public import LeanQbe.T.Examples.Kissat.DetReloc.Target
public import LeanQbe.T.Examples.Kissat.KissatAbiCommon
public import LeanQbe.T.Det.Frame
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.InlinePlanLemmas
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas

/-!
# Theorem B Agreement Bridge for Kissat FastInterp (`FastInterp.KissatFiDet`)

Proofs only (`0` definitions, `<= std3`, `0` `Amd64`/`Arm64` imports, `0` native edits) proving
that verified base-0 pure-Lean `FastInterp` execution of `kissat_solve_fi` computes the exact same
address-independent function `F` as verified native x86-64 and Arm64 `kissat_solve_bytes`:

1. **Inner Placement Admissibility:** `kissatFi_inner_detBuffersOk`,
   `kissatFi_inner_disjointBytes`, and `kissatFi_inner_frame_split` certify that `kissat_solve_fi`'s
   base-0 inner call `(inPtr = 16, workPtr = fiInnerWorkPtr len1 len2, cap = n - pad)` satisfies
   `DetBuffersOk` + `DisjointBytes` and cleanly splits the base-0 heap across the `FiHdr` + `bs2` +
   alignment-gap frame.
2. **Observation Equivalence:** `fiReadU64LEBA_toBitVec`, `kissatFiExtractModelBA_toList`, and
   `kissatFiObs_eq_list` equate the zero-copy `ByteArray` extractors to `extractSolverModel`.
3. **IR & `Verified6` Lifting:** `kissatFi_detOutcome_eq_inner` / `kissatFi_run_eq_pureDet` /
   `kissatFiDual_run_eq_pureDet` lift `kissat_solve_bytes_reloc` / `kissat_solve_bytes_pure_det`
   across the wrapper + outer frame and compose with `Verified6.ofSpec` (`kissatFi_verified6`,
   `kissatFiDual_verified6`) — parametric over both un-inlined `kissatModule` and any
   `kissatModule.inlinePlan plan`.
4. **Arch-Free Native Agreement:** `kissatFi_eq_native_zero_work` /
   `kissatFiDual_eq_native_zero_work` compose with `kissat_solve_bytes_zero_work_det_of_cert` over
   `ArchKissatAbi`, proving every compliant native execution at any valid 64-aligned disjoint
   placement with a zero-filled workspace of length `cap` halts with the exact same return code,
   scalar output bytes (`maskKissatScalars`), and SAT model bytes as our verified `FastInterp` run.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Kissat.KissatCertCommon

/-! ## 1. Inner Base-0 Placement Validity & Outer-Frame Heap Split -/

/-- Under `16 ≤ len1`, `pad ≤ n`, and `len1 + len2 + n < 2^56`, `kissat_solve_fi`'s inner
placement `(16, fiInnerWorkPtr len1 len2)` satisfies `DetBuffersOk`. -/
public theorem kissatFi_inner_detBuffersOk {len1 len2 n : Nat}
    (h16 : 16 ≤ len1) (hpad : fiInnerWorkPad len1 len2 ≤ n)
    (h56 : len1 + len2 + n < 2 ^ 56) :
    DetBuffersOk fiInnerInPtr (fiInnerWorkPtr len1 len2)
      (len1 - 16) (fiInnerWorkCap len1 len2 n) :=
  fiInnerPlacement_detBuffersOk h16 hpad h56

/-- Under `16 ≤ len1` and `len1 + len2 + n < 2^56`, `kissat_solve_fi`'s inner primary input
`[16, len1)` and aligned workspace `[fiInnerWorkPtr len1 len2, +cap)` satisfy `DisjointBytes`. -/
public theorem kissatFi_inner_disjointBytes {len1 len2 n : Nat}
    (h16 : 16 ≤ len1) (h56 : len1 + len2 + n < 2 ^ 56) :
    DisjointBytes fiInnerInPtr (len1 - 16) (fiInnerWorkPtr len1 len2)
      (fiInnerWorkCap len1 len2 n) :=
  .inr (.inr (.inl (fiInnerPlacement_disjoint h16 h56)))

/-- Canonical base-0 memory `(bs1 ++ bs2 ++ zeros n).At 0` decomposes into the exact inner
two-buffer Kissat heap `((FiHdr.payload bs1).At 16).union ((zeros cap).At w)` separated from the
outer `FiHdr` + `bs2` + alignment-gap frame. -/
public theorem kissatFi_inner_frame_split {bs1 bs2 : List UInt8} {n : Nat}
    (h16 : 16 ≤ bs1.length) (hpad : fiInnerWorkPad bs1.length bs2.length ≤ n)
    (h56 : bs1.length + bs2.length + n < 2 ^ 56) :
    let cnf := FiHdr.payload bs1
    let pad := fiInnerWorkPad bs1.length bs2.length
    let w := fiInnerWorkPtr bs1.length bs2.length
    let cap := fiInnerWorkCap bs1.length bs2.length n
    let m_sub := (cnf.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let F_outer : Mem 64 → Prop :=
      bytes 0#64 (bs1.take 16) ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
        bytes (fiPtrOut bs1.length bs2.length) (List.replicate pad 0)
    (Eq m_sub ⋆ F_outer) ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
  intro cnf pad w cap m_sub F_outer
  have hpo : (fiPtrOut bs1.length bs2.length).toNat = bs1.length + bs2.length := by
    unfold fiPtrOut; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm0 : (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
      bytes (fiPtrOut bs1.length bs2.length) (List.replicate n 0))
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
    have hs := fiInitMem_split (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
    exact (congrFun hs ((fiInitBytes bs1 bs2 n).At 0#64)).mp rfl
  have hbz := bytes_zeros_align64_split (po := fiPtrOut bs1.length bs2.length) (n := n)
    (by rw [hpo]; omega) (by rw [hpo]; exact hpad)
  rw [hpo] at hbz
  have hm1 : ((bytes fiInnerInPtr cnf ⋆ bytes w (List.replicate cap 0)) ⋆ F_outer)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) := by
    rw [bytes_zero_split16 h16 (by omega), hbz] at hm0
    exact sep_cast hm0 (by dsimp only [F_outer, cnf, pad, w, cap, fiInnerInPtr,
      fiInnerWorkPtr, fiInnerWorkPad, fiInnerWorkCap]; ac_rfl)
  refine sep_mono (fun x hx => ?_) hm1
  obtain ⟨a, b, rfl, _, ha, hb⟩ := sep_iff.mp hx
  have ha' : a = cnf.At fiInnerInPtr := ha.symm
  have hb' : b = (List.replicate cap 0).At w := hb.symm
  rw [ha', hb']

/-! ## 2. `ByteArray` ↔ `List UInt8` Observation & Extraction Bridges -/

private theorem fiReadU64LEBA_byte_toNat (bs : ByteArray) (off k : Nat) :
    (if h : off + k < bs.size then (bs[off + k]'h).toUInt64 else 0).toNat =
      (bs.data.toList[off + k]?.getD 0).toNat := by
  have hlen : bs.data.toList.length = bs.size := Array.length_toList
  by_cases h : off + k < bs.size
  · have hlt : off + k < bs.data.toList.length := by omega
    simp only [h, ↓reduceDIte, List.getElem?_eq_getElem hlt, Option.getD_some]
    change (bs[off + k]'h).toNat = (bs.data.toList[off + k]'hlt).toNat
    rfl
  · have hge : bs.data.toList.length ≤ off + k := by omega
    simp only [h, ↓reduceDIte, List.getElem?_eq_none hge, Option.getD_none]
    rfl

private theorem u64_shl_getLsbD_byte (b : UInt64) (s i : Nat) (hs : s < 64) (hi : i < 64) :
    (b <<< UInt64.ofNat s).toBitVec.getLsbD i =
      (decide (s ≤ i) && b.toNat.testBit (i - s)) := by
  have hs64 : s < 2 ^ 64 := by omega
  have hto : (UInt64.ofNat s).toNat = s := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hs64]
  change (b <<< UInt64.ofNat s).toNat.testBit i = _
  rw [UInt64.toNat_shiftLeft, hto, Nat.mod_eq_of_lt hs,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  simp only [hi, decide_true, Bool.true_and]

/-- `fiReadU64LEBA` on a `ByteArray` agrees bit-for-bit with `readU64LE` on `bs.data.toList`. -/
public theorem fiReadU64LEBA_toBitVec (bs : ByteArray) (off : Nat) :
    (fiReadU64LEBA bs off).toBitVec = readU64LE bs.data.toList off := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  dsimp only [fiReadU64LEBA, readU64LE]
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  have h0 : (if h : off + 0 < bs.size then (bs[off + 0]'h).toUInt64 else 0).toBitVec.getLsbD i =
      (bs.data.toList[off + 0]?.getD 0).toNat.testBit i :=
    congrArg (fun n => n.testBit i) (fiReadU64LEBA_byte_toNat bs off 0)
  have hsh : ∀ (k s : Nat), s < 64 →
      ((if h : off + k < bs.size then (bs[off + k]'h).toUInt64 else 0) <<<
        UInt64.ofNat s).toBitVec.getLsbD i =
      (decide (s ≤ i) && (bs.data.toList[off + k]?.getD 0).toNat.testBit (i - s)) := by
    intro k s hs
    rw [u64_shl_getLsbD_byte _ s i hs hi, fiReadU64LEBA_byte_toNat]
  rw [h0,
    show (8 : UInt64) = UInt64.ofNat 8 from rfl, hsh 1 8 (by decide),
    show (16 : UInt64) = UInt64.ofNat 16 from rfl, hsh 2 16 (by decide),
    show (24 : UInt64) = UInt64.ofNat 24 from rfl, hsh 3 24 (by decide),
    show (32 : UInt64) = UInt64.ofNat 32 from rfl, hsh 4 32 (by decide),
    show (40 : UInt64) = UInt64.ofNat 40 from rfl, hsh 5 40 (by decide),
    show (48 : UInt64) = UInt64.ofNat 48 from rfl, hsh 6 48 (by decide),
    show (56 : UInt64) = UInt64.ofNat 56 from rfl, hsh 7 56 (by decide)]

private theorem readU64LE_drop_eq (xs : List UInt8) (pad off : Nat) :
    readU64LE (xs.drop pad) off = readU64LE xs (pad + off) := by
  unfold readU64LE
  simp only [List.getElem?_drop, Nat.add_assoc]

/-- Zero-copy `kissatFiExtractModelBA` agrees byte-for-byte with `kissatFiExtractModel`. -/
public theorem kissatFiExtractModelBA_toList (len1 len2 : Nat) (out : ByteArray) :
    (kissatFiExtractModelBA len1 len2 out).data.toList =
      kissatFiExtractModel len1 len2 out.data.toList := by
  unfold kissatFiExtractModelBA kissatFiExtractModel kissatFiInnerWork extractSolverModel
  dsimp only
  have hmv : (fiReadU64LEBA out (fiInnerWorkPad len1 len2 + 2304)).toNat =
      (readU64LE (out.data.toList.drop (fiInnerWorkPad len1 len2)) 2304).toNat := by
    rw [readU64LE_drop_eq, ← fiReadU64LEBA_toBitVec]; rfl
  have hvals : (fiReadU64LEBA out (fiInnerWorkPad len1 len2 + 2368) -
        fiAlign64 (UInt64.ofNat (len1 + len2))).toNat =
      (readU64LE (out.data.toList.drop (fiInnerWorkPad len1 len2)) 2368 -
        fiInnerWorkPtr len1 len2).toNat := by
    have hwp : (fiAlign64 (UInt64.ofNat (len1 + len2))).toBitVec = fiInnerWorkPtr len1 len2 := rfl
    rw [readU64LE_drop_eq, ← fiReadU64LEBA_toBitVec, ← hwp]; rfl
  rw [hmv, hvals, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    List.extract_eq_take_drop, List.drop_drop]
  congr 1
  omega

/-- `kissatFiObs` matches `kissatFiObsList` on both return code and extracted SAT model bytes. -/
public theorem kissatFiObs_eq_list (len1 len2 : Nat) (rc : UInt64) (out : ByteArray) :
    (kissatFiObs len1 len2 rc out).rc = rc ∧
    (kissatFiObs len1 len2 rc out).model.data.toList =
      (kissatFiObsList len1 len2 rc.toBitVec out.data.toList).2 := by
  unfold kissatFiObs kissatFiObsList
  have hbeq : (rc == 10) = (rc.toBitVec == 10#64) := by
    cases h : (rc == 10)
    · symm; rw [beq_eq_false_iff_ne]
      intro heq
      have hr : rc = 10 := UInt64.toBitVec_inj.mp heq
      rw [hr] at h; cases h
    · symm; rw [beq_iff_eq]
      exact congrArg UInt64.toBitVec (beq_iff_eq.mp h)
  rw [hbeq]
  by_cases h10 : (rc.toBitVec == 10#64) = true
  · simp only [h10, ↓reduceIte]
    exact ⟨trivial, kissatFiExtractModelBA_toList len1 len2 out⟩
  · simp only [h10, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, rfl⟩

private theorem bytesAt_get?_of_sep {p : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes p bs ⋆ R) m) {i : Nat} (hi : i < bs.length) :
    m.get? (p + BitVec.ofNat 64 i) = some bs[i] := by
  rw [sep_iff] at hm
  rcases hm with ⟨_, rf, hu, hdj, rfl, _⟩
  have hnot : p + BitVec.ofNat 64 i ∉ rf := by
    intro hmr
    have hbot := Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj (p + BitVec.ofNat 64 i)
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hbot
    exact hbot ⟨(mem_At_iff bs p _).mpr ⟨i, hi, rfl⟩, hmr⟩
  rw [← hu]
  change ((bs.At p).union rf)[p + BitVec.ofNat 64 i]? = _
  rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
    Std.ExtHashMap.getElem?_eq_none hnot, Option.none_or,
    ← Std.ExtHashMap.get?_eq_getElem?, get?_At_idx bs p i (by omega) hlen,
    List.getElem?_eq_getElem hi]

private theorem memRefines_extract_of_bytes {mem' : ByteArray} {m' : Mem 64}
    {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    (href : MemRefines mem' m') (hsz : mem'.size < USize.size)
    (hfit : p.toNat + bs.length ≤ mem'.size)
    (hm : (bytes p bs ⋆ R) m') :
    (mem'.extract p.toNat (p.toNat + bs.length)).data.toList = bs := by
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
  have hlen64 : bs.length ≤ 2 ^ 64 := by omega
  have hex_eq : (mem'.extract p.toNat (p.toNat + bs.length)).data.toList =
      (mem'.data.toList.drop p.toNat).take bs.length := by
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      Nat.add_sub_cancel_left]
  rw [hex_eq]
  have hlen_ex : ((mem'.data.toList.drop p.toNat).take bs.length).length = bs.length := by
    rw [List.length_take, List.length_drop, Array.length_toList]
    change min bs.length (mem'.size - p.toNat) = bs.length
    omega
  apply List.ext_getElem hlen_ex
  intro i hi1 hi2
  rw [List.getElem_take, List.getElem_drop]
  have hget : m'.get? (p + BitVec.ofNat 64 i) = some (bs[i]'hi2) :=
    bytesAt_get?_of_sep hlen64 hm hi2
  obtain ⟨hlt, hbyte⟩ := href (p + BitVec.ofNat 64 i) (bs[i]'hi2) hget
  have htoNat : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hlt1 : p.toNat + i < mem'.data.size := by
    change p.toNat + i < mem'.size; omega
  have hidx : mem'.data.toList[p.toNat + i]'(by
      rw [Array.length_toList]; exact hlt1) =
      mem'[((p + BitVec.ofNat 64 i).toNat)]'hlt := by
    change mem'.data[p.toNat + i]'hlt1 = mem'.data[(p + BitVec.ofNat 64 i).toNat]'hlt
    congr 1; exact htoNat.symm
  exact hidx.trans hbyte

private theorem bytes_join_sep {p : BitVec 64} {xs ys : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : xs.length + ys.length ≤ 2 ^ 64)
    (hm : (bytes p xs ⋆ bytes (p + BitVec.ofNat 64 xs.length) ys ⋆ R) m) :
    (bytes p (xs ++ ys) ⋆ R) m := by
  have happ : Eq ((xs ++ ys).At p) = Eq (xs.At p) ⋆ Eq (ys.At (p + BitVec.ofNat 64 xs.length)) :=
    Mem.At_append_sep xs ys p hlen
  unfold bytes at hm ⊢
  rw [happ]
  exact sep_cast hm (by ac_rfl)

/-! ## 3. Lifting `kissat_solve_bytes` Across `kissat_solve_fi` + Outer Frame -/

private theorem bv64_sub16_eq {n : Nat} (h16 : 16 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 16#64 = BitVec.ofNat 64 (n - 16) := by
  apply BitVec.eq_of_toNat_eq
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hle : (16#64 : BitVec 64) ≤ BitVec.ofNat 64 n := BitVec.le_def.mpr (by rw [hn]; exact h16)
  rw [BitVec.toNat_sub_of_le hle, hn, show (16#64 : BitVec 64).toNat = 16 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_sub_pad_eq {po n : BitVec 64}
    (hfit : po.toNat + n.toNat < 2 ^ 64) (hle : (fiAlign64Bv po - po).toNat ≤ n.toNat) :
    n - (fiAlign64Bv po - po) = BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat) := by
  have hsub := fiAlign64Bv_sub_toNat_of_le hfit hle
  have hle_bv : fiAlign64Bv po - po ≤ n := BitVec.le_def.mpr hle
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hle_bv, hsub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := n.isLt; omega)]

private theorem not_mem_kissat_fi_bool :
    !(fullSpecs.map SpecEntry.name).elem "kissat_solve_fi" = true := by
  t_kernel_rfl

/-- `"kissat_solve_fi"` does not collide with any function name in `kissatModule`. -/
public theorem kissat_solve_fi_not_mem_kissat :
    "kissat_solve_fi" ∉ kissatModule.names := by
  intro hm
  have hnm : kissatModule.names = fullSpecs.map SpecEntry.name := by
    have hext : kissatModule.externs = [] := rfl
    simp [Module.names, hext, fullSpecs_names]
  rw [hnm] at hm
  have h := not_mem_kissat_fi_bool
  rw [List.elem_eq_true_of_mem hm] at h
  cases h

private theorem kissatSolveBytes_sig_mem_kissat :
    kissatSolveBytesExtern.sig ∈ kissatModule.sigs :=
  List.mem_append_left _ (List.mem_map.mpr ⟨fullSolveBytesFn, fullSolveBytesFn_mem, rfl⟩)

private theorem kissat_solve_fi_wp_pass (Γ : Env) :
    ∀ xs m Q X,
      (fun (p1, len1, _p2, _len2, po, n, ()) m Q X =>
        ∃ (bs1 : List UInt8) (R : Mem 64 → Prop),
          p1 = 0#64 ∧
          len1 = BitVec.ofNat 64 bs1.length ∧
          bs1.length < 2 ^ 64 ∧
          po.toNat + n.toNat < 2 ^ 64 ∧
          (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m ∧
          ((bs1.length < 16 ∨ n.toNat < fiAlign64PadNat po.toNat) → Q (0#64, ()) m) ∧
          (16 ≤ bs1.length → fiAlign64PadNat po.toNat ≤ n.toNat →
            Γ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
              (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16), fiAlign64Bv po,
                BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat),
                readU64LE bs1 0, ()) m Q X)) xs m Q X →
      Func.wp Γ kissat_solve_fi.body xs m Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m Q X
    ⟨bs1, R, rfl, rfl, hbs_lt, hpo_fit, hm, hEarly, hInner⟩
  have hlen1 : (BitVec.ofNat 64 bs1.length).toNat = bs1.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbs_lt]
  change Func.wp Γ kissat_solve_fi_body _ m Q X
  unfold Func.wp kissat_solve_fi_body
  c0_hstraight
  refine wp_jnz_iff (bs1.length < 16)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, hlen1]; rfl)
    (fun hlt => by c0_hstraight; exact hEarly (Or.inl hlt)) ?_
  intro hge16
  have h16 : 16 ≤ bs1.length := by omega
  c0_hstraight
  refine wp_jnz_iff (n.toNat < (fiAlign64Bv po - po).toNat)
    (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq]; rfl)
    (fun hgt => by
      c0_hstraight
      have hbad : n.toNat < fiAlign64PadNat po.toNat := by
        have hiff := fiAlign64Bv_sub_le_iff hpo_fit
        omega
      exact hEarly (Or.inr hbad)) ?_
  intro hle_raw
  have hle : (fiAlign64Bv po - po).toNat ≤ n.toNat := by omega
  have hpad : fiAlign64PadNat po.toNat ≤ n.toNat := (fiAlign64Bv_sub_le_iff hpo_fit).mp hle
  have hm_top : (bytes 0#64 bs1 ⋆ (region po n.toNat ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hld := loadVal_bytes_u64_zero_readU64LE (by omega) (by omega) hm_top
  refine ⟨readU64LE bs1 0, hld, ?_⟩
  c0_hstraight
  have harg_in : (0#64 : BitVec 64) + 16#64 = fiInnerInPtr := rfl
  have harg_len : BitVec.ofNat 64 bs1.length - 16#64 = BitVec.ofNat 64 (bs1.length - 16) :=
    bv64_sub16_eq h16 hbs_lt
  have harg_cap : n - (fiAlign64Bv po - po) =
      BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat) :=
    bv64_sub_pad_eq hpo_fit hle
  refine ⟨Q, X, ?_, ?_, fun _ _ _ _ h => h⟩
  · dsimp only [Arg.val]
    change Γ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      ((0#64 : BitVec 64) + 16#64, BitVec.ofNat 64 bs1.length - 16#64,
        fiAlign64Bv po, n - (fiAlign64Bv po - po), readU64LE bs1 0, ()) m Q X
    rw [harg_in, harg_len, harg_cap]
    exact hInner h16 hpad
  · rintro ⟨r, ⟨⟩⟩ m' hq
    c0_hstraight
    exact hq

private theorem kissatFi_orRun_moduleOk_of {M : Module}
    (hM : ModuleOk (fullEnv.orRun kissatModule) M)
    (hEx : M.exits = [])
    (hFresh : "kissat_solve_fi" ∉ M.names)
    (hSig : kissatSolveBytesExtern.sig ∈ M.sigs) :
    ∃ Γ_det : Env,
      ModuleOk Γ_det (kissatFiModOfMod M) ∧
      ∀ (bs1 bs2 : List UInt8) (n : Nat) (Q : Post [i64]),
        16 ≤ bs1.length → fiInnerWorkPad bs1.length bs2.length ≤ n →
        bs1.length + bs2.length + n < 2 ^ 64 →
        (fullEnv.orRun kissatModule) "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
          (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16),
            fiInnerWorkPtr bs1.length bs2.length,
            BitVec.ofNat 64 (fiInnerWorkCap bs1.length bs2.length n),
            readU64LE bs1 0, ())
          ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) Q (fun _ _ _ _ => False) →
        Func.wp (Env.ofModule (kissatFiModOfMod M) Γ_det) kissat_solve_fi.body
          (canonArgs bs1.length bs2.length n)
          ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) Q (fun _ _ _ _ => False) := by
  let Γ_base := fullEnv.orRun kissatModule
  let entrySpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
    fun (p1, len1, _p2, _len2, po, n, ()) m Q X =>
      ∃ (bs1 : List UInt8) (R : Mem 64 → Prop),
        p1 = 0#64 ∧
        len1 = BitVec.ofNat 64 bs1.length ∧
        bs1.length < 2 ^ 64 ∧
        po.toNat + n.toNat < 2 ^ 64 ∧
        (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m ∧
        ((bs1.length < 16 ∨ n.toNat < fiAlign64PadNat po.toNat) → Q (0#64, ()) m) ∧
        (16 ≤ bs1.length → fiAlign64PadNat po.toNat ≤ n.toNat →
          Γ_base "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
            (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16), fiAlign64Bv po,
              BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat),
              readU64LE bs1 0, ()) m Q X)
  let Γ_det := linkEntryEnv M Γ_base kissat_solve_fi kissatSolveBytesExtern entrySpec
  have hOk : ModuleOk Γ_det (kissatFiModOfMod M) := by
    refine moduleOk_linkEntry hM hEx hFresh hSig kissat_solve_fi_wf kissat_solve_fi_callsOk ?_
    intro xs m Q X hsp
    refine kissat_solve_fi_wp_pass _ xs m Q X ?_
    rcases xs with ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩
    rcases hsp with ⟨bs1, R, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨bs1, R, h1, h2, h3, h4, h5, h6, fun h16 hpad => ?_⟩
    exact fiEntryWrapEnv_has_ext kissat_solve_fi kissatSolveBytesExtern entrySpec _ _ m Q X
      (h7 h16 hpad)
  refine ⟨Γ_det, hOk, fun bs1 bs2 n Q h16 hpad hfit hInner => ?_⟩
  have hMem : kissat_solve_fi ∈ (kissatFiModOfMod M).fns :=
    entry_mem_linkEntry M kissat_solve_fi kissatSolveBytesExtern
  have hpo_eq : po bs1.length bs2.length = fiPtrOut bs1.length bs2.length := rfl
  have hpo : (po bs1.length bs2.length).toNat = bs1.length + bs2.length := by
    unfold po; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpo_n : (po bs1.length bs2.length).toNat + (BitVec.ofNat 64 n).toNat < 2 ^ 64 := by
    rw [hpo, hn]; exact hfit
  have hm_reg := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  have hsp : entrySpec (canonArgs bs1.length bs2.length n)
      ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64) Q (fun _ _ _ _ => False) := by
    refine ⟨bs1, bytes (fiPtr2 bs1.length) bs2, rfl, rfl, by omega, hpo_n, ?_, ?_, ?_⟩
    · rw [hn, hpo_eq]; exact sep_cast hm_reg (by ac_rfl)
    · intro hbad; rw [hpo, hn] at hbad; unfold fiInnerWorkPad at hpad; omega
    · intro _ _
      rw [hpo, hn, hpo_eq]
      exact hInner
  exact hOk.ofModule.wp_mem hMem
    ⟨List.mem_append_left _ (List.mem_map_of_mem hMem), linkEntryEnv_entry hsp⟩

private theorem kissatFi_inner_runEnv_framed {bs1 bs2 : List UInt8} {n : Nat}
    (h16 : 16 ≤ bs1.length) (hpad : fiInnerWorkPad bs1.length bs2.length ≤ n)
    (h56 : bs1.length + bs2.length + n < 2 ^ 56) :
    let cnf := FiHdr.payload bs1
    let pad := fiInnerWorkPad bs1.length bs2.length
    let w := fiInnerWorkPtr bs1.length bs2.length
    let cap := fiInnerWorkCap bs1.length bs2.length n
    let fuel := readU64LE bs1 0
    let m_sub := (cnf.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let res := detOutcome kissatModule fnSolveBytes
      (fiInnerInPtr, BitVec.ofNat 64 cnf.length, w, BitVec.ofNat 64 cap, fuel, ()) m_sub
    let F_outer : Mem 64 → Prop :=
      bytes 0#64 (bs1.take 16) ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
        bytes (fiPtrOut bs1.length bs2.length) (List.replicate pad 0)
    ∃ m_full' : Mem 64,
      (Eq res.2 ⋆ F_outer) m_full' ∧
      (fullEnv.orRun kissatModule) "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
        (fiInnerInPtr, BitVec.ofNat 64 (bs1.length - 16), w, BitVec.ofNat 64 cap, fuel, ())
        ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
        (fun r m' => r = res.1 ∧ m' = m_full') (fun _ _ _ _ => False) := by
  intro cnf pad w cap fuel m_sub res F_outer
  have hcnf_len : cnf.length = bs1.length - 16 := by simp [cnf, FiHdr.payload, fiHdrSize]
  have hbuf := kissatFi_inner_detBuffersOk h16 hpad h56
  have hdj := kissatFi_inner_disjointBytes h16 h56
  have hbuf' : DetBuffersOk fiInnerInPtr w cnf.length (List.replicate cap (0 : UInt8)).length := by
    rw [hcnf_len, List.length_replicate]; exact hbuf
  have hdj' : DisjointBytes fiInnerInPtr cnf.length w (List.replicate cap (0 : UInt8)).length := by
    rw [hcnf_len, List.length_replicate]; exact hdj
  have hm_sep : (bytes fiInnerInPtr cnf ⋆ region w cap ⋆ emp) m_sub :=
    solveBytesSpec_mem List.length_replicate hbuf'.in_fit (by simpa using hbuf'.work_fit)
      (by simpa using hdj')
  have hQ_sub : fullEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (fiInnerInPtr, BitVec.ofNat 64 cnf.length, w, BitVec.ofNat 64 cap, fuel, ()) m_sub
      (fun _ _ => True) (fun _ _ _ _ => False) :=
    fullEnv_solve_bytes_of ⟨(cnf, cap), emp,
      ⟨rfl, rfl, hbuf'.in_fit, by simpa using hbuf'.work_fit⟩,
      hm_sep, fun _ _ _ _ _ => trivial⟩
  obtain ⟨_, fuel_k, hrun_sub⟩ := detOutcome_spec full_moduleOk rfl fnSolveBytes_mem hQ_sub
  have hF := kissatFi_inner_frame_split h16 hpad h56
  obtain ⟨m_full', hrun_full, hF'⟩ := interpFn_frame_sep hF hrun_sub
  have hlk : lookupFn kissatModule "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] =
      some fnSolveBytes.body :=
    (fun {M : Module} {fn : Fn} (hnd : M.namesNodup) (hfn : fn ∈ M.fns)
        {nm : Sym} {as rs : List Ty}
        (hnm : fn.name = nm) (has : fn.as = as) (hrs : fn.rs = rs) =>
      (by subst hnm; subst has; subst hrs; exact lookupFn_of_mem hnd hfn
        : lookupFn M nm as rs = some (has ▸ hrs ▸ fn.body)))
      full_moduleOk.nodup fnSolveBytes_mem rfl rfl rfl
  refine ⟨m_full', hF', Or.inr ?_⟩
  rw [← hcnf_len]
  refine ⟨fnSolveBytes.body, fuel_k, .ok res.1 m_full',
    hlk, hrun_full,
    (fun h => by cases h), ⟨rfl, rfl⟩⟩

/-- **IR-Level Wrapper Framing Theorem (`kissatFi_detOutcome_eq_inner`)**: for BOTH un-inlined
`kissatModule` and any plan-inlined `kissatModule.inlinePlan plan`, running `kissat_solve_fi` at
canonical base-0 yields the exact return value and inner post-heap of `detOutcome kissatModule
fnSolveBytes` at `(inPtr = 16, workPtr = fiInnerWorkPtr len1 len2, cap = n - pad)`, with the
outer `FiHdr` + `bs2` + alignment-gap frame preserved untouched. -/
public theorem kissatFi_detOutcome_eq_inner {M : Module}
    (hM : ModuleOk (fullEnv.orRun kissatModule) M)
    (hExt : M.externs = []) (hEx : M.exits = [])
    (hFresh : "kissat_solve_fi" ∉ M.names)
    (hSig : kissatSolveBytesExtern.sig ∈ M.sigs)
    (bs1 bs2 : List UInt8) (n : Nat)
    (h16 : 16 ≤ bs1.length) (hpad : fiInnerWorkPad bs1.length bs2.length ≤ n)
    (h56 : bs1.length + bs2.length + n < 2 ^ 56) :
    let cnf := FiHdr.payload bs1
    let pad := fiInnerWorkPad bs1.length bs2.length
    let w := fiInnerWorkPtr bs1.length bs2.length
    let cap := fiInnerWorkCap bs1.length bs2.length n
    let fuel := readU64LE bs1 0
    let m_sub := (cnf.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let inner := detOutcome kissatModule fnSolveBytes
      (fiInnerInPtr, BitVec.ofNat 64 cnf.length, w, BitVec.ofNat 64 cap, fuel, ()) m_sub
    let outer := detOutcome (kissatFiModOfMod M) kissat_solve_fi
      (canonArgs bs1.length bs2.length n) ((bs1 ++ bs2 ++ List.replicate n 0).At 0#64)
    let F_outer : Mem 64 → Prop :=
      bytes 0#64 (bs1.take 16) ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
        bytes (fiPtrOut bs1.length bs2.length) (List.replicate pad 0)
    outer.1 = inner.1 ∧ (Eq inner.2 ⋆ F_outer) outer.2 := by
  intro cnf pad w cap fuel m_sub inner outer F_outer
  obtain ⟨Γ_det, hOk, hwp_of⟩ := kissatFi_orRun_moduleOk_of hM hEx hFresh hSig
  obtain ⟨m_full', hF', hInner⟩ := kissatFi_inner_runEnv_framed h16 hpad h56
  have hwp := hwp_of bs1 bs2 n (fun r m' => r = inner.1 ∧ m' = m_full') h16 hpad (by omega) hInner
  have hMem : kissat_solve_fi ∈ (kissatFiModOfMod M).fns :=
    entry_mem_linkEntry M kissat_solve_fi kissatSolveBytesExtern
  obtain ⟨f_fi, r_fi, m_fi', hrun_fi, hr_eq, hm_eq⟩ :=
    interpFn_terminates_of_wp hOk (by simpa [kissatFiModOfMod, linkEntry_externs] using hExt)
      hMem hwp
  have hdet := detOutcome_eq_of_interpFn hrun_fi
  change outer = (r_fi, m_fi') at hdet
  rw [hdet, hr_eq, hm_eq]
  exact ⟨rfl, hF'⟩

/-! ## 4. Composition with `Verified6` & `kissat_solve_bytes_pure_det` -/

private theorem kissatFi_inner_post_bytes {bs1 bs2 : List UInt8} {n : Nat}
    (h16 : 16 ≤ bs1.length) (hpad : fiInnerWorkPad bs1.length bs2.length ≤ n)
    (h56 : bs1.length + bs2.length + n < 2 ^ 56) :
    let cnf := FiHdr.payload bs1
    let w := fiInnerWorkPtr bs1.length bs2.length
    let cap := fiInnerWorkCap bs1.length bs2.length n
    let fuel := readU64LE bs1 0
    let m_sub := (cnf.At fiInnerInPtr).union ((List.replicate cap 0).At w)
    let inner := detOutcome kissatModule fnSolveBytes
      (fiInnerInPtr, BitVec.ofNat 64 cnf.length, w, BitVec.ofNat 64 cap, fuel, ()) m_sub
    ∃ wOut : List UInt8,
      wOut.length = cap ∧
      (bytes fiInnerInPtr cnf ⋆ bytes w wOut) inner.2 ∧
      kissatSolveObs cnf (List.replicate cap 0) fuel fiInnerInPtr w =
        (inner.1.1, maskKissatScalars wOut,
          if inner.1.1 == 10#64 then extractSolverModel w wOut else []) := by
  intro cnf w cap fuel m_sub inner
  have hcnf_len : cnf.length = bs1.length - 16 := by simp [cnf, FiHdr.payload, fiHdrSize]
  have hbuf := kissatFi_inner_detBuffersOk h16 hpad h56
  have hdj := kissatFi_inner_disjointBytes h16 h56
  have hbuf' : DetBuffersOk fiInnerInPtr w cnf.length (List.replicate cap (0 : UInt8)).length := by
    rw [hcnf_len, List.length_replicate]; exact hbuf
  have hdj' : DisjointBytes fiInnerInPtr cnf.length w (List.replicate cap (0 : UInt8)).length := by
    rw [hcnf_len, List.length_replicate]; exact hdj
  obtain ⟨_, wOut, _, hw_len, _, hm_cw, _, _, _⟩ :=
    kissat_solve_bytes_reloc (wInit₁ := List.replicate cap (0 : UInt8))
      (wInit₂ := List.replicate cap (0 : UInt8)) (fuel := fuel)
      hbuf' hdj' hbuf' hdj' rfl (kissatScalarBytesEq_refl _)
  rw [List.length_replicate] at hw_len hm_cw
  have hload : (Mem.loadBytes inner.2 w cap).getD [] = wOut := by
    have hl := loadBytes_sep_At (by rw [hw_len]; have := hbuf.work_fit; omega)
      (by rw [sep_comm]; exact hm_cw)
    rw [← hw_len, hl]; rfl
  refine ⟨wOut, hw_len, hm_cw, ?_⟩
  unfold kissatSolveObs
  dsimp only
  rw [List.length_replicate]
  exact congrArg (fun bs => (inner.1.1, maskKissatScalars bs,
    if inner.1.1 == 10#64 then extractSolverModel w bs else [])) hload

/-- Core `Verified6` Theorem B bridge for ANY `V : Verified6` wrapping `kissat_solve_fi` over
`M = kissatModule` or `M = kissatModule.inlinePlan plan`: zero-copy `runFastInterpWith` yields
`(rc, mem')` whose inner workspace slice `wOut` at `[w, w + cap)` matches `kissatSolveObs`
bit-for-bit on `rc`, `maskKissatScalars wOut`, and `extractSolverModel` / `kissatFiObs`. -/
public theorem kissatFi_runFastInterpWith_eq_kissatSolveObs {α : Type} {M : Module}
    (hM : ModuleOk (fullEnv.orRun kissatModule) M)
    (hExt : M.externs = []) (hEx : M.exits = [])
    (hFresh : "kissat_solve_fi" ∉ M.names)
    (hSig : kissatSolveBytesExtern.sig ∈ M.sigs)
    (V : Verified6) (hVM : V.M = kissatFiModOfMod M) (hVfn : V.fn = kissat_solve_fi)
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    let cnf := FiHdr.payload bs1.data.toList
    let pad := fiInnerWorkPad bs1.size bs2.size
    let w := fiInnerWorkPtr bs1.size bs2.size
    let wNat := fiInnerWorkPtrNat bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let obs := kissatSolveObs cnf (List.replicate cap 0) fuel fiInnerInPtr w
    ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
      runFastInterpWith V bs1 bs2 n hPre hFit k = k rc mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      wOut.length = cap ∧
      (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
      (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
      rc.toBitVec = obs.1 ∧
      maskKissatScalars wOut = obs.2.1 ∧
      (rc == 10 → extractSolverModel w wOut = obs.2.2) ∧
      (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
        obs.1 ∧
      (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).model.data.toList =
        obs.2.2 := by
  rcases V with ⟨M_v, P_v, fn_v, idx_v, info_v, Pre_v, Post_v, hComp_v, hfn_v, hSig_v,
    hFind_v, hEntry_v, hHalts_v, hSound_v⟩
  dsimp only at hVM hVfn hPre
  subst hVM; subst hVfn
  intro cnf pad w wNat cap fuel obs
  have hl1 : bs1.data.toList.length = bs1.size := Array.length_toList
  have hl2 : bs2.data.toList.length = bs2.size := Array.length_toList
  have h16L : 16 ≤ bs1.data.toList.length := hl1 ▸ h16
  have hpadL : fiInnerWorkPad bs1.data.toList.length bs2.data.toList.length ≤ n :=
    hl1 ▸ hl2 ▸ hpad
  have h56L : bs1.data.toList.length + bs2.data.toList.length + n < 2 ^ 56 :=
    hl1 ▸ hl2 ▸ h56
  obtain ⟨Γ_det, hOk, hwp_of⟩ := kissatFi_orRun_moduleOk_of hM hEx hFresh hSig
  obtain ⟨m_full', hF', hInner⟩ := kissatFi_inner_runEnv_framed h16L hpadL h56L
  obtain ⟨wOut, hw_len, hm_cw, hobs_eq⟩ := kissatFi_inner_post_bytes h16L hpadL h56L
  have hcap_eq : fiInnerWorkCap bs1.data.toList.length bs2.data.toList.length n = cap := by
    rw [hl1, hl2]
  have hw_eq : fiInnerWorkPtr bs1.data.toList.length bs2.data.toList.length = w := by
    rw [hl1, hl2]
  have hpad_eq : fiInnerWorkPad bs1.data.toList.length bs2.data.toList.length = pad := by
    rw [hl1, hl2]
  rw [hcap_eq] at hw_len
  rw [hcap_eq, hw_eq] at hm_cw hobs_eq
  let innerRes := detOutcome kissatModule fnSolveBytes
    (fiInnerInPtr, BitVec.ofNat 64 cnf.length, w, BitVec.ofNat 64 cap, fuel, ())
    ((cnf.At fiInnerInPtr).union ((List.replicate cap 0).At w))
  have hwp0 := hwp_of bs1.data.toList bs2.data.toList n
    (fun r m' => r = innerRes.1 ∧ m' = m_full') h16L hpadL (by omega)
    (by simpa only [hcap_eq, hw_eq] using hInner)
  rw [hl1, hl2] at hwp0
  have hExt' : (kissatFiModOfMod M).externs = [] := hExt
  let V' : Verified6 :=
    ⟨kissatFiModOfMod M, P_v, kissat_solve_fi, idx_v, info_v, Pre_v, Post_v, hComp_v, hfn_v,
      hSig_v, hFind_v, hEntry_v, hHalts_v, hSound_v⟩
  obtain ⟨rc, mem', m', r, hrun, hsz, href, hrc_r, hr_eq, hm_eq⟩ :=
    runFastInterpWith_wp_unique V' hOk hExt' bs1 bs2 n hPre hFit k hwp0
  rw [hm_eq] at href
  have hrc_inner : rc.toBitVec = innerRes.1.1 := by
    have h1 : rc.toBitVec = r.1 := hrc_r.symm
    rw [h1, hr_eq]
  have hrc_eq : rc.toBitVec = obs.1 := by
    rw [hrc_inner]
    exact (congrArg Prod.fst hobs_eq).symm
  have hmask_eq : maskKissatScalars wOut = obs.2.1 :=
    (congrArg (fun p : BitVec 64 × List UInt8 × List UInt8 => p.2.1) hobs_eq).symm
  have hmod_eq : (if rc.toBitVec == 10#64 then extractSolverModel w wOut else []) = obs.2.2 := by
    have h2 := congrArg (fun p : BitVec 64 × List UInt8 × List UInt8 => p.2.2) hobs_eq
    rw [← hrc_inner] at h2
    exact h2.symm
  have hF'_sz : (Eq innerRes.2 ⋆
      (bytes 0#64 (bs1.data.toList.take 16) ⋆ bytes (fiPtr2 bs1.size) bs2.data.toList ⋆
        bytes (fiPtrOut bs1.size bs2.size) (List.replicate pad 0))) m_full' := by
    simpa only [hl1, hl2, hcap_eq, hw_eq, hpad_eq] using hF'
  have hm_all : ((bytes fiInnerInPtr cnf ⋆ bytes w wOut) ⋆
      (bytes 0#64 (bs1.data.toList.take 16) ⋆ bytes (fiPtr2 bs1.size) bs2.data.toList ⋆
        bytes (fiPtrOut bs1.size bs2.size) (List.replicate pad 0))) m_full' :=
    sep_mono (fun x hx => by rw [← hx]; exact hm_cw) hF'_sz
  have hpo : (fiPtrOut bs1.size bs2.size).toNat = bs1.size + bs2.size := by
    unfold fiPtrOut; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hw_add : w = fiPtrOut bs1.size bs2.size + BitVec.ofNat 64 pad := by
    have hpo_fit : (fiPtrOut bs1.size bs2.size).toNat + (BitVec.ofNat 64 n).toNat < 2 ^ 64 := by
      rw [hpo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hle := (fiAlign64Bv_sub_le_iff hpo_fit).mpr (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hpo]; exact hpad)
    have heq := fiAlign64Bv_eq_add_pad_of_le hpo_fit hle
    simpa [w, pad, fiInnerWorkPtr, fiInnerWorkPad, hpo] using heq
  have hpad_cap : pad + cap = n := by
    dsimp only [pad, cap, fiInnerWorkCap]
    omega
  have hm_out_bytes : (bytes (fiPtrOut bs1.size bs2.size) (List.replicate pad 0 ++ wOut) ⋆
      (bytes 0#64 (bs1.data.toList.take 16) ⋆ bytes (fiPtr2 bs1.size) bs2.data.toList ⋆
        bytes fiInnerInPtr cnf)) m_full' := by
    have hm_flat : (bytes (fiPtrOut bs1.size bs2.size) (List.replicate pad 0) ⋆ bytes w wOut ⋆
        (bytes 0#64 (bs1.data.toList.take 16) ⋆ bytes (fiPtr2 bs1.size) bs2.data.toList ⋆
          bytes fiInnerInPtr cnf)) m_full' :=
      sep_cast hm_all (by ac_rfl)
    exact bytes_join_sep (by rw [List.length_replicate, hw_len]; omega)
      (by rw [List.length_replicate, ← hw_add]; exact hm_flat)
  have hw_toNat : w.toNat = wNat := by
    unfold w wNat fiInnerWorkPtr fiInnerWorkPtrNat
    rw [fiAlign64Bv_toNat _ (by rw [hpo]; omega), hpo]
  have hw_end : wNat + cap = bs1.size + bs2.size + n := by
    have ha := fiAlign64Nat_eq_add_pad (bs1.size + bs2.size)
    change fiAlign64Nat (bs1.size + bs2.size) + cap = bs1.size + bs2.size + n
    have hpad_def : fiAlign64PadNat (bs1.size + bs2.size) = pad := rfl
    omega
  have hm_w_sep : (bytes w wOut ⋆
      (bytes 0#64 (bs1.data.toList.take 16) ⋆ bytes (fiPtr2 bs1.size) bs2.data.toList ⋆
        bytes (fiPtrOut bs1.size bs2.size) (List.replicate pad 0) ⋆
        bytes fiInnerInPtr cnf)) m_full' :=
    sep_cast hm_all (by ac_rfl)
  have hex_w : (mem'.extract wNat (wNat + cap)).data.toList = wOut := by
    have h0 := memRefines_extract_of_bytes href (by omega)
      (by rw [hw_toNat, hw_len, hsz]; omega) hm_w_sep
    rwa [hw_toNat, hw_len] at h0
  have hload_out : m_full'.loadBytes (po bs1.size bs2.size) n =
      some (List.replicate pad 0 ++ wOut) := by
    have hlen_out : (List.replicate pad 0 ++ wOut).length = n := by
      rw [List.length_append, List.length_replicate, hw_len, hpad_cap]
    have hl := loadBytes_sep_At (by omega : (List.replicate pad 0 ++ wOut).length ≤ 2 ^ 64)
      hm_out_bytes
    simpa [po, fiPtrOut, hlen_out] using hl
  have hex_out_ba : extractOut bs1.size bs2.size n mem' =
      ⟨(List.replicate pad 0 ++ wOut).toArray⟩ :=
    extractOut_of_loadBytes href (by omega) (by omega) hload_out
  have hex_out : (extractOut bs1.size bs2.size n mem').data.toList =
      List.replicate pad 0 ++ wOut := by
    rw [hex_out_ba]
  have hobs_list := kissatFiObs_eq_list bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')
  have hdrop_wOut : kissatFiInnerWork bs1.size bs2.size
      (extractOut bs1.size bs2.size n mem').data.toList = wOut := by
    unfold kissatFiInnerWork
    rw [hex_out, List.drop_append_of_le_length (by rw [List.length_replicate]; exact Nat.le_refl _)]
    simp [pad]
  have hobs_mod : (kissatFiObs bs1.size bs2.size rc
      (extractOut bs1.size bs2.size n mem')).model.data.toList = obs.2.2 := by
    rw [hobs_list.2]
    unfold kissatFiObsList kissatFiExtractModel
    rw [hdrop_wOut]
    by_cases h10 : (rc.toBitVec == 10#64) = true
    · simp only [h10, ↓reduceIte] at hmod_eq ⊢
      exact hmod_eq
    · simp only [h10, Bool.false_eq_true, ↓reduceIte] at hmod_eq ⊢
      exact hmod_eq
  refine ⟨rc, mem', wOut, hrun, hsz, hw_len, hex_w, hex_out, hrc_eq, hmask_eq, ?_, ?_, hobs_mod⟩
  · intro h10
    have h10_bv : (rc.toBitVec == 10#64) = true := by
      rw [beq_iff_eq]; exact congrArg UInt64.toBitVec (beq_iff_eq.mp h10)
    simpa [h10_bv] using hmod_eq
  · rw [hobs_list.1]; exact hrc_eq

/-- **Theorem B PR-SD6 (`kissatFi_run_eq_pureDet`)**: there exists a pure address-independent
solver function `F` (from `kissat_solve_bytes_pure_det`, matching `kissatSolveObs` at every valid
placement `(inPtr, workPtr)`) such that for EVERY runtime-compiled `hc : FastInterp.compile
(kissatFiModOf kissatUnsatPkg) = .ok prog`, zero-copy `runFastInterpWith` computes the EXACT SAME
return code `rc`, scalar output bytes `maskKissatScalars wOut`, and SAT model bytes as
`F ⟨(cnf, maskKissatScalars (List.replicate cap 0), fuel), _⟩`. -/
public theorem kissatFi_run_eq_pureDet :
    ∃ F : { x : List UInt8 × List UInt8 × BitVec 64 //
        x.1.length + x.2.1.length < 2 ^ 56 } → BitVec 64 × List UInt8 × List UInt8,
      (∀ (cnfBytes wInit : List UInt8) (fuel inPtr workPtr : BitVec 64)
          (hfit : cnfBytes.length + wInit.length < 2 ^ 56),
          DetBuffersOk inPtr workPtr cnfBytes.length wInit.length →
          DisjointBytes inPtr cnfBytes.length workPtr wInit.length →
          kissatSolveObs cnfBytes wInit fuel inPtr workPtr =
            F ⟨(cnfBytes, maskKissatScalars wInit, fuel),
              by rw [maskKissatScalars_length]; exact hfit⟩) ∧
      (∀ {α : Type} {prog : Prog}
          (hc : FastInterp.compile (kissatFiModOf kissatUnsatPkg) = .ok prog)
          (bs1 bs2 : ByteArray) (n : Nat)
          (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
          (h56 : bs1.size + bs2.size + n < 2 ^ 56)
          (hFit : bs1.size + bs2.size + n < USize.size)
          (k : UInt64 → ByteArray → α),
          let V := kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
          let cnf := FiHdr.payload bs1.data.toList
          let pad := fiInnerWorkPad bs1.size bs2.size
          let w := fiInnerWorkPtr bs1.size bs2.size
          let wNat := fiInnerWorkPtrNat bs1.size bs2.size
          let cap := fiInnerWorkCap bs1.size bs2.size n
          let fuel := readU64LE bs1.data.toList 0
          let obs := F ⟨(cnf, maskKissatScalars (List.replicate cap 0), fuel), by
            have hcl : cnf.length = bs1.size - 16 := by
              simp [cnf, FiHdr.payload, fiHdrSize, Array.length_toList]
            have hcap_le : cap ≤ n := Nat.sub_le _ _
            rw [maskKissatScalars_length, List.length_replicate, hcl]
            omega⟩
          ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
            runFastInterpWith V bs1 bs2 n trivial hFit k = k rc mem' ∧
            mem'.size = bs1.size + bs2.size + n ∧
            wOut.length = cap ∧
            (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
            (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
            rc.toBitVec = obs.1 ∧
            maskKissatScalars wOut = obs.2.1 ∧
            (rc == 10 → extractSolverModel w wOut = obs.2.2) ∧
            (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
              obs.1 ∧
            (kissatFiObs bs1.size bs2.size rc
              (extractOut bs1.size bs2.size n mem')).model.data.toList = obs.2.2) := by
  obtain ⟨F, hF⟩ := kissat_solve_bytes_pure_det
  refine ⟨F, hF, fun {α} {prog} hc bs1 bs2 n h16 hpad h56 hFit k => ?_⟩
  have hM := full_moduleOk.orRun kissatModule_opsDet
  have hres := kissatFi_runFastInterpWith_eq_kissatSolveObs hM rfl rfl
    kissat_solve_fi_not_mem_kissat kissatSolveBytes_sig_mem_kissat
    (kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc)
    rfl rfl bs1 bs2 n trivial h16 hpad h56 hFit k
  have hcnf_len : (FiHdr.payload bs1.data.toList).length = bs1.size - 16 := by
    simp [FiHdr.payload, fiHdrSize, Array.length_toList]
  have hbuf : DetBuffersOk fiInnerInPtr (fiInnerWorkPtr bs1.size bs2.size)
      (FiHdr.payload bs1.data.toList).length
      (List.replicate (fiInnerWorkCap bs1.size bs2.size n) (0 : UInt8)).length := by
    rw [hcnf_len, List.length_replicate]; exact kissatFi_inner_detBuffersOk h16 hpad h56
  have hdj : DisjointBytes fiInnerInPtr (FiHdr.payload bs1.data.toList).length
      (fiInnerWorkPtr bs1.size bs2.size)
      (List.replicate (fiInnerWorkCap bs1.size bs2.size n) (0 : UInt8)).length := by
    rw [hcnf_len, List.length_replicate]; exact kissatFi_inner_disjointBytes h16 h56
  have hfit_inner : (FiHdr.payload bs1.data.toList).length +
      (List.replicate (fiInnerWorkCap bs1.size bs2.size n) (0 : UInt8)).length < 2 ^ 56 := by
    rw [hcnf_len, List.length_replicate]; unfold fiInnerWorkCap; omega
  have hobs_F := hF (FiHdr.payload bs1.data.toList)
    (List.replicate (fiInnerWorkCap bs1.size bs2.size n) 0)
    (readU64LE bs1.data.toList 0) fiInnerInPtr (fiInnerWorkPtr bs1.size bs2.size)
    hfit_inner hbuf hdj
  dsimp only at hres ⊢
  rw [← hobs_F]
  exact hres

/-- Dual SAT+UNSAT specialization of `kissatFi_run_eq_pureDet` for `kissatFiDual_verified6`. -/
public theorem kissatFiDual_run_eq_pureDet {α : Type} {prog : Prog}
    (hc : FastInterp.compile (kissatFiModOfDual kissatDualPkg) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    let V := kissatFiDual_verified6 kissatDualPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
    let cnf := FiHdr.payload bs1.data.toList
    let pad := fiInnerWorkPad bs1.size bs2.size
    let w := fiInnerWorkPtr bs1.size bs2.size
    let wNat := fiInnerWorkPtrNat bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let obs := kissatSolveObs cnf (List.replicate cap 0) fuel fiInnerInPtr w
    ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
      runFastInterpWith V bs1 bs2 n trivial hFit k = k rc mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      wOut.length = cap ∧
      (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
      (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
      rc.toBitVec = obs.1 ∧
      maskKissatScalars wOut = obs.2.1 ∧
      (rc == 10 → extractSolverModel w wOut = obs.2.2) ∧
      (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
        obs.1 ∧
      (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).model.data.toList =
        obs.2.2 :=
  kissatFi_runFastInterpWith_eq_kissatSolveObs (full_moduleOk.orRun kissatModule_opsDet) rfl rfl
    kissat_solve_fi_not_mem_kissat kissatSolveBytes_sig_mem_kissat
    (kissatFiDual_verified6 kissatDualPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc)
    rfl rfl bs1 bs2 n trivial h16 hpad h56 hFit k

/-- Direct `(rc, maskKissatScalars innerWork, model)` equation for `runFastInterp` + `kissatFiObs`
on `kissatFi_verified6`. -/
public theorem kissatFi_runFastInterp_obs_eq_kissatSolveObs {prog : Prog}
    (hc : FastInterp.compile (kissatFiModOf kissatUnsatPkg) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let V := kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
    let res := runFastInterp V bs1 bs2 n trivial hFit
    let fiObs := kissatFiObs bs1.size bs2.size res.1 res.2
    let cnf := FiHdr.payload bs1.data.toList
    let w := fiInnerWorkPtr bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    (fiObs.rc.toBitVec,
      maskKissatScalars (kissatFiInnerWork bs1.size bs2.size res.2.data.toList),
      fiObs.model.data.toList) =
      kissatSolveObs cnf (List.replicate cap 0) fuel fiInnerInPtr w := by
  intro V res fiObs cnf w cap fuel
  obtain ⟨rc, mem', wOut, hrun, _, _, _, hex_out, _, hmask, _, hobs_rc, hobs_mod⟩ :=
    kissatFi_runFastInterpWith_eq_kissatSolveObs (full_moduleOk.orRun kissatModule_opsDet) rfl rfl
      kissat_solve_fi_not_mem_kissat kissatSolveBytes_sig_mem_kissat
      V rfl rfl bs1 bs2 n trivial h16 hpad h56 hFit
      (fun rc mem' => (rc, extractOut bs1.size bs2.size n mem'))
  have hres : res = (rc, extractOut bs1.size bs2.size n mem') := hrun
  have hdrop : kissatFiInnerWork bs1.size bs2.size
      (extractOut bs1.size bs2.size n mem').data.toList = wOut := by
    unfold kissatFiInnerWork
    rw [hex_out, List.drop_append_of_le_length (by rw [List.length_replicate]; exact Nat.le_refl _)]
    simp
  dsimp only [fiObs]
  rw [hres, hdrop]
  exact Prod.ext hobs_rc (Prod.ext hmask hobs_mod)

/-! ## 5. Arch-Free Native Agreement Theorem (`ArchKissatAbi`, `0` ISA Imports) -/

/-- **Theorem B Arch-Free Native Agreement (`kissatFi_eq_native_zero_work`)**:
for ANY target architecture `A : ArchKissatAbi` (x86-64 or AArch64, `0` ISA imports), ANY verified
native `LinkedCert` over `kissatModule.inlinePlan fullPlan`, ANY runtime-compiled FastInterp run
`hc : FastInterp.compile (kissatFiModOf kissatUnsatPkg) = .ok prog`, and ANY valid non-null
64-aligned disjoint native placement `(inPtr, workPtr)` with a zero-filled workspace of length
`cap := fiInnerWorkCap bs1.size bs2.size n`, the native binary halts (`Eventually (A.T.mach.step
hh)`) with the **EXACT SAME**:
- return code (`A.retGpr (A.T.mach.data st) = fiRes.1.toBitVec`),
- scalar output bytes (`maskKissatScalars wOut_native = maskKissatScalars innerWork_fi` and
  `kissatScalarBytesEq wOut_native innerWork_fi`),
- SAT model bytes (`fiRes.1 = 10 → extractSolverModel workPtr wOut_native =
  fiObs.model.data.toList`),
- and dual soundness postcondition `Solver.SolveBytesPostDual`,
as our verified pure-Lean `FastInterp` run! -/
public theorem kissatFi_eq_native_zero_work
    (A : ArchKissatAbi) [PostPairOk A.T] {nX maxBound : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl (kissatModule.inlinePlan fullPlan) [] [] nX maxBound)
    (hleg : LegalSigAll A.lt kissatModule.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hcode : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    {prog : Prog} (hc : FastInterp.compile (kissatFiModOf kissatUnsatPkg) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (inPtr workPtr : BitVec 64)
    (hbuf : DetBuffersOk inPtr workPtr (FiHdr.payload bs1.data.toList).length
      (fiInnerWorkCap bs1.size bs2.size n))
    (hdj : DisjointBytes inPtr (FiHdr.payload bs1.data.toList).length
      workPtr (fiInnerWorkCap bs1.size bs2.size n))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.args5Ok s inPtr (BitVec.ofNat 64 (FiHdr.payload bs1.data.toList).length)
      workPtr (BitVec.ofNat 64 (fiInnerWorkCap bs1.size bs2.size n))
      (readU64LE bs1.data.toList 0))
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆
      Eq (((FiHdr.payload bs1.data.toList).At inPtr).union
        ((List.replicate (fiInnerWorkCap bs1.size bs2.size n) 0).At workPtr)) ⋆
      A.entryFrame s ra (cert.bound "kissat_solve_bytes") ⋆ R)) :
    let V := kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
    let fiRes := runFastInterp V bs1 bs2 n trivial hFit
    let fiWork := kissatFiInnerWork bs1.size bs2.size fiRes.2.data.toList
    let fiObs := kissatFiObs bs1.size bs2.size fiRes.1 fiRes.2
    let cnf := FiHdr.payload bs1.data.toList
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSpOk s (A.T.mach.data st) ∧
        A.retGpr (A.T.mach.data st) = fiRes.1.toBitVec ∧
        Solver.SolveBytesPostDual cnf inPtr workPtr fuel cap fiRes.1.toBitVec ∧
        ∃ wOut : List UInt8, wOut.length = cap ∧
          maskKissatScalars wOut = maskKissatScalars fiWork ∧
          kissatScalarBytesEq wOut fiWork ∧
          (fiRes.1 = 10 → extractSolverModel workPtr wOut = fiObs.model.data.toList) ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            bytes inPtr cnf ⋆ bytes workPtr wOut ⋆
            A.exitFrame s (cert.bound "kissat_solve_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "kissat_solve_bytes")) := by
  intro V fiRes fiWork fiObs cnf cap fuel
  have hcnf_len : cnf.length = bs1.size - 16 := by
    simp [cnf, FiHdr.payload, fiHdrSize, Array.length_toList]
  have hfit_inner : cnf.length + cap < 2 ^ 56 := by
    rw [hcnf_len]; unfold cap fiInnerWorkCap; omega
  have hfi_obs := kissatFi_runFastInterp_obs_eq_kissatSolveObs hc bs1 bs2 n h16 hpad h56 hFit
  have hbuf_fi : DetBuffersOk fiInnerInPtr (fiInnerWorkPtr bs1.size bs2.size)
      cnf.length (List.replicate cap (0 : UInt8)).length := by
    rw [hcnf_len, List.length_replicate]; exact kissatFi_inner_detBuffersOk h16 hpad h56
  have hdj_fi : DisjointBytes fiInnerInPtr cnf.length (fiInnerWorkPtr bs1.size bs2.size)
      (List.replicate cap (0 : UInt8)).length := by
    rw [hcnf_len, List.length_replicate]; exact kissatFi_inner_disjointBytes h16 h56
  have hbuf_nat : DetBuffersOk inPtr workPtr cnf.length
      (List.replicate cap (0 : UInt8)).length := by
    rw [List.length_replicate]; exact hbuf
  have hdj_nat : DisjointBytes inPtr cnf.length workPtr
      (List.replicate cap (0 : UInt8)).length := by
    rw [List.length_replicate]; exact hdj
  have ⟨hra, hspE⟩ := A.raReg_spEntry_of_stackPre hsp
  have hmem_e : (A.T.mach.mem s =⋆
      Eq ((cnf.At inPtr).union ((List.replicate cap 0).At workPtr)) ⋆
      A.T.Entry (A.T.mach.getGpr s A.T.frame.sp) ra (cert.bound "kissat_solve_bytes") ⋆ R) :=
    sep_mono_mid (fun _ he => A.entry_of_entryFrame he) hmem
  obtain ⟨F_pure, hF_pure⟩ := kissat_solve_bytes_pure_det
  have hrel_fi_nat : kissatSolveObs cnf (List.replicate cap (0 : UInt8)) fuel inPtr workPtr =
      kissatSolveObs cnf (List.replicate cap (0 : UInt8)) fuel fiInnerInPtr
        (fiInnerWorkPtr bs1.size bs2.size) := by
    have h1 := hF_pure cnf (List.replicate cap (0 : UInt8)) fuel inPtr workPtr
      (by rw [List.length_replicate]; exact hfit_inner) hbuf_nat hdj_nat
    have h2 := hF_pure cnf (List.replicate cap (0 : UInt8)) fuel fiInnerInPtr
      (fiInnerWorkPtr bs1.size bs2.size)
      (by rw [List.length_replicate]; exact hfit_inner) hbuf_fi hdj_fi
    exact h1.trans h2.symm
  have hfnSpec := (cert.fnSpec_orRun_inlinePlan hh fullEnv k₀ hcode hu full_moduleOk
    kissatModule_noExit kissatModule_opsDet hleg fullSolveBytesFn_mem
    (fullEnv_noExit _ fullSolveBytesFn_mem)).2
  let m_nat := (cnf.At inPtr).union ((List.replicate cap (0 : UInt8)).At workPtr)
  let args_nat : Tup Val [i64, i64, i64, i64, i64] :=
    (inPtr, BitVec.ofNat 64 cnf.length, workPtr, BitVec.ofNat 64 cap, fuel, ())
  let res_nat := detOutcome kissatModule fnSolveBytes args_nat m_nat
  have hm_sep_nat : Solver.solveBytesMem inPtr workPtr cnf cap m_nat := by
    have hdj_m := bytes_At_inter_empty (bs₁ := cnf) (bs₂ := List.replicate cap (0 : UInt8))
      hbuf.in_fit (by rw [List.length_replicate]; exact hbuf.work_fit) hdj_nat
    exact sep_iff.mpr ⟨_, _, rfl, hdj_m, rfl, ⟨List.replicate cap 0, List.length_replicate, rfl⟩⟩
  have hQ_nat : fullEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      args_nat m_nat (fun r m' =>
        Solver.SolveBytesPostDual cnf inPtr workPtr fuel cap r.1 ∧
        Solver.solveBytesMem inPtr workPtr cnf cap m')
      (fun _ _ _ _ => False) :=
    fullEnv_solve_bytes_dual_of ⟨(cnf, cap), emp, ⟨rfl, rfl, hbuf.in_fit, hbuf.work_fit⟩,
      by rw [sep_emp]; exact hm_sep_nat,
      fun r _ m' hpost hm' => ⟨hpost, by rw [sep_emp] at hm'; exact hm'⟩⟩
  have hev_nat := Target.FnSpec.det_eventually hfnSpec (detOutcome kissatModule fullSolveBytesFn)
    (fun args' m' Q' hQ' => by
      obtain ⟨hq, f', hrun'⟩ := detOutcome_spec full_moduleOk rfl fullSolveBytesFn_mem hQ'
      exact Or.inr ⟨fullSolveBytesFn.body, f',
        .ok (detOutcome kissatModule fullSolveBytesFn args' m').1
          (detOutcome kissatModule fullSolveBytesFn args' m').2,
        (fun {M : Module} {fn : Fn} (hnd : M.namesNodup) (hfn : fn ∈ M.fns)
            {nm : Sym} {as rs : List Ty}
            (hnm : fn.name = nm) (has : fn.as = as) (hrs : fn.rs = rs) =>
          (by subst hnm; subst has; subst hrs; exact lookupFn_of_mem hnd hfn
            : lookupFn M nm as rs = some (has ▸ hrs ▸ fn.body)))
          full_moduleOk.nodup fullSolveBytesFn_mem rfl rfl rfl, hrun',
        (fun h => by cases h), ⟨hq, rfl, rfl⟩⟩)
    args_nat m_nat _ hQ_nat s ra R (A.argsIn_of_args5 hargs) hra hspE hmem_e
  refine eventually_weaken _ _ _ _ (fun st hst => ?_) hev_nat
  rcases hst with ⟨hpc, ⟨hpost_nat, hm_post_nat⟩, hrets, hrest, hmem'⟩
  have hrev : (region workPtr cap ⋆ bytes inPtr cnf) res_nat.2 := by
    change (bytes inPtr cnf ⋆ region workPtr cap) res_nat.2 at hm_post_nat
    rw [sep_comm]; exact hm_post_nat
  obtain ⟨wOut, hw_len, hm_w⟩ := region_sep_elim hrev
  have hm_cw : (bytes inPtr cnf ⋆ bytes workPtr wOut) res_nat.2 := by
    change (bytes workPtr wOut ⋆ bytes inPtr cnf) res_nat.2 at hm_w
    rw [sep_comm]; exact hm_w
  have hload : (Mem.loadBytes res_nat.2 workPtr cap).getD [] = wOut := by
    have hl := loadBytes_sep_At (by rw [hw_len]; have := hbuf.work_fit; omega)
      (by rw [sep_comm]; exact hm_cw)
    rw [← hw_len, hl]; rfl
  have hobs_nat : (res_nat.1.1, maskKissatScalars wOut,
      if res_nat.1.1 == 10#64 then extractSolverModel workPtr wOut else []) =
      (fiObs.rc.toBitVec, maskKissatScalars fiWork, fiObs.model.data.toList) := by
    have h0 : kissatSolveObs cnf (List.replicate cap (0 : UInt8)) fuel inPtr workPtr =
        (res_nat.1.1, maskKissatScalars wOut,
          if res_nat.1.1 == 10#64 then extractSolverModel workPtr wOut else []) := by
      unfold kissatSolveObs; dsimp only
      rw [List.length_replicate]
      exact congrArg (fun bs => (res_nat.1.1, maskKissatScalars bs,
        if res_nat.1.1 == 10#64 then extractSolverModel workPtr bs else [])) hload
    exact h0.symm.trans (hrel_fi_nat.trans hfi_obs.symm)
  have hfi_obs_rc : fiObs.rc = fiRes.1 := (kissatFiObs_eq_list bs1.size bs2.size fiRes.1 fiRes.2).1
  have hr_eq : res_nat.1.1 = fiRes.1.toBitVec :=
    (congrArg Prod.fst hobs_nat).trans (congrArg UInt64.toBitVec hfi_obs_rc)
  have hmask_eq : maskKissatScalars wOut = maskKissatScalars fiWork :=
    congrArg (fun p : BitVec 64 × List UInt8 × List UInt8 => p.2.1) hobs_nat
  have hscal_eq : kissatScalarBytesEq wOut fiWork :=
    kissatScalarBytesEq_iff_mask.mpr hmask_eq
  have hmod_eq : fiRes.1 = 10 → extractSolverModel workPtr wOut = fiObs.model.data.toList := by
    intro h10
    have h10_nat : (res_nat.1.1 == 10#64) = true := by
      rw [beq_iff_eq, hr_eq, h10]; rfl
    have h2 := congrArg (fun p : BitVec 64 × List UInt8 × List UInt8 => p.2.2) hobs_nat
    simpa [h10_nat] using h2
  have hret_gpr : A.retGpr (A.T.mach.data st) = fiRes.1.toBitVec := by
    have hrg := A.retGpr_eq_of_retsIn (r := res_nat.1.1) hrets
    exact hrg.trans hr_eq
  refine ⟨hpc, A.calleeSpOk_of_restored hrest, hret_gpr, hr_eq ▸ hpost_nat, wOut, hw_len,
    hmask_eq, hscal_eq, hmod_eq, ?_⟩
  rw [sep_assoc, sep_iff] at hmem'
  rcases hmem' with ⟨_, b, hu, hdj_b, rfl, hb⟩
  have hb' : (A.exitFrame s (cert.bound "kissat_solve_bytes") ⋆ R) b :=
    sep_mono (fun _ hex => A.exitFrame_of_exit hex) hb
  have hm_out : ((bytes inPtr cnf ⋆ bytes workPtr wOut) ⋆
      (A.exitFrame s (cert.bound "kissat_solve_bytes") ⋆ R))
      (A.T.mach.mem (A.T.mach.data st)) :=
    sep_iff.mpr ⟨_, b, hu, hdj_b, hm_cw, hb'⟩
  simpa only [sep_assoc] using hm_out

/-- Dual SAT+UNSAT specialization of `kissatFi_eq_native_zero_work` for
`kissatFiDual_verified6`. -/
public theorem kissatFiDual_eq_native_zero_work
    (A : ArchKissatAbi) [PostPairOk A.T] {nX maxBound : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl (kissatModule.inlinePlan fullPlan) [] [] nX maxBound)
    (hleg : LegalSigAll A.lt kissatModule.fns)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hcode : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    {prog : Prog} (hc : FastInterp.compile (kissatFiModOfDual kissatDualPkg) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (inPtr workPtr : BitVec 64)
    (hbuf : DetBuffersOk inPtr workPtr (FiHdr.payload bs1.data.toList).length
      (fiInnerWorkCap bs1.size bs2.size n))
    (hdj : DisjointBytes inPtr (FiHdr.payload bs1.data.toList).length
      workPtr (fiInnerWorkCap bs1.size bs2.size n))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.args5Ok s inPtr (BitVec.ofNat 64 (FiHdr.payload bs1.data.toList).length)
      workPtr (BitVec.ofNat 64 (fiInnerWorkCap bs1.size bs2.size n))
      (readU64LE bs1.data.toList 0))
    (hsp : A.stackPre s ra)
    (hmem : (A.T.mach.mem s =⋆
      Eq (((FiHdr.payload bs1.data.toList).At inPtr).union
        ((List.replicate (fiInnerWorkCap bs1.size bs2.size n) 0).At workPtr)) ⋆
      A.entryFrame s ra (cert.bound "kissat_solve_bytes") ⋆ R)) :
    let V := kissatFiDual_verified6 kissatDualPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
    let fiRes := runFastInterp V bs1 bs2 n trivial hFit
    let fiWork := kissatFiInnerWork bs1.size bs2.size fiRes.2.data.toList
    let fiObs := kissatFiObs bs1.size bs2.size fiRes.1 fiRes.2
    let cnf := FiHdr.payload bs1.data.toList
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSpOk s (A.T.mach.data st) ∧
        A.retGpr (A.T.mach.data st) = fiRes.1.toBitVec ∧
        Solver.SolveBytesPostDual cnf inPtr workPtr fuel cap fiRes.1.toBitVec ∧
        ∃ wOut : List UInt8, wOut.length = cap ∧
          maskKissatScalars wOut = maskKissatScalars fiWork ∧
          kissatScalarBytesEq wOut fiWork ∧
          (fiRes.1 = 10 → extractSolverModel workPtr wOut = fiObs.model.data.toList) ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            bytes inPtr cnf ⋆ bytes workPtr wOut ⋆
            A.exitFrame s (cert.bound "kissat_solve_bytes") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "kissat_solve_bytes")) := by
  have heq : runFastInterp
      (kissatFiDual_verified6 kissatDualPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc)
      bs1 bs2 n trivial hFit =
      runFastInterp
        (kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc)
        bs1 bs2 n trivial hFit := rfl
  simpa only [heq] using
    kissatFi_eq_native_zero_work A cert hleg hh k₀ hcode hu hc bs1 bs2 n h16 hpad h56 hFit
      inPtr workPtr hbuf hdj s ra R hargs hsp hmem

/-! ## 4. Unified `Pack64` Theorem B Determinism Corollaries -/

/-- `Pack64` `runFastInterpPackedWith` version of `kissatFi_run_eq_pureDet`. -/
public theorem kissatFi_runPacked_eq_pureDet :
    ∃ F : { x : List UInt8 × List UInt8 × BitVec 64 //
        x.1.length + x.2.1.length < 2 ^ 56 } → BitVec 64 × List UInt8 × List UInt8,
      (∀ (cnfBytes wInit : List UInt8) (fuel inPtr workPtr : BitVec 64)
          (hfit : cnfBytes.length + wInit.length < 2 ^ 56),
          DetBuffersOk inPtr workPtr cnfBytes.length wInit.length →
          DisjointBytes inPtr cnfBytes.length workPtr wInit.length →
          kissatSolveObs cnfBytes wInit fuel inPtr workPtr =
            F ⟨(cnfBytes, maskKissatScalars wInit, fuel),
              by rw [maskKissatScalars_length]; exact hfit⟩) ∧
      (∀ {α : Type} {prog : Prog}
          (hc : FastInterp.compile (kissatFiModOf kissatUnsatPkg) = .ok prog)
          (pp : PackedProg :=
            (kissatFi_verified6 kissatUnsatPkg rfl rfl rfl
              kissat_solve_fi_not_mem_kissat hc).pack64)
          (bs1 bs2 : ByteArray) (n : Nat)
          (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
          (h56 : bs1.size + bs2.size + n < 2 ^ 56)
          (hFit : bs1.size + bs2.size + n < USize.size)
          (k : UInt64 → ByteArray → α),
          let V := kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
          let cnf := FiHdr.payload bs1.data.toList
          let pad := fiInnerWorkPad bs1.size bs2.size
          let w := fiInnerWorkPtr bs1.size bs2.size
          let wNat := fiInnerWorkPtrNat bs1.size bs2.size
          let cap := fiInnerWorkCap bs1.size bs2.size n
          let fuel := readU64LE bs1.data.toList 0
          let obs := F ⟨(cnf, maskKissatScalars (List.replicate cap 0), fuel), by
            have hcl : cnf.length = bs1.size - 16 := by
              simp [cnf, FiHdr.payload, fiHdrSize, Array.length_toList]
            have hcap_le : cap ≤ n := Nat.sub_le _ _
            rw [maskKissatScalars_length, List.length_replicate, hcl]
            omega⟩
          ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
            runFastInterpPackedWith V pp bs1 bs2 n trivial hFit k = k rc mem' ∧
            mem'.size = bs1.size + bs2.size + n ∧
            wOut.length = cap ∧
            (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
            (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
            rc.toBitVec = obs.1 ∧
            maskKissatScalars wOut = obs.2.1 ∧
            (rc == 10 → extractSolverModel w wOut = obs.2.2) ∧
            (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
              obs.1 ∧
            (kissatFiObs bs1.size bs2.size rc
              (extractOut bs1.size bs2.size n mem')).model.data.toList = obs.2.2) := by
  obtain ⟨F, hF, hRun⟩ := kissatFi_run_eq_pureDet
  refine ⟨F, hF, fun {α} {prog} hc pp bs1 bs2 n h16 hpad h56 hFit k => ?_⟩
  have heq := runFastInterpPackedWith_eq
    (kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc)
    pp bs1 bs2 n trivial hFit k
  dsimp only
  rw [heq]
  exact hRun hc bs1 bs2 n h16 hpad h56 hFit k

/-- `Pack64` dual SAT+UNSAT specialization of `kissatFi_runPacked_eq_pureDet`. -/
public theorem kissatFiDual_runPacked_eq_pureDet {α : Type} {prog : Prog}
    (hc : FastInterp.compile (kissatFiModOfDual kissatDualPkg) = .ok prog)
    (pp : PackedProg :=
      (kissatFiDual_verified6 kissatDualPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    let V := kissatFiDual_verified6 kissatDualPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
    let cnf := FiHdr.payload bs1.data.toList
    let pad := fiInnerWorkPad bs1.size bs2.size
    let w := fiInnerWorkPtr bs1.size bs2.size
    let wNat := fiInnerWorkPtrNat bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    let obs := kissatSolveObs cnf (List.replicate cap 0) fuel fiInnerInPtr w
    ∃ (rc : UInt64) (mem' : ByteArray) (wOut : List UInt8),
      runFastInterpPackedWith V pp bs1 bs2 n trivial hFit k = k rc mem' ∧
      mem'.size = bs1.size + bs2.size + n ∧
      wOut.length = cap ∧
      (mem'.extract wNat (wNat + cap)).data.toList = wOut ∧
      (extractOut bs1.size bs2.size n mem').data.toList = List.replicate pad 0 ++ wOut ∧
      rc.toBitVec = obs.1 ∧
      maskKissatScalars wOut = obs.2.1 ∧
      (rc == 10 → extractSolverModel w wOut = obs.2.2) ∧
      (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).rc.toBitVec =
        obs.1 ∧
      (kissatFiObs bs1.size bs2.size rc (extractOut bs1.size bs2.size n mem')).model.data.toList =
        obs.2.2 := by
  have heq := runFastInterpPackedWith_eq
    (kissatFiDual_verified6 kissatDualPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc)
    pp bs1 bs2 n trivial hFit k
  dsimp only
  rw [heq]
  exact kissatFiDual_run_eq_pureDet hc bs1 bs2 n h16 hpad h56 hFit k

/-- `Pack64` `(rc, maskKissatScalars innerWork, model)` agreement for `runFastInterpPacked`. -/
public theorem kissatFi_runFastInterpPacked_obs_eq_kissatSolveObs {prog : Prog}
    (hc : FastInterp.compile (kissatFiModOf kissatUnsatPkg) = .ok prog)
    (pp : PackedProg :=
      (kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let V := kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc
    let res := runFastInterpPacked V pp bs1 bs2 n trivial hFit
    let fiObs := kissatFiObs bs1.size bs2.size res.1 res.2
    let cnf := FiHdr.payload bs1.data.toList
    let w := fiInnerWorkPtr bs1.size bs2.size
    let cap := fiInnerWorkCap bs1.size bs2.size n
    let fuel := readU64LE bs1.data.toList 0
    (fiObs.rc.toBitVec,
      maskKissatScalars (kissatFiInnerWork bs1.size bs2.size res.2.data.toList),
      fiObs.model.data.toList) =
      kissatSolveObs cnf (List.replicate cap 0) fuel fiInnerInPtr w := by
  have heq := runFastInterpPacked_eq
    (kissatFi_verified6 kissatUnsatPkg rfl rfl rfl kissat_solve_fi_not_mem_kissat hc)
    pp bs1 bs2 n trivial hFit
  dsimp only
  rw [heq]
  exact kissatFi_runFastInterp_obs_eq_kissatSolveObs hc bs1 bs2 n h16 hpad h56 hFit

end LeanQbe.T.Examples.FastInterp
