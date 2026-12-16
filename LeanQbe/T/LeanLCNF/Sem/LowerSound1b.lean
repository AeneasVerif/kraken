module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound1
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.C0Grind

/-!
# Heap Object & Allocation Simulation Proofs (`LowerSound1b`)

Companion to `LowerSound1.lean` providing separation-logic and `LExpr.wp` proofs for:
1. Runtime state, bytes/cells/`readBitsLE`, and `LcnfObj` memory helpers (`m_rc`, `m_tag`, fields,
   scalar data, disjointness, well-formedness)
2. `allocObj`, `storeFields`, constructor initialization, `boxU64`, and their `LMMono` lemmas
-/

set_option autoImplicit false
set_option framecalc.check false

public section

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec Runtime.Spec.Rt Runtime.Spec.BigNum Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open LeanQbe.T.Frontend.C0
open LeanQbe.T.C0Grind
open Std.ExtHashMap
open scoped LeanQbe.T.FC

/-! ## 1. Runtime State, Bytes, and `LcnfObj` Memory Helpers -/

private theorem nat_le_ceil8 (k : Nat) : k ≤ (k + 7) / 8 * 8 := by
  have h1 := Nat.div_add_mod (k + 7) 8
  have h2 : (k + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  rw [Nat.mul_comm] at h1
  exact Nat.le_of_add_le_add_right (h1 ▸ Nat.add_le_add_left h2 _)

private theorem align8_of_mod8 {sz : Nat} (h : sz % 8 = 0) : align8 sz = sz := by
  unfold align8
  have hq : sz = 8 * (sz / 8) := by
    have h1 := Nat.div_add_mod sz 8; rw [h, Nat.add_zero] at h1; exact h1.symm
  conv => lhs; rw [hq, Nat.add_comm, Nat.add_mul_div_left _ _ (by decide),
    show 7 / 8 = 0 by decide, Nat.zero_add, Nat.mul_comm]
  exact hq.symm

private theorem region_pop8_cell64 {a : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h8 : 8 ≤ n) (hn : n ≤ 2 ^ 64) (hm : (region a n ⋆ F) m) :
    ∃ v0 : BitVec 64, (cell64 a v0 ⋆ (region (a + 8#64) (n - 8) ⋆ F)) m := by
  have hsp : region a n = (region a 8 ⋆ region (a + 8#64) (n - 8)) :=
    (region_merge_eq (Nat.add_sub_of_le h8) hn).symm
  rw [hsp, sep_assoc] at hm
  obtain ⟨v0, hv0⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h) hm)
  exact ⟨v0, hv0⟩

theorem hinv_of_preservesMeta {rt : BitVec 64} {σ : HState} {st' : RtC0State}
    {objs' : List LcnfObj} (hinv : HInv rt σ) (hpm : st'.PreservesMeta σ.st) :
    HInv rt { st := st', objs := objs', scr := σ.scr, scrLimbs := σ.scrLimbs } := by
  refine ⟨?_, hinv.2⟩
  simpa [RtC0State.Bounded48, hpm.2.2.2.1] using hinv.1

theorem hstate_mem_unfold (rt : BitVec 64) (σ : HState) :
    σ.mem rt =
      (rtC0Inv rt σ.st ⋆
        cell64 (rt + 33672#64) σ.scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
        array64 σ.scr σ.scrLimbs ⋆
        lcnfHeap σ.objs) := by
  simp only [HState.mem.eq_1, bigNumRtInv.eq_1, sep_assoc]

theorem writeNatLE_eq_toBytes : ∀ (k n : Nat), writeNatLE n k = Int.toBytes k (n : Int)
  | 0, _ => by rw [writeNatLE.eq_1, Int.toBytes.eq_1]
  | k + 1, n => by
    rw [writeNatLE.eq_2, Int.toBytes.eq_2, writeNatLE_eq_toBytes k (n / 256)]
    have htake : ((n : Int).take 8).toNat.toUInt8 = UInt8.ofNat (n % 256) := by
      simp only [Int.take, show (2 ^ 8 : Int) = ((256 : Nat) : Int) by decide]
      rw [← Int.natCast_emod n 256, Int.toNat_natCast]
    have hdiv : ((n : Int) / 256) = ((n / 256 : Nat) : Int) := (Int.natCast_ediv n 256).symm
    rw [htake, hdiv]

theorem bytes_writeNatLE8_eq_cell64 (a v : BitVec 64) :
    bytes a (writeNatLE v.toNat 8) = cell64 a v := by
  rw [bytes.eq_1, writeNatLE_eq_toBytes, cell64_eq_word8]
  rfl

private theorem toBytes_readNatLE :
    ∀ (k : Nat) (bs : List UInt8) (off : Nat),
      off + k ≤ bs.length →
      Int.toBytes k (readNatLE bs off k : Int) = (bs.drop off).take k
  | 0, bs, off, _ => by rw [readNatLE.eq_1, Int.toBytes.eq_1]; rfl
  | k + 1, bs, off, hk => by
    have hlt : off < bs.length :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k)) hk
    have hget : bs.getD off 0 = bs[off] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [readNatLE.eq_2, hget, Int.toBytes.eq_2]
    have hb : (bs[off]'hlt).toNat < 256 := (bs[off]'hlt).toNat_lt
    have htake :
        ((((bs[off]'hlt).toNat + 256 * readNatLE bs (off + 1) k : Nat) : Int).take
          8).toNat.toUInt8 = bs[off]'hlt := by
      simp only [Int.take, show (2 ^ 8 : Int) = ((256 : Nat) : Int) by decide]
      rw [← Int.natCast_emod _ 256, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb,
        Int.toNat_natCast]
      exact UInt8.ofNat_toNat
    have hdiv :
        (((bs[off]'hlt).toNat + 256 * readNatLE bs (off + 1) k : Nat) : Int) / 256 =
          (readNatLE bs (off + 1) k : Int) := by
      change (((bs[off]'hlt).toNat + 256 * readNatLE bs (off + 1) k : Nat) : Int) /
          ((256 : Nat) : Int) = _
      rw [← Int.natCast_ediv _ 256, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hb, Nat.zero_add]
    have hk' : off + 1 + k ≤ bs.length := by rwa [Nat.add_right_comm]
    rw [htake, hdiv, toBytes_readNatLE k bs (off + 1) hk',
      List.drop_eq_getElem_cons hlt, List.take_succ_cons]

private theorem bytes_focus_slice {base : BitVec 64} {bs : List UInt8} {off k : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + k ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hm : (bytes base bs ⋆ F) m) :
    m =*> Eq (((bs.drop off).take k).At (base + BitVec.ofNat 64 off)) := by
  let pre := bs.take off
  let mid := (bs.drop off).take k
  let suf := bs.drop (off + k)
  have hpreL : pre.length = off := List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) hoff)
  have hmidL : mid.length = k := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hoff)]
  have hsufL : suf.length = bs.length - (off + k) := List.length_drop
  have hmidSufL : (mid ++ suf).length = bs.length - off := by
    rw [List.length_append, hmidL, hsufL, ← Nat.sub_sub,
      Nat.add_sub_of_le (Nat.le_sub_of_add_le' hoff)]
  have hbsEq : bs = pre ++ (mid ++ suf) := by
    have h1 := (List.take_append_drop off bs).symm
    have h2 := (List.take_append_drop k (bs.drop off)).symm
    rw [List.drop_drop] at h2
    exact h1.trans (congrArg (pre ++ ·) h2)
  have hlen1 : pre.length + (mid ++ suf).length ≤ 2 ^ 64 := by
    rw [hpreL, hmidSufL, Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) hoff)]; exact hlen
  have hlen2 : mid.length + suf.length ≤ 2 ^ 64 := by
    rw [← List.length_append, hmidSufL]; exact Nat.le_trans (Nat.sub_le _ _) hlen
  rw [bytes.eq_1, hbsEq, Mem.At_append_sep pre (mid ++ suf) base hlen1, hpreL,
    Mem.At_append_sep mid suf (base + BitVec.ofNat 64 off) hlen2, hmidL] at hm
  exact ⟨Eq (pre.At base) ⋆ Eq (suf.At (base + BitVec.ofNat 64 off + BitVec.ofNat 64 k)) ⋆ F,
    fperm% hm⟩

theorem readBitsLE_bytes_loadVal {base : BitVec 64} {bs : List UInt8} {off w : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + (w + 7) / 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ F) m) :
    loadVal m (.bits w) (base + BitVec.ofNat 64 off) = some (readBitsLE w bs off) := by
  have hm' : m =*> Eq ((Int.toBytes (Ty.bits w).bytes
      (readNatLE bs off ((w + 7) / 8) : Int)).At (base + BitVec.ofNat 64 off)) := by
    rw [show (Ty.bits w).bytes = (w + 7) / 8 from rfl, toBytes_readNatLE _ bs off hoff]
    exact bytes_focus_slice hoff hlen hm
  have hld := loadVal_toBytes_bits (n := w)
    (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ off) hoff) hlen) hm'.choose_spec
  simpa [readBitsLE, BitVec.ofInt_natCast] using hld

theorem lcnfObj_header_setWidth32 (o : LcnfObj) :
    BitVec.setWidth 32 o.header = o.rc := by
  unfold LcnfObj.header; c0_bv_bit_grind

theorem lcnfObjMem_load_i32_rc {o : LcnfObj} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (lcnfObjMem o ⋆ F) m) :
    loadVal m i32 o.addr = some o.rc := by
  rw [lcnfObjMem_eq_header_body, sep_assoc, cell64_eq_word8, word8_eq_int4_sep, sep_assoc] at hm
  have h := load_int4 hm
  rwa [lcnfObj_header_setWidth32] at h

theorem lcnfObjMem_store_i32_rc {o : LcnfObj} (rc' : BitVec 32) {F : Mem 64 → Prop} {m : Mem 64}
    (_hwf : o.Wf) (hm : (lcnfObjMem o ⋆ F) m) :
    storeOk m i32 o.addr ∧
      (lcnfObjMem (o.withRc rc') ⋆ F) (storeMem m i32 o.addr rc') := by
  have hdrop :
      List.drop 4 (Int.toBytes 8 (o.withRc rc').header.toNat) =
        List.drop 4 (Int.toBytes 8 o.header.toNat) := by
    have hhi : (o.withRc rc').header >>> 32 = o.header >>> 32 := by
      unfold LcnfObj.header LcnfObj.withRc; c0_bv_bit_grind
    have hhiNat : (o.withRc rc').header.toNat / 2 ^ 32 = o.header.toNat / 2 ^ 32 := by
      have := congrArg BitVec.toNat hhi
      simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using this
    have h256 : ∀ v : Nat,
        List.drop 4 (Int.toBytes 8 (v : Int)) = Int.toBytes 4 ((v / 2 ^ 32 : Nat) : Int) := by
      intro v
      iterate 4 rw [Int.toBytes.eq_2]
      simp only [List.drop_succ_cons, List.drop_zero]
      congr 1
      change (v : Int) / ((256 : Nat) : Int) / ((256 : Nat) : Int) /
        ((256 : Nat) : Int) / ((256 : Nat) : Int) = _
      iterate 4 rw [← Int.natCast_ediv _ 256]
      simp only [Nat.div_div_eq_div_mul]
    rw [h256, h256, hhiNat]
  rw [lcnfObjMem_eq_header_body, sep_assoc, cell64_eq_word8, word8_eq_int4_sep, sep_assoc] at hm
  obtain ⟨hok, hm'⟩ := store_int4 rc' hm
  refine ⟨hok, ?_⟩
  have hrcEq : rc'.setWidth 64 = BitVec.setWidth 64 (BitVec.setWidth 32 (o.withRc rc').header) := by
    rw [lcnfObj_header_setWidth32 (o.withRc rc')]; rfl
  rw [show Kraken.Bedrock2.Test.int4 o.addr (rc'.setWidth 64) =
      Kraken.Bedrock2.Test.int4 o.addr (o.withRc rc').header by rw [hrcEq, int4_setWidth32]] at hm'
  rwa [lcnfObjMem_eq_header_body, lcnfObjBody_withRc, sep_assoc, cell64_eq_word8,
    word8_eq_int4_sep, hdrop, show (o.withRc rc').addr = o.addr from rfl, sep_assoc]

private theorem toBytes_8_byte7 (v : BitVec 64) :
    ((Int.toBytes 8 (v.toNat : Int))[7]'(by
      rw [Int.toBytes_length]; decide)).toNat = (v >>> 56).toNat := by
  have hlt := v.isLt
  have hget : ((Int.toBytes 8 (v.toNat : Int))[7]'(by rw [Int.toBytes_length]; decide)) =
      (Int.toBytes 8 (v.toNat : Int)).getD 7 0 :=
    (LeanQbe.T.C0Grind.list_getD_eq_getElem _).symm
  rw [hget]
  iterate 8 rw [Int.toBytes.eq_2]
  simp only [List.getD_cons_succ, List.getD_cons_zero, Int.take,
    show (2 ^ 8 : Int) = 256 by decide, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change ((((v.toNat : Int) / ((256 : Nat) : Int) / ((256 : Nat) : Int) /
    ((256 : Nat) : Int) / ((256 : Nat) : Int) / ((256 : Nat) : Int) /
    ((256 : Nat) : Int) / ((256 : Nat) : Int)) % ((256 : Nat) : Int)).toNat % 256) =
    v.toNat / 2 ^ 56
  iterate 7 rw [← Int.natCast_ediv _ 256]
  rw [← Int.natCast_emod _ 256, Int.toNat_natCast]
  simp only [Nat.div_div_eq_div_mul]
  have hq : v.toNat / 2 ^ 56 < 256 := Nat.div_lt_of_lt_mul hlt
  change ((v.toNat / 2 ^ 56) % 256) % 256 = v.toNat / 2 ^ 56
  rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq]

theorem lcnfObjMem_load_i8_tag {o : LcnfObj} {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : o.Wf) (hm : (lcnfObjMem o ⋆ F) m) :
    loadVal m i8 (o.addr + 7#64) = some (BitVec.ofNat 8 o.tag) := by
  rw [lcnfObjMem_eq_header_body, sep_assoc] at hm
  have hbytes : bytes o.addr (Int.toBytes 8 (o.header.toNat : Int)) = cell64 o.addr o.header := by
    rw [bytes.eq_1, cell64_eq_word8]; rfl
  rw [← hbytes] at hm
  have hlen : (Int.toBytes 8 (o.header.toNat : Int)).length = 8 := Int.toBytes_length 8 _
  have h7lt : 7 < (Int.toBytes 8 (o.header.toNat : Int)).length := by rw [hlen]; decide
  have hld := load_bytes_at (i := 7) h7lt (by rw [hlen]; decide) hm
  have htagLt : o.tag < 256 := hwf.2.2.2.2.2.1
  have htag := LcnfObj.header_tag o hwf.2.2.2.1 hwf.2.2.2.2.1 htagLt
  have h7 := toBytes_8_byte7 o.header
  have hbyte7 :
      BitVec.ofNat 8 ((Int.toBytes 8 (o.header.toNat : Int))[7]'h7lt).toNat =
        BitVec.ofNat 8 o.tag := by
    rw [h7, htag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans htagLt (by decide))]
  simpa [hbyte7] using hld

@[local framecalc] private theorem fc_lcnfObjMem_ctor (o : LcnfObj) (htag : o.tag ≤ 244) :
    lcnfObjMem o =
      (cell64 o.addr o.header ⋆ array64 (o.addr + 8#64) o.fields ⋆
        bytes (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length)) o.scalarData ⋆
        region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
          (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tag_le_244_ne_special htag
  simp only [lcnfObjMem, h1, h2, h3, h4, h5, ↓reduceIte]

theorem lcnfObjMem_load_field {o : LcnfObj} {i : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (htag : o.tag ≤ 244) (hi : i < o.fields.length) (hm : (lcnfObjMem o ⋆ F) m) :
    loadVal m i64 (o.addr + BitVec.ofNat 64 (8 + 8 * i)) = some (o.fields[i]'hi) := by
  rw [fc_lcnfObjMem_ctor o htag, array64_focus (o.addr + 8#64) o.fields hi,
    ptr_add_nat_p o.addr 8 (8 * i)] at hm
  exact loadVal_cell64 (fperm% hm)

theorem lcnfObjMem_load_scalar {o : LcnfObj} {bOff w : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : o.Wf) (htag : o.tag ≤ 244)
    (hoff : bOff + (w + 7) / 8 ≤ o.scalarData.length) (hm : (lcnfObjMem o ⋆ F) m) :
    loadVal m (.bits w) (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + bOff)) =
      some (readBitsLE w o.scalarData bOff) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tag_le_244_ne_special htag
  have hspec := hwf.2.2.2.2.2.2.2.2.2
  simp only [h1, h2, h3, h4, h5, ↓reduceIte] at hspec
  have hlen : o.scalarData.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
      (Nat.lt_of_le_of_lt hspec.2.2.1 (Nat.lt_trans hwf.2.2.2.1 (by decide))))
  rw [fc_lcnfObjMem_ctor o htag] at hm
  have hmScal : (bytes (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length)) o.scalarData ⋆
      (cell64 o.addr o.header ⋆ array64 (o.addr + 8#64) o.fields ⋆
       region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
         (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length)) ⋆ F)) m := fperm% hm
  rw [← ptr_add_nat_p o.addr (8 + 8 * o.fields.length) bOff]
  exact readBitsLE_bytes_loadVal hoff hlen hmScal

theorem lcnfObj_withRc_self (o : LcnfObj) : o.withRc o.rc = o := rfl

theorem lcnfHeap_disj_of_cell64 {p v : BitVec 64} {objs : List LcnfObj} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (cell64 p v ⋆ lcnfHeap objs ⋆ F) m) :
    ∀ o ∈ objs, o.addr ≠ p := by
  intro o ho heq
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ho
  rw [lcnfHeap_focus objs hidx, lcnfObjMem_eq_header_body, heq] at hm
  have hm' : ∃ R', ((cell64 p v ⋆ emp) ⋆ (cell64 p objs[idx].header ⋆ R')) m := by
    refine ⟨lcnfObjBody objs[idx] ⋆ lcnfHeap (objs.take idx) ⋆ lcnfHeap (objs.drop (idx + 1)) ⋆ F,
      ?_⟩
    fperm hm
  exact cell64_conflict p v objs[idx].header emp _ m hm'.choose_spec

theorem lcnfObj_ctor_wf {p : BitVec 64} {ci : LcCtor} {vs : List (BitVec 64)}
    {scal : List UInt8}
    (hp0 : p ≠ 0#64) (hp8 : p.toNat % 8 = 0)
    (hcidx : ci.cidx ≤ 244) (hsz : ci.size < 256)
    (hmin : rtMinObjBytes ≤ ci.byteSize) (hmax : ci.byteSize < 65536)
    (hvs : vs.length = ci.size) (hscal : scal.length = 8 * ci.usize + ci.ssize) :
    LcnfObj.Wf
      { addr := p, rc := 1#32, csSz := ci.byteSize, other := ci.size, tag := ci.cidx,
        fields := vs, scalarData := scal } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tag_le_244_ne_special hcidx
  let obj : LcnfObj :=
    { addr := p, rc := 1#32, csSz := ci.byteSize, other := ci.size, tag := ci.cidx,
      fields := vs, scalarData := scal }
  have hmod : ci.byteSize % 8 = 0 := Nat.mul_mod_left _ 8
  have htb : obj.totalBytes = ci.byteSize := by
    simp only [obj, LcnfObj.totalBytes, h2, h3, h4, h5, ↓reduceIte]
  have hbound : 8 + 8 * vs.length + scal.length ≤ ci.byteSize := by
    rw [hvs, hscal, ← Nat.add_assoc (8 + 8 * ci.size)]
    exact nat_le_ceil8 _
  have hrc0 : (0 : Int) ≤ (1#32 : BitVec 32).toInt := by decide
  have htagLt : ci.cidx < 256 := Nat.lt_of_le_of_lt hcidx (by decide)
  have hmin' : rtMinObjBytes ≤ obj.totalBytes := by rw [htb]; exact hmin
  have hmax' : obj.totalBytes < rtMaxObjBytes := by
    rw [htb]; exact Nat.lt_trans hmax (by decide)
  have hmod' : obj.totalBytes % 8 = 0 := by rw [htb]; exact hmod
  refine ⟨hp0, hp8, hrc0, hmax, hsz, htagLt, hmin', hmax', hmod', ?_⟩
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]
  exact ⟨hcidx, hvs, hbound, hmod⟩

theorem lcnfObj_boxU64_wf {p v : BitVec 64} (hp0 : p ≠ 0#64) (hp8 : p.toNat % 8 = 0) :
    LcnfObj.Wf
      { addr := p, rc := 1#32, csSz := 16, other := 0, tag := 0,
        scalarData := writeNatLE v.toNat 8 } := by
  have hlen : (writeNatLE v.toNat 8).length = 8 := by
    rw [writeNatLE_eq_toBytes, Int.toBytes_length]
  obtain ⟨h1, h2, h3, h4, h5⟩ := tag_le_244_ne_special (by decide : 0 ≤ 244)
  let obj : LcnfObj :=
    { addr := p, rc := 1#32, csSz := 16, other := 0, tag := 0,
      scalarData := writeNatLE v.toNat 8 }
  have htb : obj.totalBytes = 16 := by
    simp only [obj, LcnfObj.totalBytes, h2, h3, h4, h5, ↓reduceIte]
  have hmin' : rtMinObjBytes ≤ obj.totalBytes := by
    rw [htb]; unfold rtMinObjBytes; decide
  have hmax' : obj.totalBytes < rtMaxObjBytes := by
    rw [htb]; unfold rtMaxObjBytes; decide
  have hmod' : obj.totalBytes % 8 = 0 := by rw [htb]
  refine ⟨hp0, hp8, by dsimp [obj]; decide, by dsimp [obj]; decide,
    by dsimp [obj]; decide, by dsimp [obj]; decide, hmin', hmax', hmod', ?_⟩
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]
  exact ⟨by decide, by decide, by simp [hlen], by decide⟩

/-! ## 2. Allocation, Field Initialization, and `LMMono` Combinators -/

theorem allocObj_mono {rt : LArg} {sz hdr : Nat} {k : LArg → LM LExpr}
    (hk : ∀ r, LMMono (k r)) : LMMono (allocObj rt sz hdr k) :=
  call1_mono fun p => storeAt_mono (hk p)

theorem storeFields_mono {p : LArg} :
    ∀ off vs (k : LM LExpr), LMMono k → LMMono (storeFields p off vs k)
  | _, [], _, hk => hk
  | off, _ :: vs, k, hk => storeAt_mono (storeFields_mono (off + 8) vs k hk)

theorem boxU64_mono {rt x : LArg} {k : LArg → LM LExpr} (hk : ∀ r, LMMono (k r)) :
    LMMono (boxU64 rt x k) :=
  allocObj_mono fun p => storeAt_mono (hk p)

theorem allocObj_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty} {QT : Post rs} {XT : XPost}
    {rtArg : LArg} {sz hdr : Nat} {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (allocObj rtArg sz hdr k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt)
    (hszLo : rtMinObjBytes ≤ sz) (hszHi : sz < 65536) (hsz8 : sz % 8 = 0)
    (hcan : canAllocBytes σ.st sz)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hk : ∀ (p : BitVec 64) (st' : RtC0State) (rp : LArg) (ek : LExpr)
        (ρ' : Frontend.C0.VEnv) (nr : Nat) (m' : Mem 64),
      p ≠ 0#64 → p.toNat % 8 = 0 →
      (∀ o ∈ σ.objs, o.addr ≠ p) →
      st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → σ.st.rem - sz ≤ st'.rem →
      n + 1 ≤ nr →
      HInv rt { st := st', objs := σ.objs, scr := σ.scr, scrLimbs := σ.scrLimbs } →
      (cell64 p (BitVec.ofNat 64 hdr) ⋆ region (p + 8#64) (sz - 8) ⋆
        ({ st := st', objs := σ.objs, scr := σ.scr, scrLimbs := σ.scrLimbs } : HState).mem rt ⋆
        R) m' →
      (k rp).run nr = .ok (ek, n') →
      argIdsBelow rp nr → VEnvAgreeBelow n ρ' ρ → LArg.eval ρ' i64 rp = some p →
      LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  unfold allocObj at hrun
  have hsig : ("lcnf_alloc", [i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  have hszNat : (BitVec.ofNat 64 sz).toNat = sz := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hszHi (by decide))]
  have halign : align8 sz = sz := align8_of_mod8 hsz8
  let scrFrame : Mem 64 → Prop :=
    cell64 (rt + 33672#64) σ.scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
    array64 σ.scr σ.scrLimbs ⋆
    lcnfHeap σ.objs ⋆ R
  have hmRt : (rtC0Inv rt σ.st ⋆ scrFrame) mem := by
    rw [hstate_mem_unfold] at hm
    dsimp only [scrFrame]; fperm hm
  let P : Post [i64] := fun (p, ()) m1 =>
    ∃ st' : RtC0State,
      p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ st'.PreservesMeta σ.st ∧ st'.rem ≤ σ.st.rem ∧
      σ.st.rem - sz ≤ st'.rem ∧ (rtC0Inv rt st' ⋆ region p sz ⋆ scrFrame) m1
  let E : XPost := fun _ _ _ _ => False
  have hspec : lcnfAllocRemSpec (rt, BitVec.ofNat 64 sz, ()) mem P E := by
    refine ⟨σ.st, scrFrame,
      by rw [hszNat]; exact Nat.le_of_lt (Nat.lt_trans hszHi (by decide)),
      by rw [hszNat, halign]; exact hszLo,
      by rw [hszNat, halign]; exact Nat.lt_trans hszHi (by decide),
      by rw [hszNat, halign]; exact hcan, hmRt, ?_⟩
    intro p st' m1 hp0 hp8 hpm hremLe hremLo hm1
    rw [hszNat, halign] at hremLo hm1
    exact ⟨st', hp0, hp8, hpm, hremLe, hremLo, hm1⟩
  refine call1_wp hrun
    (evalArgs_cons hrt (evalArgs_cons (LArg.eval_imm_self ρ i64 (BitVec.ofNat 64 sz))
      (evalArgs_nil ρ)))
    (hΓ.rt hsig (rtC0CoreEnv_lcnf_alloc hspec))
    (fun _ _ _ _ hf => False.elim hf) ?_
  intro rp ek1 hek1 hrp p m1 ⟨st', hp0, hp8, hpm, hremLe, hremLo, hm1⟩ hagr1 hevp1
  have hmCell : ∃ v0 : BitVec 64,
      (cell64 p v0 ⋆ (rtC0Inv rt st' ⋆ region (p + 8#64) (sz - 8) ⋆ scrFrame)) m1 := by
    obtain ⟨v0, hv0⟩ := region_pop8_cell64 (Nat.le_trans (by decide) hszLo)
      (Nat.le_of_lt (Nat.lt_trans hszHi (by decide))) (fperm% hm1)
    exact ⟨v0, fperm% hv0⟩
  obtain ⟨v0, hmCell'⟩ := hmCell
  have hdisj : ∀ o ∈ σ.objs, o.addr ≠ p := by
    have hmHeap : ∃ F, (cell64 p v0 ⋆ lcnfHeap σ.objs ⋆ F) m1 := by
      refine ⟨rtC0Inv rt st' ⋆ region (p + 8#64) (sz - 8) ⋆
        cell64 (rt + 33672#64) σ.scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
        array64 σ.scr σ.scrLimbs ⋆ R, ?_⟩
      dsimp only [scrFrame] at hmCell'; fperm hmCell'
    exact lcnfHeap_disj_of_cell64 hmHeap.choose_spec
  obtain ⟨hok, hst2⟩ := store_cell64 (BitVec.ofNat 64 hdr) hmCell'
  refine storeAt_wp hek1 (LArg.eval_imm_self _ i64 (BitVec.ofNat 64 hdr)) trivial hevp1 hrp
    (by simpa using hok) ?_
  intro ek2 ρ2 nk hnk hek2 hagr2
  let σ' : HState := { st := st', objs := σ.objs, scr := σ.scr, scrLimbs := σ.scrLimbs }
  have hmPost : (cell64 p (BitVec.ofNat 64 hdr) ⋆ region (p + 8#64) (sz - 8) ⋆ σ'.mem rt ⋆ R)
      (storeMem m1 i64 (p + BitVec.ofNat 64 0) (BitVec.ofNat 64 hdr)) := by
    rw [show p + BitVec.ofNat 64 0 = p by simp, hstate_mem_unfold]
    dsimp only [σ', scrFrame] at hst2 ⊢
    fperm hst2
  exact hk p st' rp ek2 ρ2 nk _ hp0 hp8 hdisj hpm hremLe hremLo hnk
    (hinv_of_preservesMeta hinv hpm) hmPost hek2
    (argIdsBelow_mono hnk hrp) ((hagr2.mono (Nat.le_succ n)).trans hagr1)
    ((hagr2.eval hrp).trans hevp1)

theorem storeFields_wp {Γ : Env} {rs : List Ty} {QT : Post rs} {XT : XPost}
    {pArg : LArg} {p : BitVec 64}
    {n' : Nat} {J : JEnv} {k : LM LExpr} :
    ∀ (off : Nat) (vsArgs : List LArg) (vs : List (BitVec 64))
      (F : Mem 64 → Prop) (n : Nat) (e : LExpr) (ρ : Frontend.C0.VEnv) (mem : Mem 64),
      vsArgs.length = vs.length →
      8 * vs.length ≤ 2 ^ 64 →
      (storeFields pArg off vsArgs k).run n = .ok (e, n') →
      LArg.eval ρ i64 pArg = some p → argIdsBelow pArg n →
      (∀ a ∈ vsArgs, argIdsBelow a n) →
      (∀ pr ∈ vsArgs.zip vs, LArg.eval ρ i64 pr.1 = some pr.2) →
      (region (p + BitVec.ofNat 64 off) (8 * vs.length) ⋆ F) mem →
      (∀ (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nk : Nat) (m' : Mem 64),
        n ≤ nk → k.run nk = .ok (ek, n') → VEnvAgreeBelow n ρ' ρ →
        (array64 (p + BitVec.ofNat 64 off) vs ⋆ F) m' →
        LExpr.wp Γ QT XT ek ρ' J m') →
      LExpr.wp Γ QT XT e ρ J mem := by
  intro off vsArgs
  induction vsArgs generalizing off with
  | nil =>
    intro vs F n e ρ mem hlen _ hrun _ _ _ _ hm hk
    rcases vs with _ | ⟨_, _⟩
    · simp only [storeFields] at hrun
      simp only [List.length_nil, Nat.mul_zero, region_zero] at hm
      exact hk e ρ n mem (Nat.le_refl n) hrun (VEnvAgreeBelow.refl n ρ) (by
        simp only [array64_nil]; exact hm)
    · simp at hlen
  | cons va vsArgs' ih =>
    intro vs F n e ρ mem hlen hfit hrun hp hnp hids hevs hm hk
    rcases vs with _ | ⟨v, vs'⟩
    · simp at hlen
    have hva : LArg.eval ρ i64 va = some v := hevs (va, v) List.mem_cons_self
    have hvaId : argIdsBelow va n := hids va List.mem_cons_self
    have hvsIds : ∀ a ∈ vsArgs', argIdsBelow a n := fun a ha => hids a (List.mem_cons_of_mem _ ha)
    have hvsEvs : ∀ pr ∈ vsArgs'.zip vs', LArg.eval ρ i64 pr.1 = some pr.2 :=
      fun pr hpr => hevs pr (List.mem_cons_of_mem _ hpr)
    have hfit' : 8 * vs'.length ≤ 2 ^ 64 := by
      simp only [List.length_cons, Nat.mul_succ] at hfit
      exact Nat.le_trans (Nat.le_add_right _ 8) hfit
    have hmulEq : 8 * (v :: vs').length = 8 + 8 * vs'.length := by
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    have hmCell : ∃ v0 : BitVec 64, (cell64 (p + BitVec.ofNat 64 off) v0 ⋆
        (region (p + BitVec.ofNat 64 (off + 8)) (8 * vs'.length) ⋆ F)) mem := by
      obtain ⟨v0, hv0⟩ := region_pop8_cell64 (hmulEq ▸ Nat.le_add_right 8 _) hfit hm
      rw [hmulEq, Nat.add_sub_cancel_left, ptr_add_nat_p p off 8] at hv0
      exact ⟨v0, hv0⟩
    obtain ⟨v0, hmCell⟩ := hmCell
    obtain ⟨hok, hst2⟩ := store_cell64 v hmCell
    unfold storeFields at hrun
    refine storeAt_wp hrun hva hvaId hp hnp hok ?_
    intro ek1 ρ1 nk1 hn1 hek1 hagr1
    have hids1 : ∀ a ∈ vsArgs', argIdsBelow a nk1 := fun a ha => argIdsBelow_mono hn1 (hvsIds a ha)
    have hevs1 : ∀ pr ∈ vsArgs'.zip vs', LArg.eval ρ1 i64 pr.1 = some pr.2 := fun pr hpr =>
      (hagr1.eval (hvsIds pr.1 (List.of_mem_zip hpr).1)).trans (hvsEvs pr hpr)
    have hm1 :
        (region (p + BitVec.ofNat 64 (off + 8)) (8 * vs'.length) ⋆
          (cell64 (p + BitVec.ofNat 64 off) v ⋆ F))
          (storeMem mem i64 (p + BitVec.ofNat 64 off) v) := by
      fperm hst2
    refine ih (off + 8) vs' (cell64 (p + BitVec.ofNat 64 off) v ⋆ F) nk1 ek1 ρ1 _
      (Nat.succ.inj hlen) hfit' hek1 ((hagr1.eval hnp).trans hp)
      (argIdsBelow_mono hn1 hnp) hids1 hevs1 hm1 ?_
    intro ek2 ρ2 nk2 m' hn2 hek2 hagr2 hmArr
    refine hk ek2 ρ2 nk2 m' (Nat.le_trans hn1 hn2) hek2 ((hagr2.mono hn1).trans hagr1) ?_
    rw [array64_cons, show (8 : BitVec 64) = 8#64 from rfl, ptr_add_nat_p p off 8]
    fperm hmArr

theorem lcnfObj_ctor_header_eq (ci : LcCtor) (vs : List (BitVec 64)) (scal : List UInt8)
    (_hcidx : ci.cidx ≤ 244) (hsz : ci.size < 256) (hmax : ci.byteSize < 65536) :
    BitVec.ofNat 64 ci.header =
      ({ addr := 0#64, rc := 1#32, csSz := ci.byteSize, other := ci.size, tag := ci.cidx,
          fields := vs, scalarData := scal } : LcnfObj).header := by
  have hshl : ∀ (x k : Nat), BitVec.ofNat 64 (x * 2 ^ k) = BitVec.ofNat 64 x <<< k := fun x k => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hcs : (BitVec.ofNat 64 ci.byteSize).toNat < 65536 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hmax (by decide))]; exact hmax
  have hsz' : (BitVec.ofNat 64 ci.size).toNat < 256 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hsz (by decide))]; exact hsz
  unfold LcCtor.header LcnfObj.header; dsimp only
  simp only [BitVec.ofNat_add, hshl]
  generalize BitVec.ofNat 64 ci.byteSize = bcs at hcs ⊢
  generalize BitVec.ofNat 64 ci.size = bsz at hsz' ⊢
  generalize BitVec.ofNat 64 ci.cidx = btag
  change (1#64 + (bcs <<< 32) + (bsz <<< 48) + (btag <<< 56)) =
    (1#64 ||| (bcs <<< 32) ||| (bsz <<< 48) ||| (btag <<< 56))
  rw [BitVec.add_eq_or_of_and_eq_zero 1#64 (bcs <<< 32) (by c0_bv_bit_grind)]
  rw [BitVec.add_eq_or_of_and_eq_zero _ (bsz <<< 48) (by c0_bv_bit_grind)]
  rw [BitVec.add_eq_or_of_and_eq_zero _ (btag <<< 56) (by c0_bv_bit_grind)]

theorem ctor_alloc_store_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg : LArg} {ci : LcCtor}
    {vsArgs : List LArg} {vs : List (BitVec 64)}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (allocObj rtArg ci.byteSize ci.header fun p =>
      storeFields p 8 vsArgs (k p)).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt)
    (hvsLen : vsArgs.length = vs.length) (hciSz : vs.length = ci.size)
    (hcidx : ci.cidx ≤ 244) (hsz : ci.size < 256)
    (hmin : rtMinObjBytes ≤ ci.byteSize) (hmax : ci.byteSize < 65536)
    (hcan : canAllocBytes σ.st ci.byteSize)
    (hvsIds : ∀ a ∈ vsArgs, argIdsBelow a n)
    (hvsEvs : ∀ pr ∈ vsArgs.zip vs, LArg.eval ρ i64 pr.1 = some pr.2)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hk : ∀ (p : BitVec 64) (st' : RtC0State) (scal : List UInt8) (rp : LArg) (ek : LExpr)
        (ρ' : Frontend.C0.VEnv) (nr : Nat) (m' : Mem 64),
      p ≠ 0#64 → p.toNat % 8 = 0 →
      (∀ o ∈ σ.objs, o.addr ≠ p) →
      st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → σ.st.rem - ci.byteSize ≤ st'.rem →
      scal.length = 8 * ci.usize + ci.ssize →
      n + 1 ≤ nr →
      let newObj : LcnfObj :=
        { addr := p, rc := 1#32, csSz := ci.byteSize, other := ci.size, tag := ci.cidx,
          fields := vs, scalarData := scal }
      let σ' : HState :=
        { st := st', objs := newObj :: σ.objs, scr := σ.scr, scrLimbs := σ.scrLimbs }
      HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      (k rp).run nr = .ok (ek, n') →
      argIdsBelow rp nr → VEnvAgreeBelow n ρ' ρ → LArg.eval ρ' i64 rp = some p →
      LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  have hmod : ci.byteSize % 8 = 0 := Nat.mul_mod_left _ 8
  refine allocObj_wp hΓ hrun hrt hmin hmax hmod hcan hinv hm ?_
  intro p st' rp ek1 ρ1 nr1 m1 hp0 hp8 hdisj hpm hremLe hremLo hnr1 hinv1 hm1 hek1 hrp1 hagr1 hrpEv1
  have hbound : 8 + 8 * vs.length + (8 * ci.usize + ci.ssize) ≤ ci.byteSize := by
    rw [hciSz, ← Nat.add_assoc (8 + 8 * ci.size)]; exact nat_le_ceil8 _
  have h8vsLe : 8 + 8 * vs.length ≤ ci.byteSize := Nat.le_trans (Nat.le_add_right _ _) hbound
  have h8vsFit : 8 * vs.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ 8) h8vsLe)
      (Nat.lt_trans hmax (by decide)))
  have hvsIds1 : ∀ a ∈ vsArgs, argIdsBelow a nr1 :=
    fun a ha => argIdsBelow_mono (Nat.le_trans (Nat.le_succ n) hnr1) (hvsIds a ha)
  have hvsEvs1 : ∀ pr ∈ vsArgs.zip vs, LArg.eval ρ1 i64 pr.1 = some pr.2 := fun pr hpr =>
    (hagr1.eval (hvsIds pr.1 (List.of_mem_zip hpr).1)).trans (hvsEvs pr hpr)
  let σMid : HState := { st := st', objs := σ.objs, scr := σ.scr, scrLimbs := σ.scrLimbs }
  have hsp1 : region (p + 8#64) (ci.byteSize - 8) =
      (region (p + 8#64) (8 * vs.length) ⋆
        region (p + BitVec.ofNat 64 (8 + 8 * vs.length)) (ci.byteSize - (8 + 8 * vs.length))) := by
    have hsum : 8 * vs.length + (ci.byteSize - (8 + 8 * vs.length)) = ci.byteSize - 8 := by
      rw [← Nat.sub_sub, Nat.add_sub_of_le (Nat.le_sub_of_add_le' h8vsLe)]
    rw [← ptr_add_nat_p p 8 (8 * vs.length)]
    exact (region_merge_eq hsum (Nat.le_trans (Nat.sub_le ci.byteSize 8)
      (Nat.le_of_lt (Nat.lt_trans hmax (by decide))))).symm
  have hm1' : (region (p + BitVec.ofNat 64 8) (8 * vs.length) ⋆
      (cell64 p (BitVec.ofNat 64 ci.header) ⋆
        region (p + BitVec.ofNat 64 (8 + 8 * vs.length)) (ci.byteSize - (8 + 8 * vs.length)) ⋆
        σMid.mem rt ⋆ R)) m1 := by
    dsimp only [σMid] at hm1 ⊢; rw [hsp1] at hm1; fperm hm1
  refine storeFields_wp 8 vsArgs vs _ nr1 _ ρ1 m1 hvsLen h8vsFit hek1 hrpEv1 hrp1
    hvsIds1 hvsEvs1 hm1' ?_
  intro ek2 ρ2 nr2 m2 hnr2 hek2 hagr2 hm2
  have hmScal : ∃ scal : List UInt8, scal.length = 8 * ci.usize + ci.ssize ∧
      (bytes (p + BitVec.ofNat 64 (8 + 8 * vs.length)) scal ⋆
        region (p + BitVec.ofNat 64 (8 + 8 * vs.length + (8 * ci.usize + ci.ssize)))
          (ci.byteSize - (8 + 8 * vs.length + (8 * ci.usize + ci.ssize))) ⋆
        cell64 p (BitVec.ofNat 64 ci.header) ⋆
        array64 (p + 8#64) vs ⋆ σMid.mem rt ⋆ R) m2 := by
    have hsp2 : region (p + BitVec.ofNat 64 (8 + 8 * vs.length))
        (ci.byteSize - (8 + 8 * vs.length)) =
        (region (p + BitVec.ofNat 64 (8 + 8 * vs.length)) (8 * ci.usize + ci.ssize) ⋆
          region (p + BitVec.ofNat 64 (8 + 8 * vs.length + (8 * ci.usize + ci.ssize)))
            (ci.byteSize - (8 + 8 * vs.length + (8 * ci.usize + ci.ssize)))) := by
      have hsum : (8 * ci.usize + ci.ssize) +
          (ci.byteSize - (8 + 8 * vs.length + (8 * ci.usize + ci.ssize))) =
          ci.byteSize - (8 + 8 * vs.length) := by
        rw [← Nat.sub_sub, Nat.add_sub_of_le (Nat.le_sub_of_add_le' hbound)]
      rw [← ptr_add_nat_p p (8 + 8 * vs.length) (8 * ci.usize + ci.ssize)]
      exact (region_merge_eq hsum (Nat.le_trans (Nat.sub_le ci.byteSize (8 + 8 * vs.length))
        (Nat.le_of_lt (Nat.lt_trans hmax (by decide))))).symm
    rw [hsp2] at hm2
    have hmR : (region (p + BitVec.ofNat 64 (8 + 8 * vs.length)) (8 * ci.usize + ci.ssize) ⋆
        (region (p + BitVec.ofNat 64 (8 + 8 * vs.length + (8 * ci.usize + ci.ssize)))
          (ci.byteSize - (8 + 8 * vs.length + (8 * ci.usize + ci.ssize))) ⋆
        cell64 p (BitVec.ofNat 64 ci.header) ⋆
        array64 (p + 8#64) vs ⋆ σMid.mem rt ⋆ R)) m2 := fperm% hm2
    obtain ⟨scal, hscal, hmB⟩ := region_sep_elim hmR
    exact ⟨scal, hscal, by rw [bytes.eq_1]; fperm hmB⟩
  obtain ⟨scal, hscal, hmBytes⟩ := hmScal
  let newObj : LcnfObj :=
    { addr := p, rc := 1#32, csSz := ci.byteSize, other := ci.size, tag := ci.cidx,
      fields := vs, scalarData := scal }
  let σ' : HState := { st := st', objs := newObj :: σ.objs, scr := σ.scr, scrLimbs := σ.scrLimbs }
  have hmObj : (σ'.mem rt ⋆ R) m2 := by
    have hhdr : newObj.header = BitVec.ofNat 64 ci.header :=
      (lcnfObj_ctor_header_eq ci vs scal hcidx hsz hmax).symm
    simp only [σ', HState.mem, lcnfHeap]
    simp only [σMid, HState.mem] at hmBytes
    rw [fc_lcnfObjMem_ctor newObj hcidx, hhdr]
    dsimp only [newObj]
    rw [hscal]
    fperm hmBytes
  exact hk p st' scal rp ek2 ρ2 nr2 m2 hp0 hp8 hdisj hpm hremLe hremLo hscal
    (Nat.le_trans hnr1 hnr2) hinv1 hmObj hek2 (argIdsBelow_mono hnr2 hrp1)
    ((hagr2.mono (Nat.le_trans (Nat.le_succ n) hnr1)).trans hagr1)
    ((hagr2.eval hrp1).trans hrpEv1)

theorem boxU64_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg xArg : LArg} {vx : BitVec 64}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (boxU64 rtArg xArg k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt)
    (hx : LArg.eval ρ i64 xArg = some vx) (hnx : argIdsBelow xArg n)
    (hcan : canAllocBytes σ.st 16)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hk : ∀ (p : BitVec 64) (st' : RtC0State) (rp : LArg) (ek : LExpr)
        (ρ' : Frontend.C0.VEnv) (nr : Nat) (m' : Mem 64),
      p ≠ 0#64 → p.toNat % 8 = 0 →
      (∀ o ∈ σ.objs, o.addr ≠ p) →
      st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem → σ.st.rem - 16 ≤ st'.rem →
      n + 1 ≤ nr →
      let newObj : LcnfObj :=
        { addr := p, rc := 1#32, csSz := 16, other := 0, tag := 0,
          scalarData := writeNatLE vx.toNat 8 }
      let σ' : HState :=
        { st := st', objs := newObj :: σ.objs, scr := σ.scr, scrLimbs := σ.scrLimbs }
      HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      (k rp).run nr = .ok (ek, n') →
      argIdsBelow rp nr → VEnvAgreeBelow n ρ' ρ → LArg.eval ρ' i64 rp = some p →
      LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  unfold boxU64 at hrun
  refine allocObj_wp hΓ hrun hrt (by unfold rtMinObjBytes; decide) (by decide) (by decide)
    hcan hinv hm ?_
  intro p st' rp ek1 ρ1 nr1 m1 hp0 hp8 hdisj hpm hremLe hremLo hnr1 hinv1 hm1 hek1 hrp1 hagr1 hrpEv1
  let σMid : HState := { st := st', objs := σ.objs, scr := σ.scr, scrLimbs := σ.scrLimbs }
  have hm8 : ∃ v0 : BitVec 64, (cell64 (p + 8#64) v0 ⋆
      (cell64 p (BitVec.ofNat 64 (1 + 16 * 2 ^ 32)) ⋆ σMid.mem rt ⋆ R)) m1 := by
    dsimp only [σMid] at hm1 ⊢
    have hm1' : (region (p + 8#64) 8 ⋆
        (cell64 p (BitVec.ofNat 64 (1 + 16 * 2 ^ 32)) ⋆ σMid.mem rt ⋆ R)) m1 := fperm% hm1
    exact sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h) hm1')
  obtain ⟨v0, hm8⟩ := hm8
  obtain ⟨hok, hst2⟩ := store_cell64 vx hm8
  have hnx1 : argIdsBelow xArg nr1 := argIdsBelow_mono (Nat.le_trans (Nat.le_succ n) hnr1) hnx
  have hx1 : LArg.eval ρ1 i64 xArg = some vx := (hagr1.eval hnx).trans hx
  refine storeAt_wp hek1 hx1 hnx1 hrpEv1 hrp1 hok ?_
  intro ek2 ρ2 nr2 hnr2 hek2 hagr2
  let newObj : LcnfObj :=
    { addr := p, rc := 1#32, csSz := 16, other := 0, tag := 0,
      scalarData := writeNatLE vx.toNat 8 }
  let σ' : HState := { st := st', objs := newObj :: σ.objs, scr := σ.scr, scrLimbs := σ.scrLimbs }
  have hhdr : BitVec.ofNat 64 (1 + 16 * 2 ^ 32) = newObj.header := by
    have hval : BitVec.ofNat 64 (1 + 16 * 2 ^ 32) =
        (BitVec.setWidth 64 (1#32) ||| (BitVec.ofNat 64 16 <<< 32) |||
          (BitVec.ofNat 64 0 <<< 48) ||| (BitVec.ofNat 64 0 <<< 56)) := by decide
    rw [hval]
    rfl
  have hlen : (writeNatLE vx.toNat 8).length = 8 := by
    rw [writeNatLE_eq_toBytes, Int.toBytes_length]
  have hmPost : (σ'.mem rt ⋆ R) (storeMem m1 i64 (p + BitVec.ofNat 64 8) vx) := by
    obtain ⟨t1, t2, t3, t4, t5⟩ := tag_le_244_ne_special (by decide : 0 ≤ 244)
    rw [show p + BitVec.ofNat 64 8 = p + 8#64 from rfl]
    simp only [σ', HState.mem, lcnfHeap, lcnfObjMem, newObj, t1, t2, t3, t4, t5, ↓reduceIte,
      ← hhdr, bytes_writeNatLE8_eq_cell64, List.length_nil, Nat.mul_zero, Nat.add_zero,
      array64_nil, hlen, show 16 - (8 + 8) = 0 from rfl, region_zero]
    simp only [σMid, HState.mem] at hst2
    fperm hst2
  exact hk p st' rp ek2 ρ2 nr2 _ hp0 hp8 hdisj hpm hremLe hremLo (Nat.le_trans hnr1 hnr2)
    hinv1 hmPost hek2 (argIdsBelow_mono hnr2 hrp1)
    ((hagr2.mono (Nat.le_trans (Nat.le_succ n) hnr1)).trans hagr1)
    ((hagr2.eval hrp1).trans hrpEv1)

/-! ## 3. `extra_args` Spilling & Full `callFn` Simulation (`> regArgs`) -/

private theorem toBytes_take_le' : ∀ {b m : Nat} (v : Int),
    b ≤ m → (Int.toBytes m v).take b = Int.toBytes b v
  | 0, _, _, _ => by simp [Int.toBytes]
  | b + 1, m + 1, v, h => by
    simp only [Int.toBytes, List.take_succ_cons]
    congr 1
    exact toBytes_take_le' (v / 256) (Nat.le_of_succ_le_succ h)

private theorem toBytes_ofInt_eq' (b : Nat) (x : Int) :
    Int.toBytes b (BitVec.ofInt (8 * b) x).toInt = Int.toBytes b x := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := x)]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ (8 * b) := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt (8 * b) x).toNat : Int) = x % (2 ^ (8 * b) : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt (8 * b) x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ (8 * b) = ((2 ^ (8 * b) : Nat) : Int) by push_cast; rfl]
    rw [Int.sub_emod_right, Int.emod_emod]

private theorem ofBytes_take_mod' : ∀ (k : Nat) (bs : List UInt8),
    Int.ofBytes bs % (2 : Int) ^ (8 * k) = Int.ofBytes (bs.take k) % (2 : Int) ^ (8 * k)
  | 0, _ => by simp
  | k + 1, [] => by simp
  | k + 1, b :: bs => by
    simp only [List.take_succ_cons, Int.ofBytes_cons]
    have hpow : (2 : Int) ^ (8 * (k + 1)) = (2 : Int) ^ (8 * k) * 256 := by
      rw [Nat.mul_succ, Int.pow_add]; rfl
    rw [hpow, Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd : (2 : Int) ^ (8 * k) ∣ Int.ofBytes bs - Int.ofBytes (bs.take k) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (ofBytes_take_mod' k bs))
    obtain ⟨q, hq⟩ := hdvd
    have hsub : Int.ofBytes bs * 256 + ↑b.toNat - (Int.ofBytes (bs.take k) * 256 + ↑b.toNat) =
        ((2 : Int) ^ (8 * k) * 256) * q := by
      calc Int.ofBytes bs * 256 + ↑b.toNat - (Int.ofBytes (bs.take k) * 256 + ↑b.toNat)
          = (Int.ofBytes bs - Int.ofBytes (bs.take k)) * 256 := by
              rw [Int.sub_mul, Int.add_sub_add_right]
        _ = ((2 : Int) ^ (8 * k) * q) * 256 := by rw [hq]
        _ = ((2 : Int) ^ (8 * k) * 256) * q := Int.mul_right_comm _ q 256
    rw [hsub]
    exact Int.mul_emod_right _ _

/-- Store an `8/16/32/64`-bit value into a 64-bit `cell64`, yielding a new 64-bit word whose low
`w` bits equal `v`. -/
theorem store_bits_of_cell64 {w : Nat} {a v0 : BitVec 64} (v : BitVec w)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (h : (cell64 a v0 ⋆ R) m) :
    ∃ v' : BitVec 64, v'.setWidth w = v ∧
      storeOk m (.bits w) a ∧ (cell64 a v' ⋆ R) (storeMem m (.bits w) a v) := by
  have hb8 : (Ty.bits w).bytes ≤ 8 := by rcases hw with rfl | rfl | rfl | rfl <;> decide
  have hw_eq : w = 8 * (Ty.bits w).bytes := by rcases hw with rfl | rfl | rfl | rfl <;> rfl
  let b := (Ty.bits w).bytes
  let bs0 := Int.toBytes 8 v0.toInt
  have hsplit : bs0 = Int.toBytes b v0.toInt ++ bs0.drop b := by
    rw [← toBytes_take_le' v0.toInt hb8, List.take_append_drop]
  have hlen0 : (Int.toBytes b v0.toInt).length + (bs0.drop b).length ≤ 2 ^ 64 := by
    rw [Int.toBytes_length, List.length_drop, Int.toBytes_length, Nat.add_sub_of_le hb8]; decide
  have heq0 : cell64 a v0 =
      (Eq ((Int.toBytes b v0.toInt).At a) ⋆
        Eq ((bs0.drop b).At (a + BitVec.ofNat 64 b))) := by
    change Eq (bs0.At a) = _
    conv => lhs; rw [hsplit]
    have ha := Mem.At_append_sep (Int.toBytes b v0.toInt) (bs0.drop b) a hlen0
    simpa [Int.toBytes_length] using ha
  have hm' : (Eq ((Int.toBytes b v0.toInt).At a) ⋆
      (Eq ((bs0.drop b).At (a + BitVec.ofNat 64 b)) ⋆ R)) m := by
    rw [heq0] at h; fperm h
  obtain ⟨hok, hst⟩ :=
    store_toBytes_bits (n := w) v hw_eq (Nat.le_trans hb8 (by decide)) hm'
  let bs' := Int.toBytes b (v.toNat : Int) ++ bs0.drop b
  have hbs'_len : bs'.length = 8 := by
    rw [List.length_append, Int.toBytes_length, List.length_drop, Int.toBytes_length,
      Nat.add_sub_of_le hb8]
  let v' : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes bs')
  have hv'_bytes : Int.toBytes 8 v'.toInt = bs' := by
    dsimp only [v']
    rw [toBytes_ofInt_eq' 8, ← hbs'_len, Int.toBytes_ofBytes_all]
  have hlen' : (Int.toBytes b (v.toNat : Int)).length + (bs0.drop b).length ≤ 2 ^ 64 := by
    rw [← List.length_append, hbs'_len]; decide
  have heq' : cell64 a v' =
      (Eq ((Int.toBytes b (v.toNat : Int)).At a) ⋆
        Eq ((bs0.drop b).At (a + BitVec.ofNat 64 b))) := by
    change Eq ((Int.toBytes 8 v'.toInt).At a) = _
    rw [hv'_bytes]
    have ha := Mem.At_append_sep (Int.toBytes b (v.toNat : Int)) (bs0.drop b) a hlen'
    simpa [Int.toBytes_length] using ha
  have hsw : v'.setWidth w = v := by
    apply BitVec.eq_of_toNat_eq
    have hw64 : w ≤ 64 := by rcases hw with rfl | rfl | rfl | rfl <;> decide
    have hdvd : (2 ^ w : Int) ∣ (2 ^ 64 : Int) := by
      refine ⟨(2 ^ (64 - w) : Int), ?_⟩
      rw [← Int.pow_add, Nat.add_sub_cancel' hw64]
    have hnn : 0 ≤ Int.ofBytes bs' % (2 : Int) ^ 64 :=
      Int.emod_nonneg _ (Int.ne_of_gt (Int.pow_pos (by decide)))
    have hnn' : 0 ≤ (v.toNat : Int) % (2 : Int) ^ w :=
      Int.emod_nonneg _ (Int.ne_of_gt (Int.pow_pos (by decide)))
    have htake : bs'.take b = Int.toBytes b (v.toNat : Int) := by
      simp [bs', List.take_left', Int.toBytes_length]
    have hmod_take : Int.ofBytes (bs'.take b) % (2 : Int) ^ w = (v.toNat : Int) := by
      rw [htake, ofBytes_toBytes, ← hw_eq, Int.emod_emod]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast v.isLt)
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    apply Int.ofNat.inj
    show (((Int.ofBytes bs' % ↑(2 ^ 64)).toNat % 2 ^ w : Nat) : Int) = (v.toNat : Int)
    rw [Int.natCast_emod, Int.natCast_pow, Int.cast_ofNat_Int, Int.toNat_of_nonneg hnn,
      Int.emod_emod_of_dvd _ hdvd, show (2 : Int) ^ w = (2 : Int) ^ (8 * b) by rw [hw_eq],
      ofBytes_take_mod', show (2 : Int) ^ (8 * b) = (2 : Int) ^ w by rw [← hw_eq],
      hmod_take]
  refine ⟨v', hsw, hok, ?_⟩
  rw [heq']
  fperm hst

private theorem lcTy_toTTy_width_cases (t : LcTy) :
    ∃ w, t.toTTy = .bits w ∧ (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) := by
  refine ⟨t.width, rfl, ?_⟩
  cases t <;> simp [LcTy.width]

private theorem spill_cell64_state {rt : BitVec 64} {σ : HState} {R : Mem 64 → Prop} {mem : Mem 64}
    {i w : Nat} (hi : i < rtExtraSlots) (v : BitVec w)
    (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (hm : (σ.mem rt ⋆ R) mem) :
    ∃ (v' : BitVec 64) (extraArgs' : List (BitVec 64)) (hlen : extraArgs'.length = rtExtraSlots),
      v'.setWidth w = v ∧
      storeOk mem (.bits w) (rt + BitVec.ofNat 64 (rtExtraOff + 8 * i)) ∧
      let σ' : HState :=
        { σ with st := { σ.st with extraArgs := extraArgs', extraLen := hlen } }
      (∀ j (hj : j < rtExtraSlots), j ≠ i →
        extraArgs'[j]'(hlen ▸ hj) = σ.st.extraArgs[j]'(by rw [σ.st.extraLen]; exact hj)) ∧
      extraArgs'[i]'(hlen ▸ hi) = v' ∧
      (σ'.mem rt ⋆ R) (storeMem mem (.bits w) (rt + BitVec.ofNat 64 (rtExtraOff + 8 * i)) v) := by
  have hiLen : i < σ.st.extraArgs.length := by rw [σ.st.extraLen]; exact hi
  let restFrame : Mem 64 → Prop :=
    (array64 (rt + BitVec.ofNat 64 rtGlobalsOff) σ.st.globals ⋆
      array64 (rt + 33024#64) σ.st.freeList ⋆
      LcnfC0Rt.At rt σ.st.hdr ⋆
      array64 σ.st.hdr.s_work σ.st.workBuf ⋆
      smallPoolsAt σ.st.freeList σ.st.smallPools rtNumClasses ⋆
      largeFreeList σ.st.hdr.s_large_free σ.st.largeNodes ⋆
      region σ.st.hdr.s_cur σ.st.rem) ⋆
    cell64 (rt + 33672#64) σ.scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
    array64 σ.scr σ.scrLimbs ⋆
    lcnfHeap σ.objs ⋆ R
  have hm1 : (array64 rt σ.st.extraArgs ⋆ restFrame) mem := by
    unfold HState.mem bigNumRtInv rtC0Inv at hm
    dsimp only [restFrame]; fperm hm
  rw [array64_focus rt σ.st.extraArgs hiLen, sep_assoc] at hm1
  have hmOff : (cell64 (rt + BitVec.ofNat 64 (rtExtraOff + 8 * i)) σ.st.extraArgs[i] ⋆
      (array64 rt (σ.st.extraArgs.take i) ⋆
        array64 (rt + BitVec.ofNat 64 (8 * i) + 8) (σ.st.extraArgs.drop (i + 1)) ⋆
        restFrame)) mem := by
    simpa [rtExtraOff] using hm1
  obtain ⟨v', hsw, hok, hmSt⟩ := store_bits_of_cell64 v hw hmOff
  let extraArgs' := σ.st.extraArgs.set i v'
  have hlen' : extraArgs'.length = rtExtraSlots := by
    simp [extraArgs', σ.st.extraLen]
  refine ⟨v', extraArgs', hlen', hsw, hok, ?_, ?_, ?_⟩
  · intro j hj hne
    dsimp only [extraArgs']
    exact List.getElem_set_ne hne.symm (by rw [List.length_set, σ.st.extraLen]; exact hj)
  · dsimp only [extraArgs']
    exact List.getElem_set_self (by rw [List.length_set]; exact hiLen)
  · let σ' : HState :=
      { σ with st := { σ.st with extraArgs := extraArgs', extraLen := hlen' } }
    have hmArr : (array64 rt extraArgs' ⋆ restFrame)
        (storeMem mem (.bits w) (rt + BitVec.ofNat 64 (rtExtraOff + 8 * i)) v) := by
      rw [show extraArgs' = σ.st.extraArgs.set i v' from rfl,
        array64_set rt σ.st.extraArgs hiLen v', sep_assoc]
      simpa [rtExtraOff] using hmSt
    have hmFin : (σ'.mem rt ⋆ R)
        (storeMem mem (.bits w) (rt + BitVec.ofNat 64 (rtExtraOff + 8 * i)) v) := by
      unfold HState.mem bigNumRtInv rtC0Inv
      dsimp only [σ', restFrame]; fperm hmArr
    exact hmFin

/-- `spillExtras` WP bridge: stores every bitvector argument in `extras` into `rt->extra_args[i..]`
and yields the updated `HState` matching `spilledWords (extraArgs'.drop i) (extras.map Prod.snd)`.
-/
theorem spillExtras_wp {Γ : Env} {rs_ret : List Ty} {QT : Post rs_ret} {XT : XPost}
    {rtArg : LArg} {rt : BitVec 64} {R : Mem 64 → Prop} :
    ∀ (i : Nat) (extras : List (LArg × Ty)) (k : LM LExpr) (n n' : Nat) (e : LExpr)
      (ρ : Frontend.C0.VEnv) (J : JEnv) (σ : HState) (mem : Mem 64)
      (xs : Tup Val (extras.map Prod.snd)),
      (spillExtras rtArg i extras k).run n = .ok (e, n') →
      argIdsBelow rtArg n →
      LArg.eval ρ i64 rtArg = some rt →
      (∀ p ∈ extras, argIdsBelow p.1 n) →
      (∀ p ∈ extras, ∃ w, p.2 = .bits w ∧ (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)) →
      (hlen : i + extras.length ≤ rtExtraSlots) →
      evalArgs ρ (extras.map Prod.snd) (extras.map Prod.fst) = some xs →
      HInv rt σ → (σ.mem rt ⋆ R) mem →
      (∀ (extraArgs' : List (BitVec 64)) (hlen' : extraArgs'.length = rtExtraSlots)
        (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nk : Nat) (m' : Mem 64),
        n ≤ nk → k.run nk = .ok (ek, n') →
        VEnvAgreeBelow n ρ' ρ →
        (∀ j (hj : j < i),
          extraArgs'[j]'(by
            exact hlen'.symm ▸ Nat.lt_of_lt_of_le hj (Nat.le_trans (Nat.le_add_right _ _) hlen)) =
            σ.st.extraArgs[j]'(by
              exact σ.st.extraLen.symm ▸ Nat.lt_of_lt_of_le hj
                (Nat.le_trans (Nat.le_add_right _ _) hlen))) →
        spilledWords (extraArgs'.drop i) (extras.map Prod.snd) = wordsOfTup xs →
        HInv rt { σ with st := { σ.st with extraArgs := extraArgs', extraLen := hlen' } } →
        (({ σ with st := { σ.st with extraArgs := extraArgs', extraLen := hlen' } } : HState).mem
          rt ⋆ R) m' →
        LExpr.wp Γ QT XT ek ρ' J m') →
      LExpr.wp Γ QT XT e ρ J mem
  | i, [], k, n, n', e, ρ, J, σ, mem, (), hrun, _, _, _, _, _, _, hinv, hm, hk =>
    hk σ.st.extraArgs σ.st.extraLen e ρ n mem (Nat.le_refl n) hrun
      (VEnvAgreeBelow.refl n ρ) (fun _ _ => rfl) (by simp [spilledWords, wordsOfTup]) hinv hm
  | i, (a, t) :: rest, k, n, n', e, ρ, J, σ, mem, (v, xs), hrun,
      hrtId, hrtEv, hids, hws, hlen, hev, hinv, hm, hk => by
    obtain ⟨w, htEq, hw⟩ := hws (a, t) List.mem_cons_self
    subst htEq
    obtain ⟨haEv, hrestEv⟩ :=
      evalArgs_cons_eq_some (t := Ty.bits w) (ts := rest.map Prod.snd) hev
    have haId : argIdsBelow a n := hids (a, Ty.bits w) List.mem_cons_self
    have hlen' : i + 1 + rest.length ≤ rtExtraSlots := by
      rw [List.length_cons] at hlen; rwa [Nat.add_right_comm]
    have hi : i < rtExtraSlots := Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
      (Nat.le_trans (Nat.le_add_right _ _) hlen')
    obtain ⟨v', extraArgs1, hlen1, hsw, hok, hother1, hself1, hm1⟩ :=
      spill_cell64_state (R := R) hi v hw hm
    let σ1 : HState := { σ with st := { σ.st with extraArgs := extraArgs1, extraLen := hlen1 } }
    have hinv1 : HInv rt σ1 := hinv.withExtraArgs extraArgs1 hlen1
    dsimp only [spillExtras] at hrun
    rw [extraSlotOff_of_lt hi] at hrun
    refine storeAt_wp hrun haEv haId hrtEv hrtId hok ?_
    intro ek1 ρ1 n1 hn1 hrun1 hagr1
    have hrtId1 : argIdsBelow rtArg n1 := argIdsBelow_mono hn1 hrtId
    have hrtEv1 : LArg.eval ρ1 i64 rtArg = some rt := (hagr1.eval hrtId).trans hrtEv
    have hids1 : ∀ p ∈ rest, argIdsBelow p.1 n1 := fun p hp =>
      argIdsBelow_mono hn1 (hids p (List.mem_cons_of_mem _ hp))
    have hws1 : ∀ p ∈ rest, ∃ w, p.2 = .bits w ∧ (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) :=
      fun p hp => hws p (List.mem_cons_of_mem _ hp)
    have hrestEv1 : evalArgs ρ1 (rest.map Prod.snd) (rest.map Prod.fst) = some xs := by
      rw [hagr1.evalArgs (fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact hids p (List.mem_cons_of_mem _ hp))]
      exact hrestEv
    refine spillExtras_wp (i + 1) rest k n1 n' ek1 ρ1 J σ1 _ xs hrun1
      hrtId1 hrtEv1 hids1 hws1 hlen' hrestEv1 hinv1 hm1 ?_
    intro extraArgs2 hlen2 ek2 ρ2 nk m2 hnk hrun2 hagr2 hlt2 hsp2 hinv2 hm2
    have hagr0 : VEnvAgreeBelow n ρ2 ρ := (hagr2.mono hn1).trans hagr1
    have hlt0 : ∀ j (hj : j < i),
        extraArgs2[j]'(hlen2.symm ▸ Nat.lt_trans hj hi) =
          σ.st.extraArgs[j]'(σ.st.extraLen.symm ▸ Nat.lt_trans hj hi) := by
      intro j hj
      have hj1 := hlt2 j (Nat.lt_succ_of_lt hj)
      have hjne := hother1 j (Nat.lt_trans hj hi) (Nat.ne_of_lt hj)
      exact hj1.trans hjne
    have hi2 : extraArgs2[i]'(hlen2.symm ▸ hi) = v' :=
      (hlt2 i (Nat.lt_succ_self i)).trans hself1
    have hdrop2 : extraArgs2.drop i =
        (extraArgs2[i]'(hlen2.symm ▸ hi)) :: extraArgs2.drop (i + 1) :=
      List.drop_eq_getElem_cons (hlen2.symm ▸ hi)
    have hspFin : spilledWords (extraArgs2.drop i) ((Ty.bits w) :: rest.map Prod.snd) =
        wordsOfTup (ts := Ty.bits w :: rest.map Prod.snd) (v, xs) := by
      rw [hdrop2, hi2]
      change ⟨.bits w, v'.setWidth w⟩ :: spilledWords (extraArgs2.drop (i + 1))
          (rest.map Prod.snd) =
        ⟨.bits w, v⟩ :: wordsOfTup xs
      rw [hsw, hsp2]
    exact hk extraArgs2 hlen2 ek2 ρ2 nk m2 (Nat.le_trans hn1 hnk) hrun2 hagr0 hlt0 hspFin hinv2 hm2

private theorem evalArgs_append_rev {ρ : Frontend.C0.VEnv} :
    ∀ {ts₁ ts₂ : List Ty} {as₁ as₂ : List LArg} {xs : Tup Val (ts₁ ++ ts₂)},
      evalArgs ρ (ts₁ ++ ts₂) (as₁ ++ as₂) = some xs →
      as₁.length = ts₁.length →
      ∃ (xs₁ : Tup Val ts₁) (xs₂ : Tup Val ts₂),
        evalArgs ρ ts₁ as₁ = some xs₁ ∧
        evalArgs ρ ts₂ as₂ = some xs₂ ∧
        wordsOfTup xs = wordsOfTup xs₁ ++ wordsOfTup xs₂
  | [], _, [], _, xs₂, h, _ => ⟨(), xs₂, rfl, h, rfl⟩
  | [], _, _ :: _, _, _, _, hl => by simp at hl
  | _ :: _, _, [], _, _, _, hl => by simp at hl
  | t :: ts₁, ts₂, a :: as₁, as₂, (x, xs), h, hl => by
    obtain ⟨ha, has⟩ := evalArgs_cons_eq_some h
    obtain ⟨xs₁, xs₂, h1, h2, hws⟩ := evalArgs_append_rev has (Nat.succ.inj hl)
    exact ⟨(x, xs₁), xs₂, evalArgs_cons ha h1, h2, by
      change ⟨t, x⟩ :: wordsOfTup xs = ⟨t, x⟩ :: (wordsOfTup xs₁ ++ wordsOfTup xs₂)
      rw [hws]⟩

private theorem map_snd_take_drop_eq {α : Type} (l : List (LArg × α)) (k : Nat) :
    (l.take k).map Prod.snd ++ (l.drop k).map Prod.snd = l.map Prod.snd ∧
    (l.take k).map Prod.fst ++ (l.drop k).map Prod.fst = l.map Prod.fst := by
  rw [← List.map_append, ← List.map_append, List.take_append_drop]
  exact ⟨rfl, rfl⟩

private theorem evalArgs_congr_eq {ρ : Frontend.C0.VEnv} {ts₁ ts₂ : List Ty} {as₁ as₂ : List LArg}
    (ht : ts₁ = ts₂) (ha : as₁ = as₂) {xs : Tup Val ts₁}
    (hev : evalArgs ρ ts₁ as₁ = some xs) :
    evalArgs ρ ts₂ as₂ = some (ht ▸ xs) := by
  subst ht; subst ha; exact hev

/-- Full `callFn` WP combinator supporting both register-only (`≤ 5`) and spilled (`6..37`) calls.
-/
theorem callFn_wp {Γ : Env} {rs_ret : List Ty} {QT : Post rs_ret} {XT : XPost}
    {rtArg : LArg} {sym : Sym} {args : List (LArg × Ty)} {ret : Ty} {k : LArg → LM LExpr}
    {n n' : Nat} {e : LExpr} {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64}
    {rtVal : BitVec 64} {σ : HState} {R : Mem 64 → Prop} {xs : Tup Val (args.map Prod.snd)}
    (hlen : args.length ≤ regArgs + rtExtraSlots)
    (hrun : (callFn rtArg sym args ret k).run n = .ok (e, n'))
    (hrtId : argIdsBelow rtArg n)
    (hrt : LArg.eval ρ i64 rtArg = some rtVal)
    (hids : ∀ p ∈ args, argIdsBelow p.1 n)
    (hws : ∀ p ∈ args, ∃ w, p.2 = .bits w ∧ (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64))
    (hev : evalArgs ρ (args.map Prod.snd) (args.map Prod.fst) = some xs)
    (hinv : HInv rtVal σ) (hm : (σ.mem rtVal ⋆ R) mem)
    (hcall : ∀ (extraArgs' : List (BitVec 64)) (hlen' : extraArgs'.length = rtExtraSlots)
        (regXs : Tup Val ((args.take regArgs).map Prod.snd)) (m_call : Mem 64),
      HInv rtVal { σ with st := { σ.st with extraArgs := extraArgs', extraLen := hlen' } } →
      (({ σ with st := { σ.st with extraArgs := extraArgs', extraLen := hlen' } } : HState).mem
        rtVal ⋆ R) m_call →
      wordsOfTup xs =
        wordsOfTup regXs ++ spilledWords extraArgs' ((args.drop regArgs).map Prod.snd) →
      ∃ (P : Post [ret]) (E : XPost),
        Γ sym (i64 :: (args.take regArgs).map Prod.snd) [ret] (rtVal, regXs) m_call P E ∧
        (∀ g cs ys m', E g cs ys m' → XT g cs ys m') ∧
        (∀ (r : LArg) (ek : LExpr) (nr : Nat) (ρ' : Frontend.C0.VEnv) (rv : Val ret)
            (m' : Mem 64),
          n + 1 ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr →
          P (rv, ()) m' → VEnvAgreeBelow n ρ' ρ → LArg.eval ρ' ret r = some rv →
          LExpr.wp Γ QT XT ek ρ' J m')) :
    LExpr.wp Γ QT XT e ρ J mem := by
  unfold callFn at hrun
  have hnot : ¬ (args.length > regArgs + rtMaxExtraSlots) :=
    Nat.not_lt.mpr (Nat.le_trans hlen (Nat.add_le_add_left (Nat.le_add_right _ _) _))
  rw [ite_eq_right hnot] at hrun
  obtain ⟨h1, h2⟩ := map_snd_take_drop_eq args regArgs
  have hev' := evalArgs_congr_eq h1.symm h2.symm hev
  obtain ⟨regXs, spXs, hregEv, hspEv, hwsEq⟩ :=
    evalArgs_append_rev hev' (by simp only [List.length_map])
  have hdropIds : ∀ p ∈ args.drop regArgs, argIdsBelow p.1 n :=
    fun p hp => hids p (List.mem_of_mem_drop hp)
  have hdropWs :
      ∀ p ∈ args.drop regArgs, ∃ w, p.2 = .bits w ∧ (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) :=
    fun p hp => hws p (List.mem_of_mem_drop hp)
  have hdropLen : 0 + (args.drop regArgs).length ≤ rtExtraSlots := by
    rw [Nat.zero_add, List.length_drop]
    exact Nat.sub_le_of_le_add (Nat.add_comm regArgs rtExtraSlots ▸ hlen)
  refine spillExtras_wp 0 (args.drop regArgs)
    (call1 sym (i64 :: (args.take regArgs).map Prod.snd) ret
      (rtArg :: (args.take regArgs).map Prod.fst) k)
    n n' e ρ J σ mem spXs hrun hrtId hrt hdropIds hdropWs hdropLen hspEv hinv hm ?_
  intro extraArgs' hlen' ek ρ1 nk m_call hnk hek hagr1 _ hspWords hinv1 hm1
  have hwsFin : wordsOfTup xs =
      wordsOfTup regXs ++ spilledWords extraArgs' ((args.drop regArgs).map Prod.snd) := by
    rw [← wordsOfTup_cast h1.symm xs, hwsEq]
    simpa only [List.drop_zero] using congrArg (wordsOfTup regXs ++ ·) hspWords.symm
  obtain ⟨P, E, hΓcall, hE, hkCall⟩ := hcall extraArgs' hlen' regXs m_call hinv1 hm1 hwsFin
  have hrt1 : LArg.eval ρ1 i64 rtArg = some rtVal := (hagr1.eval hrtId).trans hrt
  have hregEv1 :
      evalArgs ρ1 ((args.take regArgs).map Prod.snd) ((args.take regArgs).map Prod.fst) =
        some regXs := by
    rw [hagr1.evalArgs (fun a ha => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact hids p (List.mem_of_mem_take hp))]
    exact hregEv
  refine call1_wp hek (evalArgs_cons hrt1 hregEv1) hΓcall hE ?_
  intro r ek2 hek2 hrId rv m2 hP hagr2 hrEv
  exact hkCall r ek2 (nk + 1) (ρ1.set nk ret rv) rv m2 (Nat.succ_le_succ hnk) hek2 hrId hP
    ((hagr2.mono hnk).trans hagr1) hrEv

/-! ## 4. Once-Cell Big `Nat` Literal (`readBigNatLit`) Simulation (`≥ 2^63`) -/

private theorem natToLimbs_pos_ne_nil {n : Nat} (hn : 0 < n) : natToLimbs n ≠ [] := by
  rw [natToLimbs.eq_1]
  have h0 : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
  simp [h0]

private theorem limbsVal_map_natToLimbs (n : Nat) :
    limbsVal ((natToLimbs n).map (BitVec.ofNat 64)) = n := by
  by_cases hn : n = 0
  · subst hn; simp [natToLimbs.eq_1]
  · have hbeq : (n == 0) = false := beq_false_of_ne hn
    rw [natToLimbs.eq_1, dite_eq_right (by simp [hbeq]), List.map_cons, limbsVal_cons]
    have hlt : n % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, limbsVal_map_natToLimbs (n / 2 ^ 64),
      Nat.add_comm]
    exact Nat.div_add_mod n (2 ^ 64)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)

private theorem getLast!_cons_of_ne_nil {α : Type} [Inhabited α] (x : α) :
    ∀ {xs : List α}, xs ≠ [] → (x :: xs).getLast! = xs.getLast!
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

private theorem natToLimbs_getLast_ne_zero (n : Nat) (hn : 0 < n) :
    ((natToLimbs n).map (BitVec.ofNat 64)).getLast! ≠ 0#64 := by
  have hbeq : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
  rw [natToLimbs.eq_1, dite_eq_right (by simp [hbeq]), List.map_cons]
  by_cases hdiv : n / 2 ^ 64 = 0
  · have hlt : n < 2 ^ 64 := (Nat.div_eq_zero_iff_lt (by decide)).mp hdiv
    have he : natToLimbs (n / 2 ^ 64) = [] := by rw [hdiv, natToLimbs.eq_1]; simp
    simp only [he, List.map_nil, List.getLast!]
    intro heq
    have h0 := congrArg BitVec.toNat heq
    change (BitVec.ofNat 64 (n % 2 ^ 64)).toNat = 0 at h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt n (by decide)), Nat.mod_eq_of_lt hlt] at h0
    exact Nat.ne_of_gt hn h0
  · have hne : (natToLimbs (n / 2 ^ 64)).map (BitVec.ofNat 64) ≠ [] := by
      simpa using natToLimbs_pos_ne_nil (Nat.pos_of_ne_zero hdiv)
    rw [getLast!_cons_of_ne_nil _ hne]
    exact natToLimbs_getLast_ne_zero (n / 2 ^ 64) (Nat.pos_of_ne_zero hdiv)
termination_by n
decreasing_by
  exact Nat.div_lt_self hn (by decide)

private theorem imm64_args_eval (ρ : Frontend.C0.VEnv) (n : Nat) (vs : List Nat) :
    (∀ a ∈ vs.map imm64, argIdsBelow a n) ∧
    (∀ pr ∈ (vs.map imm64).zip (vs.map (BitVec.ofNat 64)), LArg.eval ρ i64 pr.1 = some pr.2) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · trivial
      · exact ih.1 a ha'
    · intro pr hpr
      rcases List.mem_cons.mp hpr with rfl | hpr'
      · exact LArg.eval_imm_self ρ i64 (BitVec.ofNat 64 v)
      · exact ih.2 pr hpr'

private theorem lcnfObj_mpz_wf {p : BitVec 64} {rc : BitVec 32} {limbs : List (BitVec 64)}
    (hp0 : p ≠ 0#64) (hp8 : p.toNat % 8 = 0) (hrc : 0 ≤ rc.toInt)
    (_hlen1 : 1 ≤ limbs.length) (hlenMax : limbs.length ≤ mpzMaxLimbs) :
    LcnfObj.Wf
      { addr := p, rc := rc,
        csSz := if 16 + 8 * limbs.length < 65536 then 16 + 8 * limbs.length else 0,
        other := 0, tag := mpzTag, cap := limbs.length, arrSize := limbs.length,
        limbs := limbs } := by
  let bytes := 16 + 8 * limbs.length
  let obj : LcnfObj :=
    { addr := p, rc := rc, csSz := if bytes < 65536 then bytes else 0, other := 0,
      tag := mpzTag, cap := limbs.length, arrSize := limbs.length, limbs := limbs }
  have htb : obj.totalBytes = bytes := by
    simp [obj, LcnfObj.totalBytes, mpzTag, arrayTag, sarrayTag, stringTag, bytes]
  have hmax : mpzMaxLimbs = 33554429 := rfl
  have hmin : rtMinObjBytes ≤ obj.totalBytes := by
    rw [htb]; exact Nat.le_add_right 16 _
  have hhi : obj.totalBytes < rtMaxObjBytes := by
    rw [htb]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hlenMax) 16) (by decide)
  have hmod : obj.totalBytes % 8 = 0 := by
    rw [htb]; dsimp only [bytes]; rw [Nat.add_mul_mod_self_left]
  refine ⟨hp0, hp8, hrc, by dsimp [obj]; split; assumption; decide, by dsimp [obj]; decide,
    by simp [mpzTag], hmin, hhi, hmod, ?_⟩
  change if mpzTag = closureTag then _ else if mpzTag = arrayTag then _ else
    if mpzTag = sarrayTag then _ else if mpzTag = stringTag then _ else
    if mpzTag = mpzTag then _ else _
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl]
  exact ⟨rfl, hlenMax, Nat.lt_of_le_of_lt hlenMax (by decide)⟩

private theorem lcnfHeapClosed_mpz_cons {newObj : LcnfObj} {objs : List LcnfObj}
    (htag : newObj.tag = mpzTag) (hc : lcnfHeapClosed objs) :
    lcnfHeapClosed (newObj :: objs) := by
  intro o ho f hf hf8
  rcases List.mem_cons.mp ho with rfl | ho'
  · have hcf : LcnfObj.childFields o = [] := by
      unfold LcnfObj.childFields
      rw [htag]
      rw [ite_eq_right (by decide)]
    rw [hcf] at hf; cases hf
  · obtain ⟨o', ho'm, ha⟩ := hc o ho' f hf hf8
    exact ⟨o', List.mem_cons_of_mem _ ho'm, ha⟩

private theorem not_nonPersistReach_mpz_cons {p : BitVec 64} {newObj : LcnfObj}
    {objs : List LcnfObj} (ha : newObj.addr = p) (htag : newObj.tag = mpzTag)
    (hdisj : ∀ o ∈ objs, o.addr ≠ p) :
    ∀ u, NonPersistReach (newObj :: objs) p u → u = p := by
  intro u hu
  induction hu with
  | refl _ => rfl
  | step hpr ho _ _ ih =>
    subst ih
    rcases ho with ⟨o, hom, hoa, hcf⟩
    rcases List.mem_cons.mp hom with rfl | ho'
    · have hnil : LcnfObj.childFields o = [] := by
        unfold LcnfObj.childFields
        rw [htag]
        rw [ite_eq_right (by decide)]
      rw [hnil] at hcf; cases hcf
    · exact absurd hoa (hdisj o ho')

private theorem markPersistRel_zip_eq {p : BitVec 64} (sub : List LcnfObj)
    (hhead : ∀ o ∈ sub, o.addr = p → LcnfObj.childFields o = []) :
    ∀ (objs rest : List LcnfObj),
      (∀ o ∈ objs, o.addr ≠ p) →
      objs.length = rest.length →
      (∀ pair ∈ objs.zip rest,
        pair.2.Wf ∧ pair.2.addr = pair.1.addr ∧ pair.2.csSz = pair.1.csSz ∧
        pair.2.other = pair.1.other ∧ pair.2.tag = pair.1.tag ∧
        pair.2.funId = pair.1.funId ∧ pair.2.arity = pair.1.arity ∧
        pair.2.cap = pair.1.cap ∧ pair.2.arrSize = pair.1.arrSize ∧
        pair.2.strLen = pair.1.strLen ∧ pair.2.fields = pair.1.fields ∧
        pair.2.scalarData = pair.1.scalarData ∧ pair.2.limbs = pair.1.limbs ∧
        (pair.1.addr = p → pair.2.rc = 0#32) ∧
        (pair.2.rc = pair.1.rc ∨ pair.2.rc = 0#32) ∧
        (pair.1.rc ≠ 0#32 → (pair.2.rc = 0#32 ↔ NonPersistReach sub p pair.1.addr))) →
      rest = objs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | x :: xs, y :: ys, hdisj, hlen, hzip => by
    have hp := hzip (x, y) (List.mem_cons_self ..)
    have hreachEq : ∀ u, NonPersistReach sub p u → u = p := by
      intro u hu
      induction hu with
      | refl _ => rfl
      | step _ ho _ _ ih =>
        subst ih
        rcases ho with ⟨o, hom, hoa, hcf⟩
        rw [hhead o hom hoa] at hcf
        cases hcf
    have hrcEq : y.rc = x.rc := by
      by_cases hrc : x.rc = 0#32
      · rcases hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h <;> rw [h, hrc]
      · have hnr : ¬ NonPersistReach sub p x.addr := fun hreach =>
          hdisj x List.mem_cons_self (hreachEq _ hreach)
        rcases hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h
        · exact h
        · exact absurd ((hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hrc).mp h) hnr
    have hxy : y = x := by
      cases x; cases y
      dsimp only at hp hrcEq
      rcases hp with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _⟩
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
      subst h8; subst h9; subst h10; subst h11; subst h12; subst hrcEq; rfl
    have hrest := markPersistRel_zip_eq sub hhead xs ys
      (fun o ho => hdisj o (List.mem_cons_of_mem _ ho)) (Nat.succ.inj hlen)
      (fun pair hmem => hzip pair (List.mem_cons_of_mem _ hmem))
    rw [hxy, hrest]

private theorem markPersistRel_mpz_cons {p : BitVec 64} {newObj : LcnfObj}
    {objs objs' : List LcnfObj}
    (ha : newObj.addr = p) (htag : newObj.tag = mpzTag) (hdisj : ∀ o ∈ objs, o.addr ≠ p)
    (hmp : MarkPersistRel p (newObj :: objs) objs') :
    objs' = newObj.withRc 0#32 :: objs := by
  rcases objs' with _ | ⟨x', rest⟩
  · have := hmp.1; simp at this
  · have hzip : (newObj :: objs).zip (x' :: rest) = (newObj, x') :: objs.zip rest := rfl
    have hhead := hmp.2.2.2.2 (newObj, x') (by rw [hzip]; exact List.mem_cons_self ..)
    have hrc0 : x'.rc = 0#32 := hhead.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha
    have hxEq : x' = newObj.withRc 0#32 := by
      cases newObj; cases x'
      dsimp only [LcnfObj.withRc] at hhead hrc0 ⊢
      rcases hhead with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _⟩
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
      subst h8; subst h9; subst h10; subst h11; subst h12; subst hrc0; rfl
    have hlen : objs.length = rest.length := by have := hmp.1; simp at this; exact this.symm
    have hchild0 : ∀ o ∈ newObj :: objs, o.addr = p → LcnfObj.childFields o = [] := by
      intro o ho hoa
      rcases List.mem_cons.mp ho with rfl | ho'
      · unfold LcnfObj.childFields
        rw [htag]
        rw [ite_eq_right (by decide)]
      · exact absurd hoa (hdisj o ho')
    have hrest := markPersistRel_zip_eq (newObj :: objs) hchild0 objs rest hdisj hlen
      (fun pair hp => hmp.2.2.2.2 pair (by rw [hzip]; exact List.mem_cons_of_mem _ hp))
    rw [hxEq, hrest]

private theorem readOnceCell_nat_mono (rt : LArg) (slot : Nat) (limbs : List LArg)
    (k : LArg → LM LExpr) (hk : ∀ r, LMMono (k r)) :
    LMMono (readOnceCell rt slot (fun done =>
      call1 "lcnf_nat_alloc" [i64, i64] i64 [rt, imm64 limbs.length] fun p =>
        storeFields p 16 limbs (done p)) k) := by
  unfold readOnceCell
  refine loadAt_mono fun _ => withJoin1_mono hk fun j => ?_
  exact bind_mono
    (call1_mono fun p => storeFields_mono 16 limbs _ (call0_mono (storeAt_mono (pure_mono _))))
    (fun _ => cmpOp_mono fun _ => pure_mono _)

theorem readBigNatLit_mono {rt : LArg} {slot n : Nat} {k : LArg → LM LExpr}
    (hk : ∀ r, LMMono (k r)) : LMMono (readBigNatLit rt slot n k) := by
  unfold readBigNatLit
  exact readOnceCell_nat_mono rt slot ((natToLimbs n).map imm64) k hk

private theorem lcnfObjMem_mpz_eq (o : LcnfObj) (htag : o.tag = mpzTag) :
    lcnfObjMem o =
      (cell64 o.addr o.header ⋆ cell64 (o.addr + 8#64) o.mpzMeta ⋆
        array64 (o.addr + 16#64) o.limbs) := by
  unfold lcnfObjMem
  rw [htag]
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide)]
  simp only [↓reduceIte]

private theorem lcnfObjMem_mpz_limbs_swap (p : BitVec 64) (rc : BitVec 32) (csSz capLen : Nat)
    (limbs1 limbs2 : List (BitVec 64)) :
    let o1 : LcnfObj :=
      { addr := p, rc := rc, csSz := csSz, other := 0, tag := mpzTag,
        cap := capLen, arrSize := capLen, limbs := limbs1 }
    let o2 : LcnfObj :=
      { addr := p, rc := rc, csSz := csSz, other := 0, tag := mpzTag,
        cap := capLen, arrSize := capLen, limbs := limbs2 }
    (lcnfObjMem o1 =
      (cell64 p o2.header ⋆ cell64 (p + 8#64) o2.mpzMeta ⋆ array64 (p + 16#64) limbs1)) ∧
    (lcnfObjMem o2 =
      (cell64 p o2.header ⋆ cell64 (p + 8#64) o2.mpzMeta ⋆ array64 (p + 16#64) limbs2)) := by
  intro o1 o2
  have h1 := lcnfObjMem_mpz_eq o1 rfl
  have h2 := lcnfObjMem_mpz_eq o2 rfl
  have hh : o1.header = o2.header := rfl
  have hm : o1.mpzMeta = o2.mpzMeta := rfl
  refine ⟨?_, h2⟩
  dsimp only [o1] at h1
  rw [h1, hh, hm]

private theorem globals_focus_cell64 (rt : BitVec 64) (st : RtC0State) {slot : Nat}
    (hslot : slot < st.globals.length) :
    array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals =
      (cell64 (rt + BitVec.ofNat 64 (rtGlobalsOff + 8 * slot)) (st.globals[slot]'hslot) ⋆
        (array64 (rt + BitVec.ofNat 64 rtGlobalsOff) (st.globals.take slot) ⋆
          array64 (rt + BitVec.ofNat 64 rtGlobalsOff + BitVec.ofNat 64 (8 * slot) + 8)
            (st.globals.drop (slot + 1)))) := by
  have haddr : rt + BitVec.ofNat 64 (rtGlobalsOff + 8 * slot) =
      rt + BitVec.ofNat 64 rtGlobalsOff + BitVec.ofNat 64 (8 * slot) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [array64_focus (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals hslot, ← haddr]

private theorem jnz_cmpEq_wp {Γ : Env} {rs : List Ty} {QT : Post rs} {XT : XPost}
    {va : BitVec 64} {a : LArg} {eTrue eFalse : LExpr}
    {n n' : Nat} {e : LExpr} {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64}
    (hrun : (cmpOp .eq 64 a (imm64 0) fun z => pure (.jnz z eTrue eFalse)).run n = .ok (e, n'))
    (ha : LArg.eval ρ i64 a = some va)
    (hkTrue : ∀ ρ', VEnvAgreeBelow n ρ' ρ → va = 0#64 → LExpr.wp Γ QT XT eTrue ρ' J mem)
    (hkFalse : ∀ ρ', VEnvAgreeBelow n ρ' ρ → va ≠ 0#64 → LExpr.wp Γ QT XT eFalse ρ' J mem) :
    LExpr.wp Γ QT XT e ρ J mem := by
  refine cmpOp_wp hrun ha (LArg.eval_imm_self ρ i64 0#64) ?_
  intro r ek ρ' hek _ hagr hr
  rw [lm_pure_run] at hek
  injection hek with hp
  have heq : LExpr.jnz r eTrue eFalse = ek := congrArg Prod.fst hp
  subst heq
  have hev : LArg.eval ρ' .bool r = some (decide (va = 0#64)) := by
    simpa [CmpOp.evalBits] using hr
  refine wp_jnz hev ?_ ?_
  · intro ht
    exact hkTrue ρ' hagr (of_decide_eq_true ht)
  · intro hf
    exact hkFalse ρ' hagr (of_decide_eq_false hf)

/-- Full `readBigNatLit` WP bridge: handles both cached (`g ≠ 0`) and cold (`g = 0`, allocating
an MPZ node, storing limbs, marking persistent, and caching in `rt->globals[slot]`) paths. -/
theorem readBigNatLit_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg : LArg} {slot bigN : Nat}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (readBigNatLit rtArg slot bigN k).run n = .ok (e, n'))
    (hkMono : ∀ r, LMMono (k r))
    (hrtId : argIdsBelow rtArg n) (hrt : LArg.eval ρ i64 rtArg = some rt)
    (hslot : slot < rtGlobalSlots) (hbig : ¬ (bigN < 2 ^ 63))
    (hlimbsMax : (natToLimbs bigN).length ≤ mpzMaxLimbs)
    (hcan : canAllocBytes σ.st (16 + 8 * max 1 (natToLimbs bigN).length))
    (hwork : σ.objs.length + 1 ≤ σ.st.workCap)
    (hwfObjs : ∀ o ∈ σ.objs, o.Wf) (hclosed : lcnfHeapClosed σ.objs)
    (hcell : ∀ hlen : slot < σ.st.globals.length,
      σ.st.globals[slot]'hlen ≠ 0#64 →
        natRep (σ.st.globals[slot]'hlen) bigN σ.objs ∧
        ∃ o ∈ σ.objs, o.addr = σ.st.globals[slot]'hlen ∧ o.Wf ∧ o.rc = 0#32)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hk : ∀ (rv : BitVec 64) (st' : RtC0State) (objs' : List LcnfObj)
        (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv)
        (nr nk : Nat) (m' : Mem 64),
      st'.PreservesCallMeta σ.st → st'.workCap = σ.st.workCap →
      st'.rem ≤ σ.st.rem →
      σ.st.rem - (16 + 8 * max 1 (natToLimbs bigN).length) ≤ st'.rem →
      natRep rv bigN objs' → (∃ o ∈ objs', o.addr = rv ∧ o.Wf ∧ o.rc = 0#32) →
      (objs' = σ.objs ∧ st' = σ.st ∨
        ∃ newObj : LcnfObj, objs' = newObj :: σ.objs ∧ newObj.addr = rv ∧
          newObj.Wf ∧ newObj.rc = 0#32 ∧ newObj.childFields = [] ∧
          (∀ o ∈ σ.objs, o.addr ≠ rv) ∧
          (∃ h0 : slot < σ.st.globals.length,
            σ.st.globals[slot]'h0 = 0#64 ∧
            st'.globals = σ.st.globals.set slot rv)) →
      n + 2 ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρ → JEnvAgreeBelow n J' J → LArg.eval ρ' i64 r = some rv →
      HInv rt { σ with st := st', objs := objs' } →
      (({ σ with st := st', objs := objs' } : HState).mem rt ⋆ R) m' →
      LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  have hpos : 0 < bigN := Nat.lt_of_lt_of_le (by decide) (Nat.not_lt.mp hbig)
  have hlimbs1 : 1 ≤ (natToLimbs bigN).length := by
    cases h : natToLimbs bigN with
    | nil => exact absurd h (natToLimbs_pos_ne_nil hpos)
    | cons _ _ => simp
  have hmax1 : max 1 (natToLimbs bigN).length = (natToLimbs bigN).length := Nat.max_eq_right hlimbs1
  have hslotLen : slot < σ.st.globals.length := by rw [σ.st.globalsLen]; exact hslot
  let g0 : BitVec 64 := σ.st.globals[slot]'hslotLen
  have hloadG : loadVal mem i64 (rt + BitVec.ofNat 64 (rtGlobalsOff + 8 * slot)) = some g0 := by
    have hm1 := hm
    rw [hstate_mem_unfold, rtC0Inv, globals_focus_cell64 rt σ.st hslotLen] at hm1
    exact loadVal_cell64 (fperm% hm1)
  unfold readBigNatLit readOnceCell at hrun
  rw [globalSlotOff_of_lt hslot] at hrun
  refine lm_loadAt_wp hrun hrt hrtId hloadG ?_
  intro gArg ek1 ρ1 nr1 hnr1 hek1 hgId hagr1 hgEv
  let Inv : BitVec 64 → Mem 64 → Prop := fun rv m1 =>
    ∃ (st' : RtC0State) (objs' : List LcnfObj),
      st'.PreservesCallMeta σ.st ∧ st'.workCap = σ.st.workCap ∧
      st'.rem ≤ σ.st.rem ∧
      σ.st.rem - (16 + 8 * max 1 (natToLimbs bigN).length) ≤ st'.rem ∧
      natRep rv bigN objs' ∧ (∃ o ∈ objs', o.addr = rv ∧ o.Wf ∧ o.rc = 0#32) ∧
      (objs' = σ.objs ∧ st' = σ.st ∨
        ∃ newObj : LcnfObj, objs' = newObj :: σ.objs ∧ newObj.addr = rv ∧
          newObj.Wf ∧ newObj.rc = 0#32 ∧ newObj.childFields = [] ∧
          (∀ o ∈ σ.objs, o.addr ≠ rv) ∧
          (σ.st.globals[slot]'hslotLen = 0#64 ∧ st'.globals = σ.st.globals.set slot rv)) ∧
      HInv rt { σ with st := st', objs := objs' } ∧
      (({ σ with st := st', objs := objs' } : HState).mem rt ⋆ R) m1
  refine withJoin1_wp Inv hek1 (hkMono _) ?_ ?_
  · intro r blk n2 J' hblk hrId hJagr rv m1 hInvJ hagrJ hrEv
    rcases hInvJ with ⟨st', objs', hcm, hwc, hleRem, hlbRem, hrep, hoMem, hor, hinv', hm'⟩
    have hor' : objs' = σ.objs ∧ st' = σ.st ∨
        ∃ newObj : LcnfObj, objs' = newObj :: σ.objs ∧ newObj.addr = rv ∧
          newObj.Wf ∧ newObj.rc = 0#32 ∧ newObj.childFields = [] ∧
          (∀ o ∈ σ.objs, o.addr ≠ rv) ∧
          (∃ h0 : slot < σ.st.globals.length,
            σ.st.globals[slot]'h0 = 0#64 ∧ st'.globals = σ.st.globals.set slot rv) := by
      rcases hor with h | ⟨newObj, h1, h2, h3, h4, h5, h6, h7, h8⟩
      · exact Or.inl h
      · exact Or.inr ⟨newObj, h1, h2, h3, h4, h5, h6, hslotLen, h7, h8⟩
    have hnr1_le : n ≤ nr1 := Nat.le_trans (Nat.le_succ n) hnr1
    exact hk rv st' objs' r blk (ρ1.set (nr1 + 1) i64 rv) J' (nr1 + 2) n2 m1
      hcm hwc hleRem hlbRem hrep hoMem hor' (Nat.add_le_add_right hnr1_le 2) hblk hrId
      ((hagrJ.mono hnr1_le).trans hagr1)
      (hJagr.mono hnr1_le)
      hrEv hinv' hm'
  · intro j body n2 J' hn2 hbody hJagr hjok
    rw [lm_bind_run] at hbody
    rcases hbody with ⟨initE, n3, hinit, hcmp⟩
    dsimp only at hinit
    simp only [List.length_map] at hinit
    have hn3 : n2 ≤ n3 :=
      (call1_mono fun p => storeFields_mono 16 ((natToLimbs bigN).map imm64) _
        (call0_mono (storeAt_mono (pure_mono _)))) n2 initE n3 hinit
    have hnr1_le : n ≤ nr1 := Nat.le_trans (Nat.le_succ n) hnr1
    have hnr1_n2 : nr1 ≤ n2 := Nat.le_trans (Nat.le_add_right nr1 2) hn2
    refine jnz_cmpEq_wp hcmp hgEv ?_ ?_
    · intro ρ2 hagr2 hgZero
      have hn1n3 : n ≤ n3 := Nat.le_trans hnr1_le (Nat.le_trans hnr1_n2 hn3)
      have hrt2 : LArg.eval ρ2 i64 rtArg = some rt :=
        (hagr2.eval (argIdsBelow_mono hn1n3 hrtId)).trans ((hagr1.eval hrtId).trans hrt)
      have hsigAlloc : ("lcnf_nat_alloc", [i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
      have hcan' : σ.st.hasFree (16 + 8 * max 1 (natToLimbs bigN).length) ∨
          16 + 8 * max 1 (natToLimbs bigN).length ≤ σ.st.rem := hcan
      have hlimbsLt64 : (natToLimbs bigN).length < 2 ^ 64 :=
        Nat.lt_of_le_of_lt hlimbsMax (by decide)
      have hlimbsEqNat : (BitVec.ofNat 64 (natToLimbs bigN).length).toNat =
          (natToLimbs bigN).length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlimbsLt64]
      have hlimbsFit : (BitVec.ofNat 64 (natToLimbs bigN).length).toNat ≤ mpzMaxLimbs :=
        hlimbsEqNat.symm ▸ hlimbsMax
      let scrFrame : Mem 64 → Prop :=
        cell64 (rt + 33672#64) σ.scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
        array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R
      have hmRt : (rtC0Inv rt σ.st ⋆ scrFrame) mem := by
        rw [hstate_mem_unfold] at hm; dsimp only [scrFrame]; fperm hm
      let Palloc : Post [i64] := fun (p, ()) m1 =>
        ∃ st1 : RtC0State,
          let obj0 : LcnfObj :=
            { addr := p, rc := 1#32,
              csSz := if 16 + 8 * (natToLimbs bigN).length < 65536 then
                  16 + 8 * (natToLimbs bigN).length else 0,
              other := 0, tag := mpzTag, cap := (natToLimbs bigN).length,
              arrSize := (natToLimbs bigN).length,
              limbs := List.replicate (natToLimbs bigN).length 0#64 }
          obj0.Wf ∧ (p &&& 1#64) = 0#64 ∧ st1.PreservesMeta σ.st ∧
          st1.rem ≤ σ.st.rem ∧ σ.st.rem - (16 + 8 * (natToLimbs bigN).length) ≤ st1.rem ∧
          st1.Bounded48 ∧ (rtC0Inv rt st1 ⋆ lcnfObjMem obj0 ⋆ scrFrame) m1
      have hspecAlloc : lcnfNatAllocFullSpec
          (rt, BitVec.ofNat 64 (natToLimbs bigN).length, ()) mem Palloc (fun _ _ _ _ => False) := by
        refine ⟨σ.st, scrFrame, hlimbsFit, hinv.1, ?_, hmRt, ?_⟩
        · simpa only [hlimbsEqNat, hmax1] using hcan'
        · intro p st1 m1 objAlloc hwf hp8 hpm hleRem hlbRem hb48 hm1
          dsimp only [Palloc]
          dsimp only [objAlloc] at hwf hm1
          rw [hlimbsEqNat, hmax1] at hwf hm1
          rw [hlimbsEqNat, hmax1] at hlbRem
          exact ⟨st1, hwf, hp8, hpm, hleRem, hlbRem, hb48, hm1⟩
      refine call1_wp hinit (evalArgs_cons hrt2
          (evalArgs_cons (LArg.eval_imm_self _ i64 _) (evalArgs_nil _)))
        (hΓ.rt hsigAlloc
          (Runtime.Spec.BigNum.has_lcnf_nat_alloc_full Runtime.Proofs.Full.rtC0CoreEnv_sat_bignum
            _ _ _ _ hspecAlloc))
        (fun _ _ _ _ hf => False.elim hf) ?_
      intro rp ek2 hek2 hrpId p m1 ⟨st1, hwf0, hp8, hpm1, hle1, hlb1, hb48, hm1⟩ hagr3 hpEv
      let obj0 : LcnfObj :=
        { addr := p, rc := 1#32,
          csSz := if 16 + 8 * (natToLimbs bigN).length < 65536 then
              16 + 8 * (natToLimbs bigN).length else 0,
          other := 0, tag := mpzTag, cap := (natToLimbs bigN).length,
          arrSize := (natToLimbs bigN).length,
          limbs := List.replicate (natToLimbs bigN).length 0#64 }
      let obj1 : LcnfObj :=
        { addr := p, rc := 1#32,
          csSz := if 16 + 8 * (natToLimbs bigN).length < 65536 then
              16 + 8 * (natToLimbs bigN).length else 0,
          other := 0, tag := mpzTag, cap := (natToLimbs bigN).length,
          arrSize := (natToLimbs bigN).length,
          limbs := (natToLimbs bigN).map (BitVec.ofNat 64) }
      have hdisj : ∀ o ∈ σ.objs, o.addr ≠ p := by
        have hmCell : (cell64 p obj0.header ⋆ lcnfHeap σ.objs ⋆
            (cell64 (p + 8#64) obj0.mpzMeta ⋆ array64 (p + 16#64) obj0.limbs ⋆
              rtC0Inv rt st1 ⋆ cell64 (rt + 33672#64) σ.scr ⋆
              cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
              array64 σ.scr σ.scrLimbs ⋆ R)) m1 := by
          have hm1' : (rtC0Inv rt st1 ⋆ lcnfObjMem obj0 ⋆ scrFrame) m1 := hm1
          have hobj0Eq : lcnfObjMem obj0 =
              (cell64 p obj0.header ⋆ cell64 (p + 8#64) obj0.mpzMeta ⋆
                array64 (p + 16#64) obj0.limbs) := by
            simp [lcnfObjMem, obj0, mpzTag, closureTag, arrayTag, sarrayTag, stringTag]
          change (rtC0Inv rt st1 ⋆ lcnfObjMem obj0 ⋆ scrFrame) m1 at hm1'
          rw [hobj0Eq] at hm1'; dsimp only [scrFrame] at hm1'; fperm hm1'
        exact lcnfHeap_disj_of_cell64 hmCell
      have hlenEq : ((natToLimbs bigN).map imm64).length =
          ((natToLimbs bigN).map (BitVec.ofNat 64)).length := by simp
      have hfit8Raw : 8 * (natToLimbs bigN).length ≤ 2 ^ 64 :=
        Nat.le_trans (Nat.mul_le_mul_left 8 hlimbsMax) (by decide)
      have hfit8 : 8 * ((natToLimbs bigN).map (BitVec.ofNat 64)).length ≤ 2 ^ 64 := by
        rw [List.length_map]; exact hfit8Raw
      obtain ⟨hImmIds, hImmEvs⟩ := imm64_args_eval (ρ2.set n2 i64 p)
        (n2 + 1) (natToLimbs bigN)
      obtain ⟨ho1Eq, ho2Eq⟩ := lcnfObjMem_mpz_limbs_swap p 1#32 obj0.csSz (natToLimbs bigN).length
        obj0.limbs obj1.limbs
      have hmReg : (region (p + BitVec.ofNat 64 16)
            (8 * ((natToLimbs bigN).map (BitVec.ofNat 64)).length) ⋆
            (cell64 p obj1.header ⋆ cell64 (p + 8#64) obj1.mpzMeta ⋆
              rtC0Inv rt st1 ⋆ scrFrame)) m1 := by
        let o1' : LcnfObj :=
          { addr := p, rc := 1#32, csSz := obj0.csSz, other := 0, tag := mpzTag,
            cap := (natToLimbs bigN).length, arrSize := (natToLimbs bigN).length,
            limbs := obj0.limbs }
        have hmObj : (rtC0Inv rt st1 ⋆ lcnfObjMem o1' ⋆ scrFrame) m1 := hm1
        dsimp only [o1'] at hmObj
        rw [ho1Eq] at hmObj
        have harrReg : ∀ ml, array64 (p + 16#64) obj0.limbs ml →
            region (p + BitVec.ofNat 64 16)
              (8 * ((natToLimbs bigN).map (BitVec.ofNat 64)).length) ml := by
          intro ml hml
          have hreg := array64_to_region
            (by simp only [obj0, List.length_replicate]; exact hfit8Raw)
            hml
          simpa [obj0] using hreg
        have hmArr : (array64 (p + 16#64) obj0.limbs ⋆
            (cell64 p obj1.header ⋆ cell64 (p + 8#64) obj1.mpzMeta ⋆
              rtC0Inv rt st1 ⋆ scrFrame)) m1 := by
          fperm hmObj
        exact sep_mono (fun _ h => harrReg _ h) hmArr
      refine storeFields_wp 16 ((natToLimbs bigN).map imm64)
          ((natToLimbs bigN).map (BitVec.ofNat 64)) _ (n2 + 1) ek2 _ m1
          hlenEq hfit8 hek2 hpEv hrpId hImmIds hImmEvs hmReg ?_
      intro ek3 ρ3 n4 m' hn4 hek3 hagr4 hmObj1
      have hnn2 : n ≤ n2 := Nat.le_trans hnr1_le hnr1_n2
      have hrt4 : LArg.eval ρ3 i64 rtArg = some rt :=
        (hagr4.eval (argIdsBelow_mono (Nat.le_succ_of_le hnn2) hrtId)).trans
          ((hagr3.eval (argIdsBelow_mono hnn2 hrtId)).trans hrt2)
      have hp4 : LArg.eval ρ3 i64 rp = some p := (hagr4.eval hrpId).trans hpEv
      let scrOnly : Mem 64 → Prop :=
        cell64 (rt + 33672#64) σ.scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
        array64 σ.scr σ.scrLimbs ⋆ R
      have hm2 : (rtC0Inv rt st1 ⋆ lcnfHeap (obj1 :: σ.objs) ⋆ scrOnly) m' := by
        have ho2Eq' : (array64 (p + BitVec.ofNat 64 16)
            ((natToLimbs bigN).map (BitVec.ofNat 64)) ⋆
            cell64 p obj1.header ⋆ cell64 (p + 8#64) obj1.mpzMeta) =
            lcnfObjMem obj1 := by
          change (array64 (p + BitVec.ofNat 64 16) obj1.limbs ⋆ _ ⋆ _) = _
          rw [ho2Eq]; sep_perm
        rw [show lcnfHeap (obj1 :: σ.objs) = lcnfObjMem obj1 ⋆ lcnfHeap σ.objs from rfl]
        dsimp only [scrFrame, scrOnly] at hmObj1 ⊢
        rw [← ho2Eq']
        fperm hmObj1
      have hwf1 : obj1.Wf := by
        have hp0 : p ≠ 0#64 := hwf0.1
        have hlimbs1' : 1 ≤ ((natToLimbs bigN).map (BitVec.ofNat 64)).length := by
          simpa using hlimbs1
        have hlimbsMax' : ((natToLimbs bigN).map (BitVec.ofNat 64)).length ≤ mpzMaxLimbs := by
          simpa using hlimbsMax
        simpa [obj1] using lcnfObj_mpz_wf hp0 hwf0.2.1 hwf0.2.2.1 hlimbs1' hlimbsMax'
      have hsigPers : ("lcnf_mark_persistent", [i64, i64], []) ∈ rtCoreCallSigs := by decide
      have hwork1 : (obj1 :: σ.objs).length ≤ st1.workCap := by
        simpa [RtC0State.workCap, hpm1.2.2.2.2.2.1] using hwork
      have hwfAll1 : ∀ obj ∈ obj1 :: σ.objs, obj.Wf := fun obj hobj => by
        rcases List.mem_cons.mp hobj with rfl | hmem
        · exact hwf1
        · exact hwfObjs obj hmem
      have hcl1 : lcnfHeapClosed (obj1 :: σ.objs) := lcnfHeapClosed_mpz_cons rfl hclosed
      let Ppers : Post [] := fun () m2 =>
        ∃ (st2 : RtC0State) (objs2 : List LcnfObj),
          st2.PreservesMeta st1 ∧ st2.rem = st1.rem ∧
          MarkPersistRel p (obj1 :: σ.objs) objs2 ∧
          (rtC0Inv rt st2 ⋆ lcnfHeap objs2 ⋆ scrOnly) m2
      have hspecPers : lcnfMarkPersistentSpec (rt, p, ()) m' Ppers (fun _ _ _ _ => False) := by
        dsimp only [lcnfMarkPersistentSpec]
        rw [ite_eq_right (by intro h; exact absurd hp8 h)]
        refine ⟨st1, obj1 :: σ.objs, scrOnly, hwork1, hm2, ⟨obj1, List.mem_cons_self .., rfl⟩,
          hwfAll1, hcl1, ?_⟩
        intro st2 objs2 m2 hpm2 hrem2 hmp2 hm2'
        exact ⟨st2, objs2, hpm2, hrem2, hmp2, hm2'⟩
      refine call0_wp hek3 (evalArgs_cons hrt4 (evalArgs_cons hp4 (evalArgs_nil _)))
        (hΓ.rt hsigPers (rtC0CoreEnv_lcnf_mark_persistent hspecPers))
        (fun _ _ _ _ hf => False.elim hf) ?_
      intro ek4 hek4 m2 ⟨st2, objs2, hpm2, hrem2, hmp2, hm2'⟩
      let newObj : LcnfObj :=
        { addr := p, rc := 0#32, csSz := obj0.csSz, other := 0, tag := mpzTag,
          cap := (natToLimbs bigN).length, arrSize := (natToLimbs bigN).length,
          limbs := obj1.limbs }
      have hobjs2 : objs2 = newObj :: σ.objs := by
        simpa [newObj, LcnfObj.withRc] using markPersistRel_mpz_cons rfl rfl hdisj hmp2
      have hglobEq2 : st2.globals = σ.st.globals := (hpm1.2.1.trans hpm2.2.1).symm
      have hslotLen2 : slot < st2.globals.length := by rw [st2.globalsLen]; exact hslot
      have hm2Focus : (cell64 (rt + BitVec.ofNat 64 (rtGlobalsOff + 8 * slot))
          (st2.globals[slot]'hslotLen2) ⋆
          ((array64 (rt + BitVec.ofNat 64 rtGlobalsOff) (st2.globals.take slot) ⋆
            array64 (rt + BitVec.ofNat 64 rtGlobalsOff + BitVec.ofNat 64 (8 * slot) + 8)
              (st2.globals.drop (slot + 1))) ⋆
            array64 rt st2.extraArgs ⋆ array64 (rt + 33024#64) st2.freeList ⋆
            LcnfC0Rt.At rt st2.hdr ⋆ array64 st2.hdr.s_work st2.workBuf ⋆
            smallPoolsAt st2.freeList st2.smallPools rtNumClasses ⋆
            largeSeg st2.hdr.s_large_free 0#64 st2.largeNodes ⋆
            region st2.hdr.s_cur st2.rem ⋆ lcnfHeap objs2 ⋆ scrOnly)) m2 := by
        rw [rtC0Inv, globals_focus_cell64 rt st2 hslotLen2] at hm2'
        dsimp only [largeFreeList] at hm2'
        fperm hm2'
      obtain ⟨hokSt, hmSt⟩ := store_cell64 p hm2Focus
      have hrtId4 : argIdsBelow rtArg n4 :=
        argIdsBelow_mono (Nat.le_trans (Nat.le_succ_of_le hnn2) hn4) hrtId
      have hrpId4 : argIdsBelow rp n4 := argIdsBelow_mono hn4 hrpId
      refine storeAt_wp hek4 hp4 hrpId4 hrt4 hrtId4 hokSt ?_
      intro ek5 ρ5 nk5 hn5 hek5 hagr5
      rw [lm_pure_run] at hek5
      injection hek5 with hp5'
      have heqJ5 : j rp = ek5 := congrArg Prod.fst hp5'
      subst heqJ5
      have hglobLen3 : (st2.globals.set slot p).length = rtGlobalSlots := by
        rw [List.length_set, st2.globalsLen]
      let st3 : RtC0State :=
        { st2 with globals := st2.globals.set slot p, globalsLen := hglobLen3 }
      have hmeta3 : st3.PreservesCallMeta σ.st :=
        hpm1.toCallMeta.trans hpm2.toCallMeta
      have hwc3 : st3.workCap = σ.st.workCap := by
        have := hmeta3.2.2.1.symm; simpa [RtC0State.workCap] using congrArg BitVec.toNat this
      have hremEq3 : st3.rem = st1.rem := by
        dsimp only [st3, RtC0State.rem]; exact hrem2
      have hnewWf : newObj.Wf := by
        simpa [newObj, obj1] using
          lcnfObj_mpz_wf (rc := 0#32) (limbs := obj1.limbs) hwf0.1 hwf0.2.1 (by decide)
            (by simpa [obj1] using hlimbs1) (by simpa [obj1] using hlimbsMax)
      have hcanon : mpzNatCanon newObj bigN := by
        refine ⟨hnewWf, rfl, rfl, ?_, ?_, ?_, ?_, ?_, Nat.not_lt.mp hbig⟩
        · simp [newObj, obj1]
        · simpa [newObj, obj1] using hlimbs1
        · simpa [newObj, obj1] using hlimbsMax
        · simpa [newObj, obj1] using natToLimbs_getLast_ne_zero bigN hpos
        · simpa [newObj, obj1] using limbsVal_map_natToLimbs bigN
      have hrep3 : natRep p bigN (newObj :: σ.objs) := by
        simp only [natRep, hbig, ↓reduceIte]
        exact ⟨hp8, newObj, List.mem_cons_self .., rfl, hcanon⟩
      have hm3 : (({ σ with st := st3, objs := newObj :: σ.objs } : HState).mem rt ⋆ R)
          (storeMem m2 i64 (rt + BitVec.ofNat 64 (rtGlobalsOff + 8 * slot)) p) := by
        rw [hstate_mem_unfold, rtC0Inv]
        have hsetArr := array64_set (rt + BitVec.ofNat 64 rtGlobalsOff) st2.globals hslotLen2 p
        have haddr : rt + BitVec.ofNat 64 (rtGlobalsOff + 8 * slot) =
            rt + BitVec.ofNat 64 rtGlobalsOff + BitVec.ofNat 64 (8 * slot) := by
          rw [BitVec.ofNat_add, BitVec.add_assoc]
        rw [← haddr] at hsetArr
        have hmArr : (array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st3.globals ⋆
            array64 rt st3.extraArgs ⋆ array64 (rt + 33024#64) st3.freeList ⋆
            LcnfC0Rt.At rt st3.hdr ⋆ array64 st3.hdr.s_work st3.workBuf ⋆
            smallPoolsAt st3.freeList st3.smallPools rtNumClasses ⋆
            largeSeg st3.hdr.s_large_free 0#64 st3.largeNodes ⋆
            region st3.hdr.s_cur st3.rem ⋆ lcnfHeap (newObj :: σ.objs) ⋆ scrOnly)
            (storeMem m2 i64 (rt + BitVec.ofNat 64 (rtGlobalsOff + 8 * slot)) p) := by
          dsimp only [st3, RtC0State.rem]
          rw [hsetArr, ← hobjs2]
          fperm! hmSt
        dsimp only [scrOnly] at hmArr
        dsimp only [largeFreeList]
        fperm hmArr
      have hinv3 : HInv rt { σ with st := st3, objs := newObj :: σ.objs } :=
        HInv.of_preservesCallMeta hinv hmeta3
      have hp5 : LArg.eval ρ5 i64 rp = some p := (hagr5.eval hrpId4).trans hp4
      refine hjok J' rp ρ5 _ p (JEnvAgreeBelow.refl _ J') hp5 ?_
      refine ⟨st3, newObj :: σ.objs, hmeta3, hwc3, hremEq3.symm ▸ hle1,
        by rw [hmax1, hremEq3]; exact hlb1, hrep3,
        ⟨newObj, List.mem_cons_self .., rfl, hnewWf, rfl⟩, ?_, hinv3, hm3⟩
      refine Or.inr ⟨newObj, rfl, rfl, hnewWf, rfl, ?_, hdisj, hgZero, ?_⟩
      · unfold LcnfObj.childFields
        rw [ite_eq_right (by dsimp only [newObj, mpzTag, closureTag, arrayTag]; decide)]
      · simp [st3, hglobEq2]
    · intro ρ2 hagr2 hgNz
      obtain ⟨hrep, ho⟩ := hcell hslotLen hgNz
      have hgEv2 : LArg.eval ρ2 i64 gArg = some g0 :=
        (hagr2.eval (argIdsBelow_mono (Nat.le_trans hnr1_n2 hn3) hgId)).trans hgEv
      refine hjok J' gArg ρ2 mem g0 (JEnvAgreeBelow.refl _ J') hgEv2 ?_
      exact ⟨σ.st, σ.objs, RtC0State.PreservesCallMeta.refl σ.st, rfl, Nat.le_refl _,
        Nat.sub_le _ _, hrep, ho, Or.inl ⟨rfl, rfl⟩, hinv, hm⟩

/-! ## 3. Shared `lcnfObjMem` In-Place Constructor Field, Scalar, and Tag Store Lemmas -/

theorem lcnfObjMem_ctor_eq (o : LcnfObj) (htag : o.tag ≤ 244) :
    lcnfObjMem o =
      (cell64 o.addr o.header ⋆ array64 (o.addr + 8#64) o.fields ⋆
        bytes (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length)) o.scalarData ⋆
        region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
          (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tag_le_244_ne_special htag
  simp only [lcnfObjMem, h1, h2, h3, h4, h5, ↓reduceIte]

theorem lcnfObjMem_store_field {o : LcnfObj} {i : Nat} (yv : BitVec 64)
    {F : Mem 64 → Prop} {m : Mem 64}
    (htag : o.tag ≤ 244) (hi : i < o.fields.length) (hm : (lcnfObjMem o ⋆ F) m) :
    let addr := o.addr + BitVec.ofNat 64 (8 + 8 * i)
    storeOk m i64 addr ∧
      (lcnfObjMem { o with fields := o.fields.set i yv } ⋆ F) (storeMem m i64 addr yv) := by
  dsimp only
  let tail : Mem 64 → Prop :=
    cell64 o.addr o.header ⋆
      bytes (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length)) o.scalarData ⋆
      region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
        (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length)) ⋆ F
  have hmArr : (array64 (o.addr + 8#64) o.fields ⋆ tail) m := by
    rw [lcnfObjMem_ctor_eq o htag] at hm
    dsimp only [tail]; fperm hm
  obtain ⟨hok, hm'⟩ := store_array64 yv hi hmArr
  have hptr : o.addr + 8#64 + BitVec.ofNat 64 (8 * i) =
      o.addr + BitVec.ofNat 64 (8 + 8 * i) := ptr_add_nat_p o.addr 8 (8 * i)
  rw [hptr] at hok hm'
  refine ⟨hok, ?_⟩
  let o' : LcnfObj := { o with fields := o.fields.set i yv }
  rw [lcnfObjMem_ctor_eq o' htag]
  have hhdr : o'.header = o.header := rfl
  have hlen : o'.fields.length = o.fields.length := List.length_set
  dsimp only [o', tail] at hhdr hlen hm' ⊢
  rw [hhdr, hlen]
  fperm hm'

private theorem list_split_three_ctor {α : Type} (bs : List α) (off k : Nat) :
    bs = bs.take off ++ ((bs.drop off).take k ++ bs.drop (off + k)) := by
  have h1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
  have h2 : bs.drop off = (bs.drop off).take k ++ (bs.drop off).drop k :=
    (List.take_append_drop k (bs.drop off)).symm
  rw [List.drop_drop] at h2
  exact h1.trans (congrArg (bs.take off ++ ·) h2)

theorem lcnfObjMem_store_scalar_bytes {o : LcnfObj} {bOff w : Nat} (vv : BitVec w)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : o.Wf) (htag : o.tag ≤ 244)
    (hw8 : w = 8 * (Ty.bits w).bytes)
    (hoff : bOff + (Ty.bits w).bytes ≤ o.scalarData.length)
    (hm : (lcnfObjMem o ⋆ F) m) :
    let nbytes := (Ty.bits w).bytes
    let addr := o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + bOff)
    let scal' := writeBytesAt o.scalarData bOff (writeNatLE vv.toNat nbytes)
    storeOk m (.bits w) addr ∧
      (lcnfObjMem { o with scalarData := scal' } ⋆ F) (storeMem m (.bits w) addr vv) := by
  dsimp only
  let nbytes := (Ty.bits w).bytes
  obtain ⟨h1, h2, h3, h4, h5⟩ := tag_le_244_ne_special htag
  have hspec := hwf.2.2.2.2.2.2.2.2.2
  simp only [h1, h2, h3, h4, h5, ↓reduceIte] at hspec
  have hlen64 : o.scalarData.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
      (Nat.lt_of_le_of_lt hspec.2.2.1 (Nat.lt_trans hwf.2.2.2.1 (by decide))))
  let base := o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length)
  let pre := o.scalarData.take bOff
  let mid := (o.scalarData.drop bOff).take nbytes
  let suf := o.scalarData.drop (bOff + nbytes)
  have hpreLen : pre.length = bOff :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) hoff)
  have hmidLen : mid.length = nbytes := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hoff)]
  have hsufLen : suf.length = o.scalarData.length - (bOff + nbytes) := List.length_drop
  have hmsSum : nbytes + suf.length = o.scalarData.length - bOff := by
    rw [hsufLen, ← Nat.sub_sub, Nat.add_sub_of_le (Nat.le_sub_of_add_le' hoff)]
  have hmsLe : nbytes + suf.length ≤ 2 ^ 64 :=
    hmsSum.symm ▸ Nat.le_trans (Nat.sub_le _ _) hlen64
  have hfullSum : bOff + (nbytes + suf.length) = o.scalarData.length := by
    rw [hmsSum, Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) hoff)]
  have hsplit1 :
      bytes base o.scalarData =
        (Eq (pre.At base) ⋆ Eq (mid.At (base + BitVec.ofNat 64 bOff)) ⋆
          Eq (suf.At (base + BitVec.ofNat 64 bOff + BitVec.ofNat 64 nbytes))) := by
    rw [bytes.eq_1, list_split_three_ctor o.scalarData bOff nbytes]
    change Eq ((pre ++ (mid ++ suf)).At base) = _
    rw [Mem.At_append_sep pre (mid ++ suf) base
        (by rw [List.length_append, hpreLen, hmidLen, hfullSum]; exact hlen64),
      hpreLen,
      Mem.At_append_sep mid suf (base + BitVec.ofNat 64 bOff)
        (by rw [hmidLen]; exact hmsLe),
      hmidLen, sep_assoc]
  have hmidEq : mid = Int.toBytes nbytes (readNatLE o.scalarData bOff nbytes : Int) :=
    (toBytes_readNatLE nbytes o.scalarData bOff hoff).symm
  let rest : Mem 64 → Prop :=
    cell64 o.addr o.header ⋆ array64 (o.addr + 8#64) o.fields ⋆
      Eq (pre.At base) ⋆
      Eq (suf.At (base + BitVec.ofNat 64 bOff + BitVec.ofNat 64 nbytes)) ⋆
      region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
        (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length)) ⋆ F
  have hmMid :
      (Eq ((Int.toBytes nbytes (readNatLE o.scalarData bOff nbytes : Int)).At
          (base + BitVec.ofNat 64 bOff)) ⋆ rest) m := by
    rw [lcnfObjMem_ctor_eq o htag] at hm
    change (_ ⋆ _ ⋆ bytes base o.scalarData ⋆ _ ⋆ _) m at hm
    rw [hsplit1, hmidEq] at hm
    dsimp only [rest]; fperm hm
  have hptr : base + BitVec.ofNat 64 bOff =
      o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + bOff) :=
    ptr_add_nat_p o.addr (8 + 8 * o.fields.length) bOff
  obtain ⟨hok, hm'⟩ :=
    store_toBytes_bits vv hw8 (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ bOff) hoff) hlen64)
      hmMid
  rw [hptr] at hok
  refine ⟨hok, ?_⟩
  rw [← hptr]
  let patch := writeNatLE vv.toNat nbytes
  have hpatchEq : Int.toBytes nbytes (vv.toNat : Int) = patch :=
    (writeNatLE_eq_toBytes nbytes vv.toNat).symm
  rw [hpatchEq] at hm'
  have hpatchLen : patch.length = nbytes := by rw [← hpatchEq, Int.toBytes_length]
  let scal' := writeBytesAt o.scalarData bOff patch
  have hscalEq : scal' = pre ++ (patch ++ suf) := by
    simp [scal', writeBytesAt, pre, suf, hpatchLen, List.append_assoc]
  have hscalLen : scal'.length = o.scalarData.length := by
    rw [hscalEq, List.length_append, List.length_append, hpreLen, hpatchLen, hfullSum]
  have hsplit2 :
      bytes base scal' =
        (Eq (pre.At base) ⋆ Eq (patch.At (base + BitVec.ofNat 64 bOff)) ⋆
          Eq (suf.At (base + BitVec.ofNat 64 bOff + BitVec.ofNat 64 nbytes))) := by
    rw [bytes.eq_1, hscalEq,
      Mem.At_append_sep pre (patch ++ suf) base
        (by rw [List.length_append, hpreLen, hpatchLen, hfullSum]; exact hlen64),
      hpreLen,
      Mem.At_append_sep patch suf (base + BitVec.ofNat 64 bOff)
        (by rw [hpatchLen]; exact hmsLe),
      hpatchLen, sep_assoc]
  let o' : LcnfObj := { o with scalarData := scal' }
  rw [lcnfObjMem_ctor_eq o' htag]
  have hhdr : o'.header = o.header := rfl
  dsimp only [o', rest] at hhdr hm' ⊢
  rw [hhdr, hscalLen]
  change (cell64 o.addr o.header ⋆ array64 (o.addr + 8#64) o.fields ⋆
    bytes base scal' ⋆ _ ⋆ F) _
  rw [hsplit2]
  fperm hm'

theorem lcnfObjMem_store_scalar {o : LcnfObj} {bOff w : Nat} (yv : BitVec w)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : o.Wf) (htag : o.tag ≤ 244)
    (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (hoff : bOff + (Ty.bits w).bytes ≤ o.scalarData.length)
    (hm : (lcnfObjMem o ⋆ F) m) :
    let nb := (Ty.bits w).bytes
    let addr := o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + bOff)
    let scal' := writeBytesAt o.scalarData bOff (writeNatLE yv.toNat nb)
    storeOk m (.bits w) addr ∧
      (lcnfObjMem { o with scalarData := scal' } ⋆ F) (storeMem m (.bits w) addr yv) :=
  lcnfObjMem_store_scalar_bytes yv hwf htag
    (by rcases hw with rfl | rfl | rfl | rfl <;> rfl) hoff hm

private theorem toBytes_split_pow_ctor :
    ∀ (k m v : Nat),
      Int.toBytes (k + m) (v : Int) =
        Int.toBytes k ((v % 2 ^ (8 * k) : Nat) : Int) ++
          Int.toBytes m ((v / 2 ^ (8 * k) : Nat) : Int)
  | 0, _, _ => by simp [Int.toBytes.eq_1]
  | k + 1, m, v => by
    rw [Nat.succ_add, Int.toBytes.eq_2, Int.toBytes.eq_2, List.cons_append]
    have hpow : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
      rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    have hmod256 : (v % 2 ^ (8 * (k + 1))) % 256 = v % 256 := by
      rw [hpow, Nat.mod_mul_right_mod]
    have htake :
        (((v % 2 ^ (8 * (k + 1)) : Nat) : Int).take 8).toNat.toUInt8 =
          ((v : Int).take 8).toNat.toUInt8 := by
      simp only [Int.take, show (2 ^ 8 : Int) = ((256 : Nat) : Int) by decide]
      rw [← Int.natCast_emod _ 256, ← Int.natCast_emod v 256, hmod256]
    have hdiv1 : ((v : Int) / 256) = ((v / 256 : Nat) : Int) := (Int.natCast_ediv v 256).symm
    have hdiv2 :
        (((v % 2 ^ (8 * (k + 1)) : Nat) : Int) / 256) =
          (((v / 256) % 2 ^ (8 * k) : Nat) : Int) := by
      rw [hpow]
      change ((v % (256 * 2 ^ (8 * k)) : Nat) : Int) / ((256 : Nat) : Int) = _
      rw [← Int.natCast_ediv _ 256, Nat.mod_mul_right_div_self]
    have hdiv3 : (v / 256) / 2 ^ (8 * k) = v / 2 ^ (8 * (k + 1)) := by
      rw [hpow, Nat.div_div_eq_div_mul]
    rw [htake, hdiv1, hdiv2, toBytes_split_pow_ctor k m (v / 256), hdiv3]

theorem lcnfObjMem_store_i8_tag {o : LcnfObj} {cidx : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : o.Wf) (htag : o.tag ≤ 244) (hcidx : cidx ≤ 244)
    (hm : (lcnfObjMem o ⋆ F) m) :
    let addr := o.addr + 7#64
    storeOk m i8 addr ∧
      (lcnfObjMem { o with tag := cidx } ⋆ F) (storeMem m i8 addr (BitVec.ofNat 8 cidx)) := by
  dsimp only
  let o' : LcnfObj := { o with tag := cidx }
  have hlowEq : o'.header.toNat % 2 ^ 56 = o.header.toNat % 2 ^ 56 := by
    have h56 : BitVec.setWidth 56 o'.header = BitVec.setWidth 56 o.header := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [o', LcnfObj.header, hi]
    simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat h56
  have hcidxLt : cidx < 256 := Nat.lt_of_le_of_lt hcidx (by decide)
  have hhiNew : o'.header.toNat / 2 ^ 56 = cidx := by
    have hht := LcnfObj.header_tag o' hwf.2.2.2.1 hwf.2.2.2.2.1 hcidxLt
    have hto := congrArg BitVec.toNat hht
    simpa [o', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (Nat.lt_trans hcidxLt (by decide : 256 < 2 ^ 64))] using hto
  have hcellEq : ∀ hdr : BitVec 64,
      cell64 o.addr hdr =
        (Eq ((Int.toBytes 7 ((hdr.toNat % 2 ^ 56 : Nat) : Int)).At o.addr) ⋆
          Eq ((Int.toBytes 1 ((hdr.toNat / 2 ^ 56 : Nat) : Int)).At (o.addr + 7#64))) := by
    intro hdr
    rw [cell64_eq_word8]
    change Eq ((Int.toBytes (7 + 1) (hdr.toNat : Int)).At o.addr) = _
    rw [toBytes_split_pow_ctor 7 1 hdr.toNat,
      Mem.At_append_sep _ _ o.addr (by rw [Int.toBytes_length, Int.toBytes_length]; decide),
      Int.toBytes_length]
  let bodyRest : Mem 64 → Prop :=
    Eq ((Int.toBytes 7 ((o.header.toNat % 2 ^ 56 : Nat) : Int)).At o.addr) ⋆
      array64 (o.addr + 8#64) o.fields ⋆
      bytes (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length)) o.scalarData ⋆
      region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
        (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length)) ⋆ F
  have hmTag :
      (Eq ((Int.toBytes (Ty.bits 8).bytes ((o.header.toNat / 2 ^ 56 : Nat) : Int)).At
          (o.addr + 7#64)) ⋆ bodyRest) m := by
    rw [lcnfObjMem_ctor_eq o htag, hcellEq o.header] at hm
    change (Eq ((Int.toBytes 1 ((o.header.toNat / 2 ^ 56 : Nat) : Int)).At (o.addr + 7#64)) ⋆
      bodyRest) m
    dsimp only [bodyRest]; fperm hm
  obtain ⟨hok, hm'⟩ := store_toBytes_bits (BitVec.ofNat 8 cidx) rfl (by decide) hmTag
  refine ⟨hok, ?_⟩
  have hbvNat : (BitVec.ofNat 8 cidx).toNat = cidx :=
    Nat.mod_eq_of_lt hcidxLt
  have hhiEq :
      Int.toBytes (Ty.bits 8).bytes ((BitVec.ofNat 8 cidx).toNat : Int) =
        Int.toBytes 1 ((o'.header.toNat / 2 ^ 56 : Nat) : Int) := by
    rw [hbvNat, ← hhiNew]; rfl
  rw [hhiEq] at hm'
  rw [lcnfObjMem_ctor_eq o' hcidx]
  change (cell64 o.addr o'.header ⋆ array64 (o.addr + 8#64) o.fields ⋆
    bytes (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length)) o.scalarData ⋆
    region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
      (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length)) ⋆ F) _
  rw [hcellEq o'.header, hlowEq]
  dsimp only [bodyRest] at hm'
  fperm hm'

end LeanQbe.T.LeanLCNF.Sem
