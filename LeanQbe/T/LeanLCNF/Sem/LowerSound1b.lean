module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound1
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Cells
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap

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
open Std.ExtHashMap
open scoped LeanQbe.T.FC

/-! ## 1. Runtime State, Bytes, and `LcnfObj` Memory Helpers -/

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
      simp only [Int.take, show (2 ^ 8 : Int) = 256 by decide]
      have hm : (n : Int) % 256 = ((n % 256 : Nat) : Int) := by omega
      rw [hm, Int.toNat_natCast]
    have hdiv : ((n : Int) / 256) = ((n / 256 : Nat) : Int) := by omega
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
    have hlt : off < bs.length := by omega
    have hget : bs.getD off 0 = bs[off] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [readNatLE.eq_2, hget, Int.toBytes.eq_2]
    have hb : (bs[off]'hlt).toNat < 256 := (bs[off]'hlt).toNat_lt
    have htake :
        ((((bs[off]'hlt).toNat + 256 * readNatLE bs (off + 1) k : Nat) : Int).take
          8).toNat.toUInt8 = bs[off]'hlt := by
      simp only [Int.take, show (2 ^ 8 : Int) = 256 by decide]
      have hm :
          (((bs[off]'hlt).toNat + 256 * readNatLE bs (off + 1) k : Nat) : Int) % 256 =
            ((bs[off]'hlt).toNat : Int) := by omega
      rw [hm, Int.toNat_natCast]
      exact UInt8.ofNat_toNat
    have hdiv :
        (((bs[off]'hlt).toNat + 256 * readNatLE bs (off + 1) k : Nat) : Int) / 256 =
          (readNatLE bs (off + 1) k : Int) := by omega
    rw [htake, hdiv, toBytes_readNatLE k bs (off + 1) (by omega),
      List.drop_eq_getElem_cons hlt, List.take_succ_cons]

theorem readBitsLE_bytes_loadVal {base : BitVec 64} {bs : List UInt8} {off w : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + (w + 7) / 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ F) m) :
    loadVal m (.bits w) (base + BitVec.ofNat 64 off) = some (readBitsLE w bs off) := by
  have hm' : m =*> Eq ((Int.toBytes (Ty.bits w).bytes
      (readNatLE bs off ((w + 7) / 8) : Int)).At (base + BitVec.ofNat 64 off)) := by
    rw [show (Ty.bits w).bytes = (w + 7) / 8 from rfl, toBytes_readNatLE _ bs off hoff]
    framecalc
  have hld := loadVal_toBytes_bits (n := w) (by change (w + 7) / 8 ≤ 2 ^ 64; omega) hm'.choose_spec
  simpa [readBitsLE, BitVec.ofInt_natCast] using hld

private theorem getLsbD_ge_width {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi))

theorem lcnfObj_header_setWidth32 (o : LcnfObj) :
    BitVec.setWidth 32 o.header = o.rc := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  by_cases hi : i < 32
  · simp only [LcnfObj.header, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    have h48 : ¬ (48 ≤ i) := by omega
    have h56 : ¬ (56 ≤ i) := by omega
    have hi64 : i < 64 := by omega
    have hlt48 : i < 48 := by omega
    have hlt56 : i < 56 := by omega
    simp [hi, hi64, hlt48, hlt56]
  · have hrcFalse : o.rc.getLsbD i = false := getLsbD_ge_width o.rc (by omega : 32 ≤ i)
    simp [hi, hrcFalse]

theorem lcnfObjMem_load_i32_rc {o : LcnfObj} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (lcnfObjMem o ⋆ F) m) :
    loadVal m i32 o.addr = some o.rc := by
  rw [lcnfObjMem_eq_header_body, sep_assoc, cell64_eq_word8, word8_eq_int4_sep, sep_assoc] at hm
  have h := load_int4 hm
  rwa [lcnfObj_header_setWidth32] at h

theorem lcnfObjMem_store_i32_rc {o : LcnfObj} (rc' : BitVec 32) {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : o.Wf) (hm : (lcnfObjMem o ⋆ F) m) :
    storeOk m i32 o.addr ∧
      (lcnfObjMem (o.withRc rc') ⋆ F) (storeMem m i32 o.addr rc') := by
  have hdrop :
      List.drop 4 (Int.toBytes 8 (o.withRc rc').header.toNat) =
        List.drop 4 (Int.toBytes 8 o.header.toNat) := by
    have hhi : (o.withRc rc').header >>> 32 = o.header >>> 32 := by
      have hclear := LcnfObj.header_clear_rc o hwf.2.2.2.1 hwf.2.2.2.2.1 hwf.2.2.2.2.2.1
      have hclear' := LcnfObj.header_clear_rc (o.withRc rc') hwf.2.2.2.1 hwf.2.2.2.2.1
        hwf.2.2.2.2.2.1
      have hwith : (o.withRc rc').withRc 0#32 = o.withRc 0#32 := rfl
      rw [hwith] at hclear'
      have heq := hclear'.trans hclear.symm
      apply BitVec.eq_of_getLsbD_eq
      intro i
      by_cases hi : i < 32
      · have hcon := congrArg (fun x : BitVec 64 => x.getLsbD (32 + i)) heq
        have hmask : (0xffffffff00000000#64).getLsbD (32 + i) = true := by
          have : 32 + i < 64 := by omega
          simp only [BitVec.getLsbD_ofNat, this, decide_true, Bool.true_and]
          rw [show (0xffffffff00000000 : Nat) = (2 ^ 32 - 1) <<< 32 by decide,
            Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
          simp [hi]
        have hi64 : i < 64 := by omega
        simp only [BitVec.getLsbD_ushiftRight, hi64]
        simpa [BitVec.getLsbD_and, hmask] using hcon
      · have h0 : ∀ v : BitVec 64, (v >>> 32).getLsbD i = false := fun v => by
          rw [BitVec.getLsbD_ushiftRight]
          exact getLsbD_ge_width v (by omega : 64 ≤ 32 + i)
        simp [h0]
    have hhiNat : (o.withRc rc').header.toNat / 2 ^ 32 = o.header.toNat / 2 ^ 32 := by
      have := congrArg BitVec.toNat hhi
      simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using this
    have h256 : ∀ v : Nat,
        List.drop 4 (Int.toBytes 8 (v : Int)) = Int.toBytes 4 ((v / 2 ^ 32 : Nat) : Int) := by
      intro v
      rw [show (8 : Nat) = 7 + 1 from rfl, Int.toBytes.eq_2]
      rw [show (7 : Nat) = 6 + 1 from rfl, Int.toBytes.eq_2]
      rw [show (6 : Nat) = 5 + 1 from rfl, Int.toBytes.eq_2]
      rw [show (5 : Nat) = 4 + 1 from rfl, Int.toBytes.eq_2]
      simp only [List.drop_succ_cons, List.drop_zero]
      congr 1
      omega
    rw [h256, h256, hhiNat]
  rw [lcnfObjMem_eq_header_body, sep_assoc, cell64_eq_word8, word8_eq_int4_sep, sep_assoc] at hm
  obtain ⟨hok, hm'⟩ := store_int4 rc' hm
  refine ⟨hok, ?_⟩
  have hrcEq : rc'.setWidth 64 = BitVec.setWidth 64 (BitVec.setWidth 32 (o.withRc rc').header) := by
    rw [lcnfObj_header_setWidth32 (o.withRc rc')]; rfl
  have hint :
      Kraken.Bedrock2.Test.int4 o.addr (rc'.setWidth 64) =
        Kraken.Bedrock2.Test.int4 o.addr (o.withRc rc').header := by
    rw [hrcEq, int4_setWidth32]
  rw [hint] at hm'
  have haddr' : (o.withRc rc').addr = o.addr := rfl
  rw [lcnfObjMem_eq_header_body, lcnfObjBody_withRc, sep_assoc, cell64_eq_word8,
    word8_eq_int4_sep, hdrop, haddr', sep_assoc]
  exact hm'

private theorem toBytes_8_byte7 (v : BitVec 64) :
    ((Int.toBytes 8 (v.toNat : Int))[7]'(by
      rw [Int.toBytes_length]; decide)).toNat = (v >>> 56).toNat := by
  have hget : (Int.toBytes 8 (v.toNat : Int))[7]? =
      some (UInt8.ofNat (v >>> 56).toNat) := by
    rw [show (8 : Nat) = 7 + 1 from rfl, Int.toBytes.eq_2]
    rw [show (7 : Nat) = 6 + 1 from rfl, Int.toBytes.eq_2]
    rw [show (6 : Nat) = 5 + 1 from rfl, Int.toBytes.eq_2]
    rw [show (5 : Nat) = 4 + 1 from rfl, Int.toBytes.eq_2]
    rw [show (4 : Nat) = 3 + 1 from rfl, Int.toBytes.eq_2]
    rw [show (3 : Nat) = 2 + 1 from rfl, Int.toBytes.eq_2]
    rw [show (2 : Nat) = 1 + 1 from rfl, Int.toBytes.eq_2]
    rw [show (1 : Nat) = 0 + 1 from rfl, Int.toBytes.eq_2]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
    have hlt : v.toNat < 2 ^ 64 := v.isLt
    have hdiv : v.toNat / 2 ^ 56 < 256 := by omega
    have htake : (((v.toNat : Int) / 256 / 256 / 256 / 256 / 256 / 256 / 256).take 8).toNat =
        v.toNat / 2 ^ 56 := by
      simp only [Int.take, show (2 ^ 8 : Int) = 256 by decide]
      omega
    rw [htake, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; decide)] at hget
  have h7 := Option.some.inj hget
  have hmod : (v >>> 56).toNat < 256 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hlt := v.isLt
    omega
  rw [h7]
  dsimp only [UInt8.ofNat, UInt8.toNat]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod]

theorem lcnfObjMem_load_i8_tag {o : LcnfObj} {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : o.Wf) (hm : (lcnfObjMem o ⋆ F) m) :
    loadVal m i8 (o.addr + 7#64) = some (BitVec.ofNat 8 o.tag) := by
  rw [lcnfObjMem_eq_header_body, sep_assoc] at hm
  have hbytes : bytes o.addr (Int.toBytes 8 (o.header.toNat : Int)) = cell64 o.addr o.header := by
    rw [bytes.eq_1, cell64_eq_word8]; rfl
  rw [← hbytes] at hm
  have hlen : (Int.toBytes 8 (o.header.toNat : Int)).length = 8 := Int.toBytes_length 8 _
  have hld := load_bytes_at (i := 7) (by omega) (by omega) hm
  have htagLt : o.tag < 256 := hwf.2.2.2.2.2.1
  have htag := LcnfObj.header_tag o hwf.2.2.2.1 hwf.2.2.2.2.1 htagLt
  have h7 := toBytes_8_byte7 o.header
  have hbyte7 :
      BitVec.ofNat 8 ((Int.toBytes 8 (o.header.toNat : Int))[7]'(by omega)).toNat =
        BitVec.ofNat 8 o.tag := by
    rw [h7, htag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simpa [hbyte7] using hld

private theorem tag_ne_special {t : Nat} (ht : t ≤ 244) :
    t ≠ closureTag ∧ t ≠ arrayTag ∧ t ≠ sarrayTag ∧ t ≠ stringTag ∧ t ≠ mpzTag := by
  unfold closureTag arrayTag sarrayTag stringTag mpzTag
  omega

@[local framecalc] private theorem fc_lcnfObjMem_ctor (o : LcnfObj) (htag : o.tag ≤ 244) :
    lcnfObjMem o =
      (cell64 o.addr o.header ⋆ array64 (o.addr + 8#64) o.fields ⋆
        bytes (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length)) o.scalarData ⋆
        region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
          (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tag_ne_special htag
  simp only [lcnfObjMem, h1, h2, h3, h4, h5, ↓reduceIte]

theorem lcnfObjMem_load_field {o : LcnfObj} {i : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (htag : o.tag ≤ 244) (hi : i < o.fields.length) (hm : (lcnfObjMem o ⋆ F) m) :
    loadVal m i64 (o.addr + BitVec.ofNat 64 (8 + 8 * i)) = some (o.fields[i]'hi) := by
  have hm' : m =*> cell64 (o.addr + BitVec.ofNat 64 (8 + 8 * i)) (o.fields[i]'hi) := by
    framecalc
  exact loadVal_cell64 hm'.choose_spec

theorem lcnfObjMem_load_scalar {o : LcnfObj} {bOff w : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : o.Wf) (htag : o.tag ≤ 244)
    (hoff : bOff + (w + 7) / 8 ≤ o.scalarData.length) (hm : (lcnfObjMem o ⋆ F) m) :
    loadVal m (.bits w) (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + bOff)) =
      some (readBitsLE w o.scalarData bOff) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tag_ne_special htag
  have hspec := hwf.2.2.2.2.2.2.2.2.2
  simp only [h1, h2, h3, h4, h5, ↓reduceIte] at hspec
  have hlen : o.scalarData.length ≤ 2 ^ 64 := by have := hwf.2.2.2.1; omega
  have hm' : m =*> Eq ((Int.toBytes (Ty.bits w).bytes
      (readNatLE o.scalarData bOff ((w + 7) / 8) : Int)).At
      (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + bOff))) := by
    rw [show (Ty.bits w).bytes = (w + 7) / 8 from rfl,
      toBytes_readNatLE _ o.scalarData bOff hoff]
    framecalc
  have hld := loadVal_toBytes_bits (n := w) (by change (w + 7) / 8 ≤ 2 ^ 64; omega)
    hm'.choose_spec
  simpa [readBitsLE, BitVec.ofInt_natCast] using hld

theorem lcnfObj_withRc_self (o : LcnfObj) : o.withRc o.rc = o := rfl

theorem lcnfHeap_disj_of_cell64 {p v : BitVec 64} {objs : List LcnfObj} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (cell64 p v ⋆ lcnfHeap objs ⋆ F) m) :
    ∀ o ∈ objs, o.addr ≠ p := by
  intro o ho heq
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ho
  rw [lcnfHeap_focus objs hidx, lcnfObjMem_eq_header_body, heq] at hm
  have hm' : ∃ R', ((cell64 p v ⋆ emp) ⋆ (cell64 p objs[idx].header ⋆ R')) m := by framecalc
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
  obtain ⟨h1, h2, h3, h4, h5⟩ := tag_ne_special hcidx
  let obj : LcnfObj :=
    { addr := p, rc := 1#32, csSz := ci.byteSize, other := ci.size, tag := ci.cidx,
      fields := vs, scalarData := scal }
  have hmod : ci.byteSize % 8 = 0 := by unfold LcCtor.byteSize; omega
  have htb : obj.totalBytes = ci.byteSize := by
    simp only [obj, LcnfObj.totalBytes, h2, h3, h4, h5, ↓reduceIte]
  have hbound : 8 + 8 * vs.length + scal.length ≤ ci.byteSize := by
    unfold LcCtor.byteSize at *
    omega
  have hrc0 : (0 : Int) ≤ (1#32 : BitVec 32).toInt := by decide
  have htagLt : ci.cidx < 256 := by omega
  have hmin' : rtMinObjBytes ≤ obj.totalBytes := by rw [htb]; exact hmin
  have hmax' : obj.totalBytes < rtMaxObjBytes := by
    rw [htb]; unfold rtMaxObjBytes; omega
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
  obtain ⟨h1, h2, h3, h4, h5⟩ := tag_ne_special (by decide : 0 ≤ 244)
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
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have halign : align8 sz = sz := by unfold align8; omega
  let scrFrame : Mem 64 → Prop :=
    cell64 (rt + 33672#64) σ.scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
    array64 σ.scr σ.scrLimbs ⋆
    lcnfHeap σ.objs ⋆ R
  have hmRt : (rtC0Inv rt σ.st ⋆ scrFrame) mem := by
    rw [hstate_mem_unfold] at hm
    dsimp only [scrFrame]; framecalc
  let P : Post [i64] := fun (p, ()) m1 =>
    ∃ st' : RtC0State,
      p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ st'.PreservesMeta σ.st ∧ st'.rem ≤ σ.st.rem ∧
      σ.st.rem - sz ≤ st'.rem ∧ (rtC0Inv rt st' ⋆ region p sz ⋆ scrFrame) m1
  let E : XPost := fun _ _ _ _ => False
  have hspec : lcnfAllocRemSpec (rt, BitVec.ofNat 64 sz, ()) mem P E := by
    refine ⟨σ.st, scrFrame, by rw [hszNat]; omega,
      by rw [hszNat, halign]; exact hszLo,
      by rw [hszNat, halign]; unfold rtMaxObjBytes; omega,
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
    have : 16 ≤ sz := by simpa [rtMinObjBytes] using hszLo
    framecalc
  obtain ⟨v0, hmCell'⟩ := hmCell
  have hdisj : ∀ o ∈ σ.objs, o.addr ≠ p := by
    have hmHeap : ∃ F, (cell64 p v0 ⋆ lcnfHeap σ.objs ⋆ F) m1 := by
      dsimp only [scrFrame] at hmCell'; framecalc using hmCell'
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
    framecalc using hst2
  exact hk p st' rp ek2 ρ2 nk _ hp0 hp8 hdisj hpm hremLe hremLo (by omega)
    (hinv_of_preservesMeta hinv hpm) hmPost hek2
    (argIdsBelow_mono (by omega) hrp) ((hagr2.mono (Nat.le_succ n)).trans hagr1)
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
      exact hk e ρ n mem (Nat.le_refl n) hrun (VEnvAgreeBelow.refl n ρ) (by framecalc)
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
    have hmCell : ∃ v0 : BitVec 64, (cell64 (p + BitVec.ofNat 64 off) v0 ⋆
        (region (p + BitVec.ofNat 64 (off + 8)) (8 * vs'.length) ⋆ F)) mem := by
      framecalc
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
      framecalc using hst2
    refine ih (off + 8) vs' (cell64 (p + BitVec.ofNat 64 off) v ⋆ F) nk1 ek1 ρ1 _
      (Nat.succ.inj hlen) (by simp at hfit; omega) hek1 ((hagr1.eval hnp).trans hp)
      (argIdsBelow_mono hn1 hnp) hids1 hevs1 hm1 ?_
    intro ek2 ρ2 nk2 m' hn2 hek2 hagr2 hmArr
    exact hk ek2 ρ2 nk2 m' (Nat.le_trans hn1 hn2) hek2 ((hagr2.mono hn1).trans hagr1)
      (by framecalc)

private theorem testBit_add_mul_pow (a b k i : Nat) (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  have hkpos : 0 < 2 ^ k := Nat.two_pow_pos k
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hsplit : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
    have hmul : b * 2 ^ k = (b * 2 ^ (k - i)) * 2 ^ i := by
      rw [hsplit, Nat.mul_comm (2 ^ i), Nat.mul_assoc]
    have h1 : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
      rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have hpow2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      have hk1 : k - i = (k - i - 1) + 1 := by omega
      rw [congrArg (fun x => 2 ^ x) hk1, Nat.pow_succ, Nat.mul_comm]
    have heven : (b * 2 ^ (k - i)) % 2 = 0 := by
      rw [hpow2, Nat.mul_left_comm, Nat.mul_mod_right]
    have h2 : (a / 2 ^ i + b * 2 ^ (k - i)) % 2 = (a / 2 ^ i) % 2 := by omega
    simp [h1, h2]
  · simp only [hi, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_not_lt hi)]
    have hdiv : (a + b * 2 ^ k) / 2 ^ k = b := by
      rw [Nat.add_mul_div_right _ _ hkpos, Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv]

theorem lcnfObj_ctor_header_eq (ci : LcCtor) (vs : List (BitVec 64)) (scal : List UInt8)
    (_hcidx : ci.cidx ≤ 244) (hsz : ci.size < 256) (hmax : ci.byteSize < 65536) :
    BitVec.ofNat 64 ci.header =
      ({ addr := 0#64, rc := 1#32, csSz := ci.byteSize, other := ci.size, tag := ci.cidx,
          fields := vs, scalarData := scal } : LcnfObj).header := by
  unfold LcCtor.header LcnfObj.header
  apply BitVec.eq_of_getLsbD_eq
  intro i
  by_cases hi : i < 64
  · simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi,
      decide_true, Bool.true_and]
    have h48 : 1 + ci.byteSize * 2 ^ 32 < 2 ^ 48 := by omega
    have h56 : 1 + ci.byteSize * 2 ^ 32 + ci.size * 2 ^ 48 < 2 ^ 56 := by omega
    have h32 : 1 < 2 ^ 32 := by decide
    have hsum : 1 + ci.byteSize * 2 ^ 32 + ci.size * 2 ^ 48 + ci.cidx * 2 ^ 56 =
        (1 + ci.byteSize * 2 ^ 32 + ci.size * 2 ^ 48) + ci.cidx * 2 ^ 56 := by omega
    rw [hsum, testBit_add_mul_pow _ _ 56 i h56]
    by_cases hi56 : i < 56
    · have hsum2 : 1 + ci.byteSize * 2 ^ 32 + ci.size * 2 ^ 48 =
          (1 + ci.byteSize * 2 ^ 32) + ci.size * 2 ^ 48 := rfl
      rw [ite_eq_left hi56, hsum2, testBit_add_mul_pow _ _ 48 i h48]
      by_cases hi48 : i < 48
      · rw [ite_eq_left hi48, testBit_add_mul_pow 1 ci.byteSize 32 i h32]
        by_cases hi32 : i < 32
        · simp [hi32, hi48, hi56]
        · have hbi : (1 : Nat).testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (1 : Nat) < 2 ^ 32)
              (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
          have hrc : (1#32 : BitVec 32).toNat.testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
              (by decide : (1#32 : BitVec 32).toNat < 2 ^ 32)
              (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
          simp [hi32, hi48, hi56, show i - 32 < 64 by omega, hbi]
      · have hbi : (1 : Nat).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (1 : Nat) < 2 ^ 48)
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        have hcs : ci.byteSize.testBit (i - 32) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : ci.byteSize < 2 ^ 16)
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        simp [hi48, hi56, show ¬(i < 32) by omega, show i - 32 < 64 by omega,
          show i - 48 < 64 by omega, hbi, hcs]
    · have hbi : (1 : Nat).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (1 : Nat) < 2 ^ 56)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      have hcs : ci.byteSize.testBit (i - 32) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : ci.byteSize < 2 ^ 16)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      have hszb : ci.size.testBit (i - 48) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : ci.size < 2 ^ 8)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      simp [hi56, show ¬(i < 32) by omega, show ¬(i < 48) by omega,
        show i - 32 < 64 by omega, show i - 48 < 64 by omega, show i - 56 < 64 by omega,
        hbi, hcs, hszb]
  · simp [getLsbD_ge_width _ (by omega : 64 ≤ i)]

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
  have hmod : ci.byteSize % 8 = 0 := by unfold LcCtor.byteSize; omega
  refine allocObj_wp hΓ hrun hrt hmin hmax hmod hcan hinv hm ?_
  intro p st' rp ek1 ρ1 nr1 m1 hp0 hp8 hdisj hpm hremLe hremLo hnr1 hinv1 hm1 hek1 hrp1 hagr1 hrpEv1
  have hbound : 8 + 8 * vs.length + (8 * ci.usize + ci.ssize) ≤ ci.byteSize := by
    unfold LcCtor.byteSize at *; rw [hciSz]; omega
  have hvsIds1 : ∀ a ∈ vsArgs, argIdsBelow a nr1 :=
    fun a ha => argIdsBelow_mono (by omega) (hvsIds a ha)
  have hvsEvs1 : ∀ pr ∈ vsArgs.zip vs, LArg.eval ρ1 i64 pr.1 = some pr.2 := fun pr hpr =>
    (hagr1.eval (hvsIds pr.1 (List.of_mem_zip hpr).1)).trans (hvsEvs pr hpr)
  let σMid : HState := { st := st', objs := σ.objs, scr := σ.scr, scrLimbs := σ.scrLimbs }
  have hm1' : (region (p + BitVec.ofNat 64 8) (8 * vs.length) ⋆
      (cell64 p (BitVec.ofNat 64 ci.header) ⋆
        region (p + BitVec.ofNat 64 (8 + 8 * vs.length)) (ci.byteSize - (8 + 8 * vs.length)) ⋆
        σMid.mem rt ⋆ R)) m1 := by
    dsimp only [σMid] at hm1 ⊢; framecalc using hm1
  refine storeFields_wp 8 vsArgs vs _ nr1 _ ρ1 m1 hvsLen (by omega) hek1 hrpEv1 hrp1
    hvsIds1 hvsEvs1 hm1' ?_
  intro ek2 ρ2 nr2 m2 hnr2 hek2 hagr2 hm2
  have hmScal : ∃ scal : List UInt8, scal.length = 8 * ci.usize + ci.ssize ∧
      (bytes (p + BitVec.ofNat 64 (8 + 8 * vs.length)) scal ⋆
        region (p + BitVec.ofNat 64 (8 + 8 * vs.length + (8 * ci.usize + ci.ssize)))
          (ci.byteSize - (8 + 8 * vs.length + (8 * ci.usize + ci.ssize))) ⋆
        cell64 p (BitVec.ofNat 64 ci.header) ⋆
        array64 (p + 8#64) vs ⋆ σMid.mem rt ⋆ R) m2 := by
    framecalc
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
    framecalc using hmBytes
  exact hk p st' scal rp ek2 ρ2 nr2 m2 hp0 hp8 hdisj hpm hremLe hremLo hscal
    (by omega) hinv1 hmObj hek2 (argIdsBelow_mono hnr2 hrp1) ((hagr2.mono (by omega)).trans hagr1)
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
    dsimp only [σMid] at hm1 ⊢; framecalc using hm1
  obtain ⟨v0, hm8⟩ := hm8
  obtain ⟨hok, hst2⟩ := store_cell64 vx hm8
  have hnx1 : argIdsBelow xArg nr1 := argIdsBelow_mono (by omega) hnx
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
    obtain ⟨t1, t2, t3, t4, t5⟩ := tag_ne_special (by decide : 0 ≤ 244)
    rw [show p + BitVec.ofNat 64 8 = p + 8#64 from rfl]
    simp only [σ', HState.mem, lcnfHeap, lcnfObjMem, newObj, t1, t2, t3, t4, t5, ↓reduceIte,
      ← hhdr, bytes_writeNatLE8_eq_cell64]
    simp only [σMid, HState.mem] at hst2
    framecalc using hst2
  exact hk p st' rp ek2 ρ2 nr2 _ hp0 hp8 hdisj hpm hremLe hremLo (by omega) hinv1 hmPost
    hek2 (argIdsBelow_mono hnr2 hrp1) ((hagr2.mono (by omega)).trans hagr1)
    ((hagr2.eval hrp1).trans hrpEv1)

/-! ## 3. `extra_args` Spilling & Full `callFn` Simulation (`> regArgs`) -/

private theorem toBytes_take_le' : ∀ {b m : Nat} (v : Int),
    b ≤ m → (Int.toBytes m v).take b = Int.toBytes b v
  | 0, _, _, _ => by simp [Int.toBytes]
  | b + 1, m + 1, v, h => by
    simp only [Int.toBytes, List.take_succ_cons]
    congr 1
    exact toBytes_take_le' (v / 256) (by omega)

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
      rw [show 8 * (k + 1) = 8 * k + 8 by omega, Int.pow_add]; rfl
    rw [hpow, Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd : (2 : Int) ^ (8 * k) ∣ Int.ofBytes bs - Int.ofBytes (bs.take k) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (ofBytes_take_mod' k bs))
    obtain ⟨q, hq⟩ := hdvd
    have hsub : Int.ofBytes bs * 256 + ↑b.toNat - (Int.ofBytes (bs.take k) * 256 + ↑b.toNat) =
        ((2 : Int) ^ (8 * k) * 256) * q := by
      calc Int.ofBytes bs * 256 + ↑b.toNat - (Int.ofBytes (bs.take k) * 256 + ↑b.toNat)
          = (Int.ofBytes bs - Int.ofBytes (bs.take k)) * 256 := by omega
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
    simp only [Int.toBytes_length, List.length_drop, bs0]; omega
  have heq0 : cell64 a v0 =
      (Eq ((Int.toBytes b v0.toInt).At a) ⋆
        Eq ((bs0.drop b).At (a + BitVec.ofNat 64 b))) := by
    change Eq (bs0.At a) = _
    conv => lhs; rw [hsplit]
    have ha := Mem.At_append_sep (Int.toBytes b v0.toInt) (bs0.drop b) a hlen0
    simpa [Int.toBytes_length] using ha
  have hm' : (Eq ((Int.toBytes b v0.toInt).At a) ⋆
      (Eq ((bs0.drop b).At (a + BitVec.ofNat 64 b)) ⋆ R)) m := by
    rw [heq0] at h; exact sep_cast h (by ac_rfl)
  obtain ⟨hok, hst⟩ := store_toBytes_bits (n := w) v hw_eq (by omega) hm'
  let bs' := Int.toBytes b (v.toNat : Int) ++ bs0.drop b
  have hbs'_len : bs'.length = 8 := by
    simp [bs', bs0, Int.toBytes_length, List.length_drop]; omega
  let v' : BitVec 64 := BitVec.ofInt 64 (Int.ofBytes bs')
  have hv'_bytes : Int.toBytes 8 v'.toInt = bs' := by
    dsimp only [v']
    rw [toBytes_ofInt_eq' 8, ← hbs'_len, Int.toBytes_ofBytes_all]
  have hlen' : (Int.toBytes b (v.toNat : Int)).length + (bs0.drop b).length ≤ 2 ^ 64 := by
    simp only [Int.toBytes_length, List.length_drop, bs0]; omega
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
  exact sep_cast hst (by ac_rfl)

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
        extraArgs'[j]'(by omega) = σ.st.extraArgs[j]'(by rw [σ.st.extraLen]; exact hj)) ∧
      extraArgs'[i]'(by omega) = v' ∧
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
    exact sep_cast hm (by dsimp only [restFrame]; ac_rfl)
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
      exact sep_cast hmArr (by dsimp only [σ', restFrame]; ac_rfl)
    exact hmFin

private theorem evalArgs_cons_split {ρ : Frontend.C0.VEnv} {t : Ty} {ts : List Ty}
    {a : LArg} {as : List LArg} {x : Val t} {xs : Tup Val ts}
    (h : evalArgs ρ (t :: ts) (a :: as) = some (x, xs)) :
    LArg.eval ρ t a = some x ∧ evalArgs ρ ts as = some xs := by
  unfold evalArgs at h
  cases ha : LArg.eval ρ t a with
  | none => rw [ha] at h; cases h
  | some v =>
    cases has : evalArgs ρ ts as with
    | none => rw [ha, has] at h; cases h
    | some vs => rw [ha, has] at h; cases h; exact ⟨rfl, rfl⟩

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
          extraArgs'[j]'(by rw [hlen']; omega) =
            σ.st.extraArgs[j]'(by rw [σ.st.extraLen]; omega)) →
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
      evalArgs_cons_split (t := Ty.bits w) (ts := rest.map Prod.snd) hev
    have haId : argIdsBelow a n := hids (a, Ty.bits w) List.mem_cons_self
    have hi : i < rtExtraSlots := by simp at hlen; omega
    obtain ⟨v', extraArgs1, hlen1, hsw, hok, hother1, hself1, hm1⟩ :=
      spill_cell64_state (R := R) hi v hw hm
    let σ1 : HState := { σ with st := { σ.st with extraArgs := extraArgs1, extraLen := hlen1 } }
    have hinv1 : HInv rt σ1 := hinv.withExtraArgs extraArgs1 hlen1
    dsimp only [spillExtras] at hrun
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
      hrtId1 hrtEv1 hids1 hws1 (by simp at hlen ⊢; omega) hrestEv1 hinv1 hm1 ?_
    intro extraArgs2 hlen2 ek2 ρ2 nk m2 hnk hrun2 hagr2 hlt2 hsp2 hinv2 hm2
    have hagr0 : VEnvAgreeBelow n ρ2 ρ := (hagr2.mono hn1).trans hagr1
    have hlt0 : ∀ j (hj : j < i),
        extraArgs2[j]'(by rw [hlen2]; omega) =
          σ.st.extraArgs[j]'(by rw [σ.st.extraLen]; omega) := by
      intro j hj
      have hj1 := hlt2 j (Nat.lt_succ_of_lt hj)
      have hjne := hother1 j (by omega) (by omega)
      exact hj1.trans hjne
    have hi2 : extraArgs2[i]'(by rw [hlen2]; omega) = v' :=
      (hlt2 i (Nat.lt_succ_self i)).trans hself1
    have hdrop2 : extraArgs2.drop i =
        (extraArgs2[i]'(by rw [hlen2]; omega)) :: extraArgs2.drop (i + 1) :=
      List.drop_eq_getElem_cons (by rw [hlen2]; omega)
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
    obtain ⟨ha, has⟩ := evalArgs_cons_split h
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

private theorem wordsOfTup_cast_eq {ts₁ ts₂ : List Ty} (ht : ts₁ = ts₂) (xs : Tup Val ts₁) :
    wordsOfTup (ht ▸ xs) = wordsOfTup xs := by
  subst ht; rfl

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
  have hnot : ¬ (args.length > regArgs + rtExtraSlots) := by omega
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
    rw [List.length_drop]; omega
  refine spillExtras_wp 0 (args.drop regArgs)
    (call1 sym (i64 :: (args.take regArgs).map Prod.snd) ret
      (rtArg :: (args.take regArgs).map Prod.fst) k)
    n n' e ρ J σ mem spXs hrun hrtId hrt hdropIds hdropWs hdropLen hspEv hinv hm ?_
  intro extraArgs' hlen' ek ρ1 nk m_call hnk hek hagr1 _ hspWords hinv1 hm1
  have hwsFin : wordsOfTup xs =
      wordsOfTup regXs ++ spilledWords extraArgs' ((args.drop regArgs).map Prod.snd) := by
    rw [← wordsOfTup_cast_eq h1.symm xs, hwsEq]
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
  exact hkCall r ek2 (nk + 1) (ρ1.set nk ret rv) rv m2 (by omega) hek2 hrId hP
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
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, limbsVal_map_natToLimbs (n / 2 ^ 64)]
    omega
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
  · have hlt : n < 2 ^ 64 := by omega
    have he : natToLimbs (n / 2 ^ 64) = [] := by rw [hdiv, natToLimbs.eq_1]; simp
    simp only [he, List.map_nil, List.getLast!]
    intro heq
    have h0 := congrArg BitVec.toNat heq
    change (BitVec.ofNat 64 (n % 2 ^ 64)).toNat = 0 at h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h0
    omega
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
    (hlen1 : 1 ≤ limbs.length) (hlenMax : limbs.length ≤ mpzMaxLimbs) :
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
  have hmin : rtMinObjBytes ≤ obj.totalBytes := by rw [htb]; unfold rtMinObjBytes; omega
  have hhi : obj.totalBytes < rtMaxObjBytes := by rw [htb]; unfold rtMaxObjBytes; omega
  have hmod : obj.totalBytes % 8 = 0 := by rw [htb]; omega
  refine ⟨hp0, hp8, hrc, by dsimp [obj]; split <;> omega, by dsimp [obj]; decide,
    by simp [mpzTag], hmin, hhi, hmod, ?_⟩
  change if mpzTag = closureTag then _ else if mpzTag = arrayTag then _ else
    if mpzTag = sarrayTag then _ else if mpzTag = stringTag then _ else
    if mpzTag = mpzTag then _ else _
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl]
  exact ⟨rfl, hlenMax, by dsimp [obj]; omega⟩

private theorem lcnfHeapClosed_mpz_cons {newObj : LcnfObj} {objs : List LcnfObj}
    (htag : newObj.tag = mpzTag) (hc : lcnfHeapClosed objs) :
    lcnfHeapClosed (newObj :: objs) := by
  intro o ho f hf hf8
  rcases List.mem_cons.mp ho with rfl | ho'
  · have hcf : LcnfObj.childFields o = [] := by
      unfold LcnfObj.childFields
      rw [htag]
      rw [ite_eq_right (by unfold mpzTag closureTag arrayTag; omega)]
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
        rw [ite_eq_right (by unfold mpzTag closureTag arrayTag; omega)]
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
        rw [ite_eq_right (by unfold mpzTag closureTag arrayTag; omega)]
      · exact absurd hoa (hdisj o ho')
    have hrest := markPersistRel_zip_eq (newObj :: objs) hchild0 objs rest hdisj hlen
      (fun pair hp => hmp.2.2.2.2 pair (by rw [hzip]; exact List.mem_cons_of_mem _ hp))
    rw [hxEq, hrest]

private theorem bind_mono' {α β : Type} {a : LM α} {b : α → LM β}
    (ha : LMMono a) (hb : ∀ x, LMMono (b x)) : LMMono (a >>= b) := by
  intro n res n' h
  rw [lm_bind_run] at h
  rcases h with ⟨x, n1, hx, hbx⟩
  exact Nat.le_trans (ha n x n1 hx) (hb x n1 res n' hbx)

private theorem pure_mono' {α : Type} (a : α) : LMMono (pure a : LM α) := by
  intro n r n' h
  rw [lm_pure_run] at h
  cases h
  exact Nat.le_refl n

private theorem readOnceCell_nat_mono (rt : LArg) (slot : Nat) (limbs : List LArg)
    (k : LArg → LM LExpr) (hk : ∀ r, LMMono (k r)) :
    LMMono (readOnceCell rt slot (fun done =>
      call1 "lcnf_nat_alloc" [i64, i64] i64 [rt, imm64 limbs.length] fun p =>
        storeFields p 16 limbs (done p)) k) := by
  unfold readOnceCell
  refine loadAt_mono fun _ => withJoin1_mono hk fun j => ?_
  refine bind_mono'
    (call1_mono (f := "lcnf_nat_alloc") (as := [i64, i64]) (b := i64)
      (args := [rt, imm64 limbs.length])
      (k := fun p => storeFields p 16 limbs
        (call0 "lcnf_mark_persistent" [i64, i64] [rt, p]
          (storeAt i64 p rt (rtGlobalsOff + 8 * slot) (pure (j p)))))
      (fun p => storeFields_mono 16 limbs
        (call0 "lcnf_mark_persistent" [i64, i64] [rt, p]
          (storeAt i64 p rt (rtGlobalsOff + 8 * slot) (pure (j p))))
        (call0_mono (storeAt_mono (pure_mono' _)))))
    (fun _ => cmpOp_mono (fun _ => pure_mono' _))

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
  have hpos : 0 < bigN := by omega
  have hlimbs1 : 1 ≤ (natToLimbs bigN).length := by
    cases h : natToLimbs bigN with
    | nil => exact absurd h (natToLimbs_pos_ne_nil hpos)
    | cons _ _ => simp
  have hmax1 : max 1 (natToLimbs bigN).length = (natToLimbs bigN).length := by omega
  have hslotLen : slot < σ.st.globals.length := by rw [σ.st.globalsLen]; exact hslot
  let g0 : BitVec 64 := σ.st.globals[slot]'hslotLen
  have hloadG : loadVal mem i64 (rt + BitVec.ofNat 64 (rtGlobalsOff + 8 * slot)) = some g0 := by
    rw [hstate_mem_unfold, rtC0Inv, globals_focus_cell64 rt σ.st hslotLen] at hm
    have hmCell : mem =*> cell64 (rt + BitVec.ofNat 64 (rtGlobalsOff + 8 * slot)) g0 := by
      framecalc
    exact loadVal_cell64 hmCell.choose_spec
  unfold readBigNatLit readOnceCell at hrun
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
    exact hk rv st' objs' r blk (ρ1.set (nr1 + 1) i64 rv) J' (nr1 + 2) n2 m1
      hcm hwc hleRem hlbRem hrep hoMem hor' (by omega) hblk hrId
      ((hagrJ.mono (by omega : n ≤ nr1)).trans hagr1)
      (hJagr.mono (by omega : n ≤ nr1))
      hrEv hinv' hm'
  · intro j body n2 J' hn2 hbody hJagr hjok
    rw [lm_bind_run] at hbody
    rcases hbody with ⟨initE, n3, hinit, hcmp⟩
    dsimp only at hinit
    simp only [List.length_map] at hinit
    have hn3 : n2 ≤ n3 :=
      (call1_mono (f := "lcnf_nat_alloc") (as := [i64, i64]) (b := i64)
        (args := [rtArg, imm64 (natToLimbs bigN).length])
        (k := fun p => storeFields p 16 ((natToLimbs bigN).map imm64)
          (call0 "lcnf_mark_persistent" [i64, i64] [rtArg, p]
            (storeAt i64 p rtArg (rtGlobalsOff + 8 * slot) (pure (j p)))))
        (fun p => storeFields_mono 16 ((natToLimbs bigN).map imm64)
          (call0 "lcnf_mark_persistent" [i64, i64] [rtArg, p]
            (storeAt i64 p rtArg (rtGlobalsOff + 8 * slot) (pure (j p))))
          (call0_mono (storeAt_mono (pure_mono' _))))) n2 initE n3 hinit
    refine jnz_cmpEq_wp hcmp hgEv ?_ ?_
    · intro ρ2 hagr2 hgZero
      have hrt2 : LArg.eval ρ2 i64 rtArg = some rt :=
        (hagr2.eval (argIdsBelow_mono (by omega) hrtId)).trans ((hagr1.eval hrtId).trans hrt)
      have hsigAlloc : ("lcnf_nat_alloc", [i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
      have hcan' : σ.st.hasFree (16 + 8 * max 1 (natToLimbs bigN).length) ∨
          16 + 8 * max 1 (natToLimbs bigN).length ≤ σ.st.rem := hcan
      have hlimbsFit : (BitVec.ofNat 64 (natToLimbs bigN).length).toNat ≤ mpzMaxLimbs := by
        have hlt : (natToLimbs bigN).length < 2 ^ 64 := by
          have hm : mpzMaxLimbs = 33554429 := rfl; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hlimbsMax
      have hlimbsEqNat : (BitVec.ofNat 64 (natToLimbs bigN).length).toNat =
          (natToLimbs bigN).length := by
        have hm : mpzMaxLimbs = 33554429 := rfl
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      let scrFrame : Mem 64 → Prop :=
        cell64 (rt + 33672#64) σ.scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
        array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R
      have hmRt : (rtC0Inv rt σ.st ⋆ scrFrame) mem := by
        rw [hstate_mem_unfold] at hm; dsimp only [scrFrame]; framecalc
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
          rw [hobj0Eq] at hm1'; dsimp only [scrFrame] at hm1'; framecalc using hm1'
        exact lcnfHeap_disj_of_cell64 hmCell
      have hlenEq : ((natToLimbs bigN).map imm64).length =
          ((natToLimbs bigN).map (BitVec.ofNat 64)).length := by simp
      have hfit8 : 8 * ((natToLimbs bigN).map (BitVec.ofNat 64)).length ≤ 2 ^ 64 := by
        have hm : mpzMaxLimbs = 33554429 := rfl
        simp only [List.length_map]; omega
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
          have hreg := array64_to_region (by
            have : mpzMaxLimbs = 33554429 := rfl
            simp [obj0]; omega) hml
          simpa [obj0] using hreg
        have hmArr : (array64 (p + 16#64) obj0.limbs ⋆
            (cell64 p obj1.header ⋆ cell64 (p + 8#64) obj1.mpzMeta ⋆
              rtC0Inv rt st1 ⋆ scrFrame)) m1 := by
          framecalc using hmObj
        exact sep_mono (fun _ h => harrReg _ h) hmArr
      refine storeFields_wp 16 ((natToLimbs bigN).map imm64)
          ((natToLimbs bigN).map (BitVec.ofNat 64)) _ (n2 + 1) ek2 _ m1
          hlenEq hfit8 hek2 hpEv hrpId hImmIds hImmEvs hmReg ?_
      intro ek3 ρ3 n4 m' hn4 hek3 hagr4 hmObj1
      have hrt4 : LArg.eval ρ3 i64 rtArg = some rt :=
        (hagr4.eval (argIdsBelow_mono (by omega) hrtId)).trans
          ((hagr3.eval (argIdsBelow_mono (by omega) hrtId)).trans hrt2)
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
          rw [ho2Eq]; ac_rfl
        rw [show lcnfHeap (obj1 :: σ.objs) = lcnfObjMem obj1 ⋆ lcnfHeap σ.objs from rfl]
        dsimp only [scrFrame, scrOnly] at hmObj1 ⊢
        rw [← ho2Eq']
        framecalc using hmObj1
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
        framecalc using hm2'
      obtain ⟨hokSt, hmSt⟩ := store_cell64 p hm2Focus
      have hrtId4 : argIdsBelow rtArg n4 := argIdsBelow_mono (by omega) hrtId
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
        refine ⟨hnewWf, rfl, rfl, ?_, ?_, ?_, ?_, ?_, by omega⟩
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
          dsimp only [st3]
          rw [hsetArr, ← hobjs2]
          framecalc using hmSt
        dsimp only [scrOnly] at hmArr
        dsimp only [largeFreeList]
        framecalc using hmArr
      have hinv3 : HInv rt { σ with st := st3, objs := newObj :: σ.objs } :=
        HInv.of_preservesCallMeta hinv hmeta3
      have hp5 : LArg.eval ρ5 i64 rp = some p := (hagr5.eval hrpId4).trans hp4
      refine hjok J' rp ρ5 _ p (JEnvAgreeBelow.refl _ J') hp5 ?_
      refine ⟨st3, newObj :: σ.objs, hmeta3, hwc3, by omega, by omega, hrep3,
        ⟨newObj, List.mem_cons_self .., rfl, hnewWf, rfl⟩, ?_, hinv3, hm3⟩
      refine Or.inr ⟨newObj, rfl, rfl, hnewWf, rfl, ?_, hdisj, hgZero, ?_⟩
      · unfold LcnfObj.childFields
        rw [ite_eq_right (by dsimp only [newObj, mpzTag, closureTag, arrayTag]; decide)]
      · simp [st3, hglobEq2]
    · intro ρ2 hagr2 hgNz
      obtain ⟨hrep, ho⟩ := hcell hslotLen hgNz
      have hgEv2 : LArg.eval ρ2 i64 gArg = some g0 :=
        (hagr2.eval (argIdsBelow_mono (by omega) hgId)).trans hgEv
      refine hjok J' gArg ρ2 mem g0 (JEnvAgreeBelow.refl _ J') hgEv2 ?_
      exact ⟨σ.st, σ.objs, RtC0State.PreservesCallMeta.refl σ.st, rfl, Nat.le_refl _,
        Nat.sub_le _ _, hrep, ho, Or.inl ⟨rfl, rfl⟩, hinv, hm⟩


end LeanQbe.T.LeanLCNF.Sem
