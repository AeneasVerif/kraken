/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.DerHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Helpers for `asym_check_v3_extensions` and X.509 Certificate Extractors
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

/-! ## 1. Pure Domain, Pointer-Arithmetic, & Step Helpers -/

public abbrev boolU8 (b : Bool) : BitVec 8 := if b then 1#8 else 0#8

public abbrev v3OptBoolStep (bs : List UInt8) : Option (Bool × List UInt8) :=
  match bs with
  | 0x01 :: _ =>
    match derGetTlv bs 0x01 with
    | some ([0xff], r) => some (true, r)
    | some ([0x00], r) => some (false, r)
    | _ => none
  | _ => some (false, bs)

public abbrev v3BcPlStep (st : X509ExtState) (ca : Bool) (bc1 : List UInt8) :
    Option X509ExtState :=
  if bc1.isEmpty then some { st with seenBc := true, bcCa := ca }
  else if !ca then none
  else match derGetTlv bc1 0x02 with
  | some (plBs, []) =>
    match parseDerUint64Sat plBs with
    | some pl =>
      some { st with seenBc := true, bcCa := true, hasPathlen := true, pathlen := pl }
    | none => none
  | _ => none

public abbrev v3BcStep (st : X509ExtState) (valBs : List UInt8) : Option X509ExtState :=
  if st.seenBc then none
  else match derGetTlv valBs 0x30 with
  | some (bc0, []) =>
    match v3OptBoolStep bc0 with
    | none => none
    | some (ca, bc1) => v3BcPlStep st ca bc1
  | _ => none

public abbrev v3KuOrOtherStep (st : X509ExtState) (oidBs valBs : List UInt8) (crit : Bool) :
    Option X509ExtState :=
  if oidBs == [0x55, 0x1d, 0x0f] then
    if st.seenKu then none
    else match derGetTlv valBs 0x03 with
    | some (kuBits, []) =>
      if !derBitstringValid kuBits || decide (kuBits.length < 2) then none
      else some { st with seenKu := true, kuByte1 := kuBits.getD 1 0 }
    | _ => none
  else
    let knownCrit := oidBs == [0x55, 0x1d, 0x11] || oidBs == [0x55, 0x1d, 0x25]
    if crit && !knownCrit then none else some st

public theorem pop_region_same_dom {p : BitVec 64} {n : Nat} {m m1 m2 : Mem 64}
    {H' : Mem 64 → Prop} (hm1 : (region p n ⋆ Eq m) m1) (hm2 : (H' ⋆ region p n) m2)
    (hdom : ∀ a, a ∈ m1 ↔ a ∈ m2) :
    ((fun m' => H' m' ∧ (∀ a, a ∈ m ↔ a ∈ m')) ⋆ region p n) m2 := by
  obtain ⟨r1, m0, hu1, hd1, hr1, rfl⟩ := sep_iff.mp hm1
  obtain ⟨m', r2, hu2, hd2, hm', hr2⟩ := sep_iff.mp hm2
  refine sep_iff.mpr ⟨m', r2, hu2, hd2, ⟨hm', fun a => ?_⟩, hr2⟩
  have hrEq : a ∈ r1 ↔ a ∈ r2 := region_same_dom hr1 hr2 a
  have hm1Iff : a ∈ m1 ↔ a ∈ r1 ∨ a ∈ m := by
    rw [← hu1, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  have hm2Iff : a ∈ m2 ↔ a ∈ m' ∨ a ∈ r2 := by
    rw [← hu2, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  constructor <;> intro ha
  · have hnr1 : a ∉ r1 := fun h => (mem_inter_empty_iff.mp hd1) a h ha
    have ha2 : a ∈ m2 := (hdom a).mp (hm1Iff.mpr (Or.inr ha))
    rcases hm2Iff.mp ha2 with h | h
    · exact h
    · exact absurd (hrEq.mpr h) hnr1
  · have hnr2 : a ∉ r2 := fun h => (mem_inter_empty_iff.mp hd2) a ha h
    have ha1 : a ∈ m1 := (hdom a).mpr (hm2Iff.mpr (Or.inl ha))
    rcases hm1Iff.mp ha1 with h | h
    · exact absurd (hrEq.mp h) hnr2
    · exact h

public theorem inter_ro_empty_of_sub {m1 m2 roMem : Mem 64}
    (hsub : ∀ a, a ∈ m1 → a ∈ m2) (h : m2.inter roMem = ∅) : m1.inter roMem = ∅ := by
  rw [mem_inter_empty_iff] at h ⊢
  intro k h1 h2; exact h k (hsub k h1) h2

public theorem x509Fbr_of_bytesReadable {ro : RoState} {m mCur : Mem 64} {p : BitVec 64}
    {bs : List UInt8} (hbr : BytesReadable ro m p bs)
    (hDisj : m.inter ro.mem = ∅ → mCur.inter ro.mem = ∅) :
    X509FrameBytesReadable ro mCur (Eq m) p bs := by
  rcases hbr with ⟨R', hm'⟩ | ⟨hdisj, R_ro, hro⟩
  · exact Or.inl fun mr hmr => hmr ▸ ⟨R', hm'⟩
  · exact Or.inr ⟨hDisj hdisj, R_ro, hro⟩

private theorem foldl_u8_lt (bs : List UInt8) (init : Nat) :
    bs.foldl (fun acc b => acc * 256 + b.toNat) init < (init + 1) * 256 ^ bs.length := by
  induction bs generalizing init with
  | nil => simp
  | cons b tl ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ']
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have h1 := ih (init * 256 + b.toNat)
    have h2 : (init * 256 + b.toNat + 1) * 256 ^ tl.length ≤
        (init + 1) * (256 * 256 ^ tl.length) := by
      have : init * 256 + b.toNat + 1 ≤ (init + 1) * 256 := by omega
      calc (init * 256 + b.toNat + 1) * 256 ^ tl.length
          ≤ ((init + 1) * 256) * 256 ^ tl.length := Nat.mul_le_mul_right _ this
        _ = (init + 1) * (256 * 256 ^ tl.length) := Nat.mul_assoc _ _ _
    omega

public theorem parseDerUint64Sat_lt {bs : List UInt8} {v : Nat}
    (h : parseDerUint64Sat bs = some v) : v < 2 ^ 64 := by
  unfold parseDerUint64Sat at h
  by_cases hv : (!derIntegerValid bs true) = true
  · simp [hv] at h
  · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
    let body := if (decide (bs.length > 1) && bs.getD 0 0 == 0x00) = true then bs.drop 1 else bs
    change (if decide (body.length > 8) = true then some (2 ^ 64 - 1)
      else some (body.foldl (fun acc b => acc * 256 + b.toNat) 0)) = some v at h
    by_cases hgt : decide (body.length > 8) = true
    · rw [ite_eq_left hgt] at h; cases h; decide
    · rw [ite_eq_right hgt] at h; cases h
      have hle : body.length ≤ 8 := by simp only [decide_eq_true_eq] at hgt; omega
      have hlt := foldl_u8_lt body 0
      have hpow : 256 ^ body.length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hle
      have h256 : 256 ^ 8 = 2 ^ 64 := by decide
      omega

public theorem bv8_zext32_ne0_iff (b : Bool) :
    (BitVec.setWidth 32 (boolU8 b) != 0#32) = b := by cases b <;> rfl

public theorem bv8_zext32_eq0_iff (b : Bool) :
    (BitVec.setWidth 32 (boolU8 b) == 0#32) = !b := by cases b <;> rfl

public theorem bv8_and_mask_eq0_iff (x m : UInt8) :
    (BitVec.setWidth 32 x.toBitVec &&& BitVec.setWidth 32 m.toBitVec == 0#32) =
      ((x &&& m) == 0) := by
  have hL : (BitVec.setWidth 32 x.toBitVec &&& BitVec.setWidth 32 m.toBitVec).toNat =
      (x &&& m).toNat := by
    rw [BitVec.toNat_and, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
      Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_and,
      UInt8.toNat_toBitVec, UInt8.toNat_toBitVec]
  by_cases h : (x &&& m) = 0
  · rw [h]; simp only [beq_self_eq_true]
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [hL, h]; rfl
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne]
    intro heq; apply h; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat heq; rw [hL] at this; exact this

/-! ## 2. `asym_oid_eq3`, Optional Unique ID, & Optional DER BOOLEAN Blocks -/

/-- Load `CBS` at `oidPtr`, pass to `asym_oid_eq3`, and branch on `rc != 0`. -/
public theorem wpRoInd_call_oid_ptr_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {oidPtr : BitVec 64} {b0 b1 b2 : BitVec 32}
    {oidCbs : CBS} {oidBs : List UInt8} {R : Mem 64 → Prop} {t e : Expr Val Cont rs}
    (hOid : Γ.Has "asym_oid_eq3" (asymOidEq3Spec ro))
    (hlen : oidBs.length = oidCbs.len.toNat)
    (hm : (Eq (oidCbs.At oidPtr) ⋆ R) m) (hbr : BytesReadable ro m oidCbs.data oidBs)
    (ht : oidBs = [UInt8.ofBitVec (b0.setWidth 8), UInt8.ofBitVec (b1.setWidth 8),
      UInt8.ofBitVec (b2.setWidth 8)] → wpRoInd ro Γ Ψ Q X t m)
    (he : oidBs ≠ [UInt8.ofBitVec (b0.setWidth 8), UInt8.ofBitVec (b1.setWidth 8),
      UInt8.ofBitVec (b2.setWidth 8)] → wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X
      (.load i64 (Arg.var oidPtr) fun lo =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var oidPtr, Arg.imm 8#64, ()) } fun hp =>
       .load i64 (Arg.var hp.fst) fun hi =>
       .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm b0, ()) } fun c0 =>
       .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm b1, ()) } fun c1 =>
       .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm b2, ()) } fun c2 =>
       .call (as := [i64, i64, i8, i8, i8]) (bs := [i32]) "asym_oid_eq3"
         (Arg.var lo, Arg.var hi, Arg.var c0.fst, Arg.var c1.fst, Arg.var c2.fst, ()) fun rc =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var rc.fst, Arg.imm 0#32, ()) } fun nz =>
       .jnz (Arg.var nz.fst) t e) m := by
  refine ⟨oidCbs.data, load_cbs_data_ro (p := oidPtr) hm,
    oidCbs.len, load_cbs_len_ro (p := oidPtr) hm, ?_⟩
  change wpRoInd ro Γ Ψ Q X
    (.call (as := [i64, i64, i8, i8, i8]) (bs := [i32]) "asym_oid_eq3"
      (Arg.var oidCbs.data, Arg.var oidCbs.len, Arg.var (b0.setWidth 8),
        Arg.var (b1.setWidth 8), Arg.var (b2.setWidth 8), ()) fun rc =>
     .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
             args := (Arg.var rc.fst, Arg.imm 0#32, ()) } fun nz =>
     .jnz (Arg.var nz.fst) t e) m
  refine wpRoInd_call_oid_eq3 hOid hlen hbr ?_
  by_cases hEq : oidBs = [UInt8.ofBitVec (b0.setWidth 8), UInt8.ofBitVec (b1.setWidth 8),
      UInt8.ofBitVec (b2.setWidth 8)]
  · rw [ite_eq_left hEq]; exact wpRoInd_jnz_ne0_1 (ht hEq)
  · rw [ite_eq_right hEq]; exact wpRoInd_jnz_ne0_0 (he hEq)

/-- Optional X.509 v2/v3 unique ID block (`tag32 = 0x81` or `0x82`). -/
public theorem wpRoInd_v3_opt_uid {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {pTbs : BitVec 64} {version : BitVec 8} {tag32 : BitVec 32}
    {tbs : CBS} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {J : Cont []} {dFail : Cont [i32]}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hBs : Γ.Has "asym_is_valid_bitstring" (asymIsValidBitstringSpec ro))
    (hpNe : pTbs ≠ 0#64) (htgFit : tag32.toNat < 256) (hbsLen : bs.length = tbs.len.toNat)
    (hm : (Eq (tbs.At pTbs) ⋆ R) m)
    (hNonEmpty : bs ≠ [] → x509NullReserved ro m ∧ tbs.data ≠ 0#64 ∧
      tbs.data.toNat + bs.length < 2 ^ 64 ∧ X509FrameBytesReadable ro m R tbs.data bs)
    (hFail : ∀ m', (region pTbs 16 ⋆ R) m' →
      (match bs with
       | b0 :: _ => b0 = UInt8.ofBitVec (tag32.setWidth 8) ∧
           (version.toNat < 1 ∨
            match derGetTlv bs (UInt8.ofBitVec (tag32.setWidth 8)) with
            | none => True
            | some (uid, _) => derBitstringValid uid = false)
       | [] => False) → dFail (0#32, ()) m')
    (hOk : ∀ (tbs' : CBS) (bs' : List UInt8) (m' : Mem 64),
      bs'.length = tbs'.len.toNat → (Eq (tbs'.At pTbs) ⋆ R) m' →
      (bs' ≠ [] → x509NullReserved ro m' ∧ tbs'.data ≠ 0#64 ∧
        tbs'.data.toNat + bs'.length < 2 ^ 64 ∧ X509FrameBytesReadable ro m' R tbs'.data bs') →
      (match bs with
       | b0 :: _ =>
         if b0 = UInt8.ofBitVec (tag32.setWidth 8) then
           1 ≤ version.toNat ∧ ∃ uid,
             derGetTlv bs (UInt8.ofBitVec (tag32.setWidth 8)) = some (uid, bs') ∧
             derBitstringValid uid = true
         else bs' = bs
       | [] => bs' = []) → J () m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pTbs, Arg.imm 8#64, ()) } fun lp =>
       .load i64 (Arg.var lp.fst) fun tl =>
       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
               args := (Arg.var tl, Arg.imm 0#64, ()) } fun gt0 =>
       .jnz (Arg.var gt0.fst)
         (.load i64 (Arg.var pTbs) fun td =>
          .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun z0 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var td, Arg.var z0.fst, ()) } fun a0 =>
          .load i8 (Arg.var a0.fst) fun b0 =>
          .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var b0, ()) } fun w0 =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var w0.fst, Arg.imm tag32, ()) } fun eqT =>
          .jnz (Arg.var eqT.fst)
            (.stackalloc 16 8 (ts := [i32, i32]) (fun pUid dUid =>
              .store (t := i64) (Arg.imm 0#64) (Arg.var pUid)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var pUid, Arg.imm 8#64, ()) } fun u1 =>
               .store (t := i64) (Arg.imm 0#64) (Arg.var u1.fst)
               (.let_ { sig := [i8], code := OpCode.zext 8 32,
                        args := (Arg.var version, ()) } fun vw =>
                .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                        args := (Arg.var vw.fst, Arg.imm 1#32, ()) } fun vlt =>
                .jnz (Arg.var vlt.fst) (.jump dUid (Arg.imm 1000#32, Arg.imm 0#32, ()))
                  (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                           args := (Arg.imm tag32, ()) } fun tg =>
                   .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                     (Arg.var pTbs, Arg.var tg.fst, Arg.var pUid, ()) fun r1 =>
                   .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                           args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
                   .jnz (Arg.var ok1.fst)
                     (.call (as := [i64]) (bs := [i32]) "asym_is_valid_bitstring"
                       (Arg.var pUid, ()) fun r2 =>
                      .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                              args := (Arg.var r2.fst, Arg.imm 0#32, ()) } fun ok2 =>
                      .jnz (Arg.var ok2.fst)
                        (.jump dUid (Arg.imm 0#32, Arg.imm 0#32, ()))
                        (.jump dUid (Arg.imm 1000#32, Arg.imm 0#32, ())))
                     (.jump dUid (Arg.imm 1000#32, Arg.imm 0#32, ())))))) fun r =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                     args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun isOk =>
             .jnz (Arg.var isOk.fst) (.jump J ()) (.jump dFail (Arg.var r.snd.fst, ())))
            (.jump J ()))
         (.jump J ())) m := by
  refine ⟨tbs.len, load_cbs_len_ro (p := pTbs) hm, ?_⟩
  cases bs with
  | nil =>
    have hl0 : tbs.len = 0#64 := BitVec.eq_of_toNat_eq (by rw [← hbsLen]; rfl)
    have hgt : (0#64 : BitVec 64).ult tbs.len = false := by rw [hl0]; rfl
    exact ⟨fun ht => absurd (hgt.symm.trans ht) (by decide), fun _ =>
      hOk tbs [] m hbsLen hm (fun h => absurd rfl h) rfl⟩
  | cons b0 bsRest =>
    obtain ⟨hNull, hdNe, hNoWrap, hfb⟩ := hNonEmpty (List.cons_ne_nil _ _)
    have hgt : (0#64 : BitVec 64).ult tbs.len = true := by
      simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
      rw [← hbsLen]; simp
    refine ⟨fun _ => ?_, fun hf => absurd (hgt.symm.trans hf) (by decide)⟩
    have hBr : BytesReadable ro m tbs.data (b0 :: bsRest) :=
      bytesReadable_of_frame (by fperm hm : (_ ⋆ R) m) hfb
    have hLd0 := load_byte_of_bytesReadable hBr (i := 0) (by simp) (hbsLen ▸ tbs.len.isLt)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLd0
    refine ⟨tbs.data, load_cbs_data_ro (p := pTbs) hm, b0.toBitVec, by
      dsimp only [Arg.val, lift2, i64]
      rw [Base.bv64_signExtend_zero, BitVec.add_zero]; exact hLd0, ?_⟩
    let tg := UInt8.ofBitVec (tag32.setWidth 8)
    by_cases hTag : b0 = tg
    · have hEq32 : (BitVec.setWidth 32 b0.toBitVec == tag32) = true := by
        rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
        rw [Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec, hTag]
        simp [tg, UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, Nat.mod_eq_of_lt htgFit]
      refine ⟨fun _ => ?_, fun hf => absurd (hEq32.symm.trans hf) (by decide)⟩
      refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pUid m1 hm1 hDisj1 hNull1 dUid hdUid => ?_
      obtain ⟨_, hpUidNe⟩ := hNull1 hNull
      have hm1S : (region pUid 16 ⋆ Eq (tbs.At pTbs) ⋆ R) m1 := by
        have h := sep_subst_eq_l (by fperm hm1) hm; fperm h
      have hfb1 : X509FrameBytesReadable ro m1 R tbs.data (b0 :: bsRest) :=
        frameBytesReadable_ro_inter hfb hDisj1
      have hRetFail : ∀ mF, (region pUid 16 ⋆ region pTbs 16 ⋆ R) mF →
          (version.toNat < 1 ∨ match derGetTlv (b0 :: bsRest) tg with
            | none => True | some (uid, _) => derBitstringValid uid = false) →
          dUid (1000#32, 0#32, ()) mF := fun mF hmF hWhy =>
        hdUid (1000#32, 0#32, ()) mF (region pTbs 16 ⋆ R) (by fperm hmF) fun m' hm' =>
          ⟨fun ht => absurd ht (by decide), fun _ => hFail m' hm' ⟨hTag, hWhy⟩⟩
      by_cases hv : version.toNat < 1
      · have hUlt : (BitVec.setWidth 32 version).ult 1#32 = true := by
          simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
            show (1#32 : BitVec 32).toNat = 1 from rfl, decide_eq_true_eq]; exact hv
        exact ⟨fun _ => hRetFail m1
            (by have r := cbs_At_to_region (p := pTbs) (by fperm hm1S); fperm r) (Or.inl hv),
          fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
      have hUltF : (BitVec.setWidth 32 version).ult 1#32 = false := by
        simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
          show (1#32 : BitVec 32).toNat = 1 from rfl, decide_eq_false_iff_not]; exact hv
      refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
      refine wpRoInd_call_der_u32_jnz hDer hpNe hpUidNe hdNe hbsLen
        (by fperm hm1S) hfb1 ?_ ?_
      · intro hNone
        exact hRetFail m1 (by have r := cbs_At_to_region (p := pTbs) (by fperm hm1S); fperm r)
          (Or.inr (by rw [hNone]; trivial))
      · intro uid rem m2 hD hhdr hsum _ _ hm2 hdom2 hfbRem hfbUid
        let hdr := (b0 :: bsRest).length - (uid.length + rem.length)
        let tbs' : CBS :=
          { data := tbs.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 uid.length
            len := BitVec.ofNat 64 rem.length }
        let cUid : CBS :=
          { data := tbs.data + BitVec.ofNat 64 hdr, len := BitVec.ofNat 64 uid.length }
        have hUidLen : uid.length = cUid.len.toNat := by
          simp [cUid, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := tbs.len.isLt; omega : uid.length < 2 ^ 64)]
        have hRemLen : rem.length = tbs'.len.toNat := by
          simp [tbs', BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := tbs.len.isLt; omega : rem.length < 2 ^ 64)]
        have hBrUid : BytesReadable ro m2 cUid.data uid :=
          bytesReadable_of_frame (by fperm hm2 : (_ ⋆ R) m2) hfbUid
        refine wpRoInd_call_is_valid_bitstring hBs hpUidNe hUidLen (by fperm hm2) hBrUid ?_
        cases hVal : derBitstringValid uid
        · refine wpRoInd_jnz_ne0_0 (hRetFail m2 ?_ (Or.inr (by rw [hD]; exact hVal)))
          have r1 := cbs_At_to_region (p := pUid) (by fperm hm2)
          have r2 := cbs_At_to_region (p := pTbs) (by fperm r1); fperm r2
        · refine wpRoInd_jnz_ne0_1 ?_
          have hm2Pop := pop_region_same_dom hm1
            (by have r := cbs_At_to_region (p := pUid) (by fperm hm2); fperm r :
              ((Eq (tbs'.At pTbs) ⋆ R) ⋆ region pUid 16) m2) hdom2
          refine hdUid (0#32, 0#32, ()) m2 _ hm2Pop fun m' ⟨hm', hdom'⟩ =>
            ⟨fun _ => hOk tbs' rem m' hRemLen hm' (fun _ => ?_)
              (by dsimp only; rw [ite_eq_left hTag]; exact ⟨by omega, uid, hD, hVal⟩),
             fun hf => absurd hf (by decide)⟩
          have hD' : tbs'.data = tbs.data + BitVec.ofNat 64 (hdr + uid.length) := by
            simp only [tbs', BitVec.ofNat_add, BitVec.add_assoc]
          have hDisj' : m2.inter ro.mem = ∅ → m'.inter ro.mem = ∅ :=
            inter_ro_empty_of_sub fun a ha =>
              (hdom2 a).mp (mem_of_sep_eq_l (by fperm hm1 : (Eq m ⋆ region pUid 16) m1)
                ((hdom' a).mpr ha))
          exact ⟨nullReserved_of_same_dom hdom' hNull,
            hD' ▸ ptr_add_ne_zero hdNe hNoWrap (by omega),
            by rw [hD']; exact ptr_add_no_wrap hNoWrap (by omega),
            frameBytesReadable_ro_inter hfbRem hDisj'⟩
    · have hNe32 : (BitVec.setWidth 32 b0.toBitVec == tag32) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; apply hTag
        have := congrArg BitVec.toNat heq
        rw [Base.bv_zext_toNat (m := 8) (n := 32) (by decide), UInt8.toNat_toBitVec] at this
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        simp [tg, BitVec.toNat_setWidth, Nat.mod_eq_of_lt htgFit, this]
      exact ⟨fun ht => absurd (hNe32.symm.trans ht) (by decide), fun _ =>
        hOk tbs (b0 :: bsRest) m hbsLen hm hNonEmpty (by dsimp only; rw [ite_eq_right hTag])⟩

/-- Optional DER `BOOLEAN` (`0x01`, strict `0x00`/`0xff`) parser reused for `crit` & `bc_ca`.
Parameterized by a sub-frame `F` (`(Eq (cbs.At pCbs) ⋆ Rest ⋆ F) m`) so `X509FrameBytesReadable`
is preserved directly against `F`. -/
public theorem wpRoInd_v3_opt_bool {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {pCbs : BitVec 64} {cbs : CBS} {bs : List UInt8}
    {Rest F : Mem 64 → Prop} {m : Mem 64} {J : Cont [i8]} {kFail : Val i32 → Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hpNe : pCbs ≠ 0#64) (hNull : x509NullReserved ro m)
    (hdNe : cbs.data ≠ 0#64) (hNoWrap : cbs.data.toNat + bs.length < 2 ^ 64)
    (hbsLen : bs.length = cbs.len.toNat)
    (hm : (Eq (cbs.At pCbs) ⋆ Rest ⋆ F) m) (hfb : X509FrameBytesReadable ro m F cbs.data bs)
    (hFail : ∀ m', (region pCbs 16 ⋆ Rest ⋆ F) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      v3OptBoolStep bs = none → wpRoInd ro Γ Ψ Q X (kFail 0#32) m')
    (hOk : ∀ (flag : Bool) (cbs' : CBS) (bs' : List UInt8) (m' : Mem 64),
      bs'.length = cbs'.len.toNat → (Eq (cbs'.At pCbs) ⋆ Rest ⋆ F) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      cbs'.data ≠ 0#64 → cbs'.data.toNat + bs'.length < 2 ^ 64 →
      X509FrameBytesReadable ro m' F cbs'.data bs' →
      v3OptBoolStep bs = some (flag, bs') → J (boolU8 flag, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pCbs, Arg.imm 8#64, ()) } fun lp =>
       .load i64 (Arg.var lp.fst) fun cl =>
       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
               args := (Arg.var cl, Arg.imm 0#64, ()) } fun gt0 =>
       .jnz (Arg.var gt0.fst)
         (.load i64 (Arg.var pCbs) fun cd =>
          .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun z0 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var cd, Arg.var z0.fst, ()) } fun a0 =>
          .load i8 (Arg.var a0.fst) fun b0 =>
          .let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var b0, ()) } fun w0 =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var w0.fst, Arg.imm 1#32, ()) } fun eq1 =>
          .jnz (Arg.var eq1.fst)
            (.stackalloc 16 8 (ts := [i32, i8, i32]) (fun pB dB =>
              .store (t := i64) (Arg.imm 0#64) (Arg.var pB)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var pB, Arg.imm 8#64, ()) } fun u1 =>
               .store (t := i64) (Arg.imm 0#64) (Arg.var u1.fst)
               (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                        args := (Arg.imm 1#32, ()) } fun tg =>
                .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                  (Arg.var pCbs, Arg.var tg.fst, Arg.var pB, ()) fun r1 =>
                .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                        args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
                .jnz (Arg.var ok1.fst)
                  (.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var pB, Arg.imm 8#64, ()) } fun blp =>
                   .load i64 (Arg.var blp.fst) fun bl =>
                   .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                           args := (Arg.var bl, Arg.imm 1#64, ()) } fun n1 =>
                   .jnz (Arg.var n1.fst)
                     (.jump dB (Arg.imm 1000#32, Arg.var 0#8, Arg.imm 0#32, ()))
                     (.group (sig := [[i8]]) (fun _ => Blocks.cons (fun rf =>
                       .jump dB (Arg.imm 0#32, Arg.var rf.fst, Arg.imm 0#32, ())) Blocks.nil)
                       fun Jb =>
                      .load i64 (Arg.var pB) fun bd1 =>
                      .let_ { sig := [i32], code := OpCode.sext 32 64,
                              args := (Arg.imm 0#32, ()) } fun s0 =>
                      .let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var bd1, Arg.var s0.fst, ()) } fun ba1 =>
                      .load i8 (Arg.var ba1.fst) fun bb1 =>
                      .let_ { sig := [i8], code := OpCode.zext 8 32,
                              args := (Arg.var bb1, ()) } fun bw1 =>
                      .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                              args := (Arg.var bw1.fst, Arg.imm 255#32, ()) } fun eff =>
                      .jnz (Arg.var eff.fst)
                        (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                 args := (Arg.imm 1#32, ()) } fun t1 =>
                         .jump Jb.fst (Arg.var t1.fst, ()))
                        (.load i64 (Arg.var pB) fun bd2 =>
                         .let_ { sig := [i32], code := OpCode.sext 32 64,
                                 args := (Arg.imm 0#32, ()) } fun s1 =>
                         .let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var bd2, Arg.var s1.fst, ()) } fun ba2 =>
                         .load i8 (Arg.var ba2.fst) fun bb2 =>
                         .let_ { sig := [i8], code := OpCode.zext 8 32,
                                 args := (Arg.var bb2, ()) } fun bw2 =>
                         .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                 args := (Arg.var bw2.fst, Arg.imm 0#32, ()) } fun nz =>
                         .jnz (Arg.var nz.fst)
                           (.jump dB (Arg.imm 1000#32, Arg.var 0#8, Arg.imm 0#32, ()))
                           (.jump Jb.fst (Arg.var 0#8, ())))))
                  (.jump dB (Arg.imm 1000#32, Arg.var 0#8, Arg.imm 0#32, ()))))) fun r =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                     args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun isOk =>
             .jnz (Arg.var isOk.fst) (.jump J (Arg.var r.snd.fst, ())) (kFail r.snd.snd.fst))
            (.jump J (Arg.var 0#8, ())))
         (.jump J (Arg.var 0#8, ()))) m := by
  refine ⟨cbs.len, load_cbs_len_ro (p := pCbs) (by fperm hm), ?_⟩
  cases bs with
  | nil =>
    have hl0 : cbs.len = 0#64 := BitVec.eq_of_toNat_eq (by rw [← hbsLen]; rfl)
    have hgt : (0#64 : BitVec 64).ult cbs.len = false := by rw [hl0]; rfl
    exact ⟨fun ht => absurd (hgt.symm.trans ht) (by decide), fun _ =>
      hOk false cbs [] m hbsLen hm (fun _ => Iff.rfl) hdNe hNoWrap hfb rfl⟩
  | cons b0 bsRest =>
    have hgt : (0#64 : BitVec 64).ult cbs.len = true := by
      simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
      rw [← hbsLen]; simp
    refine ⟨fun _ => ?_, fun hf => absurd (hgt.symm.trans hf) (by decide)⟩
    have hBr : BytesReadable ro m cbs.data (b0 :: bsRest) :=
      bytesReadable_of_frame (by fperm hm : (_ ⋆ F) m) hfb
    have hLd0 := load_byte_of_bytesReadable hBr (i := 0) (by simp) (hbsLen ▸ cbs.len.isLt)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLd0
    refine ⟨cbs.data, load_cbs_data_ro (p := pCbs) (by fperm hm), b0.toBitVec, by
      dsimp only [Arg.val, lift2, i64]
      rw [Base.bv64_signExtend_zero, BitVec.add_zero]; exact hLd0, ?_⟩
    by_cases h01 : b0 = 0x01
    · subst h01
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pB m1 hm1 hDisj1 hNull1 dB hdB => ?_
      obtain ⟨_, hpBNe⟩ := hNull1 hNull
      have hm1S : (region pB 16 ⋆ Eq (cbs.At pCbs) ⋆ Rest ⋆ F) m1 := by
        have h := sep_subst_eq_l (by fperm hm1) hm; fperm h
      have hfb1F : X509FrameBytesReadable ro m1 F cbs.data (0x01 :: bsRest) :=
        frameBytesReadable_ro_inter hfb hDisj1
      have hRetFail : ∀ mF, (region pB 16 ⋆ region pCbs 16 ⋆ Rest ⋆ F) mF →
          (∀ a, a ∈ m1 ↔ a ∈ mF) → v3OptBoolStep (0x01 :: bsRest) = none →
          dB (1000#32, 0#8, 0#32, ()) mF := fun mF hmF hdomF hNone => by
        have hmPop := pop_region_same_dom hm1
          (by fperm hmF : ((region pCbs 16 ⋆ Rest ⋆ F) ⋆ region pB 16) mF) hdomF
        exact hdB (1000#32, 0#8, 0#32, ()) mF _ hmPop fun m' ⟨hm', hdom'⟩ =>
          ⟨fun ht => absurd ht (by decide), fun _ => hFail m' hm' hdom' hNone⟩
      refine wpRoInd_call_der_u32_jnz hDer hpNe hpBNe hdNe hbsLen (by fperm hm1S)
        (frameBytesReadable_weaken_R hfb1F fun _ hmr => ⟨Rest, by fperm hmr⟩) ?_ ?_
      · intro hNone
        exact hRetFail m1 (by have r := cbs_At_to_region (p := pCbs) (by fperm hm1S); fperm r)
          (fun _ => Iff.rfl) (by have h01n : derGetTlv (0x01 :: bsRest) 0x01 = none := hNone
                                 simp [v3OptBoolStep, h01n])
      · intro bVal rem m2 hD hhdr hsum _ _ hm2 hdom2 _ _
        let hdr := (0x01 :: bsRest).length - (bVal.length + rem.length)
        let cbs' : CBS :=
          { data := cbs.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 bVal.length
            len := BitVec.ofNat 64 rem.length }
        let cB : CBS :=
          { data := cbs.data + BitVec.ofNat 64 hdr, len := BitVec.ofNat 64 bVal.length }
        have hm2Reg : (region pB 16 ⋆ region pCbs 16 ⋆ Rest ⋆ F) m2 := by
          have r1 := cbs_At_to_region (p := pB) (by fperm hm2)
          have r2 := cbs_At_to_region (p := pCbs) (by fperm r1); fperm r2
        refine ⟨cB.len, load_cbs_len_ro (p := pB) (by fperm hm2), ?_⟩
        by_cases hbl1 : bVal.length ≠ 1
        · have hNe1 : (cB.len != 1#64) = true := by
            rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
            simp [cB, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by have := cbs.len.isLt; omega : bVal.length < 2 ^ 64)] at this
            exact hbl1 this
          have hNone : v3OptBoolStep (0x01 :: bsRest) = none := by
            have hDs : derGetTlv (0x01 :: bsRest) 0x01 = some (bVal, rem) := hD
            unfold v3OptBoolStep; rw [hDs]; rcases bVal with _ | ⟨x, _ | ⟨_, _⟩⟩ <;> simp at hbl1 ⊢
          exact ⟨fun _ => hRetFail m2 hm2Reg hdom2 hNone,
            fun hf => absurd (hNe1.symm.trans hf) (by decide)⟩
        have hblEq : bVal.length = 1 := Classical.not_not.mp hbl1
        rcases bVal with _ | ⟨bv, _ | ⟨_, _⟩⟩
        · simp at hblEq
        · have hEq1 : (cB.len != 1#64) = false := by simp [cB]
          refine ⟨fun ht => absurd (hEq1.symm.trans ht) (by decide), fun _ => ?_⟩
          have hfb2F : X509FrameBytesReadable ro m2 F cbs.data (0x01 :: bsRest) :=
            frameBytesReadable_ro_inter hfb1F (mem_inter_ro_of_same_dom hdom2)
          have hfbBF : X509FrameBytesReadable ro m2 F cB.data [bv] := by
            have h := frameBytesReadable_slice hfb2F (off := hdr) (len := 1) (by omega)
              (hbsLen ▸ Nat.le_of_lt cbs.len.isLt)
            exact (derGetTlv_some_slice hD).2.2.1.symm ▸ h
          have hD' : cbs'.data = cbs.data + BitVec.ofNat 64 (hdr + 1) := by
            simp only [cbs', List.length_singleton, BitVec.ofNat_add, BitVec.add_assoc]
          have hfbRemF : X509FrameBytesReadable ro m2 F cbs'.data rem := by
            have h := frameBytesReadable_slice hfb2F (off := hdr + 1) (len := rem.length)
              (by omega) (hbsLen ▸ Nat.le_of_lt cbs.len.isLt)
            rw [← hD', List.take_of_length_le (by simp [List.length_drop, hdr]; omega)] at h
            exact (derGetTlv_some_slice hD).2.2.2.symm ▸ h
          refine wpRoInd_join_group (fun (rf, ()) mj => mj = m2 ∧
              ((rf = 1#8 ∧ bv = 0xff) ∨ (rf = 0#8 ∧ bv = 0x00))) ?_ ?_
          · rintro _ ⟨rf, ⟨⟩⟩ mj ⟨hmj, hCase⟩; subst mj
            have hm2Pop := pop_region_same_dom hm1
              (by have r := cbs_At_to_region (p := pB) (by fperm hm2); fperm r :
                ((Eq (cbs'.At pCbs) ⋆ Rest ⋆ F) ⋆ region pB 16) m2) hdom2
            refine hdB (0#32, rf, 0#32, ()) m2 _ hm2Pop fun m' ⟨hm', hdom'⟩ =>
              ⟨fun _ => ?_, fun hf => absurd (show (0#32 == 0#32) = false from hf) (by decide)⟩
            have hRemLen : rem.length = cbs'.len.toNat := by
              simp [cbs', BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by have := cbs.len.isLt; omega : rem.length < 2 ^ 64)]
            have hDisj' : m2.inter ro.mem = ∅ → m'.inter ro.mem = ∅ :=
              inter_ro_empty_of_sub fun a ha =>
                (hdom2 a).mp (mem_of_sep_eq_l (by fperm hm1 : (Eq m ⋆ region pB 16) m1)
                  ((hdom' a).mpr ha))
            have hfb' := frameBytesReadable_ro_inter hfbRemF hDisj'
            have hDs : derGetTlv (0x01 :: bsRest) 0x01 = some ([bv], rem) := hD
            rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hOk true cbs' rem m' hRemLen hm' hdom'
                (hD' ▸ ptr_add_ne_zero hdNe hNoWrap (by omega))
                (by rw [hD']; exact ptr_add_no_wrap hNoWrap (by omega)) hfb'
                (by simp [v3OptBoolStep, hDs])
            · exact hOk false cbs' rem m' hRemLen hm' hdom'
                (hD' ▸ ptr_add_ne_zero hdNe hNoWrap (by omega))
                (by rw [hD']; exact ptr_add_no_wrap hNoWrap (by omega)) hfb'
                (by simp [v3OptBoolStep, hDs])
          · intro Jb hJb
            have hBrB : BytesReadable ro m2 cB.data [bv] :=
              bytesReadable_of_frame (by fperm hm2 : (_ ⋆ F) m2) hfbBF
            have hLdB := load_byte_of_bytesReadable hBrB (i := 0) (by simp) (by simp)
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLdB
            refine ⟨cB.data, load_cbs_data_ro (p := pB) (by fperm hm2), bv.toBitVec, by
              dsimp only [Arg.val, lift2, i64]
              rw [Base.bv64_signExtend_zero, BitVec.add_zero]; exact hLdB, ?_⟩
            by_cases hff : bv = 0xff
            · subst hff
              exact ⟨fun _ => hJb (1#8, ()) m2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩,
                fun hf => absurd hf (by decide)⟩
            have hNeFF : (BitVec.setWidth 32 bv.toBitVec == 255#32) = false := by
              rw [beq_eq_false_iff_ne]; intro heq; exact hff ((bv8_zext32_eq_iff bv 0xff).mp heq)
            refine ⟨fun ht => absurd (hNeFF.symm.trans ht) (by decide), fun _ => ?_⟩
            refine ⟨cB.data, load_cbs_data_ro (p := pB) (by fperm hm2), bv.toBitVec, by
              dsimp only [Arg.val, lift2, i64]
              rw [Base.bv64_signExtend_zero, BitVec.add_zero]; exact hLdB, ?_⟩
            by_cases h00 : bv = 0x00
            · subst h00
              exact ⟨fun ht => absurd ht (by decide),
                fun _ => hJb (0#8, ()) m2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
            have hNe00 : (BitVec.setWidth 32 bv.toBitVec != 0#32) = true := by
              rw [bne_iff_ne]; intro heq; exact h00 ((bv8_zext32_eq_iff bv 0x00).mp heq)
            have hNone : v3OptBoolStep (0x01 :: bsRest) = none := by
              have hDs : derGetTlv (0x01 :: bsRest) 0x01 = some ([bv], rem) := hD
              unfold v3OptBoolStep; rw [hDs]; simp [hff, h00]
            exact ⟨fun _ => hRetFail m2 hm2Reg hdom2 hNone,
              fun hf => absurd (hNe00.symm.trans hf) (by decide)⟩
        · simp at hblEq
    · have hNe01 : (BitVec.setWidth 32 b0.toBitVec == 1#32) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; exact h01 ((bv8_zext32_eq_iff b0 0x01).mp heq)
      refine ⟨fun ht => absurd (hNe01.symm.trans ht) (by decide), fun _ => ?_⟩
      refine hOk false cbs (b0 :: bsRest) m hbsLen hm (fun _ => Iff.rfl) hdNe hNoWrap hfb ?_
      unfold v3OptBoolStep
      split
      · rename_i heq; exact absurd (List.cons.inj heq).1 h01
      · rfl

/-! ## 3. Policy Check, BasicConstraints, & KeyUsage/Critical-OID Branches -/

/-- Final `cert_mode ∈ {1, 0, other}` policy check block of `asym_check_v3_extensions`. -/
public theorem wpRoInd_v3_policy {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {certMode : BitVec 32} {depthBelow pPath : BitVec 64}
    {st : X509ExtState} {R : Mem 64 → Prop} {m : Mem 64} {dPath : Cont [i32]}
    (hPlLt : st.pathlen < 2 ^ 64)
    (hm : (cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆ R) m)
    (hDone : ∀ r : BitVec 32,
      r = (if (if certMode.toNat == 1 then
                 st.bcCa && (!st.hasPathlen || decide (depthBelow.toNat ≤ st.pathlen)) &&
                   (!st.seenKu || (st.kuByte1 &&& 0x04) != 0)
               else if certMode.toNat == 0 then
                 !st.seenKu || (st.kuByte1 &&& 0x80) != 0
               else
                 let need : UInt8 := if st.bcCa then 0x84 else 0x80
                 !st.seenKu || (st.kuByte1 &&& need) != 0)
           then 1#32 else 0#32) → dPath (r, ()) m) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
        .jump dPath (Arg.imm 1#32, ())) Blocks.nil) fun JOk =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
               args := (Arg.var certMode, Arg.imm 1#32, ()) } fun m1 =>
       .jnz (Arg.var m1.fst)
         (.let_ { sig := [i8], code := OpCode.zext 8 32,
                  args := (Arg.var (boolU8 st.bcCa), ()) } fun caW =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var caW.fst, Arg.imm 0#32, ()) } fun ca0 =>
          .jnz (Arg.var ca0.fst) (.jump dPath (Arg.imm 0#32, ()))
            (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
              .let_ { sig := [i8], code := OpCode.zext 8 32,
                      args := (Arg.var (boolU8 st.seenKu), ()) } fun kuW =>
              .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                      args := (Arg.var kuW.fst, Arg.imm 0#32, ()) } fun kuN =>
              .jnz (Arg.var kuN.fst)
                (.let_ { sig := [i8], code := OpCode.zext 8 32,
                         args := (Arg.var st.kuByte1.toBitVec, ()) } fun kbW =>
                 .let_ { sig := [i32, i32], code := OpCode.and i32,
                         args := (Arg.var kbW.fst, Arg.imm 4#32, ()) } fun ka =>
                 .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                         args := (Arg.var ka.fst, Arg.imm 0#32, ()) } fun k0 =>
                 .jnz (Arg.var k0.fst) (.jump dPath (Arg.imm 0#32, ())) (.jump JOk.fst ()))
                (.jump JOk.fst ())) Blocks.nil) fun JPl =>
             .let_ { sig := [i8], code := OpCode.zext 8 32,
                     args := (Arg.var (boolU8 st.hasPathlen), ()) } fun hpW =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                     args := (Arg.var hpW.fst, Arg.imm 0#32, ()) } fun hpN =>
             .jnz (Arg.var hpN.fst)
               (.let_ { sig := [i32], code := OpCode.sext 32 64,
                        args := (Arg.imm 0#32, ()) } fun s0 =>
                .let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var s0.fst, Arg.imm 8#64, ()) } fun m0 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var pPath, Arg.var m0.fst, ()) } fun pp =>
                .load i64 (Arg.var pp.fst) fun plv =>
                .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                        args := (Arg.var depthBelow, Arg.var plv, ()) } fun gt =>
                .jnz (Arg.var gt.fst) (.jump dPath (Arg.imm 0#32, ())) (.jump JPl.fst ()))
               (.jump JPl.fst ())))
         (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
           .jump JOk.fst ()) Blocks.nil) fun JM0 =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var certMode, Arg.imm 0#32, ()) } fun is0 =>
          .jnz (Arg.var is0.fst)
            (.let_ { sig := [i8], code := OpCode.zext 8 32,
                     args := (Arg.var (boolU8 st.seenKu), ()) } fun kuW =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                     args := (Arg.var kuW.fst, Arg.imm 0#32, ()) } fun kuN =>
             .jnz (Arg.var kuN.fst)
               (.let_ { sig := [i8], code := OpCode.zext 8 32,
                        args := (Arg.var st.kuByte1.toBitVec, ()) } fun kbW =>
                .let_ { sig := [i32, i32], code := OpCode.and i32,
                        args := (Arg.var kbW.fst, Arg.imm 128#32, ()) } fun ka =>
                .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                        args := (Arg.var ka.fst, Arg.imm 0#32, ()) } fun k0 =>
                .jnz (Arg.var k0.fst) (.jump dPath (Arg.imm 0#32, ())) (.jump JM0.fst ()))
               (.jump JM0.fst ()))
            (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
              .jump JM0.fst ()) Blocks.nil) fun JMO =>
             .let_ { sig := [i8], code := OpCode.zext 8 32,
                     args := (Arg.var (boolU8 st.seenKu), ()) } fun kuW =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                     args := (Arg.var kuW.fst, Arg.imm 0#32, ()) } fun kuN =>
             .jnz (Arg.var kuN.fst)
               (.group (sig := [[i32]]) (fun _ => Blocks.cons (fun nd =>
                 .let_ { sig := [i32], code := OpCode.trunc 32 8,
                         args := (Arg.var nd.fst, ()) } fun nd8 =>
                 .let_ { sig := [i8], code := OpCode.zext 8 32,
                         args := (Arg.var st.kuByte1.toBitVec, ()) } fun kbW =>
                 .let_ { sig := [i8], code := OpCode.zext 8 32,
                         args := (Arg.var nd8.fst, ()) } fun nW =>
                 .let_ { sig := [i32, i32], code := OpCode.and i32,
                         args := (Arg.var kbW.fst, Arg.var nW.fst, ()) } fun ka =>
                 .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                         args := (Arg.var ka.fst, Arg.imm 0#32, ()) } fun k0 =>
                 .jnz (Arg.var k0.fst) (.jump dPath (Arg.imm 0#32, ())) (.jump JMO.fst ()))
                 Blocks.nil) fun JNd =>
                .let_ { sig := [i8], code := OpCode.zext 8 32,
                        args := (Arg.var (boolU8 st.bcCa), ()) } fun caW =>
                .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                        args := (Arg.var caW.fst, Arg.imm 0#32, ()) } fun caN =>
                .jnz (Arg.var caN.fst) (.jump JNd.fst (Arg.imm 132#32, ()))
                  (.jump JNd.fst (Arg.imm 128#32, ())))
               (.jump JMO.fst ())))) m := by
  let pol : Bool :=
    if certMode.toNat == 1 then
      st.bcCa && (!st.hasPathlen || decide (depthBelow.toNat ≤ st.pathlen)) &&
        (!st.seenKu || (st.kuByte1 &&& 0x04) != 0)
    else if certMode.toNat == 0 then
      !st.seenKu || (st.kuByte1 &&& 0x80) != 0
    else
      let need : UInt8 := if st.bcCa then 0x84 else 0x80
      !st.seenKu || (st.kuByte1 &&& need) != 0
  refine wpRoInd_join_group (fun () mj => mj = m ∧ pol = true)
    (fun _ ⟨⟩ mj ⟨rfl, hp⟩ => hDone 1#32 (by
      change 1#32 = if pol then 1#32 else 0#32; rw [hp]; rfl)) fun JOk hJOk => ?_
  have hFail0 : pol = false → dPath (0#32, ()) m := fun hp =>
    hDone 0#32 (by change 0#32 = if pol then 1#32 else 0#32; rw [hp]; rfl)
  by_cases hm1 : certMode = 1#32
  · subst hm1
    have hpol1 : pol = (st.bcCa && (!st.hasPathlen || decide (depthBelow.toNat ≤ st.pathlen)) &&
        (!st.seenKu || (st.kuByte1 &&& 0x04) != 0)) := by dsimp only [pol]; rfl
    refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
    change ((BitVec.setWidth 32 (boolU8 st.bcCa) == 0#32) = true → _) ∧
      ((BitVec.setWidth 32 (boolU8 st.bcCa) == 0#32) = false → _)
    rw [bv8_zext32_eq0_iff]
    cases hca : st.bcCa
    · exact ⟨fun _ => hFail0 (by simp [hpol1, hca]), fun hf => absurd hf (by decide)⟩
    refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
    refine wpRoInd_join_group (fun () mj => mj = m ∧
        (!st.hasPathlen || decide (depthBelow.toNat ≤ st.pathlen)) = true) ?_ ?_
    · rintro _ ⟨⟩ mj ⟨rfl, hplOk⟩
      change ((BitVec.setWidth 32 (boolU8 st.seenKu) != 0#32) = true → _) ∧
        ((BitVec.setWidth 32 (boolU8 st.seenKu) != 0#32) = false → _)
      rw [bv8_zext32_ne0_iff]
      cases hku : st.seenKu
      · exact ⟨fun ht => absurd ht (by decide),
          fun _ => hJOk () mj ⟨rfl, by simp [hpol1, hca, hplOk, hku]⟩⟩
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      change ((BitVec.setWidth 32 st.kuByte1.toBitVec &&&
        BitVec.setWidth 32 (0x04 : UInt8).toBitVec == 0#32) = true → _) ∧
        ((BitVec.setWidth 32 st.kuByte1.toBitVec &&&
          BitVec.setWidth 32 (0x04 : UInt8).toBitVec == 0#32) = false → _)
      rw [bv8_and_mask_eq0_iff]
      cases hm4 : (st.kuByte1 &&& 0x04) == 0
      · exact ⟨fun ht => absurd ht (by decide), fun _ => hJOk () mj ⟨rfl, by
          simp [hpol1, hca, hplOk, hku]; simp only [beq_eq_false_iff_ne] at hm4; exact hm4⟩⟩
      · exact ⟨fun _ => hFail0 (by
          simp [hpol1, hca, hplOk, hku]; simp only [beq_iff_eq] at hm4; exact hm4),
          fun hf => absurd hf (by decide)⟩
    · intro JPl hJPl
      change ((BitVec.setWidth 32 (boolU8 st.hasPathlen) != 0#32) = true → _) ∧
        ((BitVec.setWidth 32 (boolU8 st.hasPathlen) != 0#32) = false → _)
      rw [bv8_zext32_ne0_iff]
      cases hhp : st.hasPathlen
      · exact ⟨fun ht => absurd ht (by decide), fun _ => hJPl () m ⟨rfl, by simp [hhp]⟩⟩
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      have hLdPl : loadVal (roLoadMem ro.mem m) i64
          (pPath + BitVec.signExtend 64 0#32 * 8#64) = some (BitVec.ofNat 64 st.pathlen) := by
        rw [show BitVec.signExtend 64 0#32 * 8#64 = 0#64 by decide, BitVec.add_zero]
        exact load_cell64_ro hm
      refine ⟨BitVec.ofNat 64 st.pathlen, hLdPl, ?_⟩
      have hUgt : (BitVec.ofNat 64 st.pathlen).ult depthBelow =
          decide (st.pathlen < depthBelow.toNat) := by
        simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPlLt]
      change ((BitVec.ofNat 64 st.pathlen).ult depthBelow = true → _) ∧
        ((BitVec.ofNat 64 st.pathlen).ult depthBelow = false → _)
      rw [hUgt]; by_cases hgt : st.pathlen < depthBelow.toNat
      · rw [decide_eq_true hgt]
        exact ⟨fun _ => hFail0 (by simp [hpol1, hca, hhp]; omega),
          fun hf => absurd hf (by decide)⟩
      · rw [decide_eq_false hgt]
        exact ⟨fun ht => absurd ht (by decide), fun _ => hJPl () m ⟨rfl, by simp [hhp]; omega⟩⟩
  · have hNe1 : (certMode == 1#32) = false := beq_eq_false_iff_ne.mpr hm1
    have hNatNe1 : (certMode.toNat == 1) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; exact hm1 (BitVec.eq_of_toNat_eq heq)
    refine ⟨fun ht => absurd (hNe1.symm.trans ht) (by decide), fun _ => ?_⟩
    refine wpRoInd_join_group (fun () mj => mj = m ∧ pol = true)
      (fun _ ⟨⟩ mj h => hJOk () mj h) fun JM0 hJM0 => ?_
    by_cases hm0 : certMode = 0#32
    · subst hm0
      have hpol0 : pol = (!st.seenKu || (st.kuByte1 &&& 0x80) != 0) := by dsimp only [pol]; rfl
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      change ((BitVec.setWidth 32 (boolU8 st.seenKu) != 0#32) = true → _) ∧
        ((BitVec.setWidth 32 (boolU8 st.seenKu) != 0#32) = false → _)
      rw [bv8_zext32_ne0_iff]
      cases hku : st.seenKu
      · exact ⟨fun ht => absurd ht (by decide), fun _ => hJM0 () m ⟨rfl, by simp [hpol0, hku]⟩⟩
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      change ((BitVec.setWidth 32 st.kuByte1.toBitVec &&&
        BitVec.setWidth 32 (0x80 : UInt8).toBitVec == 0#32) = true → _) ∧
        ((BitVec.setWidth 32 st.kuByte1.toBitVec &&&
          BitVec.setWidth 32 (0x80 : UInt8).toBitVec == 0#32) = false → _)
      rw [bv8_and_mask_eq0_iff]
      cases hm80 : (st.kuByte1 &&& 0x80) == 0
      · exact ⟨fun ht => absurd ht (by decide), fun _ => hJM0 () m ⟨rfl, by
          simp [hpol0, hku]; simp only [beq_eq_false_iff_ne] at hm80; exact hm80⟩⟩
      · exact ⟨fun _ => hFail0 (by
          simp [hpol0, hku]; simp only [beq_iff_eq] at hm80; exact hm80),
          fun hf => absurd hf (by decide)⟩
    · have hNe0 : (certMode == 0#32) = false := beq_eq_false_iff_ne.mpr hm0
      have hNatNe0 : (certMode.toNat == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; exact hm0 (BitVec.eq_of_toNat_eq heq)
      have hpolO : pol = (!st.seenKu || (st.kuByte1 &&& (if st.bcCa then 0x84 else 0x80)) != 0) :=
        by dsimp only [pol]; rw [hNatNe1, hNatNe0]; rfl
      refine ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide), fun _ => ?_⟩
      refine wpRoInd_join_group (fun () mj => mj = m ∧ pol = true)
        (fun _ ⟨⟩ mj h => hJM0 () mj h) fun JMO hJMO => ?_
      change ((BitVec.setWidth 32 (boolU8 st.seenKu) != 0#32) = true → _) ∧
        ((BitVec.setWidth 32 (boolU8 st.seenKu) != 0#32) = false → _)
      rw [bv8_zext32_ne0_iff]
      cases hku : st.seenKu
      · exact ⟨fun ht => absurd ht (by decide), fun _ => hJMO () m ⟨rfl, by simp [hpolO, hku]⟩⟩
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      let need : UInt8 := if st.bcCa then 0x84 else 0x80
      refine wpRoInd_join_group (fun (nd, ()) mj => mj = m ∧ nd = BitVec.ofNat 32 need.toNat) ?_ ?_
      · rintro _ ⟨nd, ⟨⟩⟩ mj h; rcases h with ⟨hmj, rfl⟩; subst mj
        have htr : BitVec.setWidth 8 (BitVec.ofNat 32 need.toNat) = need.toBitVec := by
          apply BitVec.eq_of_toNat_eq; simp
        change ((BitVec.setWidth 32 st.kuByte1.toBitVec &&&
          BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 32 need.toNat)) == 0#32) = true → _) ∧
          ((BitVec.setWidth 32 st.kuByte1.toBitVec &&&
            BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 32 need.toNat)) == 0#32) =
            false → _)
        rw [htr, bv8_and_mask_eq0_iff]
        cases hmn : (st.kuByte1 &&& need) == 0
        · exact ⟨fun ht => absurd ht (by decide), fun _ => hJMO () m ⟨rfl, by
            simp [hpolO, hku]; simp only [beq_eq_false_iff_ne] at hmn; exact hmn⟩⟩
        · exact ⟨fun _ => hFail0 (by
            simp [hpolO, hku]; simp only [beq_iff_eq] at hmn; exact hmn),
            fun hf => absurd hf (by decide)⟩
      · intro JNd hJNd
        change ((BitVec.setWidth 32 (boolU8 st.bcCa) != 0#32) = true → _) ∧
          ((BitVec.setWidth 32 (boolU8 st.bcCa) != 0#32) = false → _)
        rw [bv8_zext32_ne0_iff]
        cases hca : st.bcCa
        · exact ⟨fun ht => absurd ht (by decide),
            fun _ => hJNd (128#32, ()) m ⟨rfl, by simp [need, hca]⟩⟩
        · exact ⟨fun _ => hJNd (132#32, ()) m ⟨rfl, by simp [need, hca]⟩,
            fun hf => absurd hf (by decide)⟩

private theorem wpRoInd_call_parse_uint64_idx0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {inPtr p : BitVec 64}
    {cbs : CBS} {bs : List UInt8} {R0 R : Mem 64 → Prop} {k : Tup Val [i32] → Expr Val Cont rs}
    (hParse : Γ.Has "asym_parse_der_uint64_sat" (asymParseDerUint64SatSpec ro))
    (hiNe : inPtr ≠ 0#64) (hoNe : p ≠ 0#64) (hbsLen : bs.length = cbs.len.toNat)
    (hmCbs : (Eq (cbs.At inPtr) ⋆ R0) m) (hmOut : (region p 8 ⋆ R) m)
    (hbr : BytesReadable ro m cbs.data bs)
    (hkNone : parseDerUint64Sat bs = none → wpRoInd ro Γ Ψ Q X (k (0#32, ())) m)
    (hkSome : ∀ v m', parseDerUint64Sat bs = some v →
      (cell64 p (BitVec.ofNat 64 v) ⋆ R) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      wpRoInd ro Γ Ψ Q X (k (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun s0 =>
       .let_ { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var s0.fst, Arg.imm 8#64, ()) } fun m0 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var p, Arg.var m0.fst, ()) } fun pp =>
       .call (as := [i64, i64]) (bs := [i32]) "asym_parse_der_uint64_sat"
         (Arg.var inPtr, Arg.var pp.fst, ()) k) m := by
  have hAddr : p + BitVec.signExtend 64 0#32 * 8#64 = p := by
    rw [show BitVec.signExtend 64 0#32 * 8#64 = 0#64 by decide, BitVec.add_zero]
  change wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := [i32]) "asym_parse_der_uint64_sat"
    (Arg.var inPtr, Arg.var (p + BitVec.signExtend 64 0#32 * 8#64), ()) k) m
  rw [hAddr]
  exact wpRoInd_call_parse_uint64_sat hParse hiNe hoNe hbsLen hmCbs hmOut hbr hkNone hkSome

/-- Optional `pathLenConstraint` `INTEGER` inside BasicConstraints (`bc.len > 0`). -/
private theorem wpRoInd_v3_bc_pl {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {pBc pPath : BitVec 64} {cBc1 : CBS} {bc1 : List UInt8}
    {st : X509ExtState} {ca : Bool} {Rest F : Mem 64 → Prop} {m : Mem 64}
    {JHp : Cont [i8]} {dBc : Cont [i32, i8, i8, i32]}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hPl : Γ.Has "asym_parse_der_uint64_sat" (asymParseDerUint64SatSpec ro))
    (hpBcNe : pBc ≠ 0#64) (hpPathNe : pPath ≠ 0#64) (hNull : x509NullReserved ro m)
    (hBc1Ne : cBc1.data ≠ 0#64) (hbc1Len : bc1.length = cBc1.len.toNat)
    (hPlLt : st.pathlen < 2 ^ 64)
    (hm : (Eq (cBc1.At pBc) ⋆ cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆ Rest ⋆ F) m)
    (hfb : X509FrameBytesReadable ro m F cBc1.data bc1)
    (hFail : ∀ m' pl', (region pBc 16 ⋆ cell64 pPath pl' ⋆ Rest ⋆ F) m' →
      (∀ a, a ∈ m ↔ a ∈ m') → v3BcPlStep st ca bc1 = none →
      dBc (1000#32, boolU8 st.bcCa, boolU8 st.hasPathlen, 0#32, ()) m')
    (hOk : ∀ (st' : X509ExtState) (m' : Mem 64),
      st'.pathlen < 2 ^ 64 → st'.seenBc = true → st'.bcCa = ca →
      st'.seenKu = st.seenKu → st'.kuByte1 = st.kuByte1 →
      (region pBc 16 ⋆ cell64 pPath (BitVec.ofNat 64 st'.pathlen) ⋆ Rest ⋆ F) m' →
      (∀ a, a ∈ m ↔ a ∈ m') → v3BcPlStep st ca bc1 = some st' →
      JHp (boolU8 st'.hasPathlen, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pBc, Arg.imm 8#64, ()) } fun blp =>
       .load i64 (Arg.var blp.fst) fun bl =>
       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
               args := (Arg.var bl, Arg.imm 0#64, ()) } fun bgt =>
       .jnz (Arg.var bgt.fst)
         (.stackalloc 16 8 (ts := [i32, i8, i32]) (fun pPl dPl =>
           .store (t := i64) (Arg.imm 0#64) (Arg.var pPl)
           (.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var pPl, Arg.imm 8#64, ()) } fun pu =>
            .store (t := i64) (Arg.imm 0#64) (Arg.var pu.fst)
            (.let_ { sig := [i8], code := OpCode.zext 8 32,
                     args := (Arg.var (boolU8 ca), ()) } fun cw =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                     args := (Arg.var cw.fst, Arg.imm 0#32, ()) } fun c0 =>
             .jnz (Arg.var c0.fst)
               (.jump dPl (Arg.imm 1000#32, Arg.var (boolU8 st.hasPathlen), Arg.imm 0#32, ()))
               (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                        args := (Arg.imm 2#32, ()) } fun tg2 =>
                .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                  (Arg.var pBc, Arg.var tg2.fst, Arg.var pPl, ()) fun r2 =>
                .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                        args := (Arg.var r2.fst, Arg.imm 0#32, ()) } fun ok2 =>
                .jnz (Arg.var ok2.fst)
                  (.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var pBc, Arg.imm 8#64, ()) } fun blp2 =>
                   .load i64 (Arg.var blp2.fst) fun bl2 =>
                   .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                           args := (Arg.var bl2, Arg.imm 0#64, ()) } fun bn0 =>
                   .jnz (Arg.var bn0.fst)
                     (.jump dPl (Arg.imm 1000#32, Arg.var (boolU8 st.hasPathlen),
                       Arg.imm 0#32, ()))
                     (.let_ { sig := [i32], code := OpCode.sext 32 64,
                              args := (Arg.imm 0#32, ()) } fun s0 =>
                      .let_ { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var s0.fst, Arg.imm 8#64, ()) } fun m0 =>
                      .let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var pPath, Arg.var m0.fst, ()) } fun pp =>
                      .call (as := [i64, i64]) (bs := [i32]) "asym_parse_der_uint64_sat"
                        (Arg.var pPl, Arg.var pp.fst, ()) fun r3 =>
                      .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                              args := (Arg.var r3.fst, Arg.imm 0#32, ()) } fun ok3 =>
                      .jnz (Arg.var ok3.fst)
                        (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                 args := (Arg.imm 1#32, ()) } fun hp1 =>
                         .jump dPl (Arg.imm 0#32, Arg.var hp1.fst, Arg.imm 0#32, ()))
                        (.jump dPl (Arg.imm 1000#32, Arg.var (boolU8 st.hasPathlen),
                          Arg.imm 0#32, ()))))
                  (.jump dPl (Arg.imm 1000#32, Arg.var (boolU8 st.hasPathlen),
                    Arg.imm 0#32, ())))))) fun r =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                  args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun isOk =>
          .jnz (Arg.var isOk.fst) (.jump JHp (Arg.var r.snd.fst, ()))
            (.jump dBc (Arg.imm 1000#32, Arg.var (boolU8 st.bcCa),
              Arg.var (boolU8 st.hasPathlen), Arg.var r.snd.snd.fst, ())))
         (.jump JHp (Arg.var (boolU8 st.hasPathlen), ()))) m := by
  refine ⟨cBc1.len, load_cbs_len_ro (p := pBc) (by fperm hm), ?_⟩
  cases bc1 with
  | nil =>
    have hl0 : cBc1.len = 0#64 := BitVec.eq_of_toNat_eq (by rw [← hbc1Len]; rfl)
    have hgt : (0#64 : BitVec 64).ult cBc1.len = false := by rw [hl0]; rfl
    exact ⟨fun ht => absurd (hgt.symm.trans ht) (by decide), fun _ =>
      hOk { st with seenBc := true, bcCa := ca } m hPlLt rfl rfl rfl rfl
        (by have r := cbs_At_to_region (p := pBc) (by fperm hm); fperm r) (fun _ => Iff.rfl)
        (by simp [v3BcPlStep])⟩
  | cons p0 pRest =>
    have hgt : (0#64 : BitVec 64).ult cBc1.len = true := by
      simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl, decide_eq_true_eq]
      rw [← hbc1Len]; simp
    refine ⟨fun _ => ?_, fun hf => absurd (hgt.symm.trans hf) (by decide)⟩
    refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pPl m1 hm1 hDisj1 hNull1 dPl hdPl => ?_
    obtain ⟨_, hpPlNe⟩ := hNull1 hNull
    have hm1S : (region pPl 16 ⋆ Eq (cBc1.At pBc) ⋆ cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆
        Rest ⋆ F) m1 := by have h := sep_subst_eq_l (by fperm hm1) hm; fperm h
    have hfb1F : X509FrameBytesReadable ro m1 F cBc1.data (p0 :: pRest) :=
      frameBytesReadable_ro_inter hfb hDisj1
    have hFailPl : ∀ mF pl', (region pPl 16 ⋆ region pBc 16 ⋆ cell64 pPath pl' ⋆ Rest ⋆ F) mF →
        (∀ a, a ∈ m1 ↔ a ∈ mF) → v3BcPlStep st ca (p0 :: pRest) = none →
        dPl (1000#32, boolU8 st.hasPathlen, 0#32, ()) mF := fun mF pl' hmF hdomF hN => by
      have hmPop := pop_region_same_dom hm1
        (by fperm hmF : ((region pBc 16 ⋆ cell64 pPath pl' ⋆ Rest ⋆ F) ⋆ region pPl 16) mF) hdomF
      exact hdPl (1000#32, boolU8 st.hasPathlen, 0#32, ()) mF _ hmPop fun m' ⟨hm', hdom'⟩ =>
        ⟨fun ht => absurd (show (1000#32 == 0#32) = true from ht) (by decide),
         fun _ => hFail m' pl' hm' hdom' hN⟩
    change ((BitVec.setWidth 32 (boolU8 ca) == 0#32) = true → _) ∧
      ((BitVec.setWidth 32 (boolU8 ca) == 0#32) = false → _)
    rw [bv8_zext32_eq0_iff]
    cases ca
    · exact ⟨fun _ => hFailPl m1 _
        (by have r := cbs_At_to_region (p := pBc) (by fperm hm1S); fperm r)
        (fun _ => Iff.rfl) rfl, fun hf => absurd hf (by decide)⟩
    refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
    refine wpRoInd_call_der_u32_jnz hDer hpBcNe hpPlNe hBc1Ne hbc1Len (by fperm hm1S)
      (frameBytesReadable_weaken_R hfb1F fun _ hmr =>
        ⟨cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆ Rest, by fperm hmr⟩) ?_ ?_
    · intro hNone
      exact hFailPl m1 _ (by have r := cbs_At_to_region (p := pBc) (by fperm hm1S); fperm r)
        (fun _ => Iff.rfl)
        (by have h02 : derGetTlv (p0 :: pRest) 0x02 = none := hNone; simp [v3BcPlStep, h02])
    · intro plBs bcRem m2 hD02 hhdr02 hsum02 _ _ hm2 hdom2 _ hfbPl
      let hdr02 := (p0 :: pRest).length - (plBs.length + bcRem.length)
      let cBc2 : CBS :=
        { data := cBc1.data + BitVec.ofNat 64 hdr02 + BitVec.ofNat 64 plBs.length
          len := BitVec.ofNat 64 bcRem.length }
      let cPl : CBS :=
        { data := cBc1.data + BitVec.ofNat 64 hdr02, len := BitVec.ofNat 64 plBs.length }
      have hm2Reg : (region pPl 16 ⋆ region pBc 16 ⋆ cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆
          Rest ⋆ F) m2 := by
        have r1 := cbs_At_to_region (p := pPl) (by fperm hm2)
        have r2 := cbs_At_to_region (p := pBc) (by fperm r1); fperm r2
      refine ⟨cBc2.len, load_cbs_len_ro (p := pBc) (by fperm hm2), ?_⟩
      cases bcRem with
      | cons bE rE =>
        have hNe0 : (cBc2.len != 0#64) = true := by
          rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
          have hlt : (bE :: rE).length < 2 ^ 64 := by have := cBc1.len.isLt; omega
          simp only [cBc2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this
        exact ⟨fun _ => hFailPl m2 _ hm2Reg hdom2
            (by have h02 : derGetTlv (p0 :: pRest) 0x02 = some (plBs, bE :: rE) := hD02
                simp [v3BcPlStep, h02]),
          fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
      | nil =>
        have hEq0 : (cBc2.len != 0#64) = false := by simp [cBc2]
        refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
        have hPlLen : plBs.length = cPl.len.toNat := by
          simp [cPl, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := cBc1.len.isLt; omega : plBs.length < 2 ^ 64)]
        have hBrPl : BytesReadable ro m2 cPl.data plBs :=
          bytesReadable_of_frame (by fperm hm2) hfbPl
        have hm2Path : (region pPath 8 ⋆ (Eq (cBc2.At pBc) ⋆ Eq (cPl.At pPl) ⋆ Rest ⋆ F)) m2 := by
          have h1 : (cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆
              (Eq (cBc2.At pBc) ⋆ Eq (cPl.At pPl) ⋆ Rest ⋆ F)) m2 := by fperm hm2
          exact sep_mono (fun _ h => cell_to_region (b := 8) (by rw [← cell64_eq_cell]; exact h)) h1
        refine wpRoInd_call_parse_uint64_idx0 hPl hpPlNe hpPathNe hPlLen
          (by fperm hm2) hm2Path hBrPl ?_ ?_
        · intro hNone
          refine wpRoInd_jnz_ne0_0 (hFailPl m2 _ hm2Reg hdom2 ?_)
          have h02 : derGetTlv (p0 :: pRest) 0x02 = some (plBs, []) := hD02
          simp [v3BcPlStep, h02, hNone]
        · intro plv m3 hSome hm3 hdom3
          refine wpRoInd_jnz_ne0_1 ?_
          have hPlvLt := parseDerUint64Sat_lt hSome
          have hm3Pop := pop_region_same_dom hm1
            (by have r1 := cbs_At_to_region (p := pPl) (by fperm hm3)
                have r2 := cbs_At_to_region (p := pBc) (by fperm r1)
                fperm r2 : ((region pBc 16 ⋆ cell64 pPath (BitVec.ofNat 64 plv) ⋆ Rest ⋆ F) ⋆
                  region pPl 16) m3) (fun a => (hdom2 a).trans (hdom3 a))
          refine hdPl (0#32, 1#8, 0#32, ()) m3 _ hm3Pop fun m' ⟨hm', hdom'⟩ =>
            ⟨fun _ =>
              let st' : X509ExtState :=
                { st with seenBc := true, bcCa := true, hasPathlen := true, pathlen := plv }
              hOk st' m' hPlvLt rfl rfl rfl rfl hm' hdom' (by
                have h02 : derGetTlv (p0 :: pRest) 0x02 = some (plBs, []) := hD02
                simp [v3BcPlStep, st', h02, hSome]),
             fun hf => absurd (show (0#32 == 0#32) = false from hf) (by decide)⟩

/-- BasicConstraints (`OID 2.5.29.19 = 55 1d 13`) branch of the v3 extensions loop. -/
public theorem wpRoInd_v3_ext_bc {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {pVal pPath : BitVec 64} {valCbs : CBS} {valBs : List UInt8}
    {st : X509ExtState} {Rest F : Mem 64 → Prop} {m : Mem 64}
    {JExt : Cont [i8, i8, i8, i8, i8]} {dVal : Cont [i32, i8, i8, i8, i8, i8, i32]}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hPl : Γ.Has "asym_parse_der_uint64_sat" (asymParseDerUint64SatSpec ro))
    (hpValNe : pVal ≠ 0#64) (hpPathNe : pPath ≠ 0#64) (hNull : x509NullReserved ro m)
    (hdNe : valCbs.data ≠ 0#64) (hNoWrap : valCbs.data.toNat + valBs.length < 2 ^ 64)
    (hvalLen : valBs.length = valCbs.len.toNat) (hPlLt : st.pathlen < 2 ^ 64)
    (hClean : !st.seenBc → st.bcCa = false ∧ st.hasPathlen = false)
    (hm : (Eq (valCbs.At pVal) ⋆ cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆ Rest ⋆ F) m)
    (hfb : X509FrameBytesReadable ro m F valCbs.data valBs)
    (hFail : ∀ m' pl', (region pVal 16 ⋆ cell64 pPath pl' ⋆ Rest ⋆ F) m' →
      (∀ a, a ∈ m ↔ a ∈ m') → v3BcStep st valBs = none →
      dVal (1000#32, boolU8 st.seenBc, boolU8 st.bcCa, boolU8 st.hasPathlen,
        boolU8 st.seenKu, st.kuByte1.toBitVec, 0#32, ()) m')
    (hOk : ∀ (st' : X509ExtState) (m' : Mem 64),
      st'.pathlen < 2 ^ 64 → (!st'.seenBc → st'.bcCa = false ∧ st'.hasPathlen = false) →
      (region pVal 16 ⋆ cell64 pPath (BitVec.ofNat 64 st'.pathlen) ⋆ Rest ⋆ F) m' →
      (∀ a, a ∈ m ↔ a ∈ m') → v3BcStep st valBs = some st' →
      JExt (boolU8 st'.seenBc, boolU8 st'.bcCa, boolU8 st'.hasPathlen,
        boolU8 st'.seenKu, st'.kuByte1.toBitVec, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i8], code := OpCode.zext 8 32,
               args := (Arg.var (boolU8 st.seenBc), ()) } fun sbW =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var sbW.fst, Arg.imm 0#32, ()) } fun dup =>
       .jnz (Arg.var dup.fst)
         (.jump dVal (Arg.imm 1000#32, Arg.var (boolU8 st.seenBc), Arg.var (boolU8 st.bcCa),
           Arg.var (boolU8 st.hasPathlen), Arg.var (boolU8 st.seenKu),
           Arg.var st.kuByte1.toBitVec, Arg.imm 0#32, ()))
         (.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1#32, ()) } fun sb1 =>
          .stackalloc 16 8 (ts := [i32, i8, i8, i32]) (fun pBc dBc =>
            .store (t := i64) (Arg.imm 0#64) (Arg.var pBc)
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var pBc, Arg.imm 8#64, ()) } fun u1 =>
             .store (t := i64) (Arg.imm 0#64) (Arg.var u1.fst)
             (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                      args := (Arg.imm 48#32, ()) } fun tg =>
              .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                (Arg.var pVal, Arg.var tg.fst, Arg.var pBc, ()) fun r1 =>
              .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                      args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
              .jnz (Arg.var ok1.fst)
                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var pVal, Arg.imm 8#64, ()) } fun vlp =>
                 .load i64 (Arg.var vlp.fst) fun vl =>
                 .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                         args := (Arg.var vl, Arg.imm 0#64, ()) } fun vn0 =>
                 .jnz (Arg.var vn0.fst)
                   (.jump dBc (Arg.imm 1000#32, Arg.var (boolU8 st.bcCa),
                     Arg.var (boolU8 st.hasPathlen), Arg.imm 0#32, ()))
                   (.group (sig := [[i8]]) (fun _ => Blocks.cons (fun ca =>
                     .group (sig := [[i8]]) (fun _ => Blocks.cons (fun hp =>
                       .jump dBc (Arg.imm 0#32, Arg.var ca.fst, Arg.var hp.fst, Arg.imm 0#32, ()))
                       Blocks.nil) fun JHp =>
                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var pBc, Arg.imm 8#64, ()) } fun blp =>
                     .load i64 (Arg.var blp.fst) fun bl =>
                     .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                             args := (Arg.var bl, Arg.imm 0#64, ()) } fun bgt =>
                     .jnz (Arg.var bgt.fst)
                       (.stackalloc 16 8 (ts := [i32, i8, i32]) (fun pPl dPl =>
                         .store (t := i64) (Arg.imm 0#64) (Arg.var pPl)
                         (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var pPl, Arg.imm 8#64, ()) } fun pu =>
                          .store (t := i64) (Arg.imm 0#64) (Arg.var pu.fst)
                          (.let_ { sig := [i8], code := OpCode.zext 8 32,
                                   args := (Arg.var ca.fst, ()) } fun cw =>
                           .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                   args := (Arg.var cw.fst, Arg.imm 0#32, ()) } fun c0 =>
                           .jnz (Arg.var c0.fst)
                             (.jump dPl (Arg.imm 1000#32, Arg.var (boolU8 st.hasPathlen),
                               Arg.imm 0#32, ()))
                             (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                      args := (Arg.imm 2#32, ()) } fun tg2 =>
                              .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                                (Arg.var pBc, Arg.var tg2.fst, Arg.var pPl, ()) fun r2 =>
                              .let_ { sig := [i32, i32],
                                      code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                      args := (Arg.var r2.fst, Arg.imm 0#32, ()) } fun ok2 =>
                              .jnz (Arg.var ok2.fst)
                                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var pBc, Arg.imm 8#64, ()) } fun blp2 =>
                                 .load i64 (Arg.var blp2.fst) fun bl2 =>
                                 .let_ { sig := [i64, i64],
                                         code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                         args := (Arg.var bl2, Arg.imm 0#64, ()) } fun bn0 =>
                                 .jnz (Arg.var bn0.fst)
                                   (.jump dPl (Arg.imm 1000#32, Arg.var (boolU8 st.hasPathlen),
                                     Arg.imm 0#32, ()))
                                   (.let_ { sig := [i32], code := OpCode.sext 32 64,
                                            args := (Arg.imm 0#32, ()) } fun s0 =>
                                    .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                            args := (Arg.var s0.fst, Arg.imm 8#64, ()) } fun m0 =>
                                    .let_ { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var pPath, Arg.var m0.fst, ()) } fun pp =>
                                    .call (as := [i64, i64]) (bs := [i32])
                                      "asym_parse_der_uint64_sat"
                                      (Arg.var pPl, Arg.var pp.fst, ()) fun r3 =>
                                    .let_ { sig := [i32, i32],
                                            code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                            args := (Arg.var r3.fst, Arg.imm 0#32, ()) } fun ok3 =>
                                    .jnz (Arg.var ok3.fst)
                                      (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                               args := (Arg.imm 1#32, ()) } fun hp1 =>
                                       .jump dPl (Arg.imm 0#32, Arg.var hp1.fst, Arg.imm 0#32, ()))
                                      (.jump dPl (Arg.imm 1000#32,
                                        Arg.var (boolU8 st.hasPathlen), Arg.imm 0#32, ()))))
                                (.jump dPl (Arg.imm 1000#32, Arg.var (boolU8 st.hasPathlen),
                                  Arg.imm 0#32, ())))))) fun r =>
                        .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun isOk =>
                        .jnz (Arg.var isOk.fst) (.jump JHp.fst (Arg.var r.snd.fst, ()))
                          (.jump dBc (Arg.imm 1000#32, Arg.var (boolU8 st.bcCa),
                            Arg.var (boolU8 st.hasPathlen), Arg.var r.snd.snd.fst, ())))
                       (.jump JHp.fst (Arg.var (boolU8 st.hasPathlen), ()))) Blocks.nil) fun JCa =>
                    .let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var pBc, Arg.imm 8#64, ()) } fun blp =>
                    .load i64 (Arg.var blp.fst) fun bl =>
                    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                            args := (Arg.var bl, Arg.imm 0#64, ()) } fun gt0 =>
                    .jnz (Arg.var gt0.fst)
                      (.load i64 (Arg.var pBc) fun bd =>
                       .let_ { sig := [i32], code := OpCode.sext 32 64,
                               args := (Arg.imm 0#32, ()) } fun z0 =>
                       .let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var bd, Arg.var z0.fst, ()) } fun a0 =>
                       .load i8 (Arg.var a0.fst) fun b0 =>
                       .let_ { sig := [i8], code := OpCode.zext 8 32,
                               args := (Arg.var b0, ()) } fun w0 =>
                       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                               args := (Arg.var w0.fst, Arg.imm 1#32, ()) } fun eq1 =>
                       .jnz (Arg.var eq1.fst)
                         (.stackalloc 16 8 (ts := [i32, i8, i32]) (fun pCb dCb =>
                           .store (t := i64) (Arg.imm 0#64) (Arg.var pCb)
                           (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var pCb, Arg.imm 8#64, ()) } fun u2 =>
                            .store (t := i64) (Arg.imm 0#64) (Arg.var u2.fst)
                            (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                     args := (Arg.imm 1#32, ()) } fun tg1 =>
                             .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                               (Arg.var pBc, Arg.var tg1.fst, Arg.var pCb, ()) fun rc1 =>
                             .let_ { sig := [i32, i32],
                                     code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                     args := (Arg.var rc1.fst, Arg.imm 0#32, ()) } fun okc =>
                             .jnz (Arg.var okc.fst)
                               (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var pCb, Arg.imm 8#64, ()) } fun cblp =>
                                .load i64 (Arg.var cblp.fst) fun cbl =>
                                .let_ { sig := [i64, i64],
                                        code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                        args := (Arg.var cbl, Arg.imm 1#64, ()) } fun cn1 =>
                                .jnz (Arg.var cn1.fst)
                                  (.jump dCb (Arg.imm 1000#32, Arg.var (boolU8 st.bcCa),
                                    Arg.imm 0#32, ()))
                                  (.group (sig := [[i8]]) (fun _ => Blocks.cons (fun rf =>
                                    .jump dCb (Arg.imm 0#32, Arg.var rf.fst, Arg.imm 0#32, ()))
                                    Blocks.nil) fun Jb =>
                                   .load i64 (Arg.var pCb) fun bd1 =>
                                   .let_ { sig := [i32], code := OpCode.sext 32 64,
                                           args := (Arg.imm 0#32, ()) } fun s0 =>
                                   .let_ { sig := [i64, i64], code := OpCode.add i64,
                                           args := (Arg.var bd1, Arg.var s0.fst, ()) } fun ba1 =>
                                   .load i8 (Arg.var ba1.fst) fun bb1 =>
                                   .let_ { sig := [i8], code := OpCode.zext 8 32,
                                           args := (Arg.var bb1, ()) } fun bw1 =>
                                   .let_ { sig := [i32, i32],
                                           code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                           args := (Arg.var bw1.fst, Arg.imm 255#32, ()) }
                                     fun eff =>
                                   .jnz (Arg.var eff.fst)
                                     (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                              args := (Arg.imm 1#32, ()) } fun t1 =>
                                      .jump Jb.fst (Arg.var t1.fst, ()))
                                     (.load i64 (Arg.var pCb) fun bd2 =>
                                      .let_ { sig := [i32], code := OpCode.sext 32 64,
                                              args := (Arg.imm 0#32, ()) } fun s1 =>
                                      .let_ { sig := [i64, i64], code := OpCode.add i64,
                                              args := (Arg.var bd2, Arg.var s1.fst, ()) } fun ba2 =>
                                      .load i8 (Arg.var ba2.fst) fun bb2 =>
                                      .let_ { sig := [i8], code := OpCode.zext 8 32,
                                              args := (Arg.var bb2, ()) } fun bw2 =>
                                      .let_ { sig := [i32, i32],
                                              code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                              args := (Arg.var bw2.fst, Arg.imm 0#32, ()) }
                                        fun nz =>
                                      .jnz (Arg.var nz.fst)
                                        (.jump dCb (Arg.imm 1000#32, Arg.var (boolU8 st.bcCa),
                                          Arg.imm 0#32, ()))
                                        (.jump Jb.fst (Arg.var (boolU8 st.bcCa), ())))))
                               (.jump dCb (Arg.imm 1000#32, Arg.var (boolU8 st.bcCa),
                                 Arg.imm 0#32, ()))))) fun r =>
                          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                  args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun isOk =>
                          .jnz (Arg.var isOk.fst) (.jump JCa.fst (Arg.var r.snd.fst, ()))
                            (.jump dBc (Arg.imm 1000#32, Arg.var (boolU8 st.bcCa),
                              Arg.var (boolU8 st.hasPathlen), Arg.var r.snd.snd.fst, ())))
                         (.jump JCa.fst (Arg.var (boolU8 st.bcCa), ())))
                      (.jump JCa.fst (Arg.var (boolU8 st.bcCa), ()))))
                (.jump dBc (Arg.imm 1000#32, Arg.var (boolU8 st.bcCa),
                  Arg.var (boolU8 st.hasPathlen), Arg.imm 0#32, ()))))) fun r =>
           .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                   args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun isOk =>
           .jnz (Arg.var isOk.fst)
             (.jump JExt (Arg.var sb1.fst, Arg.var r.snd.fst, Arg.var r.snd.snd.fst,
               Arg.var (boolU8 st.seenKu), Arg.var st.kuByte1.toBitVec, ()))
             (.jump dVal (Arg.imm 1000#32, Arg.var (boolU8 st.seenBc), Arg.var (boolU8 st.bcCa),
               Arg.var (boolU8 st.hasPathlen), Arg.var (boolU8 st.seenKu),
               Arg.var st.kuByte1.toBitVec, Arg.var r.snd.snd.snd.fst, ())))) m := by
  change ((BitVec.setWidth 32 (boolU8 st.seenBc) != 0#32) = true → _) ∧
    ((BitVec.setWidth 32 (boolU8 st.seenBc) != 0#32) = false → _)
  rw [bv8_zext32_ne0_iff]
  cases hsb : st.seenBc
  · refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
    obtain ⟨hcaF, _⟩ := hClean (by simp [hsb])
    have hca0 : boolU8 st.bcCa = 0#8 := by rw [hcaF]; rfl
    refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pBc m1 hm1 hDisj1 hNull1 dBc hdBc => ?_
    obtain ⟨hNull1', hpBcNe⟩ := hNull1 hNull
    have hm1S : (region pBc 16 ⋆ Eq (valCbs.At pVal) ⋆ cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆
        Rest ⋆ F) m1 := by have h := sep_subst_eq_l (by fperm hm1) hm; fperm h
    have hfb1F : X509FrameBytesReadable ro m1 F valCbs.data valBs :=
      frameBytesReadable_ro_inter hfb hDisj1
    have hFailBc : ∀ mF pl', (region pBc 16 ⋆ region pVal 16 ⋆ cell64 pPath pl' ⋆ Rest ⋆ F) mF →
        (∀ a, a ∈ m1 ↔ a ∈ mF) → v3BcStep st valBs = none →
        dBc (1000#32, boolU8 st.bcCa, boolU8 st.hasPathlen, 0#32, ()) mF :=
      fun mF pl' hmF hdomF hNone => by
        have hmPop := pop_region_same_dom hm1
          (by fperm hmF : ((region pVal 16 ⋆ cell64 pPath pl' ⋆ Rest ⋆ F) ⋆ region pBc 16) mF) hdomF
        exact hdBc (1000#32, boolU8 st.bcCa, boolU8 st.hasPathlen, 0#32, ()) mF _ hmPop
          fun m' ⟨hm', hdom'⟩ =>
            ⟨fun ht => absurd (show (1000#32 == 0#32) = true from ht) (by decide),
             fun _ => by have hf := hFail m' pl' hm' hdom' hNone; rwa [hsb] at hf⟩
    refine wpRoInd_call_der_u32_jnz hDer hpValNe hpBcNe hdNe hvalLen (by fperm hm1S)
      (frameBytesReadable_weaken_R hfb1F fun _ hmr =>
        ⟨cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆ Rest, by fperm hmr⟩) ?_ ?_
    · intro hNone
      exact hFailBc m1 _ (by have r := cbs_At_to_region (p := pVal) (by fperm hm1S); fperm r)
        (fun _ => Iff.rfl)
        (by have h30 : derGetTlv valBs 0x30 = none := hNone; simp [v3BcStep, hsb, h30])
    · intro bc0 vRem m2 hD30 hhdr30 hsum30 _ _ hm2 hdom2 _ _
      let hdr30 := valBs.length - (bc0.length + vRem.length)
      let cVal' : CBS :=
        { data := valCbs.data + BitVec.ofNat 64 hdr30 + BitVec.ofNat 64 bc0.length
          len := BitVec.ofNat 64 vRem.length }
      let cBc0 : CBS :=
        { data := valCbs.data + BitVec.ofNat 64 hdr30, len := BitVec.ofNat 64 bc0.length }
      have hm2ValR : (Eq (cBc0.At pBc) ⋆ cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆
          (region pVal 16 ⋆ Rest) ⋆ F) m2 := by
        have r := cbs_At_to_region (p := pVal) (by fperm hm2); fperm r
      refine ⟨cVal'.len, load_cbs_len_ro (p := pVal) (by fperm hm2), ?_⟩
      cases vRem with
      | cons bR rRest =>
        have hNe0 : (cVal'.len != 0#64) = true := by
          rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
          have hlt : (bR :: rRest).length < 2 ^ 64 := by have := valCbs.len.isLt; omega
          simp only [cVal', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this
        exact ⟨fun _ => hFailBc m2 _
            (by have r := cbs_At_to_region (p := pBc) (by fperm hm2ValR); fperm r) hdom2
            (by have h30 : derGetTlv valBs 0x30 = some (bc0, bR :: rRest) := hD30
                simp [v3BcStep, hsb, h30]),
          fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
      | nil =>
        have hEq0 : (cVal'.len != 0#64) = false := by simp [cVal']
        refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
        have hD30' : derGetTlv valBs 0x30 = some (bc0, []) := hD30
        have hBc0Len : bc0.length = cBc0.len.toNat := by
          simp [cBc0, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := valCbs.len.isLt; omega : bc0.length < 2 ^ 64)]
        have hfbBc0F : X509FrameBytesReadable ro m2 F cBc0.data bc0 := by
          have h := frameBytesReadable_slice
            (frameBytesReadable_ro_inter hfb1F (mem_inter_ro_of_same_dom hdom2))
            (off := hdr30) (len := bc0.length) (by omega) (hvalLen ▸ Nat.le_of_lt valCbs.len.isLt)
          exact (derGetTlv_some_slice hD30).2.2.1.symm ▸ h
        refine wpRoInd_join_group (fun (ca8, ()) m3 =>
            ∃ (ca : Bool) (cBc1 : CBS) (bc1 : List UInt8),
              ca8 = boolU8 ca ∧ bc1.length = cBc1.len.toNat ∧
              (Eq (cBc1.At pBc) ⋆ cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆
                (region pVal 16 ⋆ Rest) ⋆ F) m3 ∧
              (∀ a, a ∈ m1 ↔ a ∈ m3) ∧ cBc1.data ≠ 0#64 ∧
              X509FrameBytesReadable ro m3 F cBc1.data bc1 ∧
              v3OptBoolStep bc0 = some (ca, bc1)) ?_ ?_
        · rintro _ ⟨ca8, ⟨⟩⟩ m3 ⟨ca, cBc1, bc1, rfl, hbc1Len, hm3, hdom3, hBc1Ne, hfbBc1, hCaEq⟩
          refine wpRoInd_join_group (fun (hp8, ()) m4 =>
              ∃ st' : X509ExtState,
                hp8 = boolU8 st'.hasPathlen ∧ st'.bcCa = ca ∧ st'.seenBc = true ∧
                st'.seenKu = st.seenKu ∧ st'.kuByte1 = st.kuByte1 ∧ st'.pathlen < 2 ^ 64 ∧
                (region pBc 16 ⋆ cell64 pPath (BitVec.ofNat 64 st'.pathlen) ⋆
                  (region pVal 16 ⋆ Rest) ⋆ F) m4 ∧ (∀ a, a ∈ m1 ↔ a ∈ m4) ∧
                v3BcPlStep st ca bc1 = some st') ?_ ?_
          · rintro _ ⟨hp8, ⟨⟩⟩ m4 ⟨st', rfl, hcaE, hsbE, hkuE, hkbE, hplLt', hm4, hdom4, hRes⟩
            have hm4Pop := pop_region_same_dom hm1
              (by fperm hm4 : ((region pVal 16 ⋆ cell64 pPath (BitVec.ofNat 64 st'.pathlen) ⋆
                Rest ⋆ F) ⋆ region pBc 16) m4) hdom4
            refine hdBc (0#32, boolU8 ca, boolU8 st'.hasPathlen, 0#32, ()) m4 _ hm4Pop
              fun m' ⟨hm', hdom'⟩ =>
                ⟨fun _ => ?_,
                 fun hf => absurd (show (0#32 == 0#32) = false from hf) (by decide)⟩
            have hClean' : !st'.seenBc → st'.bcCa = false ∧ st'.hasPathlen = false := by
              rw [hsbE]; intro h; simp at h
            have hRes' := hOk st' m' hplLt' hClean' hm' hdom'
              (by simp [v3BcStep, hsb, hD30', hCaEq, hRes])
            rw [hsbE, hcaE, hkuE, hkbE] at hRes'; exact hRes'
          · intro JHp hJHp
            refine wpRoInd_v3_bc_pl hDer hPl hpBcNe hpPathNe
              (nullReserved_of_same_dom hdom3 hNull1')
              hBc1Ne hbc1Len hPlLt hm3 hfbBc1
              (fun m' pl' hm' hdom' hN => hFailBc m' pl' (by fperm hm')
                (fun a => (hdom3 a).trans (hdom' a)) (by simp [v3BcStep, hsb, hD30', hCaEq, hN]))
              fun st' m' hPlLt' hsb' hca' hku' hkb' hm' hdom' hS =>
                hJHp (boolU8 st'.hasPathlen, ()) m' ⟨st', rfl, hca', hsb', hku', hkb', hPlLt',
                  hm', fun a => (hdom3 a).trans (hdom' a), hS⟩
        · intro JCa hJCa
          rw [hca0]
          refine wpRoInd_v3_opt_bool
            (Rest := cell64 pPath (BitVec.ofNat 64 st.pathlen) ⋆ (region pVal 16 ⋆ Rest))
            (F := F)
            (kFail := fun r => .jump dBc (Arg.imm 1000#32, Arg.var 0#8,
              Arg.var (boolU8 st.hasPathlen), Arg.var r, ()))
            hDer hpBcNe (nullReserved_of_same_dom hdom2 hNull1')
            (ptr_add_ne_zero hdNe hNoWrap (by omega))
            (ptr_add_no_wrap hNoWrap (by omega)) hBc0Len (by fperm hm2ValR) hfbBc0F
            (fun m' hm' hdom' hN => by
              have hF := hFailBc m' _ (by fperm hm')
                (fun a => (hdom2 a).trans (hdom' a)) (by simp [v3BcStep, hsb, hD30', hN])
              rwa [hca0] at hF)
            fun ca cBc1 bc1 m3 hbc1Len hm3 hdom3 hBc1Ne _ hfbBc1 hCaEq =>
              hJCa (boolU8 ca, ()) m3 ⟨ca, cBc1, bc1, rfl, hbc1Len, by fperm hm3,
                fun a => (hdom2 a).trans (hdom3 a), hBc1Ne, hfbBc1, hCaEq⟩
  · refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
    have hf := hFail m _ (by have r := cbs_At_to_region (p := pVal) (by fperm hm); fperm r)
      (fun _ => Iff.rfl) (by simp [v3BcStep, hsb])
    rwa [hsb] at hf

/-- KeyUsage (`OID 2.5.29.15 = 55 1d 0f`) and unknown-critical-OID branch of v3 extensions loop. -/
public theorem wpRoInd_v3_ext_ku_or_other {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {pOid pVal : BitVec 64}
    {oidCbs valCbs : CBS} {oidBs valBs : List UInt8} {crit : Bool}
    {st : X509ExtState} {Rest F : Mem 64 → Prop} {m : Mem 64}
    {JExt : Cont [i8, i8, i8, i8, i8]} {dVal : Cont [i32, i8, i8, i8, i8, i8, i32]}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hOid : Γ.Has "asym_oid_eq3" (asymOidEq3Spec ro))
    (hBs : Γ.Has "asym_is_valid_bitstring" (asymIsValidBitstringSpec ro))
    (hpValNe : pVal ≠ 0#64) (hNull : x509NullReserved ro m)
    (hdValNe : valCbs.data ≠ 0#64) (hoidLen : oidBs.length = oidCbs.len.toNat)
    (hvalLen : valBs.length = valCbs.len.toNat)
    (hm : (Eq (oidCbs.At pOid) ⋆ Eq (valCbs.At pVal) ⋆ Rest ⋆ F) m)
    (hbrOid : BytesReadable ro m oidCbs.data oidBs)
    (hfbVal : X509FrameBytesReadable ro m F valCbs.data valBs)
    (hFail : ∀ m', (region pOid 16 ⋆ region pVal 16 ⋆ Rest ⋆ F) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      v3KuOrOtherStep st oidBs valBs crit = none →
      dVal (1000#32, boolU8 st.seenBc, boolU8 st.bcCa, boolU8 st.hasPathlen,
        boolU8 st.seenKu, st.kuByte1.toBitVec, 0#32, ()) m')
    (hOk : ∀ (st' : X509ExtState) (m' : Mem 64),
      (region pOid 16 ⋆ region pVal 16 ⋆ Rest ⋆ F) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      v3KuOrOtherStep st oidBs valBs crit = some st' →
      JExt (boolU8 st'.seenBc, boolU8 st'.bcCa, boolU8 st'.hasPathlen,
        boolU8 st'.seenKu, st'.kuByte1.toBitVec, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i8, i8]]) (fun _ => Blocks.cons (fun r =>
        .jump JExt (Arg.var (boolU8 st.seenBc), Arg.var (boolU8 st.bcCa),
          Arg.var (boolU8 st.hasPathlen), Arg.var r.fst, Arg.var r.snd.fst, ())) Blocks.nil)
        fun JKu =>
       .load i64 (Arg.var pOid) fun lo =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var pOid, Arg.imm 8#64, ()) } fun hp =>
       .load i64 (Arg.var hp.fst) fun hi =>
       .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 85#32, ()) } fun c0 =>
       .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 29#32, ()) } fun c1 =>
       .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 15#32, ()) } fun c2 =>
       .call (as := [i64, i64, i8, i8, i8]) (bs := [i32]) "asym_oid_eq3"
         (Arg.var lo, Arg.var hi, Arg.var c0.fst, Arg.var c1.fst, Arg.var c2.fst, ()) fun rc =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var rc.fst, Arg.imm 0#32, ()) } fun isKu =>
       .jnz (Arg.var isKu.fst)
         (.let_ { sig := [i8], code := OpCode.zext 8 32,
                  args := (Arg.var (boolU8 st.seenKu), ()) } fun skW =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                  args := (Arg.var skW.fst, Arg.imm 0#32, ()) } fun dup =>
          .jnz (Arg.var dup.fst)
            (.jump dVal (Arg.imm 1000#32, Arg.var (boolU8 st.seenBc), Arg.var (boolU8 st.bcCa),
              Arg.var (boolU8 st.hasPathlen), Arg.var (boolU8 st.seenKu),
              Arg.var st.kuByte1.toBitVec, Arg.imm 0#32, ()))
            (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                     args := (Arg.imm 1#32, ()) } fun sk1 =>
             .stackalloc 16 8 (ts := [i32, i8, i32]) (fun pKb dKb =>
               .store (t := i64) (Arg.imm 0#64) (Arg.var pKb)
               (.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var pKb, Arg.imm 8#64, ()) } fun u1 =>
                .store (t := i64) (Arg.imm 0#64) (Arg.var u1.fst)
                (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                         args := (Arg.imm 3#32, ()) } fun tg =>
                 .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                   (Arg.var pVal, Arg.var tg.fst, Arg.var pKb, ()) fun r1 =>
                 .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                         args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
                 .jnz (Arg.var ok1.fst)
                   (.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var pVal, Arg.imm 8#64, ()) } fun vlp =>
                    .load i64 (Arg.var vlp.fst) fun vl =>
                    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                            args := (Arg.var vl, Arg.imm 0#64, ()) } fun vn0 =>
                    .jnz (Arg.var vn0.fst)
                      (.jump dKb (Arg.imm 1000#32, Arg.var st.kuByte1.toBitVec, Arg.imm 0#32, ()))
                      (.call (as := [i64]) (bs := [i32]) "asym_is_valid_bitstring"
                         (Arg.var pKb, ()) fun r2 =>
                       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                               args := (Arg.var r2.fst, Arg.imm 0#32, ()) } fun ok2 =>
                       .jnz (Arg.var ok2.fst)
                         (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var pKb, Arg.imm 8#64, ()) } fun klp =>
                          .load i64 (Arg.var klp.fst) fun kl =>
                          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                                  args := (Arg.var kl, Arg.imm 2#64, ()) } fun lt2 =>
                          .jnz (Arg.var lt2.fst)
                            (.jump dKb (Arg.imm 1000#32, Arg.var st.kuByte1.toBitVec,
                              Arg.imm 0#32, ()))
                            (.load i64 (Arg.var pKb) fun kd =>
                             .let_ { sig := [i32], code := OpCode.sext 32 64,
                                     args := (Arg.imm 1#32, ()) } fun s1 =>
                             .let_ { sig := [i64, i64], code := OpCode.add i64,
                                     args := (Arg.var kd, Arg.var s1.fst, ()) } fun ka1 =>
                             .load i8 (Arg.var ka1.fst) fun kb1 =>
                             .jump dKb (Arg.imm 0#32, Arg.var kb1, Arg.imm 0#32, ())))
                         (.jump dKb (Arg.imm 1000#32, Arg.var st.kuByte1.toBitVec,
                           Arg.imm 0#32, ()))))
                   (.jump dKb (Arg.imm 1000#32, Arg.var st.kuByte1.toBitVec,
                     Arg.imm 0#32, ()))))) fun r =>
              .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                      args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun isOk =>
              .jnz (Arg.var isOk.fst) (.jump JKu.fst (Arg.var sk1.fst, Arg.var r.snd.fst, ()))
                (.jump dVal (Arg.imm 1000#32, Arg.var (boolU8 st.seenBc), Arg.var (boolU8 st.bcCa),
                  Arg.var (boolU8 st.hasPathlen), Arg.var (boolU8 st.seenKu),
                  Arg.var st.kuByte1.toBitVec, Arg.var r.snd.snd.fst, ()))))
         (.group (sig := [[Ty.bool]]) (fun _ => Blocks.cons (fun kc =>
           .let_ { sig := [Ty.bool], code := OpCode.ofBool 32,
                   args := (Arg.var kc.fst, ()) } fun kci =>
           .let_ { sig := [i8], code := OpCode.zext 8 32,
                   args := (Arg.var (boolU8 crit), ()) } fun cw =>
           .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                   args := (Arg.var cw.fst, Arg.imm 0#32, ()) } fun cn =>
           .jnz (Arg.var cn.fst)
             (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                      args := (Arg.var kci.fst, Arg.imm 0#32, ()) } fun k0 =>
              .jnz (Arg.var k0.fst)
                (.jump dVal (Arg.imm 1000#32, Arg.var (boolU8 st.seenBc), Arg.var (boolU8 st.bcCa),
                  Arg.var (boolU8 st.hasPathlen), Arg.var (boolU8 st.seenKu),
                  Arg.var st.kuByte1.toBitVec, Arg.imm 0#32, ()))
                (.jump JKu.fst (Arg.var (boolU8 st.seenKu), Arg.var st.kuByte1.toBitVec, ())))
             (.jump JKu.fst (Arg.var (boolU8 st.seenKu), Arg.var st.kuByte1.toBitVec, ())))
           Blocks.nil) fun JKC =>
          .load i64 (Arg.var pOid) fun lo1 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var pOid, Arg.imm 8#64, ()) } fun hp1 =>
          .load i64 (Arg.var hp1.fst) fun hi1 =>
          .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 85#32, ()) } fun a0 =>
          .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 29#32, ()) } fun a1 =>
          .let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 17#32, ()) } fun a2 =>
          .call (as := [i64, i64, i8, i8, i8]) (bs := [i32]) "asym_oid_eq3"
            (Arg.var lo1, Arg.var hi1, Arg.var a0.fst, Arg.var a1.fst, Arg.var a2.fst, ()) fun r1 =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                  args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun q1 =>
          .jnz (Arg.var q1.fst) (.jump JKC.fst (Arg.imm true, ()))
            (.load i64 (Arg.var pOid) fun lo2 =>
             .let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var pOid, Arg.imm 8#64, ()) } fun hp2 =>
             .load i64 (Arg.var hp2.fst) fun hi2 =>
             .let_ { sig := [i32], code := OpCode.trunc 32 8,
                     args := (Arg.imm 85#32, ()) } fun b0 =>
             .let_ { sig := [i32], code := OpCode.trunc 32 8,
                     args := (Arg.imm 29#32, ()) } fun b1 =>
             .let_ { sig := [i32], code := OpCode.trunc 32 8,
                     args := (Arg.imm 37#32, ()) } fun b2 =>
             .call (as := [i64, i64, i8, i8, i8]) (bs := [i32]) "asym_oid_eq3"
               (Arg.var lo2, Arg.var hi2, Arg.var b0.fst, Arg.var b1.fst, Arg.var b2.fst, ())
               fun r2 =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                     args := (Arg.var r2.fst, Arg.imm 0#32, ()) } fun q2 =>
             .jnz (Arg.var q2.fst) (.jump JKC.fst (Arg.imm true, ()))
               (.jump JKC.fst (Arg.imm false, ()))))) m := by
  have hmReg : (region pOid 16 ⋆ region pVal 16 ⋆ Rest ⋆ F) m := by
    have r1 := cbs_At_to_region (p := pOid) (by fperm hm)
    have r2 := cbs_At_to_region (p := pVal) (by fperm r1); fperm r2
  refine wpRoInd_join_group (fun (sk, kb, ()) mj =>
      ∃ st' : X509ExtState,
        sk = boolU8 st'.seenKu ∧ kb = st'.kuByte1.toBitVec ∧
        st'.seenBc = st.seenBc ∧ st'.bcCa = st.bcCa ∧ st'.hasPathlen = st.hasPathlen ∧
        (region pOid 16 ⋆ region pVal 16 ⋆ Rest ⋆ F) mj ∧ (∀ a, a ∈ m ↔ a ∈ mj) ∧
        v3KuOrOtherStep st oidBs valBs crit = some st')
    (fun _ ⟨sk, kb, ⟨⟩⟩ mj ⟨st', hskE, hkbE, h1, h2, h3, hmj, hdom, hRes⟩ => by
      subst hskE; subst hkbE
      have hRes' := hOk st' mj hmj hdom hRes
      rw [h1, h2, h3] at hRes'; exact hRes') fun JKu hJKu => ?_
  refine wpRoInd_call_oid_ptr_jnz hOid hoidLen (by fperm hm) hbrOid ?_ ?_
  · intro hIsKu
    have hKuEq : (oidBs == [0x55, 0x1d, 0x0f]) = true := by rw [hIsKu]; rfl
    change ((BitVec.setWidth 32 (boolU8 st.seenKu) != 0#32) = true → _) ∧
      ((BitVec.setWidth 32 (boolU8 st.seenKu) != 0#32) = false → _)
    rw [bv8_zext32_ne0_iff]
    cases hsk : st.seenKu
    · refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
      refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pKb m1 hm1 hDisj1 hNull1 dKb hdKb => ?_
      obtain ⟨_, hpKbNe⟩ := hNull1 hNull
      have hm1S : (region pKb 16 ⋆ Eq (oidCbs.At pOid) ⋆ Eq (valCbs.At pVal) ⋆ Rest ⋆ F) m1 := by
        have h := sep_subst_eq_l (by fperm hm1) hm; fperm h
      have hfb1F : X509FrameBytesReadable ro m1 F valCbs.data valBs :=
        frameBytesReadable_ro_inter hfbVal hDisj1
      have hFailKb : ∀ mF, (region pKb 16 ⋆ region pOid 16 ⋆ region pVal 16 ⋆ Rest ⋆ F) mF →
          (∀ a, a ∈ m1 ↔ a ∈ mF) → v3KuOrOtherStep st oidBs valBs crit = none →
          dKb (1000#32, st.kuByte1.toBitVec, 0#32, ()) mF := fun mF hmF hdomF hN => by
        have hmPop := pop_region_same_dom hm1
          (by fperm hmF : ((region pOid 16 ⋆ region pVal 16 ⋆ Rest ⋆ F) ⋆ region pKb 16) mF) hdomF
        exact hdKb (1000#32, st.kuByte1.toBitVec, 0#32, ()) mF _ hmPop fun m' ⟨hm', hdom'⟩ =>
          ⟨fun ht => absurd (show (1000#32 == 0#32) = true from ht) (by decide),
           fun _ => by have hf := hFail m' hm' hdom' hN; rwa [hsk] at hf⟩
      refine wpRoInd_call_der_u32_jnz hDer hpValNe hpKbNe hdValNe hvalLen (by fperm hm1S)
        (frameBytesReadable_weaken_R hfb1F fun _ hmr =>
          ⟨Eq (oidCbs.At pOid) ⋆ Rest, by fperm hmr⟩) ?_ ?_
      · intro hNone
        exact hFailKb m1 (by have r1 := cbs_At_to_region (p := pOid) (by fperm hm1S)
                             have r2 := cbs_At_to_region (p := pVal) (by fperm r1); fperm r2)
          (fun _ => Iff.rfl)
          (by have h03 : derGetTlv valBs 0x03 = none := hNone
              simp [v3KuOrOtherStep, hKuEq, hsk, h03])
      · intro kuBits vRem m2 hD03 hhdr03 hsum03 _ _ hm2 hdom2 _ hfbKu
        let hdr03 := valBs.length - (kuBits.length + vRem.length)
        let cVal' : CBS :=
          { data := valCbs.data + BitVec.ofNat 64 hdr03 + BitVec.ofNat 64 kuBits.length
            len := BitVec.ofNat 64 vRem.length }
        let cKb : CBS :=
          { data := valCbs.data + BitVec.ofNat 64 hdr03, len := BitVec.ofNat 64 kuBits.length }
        have hm2Reg : (region pKb 16 ⋆ region pOid 16 ⋆ region pVal 16 ⋆ Rest ⋆ F) m2 := by
          have r1 := cbs_At_to_region (p := pKb) (by fperm hm2)
          have r2 := cbs_At_to_region (p := pOid) (by fperm r1)
          have r3 := cbs_At_to_region (p := pVal) (by fperm r2); fperm r3
        refine ⟨cVal'.len, load_cbs_len_ro (p := pVal) (by fperm hm2), ?_⟩
        cases vRem with
        | cons bR rR =>
          have hNe0 : (cVal'.len != 0#64) = true := by
            rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
            have hlt : (bR :: rR).length < 2 ^ 64 := by have := valCbs.len.isLt; omega
            simp only [cVal', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this
          exact ⟨fun _ => hFailKb m2 hm2Reg hdom2
              (by have h03 : derGetTlv valBs 0x03 = some (kuBits, bR :: rR) := hD03
                  simp [v3KuOrOtherStep, hKuEq, hsk, h03]),
            fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
        | nil =>
          have hEq0 : (cVal'.len != 0#64) = false := by simp [cVal']
          refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
          have hKbLen : kuBits.length = cKb.len.toNat := by
            simp [cKb, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by have := valCbs.len.isLt; omega : kuBits.length < 2 ^ 64)]
          have hBrKb : BytesReadable ro m2 cKb.data kuBits :=
            bytesReadable_of_frame (by fperm hm2) hfbKu
          refine wpRoInd_call_is_valid_bitstring hBs hpKbNe hKbLen (by fperm hm2) hBrKb ?_
          cases hValid : derBitstringValid kuBits
          · refine wpRoInd_jnz_ne0_0 (hFailKb m2 hm2Reg hdom2 ?_)
            have h03 : derGetTlv valBs 0x03 = some (kuBits, []) := hD03
            simp [v3KuOrOtherStep, hKuEq, hsk, h03, hValid]
          · refine wpRoInd_jnz_ne0_1 ⟨cKb.len, load_cbs_len_ro (p := pKb) (by fperm hm2), ?_⟩
            by_cases hlt2 : kuBits.length < 2
            · have hUlt : cKb.len.ult 2#64 = true := by
                simp only [BitVec.ult, ← hKbLen, show (2#64 : BitVec 64).toNat = 2 from rfl,
                  decide_eq_true_eq]; exact hlt2
              exact ⟨fun _ => hFailKb m2 hm2Reg hdom2 (by
                  have h03 : derGetTlv valBs 0x03 = some (kuBits, []) := hD03
                  simp [v3KuOrOtherStep, hKuEq, hsk, h03, hValid, hlt2]),
                fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
            have hUltF : cKb.len.ult 2#64 = false := by
              simp only [BitVec.ult, ← hKbLen, show (2#64 : BitVec 64).toNat = 2 from rfl,
                decide_eq_false_iff_not]; exact hlt2
            refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
            have hLd1 := load_byte_of_bytesReadable hBrKb (i := 1) (by omega)
              (by have := valCbs.len.isLt; omega)
            refine ⟨cKb.data, load_cbs_data_ro (p := pKb) (by fperm hm2),
              (kuBits[1]'(by omega)).toBitVec, by
                dsimp only [Arg.val, lift2, i64]
                rw [Base.bv64_signExtend_one]; exact hLd1, ?_⟩
            have hm2Pop := pop_region_same_dom hm1
              (by fperm hm2Reg : ((region pOid 16 ⋆ region pVal 16 ⋆ Rest ⋆ F) ⋆
                region pKb 16) m2) hdom2
            refine hdKb (0#32, (kuBits[1]'(by omega)).toBitVec, 0#32, ()) m2 _ hm2Pop
              fun m' ⟨hm', hdom'⟩ => by
                change ((0#32 == 0#32) = true → _) ∧ ((0#32 == 0#32) = false → _)
                refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
                have hGet1 : kuBits.getD 1 0 = kuBits[1]'(by omega) := by
                  simp [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by omega : 1 < kuBits.length)]
                exact hJKu (1#8, (kuBits[1]'(by omega)).toBitVec, ()) m'
                  ⟨{ st with seenKu := true, kuByte1 := kuBits.getD 1 0 }, rfl, by rw [hGet1],
                    rfl, rfl, rfl, hm', hdom', by
                      have h03 : derGetTlv valBs 0x03 = some (kuBits, []) := hD03
                      simp [v3KuOrOtherStep, hKuEq, hsk, h03, hValid, hlt2]⟩
    · refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      have hf := hFail m hmReg (fun _ => Iff.rfl) (by simp [v3KuOrOtherStep, hKuEq, hsk])
      rwa [hsk] at hf
  · intro hNotKu
    have hKuF : (oidBs == [0x55, 0x1d, 0x0f]) = false := beq_eq_false_iff_ne.mpr hNotKu
    let knownCrit : Bool := oidBs == [0x55, 0x1d, 0x11] || oidBs == [0x55, 0x1d, 0x25]
    refine wpRoInd_join_group (fun (kc, ()) mj => mj = m ∧ kc = knownCrit) ?_ ?_
    · rintro _ ⟨kc, ⟨⟩⟩ mj h; rcases h with ⟨hmj, rfl⟩; subst mj
      change ((BitVec.setWidth 32 (boolU8 crit) != 0#32) = true → _) ∧
        ((BitVec.setWidth 32 (boolU8 crit) != 0#32) = false → _)
      rw [bv8_zext32_ne0_iff]
      cases hcr : crit
      · exact ⟨fun ht => absurd ht (by decide), fun _ => hJKu (boolU8 st.seenKu,
          st.kuByte1.toBitVec, ()) m ⟨st, rfl, rfl, rfl, rfl, rfl, hmReg, fun _ => Iff.rfl,
          by simp [v3KuOrOtherStep, hKuF, hcr]⟩⟩
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      cases hkc : knownCrit
      · exact ⟨fun _ => hFail m hmReg (fun _ => Iff.rfl) (by
            simp [v3KuOrOtherStep, hKuF, hcr]; simp [knownCrit] at hkc; exact hkc),
          fun hf => absurd hf (by decide)⟩
      · exact ⟨fun ht => absurd ht (by decide), fun _ => hJKu (boolU8 st.seenKu,
          st.kuByte1.toBitVec, ()) m ⟨st, rfl, rfl, rfl, rfl, rfl, hmReg, fun _ => Iff.rfl,
          by simp [v3KuOrOtherStep, hKuF, hcr]; simp [knownCrit] at hkc; exact hkc.resolve_left⟩⟩
    · intro JKC hJKC
      refine wpRoInd_call_oid_ptr_jnz hOid hoidLen (by fperm hm) hbrOid
        (fun h11 => hJKC (true, ()) m ⟨rfl, by simp [knownCrit, h11]⟩) fun hN11 => ?_
      refine wpRoInd_call_oid_ptr_jnz hOid hoidLen (by fperm hm) hbrOid
        (fun h25 => hJKC (true, ()) m ⟨rfl, by simp [knownCrit, h25]⟩) fun hN25 =>
        hJKC (false, ()) m ⟨rfl, by
          have h1 : oidBs ≠ [0x55, 0x1d, 0x11] := hN11
          have h2 : oidBs ≠ [0x55, 0x1d, 0x25] := hN25
          simp [knownCrit, h1, h2]⟩

#assert_std3 pop_region_same_dom
#assert_std3 inter_ro_empty_of_sub
#assert_std3 x509Fbr_of_bytesReadable
#assert_std3 parseDerUint64Sat_lt
#assert_std3 bv8_zext32_ne0_iff
#assert_std3 bv8_zext32_eq0_iff
#assert_std3 bv8_and_mask_eq0_iff
#assert_std3 wpRoInd_call_oid_ptr_jnz
#assert_std3 wpRoInd_v3_opt_uid
#assert_std3 wpRoInd_v3_opt_bool
#assert_std3 wpRoInd_v3_policy
#assert_std3 wpRoInd_v3_ext_bc
#assert_std3 wpRoInd_v3_ext_ku_or_other

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
