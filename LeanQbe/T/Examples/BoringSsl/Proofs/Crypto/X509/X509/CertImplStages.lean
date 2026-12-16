/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.DerHelpers
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.V3ExtHelpers
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.CertHelpers
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Stage Helpers for `asym_extract_ed25519_cert_impl`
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

public abbrev tbsVerValStep (tbs0 : List UInt8) : Option (Nat × List UInt8) :=
  match tbs0 with
  | 0xa0 :: _ =>
    match derGetTlv tbs0 0xa0 with
    | some (verWrap, tbsRest) =>
      match derGetTlv verWrap 0x02 with
      | some ([v], []) => if decide (v.toNat > 2) then none else some (v.toNat, tbsRest)
      | _ => none
    | _ => none
  | _ => some (0, tbs0)

public abbrev certSpkiExtStep (tbs6 : List UInt8) (ver certMode depthBelow : Nat) :
    Option (List UInt8) :=
  match derGetTlv tbs6 0x30 with
  | none => none
  | some (spki, tbs7) =>
    match derGetTlv spki 0x30 with
    | none => none
    | some (spkiAlg, spki1) =>
      if !isEd25519AlgSeq spkiAlg then none
      else match derGetTlv spki1 0x03 with
      | some (pkBits, []) =>
        if pkBits.length != 33 || pkBits.getD 0 1 != 0 then none
        else if !checkV3ExtensionsFull tbs7 ver certMode depthBelow then none
        else some (pkBits.drop 1)
      | _ => none

/-- Allocate a zero-initialized 14-byte stack buffer (`u8 buf[14]`, align 1). -/
public theorem wpRoInd_sa_buf14_zero {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m)
    (hbody : ∀ (p : BitVec 64) (m1 : Mem 64), (region p 14 ⋆ H) m1 →
      (m.inter ro.mem = ∅ → m1.inter ro.mem = ∅) →
      (x509NullReserved ro m → x509NullReserved ro m1 ∧ p ≠ 0#64) →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p 14) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p 14) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p 14) m_out) (body p done) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc 14 1 (fun p done =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p)
      (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p, Arg.imm 8#64, ()) }
        fun q1 => .store (t := i32) (Arg.imm 0#32) (Arg.var q1.fst)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var p, Arg.imm 12#64, ()) }
          fun q2 => .store (t := i16) (Arg.imm 0#16) (Arg.var q2.fst) (body p done)))) k) m := by
  refine wpRoInd_sa_region hm ⟨by decide, ⟨16, rfl⟩, by decide⟩
    fun p m0 hm0 hDisj0 _ hNull0 _ done hdone => ?_
  have hmSplit : (region p 8 ⋆ region (p + 8#64) 4 ⋆ region (p + 12#64) 2 ⋆ H) m0 := by
    rw [show (14 : Nat) = 8 + 6 from rfl, region_split (a := p) (by decide)] at hm0
    rw [show (6 : Nat) = 4 + 2 from rfl, region_split (a := p + 8#64) (by decide)] at hm0
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 4#64 = 12#64 by decide] at hm0
    fperm hm0
  obtain ⟨v0, h0⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
    (by fperm hmSplit : (region p 8 ⋆ (region (p + 8#64) 4 ⋆ region (p + 12#64) 2 ⋆ H)) m0))
  obtain ⟨s0, m1⟩ := store_cell (t := i64) 0#64 (by decide) h0
  refine ⟨s0, ?_⟩
  obtain ⟨v1, h1⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 4) h)
    (by fperm m1 : (region (p + 8#64) 4 ⋆ (cell (t := i64) p 0#64 ⋆
      region (p + 12#64) 2 ⋆ H)) _))
  obtain ⟨s1, m2⟩ := store_cell (t := i32) 0#32 (by decide) h1
  refine ⟨s1, ?_⟩
  obtain ⟨v2, h2⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 2) h)
    (by fperm m2 : (region (p + 12#64) 2 ⋆ (cell (t := i32) (p + 8#64) 0#32 ⋆
      cell (t := i64) p 0#64 ⋆ H)) _))
  obtain ⟨s2, m3⟩ := store_cell (t := i16) 0#16 (by decide) h2
  refine ⟨s2, ?_⟩
  have hm3Reg : (region p 14 ⋆ H)
      (storeMem (storeMem (storeMem m0 i64 p 0#64) i32 (p + 8#64) 0#32) i16 (p + 12#64) 0#16) :=
    by
      have r2 := sep_mono (fun _ h => cell_to_region (b := 2) h) m3
      have r1 := sep_mono (fun _ h => cell_to_region (b := 4) h) (by fperm r2)
      have r0 := sep_mono (fun _ h => cell_to_region (b := 8) h) (by fperm r1)
      rw [show (14 : Nat) = 8 + 6 from rfl, region_split (a := p) (by decide),
        show (6 : Nat) = 4 + 2 from rfl, region_split (a := p + 8#64) (by decide),
        BitVec.add_assoc, show (8#64 : BitVec 64) + 4#64 = 12#64 by decide]
      fperm r0
  exact hbody p _ hm3Reg
    (fun hd => storeMem_inter_eq_empty_of_disjoint
      (storeMem_inter_eq_empty_of_disjoint
        (storeMem_inter_eq_empty_of_disjoint (hDisj0 hd) s0) s1) s2)
    (fun hn => let ⟨hn0, hp⟩ := hNull0 hn
      ⟨nullReserved_of_store (nullReserved_of_store (nullReserved_of_store hn0)), hp (by decide)⟩)
    done hdone

/-- Optional `[0] EXPLICIT INTEGER` version block in `asym_extract_ed25519_cert_impl` returning
the parsed `version : i8` (`0` if omitted, `v` if present with `v ≤ 2`). -/
public theorem wpRoInd_tbs_opt_ver_val {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {pTbs certPtr : BitVec 64} {tbsEnd certLen : Nat}
    {tbs0 : List UInt8} {Rest F : Mem 64 → Prop} {m : Mem 64} {J : Cont [i8]} {dFail : Cont [i32]}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hpTbsNe : pTbs ≠ 0#64) (hNull : x509NullReserved ro m)
    (hCertNe : certPtr ≠ 0#64) (hCertNW : certPtr.toNat + certLen < 2 ^ 64)
    (hEndLe : tbsEnd ≤ certLen) (hTbsLe : tbs0.length ≤ tbsEnd)
    (hm : (Eq (({ data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs0.length),
                  len := BitVec.ofNat 64 tbs0.length } : CBS).At pTbs) ⋆ Rest ⋆ F) m)
    (hfb : X509FrameBytesReadable ro m F
      (certPtr + BitVec.ofNat 64 (tbsEnd - tbs0.length)) tbs0)
    (hFail : ∀ m', (region pTbs 16 ⋆ Rest ⋆ F) m' → (∀ a, a ∈ m ↔ a ∈ m') →
      tbsVerValStep tbs0 = none → dFail (0#32, ()) m')
    (hOk : ∀ (ver : Nat) (tbs1 : List UInt8) (m' : Mem 64),
      ver ≤ 2 → tbs1.length ≤ tbs0.length →
      (Eq (({ data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length),
              len := BitVec.ofNat 64 tbs1.length } : CBS).At pTbs) ⋆ Rest ⋆ F) m' →
      (∀ a, a ∈ m ↔ a ∈ m') →
      X509FrameBytesReadable ro m' F
        (certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length)) tbs1 →
      tbsVerValStep tbs0 = some (ver, tbs1) → J (BitVec.ofNat 8 ver, ()) m') :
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
                  args := (Arg.var w0.fst, Arg.imm 160#32, ()) } fun eqA0 =>
          .jnz (Arg.var eqA0.fst)
            (.stackalloc 16 8 (ts := [i32, i8, i32]) (fun pVw dVw =>
              .store (t := i64) (Arg.imm 0#64) (Arg.var pVw)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var pVw, Arg.imm 8#64, ()) } fun u1 =>
               .store (t := i64) (Arg.imm 0#64) (Arg.var u1.fst)
               (.stackalloc 16 8 (ts := [i32, i8, i32]) (fun pVi dVi =>
                 .store (t := i64) (Arg.imm 0#64) (Arg.var pVi)
                 (.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var pVi, Arg.imm 8#64, ()) } fun u2 =>
                  .store (t := i64) (Arg.imm 0#64) (Arg.var u2.fst)
                  (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                           args := (Arg.imm 160#32, ()) } fun tgA =>
                   .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                     (Arg.var pTbs, Arg.var tgA.fst, Arg.var pVw, ()) fun r1 =>
                   .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                           args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
                   .jnz (Arg.var ok1.fst)
                     (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                              args := (Arg.imm 2#32, ()) } fun tg2 =>
                      .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                        (Arg.var pVw, Arg.var tg2.fst, Arg.var pVi, ()) fun r2 =>
                      .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                              args := (Arg.var r2.fst, Arg.imm 0#32, ()) } fun ok2 =>
                      .jnz (Arg.var ok2.fst)
                        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var pVw, Arg.imm 8#64, ()) } fun vlp =>
                         .load i64 (Arg.var vlp.fst) fun vl =>
                         .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                 args := (Arg.var vl, Arg.imm 0#64, ()) } fun vn0 =>
                         .jnz (Arg.var vn0.fst)
                           (.jump dVi (Arg.imm 1000#32, Arg.var 0#8, Arg.imm 0#32, ()))
                           (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var pVi, Arg.imm 8#64, ()) } fun ilp =>
                            .load i64 (Arg.var ilp.fst) fun il =>
                            .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                    args := (Arg.var il, Arg.imm 1#64, ()) } fun in1 =>
                            .jnz (Arg.var in1.fst)
                              (.jump dVi (Arg.imm 1000#32, Arg.var 0#8, Arg.imm 0#32, ()))
                              (.load i64 (Arg.var pVi) fun vid =>
                               .let_ { sig := [i32], code := OpCode.sext 32 64,
                                       args := (Arg.imm 0#32, ()) } fun s0 =>
                               .let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (Arg.var vid, Arg.var s0.fst, ()) } fun va0 =>
                               .load i8 (Arg.var va0.fst) fun vb =>
                               .let_ { sig := [i8], code := OpCode.zext 8 32,
                                       args := (Arg.var vb, ()) } fun vw =>
                               .let_ { sig := [i32, i32],
                                       code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                                       args := (Arg.var vw.fst, Arg.imm 2#32, ()) } fun gt2 =>
                               .jnz (Arg.var gt2.fst)
                                 (.jump dVi (Arg.imm 1000#32, Arg.var 0#8, Arg.imm 0#32, ()))
                                 (.load i64 (Arg.var pVi) fun vid2 =>
                                  .let_ { sig := [i32], code := OpCode.sext 32 64,
                                          args := (Arg.imm 0#32, ()) } fun s1 =>
                                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var vid2, Arg.var s1.fst, ()) } fun va1 =>
                                  .load i8 (Arg.var va1.fst) fun vb2 =>
                                  .jump dVi (Arg.imm 0#32, Arg.var vb2, Arg.imm 0#32, ())))))
                        (.jump dVi (Arg.imm 1000#32, Arg.var 0#8, Arg.imm 0#32, ())))
                     (.jump dVi (Arg.imm 1000#32, Arg.var 0#8, Arg.imm 0#32, ()))))) fun r =>
                .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                        args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun ok =>
                .jnz (Arg.var ok.fst)
                  (.jump dVw (Arg.imm 0#32, Arg.var r.snd.fst, Arg.imm 0#32, ()))
                  (.jump dVw (Arg.imm 1000#32, Arg.var 0#8, Arg.var r.snd.snd.fst, ()))))) fun r =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                     args := (Arg.var r.fst, Arg.imm 0#32, ()) } fun ok =>
             .jnz (Arg.var ok.fst) (.jump J (Arg.var r.snd.fst, ()))
               (.jump dFail (Arg.var r.snd.snd.fst, ())))
            (.jump J (Arg.var 0#8, ())))
         (.jump J (Arg.var 0#8, ()))) m := by
  let cTbs0 : CBS :=
    { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs0.length), len := BitVec.ofNat 64 tbs0.length }
  have hTbsFit : tbs0.length < 2 ^ 64 := by omega
  have hTbsLen : tbs0.length = cTbs0.len.toNat := by
    simp [cTbs0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTbsFit]
  refine ⟨cTbs0.len, load_cbs_len_ro (p := pTbs) (by fperm hm), ?_⟩
  cases tbs0 with
  | nil =>
    exact ⟨fun ht => absurd (show (0#64 : BitVec 64).ult 0#64 = true from ht) (by decide),
      fun _ => hOk 0 [] m (by decide) (Nat.le_refl _) hm (fun _ => Iff.rfl) hfb rfl⟩
  | cons b0 bsRest =>
    have hgt : (0#64 : BitVec 64).ult cTbs0.len = true := by
      simp only [BitVec.ult, ← hTbsLen, show (0#64 : BitVec 64).toNat = 0 from rfl,
        decide_eq_true_eq]; simp
    refine ⟨fun _ => ?_, fun hf => absurd (hgt.symm.trans hf) (by decide)⟩
    have hBr : BytesReadable ro m cTbs0.data (b0 :: bsRest) :=
      bytesReadable_of_frame (by fperm hm : (_ ⋆ F) m) hfb
    have hLd0 := load_byte_of_bytesReadable hBr (i := 0) (by simp) hTbsFit
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLd0
    refine ⟨cTbs0.data, load_cbs_data_ro (p := pTbs) (by fperm hm), b0.toBitVec, by
      dsimp only [Arg.val, lift2, i64]
      rw [Base.bv64_signExtend_zero, BitVec.add_zero]; exact hLd0, ?_⟩
    by_cases hA0 : b0 = 0xa0
    · subst hA0
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pVw m1 hm1 hDisj1 hNull1 dVw hdVw => ?_
      obtain ⟨hNull1', hpVwNe⟩ := hNull1 hNull
      refine wpRoInd_sa_cbs_zero (H := Eq m1) rfl fun pVi m2 hm2 hDisj2 hNull2 dVi hdVi => ?_
      obtain ⟨_, hpViNe⟩ := hNull2 hNull1'
      have hm2S : (region pVi 16 ⋆ region pVw 16 ⋆ Eq (cTbs0.At pTbs) ⋆ Rest ⋆ F) m2 := by
        have h1 := sep_subst_eq_l (by fperm hm1) hm
        have h2 := sep_subst_eq_l (by fperm hm2) h1; fperm h2
      have hfb2F : X509FrameBytesReadable ro m2 F cTbs0.data (0xa0 :: bsRest) :=
        frameBytesReadable_ro_inter hfb (fun h => hDisj2 (hDisj1 h))
      have hFailVi : ∀ mF, (region pVi 16 ⋆ region pVw 16 ⋆ region pTbs 16 ⋆ Rest ⋆ F) mF →
          (∀ a, a ∈ m2 ↔ a ∈ mF) → tbsVerValStep (0xa0 :: bsRest) = none →
          dVi (1000#32, 0#8, 0#32, ()) mF := fun mF hmF hdomF hN => by
        have hp1 := pop_region_same_dom hm2
          (by fperm hmF : ((region pVw 16 ⋆ region pTbs 16 ⋆ Rest ⋆ F) ⋆ region pVi 16) mF) hdomF
        refine hdVi (1000#32, 0#8, 0#32, ()) mF _ hp1 fun m1' ⟨hm1', hdom1'⟩ =>
          ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
        have hp2 := pop_region_same_dom hm1
          (by fperm hm1' : ((region pTbs 16 ⋆ Rest ⋆ F) ⋆ region pVw 16) m1') hdom1'
        exact hdVw (1000#32, 0#8, 0#32, ()) m1' _ hp2 fun m' ⟨hm', hdom'⟩ =>
          ⟨fun ht => absurd ht (by decide), fun _ => hFail m' hm' hdom' hN⟩
      have hTbs0Ne := ptr_add_ne_zero hCertNe hCertNW (off := tbsEnd - (0xa0 :: bsRest).length)
        (by omega)
      refine wpRoInd_call_der_u32_jnz hDer hpTbsNe hpVwNe hTbs0Ne hTbsLen (by fperm hm2S)
        (frameBytesReadable_weaken_R hfb2F fun _ hmr => ⟨region pVi 16 ⋆ Rest, by fperm hmr⟩) ?_ ?_
      · intro hNone
        exact hFailVi m2 (by have r := cbs_At_to_region (p := pTbs) (by fperm hm2S); fperm r)
          (fun _ => Iff.rfl)
          (by have hA : derGetTlv (0xa0 :: bsRest) 0xa0 = none := hNone; simp [tbsVerValStep, hA])
      · intro vwBs tbs1 m3 hDa0 hhdrA hsumA _ _ hm3 hdom3 _ _
        let hdrA := (0xa0 :: bsRest).length - (vwBs.length + tbs1.length)
        have hPtrTbs1 : cTbs0.data + BitVec.ofNat 64 hdrA + BitVec.ofNat 64 vwBs.length =
            certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length) := by
          dsimp only [cTbs0]; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
            ← BitVec.ofNat_add]; congr 2; omega
        have hPtrVw : cTbs0.data + BitVec.ofNat 64 hdrA =
            certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length - vwBs.length) := by
          dsimp only [cTbs0]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
        let cTbs1 : CBS :=
          { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length),
            len := BitVec.ofNat 64 tbs1.length }
        let cVw : CBS :=
          { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length - vwBs.length),
            len := BitVec.ofNat 64 vwBs.length }
        have hm3' : (Eq (cTbs1.At pTbs) ⋆ Eq (cVw.At pVw) ⋆ region pVi 16 ⋆ Rest ⋆ F) m3 := by
          rw [hPtrTbs1, hPtrVw] at hm3; fperm hm3
        have hfb3F := frameBytesReadable_ro_inter hfb2F (mem_inter_ro_of_same_dom hdom3)
        have hfbVwF : X509FrameBytesReadable ro m3 F cVw.data vwBs := by
          have h := frameBytesReadable_slice hfb3F (off := hdrA) (len := vwBs.length)
            (by omega) (Nat.le_of_lt hTbsFit)
          rw [hPtrVw] at h; exact (derGetTlv_some_slice hDa0).2.2.1.symm ▸ h
        have hfbTbs1F : X509FrameBytesReadable ro m3 F cTbs1.data tbs1 := by
          have h := frameBytesReadable_slice hfb3F (off := hdrA + vwBs.length) (len := tbs1.length)
            (by omega) (Nat.le_of_lt hTbsFit)
          have hP : cTbs0.data + BitVec.ofNat 64 (hdrA + vwBs.length) = cTbs1.data := by
            rw [BitVec.ofNat_add, ← BitVec.add_assoc, hPtrTbs1]
          rw [hP, List.take_of_length_le (by simp [List.length_drop, hdrA]; omega)] at h
          exact (derGetTlv_some_slice hDa0).2.2.2.symm ▸ h
        have hDa0' : derGetTlv (0xa0 :: bsRest) 0xa0 = some (vwBs, tbs1) := hDa0
        have hVwNe := ptr_add_ne_zero hCertNe hCertNW
          (off := tbsEnd - tbs1.length - vwBs.length) (by omega)
        have hVwLen : vwBs.length = cVw.len.toNat := by
          simp [cVw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : vwBs.length < 2 ^ 64)]
        refine wpRoInd_call_der_u32_jnz hDer hpVwNe hpViNe hVwNe hVwLen (by fperm hm3')
          (frameBytesReadable_weaken_R hfbVwF fun _ hmr =>
            ⟨Eq (cTbs1.At pTbs) ⋆ Rest, by fperm hmr⟩) ?_ ?_
        · intro hNone
          exact hFailVi m3 (by have r1 := cbs_At_to_region (p := pVw) (by fperm hm3')
                               have r2 := cbs_At_to_region (p := pTbs) (by fperm r1); fperm r2)
            hdom3 (by have h02 : derGetTlv vwBs 0x02 = none := hNone
                      simp [tbsVerValStep, hDa0', h02])
        · intro viBs vwRem m4 hD02 _ _ _ _ hm4 hdom4 _ _
          let hdr2 := vwBs.length - (viBs.length + vwRem.length)
          let cVw' : CBS :=
            { data := cVw.data + BitVec.ofNat 64 hdr2 + BitVec.ofNat 64 viBs.length
              len := BitVec.ofNat 64 vwRem.length }
          let cVi : CBS :=
            { data := cVw.data + BitVec.ofNat 64 hdr2, len := BitVec.ofNat 64 viBs.length }
          have hdom24 : ∀ a, a ∈ m2 ↔ a ∈ m4 := fun a => (hdom3 a).trans (hdom4 a)
          have hm4Reg : (region pVi 16 ⋆ region pVw 16 ⋆ region pTbs 16 ⋆ Rest ⋆ F) m4 := by
            have r1 := cbs_At_to_region (p := pVi) (by fperm hm4)
            have r2 := cbs_At_to_region (p := pVw) (by fperm r1)
            have r3 := cbs_At_to_region (p := pTbs) (by fperm r2); fperm r3
          refine ⟨cVw'.len, load_cbs_len_ro (p := pVw) (by fperm hm4), ?_⟩
          cases vwRem with
          | cons bR rR =>
            have hNe0 : (cVw'.len != 0#64) = true := by
              rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
              have hlt : (bR :: rR).length < 2 ^ 64 := by omega
              simp only [cVw', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this
            exact ⟨fun _ => hFailVi m4 hm4Reg hdom24
                (by have h02 : derGetTlv vwBs 0x02 = some (viBs, bR :: rR) := hD02
                    simp [tbsVerValStep, hDa0', h02]),
              fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
          | nil =>
            have hEq0 : (cVw'.len != 0#64) = false := by simp [cVw']
            refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
            refine ⟨cVi.len, load_cbs_len_ro (p := pVi) (by fperm hm4), ?_⟩
            by_cases hvi1 : viBs.length ≠ 1
            · have hNe1 : (cVi.len != 1#64) = true := by
                rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
                simp [cVi, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : viBs.length < 2 ^ 64)] at this
                exact hvi1 this
              have hN : tbsVerValStep (0xa0 :: bsRest) = none := by
                have h02 : derGetTlv vwBs 0x02 = some (viBs, []) := hD02
                unfold tbsVerValStep; rw [hDa0']; dsimp only; rw [h02]
                rcases viBs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp at hvi1 ⊢
              exact ⟨fun _ => hFailVi m4 hm4Reg hdom24 hN,
                fun hf => absurd (hNe1.symm.trans hf) (by decide)⟩
            have hviEq : viBs.length = 1 := Classical.not_not.mp hvi1
            rcases viBs with _ | ⟨vv, _ | ⟨_, _⟩⟩
            · simp at hviEq
            · have hEq1 : (cVi.len != 1#64) = false := by simp [cVi]
              refine ⟨fun ht => absurd (hEq1.symm.trans ht) (by decide), fun _ => ?_⟩
              have hfbViF : X509FrameBytesReadable ro m4 F cVi.data [vv] := by
                have h := frameBytesReadable_slice
                  (frameBytesReadable_ro_inter hfbVwF (mem_inter_ro_of_same_dom hdom4))
                  (off := hdr2) (len := 1) (by omega) (by omega)
                exact (derGetTlv_some_slice hD02).2.2.1.symm ▸ h
              have hBrVi : BytesReadable ro m4 cVi.data [vv] :=
                bytesReadable_of_frame (by fperm hm4 : (_ ⋆ F) m4) hfbViF
              have hLdV := load_byte_of_bytesReadable hBrVi (i := 0) (by simp) (by simp)
              rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLdV
              have hLdV0 : loadVal (roLoadMem ro.mem m4) i8
                  (cVi.data + BitVec.signExtend 64 0#32) = some vv.toBitVec := by
                rw [Base.bv64_signExtend_zero, BitVec.add_zero]; exact hLdV
              refine ⟨cVi.data, load_cbs_data_ro (p := pVi) (by fperm hm4), vv.toBitVec, hLdV0, ?_⟩
              have hD02' : derGetTlv vwBs 0x02 = some ([vv], []) := hD02
              by_cases hgt2 : vv.toNat > 2
              · have hUgt : (2#32 : BitVec 32).ult (BitVec.setWidth 32 vv.toBitVec) = true := by
                  simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                    UInt8.toNat_toBitVec, show (2#32 : BitVec 32).toNat = 2 from rfl,
                    decide_eq_true_eq]; exact hgt2
                exact ⟨fun _ => hFailVi m4 hm4Reg hdom24
                    (by simp [tbsVerValStep, hDa0', hD02', hgt2]),
                  fun hf => absurd (hUgt.symm.trans hf) (by decide)⟩
              have hUgtF : (2#32 : BitVec 32).ult (BitVec.setWidth 32 vv.toBitVec) = false := by
                simp only [BitVec.ult, Base.bv_zext_toNat (m := 8) (n := 32) (by decide),
                  UInt8.toNat_toBitVec, show (2#32 : BitVec 32).toNat = 2 from rfl,
                  decide_eq_false_iff_not]; exact hgt2
              refine ⟨fun ht => absurd (hUgtF.symm.trans ht) (by decide), fun _ => ?_⟩
              refine ⟨cVi.data, load_cbs_data_ro (p := pVi) (by fperm hm4), vv.toBitVec, hLdV0, ?_⟩
              have hp1 := pop_region_same_dom hm2
                (by have r1 := cbs_At_to_region (p := pVi) (by fperm hm4)
                    have r2 := cbs_At_to_region (p := pVw) (by fperm r1)
                    fperm r2 : ((region pVw 16 ⋆ Eq (cTbs1.At pTbs) ⋆ Rest ⋆ F) ⋆
                      region pVi 16) m4) hdom24
              refine hdVi (0#32, vv.toBitVec, 0#32, ()) m4 _ hp1 fun m1' ⟨hm1', hdom1'⟩ =>
                ⟨fun _ => ?_, fun hf => absurd (show (0#32 == 0#32) = false from hf) (by decide)⟩
              have hp2 := pop_region_same_dom hm1
                (by fperm hm1' : ((Eq (cTbs1.At pTbs) ⋆ Rest ⋆ F) ⋆ region pVw 16) m1') hdom1'
              refine hdVw (0#32, vv.toBitVec, 0#32, ()) m1' _ hp2 fun m' ⟨hm', hdom'⟩ =>
                ⟨fun _ => ?_, fun hf => absurd (show (0#32 == 0#32) = false from hf) (by decide)⟩
              have hDisj' : m3.inter ro.mem = ∅ → m'.inter ro.mem = ∅ :=
                inter_ro_empty_of_sub fun a ha => (hdom3 a).mp
                  (mem_of_sep_eq_l (by fperm hm2 : (Eq m1 ⋆ _) m2)
                    (mem_of_sep_eq_l (by fperm hm1 : (Eq m ⋆ _) m1) ((hdom' a).mpr ha)))
              have hBvEq : BitVec.ofNat 8 vv.toNat = vv.toBitVec := by
                apply BitVec.eq_of_toNat_eq; simp
              rw [← hBvEq]
              exact hOk vv.toNat tbs1 m' (by omega) (by omega) hm' hdom'
                (frameBytesReadable_ro_inter hfbTbs1F hDisj')
                (by simp [tbsVerValStep, hDa0', hD02', hgt2])
            · simp at hviEq
    · have hNeA0 : (BitVec.setWidth 32 b0.toBitVec == 160#32) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; exact hA0 ((bv8_zext32_eq_iff b0 0xa0).mp heq)
      refine ⟨fun ht => absurd (hNeA0.symm.trans ht) (by decide), fun _ => ?_⟩
      refine hOk 0 (b0 :: bsRest) m (by decide) (Nat.le_refl _) hm (fun _ => Iff.rfl) hfb ?_
      unfold tbsVerValStep
      split
      · rename_i heq; exact absurd (List.cons.inj heq).1 hA0
      · rfl

/-- Final SPKI + v3 extensions + `bssl_memcpy_u8` stage of `asym_extract_ed25519_cert_impl`. -/
public theorem wpRoInd_cert_spki_stage {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {pTbs outPubPtr certPtr : BitVec 64} {ver : BitVec 8}
    {certMode : BitVec 32} {depthBelow : BitVec 64} {tbsEnd certLen : Nat}
    {tbs6 : List UInt8} {Rest R : Mem 64 → Prop} {m : Mem 64} {dDone : Cont [i32]}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hAlg : Γ.Has "asym_is_ed25519_alg_seq" (asymIsEd25519AlgSeqSpec ro))
    (hExt : Γ.Has "asym_check_v3_extensions" (asymCheckV3ExtensionsSpec ro))
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hpTbsNe : pTbs ≠ 0#64) (hNull : x509NullReserved ro m)
    (hCertNe : certPtr ≠ 0#64) (hCertNW : certPtr.toNat + certLen < 2 ^ 64)
    (hEndLe : tbsEnd ≤ certLen) (hTbsLe : tbs6.length ≤ tbsEnd)
    (hm : (Eq (({ data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs6.length),
                  len := BitVec.ofNat 64 tbs6.length } : CBS).At pTbs) ⋆ Rest ⋆
           (match certSpkiExtStep tbs6 ver.toNat certMode.toNat depthBelow.toNat with
            | none => R | some _ => region outPubPtr 32 ⋆ R)) m)
    (hfb : X509FrameBytesReadable ro m R
      (certPtr + BitVec.ofNat 64 (tbsEnd - tbs6.length)) tbs6)
    (hFail : ∀ m', (region pTbs 16 ⋆ Rest ⋆ R) m' →
      certSpkiExtStep tbs6 ver.toNat certMode.toNat depthBelow.toNat = none → dDone (0#32, ()) m')
    (hOk : ∀ pub32 m',
      certSpkiExtStep tbs6 ver.toNat certMode.toNat depthBelow.toNat = some pub32 →
      (region pTbs 16 ⋆ Rest ⋆ Eq (pub32.At outPubPtr) ⋆ R) m' → dDone (1#32, ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.stackalloc 16 8 (ts := [i32]) (fun pSpki dSpki =>
        .store (t := i64) (Arg.imm 0#64) (Arg.var pSpki)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var pSpki, Arg.imm 8#64, ()) } fun u1 =>
         .store (t := i64) (Arg.imm 0#64) (Arg.var u1.fst)
         (.stackalloc 16 8 (ts := [i32]) (fun pSAlg dSAlg =>
           .store (t := i64) (Arg.imm 0#64) (Arg.var pSAlg)
           (.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var pSAlg, Arg.imm 8#64, ()) } fun u2 =>
            .store (t := i64) (Arg.imm 0#64) (Arg.var u2.fst)
            (.stackalloc 16 8 (ts := [i32]) (fun pPk dPk =>
              .store (t := i64) (Arg.imm 0#64) (Arg.var pPk)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var pPk, Arg.imm 8#64, ()) } fun u3 =>
               .store (t := i64) (Arg.imm 0#64) (Arg.var u3.fst)
               (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                        args := (Arg.imm 48#32, ()) } fun tg1 =>
                .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                  (Arg.var pTbs, Arg.var tg1.fst, Arg.var pSpki, ()) fun r1 =>
                .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                        args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
                .jnz (Arg.var ok1.fst)
                  (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                           args := (Arg.imm 48#32, ()) } fun tg2 =>
                   .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                     (Arg.var pSpki, Arg.var tg2.fst, Arg.var pSAlg, ()) fun r2 =>
                   .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                           args := (Arg.var r2.fst, Arg.imm 0#32, ()) } fun ok2 =>
                   .jnz (Arg.var ok2.fst)
                     (.load i64 (Arg.var pSAlg) fun alo =>
                      .let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var pSAlg, Arg.imm 8#64, ()) } fun ahp =>
                      .load i64 (Arg.var ahp.fst) fun ahi =>
                      .call (as := [i64, i64]) (bs := [i32]) "asym_is_ed25519_alg_seq"
                        (Arg.var alo, Arg.var ahi, ()) fun r3 =>
                      .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                              args := (Arg.var r3.fst, Arg.imm 0#32, ()) } fun ok3 =>
                      .jnz (Arg.var ok3.fst)
                        (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                 args := (Arg.imm 3#32, ()) } fun tg3 =>
                         .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                           (Arg.var pSpki, Arg.var tg3.fst, Arg.var pPk, ()) fun r4 =>
                         .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                 args := (Arg.var r4.fst, Arg.imm 0#32, ()) } fun ok4 =>
                         .jnz (Arg.var ok4.fst)
                           (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var pSpki, Arg.imm 8#64, ()) } fun slp =>
                            .load i64 (Arg.var slp.fst) fun sl =>
                            .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                    args := (Arg.var sl, Arg.imm 0#64, ()) } fun sn0 =>
                            .jnz (Arg.var sn0.fst) (.jump dPk (Arg.imm 0#32, ()))
                              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (Arg.var pPk, Arg.imm 8#64, ()) } fun plp =>
                               .load i64 (Arg.var plp.fst) fun pl =>
                               .let_ { sig := [i64, i64],
                                       code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                       args := (Arg.var pl, Arg.imm 33#64, ()) } fun n33 =>
                               .jnz (Arg.var n33.fst) (.jump dPk (Arg.imm 0#32, ()))
                                 (.load i64 (Arg.var pPk) fun pkd =>
                                  .let_ { sig := [i32], code := OpCode.sext 32 64,
                                          args := (Arg.imm 0#32, ()) } fun s0 =>
                                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var pkd, Arg.var s0.fst, ()) } fun pa0 =>
                                  .load i8 (Arg.var pa0.fst) fun pb0 =>
                                  .let_ { sig := [i8], code := OpCode.zext 8 32,
                                          args := (Arg.var pb0, ()) } fun pw0 =>
                                  .let_ { sig := [i32, i32],
                                          code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                          args := (Arg.var pw0.fst, Arg.imm 0#32, ()) } fun pn0 =>
                                  .jnz (Arg.var pn0.fst) (.jump dPk (Arg.imm 0#32, ()))
                                    (.call (as := [i64, i8, i32, i64]) (bs := [i32])
                                       "asym_check_v3_extensions"
                                       (Arg.var pTbs, Arg.var ver, Arg.var certMode,
                                        Arg.var depthBelow, ()) fun r5 =>
                                     .let_ { sig := [i32, i32],
                                             code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                             args := (Arg.var r5.fst, Arg.imm 0#32, ()) } fun ok5 =>
                                     .jnz (Arg.var ok5.fst)
                                       (.load i64 (Arg.var pPk) fun pkd2 =>
                                        .let_ { sig := [i32], code := OpCode.sext 32 64,
                                                args := (Arg.imm 1#32, ()) } fun s1 =>
                                        .let_ { sig := [i64, i64], code := OpCode.add i64,
                                                args := (Arg.var pkd2, Arg.var s1.fst, ()) }
                                          fun src =>
                                        .call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
                                          (Arg.var outPubPtr, Arg.var src.fst, Arg.imm 32#64, ())
                                          fun _ => .jump dPk (Arg.imm 1#32, ()))
                                       (.jump dPk (Arg.imm 0#32, ()))))))
                           (.jump dPk (Arg.imm 0#32, ())))
                        (.jump dPk (Arg.imm 0#32, ())))
                     (.jump dPk (Arg.imm 0#32, ())))
                  (.jump dPk (Arg.imm 0#32, ()))))) fun r => .jump dSAlg (Arg.var r.fst, ()))))
           fun r => .jump dSpki (Arg.var r.fst, ()))))
        fun r => .jump dDone (Arg.var r.fst, ())) m := by
  let ROut : Mem 64 → Prop :=
    match certSpkiExtStep tbs6 ver.toNat certMode.toNat depthBelow.toNat with
    | none => R | some _ => region outPubPtr 32 ⋆ R
  let cTbs6 : CBS :=
    { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs6.length), len := BitVec.ofNat 64 tbs6.length }
  have hTbs6Fit : tbs6.length < 2 ^ 64 := by omega
  have hTbs6Len : tbs6.length = cTbs6.len.toNat := by
    simp [cTbs6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTbs6Fit]
  refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pSpki m1 hm1 hDisj1 hNull1 dSpki hdSpki => ?_
  obtain ⟨hNull1', hpSpkiNe⟩ := hNull1 hNull
  refine wpRoInd_sa_cbs_zero (H := Eq m1) rfl fun pSAlg m2 hm2 hDisj2 hNull2 dSAlg hdSAlg => ?_
  obtain ⟨hNull2', hpSAlgNe⟩ := hNull2 hNull1'
  refine wpRoInd_sa_cbs_zero (H := Eq m2) rfl fun pPk m3 hm3 hDisj3 hNull3 dPk hdPk => ?_
  obtain ⟨hNull3', hpPkNe⟩ := hNull3 hNull2'
  have hm3S : (region pPk 16 ⋆ region pSAlg 16 ⋆ region pSpki 16 ⋆ Eq (cTbs6.At pTbs) ⋆
      Rest ⋆ ROut) m3 := by
    have h1 := sep_subst_eq_l (by fperm hm1) hm
    have h2 := sep_subst_eq_l (by fperm hm2) h1
    have h3 := sep_subst_eq_l (by fperm hm3) h2; fperm h3
  have hfb3R : X509FrameBytesReadable ro m3 R cTbs6.data tbs6 :=
    frameBytesReadable_ro_inter hfb fun h => hDisj3 (hDisj2 (hDisj1 h))
  have hWeakenROut : ∀ {mX : Mem 64} {p : BitVec 64} {bs : List UInt8},
      X509FrameBytesReadable ro mX R p bs → X509FrameBytesReadable ro mX ROut p bs :=
    fun h => frameBytesReadable_weaken_R h fun m' hmr => by
      dsimp only [ROut] at hmr
      cases hE : certSpkiExtStep tbs6 ver.toNat certMode.toNat depthBelow.toNat with
      | none => rw [hE] at hmr; exact ⟨emp, by have h1 : (R ⋆ emp) m' := by rw [sep_emp]; exact hmr
                                               fperm h1⟩
      | some _ => rw [hE] at hmr; exact ⟨region outPubPtr 32, by fperm hmr⟩
  have hUnw3 : ∀ (rc : BitVec 32) (H' : Mem 64 → Prop) (mF : Mem 64),
      (H' ⋆ region pPk 16 ⋆ region pSAlg 16 ⋆ region pSpki 16) mF →
      (∀ m', H' m' → dDone (rc, ()) m') → dPk (rc, ()) mF := fun rc H' mF hmF hq =>
    hdPk (rc, ()) mF (H' ⋆ region pSAlg 16 ⋆ region pSpki 16) (by fperm hmF) fun _ u1 =>
    hdSAlg (rc, ()) _ (H' ⋆ region pSpki 16) (by fperm u1) fun _ u2 =>
    hdSpki (rc, ()) _ H' (by fperm u2) hq
  have hFail3 : ∀ mF, (region pPk 16 ⋆ region pSAlg 16 ⋆ region pSpki 16 ⋆ region pTbs 16 ⋆
      Rest ⋆ ROut) mF → certSpkiExtStep tbs6 ver.toNat certMode.toNat depthBelow.toNat = none →
      dPk (0#32, ()) mF := fun mF hmF hN => by
    have hEqR : ROut = R := by dsimp only [ROut]; rw [hN]
    rw [hEqR] at hmF
    exact hUnw3 0#32 (region pTbs 16 ⋆ Rest ⋆ R) mF (by fperm hmF) fun m' hm' => hFail m' hm' hN
  have hTbs6Ne := ptr_add_ne_zero hCertNe hCertNW (off := tbsEnd - tbs6.length) (by omega)
  -- 1. `spki` (`0x30`)
  refine wpRoInd_call_der_u32_jnz hDer hpTbsNe hpSpkiNe hTbs6Ne hTbs6Len (by fperm hm3S)
    (frameBytesReadable_weaken_R (hWeakenROut hfb3R) fun _ hmr =>
      ⟨region pPk 16 ⋆ region pSAlg 16 ⋆ Rest, by fperm hmr⟩) ?_ ?_
  · intro hN
    exact hFail3 m3 (by have r := cbs_At_to_region (p := pTbs) (by fperm hm3S); fperm r)
      (by have h30 : derGetTlv tbs6 0x30 = none := hN; simp [certSpkiExtStep, h30])
  · intro spkiBs tbs7 m4 hD1 hhdr1 hsum1 _ _ hm4 hdom4 _ _
    let hdr1 := tbs6.length - (spkiBs.length + tbs7.length)
    have hPtrSpki : cTbs6.data + BitVec.ofNat 64 hdr1 =
        certPtr + BitVec.ofNat 64 (tbsEnd - tbs7.length - spkiBs.length) := by
      dsimp only [cTbs6]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have hPtrTbs7 : cTbs6.data + BitVec.ofNat 64 hdr1 + BitVec.ofNat 64 spkiBs.length =
        certPtr + BitVec.ofNat 64 (tbsEnd - tbs7.length) := by
      rw [hPtrSpki, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    let cTbs7 : CBS :=
      { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs7.length),
        len := BitVec.ofNat 64 tbs7.length }
    let cSpki : CBS :=
      { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs7.length - spkiBs.length),
        len := BitVec.ofNat 64 spkiBs.length }
    have hm4' : (Eq (cTbs7.At pTbs) ⋆ Eq (cSpki.At pSpki) ⋆ region pPk 16 ⋆ region pSAlg 16 ⋆
        Rest ⋆ ROut) m4 := by rw [hPtrTbs7, hPtrSpki] at hm4; fperm hm4
    have hfb4R := frameBytesReadable_ro_inter hfb3R (mem_inter_ro_of_same_dom hdom4)
    have hfbSpki4 : X509FrameBytesReadable ro m4 R cSpki.data spkiBs := by
      have h := frameBytesReadable_slice hfb4R (off := hdr1) (len := spkiBs.length)
        (by omega) (Nat.le_of_lt hTbs6Fit)
      rw [hPtrSpki] at h; exact (derGetTlv_some_slice hD1).2.2.1.symm ▸ h
    have hfbTbs74 : X509FrameBytesReadable ro m4 R cTbs7.data tbs7 := by
      have h := frameBytesReadable_slice hfb4R (off := hdr1 + spkiBs.length) (len := tbs7.length)
        (by omega) (Nat.le_of_lt hTbs6Fit)
      have hP : cTbs6.data + BitVec.ofNat 64 (hdr1 + spkiBs.length) = cTbs7.data := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, hPtrTbs7]
      rw [hP, List.take_of_length_le (by simp [List.length_drop, hdr1]; omega)] at h
      exact (derGetTlv_some_slice hD1).2.2.2.symm ▸ h
    have hD1' : derGetTlv tbs6 0x30 = some (spkiBs, tbs7) := hD1
    have hSpkiNe := ptr_add_ne_zero hCertNe hCertNW
      (off := tbsEnd - tbs7.length - spkiBs.length) (by omega)
    have hSpkiLen : spkiBs.length = cSpki.len.toNat := by
      simp [cSpki, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : spkiBs.length < 2 ^ 64)]
    -- 2. `spki_alg` (`0x30`)
    refine wpRoInd_call_der_u32_jnz hDer hpSpkiNe hpSAlgNe hSpkiNe hSpkiLen (by fperm hm4')
      (frameBytesReadable_weaken_R (hWeakenROut hfbSpki4) fun _ hmr =>
        ⟨Eq (cTbs7.At pTbs) ⋆ region pPk 16 ⋆ Rest, by fperm hmr⟩) ?_ ?_
    · intro hN
      exact hFail3 m4 (by have r1 := cbs_At_to_region (p := pTbs) (by fperm hm4')
                          have r2 := cbs_At_to_region (p := pSpki) (by fperm r1); fperm r2)
        (by have h30 : derGetTlv spkiBs 0x30 = none := hN; simp [certSpkiExtStep, hD1', h30])
    · intro sAlgBs spki1 m5 hD2 hhdr2 hsum2 _ _ hm5 hdom5 _ _
      let hdr2 := spkiBs.length - (sAlgBs.length + spki1.length)
      let cSpki1 : CBS :=
        { data := cSpki.data + BitVec.ofNat 64 hdr2 + BitVec.ofNat 64 sAlgBs.length
          len := BitVec.ofNat 64 spki1.length }
      let cSAlg : CBS :=
        { data := cSpki.data + BitVec.ofNat 64 hdr2, len := BitVec.ofNat 64 sAlgBs.length }
      have hD2' : derGetTlv spkiBs 0x30 = some (sAlgBs, spki1) := hD2
      have hfbSpki5 := frameBytesReadable_ro_inter hfbSpki4 (mem_inter_ro_of_same_dom hdom5)
      have hfbSAlg5 : X509FrameBytesReadable ro m5 R cSAlg.data sAlgBs := by
        have h := frameBytesReadable_slice hfbSpki5 (off := hdr2) (len := sAlgBs.length)
          (by omega) (by omega)
        exact (derGetTlv_some_slice hD2).2.2.1.symm ▸ h
      have hfbSpki15 : X509FrameBytesReadable ro m5 R cSpki1.data spki1 := by
        have h := frameBytesReadable_slice hfbSpki5 (off := hdr2 + sAlgBs.length)
          (len := spki1.length) (by omega) (by omega)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
        rw [List.take_of_length_le (by simp [List.length_drop, hdr2]; omega)] at h
        exact (derGetTlv_some_slice hD2).2.2.2.symm ▸ h
      have hNull5 := nullReserved_of_same_dom (fun a => (hdom4 a).trans (hdom5 a)) hNull3'
      have hSpkiNW := ptr_add_no_wrap hCertNW (off := tbsEnd - tbs7.length - spkiBs.length)
        (sub := spkiBs.length) (by omega)
      have hSAlgNe := ptr_add_ne_zero hSpkiNe hSpkiNW (off := hdr2) (by omega)
      have hSAlgLen : sAlgBs.length = cSAlg.len.toNat := by
        simp [cSAlg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sAlgBs.length < 2 ^ 64)]
      have hBrSAlg : BytesReadable ro m5 cSAlg.data sAlgBs :=
        bytesReadable_of_frame (by fperm hm5 : (_ ⋆ ROut) m5) (hWeakenROut hfbSAlg5)
      -- 3. `asym_is_ed25519_alg_seq(spki_alg)`
      refine wpRoInd_call_alg_ptr_jnz hAlg hSAlgNe hNull5 hSAlgLen (by fperm hm5) hBrSAlg ?_ ?_
      · intro hAlgOk
        have hm5SAlgR : (Eq (cSpki1.At pSpki) ⋆ region pSAlg 16 ⋆ Eq (cTbs7.At pTbs) ⋆
            region pPk 16 ⋆ Rest ⋆ ROut) m5 := by
          have r := cbs_At_to_region (p := pSAlg) (by fperm hm5); fperm r
        have hSpki1Ptr : cSpki1.data = cSpki.data + BitVec.ofNat 64 (hdr2 + sAlgBs.length) := by
          dsimp only [cSpki1]; rw [BitVec.ofNat_add, BitVec.add_assoc]
        have hSpki1Ne : cSpki1.data ≠ 0#64 :=
          hSpki1Ptr ▸ ptr_add_ne_zero hSpkiNe hSpkiNW (off := hdr2 + sAlgBs.length) (by omega)
        have hSpki1Len : spki1.length = cSpki1.len.toNat := by
          simp [cSpki1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : spki1.length < 2 ^ 64)]
        -- 4. `pk_bits` (`0x03`) && `spki.len == 0`
        refine wpRoInd_call_der_u32_jnz hDer hpSpkiNe hpPkNe hSpki1Ne hSpki1Len (by fperm hm5SAlgR)
          (frameBytesReadable_weaken_R (hWeakenROut hfbSpki15) fun _ hmr =>
            ⟨region pSAlg 16 ⋆ Eq (cTbs7.At pTbs) ⋆ Rest, by fperm hmr⟩) ?_ ?_
        · intro hN
          exact hFail3 m5 (by have r1 := cbs_At_to_region (p := pSpki) (by fperm hm5SAlgR)
                              have r2 := cbs_At_to_region (p := pTbs) (by fperm r1); fperm r2)
            (by have h03 : derGetTlv spki1 0x03 = none := hN
                simp [certSpkiExtStep, hD1', hD2', hAlgOk, h03])
        · intro pkBs spkiRem m6 hD3 hhdr3 hsum3 _ _ hm6 hdom6 _ _
          let hdr3 := spki1.length - (pkBs.length + spkiRem.length)
          let cSpki2 : CBS :=
            { data := cSpki1.data + BitVec.ofNat 64 hdr3 + BitVec.ofNat 64 pkBs.length
              len := BitVec.ofNat 64 spkiRem.length }
          let cPk : CBS :=
            { data := cSpki1.data + BitVec.ofNat 64 hdr3, len := BitVec.ofNat 64 pkBs.length }
          have hm6Reg : (region pPk 16 ⋆ region pSAlg 16 ⋆ region pSpki 16 ⋆ region pTbs 16 ⋆
              Rest ⋆ ROut) m6 := by
            have r1 := cbs_At_to_region (p := pPk) (by fperm hm6)
            have r2 := cbs_At_to_region (p := pSpki) (by fperm r1)
            have r3 := cbs_At_to_region (p := pTbs) (by fperm r2); fperm r3
          refine ⟨cSpki2.len, load_cbs_len_ro (p := pSpki) (by fperm hm6), ?_⟩
          cases spkiRem with
          | cons bR rR =>
            have hNe0 : (cSpki2.len != 0#64) = true := by
              rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
              have hlt : (bR :: rR).length < 2 ^ 64 := by omega
              simp only [cSpki2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this
            exact ⟨fun _ => hFail3 m6 hm6Reg (by
                have h03 : derGetTlv spki1 0x03 = some (pkBs, bR :: rR) := hD3
                simp [certSpkiExtStep, hD1', hD2', hAlgOk, h03]),
              fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
          | nil =>
            have hEq0 : (cSpki2.len != 0#64) = false := by simp [cSpki2]
            refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
            have hD3' : derGetTlv spki1 0x03 = some (pkBs, []) := hD3
            refine ⟨cPk.len, load_cbs_len_ro (p := pPk) (by fperm hm6), ?_⟩
            by_cases hpk33 : pkBs.length ≠ 33
            · have hNe33 : (cPk.len != 33#64) = true := by
                rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
                simp [cPk, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : pkBs.length < 2 ^ 64)] at this
                exact hpk33 this
              exact ⟨fun _ => hFail3 m6 hm6Reg
                  (by simp [certSpkiExtStep, hD1', hD2', hAlgOk, hD3', hpk33]),
                fun hf => absurd (hNe33.symm.trans hf) (by decide)⟩
            have hpkEq33 : pkBs.length = 33 := Classical.not_not.mp hpk33
            have hEq33 : (cPk.len != 33#64) = false := by simp [cPk, hpkEq33]
            refine ⟨fun ht => absurd (hEq33.symm.trans ht) (by decide), fun _ => ?_⟩
            have hfbPk6 : X509FrameBytesReadable ro m6 R cPk.data pkBs := by
              have h := frameBytesReadable_slice
                (frameBytesReadable_ro_inter hfbSpki15 (mem_inter_ro_of_same_dom hdom6))
                (off := hdr3) (len := pkBs.length) (by omega) (by omega)
              exact (derGetTlv_some_slice hD3).2.2.1.symm ▸ h
            have hBrPk : BytesReadable ro m6 cPk.data pkBs :=
              bytesReadable_of_frame (by fperm hm6 : (_ ⋆ ROut) m6) (hWeakenROut hfbPk6)
            have hLdP0 := load_byte_of_bytesReadable hBrPk (i := 0) (by omega) (by omega)
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hLdP0
            refine ⟨cPk.data, load_cbs_data_ro (p := pPk) (by fperm hm6),
              (pkBs[0]'(by omega)).toBitVec, by
                dsimp only [Arg.val, lift2, i64]
                rw [Base.bv64_signExtend_zero, BitVec.add_zero]; exact hLdP0, ?_⟩
            have hGet0 : pkBs.getD 0 1 = pkBs[0]'(by omega) := by
              simp [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : 0 < pkBs.length)]
            by_cases hp0 : pkBs[0]'(by omega) ≠ 0
            · have hNe0 : (BitVec.setWidth 32 (pkBs[0]'(by omega)).toBitVec != 0#32) = true := by
                rw [bne_iff_ne]; intro heq; exact hp0 ((bv8_zext32_eq_iff _ 0).mp heq)
              exact ⟨fun _ => hFail3 m6 hm6Reg (by
                  simp [certSpkiExtStep, hD1', hD2', hAlgOk, hD3', hpkEq33, hp0]),
                fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
            have hp0Eq : pkBs[0]'(by omega) = 0 := Classical.not_not.mp hp0
            have hEqP0 : (BitVec.setWidth 32 (pkBs[0]'(by omega)).toBitVec != 0#32) = false := by
              rw [hp0Eq]; rfl
            refine ⟨fun ht => absurd (hEqP0.symm.trans ht) (by decide), fun _ => ?_⟩
            -- 5. `asym_check_v3_extensions(&tbs, version, cert_mode, depth_below)`
            have hNull6 := nullReserved_of_same_dom hdom6 hNull5
            have hTbs7Ne := ptr_add_ne_zero hCertNe hCertNW (off := tbsEnd - tbs7.length)
              (by omega)
            have hTbs7NW := ptr_add_no_wrap hCertNW (off := tbsEnd - tbs7.length)
              (sub := tbs7.length) (by omega)
            have hTbs7Len : tbs7.length = cTbs7.len.toNat := by
              simp [cTbs7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tbs7.length < 2 ^ 64)]
            have hfbTbs76 : X509FrameBytesReadable ro m6 R cTbs7.data tbs7 :=
              frameBytesReadable_ro_inter hfbTbs74
                (mem_inter_ro_of_same_dom fun a => (hdom5 a).trans (hdom6 a))
            have hBrTbs7 : BytesReadable ro m6 cTbs7.data tbs7 :=
              bytesReadable_of_frame (by fperm hm6 : (_ ⋆ ROut) m6) (hWeakenROut hfbTbs76)
            refine wpRoInd_call_check_v3_ext_jnz hExt hpTbsNe hTbs7Ne hNull6 hTbs7Len hTbs7NW
              (by fperm hm6) hBrTbs7 ?_ ?_
            · intro hExtOk
              have hStepSome : certSpkiExtStep tbs6 ver.toNat certMode.toNat depthBelow.toNat =
                  some (pkBs.drop 1) := by
                simp [certSpkiExtStep, hD1', hD2', hAlgOk, hD3', hpkEq33, hp0Eq, hExtOk]
              have hROutSome : ROut = (region outPubPtr 32 ⋆ R) := by
                dsimp only [ROut]; rw [hStepSome]
              rw [hROutSome] at hm6Reg
              refine ⟨cPk.data, load_cbs_data_ro (p := pPk) (by fperm hm6), ?_⟩
              have hfbPub6 : X509FrameBytesReadable ro m6 R (cPk.data + 1#64) (pkBs.drop 1) := by
                have h := frameBytesReadable_slice hfbPk6 (off := 1) (len := 32)
                  (by omega) (by omega)
                rwa [List.take_of_length_le (by simp [hpkEq33])] at h
              have hSrc1 : cPk.data + BitVec.signExtend 64 1#32 = cPk.data + 1#64 := by
                rw [Base.bv64_signExtend_one]
              refine wpRoInd_call_memcpy_frame hCpy (n := 32) (by simp [hpkEq33]) (by decide)
                (by fperm hm6Reg : (region outPubPtr 32 ⋆
                  (region pPk 16 ⋆ region pSAlg 16 ⋆ region pSpki 16 ⋆ region pTbs 16 ⋆
                    Rest ⋆ R)) m6)
                (hSrc1.symm ▸ frameBytesReadable_weaken_R hfbPub6 fun _ hmr =>
                  ⟨region pPk 16 ⋆ region pSAlg 16 ⋆ region pSpki 16 ⋆ region pTbs 16 ⋆ Rest,
                    by fperm hmr⟩)
                fun m7 hm7 _ => hUnw3 1#32 (region pTbs 16 ⋆ Rest ⋆
                  Eq ((pkBs.drop 1).At outPubPtr) ⋆ R) m7 (by fperm hm7) fun m' hm' =>
                  hOk (pkBs.drop 1) m' hStepSome hm'
            · intro hExtBad
              exact hFail3 m6 hm6Reg (by
                simp [certSpkiExtStep, hD1', hD2', hAlgOk, hD3', hpkEq33, hp0Eq, hExtBad])
      · intro hAlgBad
        exact hFail3 m5 (by have r1 := cbs_At_to_region (p := pSAlg) (by fperm hm5)
                            have r2 := cbs_At_to_region (p := pSpki) (by fperm r1)
                            have r3 := cbs_At_to_region (p := pTbs) (by fperm r2); fperm r3)
          (by simp [certSpkiExtStep, hD1', hD2', hAlgBad])


/-- Call `asym_check_der_time` on `&buf[0]` (`sext 0` + `add`) and branch on `rc != 0`. -/
public theorem wpRoInd_call_check_der_time_idx0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {vPtr out14Ptr : BitVec 64}
    {v : CBS} {bs : List UInt8} {R : Mem 64 → Prop} {t e : Expr Val Cont rs}
    (hTime : Γ.Has "asym_check_der_time" (asymCheckDerTimeSpec ro))
    (hvNe : vPtr ≠ 0#64) (hoNe : out14Ptr ≠ 0#64) (hdNe : v.data ≠ 0#64)
    (hNull : x509NullReserved ro m) (hlen : bs.length = v.len.toNat)
    (hm : (Eq (v.At vPtr) ⋆ region out14Ptr 14 ⋆ R) m)
    (hfb : X509FrameBytesReadable ro m R v.data bs)
    (hkNone : ∀ m', parseDerTime14 bs = none → (region vPtr 16 ⋆ region out14Ptr 14 ⋆ R) m' →
      (∀ a, a ∈ m ↔ a ∈ m') → wpRoInd ro Γ Ψ Q X e m')
    (hkSome : ∀ t14 rem m', parseDerTime14 bs = some (t14, rem) → t14.length = 14 →
      rem.length ≤ bs.length →
      (Eq (({ data := v.data + BitVec.ofNat 64 (bs.length - rem.length),
              len := BitVec.ofNat 64 rem.length } : CBS).At vPtr) ⋆
       Eq (t14.At out14Ptr) ⋆ R) m' →
      (∀ a, a ∈ m ↔ a ∈ m') → wpRoInd ro Γ Ψ Q X t m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun idx =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var out14Ptr, Arg.var idx.fst, ()) } fun ptr =>
       .call (as := [i64, i64]) (bs := [i32]) "asym_check_der_time"
         (Arg.var vPtr, Arg.var ptr.fst, ()) fun rc =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var rc.fst, Arg.imm 0#32, ()) } fun nz =>
       .jnz (Arg.var nz.fst) t e) m := by
  change wpRoInd ro Γ Ψ Q X
    (.call (as := [i64, i64]) (bs := [i32]) "asym_check_der_time"
       (Arg.var vPtr, Arg.var (out14Ptr + BitVec.signExtend 64 0#32), ()) fun rc =>
     .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
             args := (Arg.var rc.fst, Arg.imm 0#32, ()) } fun nz =>
     .jnz (Arg.var nz.fst) t e) m
  rw [Base.bv64_signExtend_zero, BitVec.add_zero]
  exact wpRoInd_call_check_der_time_jnz hTime hvNe hoNe hdNe hNull hlen hm hfb hkNone hkSome

/-- Call `asym_time14_le` on `&a[0], &b[0]` (`sext 0` + `add`) and branch on `rc != 0`. -/
public theorem wpRoInd_call_time14_le_idx0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {aPtr bPtr : BitVec 64}
    {aBs bBs : List UInt8} {t e : Expr Val Cont rs}
    (hLe : Γ.Has "asym_time14_le" (asymTime14LeSpec ro))
    (haL : aBs.length = 14) (hbL : bBs.length = 14)
    (hbrA : BytesReadable ro m aPtr aBs) (hbrB : BytesReadable ro m bPtr bBs)
    (ht : bytesLexLe aBs bBs = true → wpRoInd ro Γ Ψ Q X t m)
    (he : bytesLexLe aBs bBs = false → wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun i1 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var aPtr, Arg.var i1.fst, ()) } fun p1 =>
       .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun i2 =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var bPtr, Arg.var i2.fst, ()) } fun p2 =>
       .call (as := [i64, i64]) (bs := [i32]) "asym_time14_le"
         (Arg.var p1.fst, Arg.var p2.fst, ()) fun rc =>
       .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
               args := (Arg.var rc.fst, Arg.imm 0#32, ()) } fun nz =>
       .jnz (Arg.var nz.fst) t e) m := by
  change wpRoInd ro Γ Ψ Q X
    (.call (as := [i64, i64]) (bs := [i32]) "asym_time14_le"
       (Arg.var (aPtr + BitVec.signExtend 64 0#32),
        Arg.var (bPtr + BitVec.signExtend 64 0#32), ()) fun rc =>
     .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
             args := (Arg.var rc.fst, Arg.imm 0#32, ()) } fun nz =>
     .jnz (Arg.var nz.fst) t e) m
  rw [Base.bv64_signExtend_zero, BitVec.add_zero, BitVec.add_zero]
  exact wpRoInd_call_time14_le_jnz hLe haL hbL hbrA hbrB ht he

private theorem frameBytesReadable_weaken_sep {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {P0 M R : Mem 64 → Prop}
    (hfb : X509FrameBytesReadable ro m R p bs) (hM : ∀ mX, M mX → ∃ P, (P ⋆ R) mX) :
    X509FrameBytesReadable ro m (P0 ⋆ M) p bs :=
  frameBytesReadable_weaken_R hfb fun _ hmr => by
    obtain ⟨mM, hmSplit, hM'⟩ := sep_exists_split (by fperm hmr : (M ⋆ P0) _)
    obtain ⟨P, hPM⟩ := hM mM hM'
    exact ⟨P0 ⋆ P, by have h := sep_subst_eq_l (by fperm hmSplit) hPM; fperm h⟩

/-- Shared stage for DER `Name` (`issuer` and `subject`) + CA non-empty check. -/
public theorem wpRoInd_cert_name_stage {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {pTbs certPtr : BitVec 64} {certMode : BitVec 32}
    {tbsEnd certLen : Nat} {tbs : List UInt8} {F M R : Mem 64 → Prop} {m : Mem 64}
    {dDone : Cont [i32]} {next : Cont [i32] → Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hName : Γ.Has "asym_check_der_name" (asymCheckDerNameSpec ro))
    (hpTbsNe : pTbs ≠ 0#64) (hNull : x509NullReserved ro m)
    (hCertNe : certPtr ≠ 0#64) (hCertNW : certPtr.toNat + certLen < 2 ^ 64)
    (hEndLe : tbsEnd ≤ certLen) (hTbsLe : tbs.length ≤ tbsEnd)
    (hm : (Eq (({ data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs.length),
                  len := BitVec.ofNat 64 tbs.length } : CBS).At pTbs) ⋆ F ⋆ M) m)
    (hWeakenM : ∀ mX, M mX → ∃ P, (P ⋆ R) mX)
    (hfb : X509FrameBytesReadable ro m R (certPtr + BitVec.ofNat 64 (tbsEnd - tbs.length)) tbs)
    (hFail : ∀ m', (region pTbs 16 ⋆ F ⋆ M) m' →
      (match derGetTlv tbs 0x30 with
       | none => True
       | some (nm, _) => !checkDerName nm || (certMode.toNat == 1 && nm.isEmpty)) →
      dDone (0#32, ()) m')
    (hNext : ∀ {Q' : Post rs} {X' : XPost} (dName : Cont [i32]) (nm tbsNext : List UInt8)
      (mNext : Mem 64) (F' : Mem 64 → Prop),
      derGetTlv tbs 0x30 = some (nm, tbsNext) →
      checkDerName nm = true →
      (certMode.toNat == 1 && nm.isEmpty) = false →
      tbsNext.length ≤ tbs.length →
      x509NullReserved ro mNext →
      (Eq (({ data := certPtr + BitVec.ofNat 64 (tbsEnd - tbsNext.length),
              len := BitVec.ofNat 64 tbsNext.length } : CBS).At pTbs) ⋆ F' ⋆ M) mNext →
      X509FrameBytesReadable ro mNext R
        (certPtr + BitVec.ofNat 64 (tbsEnd - tbsNext.length)) tbsNext →
      (∀ rc H' mX, (H' ⋆ F') mX → (∀ m', (H' ⋆ F) m' → dDone (rc, ()) m') → dName (rc, ()) mX) →
      wpRoInd ro Γ Ψ Q' X' (next dName) mNext) :
    wpRoInd ro Γ Ψ Q X
      (.stackalloc 16 8 (ts := [i32]) (fun pNm dNm =>
        .store (t := i64) (Arg.imm 0#64) (Arg.var pNm)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var pNm, Arg.imm 8#64, ()) } fun u1 =>
         .store (t := i64) (Arg.imm 0#64) (Arg.var u1.fst)
         (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                  args := (Arg.imm 48#32, ()) } fun tg =>
          .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
            (Arg.var pTbs, Arg.var tg.fst, Arg.var pNm, ()) fun r1 =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                  args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
          .jnz (Arg.var ok1.fst)
            (.call (as := [i64]) (bs := [i32]) "asym_check_der_name"
               (Arg.var pNm, ()) fun r2 =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                     args := (Arg.var r2.fst, Arg.imm 0#32, ()) } fun ok2 =>
             .jnz (Arg.var ok2.fst)
               (.group (fun _ => .cons (fun (_ : Tup Val []) => next dNm) .nil)
                 (fun Js =>
                   .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                           args := (Arg.var certMode, Arg.imm 1#32, ()) } fun cm1 =>
                   .jnz (Arg.var cm1.fst)
                     (.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var pNm, Arg.imm 8#64, ()) } fun lp =>
                      .load i64 (Arg.var lp.fst) fun nl =>
                      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                              args := (Arg.var nl, Arg.imm 0#64, ()) } fun eq0 =>
                      .jnz (Arg.var eq0.fst) (.jump dNm (Arg.imm 0#32, ())) (.jump Js.fst ()))
                     (.jump Js.fst ())))
               (.jump dNm (Arg.imm 0#32, ())))
            (.jump dNm (Arg.imm 0#32, ())))))
        fun r => .jump dDone (Arg.var r.fst, ())) m := by
  let cTbs : CBS :=
    { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs.length), len := BitVec.ofNat 64 tbs.length }
  have hWeakenMF : ∀ mX p bs, X509FrameBytesReadable ro mX R p bs →
      X509FrameBytesReadable ro mX (F ⋆ M) p bs := fun _ _ _ h =>
    frameBytesReadable_weaken_sep h hWeakenM
  refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pNm m1 hm1 hDisj1 hNull1 dNm hdNm => ?_
  obtain ⟨hNull1', hpNmNe⟩ := hNull1 hNull
  have hm1S : (region pNm 16 ⋆ Eq (cTbs.At pTbs) ⋆ F ⋆ M) m1 := by
    have h := sep_subst_eq_l (by fperm hm1) hm; fperm h
  have hfb1 := frameBytesReadable_ro_inter hfb hDisj1
  have hUnw : ∀ rc H' mX, (H' ⋆ (region pNm 16 ⋆ F)) mX →
      (∀ m', (H' ⋆ F) m' → dDone (rc, ()) m') → dNm (rc, ()) mX :=
    fun rc H' mX hmX hq => hdNm (rc, ()) mX (H' ⋆ F) (by fperm hmX) hq
  have hFail1 : ∀ mX, (region pNm 16 ⋆ region pTbs 16 ⋆ F ⋆ M) mX →
      (match derGetTlv tbs 0x30 with
       | none => True
       | some (nm, _) => !checkDerName nm || (certMode.toNat == 1 && nm.isEmpty)) →
      dNm (0#32, ()) mX := fun mX hmX hCond =>
    hUnw 0#32 (region pTbs 16 ⋆ M) mX (by fperm hmX) fun m' hm' =>
      hFail m' (by fperm hm') hCond
  have hTbsNe := ptr_add_ne_zero hCertNe hCertNW (off := tbsEnd - tbs.length) (by omega)
  have hTbsLen : tbs.length = cTbs.len.toNat := by
    simp [cTbs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tbs.length < 2 ^ 64)]
  refine wpRoInd_call_der_u32_jnz hDer hpTbsNe hpNmNe hTbsNe hTbsLen (by fperm hm1S)
    (hWeakenMF m1 _ _ hfb1) ?_ ?_
  · intro hN
    exact hFail1 m1 (by have r := cbs_At_to_region (p := pTbs) (by fperm hm1S); fperm r)
      (by have h30 : derGetTlv tbs 0x30 = none := hN; simp [h30])
  · intro nmBs tbsNext m2 hD hhdr hsum _ _ hm2 hdom2 _ _
    let hdr := tbs.length - (nmBs.length + tbsNext.length)
    have hPtrNext : cTbs.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 nmBs.length =
        certPtr + BitVec.ofNat 64 (tbsEnd - tbsNext.length) := by
      dsimp only [cTbs]; rw [BitVec.add_assoc, BitVec.add_assoc,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 2; omega
    let cTbsNext : CBS :=
      { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbsNext.length),
        len := BitVec.ofNat 64 tbsNext.length }
    let cNm : CBS :=
      { data := cTbs.data + BitVec.ofNat 64 hdr, len := BitVec.ofNat 64 nmBs.length }
    have hm2' : (Eq (cTbsNext.At pTbs) ⋆ Eq (cNm.At pNm) ⋆ F ⋆ M) m2 := by
      rw [hPtrNext] at hm2; fperm hm2
    have hfb2 := frameBytesReadable_ro_inter hfb1 (mem_inter_ro_of_same_dom hdom2)
    have hfbNm : X509FrameBytesReadable ro m2 R cNm.data nmBs := by
      have h := frameBytesReadable_slice hfb2 (off := hdr) (len := nmBs.length)
        (by omega) (by omega)
      exact (derGetTlv_some_slice hD).2.2.1.symm ▸ h
    have hfbNext : X509FrameBytesReadable ro m2 R cTbsNext.data tbsNext := by
      have h := frameBytesReadable_slice hfb2 (off := hdr + nmBs.length) (len := tbsNext.length)
        (by omega) (by omega)
      have hP : cTbs.data + BitVec.ofNat 64 (hdr + nmBs.length) = cTbsNext.data := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, hPtrNext]
      rw [hP, List.take_of_length_le (by simp [List.length_drop, hdr]; omega)] at h
      exact (derGetTlv_some_slice hD).2.2.2.symm ▸ h
    have hD' : derGetTlv tbs 0x30 = some (nmBs, tbsNext) := hD
    have hNull2 := nullReserved_of_same_dom hdom2 hNull1'
    have hTbsNW := ptr_add_no_wrap hCertNW (off := tbsEnd - tbs.length) (sub := tbs.length)
      (by omega)
    have hNmNe := ptr_add_ne_zero hTbsNe hTbsNW (off := hdr) (by omega)
    have hNmNW := ptr_add_no_wrap hTbsNW (off := hdr) (sub := nmBs.length) (by omega)
    have hNmLen : nmBs.length = cNm.len.toNat := by
      simp [cNm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nmBs.length < 2 ^ 64)]
    have hBrNm : BytesReadable ro m2 cNm.data nmBs :=
      bytesReadable_of_frame (by fperm hm2' : (_ ⋆ (F ⋆ M)) m2) (hWeakenMF m2 _ _ hfbNm)
    refine wpRoInd_call_check_der_name_jnz hName hpNmNe hNmNe hNull2 hNmLen hNmNW (by fperm hm2')
      hBrNm ?_ ?_
    · intro hNmOk
      refine wpRoInd_join_group (fun () mj => mj = m2 ∧
          (certMode.toNat == 1 && nmBs.isEmpty) = false) ?_ ?_
      · rintro _ ⟨⟩ mj ⟨hmj, hCaOk⟩; subst mj
        have hm2R : (Eq (cTbsNext.At pTbs) ⋆ (region pNm 16 ⋆ F) ⋆ M) m2 := by
          have r := cbs_At_to_region (p := pNm) (by fperm hm2'); fperm r
        exact hNext dNm nmBs tbsNext m2 (region pNm 16 ⋆ F) hD' hNmOk hCaOk (by omega) hNull2
          hm2R hfbNext hUnw
      · intro Jc hJc
        by_cases hcm1 : certMode = 1#32
        · subst hcm1
          refine ⟨fun _ => ?_, fun hf => absurd (show (1#32 == 1#32) = false from hf) (by decide)⟩
          refine ⟨cNm.len, load_cbs_len_ro (p := pNm) (by fperm hm2'), ?_⟩
          cases nmBs with
          | nil =>
            exact ⟨fun _ => hFail1 m2
                (by have r1 := cbs_At_to_region (p := pNm) (by fperm hm2')
                    have r2 := cbs_At_to_region (p := pTbs) (by fperm r1); fperm r2)
                (by simp [hD', hNmOk]),
              fun hf => absurd (show (0#64 == 0#64) = false from hf) (by decide)⟩
          | cons b0 bR =>
            have hNe0 : (cNm.len == 0#64) = false := by
              rw [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
              have hlt : (b0 :: bR).length < 2 ^ 64 := by omega
              simp only [cNm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this
            exact ⟨fun ht => absurd (hNe0.symm.trans ht) (by decide),
              fun _ => hJc () m2 ⟨rfl, rfl⟩⟩
        · have hNe1 : (certMode == 1#32) = false := beq_eq_false_iff_ne.mpr hcm1
          have hNatNe1 : (certMode.toNat == 1) = false := by
            rw [beq_eq_false_iff_ne]; intro heq; exact hcm1 (BitVec.eq_of_toNat_eq heq)
          exact ⟨fun ht => absurd (hNe1.symm.trans ht) (by decide),
            fun _ => hJc () m2 ⟨rfl, by simp [hNatNe1]⟩⟩
    · intro hNmBad
      exact hFail1 m2
        (by have r1 := cbs_At_to_region (p := pNm) (by fperm hm2')
            have r2 := cbs_At_to_region (p := pTbs) (by fperm r1); fperm r2)
        (by simp [hD', hNmBad])

/-- Validity stage (`validity` TLV + `nb14`/`na14` + `asym_check_der_time` x2 + `time14_le`). -/
public theorem wpRoInd_cert_val_stage {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {pTbs certPtr : BitVec 64} {tbsEnd certLen : Nat}
    {tbs4 : List UInt8} {F M R : Mem 64 → Prop} {m : Mem 64} {dDone : Cont [i32]}
    {next : Cont [i32] → Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hTime : Γ.Has "asym_check_der_time" (asymCheckDerTimeSpec ro))
    (hLe : Γ.Has "asym_time14_le" (asymTime14LeSpec ro))
    (hpTbsNe : pTbs ≠ 0#64) (hNull : x509NullReserved ro m)
    (hCertNe : certPtr ≠ 0#64) (hCertNW : certPtr.toNat + certLen < 2 ^ 64)
    (hEndLe : tbsEnd ≤ certLen) (hTbsLe : tbs4.length ≤ tbsEnd)
    (hm : (Eq (({ data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs4.length),
                  len := BitVec.ofNat 64 tbs4.length } : CBS).At pTbs) ⋆ F ⋆ M) m)
    (hWeakenM : ∀ mX, M mX → ∃ P, (P ⋆ R) mX)
    (hfb : X509FrameBytesReadable ro m R (certPtr + BitVec.ofNat 64 (tbsEnd - tbs4.length)) tbs4)
    (hFail : ∀ m', (region pTbs 16 ⋆ F ⋆ M) m' →
      (match derGetTlv tbs4 0x30 with
       | none => True
       | some (valBs, _) =>
         match parseDerTime14 valBs with
         | none => True
         | some (nb14, val1) =>
           match parseDerTime14 val1 with
           | some (na14, []) => bytesLexLe nb14 na14 = false
           | _ => True) →
      dDone (0#32, ()) m')
    (hNext : ∀ {Q' : Post rs} {X' : XPost} (dNa : Cont [i32])
      (valBs tbs5 nb14 val1 na14 : List UInt8) (mNext : Mem 64) (F' : Mem 64 → Prop),
      derGetTlv tbs4 0x30 = some (valBs, tbs5) →
      parseDerTime14 valBs = some (nb14, val1) →
      parseDerTime14 val1 = some (na14, []) →
      bytesLexLe nb14 na14 = true →
      tbs5.length ≤ tbs4.length →
      x509NullReserved ro mNext →
      (Eq (({ data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs5.length),
              len := BitVec.ofNat 64 tbs5.length } : CBS).At pTbs) ⋆ F' ⋆ M) mNext →
      X509FrameBytesReadable ro mNext R
        (certPtr + BitVec.ofNat 64 (tbsEnd - tbs5.length)) tbs5 →
      (∀ rc H' mX, (H' ⋆ F') mX → (∀ m', (H' ⋆ F) m' → dDone (rc, ()) m') → dNa (rc, ()) mX) →
      wpRoInd ro Γ Ψ Q' X' (next dNa) mNext) :
    wpRoInd ro Γ Ψ Q X
      (.stackalloc 16 8 (ts := [i32]) (fun pVal dVal =>
        .store (t := i64) (Arg.imm 0#64) (Arg.var pVal)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var pVal, Arg.imm 8#64, ()) } fun u1 =>
         .store (t := i64) (Arg.imm 0#64) (Arg.var u1.fst)
         (.stackalloc 14 1 (ts := [i32]) (fun pNb dNb =>
           .store (t := i64) (Arg.imm 0#64) (Arg.var pNb)
           (.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var pNb, Arg.imm 8#64, ()) } fun u2 =>
            .store (t := i32) (Arg.imm 0#32) (Arg.var u2.fst)
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var pNb, Arg.imm 12#64, ()) } fun u3 =>
             .store (t := i16) (Arg.imm 0#16) (Arg.var u3.fst)
             (.stackalloc 14 1 (ts := [i32]) (fun pNa dNa =>
               .store (t := i64) (Arg.imm 0#64) (Arg.var pNa)
               (.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var pNa, Arg.imm 8#64, ()) } fun u4 =>
                .store (t := i32) (Arg.imm 0#32) (Arg.var u4.fst)
                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var pNa, Arg.imm 12#64, ()) } fun u5 =>
                 .store (t := i16) (Arg.imm 0#16) (Arg.var u5.fst)
                 (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                          args := (Arg.imm 48#32, ()) } fun tg =>
                  .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                    (Arg.var pTbs, Arg.var tg.fst, Arg.var pVal, ()) fun r1 =>
                  .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                          args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
                  .jnz (Arg.var ok1.fst)
                    (.let_ { sig := [i32], code := OpCode.sext 32 64,
                             args := (Arg.imm 0#32, ()) } fun i1 =>
                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var pNb, Arg.var i1.fst, ()) } fun p1 =>
                     .call (as := [i64, i64]) (bs := [i32]) "asym_check_der_time"
                       (Arg.var pVal, Arg.var p1.fst, ()) fun r2 =>
                     .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                             args := (Arg.var r2.fst, Arg.imm 0#32, ()) } fun ok2 =>
                     .jnz (Arg.var ok2.fst)
                       (.let_ { sig := [i32], code := OpCode.sext 32 64,
                                args := (Arg.imm 0#32, ()) } fun i2 =>
                        .let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var pNa, Arg.var i2.fst, ()) } fun p2 =>
                        .call (as := [i64, i64]) (bs := [i32]) "asym_check_der_time"
                          (Arg.var pVal, Arg.var p2.fst, ()) fun r3 =>
                        .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                args := (Arg.var r3.fst, Arg.imm 0#32, ()) } fun ok3 =>
                        .jnz (Arg.var ok3.fst)
                          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var pVal, Arg.imm 8#64, ()) } fun lp =>
                           .load i64 (Arg.var lp.fst) fun vl =>
                           .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                                   args := (Arg.var vl, Arg.imm 0#64, ()) } fun vn0 =>
                           .jnz (Arg.var vn0.fst) (.jump dNa (Arg.imm 0#32, ()))
                             (.let_ { sig := [i32], code := OpCode.sext 32 64,
                                      args := (Arg.imm 0#32, ()) } fun i3 =>
                              .let_ { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var pNb, Arg.var i3.fst, ()) } fun p3 =>
                              .let_ { sig := [i32], code := OpCode.sext 32 64,
                                      args := (Arg.imm 0#32, ()) } fun i4 =>
                              .let_ { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var pNa, Arg.var i4.fst, ()) } fun p4 =>
                              .call (as := [i64, i64]) (bs := [i32]) "asym_time14_le"
                                (Arg.var p3.fst, Arg.var p4.fst, ()) fun r4 =>
                              .let_ { sig := [i32, i32],
                                      code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                      args := (Arg.var r4.fst, Arg.imm 0#32, ()) } fun ok4 =>
                              .jnz (Arg.var ok4.fst) (next dNa) (.jump dNa (Arg.imm 0#32, ()))))
                          (.jump dNa (Arg.imm 0#32, ())))
                       (.jump dNa (Arg.imm 0#32, ())))
                    (.jump dNa (Arg.imm 0#32, ()))))))
               fun r => .jump dNb (Arg.var r.fst, ())))))
           fun r => .jump dVal (Arg.var r.fst, ()))))
        fun r => .jump dDone (Arg.var r.fst, ())) m := by
  let cTbs4 : CBS :=
    { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs4.length), len := BitVec.ofNat 64 tbs4.length }
  have hWeakenP : ∀ (P0 : Mem 64 → Prop) mX p bs, X509FrameBytesReadable ro mX R p bs →
      X509FrameBytesReadable ro mX (P0 ⋆ M) p bs := fun _ _ _ _ h =>
    frameBytesReadable_weaken_sep h hWeakenM
  refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pVal mG hmG hDisjG hNullG dVal hdVal => ?_
  obtain ⟨hNullG', hpValNe⟩ := hNullG hNull
  refine wpRoInd_sa_buf14_zero (H := Eq mG) rfl fun pNb mH hmH hDisjH hNullH dNb hdNb => ?_
  obtain ⟨hNullH', hpNbNe⟩ := hNullH hNullG'
  refine wpRoInd_sa_buf14_zero (H := Eq mH) rfl fun pNa mI hmI hDisjI hNullI dNa hdNa => ?_
  obtain ⟨hNullI', hpNaNe⟩ := hNullI hNullH'
  have hmIS : (region pNa 14 ⋆ region pNb 14 ⋆ region pVal 16 ⋆ Eq (cTbs4.At pTbs) ⋆ F ⋆ M) mI := by
    have h1 := sep_subst_eq_l (by fperm hmG) hm
    have h2 := sep_subst_eq_l (by fperm hmH) h1
    have h3 := sep_subst_eq_l (by fperm hmI) h2; fperm h3
  have hfbI := frameBytesReadable_ro_inter hfb fun h => hDisjI (hDisjH (hDisjG h))
  have hUnw : ∀ rc H' mX, (H' ⋆ (region pNa 14 ⋆ region pNb 14 ⋆ region pVal 16 ⋆ F)) mX →
      (∀ m', (H' ⋆ F) m' → dDone (rc, ()) m') → dNa (rc, ()) mX :=
    fun rc H' mX hmX hq =>
      hdNa (rc, ()) mX (H' ⋆ region pNb 14 ⋆ region pVal 16 ⋆ F) (by fperm hmX) fun _ u1 =>
      hdNb (rc, ()) _ (H' ⋆ region pVal 16 ⋆ F) (by fperm u1) fun _ u2 =>
      hdVal (rc, ()) _ (H' ⋆ F) (by fperm u2) hq
  have hFailI : ∀ mX, (region pNa 14 ⋆ region pNb 14 ⋆ region pVal 16 ⋆ region pTbs 16 ⋆ F ⋆ M) mX →
      (match derGetTlv tbs4 0x30 with
       | none => True
       | some (valBs, _) =>
         match parseDerTime14 valBs with
         | none => True
         | some (nb14, val1) =>
           match parseDerTime14 val1 with
           | some (na14, []) => bytesLexLe nb14 na14 = false
           | _ => True) →
      dNa (0#32, ()) mX := fun mX hmX hCond =>
    hUnw 0#32 (region pTbs 16 ⋆ M) mX (by fperm hmX) fun m' hm' => hFail m' (by fperm hm') hCond
  have hTbs4Ne := ptr_add_ne_zero hCertNe hCertNW (off := tbsEnd - tbs4.length) (by omega)
  have hTbs4Len : tbs4.length = cTbs4.len.toNat := by
    simp [cTbs4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tbs4.length < 2 ^ 64)]
  refine wpRoInd_call_der_u32_jnz hDer hpTbsNe hpValNe hTbs4Ne hTbs4Len (by fperm hmIS)
    (hWeakenP (region pNa 14 ⋆ region pNb 14 ⋆ F) mI _ _ hfbI) ?_ ?_
  · intro hN
    exact hFailI mI (by have r := cbs_At_to_region (p := pTbs) (by fperm hmIS); fperm r)
      (by have h30 : derGetTlv tbs4 0x30 = none := hN; simp [h30])
  · intro valBs tbs5 mJ hDVal hhdrV hsumV _ _ hmJ hdomJ _ _
    let hdrV := tbs4.length - (valBs.length + tbs5.length)
    have hPtrTbs5 : cTbs4.data + BitVec.ofNat 64 hdrV + BitVec.ofNat 64 valBs.length =
        certPtr + BitVec.ofNat 64 (tbsEnd - tbs5.length) := by
      dsimp only [cTbs4]; rw [BitVec.add_assoc, BitVec.add_assoc,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 2; omega
    let cTbs5 : CBS :=
      { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs5.length),
        len := BitVec.ofNat 64 tbs5.length }
    let cVal : CBS :=
      { data := cTbs4.data + BitVec.ofNat 64 hdrV, len := BitVec.ofNat 64 valBs.length }
    have hmJ' : (Eq (cTbs5.At pTbs) ⋆ Eq (cVal.At pVal) ⋆ region pNa 14 ⋆ region pNb 14 ⋆
        F ⋆ M) mJ := by rw [hPtrTbs5] at hmJ; fperm hmJ
    have hfbJR := frameBytesReadable_ro_inter hfbI (mem_inter_ro_of_same_dom hdomJ)
    have hfbValJ : X509FrameBytesReadable ro mJ R cVal.data valBs := by
      have h := frameBytesReadable_slice hfbJR (off := hdrV) (len := valBs.length)
        (by omega) (by omega)
      exact (derGetTlv_some_slice hDVal).2.2.1.symm ▸ h
    have hfbTbs5J : X509FrameBytesReadable ro mJ R cTbs5.data tbs5 := by
      have h := frameBytesReadable_slice hfbJR (off := hdrV + valBs.length) (len := tbs5.length)
        (by omega) (by omega)
      have hP : cTbs4.data + BitVec.ofNat 64 (hdrV + valBs.length) = cTbs5.data := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, hPtrTbs5]
      rw [hP, List.take_of_length_le (by simp [List.length_drop, hdrV]; omega)] at h
      exact (derGetTlv_some_slice hDVal).2.2.2.symm ▸ h
    have hDVal' : derGetTlv tbs4 0x30 = some (valBs, tbs5) := hDVal
    have hNullJ := nullReserved_of_same_dom hdomJ hNullI'
    have hTbs4NW := ptr_add_no_wrap hCertNW (off := tbsEnd - tbs4.length) (sub := tbs4.length)
      (by omega)
    have hValNe := ptr_add_ne_zero hTbs4Ne hTbs4NW (off := hdrV) (by omega)
    have hValNW := ptr_add_no_wrap hTbs4NW (off := hdrV) (sub := valBs.length) (by omega)
    have hValLen : valBs.length = cVal.len.toNat := by
      simp [cVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : valBs.length < 2 ^ 64)]
    refine wpRoInd_call_check_der_time_idx0 hTime hpValNe hpNbNe hValNe hNullJ hValLen
      (by fperm hmJ') (hWeakenP (Eq (cTbs5.At pTbs) ⋆ region pNa 14 ⋆ F) mJ _ _ hfbValJ) ?_ ?_
    · intro mK hN hmK _
      exact hFailI mK (by have r := cbs_At_to_region (p := pTbs) (by fperm hmK); fperm r)
        (by simp [hDVal', hN])
    · intro nb14 val1 mK hT1 hNbL hVal1Le hmK hdomK
      let cVal1 : CBS :=
        { data := cVal.data + BitVec.ofNat 64 (valBs.length - val1.length),
          len := BitVec.ofNat 64 val1.length }
      have hNullK := nullReserved_of_same_dom hdomK hNullJ
      have hVal1Ne := ptr_add_ne_zero hValNe hValNW (off := valBs.length - val1.length) (by omega)
      have hVal1Len : val1.length = cVal1.len.toNat := by
        simp [cVal1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : val1.length < 2 ^ 64)]
      have hVal1Drop : val1 = valBs.drop (valBs.length - val1.length) :=
        parseDerTime14_rem_drop hT1
      have hfbVal1K : X509FrameBytesReadable ro mK R cVal1.data val1 := by
        have h := frameBytesReadable_slice
          (frameBytesReadable_ro_inter hfbValJ (mem_inter_ro_of_same_dom hdomK))
          (off := valBs.length - val1.length) (len := val1.length) (by omega) (by omega)
        rw [List.take_of_length_le (by simp [List.length_drop]; omega)] at h
        exact hVal1Drop.symm ▸ h
      refine wpRoInd_call_check_der_time_idx0 hTime hpValNe hpNaNe hVal1Ne hNullK hVal1Len
        (by fperm hmK) (hWeakenP (Eq (nb14.At pNb) ⋆ Eq (cTbs5.At pTbs) ⋆ F) mK _ _ hfbVal1K) ?_ ?_
      · intro mL hN hmL _
        exact hFailI mL
          (by have r1 := bytes_to_region_sep hNbL (by fperm hmL)
              have r2 := cbs_At_to_region (p := pTbs) (by fperm r1); fperm r2)
          (by simp [hDVal', hT1, hN])
      · intro na14 val2 mL hT2 hNaL hVal2Le hmL hdomL
        let cVal2 : CBS :=
          { data := cVal1.data + BitVec.ofNat 64 (val1.length - val2.length),
            len := BitVec.ofNat 64 val2.length }
        have hmLFail : (region pNa 14 ⋆ region pNb 14 ⋆ region pVal 16 ⋆ region pTbs 16 ⋆
            F ⋆ M) mL := by
          have r1 := bytes_to_region_sep hNaL (by fperm hmL)
          have r2 := bytes_to_region_sep hNbL (by fperm r1)
          have r3 := cbs_At_to_region (p := pVal) (by fperm r2)
          have r4 := cbs_At_to_region (p := pTbs) (by fperm r3); fperm r4
        refine ⟨cVal2.len, load_cbs_len_ro (p := pVal) (by fperm hmL), ?_⟩
        cases val2 with
        | cons bR rR =>
          have hNe0 : (cVal2.len != 0#64) = true := by
            rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
            have hlt : (bR :: rR).length < 2 ^ 64 := by omega
            simp only [cVal2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simp at this
          exact ⟨fun _ => hFailI mL hmLFail (by simp [hDVal', hT1, hT2]),
            fun hf => absurd (hNe0.symm.trans hf) (by decide)⟩
        | nil =>
          have hEq0 : (cVal2.len != 0#64) = false := by simp [cVal2]
          refine ⟨fun ht => absurd (hEq0.symm.trans ht) (by decide), fun _ => ?_⟩
          refine wpRoInd_call_time14_le_idx0 hLe hNbL hNaL (Or.inl ⟨_, by fperm hmL⟩)
            (Or.inl ⟨_, by fperm hmL⟩) ?_ ?_
          · intro hLeOk
            have hmLReg : (Eq (cTbs5.At pTbs) ⋆
                (region pNa 14 ⋆ region pNb 14 ⋆ region pVal 16 ⋆ F) ⋆ M) mL := by
              have r1 := bytes_to_region_sep hNaL (by fperm hmL)
              have r2 := bytes_to_region_sep hNbL (by fperm r1)
              have r3 := cbs_At_to_region (p := pVal) (by fperm r2); fperm r3
            have hNullL := nullReserved_of_same_dom hdomL hNullK
            have hfbTbs5L := frameBytesReadable_ro_inter hfbTbs5J
              (mem_inter_ro_of_same_dom fun a => (hdomK a).trans (hdomL a))
            exact hNext dNa valBs tbs5 nb14 val1 na14 mL
              (region pNa 14 ⋆ region pNb 14 ⋆ region pVal 16 ⋆ F) hDVal' hT1 hT2 hLeOk
              (by omega) hNullL hmLReg hfbTbs5L hUnw
          · intro hLeBad
            exact hFailI mL hmLFail (by simp [hDVal', hT1, hT2, hLeBad])

/-- Serial + `tbs_sig_alg` stage (`0x02` + `asym_is_valid_der_integer` + `0x30` + Ed25519 alg). -/
public theorem wpRoInd_cert_serial_tsa_stage {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {pTbs certPtr : BitVec 64} {tbsEnd certLen : Nat}
    {tbs1 : List UInt8} {F M R : Mem 64 → Prop} {m : Mem 64} {dDone : Cont [i32]}
    {next : Cont [i32] → Expr Val Cont rs}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hInt : Γ.Has "asym_is_valid_der_integer" (asymIsValidDerIntegerSpec ro))
    (hAlg : Γ.Has "asym_is_ed25519_alg_seq" (asymIsEd25519AlgSeqSpec ro))
    (hpTbsNe : pTbs ≠ 0#64) (hNull : x509NullReserved ro m)
    (hCertNe : certPtr ≠ 0#64) (hCertNW : certPtr.toNat + certLen < 2 ^ 64)
    (hEndLe : tbsEnd ≤ certLen) (hTbsLe : tbs1.length ≤ tbsEnd)
    (hm : (Eq (({ data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length),
                  len := BitVec.ofNat 64 tbs1.length } : CBS).At pTbs) ⋆ F ⋆ M) m)
    (hWeakenM : ∀ mX, M mX → ∃ P, (P ⋆ R) mX)
    (hfb : X509FrameBytesReadable ro m R (certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length)) tbs1)
    (hFail : ∀ m', (region pTbs 16 ⋆ F ⋆ M) m' →
      (match derGetTlv tbs1 0x02 with
       | none => True
       | some (serBs, tbs2) =>
         if !derIntegerValid serBs false then True
         else match derGetTlv tbs2 0x30 with
         | none => True
         | some (tsaBs, _) => isEd25519AlgSeq tsaBs = false) →
      dDone (0#32, ()) m')
    (hNext : ∀ {Q' : Post rs} {X' : XPost} (dTsa : Cont [i32])
      (serBs tbs2 tsaBs tbs3 : List UInt8) (mNext : Mem 64) (F' : Mem 64 → Prop),
      derGetTlv tbs1 0x02 = some (serBs, tbs2) →
      derIntegerValid serBs false = true →
      derGetTlv tbs2 0x30 = some (tsaBs, tbs3) →
      isEd25519AlgSeq tsaBs = true →
      tbs3.length ≤ tbs1.length →
      x509NullReserved ro mNext →
      (Eq (({ data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs3.length),
              len := BitVec.ofNat 64 tbs3.length } : CBS).At pTbs) ⋆ F' ⋆ M) mNext →
      X509FrameBytesReadable ro mNext R
        (certPtr + BitVec.ofNat 64 (tbsEnd - tbs3.length)) tbs3 →
      (∀ rc H' mX, (H' ⋆ F') mX → (∀ m', (H' ⋆ F) m' → dDone (rc, ()) m') → dTsa (rc, ()) mX) →
      wpRoInd ro Γ Ψ Q' X' (next dTsa) mNext) :
    wpRoInd ro Γ Ψ Q X
      (.stackalloc 16 8 (ts := [i32]) (fun pSer dSer =>
        .store (t := i64) (Arg.imm 0#64) (Arg.var pSer)
        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var pSer, Arg.imm 8#64, ()) } fun u1 =>
         .store (t := i64) (Arg.imm 0#64) (Arg.var u1.fst)
         (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                  args := (Arg.imm 2#32, ()) } fun tg1 =>
          .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
            (Arg.var pTbs, Arg.var tg1.fst, Arg.var pSer, ()) fun r1 =>
          .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                  args := (Arg.var r1.fst, Arg.imm 0#32, ()) } fun ok1 =>
          .jnz (Arg.var ok1.fst)
            (.call (as := [i64, i32]) (bs := [i32]) "asym_is_valid_der_integer"
               (Arg.var pSer, Arg.imm 0#32, ()) fun r2 =>
             .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                     args := (Arg.var r2.fst, Arg.imm 0#32, ()) } fun ok2 =>
             .jnz (Arg.var ok2.fst)
               (.stackalloc 16 8 (ts := [i32]) (fun pTsa dTsa =>
                 .store (t := i64) (Arg.imm 0#64) (Arg.var pTsa)
                 (.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var pTsa, Arg.imm 8#64, ()) } fun u2 =>
                  .store (t := i64) (Arg.imm 0#64) (Arg.var u2.fst)
                  (.let_ { sig := [i32], code := OpCode.trunc 32 8,
                           args := (Arg.imm 48#32, ()) } fun tg2 =>
                   .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                     (Arg.var pTbs, Arg.var tg2.fst, Arg.var pTsa, ()) fun r3 =>
                   .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                           args := (Arg.var r3.fst, Arg.imm 0#32, ()) } fun ok3 =>
                   .jnz (Arg.var ok3.fst)
                     (.load i64 (Arg.var pTsa) fun alo =>
                      .let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var pTsa, Arg.imm 8#64, ()) } fun ahp =>
                      .load i64 (Arg.var ahp.fst) fun ahi =>
                      .call (as := [i64, i64]) (bs := [i32]) "asym_is_ed25519_alg_seq"
                        (Arg.var alo, Arg.var ahi, ()) fun r4 =>
                      .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                              args := (Arg.var r4.fst, Arg.imm 0#32, ()) } fun ok4 =>
                      .jnz (Arg.var ok4.fst) (next dTsa) (.jump dTsa (Arg.imm 0#32, ())))
                     (.jump dTsa (Arg.imm 0#32, ())))))
                 fun r => .jump dSer (Arg.var r.fst, ()))
               (.jump dSer (Arg.imm 0#32, ())))
            (.jump dSer (Arg.imm 0#32, ())))))
        fun r => .jump dDone (Arg.var r.fst, ())) m := by
  let cTbs1 : CBS :=
    { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs1.length), len := BitVec.ofNat 64 tbs1.length }
  have hWeakenP : ∀ (P0 : Mem 64 → Prop) mX p bs, X509FrameBytesReadable ro mX R p bs →
      X509FrameBytesReadable ro mX (P0 ⋆ M) p bs := fun _ _ _ _ h =>
    frameBytesReadable_weaken_sep h hWeakenM
  refine wpRoInd_sa_cbs_zero (H := Eq m) rfl fun pSer mA hmA hDisjA hNullA dSer hdSer => ?_
  obtain ⟨hNullA', hpSerNe⟩ := hNullA hNull
  have hmAS : (region pSer 16 ⋆ Eq (cTbs1.At pTbs) ⋆ F ⋆ M) mA := by
    have h := sep_subst_eq_l (by fperm hmA) hm; fperm h
  have hfbA := frameBytesReadable_ro_inter hfb hDisjA
  have hFailA : ∀ mX, (region pSer 16 ⋆ region pTbs 16 ⋆ F ⋆ M) mX →
      (match derGetTlv tbs1 0x02 with
       | none => True
       | some (serBs, tbs2) =>
         if !derIntegerValid serBs false then True
         else match derGetTlv tbs2 0x30 with
         | none => True
         | some (tsaBs, _) => isEd25519AlgSeq tsaBs = false) →
      dSer (0#32, ()) mX := fun mX hmX hCond =>
    hdSer (0#32, ()) mX (region pTbs 16 ⋆ F ⋆ M) (by fperm hmX) fun m' hm' => hFail m' hm' hCond
  have hTbs1Ne := ptr_add_ne_zero hCertNe hCertNW (off := tbsEnd - tbs1.length) (by omega)
  have hTbs1Len : tbs1.length = cTbs1.len.toNat := by
    simp [cTbs1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tbs1.length < 2 ^ 64)]
  refine wpRoInd_call_der_u32_jnz hDer hpTbsNe hpSerNe hTbs1Ne hTbs1Len (by fperm hmAS)
    (hWeakenP F mA _ _ hfbA) ?_ ?_
  · intro hN
    exact hFailA mA (by have r := cbs_At_to_region (p := pTbs) (by fperm hmAS); fperm r)
      (by have h02 : derGetTlv tbs1 0x02 = none := hN; simp [h02])
  · intro serBs tbs2 mB hDSer hhdrS hsumS _ _ hmB hdomB _ _
    let hdrS := tbs1.length - (serBs.length + tbs2.length)
    have hPtrTbs2 : cTbs1.data + BitVec.ofNat 64 hdrS + BitVec.ofNat 64 serBs.length =
        certPtr + BitVec.ofNat 64 (tbsEnd - tbs2.length) := by
      dsimp only [cTbs1]; rw [BitVec.add_assoc, BitVec.add_assoc,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 2; omega
    let cTbs2 : CBS :=
      { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs2.length),
        len := BitVec.ofNat 64 tbs2.length }
    let cSer : CBS :=
      { data := cTbs1.data + BitVec.ofNat 64 hdrS, len := BitVec.ofNat 64 serBs.length }
    have hmB' : (Eq (cTbs2.At pTbs) ⋆ Eq (cSer.At pSer) ⋆ F ⋆ M) mB := by
      rw [hPtrTbs2] at hmB; fperm hmB
    have hfbBR := frameBytesReadable_ro_inter hfbA (mem_inter_ro_of_same_dom hdomB)
    have hfbSerB : X509FrameBytesReadable ro mB R cSer.data serBs := by
      have h := frameBytesReadable_slice hfbBR (off := hdrS) (len := serBs.length)
        (by omega) (by omega)
      exact (derGetTlv_some_slice hDSer).2.2.1.symm ▸ h
    have hfbTbs2B : X509FrameBytesReadable ro mB R cTbs2.data tbs2 := by
      have h := frameBytesReadable_slice hfbBR (off := hdrS + serBs.length) (len := tbs2.length)
        (by omega) (by omega)
      have hP : cTbs1.data + BitVec.ofNat 64 (hdrS + serBs.length) = cTbs2.data := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, hPtrTbs2]
      rw [hP, List.take_of_length_le (by simp [List.length_drop, hdrS]; omega)] at h
      exact (derGetTlv_some_slice hDSer).2.2.2.symm ▸ h
    have hDSer' : derGetTlv tbs1 0x02 = some (serBs, tbs2) := hDSer
    have hSerLen : serBs.length = cSer.len.toNat := by
      simp [cSer, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : serBs.length < 2 ^ 64)]
    have hBrSer : BytesReadable ro mB cSer.data serBs :=
      bytesReadable_of_frame (by fperm hmB' : (_ ⋆ (F ⋆ M)) mB) (hWeakenP F mB _ _ hfbSerB)
    refine wpRoInd_call_is_valid_der_integer hInt hpSerNe hSerLen (by fperm hmB') hBrSer ?_
    rw [show decide (0#32 ≠ 0#32) = false from rfl]
    cases hIntV : derIntegerValid serBs false
    · refine wpRoInd_jnz_ne0_0 (hFailA mB ?_ (by simp [hDSer', hIntV]))
      have r1 := cbs_At_to_region (p := pSer) (by fperm hmB')
      have r2 := cbs_At_to_region (p := pTbs) (by fperm r1); fperm r2
    · refine wpRoInd_jnz_ne0_1 ?_
      have hmBSerR : (Eq (cTbs2.At pTbs) ⋆ region pSer 16 ⋆ F ⋆ M) mB := by
        have r := cbs_At_to_region (p := pSer) (by fperm hmB'); fperm r
      have hNullB := nullReserved_of_same_dom hdomB hNullA'
      refine wpRoInd_sa_cbs_zero (H := Eq mB) rfl fun pTsa mC hmC hDisjC hNullC dTsa hdTsa => ?_
      obtain ⟨hNullC', hpTsaNe⟩ := hNullC hNullB
      have hmCS : (region pTsa 16 ⋆ Eq (cTbs2.At pTbs) ⋆ region pSer 16 ⋆ F ⋆ M) mC := by
        have h := sep_subst_eq_l (by fperm hmC) hmBSerR; fperm h
      have hfbC := frameBytesReadable_ro_inter hfbTbs2B hDisjC
      have hUnw : ∀ rc H' mX, (H' ⋆ (region pTsa 16 ⋆ region pSer 16 ⋆ F)) mX →
          (∀ m', (H' ⋆ F) m' → dDone (rc, ()) m') → dTsa (rc, ()) mX :=
        fun rc H' mX hmX hq =>
          hdTsa (rc, ()) mX (H' ⋆ region pSer 16 ⋆ F) (by fperm hmX) fun _ u1 =>
          hdSer (rc, ()) _ (H' ⋆ F) (by fperm u1) hq
      have hFailC : ∀ mX, (region pTsa 16 ⋆ region pSer 16 ⋆ region pTbs 16 ⋆ F ⋆ M) mX →
          (match derGetTlv tbs2 0x30 with
           | none => True
           | some (tsaBs, _) => isEd25519AlgSeq tsaBs = false) →
          dTsa (0#32, ()) mX := fun mX hmX hCond =>
        hUnw 0#32 (region pTbs 16 ⋆ M) mX (by fperm hmX) fun m' hm' =>
          hFail m' (by fperm hm') (by simp [hDSer', hIntV]; exact hCond)
      have hTbs2Ne := ptr_add_ne_zero hCertNe hCertNW (off := tbsEnd - tbs2.length) (by omega)
      have hTbs2Len : tbs2.length = cTbs2.len.toNat := by
        simp [cTbs2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tbs2.length < 2 ^ 64)]
      refine wpRoInd_call_der_u32_jnz hDer hpTbsNe hpTsaNe hTbs2Ne hTbs2Len (by fperm hmCS)
        (hWeakenP (region pSer 16 ⋆ F) mC _ _ hfbC) ?_ ?_
      · intro hN
        exact hFailC mC (by have r := cbs_At_to_region (p := pTbs) (by fperm hmCS); fperm r)
          (by have h30 : derGetTlv tbs2 0x30 = none := hN; simp [h30])
      · intro tsaBs tbs3 mD hDTsa hhdrT hsumT _ _ hmD hdomD _ _
        let hdrT := tbs2.length - (tsaBs.length + tbs3.length)
        have hPtrTbs3 : cTbs2.data + BitVec.ofNat 64 hdrT + BitVec.ofNat 64 tsaBs.length =
            certPtr + BitVec.ofNat 64 (tbsEnd - tbs3.length) := by
          dsimp only [cTbs2]; rw [BitVec.add_assoc, BitVec.add_assoc,
            ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 2; omega
        let cTbs3 : CBS :=
          { data := certPtr + BitVec.ofNat 64 (tbsEnd - tbs3.length),
            len := BitVec.ofNat 64 tbs3.length }
        let cTsa : CBS :=
          { data := cTbs2.data + BitVec.ofNat 64 hdrT, len := BitVec.ofNat 64 tsaBs.length }
        have hmD' : (Eq (cTbs3.At pTbs) ⋆ Eq (cTsa.At pTsa) ⋆ region pSer 16 ⋆ F ⋆ M) mD := by
          rw [hPtrTbs3] at hmD; fperm hmD
        have hfbDR := frameBytesReadable_ro_inter hfbC (mem_inter_ro_of_same_dom hdomD)
        have hfbTsaD : X509FrameBytesReadable ro mD R cTsa.data tsaBs := by
          have h := frameBytesReadable_slice hfbDR (off := hdrT) (len := tsaBs.length)
            (by omega) (by omega)
          exact (derGetTlv_some_slice hDTsa).2.2.1.symm ▸ h
        have hfbTbs3D : X509FrameBytesReadable ro mD R cTbs3.data tbs3 := by
          have h := frameBytesReadable_slice hfbDR (off := hdrT + tsaBs.length)
            (len := tbs3.length) (by omega) (by omega)
          have hP : cTbs2.data + BitVec.ofNat 64 (hdrT + tsaBs.length) = cTbs3.data := by
            rw [BitVec.ofNat_add, ← BitVec.add_assoc, hPtrTbs3]
          rw [hP, List.take_of_length_le (by simp [List.length_drop, hdrT]; omega)] at h
          exact (derGetTlv_some_slice hDTsa).2.2.2.symm ▸ h
        have hDTsa' : derGetTlv tbs2 0x30 = some (tsaBs, tbs3) := hDTsa
        have hNullD := nullReserved_of_same_dom hdomD hNullC'
        have hTbs2NW := ptr_add_no_wrap hCertNW (off := tbsEnd - tbs2.length) (sub := tbs2.length)
          (by omega)
        have hTsaNe := ptr_add_ne_zero hTbs2Ne hTbs2NW (off := hdrT) (by omega)
        have hTsaLen : tsaBs.length = cTsa.len.toNat := by
          simp [cTsa, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : tsaBs.length < 2 ^ 64)]
        have hBrTsa : BytesReadable ro mD cTsa.data tsaBs :=
          bytesReadable_of_frame (by fperm hmD' : (_ ⋆ (region pSer 16 ⋆ F ⋆ M)) mD)
            (hWeakenP (region pSer 16 ⋆ F) mD _ _ hfbTsaD)
        refine wpRoInd_call_alg_ptr_jnz hAlg hTsaNe hNullD hTsaLen (by fperm hmD') hBrTsa ?_ ?_
        · intro hTsaOk
          have hmDTsaR : (Eq (cTbs3.At pTbs) ⋆ (region pTsa 16 ⋆ region pSer 16 ⋆ F) ⋆ M) mD := by
            have r := cbs_At_to_region (p := pTsa) (by fperm hmD'); fperm r
          exact hNext dTsa serBs tbs2 tsaBs tbs3 mD (region pTsa 16 ⋆ region pSer 16 ⋆ F)
            hDSer' hIntV hDTsa' hTsaOk (by omega) hNullD hmDTsaR hfbTbs3D hUnw
        · intro hTsaBad
          exact hFailC mD
            (by have r1 := cbs_At_to_region (p := pTsa) (by fperm hmD')
                have r2 := cbs_At_to_region (p := pTbs) (by fperm r1); fperm r2)
            (by simp [hDTsa', hTsaBad])

#assert_std3 wpRoInd_sa_buf14_zero
#assert_std3 wpRoInd_tbs_opt_ver_val
#assert_std3 wpRoInd_cert_spki_stage
#assert_std3 wpRoInd_call_check_der_time_idx0
#assert_std3 wpRoInd_call_time14_le_idx0
#assert_std3 wpRoInd_cert_name_stage
#assert_std3 wpRoInd_cert_val_stage
#assert_std3 wpRoInd_cert_serial_tsa_stage

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
