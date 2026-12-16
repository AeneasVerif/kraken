/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Tls13.ProofsCore
public import LeanQbe.T.Examples.Crypto.Tls13.Aes256Record
public import LeanQbe.T.Examples.Crypto.AesGcm.Functional
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-! # Verified TLS 1.3 `AES-128-GCM` & `AES-256-GCM` Record-Layer Proofs (`Tls13.ProofsAes`) -/

set_option autoImplicit false
set_option backward.match.sparseCases false

namespace LeanQbe.T.Examples.Crypto.Tls13

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Crypto
open scoped LeanQbe.T.FC

/-! ## 1. `Aes256Record` Well-Formedness, Acyclicity, & Static DOIT Safety -/

private theorem tls13RecordSealAes256_wf : Fn.Wf tls13RecordSealAes256Fn := by t_wf_reify
private theorem tls13RecordOpenAes256_wf : Fn.Wf tls13RecordOpenAes256Fn := by t_wf_reify
public theorem tls13RecordAes256Mod_acyclic :
    tls13RecordAes256Mod.checkAcyclic = true := by t_kernel_rfl
public theorem tls13RecordAes256Mod_doitSafe :
    tls13RecordAes256Mod.fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-! ## 2. Shared Memory, BitVec, & Combinator WP Helpers -/

private theorem split_keyIv {key_iv : BitVec 64} {klen : Nat} {keyIvBs : List UInt8}
    (hkivL : keyIvBs.length = klen + 12) (hfit : klen + 12 ≤ 2 ^ 64) :
    Eq (keyIvBs.At key_iv) =
      (Eq ((keyIvBs.take klen).At key_iv) ⋆
        Eq ((keyIvBs.drop klen).At (key_iv + BitVec.ofNat 64 klen))) := by
  have hle : klen ≤ keyIvBs.length := hkivL ▸ Nat.le_add_right klen 12
  conv => lhs; rw [← List.take_append_drop klen keyIvBs]
  rw [eq_append_At key_iv (keyIvBs.take klen) (keyIvBs.drop klen)
    (by rw [List.length_take_of_le hle, List.length_drop, Nat.add_sub_of_le hle, hkivL]
        exact hfit),
    List.length_take_of_le hle]

private theorem bv64_ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem nat_le_u64 {a : Nat} (h : a ≤ 200000) : a ≤ 2 ^ 64 :=
  Nat.le_trans h (by decide)

private theorem nat_lt_u64 {a : Nat} (h : a ≤ 200000) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem seal_nat_bounds {cl pd auxB workB : Nat}
    (hcl : cl ≤ 65535) (hpd : pd ≤ 65535) (henc : cl + 1 + pd + 16 ≤ 65535)
    (haux : auxB ≤ 64) (hwork : workB ≤ 2048) :
    cl < 2 ^ 64 ∧ pd < 2 ^ 64 ∧ cl + 1 < 2 ^ 64 ∧ cl + 1 + pd < 2 ^ 64 ∧
    cl + 1 + pd + 16 < 2 ^ 64 ∧ cl + 1 + pd ≤ AesGcm.gcmMaxPtBytes ∧
    auxB + (cl + 1 + pd) < 2 ^ 64 ∧ (cl + 1 + pd) + auxB < 2 ^ 64 ∧
    (cl + 1 + pd + 16) + workB ≤ 2 ^ 64 ∧ 5 + (cl + 1 + pd + 16) ≤ 2 ^ 64 ∧
    workB + (auxB + (cl + 1 + pd)) ≤ 2 ^ 64 ∧
    cl + 1 ≤ 2 ^ 64 ∧ cl + 1 + pd ≤ 2 ^ 64 := by
  have h1 : cl + 1 ≤ 65536 := Nat.add_le_add_right hcl 1
  have hin : cl + 1 + pd ≤ 65535 := Nat.le_trans (Nat.le_add_right _ 16) henc
  have hau : auxB + (cl + 1 + pd) ≤ 64 + 65535 := Nat.add_le_add haux hin
  exact ⟨nat_lt_u64 (Nat.le_trans hcl (by decide)), nat_lt_u64 (Nat.le_trans hpd (by decide)),
    nat_lt_u64 (Nat.le_trans h1 (by decide)), nat_lt_u64 (Nat.le_trans hin (by decide)),
    nat_lt_u64 (Nat.le_trans henc (by decide)), Nat.le_trans hin (by decide),
    nat_lt_u64 (Nat.le_trans hau (by decide)),
    nat_lt_u64 (Nat.le_trans (Nat.add_le_add hin haux) (by decide)),
    nat_le_u64 (Nat.le_trans (Nat.add_le_add henc hwork) (by decide)),
    nat_le_u64 (Nat.le_trans (Nat.add_le_add_left henc 5) (by decide)),
    nat_le_u64 (Nat.le_trans (Nat.add_le_add hwork hau) (by decide)),
    nat_le_u64 (Nat.le_trans h1 (by decide)), nat_le_u64 (Nat.le_trans hin (by decide))⟩

private theorem open_nat_bounds {rl openWork : Nat}
    (hmin : 21 ≤ rl) (hmax : rl < 65541) (hwork : openWork ≤ 2048) :
    5 ≤ rl ∧ rl - 5 < 2 ^ 64 ∧ 16 ≤ rl - 5 ∧ rl - 5 - 16 = rl - 21 ∧
    rl - 21 < 2 ^ 64 ∧ rl - 21 ≤ 65535 ∧ rl - 21 ≤ AesGcm.gcmMaxPtBytes ∧
    rl - 21 + 16 = rl - 5 ∧ (rl - 21) + openWork ≤ 2 ^ 64 ∧
    16 + (rl - 21) < 2 ^ 64 ∧ 16 + (rl - 21) ≤ 2 ^ 64 ∧
    (rl - 21) + 16 < 2 ^ 64 ∧ 5 + (rl - 5) ≤ 2 ^ 64 ∧
    ¬(rl < 5 + 16 ∨ 5 + 65536 ≤ rl) ∧ ¬(rl - 21 + 16 < 16) ∧
    (rl - 21 + 16) - 16 = rl - 21 := by
  have h5 : 5 ≤ rl := Nat.le_trans (by decide : 5 ≤ 21) hmin
  have hrlLe : rl ≤ 65540 := Nat.le_of_lt_succ hmax
  have hencLe : rl - 5 ≤ 65540 := Nat.le_trans (Nat.sub_le rl 5) hrlLe
  have h16 : 16 ≤ rl - 5 := Nat.le_sub_of_add_le (Nat.add_comm 16 5 ▸ hmin)
  have hsub : rl - 5 - 16 = rl - 21 := Nat.sub_sub rl 5 16
  have hin65 : rl - 21 ≤ 65535 := Nat.le_trans (Nat.sub_le_sub_right hrlLe 21) (by decide)
  have hadd16 : rl - 21 + 16 = rl - 5 := hsub ▸ Nat.sub_add_cancel h16
  have h16in : 16 + (rl - 21) ≤ 16 + 65535 := Nat.add_le_add_left hin65 16
  exact ⟨h5, nat_lt_u64 (Nat.le_trans hencLe (by decide)), h16, hsub,
    nat_lt_u64 (Nat.le_trans hin65 (by decide)), hin65, Nat.le_trans hin65 (by decide), hadd16,
    nat_le_u64 (Nat.le_trans (Nat.add_le_add hin65 hwork) (by decide)),
    nat_lt_u64 (Nat.le_trans h16in (by decide)), nat_le_u64 (Nat.le_trans h16in (by decide)),
    nat_lt_u64 (Nat.le_trans (Nat.add_le_add_right hin65 16) (by decide)),
    nat_le_u64 (Nat.le_trans (Nat.add_le_add_left hencLe 5) (by decide)),
    fun h => h.elim (Nat.not_lt_of_ge hmin) (Nat.not_le_of_gt hmax),
    Nat.not_lt_of_ge (Nat.le_add_left 16 _), Nat.add_sub_cancel _ 16⟩

private theorem split_seal_region (out_ws : BitVec 64) (cl pd kLen workB : Nat)
    (out5 aux inner_pt : BitVec 64)
    (hout5 : out5 = out_ws + 5#64)
    (haux : aux = out5 + BitVec.ofNat 64 (cl + 1 + pd + 16) + BitVec.ofNat 64 workB)
    (hipt : inner_pt = aux + BitVec.ofNat 64 (kLen + 12))
    (henc : cl + 1 + pd + 16 ≤ 65535) (hk : kLen ≤ 64) (hwork : workB ≤ 2048) :
    let innerLen := cl + 1 + pd
    let encLen := innerLen + 16
    region out_ws (5 + encLen + innerLen + (workB + (kLen + 12))) =
      (region out_ws 5 ⋆ region out5 (innerLen + (workB + 16)) ⋆
        region aux kLen ⋆ region (aux + BitVec.ofNat 64 kLen) 12 ⋆
        region inner_pt cl ⋆ region (inner_pt + BitVec.ofNat 64 cl) 1 ⋆
        region (inner_pt + BitVec.ofNat 64 cl + 1#64) pd) := by
  intro innerLen encLen
  have hin : innerLen ≤ 65535 := Nat.le_trans (Nat.le_add_right _ 16) henc
  have h1pd : 1 + pd ≤ innerLen := by
    dsimp only [innerLen]; rw [Nat.add_assoc]; exact Nat.le_add_left _ cl
  have hcl1pd : cl + (1 + pd) = innerLen := (Nat.add_assoc cl 1 pd).symm
  have h12 : 12 + innerLen ≤ 12 + 65535 := Nat.add_le_add_left hin 12
  have hk12 : kLen + (12 + innerLen) ≤ 64 + (12 + 65535) := Nat.add_le_add hk h12
  have hw16 : innerLen + (workB + 16) ≤ 65535 + (2048 + 16) :=
    Nat.add_le_add hin (Nat.add_le_add_right hwork 16)
  have hb1 : (innerLen + (workB + 16)) + (kLen + (12 + (cl + (1 + pd)))) ≤ 2 ^ 64 := by
    rw [hcl1pd]; exact nat_le_u64 (Nat.le_trans (Nat.add_le_add hw16 hk12) (by decide))
  have hb2 : 5 + ((innerLen + (workB + 16)) + (kLen + (12 + (cl + (1 + pd))))) ≤ 2 ^ 64 := by
    rw [hcl1pd]
    exact nat_le_u64 (Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hw16 hk12) 5) (by decide))
  have hb3 : kLen + (12 + (cl + (1 + pd))) ≤ 2 ^ 64 := by
    rw [hcl1pd]; exact nat_le_u64 (Nat.le_trans hk12 (by decide))
  have hb4 : 12 + (cl + (1 + pd)) ≤ 2 ^ 64 := by
    rw [hcl1pd]; exact nat_le_u64 (Nat.le_trans h12 (by decide))
  have hb5 : cl + (1 + pd) ≤ 2 ^ 64 := by
    rw [hcl1pd]; exact nat_le_u64 (Nat.le_trans hin (by decide))
  have hb6 : 1 + pd ≤ 2 ^ 64 := nat_le_u64 (Nat.le_trans (Nat.le_trans h1pd hin) (by decide))
  have hsum : 5 + encLen + innerLen + (workB + (kLen + 12)) =
      5 + ((innerLen + (workB + 16)) + (kLen + (12 + (cl + (1 + pd))))) := by
    rw [hcl1pd]; dsimp only [encLen]
    calc 5 + (innerLen + 16) + innerLen + (workB + (kLen + 12))
        = 5 + ((innerLen + 16 + workB) + (innerLen + (kLen + 12))) := by
          rw [Nat.add_assoc 5, Nat.add_assoc 5, Nat.add_assoc (innerLen + 16),
            ← Nat.add_assoc innerLen workB, Nat.add_comm innerLen workB,
            Nat.add_assoc workB innerLen, ← Nat.add_assoc (innerLen + 16) workB]
      _ = 5 + ((innerLen + (workB + 16)) + (kLen + (12 + innerLen))) := by
          rw [Nat.add_assoc innerLen 16 workB, Nat.add_comm 16 workB,
            Nat.add_comm innerLen (kLen + 12), Nat.add_assoc kLen 12 innerLen]
  have hauxEq : out5 + BitVec.ofNat 64 (innerLen + (workB + 16)) = aux := by
    rw [haux, Nat.add_comm workB 16, ← Nat.add_assoc innerLen 16 workB,
      ← bv_add_ofNat, ← BitVec.add_assoc]
  rw [hsum, region_split hb2, region_split hb1, region_split hb3, region_split hb4,
    region_split hb5, region_split hb6]
  rw [← hout5, hauxEq, HmacHkdf.bv_add_ofNat_add aux kLen 12, ← hipt]
  simp only [sep_assoc]

private theorem split_open_region (out_ws : BitVec 64) (innerLen kLen openWork trailPad : Nat)
    (out_pt aux : BitVec 64)
    (hopt : out_pt = out_ws + 16#64)
    (haux : aux = out_pt + BitVec.ofNat 64 innerLen + BitVec.ofNat 64 openWork)
    (hinner : innerLen ≤ 65535) (hk : kLen ≤ 64) (hwork : openWork ≤ 2048)
    (htr : trailPad ≤ 64) :
    region out_ws (16 + innerLen + (openWork + (8 + kLen + 12 + trailPad))) =
      (region out_ws 16 ⋆ region out_pt (innerLen + openWork) ⋆ region aux 5 ⋆
        region (aux + 5#64) 3 ⋆ region (aux + 8#64) kLen ⋆
        region (aux + BitVec.ofNat 64 (8 + kLen)) 12 ⋆
        region (aux + BitVec.ofNat 64 (8 + kLen + 12)) trailPad) := by
  have h12 : 12 + trailPad ≤ 12 + 64 := Nat.add_le_add_left htr 12
  have hk12 : kLen + (12 + trailPad) ≤ 64 + (12 + 64) := Nat.add_le_add hk h12
  have h3 : 3 + (kLen + (12 + trailPad)) ≤ 3 + (64 + (12 + 64)) := Nat.add_le_add_left hk12 3
  have h5 : 5 + (3 + (kLen + (12 + trailPad))) ≤ 5 + (3 + (64 + (12 + 64))) :=
    Nat.add_le_add_left h3 5
  have hw : innerLen + openWork ≤ 65535 + 2048 := Nat.add_le_add hinner hwork
  have hb2 : (innerLen + openWork) + (5 + (3 + (kLen + (12 + trailPad)))) ≤ 2 ^ 64 :=
    nat_le_u64 (Nat.le_trans (Nat.add_le_add hw h5) (by decide))
  have hb1 : 16 + ((innerLen + openWork) + (5 + (3 + (kLen + (12 + trailPad))))) ≤ 2 ^ 64 :=
    nat_le_u64 (Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hw h5) 16) (by decide))
  have hb3 : 5 + (3 + (kLen + (12 + trailPad))) ≤ 2 ^ 64 :=
    nat_le_u64 (Nat.le_trans h5 (by decide))
  have hb4 : 3 + (kLen + (12 + trailPad)) ≤ 2 ^ 64 := nat_le_u64 (Nat.le_trans h3 (by decide))
  have hb5 : kLen + (12 + trailPad) ≤ 2 ^ 64 := nat_le_u64 (Nat.le_trans hk12 (by decide))
  have hb6 : 12 + trailPad ≤ 2 ^ 64 := nat_le_u64 (Nat.le_trans h12 (by decide))
  have hsum : 16 + innerLen + (openWork + (8 + kLen + 12 + trailPad)) =
      16 + ((innerLen + openWork) + (5 + (3 + (kLen + (12 + trailPad))))) := by
    rw [Nat.add_assoc 16, ← Nat.add_assoc innerLen openWork,
      Nat.add_assoc (8 + kLen) 12 trailPad, Nat.add_assoc 8 kLen (12 + trailPad),
      show (8 : Nat) = 5 + 3 from rfl, Nat.add_assoc 5 3]
  have hauxEq : out_pt + BitVec.ofNat 64 (innerLen + openWork) = aux := by
    rw [haux, ← bv_add_ofNat, ← BitVec.add_assoc]
  rw [hsum, region_split hb1, region_split hb2, region_split hb3, region_split hb4,
    region_split hb5, region_split hb6]
  rw [← hopt, hauxEq, HmacHkdf.bv_add_ofNat_add aux 5 3, show (5 + 3 : Nat) = 8 from rfl,
    HmacHkdf.bv_add_ofNat_add aux 8 kLen, HmacHkdf.bv_add_ofNat_add aux (8 + kLen) 12]
  simp only [sep_assoc]

private theorem wp_jnz_t {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Bool} {t e : Expr Val Cont rs} (hc : c = true) (ht : wp Γ Q X t m) :
    wp Γ Q X (.jnz (.var c) t e) m :=
  ⟨fun _ => ht, fun h => Bool.noConfusion (hc.symm.trans h)⟩

private theorem wp_jnz_f {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Bool} {t e : Expr Val Cont rs} (hc : c = false) (he : wp Γ Q X e m) :
    wp Γ Q X (.jnz (.var c) t e) m :=
  ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩

private theorem wp_seal_guards {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (content_len ctype_and_pad : BitVec 64)
    (k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64])
    (hValid : tls13SealValid content_len ctype_and_pad →
      let innerLen := content_len.toNat + 1 + ctype_and_pad.toNat / 256
      wp Γ Q X (k (ctype_and_pad &&& 255, ()) (ctype_and_pad >>> (8 : Nat), ())
        (BitVec.ofNat 64 innerLen, ()) (BitVec.ofNat 64 (innerLen + 16), ())) m)
    (hInvalid : ¬ tls13SealValid content_len ctype_and_pad → Q (0#64, ()) m) :
    wp Γ Q X
      (.let_ (.mk (.and i64) (.var ctype_and_pad, .imm 255, ())) fun r0 =>
       .let_ (.mk (.lshr i64) (.var ctype_and_pad, .imm 8, ())) fun r1 =>
       .let_ (.mk (.cmp .ne i64 .bool rfl) (.var r0.1, .imm 0, ())) fun r2 =>
       .jnz (.var r2.1)
         (.let_ (.mk (.cmp .ule i64 .bool rfl) (.var content_len, .imm 65535, ())) fun r3 =>
          .jnz (.var r3.1)
            (.let_ (.mk (.cmp .ule i64 .bool rfl) (.var r1.1, .imm 65535, ())) fun r4 =>
             .jnz (.var r4.1)
               (.let_ (.mk (.add i64) (.var content_len, .imm 1, ())) fun r5 =>
                .let_ (.mk (.add i64) (.var r5.1, .var r1.1, ())) fun r6 =>
                .let_ (.mk (.add i64) (.var r6.1, .imm 16, ())) fun r7 =>
                .let_ (.mk (.cmp .ule i64 .bool rfl) (.var r7.1, .imm 65535, ())) fun r8 =>
                .jnz (.var r8.1) (k r0 r1 r6 r7) (.ret (.imm 0, ())))
               (.ret (.imm 0, ())))
            (.ret (.imm 0, ())))
         (.ret (.imm 0, ()))) m := by
  have hctNat : (ctype_and_pad &&& (255 : BitVec 64)).toNat = ctype_and_pad.toNat % 256 :=
    bv_toNat_and_two_pow_sub_one (k := 8) ctype_and_pad
  have hpadNat : (ctype_and_pad >>> (8 : Nat)).toNat = ctype_and_pad.toNat / 256 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hsh8 : ctype_and_pad >>> ((8 : BitVec 64).toNat % 64) = ctype_and_pad >>> (8 : Nat) := rfl
  iterate 3 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_and, OpCode.wp_lshr, OpCode.wp,
    CmpOp.evalBits, vals, Arg.val, lift2, liftCmp])
  rw [hsh8]
  by_cases hct : ctype_and_pad.toNat % 256 ≠ 0
  · have hnz : decide ((ctype_and_pad &&& (255 : BitVec 64)) ≠ 0) = true :=
      decide_eq_true fun hz => hct (by rw [← hctNat, hz]; rfl)
    refine wp_jnz_t hnz ?_
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
    by_cases hcl : content_len.toNat ≤ 65535
    · have hclB : decide (content_len.toNat ≤ 65535) = true := decide_eq_true hcl
      refine wp_jnz_t (by simpa [BitVec.ule] using hclB) ?_
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
      by_cases hpd : ctype_and_pad.toNat / 256 ≤ 65535
      · have hpdB : decide ((ctype_and_pad >>> (8 : Nat)).toNat ≤ 65535) = true :=
          decide_eq_true (hpadNat.symm ▸ hpd)
        refine wp_jnz_t (by simpa [BitVec.ule] using hpdB) ?_
        iterate 4 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, OpCode.wp,
          CmpOp.evalBits, vals, Arg.val, lift2, liftCmp])
        let innerLen := content_len.toNat + 1 + ctype_and_pad.toNat / 256
        have hcl1Le : content_len.toNat + 1 ≤ 65536 := Nat.add_le_add_right hcl 1
        have hinnerLe : innerLen ≤ 65536 + 65535 := Nat.add_le_add hcl1Le hpd
        have hinnerBv : content_len + 1 + (ctype_and_pad >>> (8 : Nat)) =
            BitVec.ofNat 64 innerLen := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_add, hpadNat, BitVec.toNat_ofNat]
          change ((content_len.toNat + 1) % 2 ^ 64 + ctype_and_pad.toNat / 256) % 2 ^ 64 =
            innerLen % 2 ^ 64
          rw [Nat.mod_eq_of_lt (nat_lt_u64 (Nat.le_trans hcl1Le (by decide))),
            Nat.mod_eq_of_lt (nat_lt_u64 (Nat.le_trans hinnerLe (by decide)))]
        have hencLt : innerLen + 16 < 2 ^ 64 :=
          nat_lt_u64 (Nat.le_trans (Nat.add_le_add_right hinnerLe 16) (by decide))
        have hencBv : BitVec.ofNat 64 innerLen + 16 = BitVec.ofNat 64 (innerLen + 16) :=
          HmacHkdf.add_u64_nat innerLen 16 hencLt rfl
        rw [hinnerBv, hencBv]
        by_cases henc : innerLen + 16 ≤ 65535
        · have hencB : decide ((BitVec.ofNat 64 (innerLen + 16)).toNat ≤ 65535) = true :=
            decide_eq_true (by rw [bv64_ofNat_toNat_lt hencLt]; exact henc)
          exact wp_jnz_t (by simpa [BitVec.ule] using hencB) (hValid ⟨hct, hcl, hpd, henc⟩)
        · have hencB : decide ((BitVec.ofNat 64 (innerLen + 16)).toNat ≤ 65535) = false :=
            decide_eq_false (by rw [bv64_ofNat_toNat_lt hencLt]; exact henc)
          refine wp_jnz_f (by simpa [BitVec.ule] using hencB) ?_
          rw [wp_ret]; exact hInvalid fun hv => henc hv.2.2.2
      · have hpdB : decide ((ctype_and_pad >>> (8 : Nat)).toNat ≤ 65535) = false :=
          decide_eq_false (hpadNat.symm ▸ hpd)
        refine wp_jnz_f (by simpa [BitVec.ule] using hpdB) ?_
        rw [wp_ret]; exact hInvalid fun hv => hpd hv.2.2.1
    · have hclB : decide (content_len.toNat ≤ 65535) = false := decide_eq_false hcl
      refine wp_jnz_f (by simpa [BitVec.ule] using hclB) ?_
      rw [wp_ret]; exact hInvalid fun hv => hcl hv.2.1
  · have hnz : decide ((ctype_and_pad &&& (255 : BitVec 64)) ≠ 0) = false :=
      decide_eq_false fun hne => hct fun hz =>
        hne (BitVec.eq_of_toNat_eq (by rw [hctNat, hz]; rfl))
    refine wp_jnz_f hnz ?_
    rw [wp_ret]; exact hInvalid fun hv => hct hv.1

private theorem wp_open_guards {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (out_ws rec_len openWork64 : BitVec 64)
    (k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64])
    (hValid : 21 ≤ rec_len.toNat → rec_len.toNat < 65541 →
      let encLen := rec_len.toNat - 5
      let innerLen := rec_len.toNat - 21
      wp Γ Q X (k (BitVec.ofNat 64 encLen, ()) (BitVec.ofNat 64 innerLen, ())
        (out_ws + 16#64, ()) (out_ws + 16#64 + BitVec.ofNat 64 innerLen + openWork64, ())) m)
    (hInvalid : ¬(21 ≤ rec_len.toNat ∧ rec_len.toNat < 65541) → Q (0#64, ()) m) :
    wp Γ Q X
      (.let_ (.mk (.cmp .uge i64 .bool rfl) (.var rec_len, .imm 21, ())) fun r0 =>
       .jnz (.var r0.1)
         (.let_ (.mk (.cmp .ult i64 .bool rfl) (.var rec_len, .imm 65541, ())) fun r1 =>
          .jnz (.var r1.1)
            (.let_ (.mk (.sub i64) (.var rec_len, .imm 5, ())) fun r2 =>
             .let_ (.mk (.sub i64) (.var r2.1, .imm 16, ())) fun r3 =>
             .let_ (.mk (.add i64) (.var out_ws, .imm 16, ())) fun r4 =>
             .let_ (.mk (.add i64) (.var r4.1, .var r3.1, ())) fun r5 =>
             .let_ (.mk (.add i64) (.var r5.1, .imm openWork64, ())) fun r6 =>
             k r2 r3 r4 r6)
            (.ret (.imm 0, ())))
         (.ret (.imm 0, ()))) m := by
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
  by_cases hmin : 21 ≤ rec_len.toNat
  · refine wp_jnz_t (by simpa [BitVec.ule] using decide_eq_true hmin) ?_
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
    by_cases hmax : rec_len.toNat < 65541
    · refine wp_jnz_t (by simpa [BitVec.ult] using decide_eq_true hmax) ?_
      iterate 5 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_sub, OpCode.wp_add, vals, Arg.val,
        lift2])
      have h5 : 5 ≤ rec_len.toNat := Nat.le_trans (by decide : 5 ≤ 21) hmin
      have hencLt : rec_len.toNat - 5 < 2 ^ 64 :=
        nat_lt_u64 (Nat.le_trans (Nat.le_trans (Nat.sub_le _ 5)
          (Nat.le_of_lt_succ hmax)) (by decide))
      have h16 : 16 ≤ rec_len.toNat - 5 := Nat.le_sub_of_add_le (Nat.add_comm 16 5 ▸ hmin)
      have henc : rec_len - (5 : BitVec 64) = BitVec.ofNat 64 (rec_len.toNat - 5) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le
          (BitVec.le_def.mpr (show (5 : BitVec 64).toNat ≤ rec_len.toNat from h5))]
        exact (bv64_ofNat_toNat_lt hencLt).symm
      have hinner : BitVec.ofNat 64 (rec_len.toNat - 5) - (16 : BitVec 64) =
          BitVec.ofNat 64 (rec_len.toNat - 21) := by
        rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
          HmacHkdf.bv64_sub_nat (rec_len.toNat - 5) 16 h16 hencLt, Nat.sub_sub]
      rw [henc, hinner]; exact hValid hmin hmax
    · refine wp_jnz_f (by simpa [BitVec.ult] using decide_eq_false hmax) ?_
      rw [wp_ret]; exact hInvalid fun hv => hmax hv.2
  · refine wp_jnz_f (by simpa [BitVec.ule] using decide_eq_false hmin) ?_
    rw [wp_ret]; exact hInvalid fun hv => hmin hv.1

private theorem wp_store_ctype_byte {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {inner_pt content_len ctype_and_pad : BitVec 64} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hm : (region (inner_pt + content_len) 1 ⋆ R) m)
    (hk : ∀ m',
      (Eq ([UInt8.ofNat (ctype_and_pad.toNat % 256)].At (inner_pt + content_len)) ⋆ R) m' →
      wp Γ Q X (k (inner_pt + content_len + 1#64, ())) m') :
    wp Γ Q X
      (.let_ (.mk (.add i64) (.var inner_pt, .var content_len, ())) fun r0 =>
       .let_ (.mk (.trunc 64 8) (.var (ctype_and_pad &&& 255), ())) fun r1 =>
       .store (.var r1.1) (.var r0.1)
         (.let_ (.mk (.add i64) (.var r0.1, .imm 1, ())) fun r2 => k r2)) m := by
  iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, OpCode.wp_trunc, vals, Arg.val,
    lift1, lift2])
  obtain ⟨bs0, hbs0L, hm0⟩ := region_sep_elim hm
  rcases bs0 with _ | ⟨b0, _ | _⟩ <;> try (simp at hbs0L)
  have hcell : (cell (t := i8) (inner_pt + content_len) b0.toBitVec ⋆ R) m := by
    have heq : cell (t := i8) (inner_pt + content_len) b0.toBitVec =
        Eq ([b0].At (inner_pt + content_len)) := by
      change Eq ((Int.toBytes 1 b0.toBitVec.toInt).At (inner_pt + content_len)) = _
      rw [int_toBytes1_bv8, UInt8.ofBitVec_toBitVec]
    rwa [heq]
  refine wp_store_cell (t := i8) (by decide) hcell fun m1 hm1 => ?_
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
  have hctNat : (ctype_and_pad &&& (255 : BitVec 64)).toNat = ctype_and_pad.toNat % 256 :=
    bv_toNat_and_two_pow_sub_one (k := 8) ctype_and_pad
  have hct8 : UInt8.ofBitVec ((ctype_and_pad &&& (255 : BitVec 64)).setWidth 8) =
      UInt8.ofNat (ctype_and_pad.toNat % 256) := by
    apply UInt8.toBitVec_inj.mp
    change (ctype_and_pad &&& (255 : BitVec 64)).setWidth 8 =
      (UInt8.ofNat (ctype_and_pad.toNat % 256)).toBitVec
    rw [bv64_setWidth8_eq, hctNat, Nat.mod_mod]
  refine hk m1 ?_
  change (Eq ((Int.toBytes 1 ((ctype_and_pad &&& (255 : BitVec 64)).setWidth 8).toInt).At
    (inner_pt + content_len)) ⋆ R) m1 at hm1
  rwa [int_toBytes1_bv8, hct8] at hm1

private theorem eq_inner_bytes {inner_pt content_len : BitVec 64} {contentBs : List UInt8}
    {ctype8 : UInt8} {pad : Nat}
    (hclBv : content_len = BitVec.ofNat 64 contentBs.length)
    (hb1 : contentBs.length + 1 ≤ 2 ^ 64) (hb2 : contentBs.length + 1 + pad ≤ 2 ^ 64) :
    (Eq (contentBs.At inner_pt) ⋆ Eq ([ctype8].At (inner_pt + content_len)) ⋆
      Eq ((List.replicate pad 0).At (inner_pt + content_len + 1#64))) =
    Eq ((tls13PackInnerPlaintext contentBs ctype8 pad).At inner_pt) := by
  dsimp only [tls13PackInnerPlaintext]
  rw [hclBv, eq_append_At inner_pt (contentBs ++ [ctype8]) (List.replicate pad 0)
    (by rw [List.length_append, List.length_singleton, List.length_replicate]; exact hb2),
    eq_append_At inner_pt contentBs [ctype8] (by rw [List.length_singleton]; exact hb1),
    List.length_append, List.length_singleton, ← HmacHkdf.bv_add_ofNat_add]
private theorem copyAeadKeyK_false_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst src : BitVec 64} {keyBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hkey : keyBs.length = 16)
    (hm : (region dst 16 ⋆ Eq (keyBs.At src) ⋆ R) m)
    (hk : ∀ m', (Eq (keyBs.At dst) ⋆ Eq (keyBs.At src) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (copyAeadKeyK false dst src k) m := by
  obtain ⟨kws, hkL, hkBytes, hEqS⟩ := HmacHkdf.bs_to_array64 (p := src) (k := 2) (by decide) hkey
  rcases kws with _ | ⟨k0, _ | ⟨k1, _ | _⟩⟩ <;> simp at hkL; rw [hEqS] at hm
  have hmD := sep_mono (fun _ hf => region_to_array64 2 (by decide) hf)
    (by fperm hm : (region dst 16 ⋆ (array64 src [k0, k1] ⋆ R)) m)
  rw [sep_ex_l] at hmD; obtain ⟨dws, hmD⟩ := hmD; rw [sep_pure_l] at hmD; obtain ⟨hdL, hm0⟩ := hmD
  rcases dws with _ | ⟨d0, _ | ⟨d1, _ | _⟩⟩ <;> simp at hdL
  have hmS : (array64 src [k0, k1] ⋆ (array64 dst [d0, d1] ⋆ R)) m := by fperm hm0
  unfold copyAeadKeyK; simp only [Bool.false_eq_true, ↓reduceIte]
  refine wp_load_array64 (base := src) (xs := [k0, k1]) (i := 0)
    (by simp [Arg.val]) (by simp) hmS ?_
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
  refine wp_load_array64 (base := src) (xs := [k0, k1]) (i := 1) rfl (by simp) hmS ?_
  refine wp_store_array64 (i := 0) (by simp [Arg.val]) (by simp) hm0 fun m1 hm1 => ?_
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
  refine wp_store_array64 (i := 1) rfl (by simp) hm1 fun m2 hm2 => ?_
  refine hk m2 ?_
  dsimp only [Arg.val, List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hm2
  rw [hEqS, ← hkBytes, ← HmacHkdf.array64_eq_bytesOf_At dst [k0, k1] (by simp)]
  fperm hm2
private theorem stepGcmMemzero_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hZero : ∀ xs m Q X, AesGcm.gcmMemzeroSpec xs m Q X →
      Γ "gcm_memzero" [i64, i64] [] xs m Q X)
    {buf : BitVec 64} {lenArg : Arg Val i64} {bs : List UInt8} {n : Nat} {R : Mem 64 → Prop}
    {k : Tup Val [] → Expr Val Cont rs}
    (hfit : bs.length < 2 ^ 64) (hbl : bs.length = n) (hn : lenArg.val = BitVec.ofNat 64 n)
    (hm : (Eq (bs.At buf) ⋆ R) m)
    (hk : ∀ m', (Eq ((List.replicate n 0).At buf) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "gcm_memzero" (as := [i64, i64]) (bs := []) (.var buf, lenArg, ()) k) m :=
  stepBytesMemzero_wp "gcm_memzero" (fun _ _ bs R _ _ _ h1 h2 hm hk => ⟨bs, R, h1, h2, hm, hk⟩)
    hZero hfit hbl hn hm hk
private theorem gcmOpen_out_length (is256 : Bool) (key iv aad ct tag : List UInt8) :
    let opened := if is256 then AesGcm.aes256GcmOpen key iv aad ct tag
      else AesGcm.aes128GcmOpen key iv aad ct tag
    (opened.getD (List.replicate ct.length 0)).length = ct.length := by
  cases is256
  · dsimp only [AesGcm.aes128GcmOpen]
    by_cases h : (tag == AesGcm.gcmTagWithRks (AesBitsliced.expandKey128
        (AesBitsliced.AesBlock.ofBytes key)) iv aad ct) = true
    · rw [ite_eq_left h]; exact AesGcm.gctrWithRks_length _ _ _ _
    · rw [ite_eq_right h]; exact List.length_replicate
  · dsimp only [AesGcm.aes256GcmOpen]
    by_cases h : (tag == AesGcm.gcmTagWithRks (AesBitsliced.expandKey256
        ⟨AesBitsliced.AesBlock.ofBytes (key.take 16),
         AesBitsliced.AesBlock.ofBytes (key.drop 16)⟩) iv aad ct) = true
    · rw [ite_eq_left h]; exact AesGcm.gctrWithRks_length _ _ _ _
    · rw [ite_eq_right h]; exact List.length_replicate

/-! ## 3. Full `tls13RecordAesMod` (`AES-128-GCM`) WP & `ModuleOk` (`<= std3`) -/

/-- Functional contract for `tls13_record_seal_aes128`. -/
@[expose] public def tls13RecordSealAes128Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let out_ws := args.1; let key_iv := args.2.1; let seq_num := args.2.2.1
    let content := args.2.2.2.1; let content_len := args.2.2.2.2.1
    let ctype_and_pad := args.2.2.2.2.2.1
    if tls13SealValid content_len ctype_and_pad then
      let ctype8 : UInt8 := UInt8.ofNat (ctype_and_pad.toNat % 256)
      let pad : Nat := ctype_and_pad.toNat / 256
      let innerLen : Nat := content_len.toNat + 1 + pad; let encLen : Nat := innerLen + 16
      ∃ (keyIvBs contentBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 28 ∧ content_len.toNat = contentBs.length ∧
        (region out_ws (5 + encLen + innerLen + tls13RecordAesSealWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m ∧
        let keys : Tls13TrafficKeys := ⟨keyIvBs.take 16, keyIvBs.drop 16⟩
        let recBs := tls13RecordSeal .aes128GcmSha256 keys
          (UInt64.ofBitVec seq_num) contentBs ctype8 pad
        ∀ m', (Eq (recBs.At out_ws) ⋆
          Eq ((List.replicate (innerLen + tls13RecordAesSealWorkBytes) 0).At
            (out_ws + BitVec.ofNat 64 (5 + encLen))) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

private theorem tls13RecordSealAes128_wp (Γ : Env)
    (hAad : ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Γ "tls13_build_record_aad" [i64, i64] [] xs m Q X)
    (hNonce : ∀ xs m Q X, tls13MakeNonceSpec xs m Q X →
      Γ "tls13_make_nonce" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, AesGcm.gcmMemzeroSpec xs m Q X →
      Γ "gcm_memzero" [i64, i64] [] xs m Q X)
    (hSeal : ∀ xs m Q X, AesGcm.aes128GcmSealSpec xs m Q X →
      Γ "aes128_gcm_seal" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, tls13RecordSealAes128Spec xs m Q X →
      Func.wp Γ tls13RecordSealAes128Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (content : BitVec 64), (content_len : BitVec 64), (ctype_and_pad : BitVec 64), ⟨⟩⟩
    m Q X hspec
  dsimp only [Func.wp, tls13RecordSealAes128Fn, tls13RecordSealBody, callRecordMemzeroK,
    callRecordAeadSealK, tls13RecordSealAes128Spec] at hspec ⊢
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine wp_seal_guards content_len ctype_and_pad _ (fun hv => ?_) (fun hnv => ?_)
  · rw [ite_eq_left hv] at hspec
    rcases hv with ⟨_, hcl, hpd, henc⟩
    rcases hspec with ⟨keyIvBs, contentBs, R, hkivL, hclen, hm, hQ⟩
    have hb := seal_nat_bounds hcl hpd henc (auxB := 28) (workB := 928) (by decide) (by decide)
    rcases hb with ⟨hclLt, hpdLt, _, hinnerLt, hencLt, hinnerMax, hauxInnerLt, hinnerAuxLt,
      hencWorkLe, h5EncLe, hworkAuxLe, hcl1Le, hinnerLe⟩
    let ctype8 : UInt8 := UInt8.ofNat (ctype_and_pad.toNat % 256)
    let pad := ctype_and_pad.toNat / 256
    let innerLen := content_len.toNat + 1 + pad; let encLen := innerLen + 16
    obtain ⟨out5, aux, inner_pt, hout5, hauxDef, hiptDef⟩ :
        ∃ a b c, a = out_ws + 5#64 ∧ b = a + BitVec.ofNat 64 encLen + 928#64 ∧
          c = b + 28#64 := ⟨_, _, _, rfl, rfl, rfl⟩
    have hclBv : content_len = BitVec.ofNat 64 content_len.toNat :=
      BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_lt hclLt).symm
    have hKeySplit := split_keyIv (key_iv := key_iv) (klen := 16) hkivL (by decide)
    have hReg := split_seal_region out_ws content_len.toNat pad 16 928 out5 aux inner_pt
      hout5 hauxDef hiptDef henc (by decide) (by decide)
    dsimp only at hReg ⊢
    change (region out_ws (5 + encLen + innerLen + (928 + (16 + 12))) ⋆
      Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m at hm
    rw [hReg, hKeySplit, ← hclBv] at hm
    let aad := tls13RecordAad encLen
    refine stepAad_wp hAad (n := encLen) (by dsimp only [Arg.val]; exact bv64_ofNat_toNat_lt hencLt)
      (by fperm hm) fun m1 hm1 => ?_
    iterate 3 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
    rw [show out_ws + (5 : BitVec 64) = out5 from hout5.symm,
      show out5 + BitVec.ofNat 64 encLen + 928#64 = aux from hauxDef.symm]
    have hk16L : (keyIvBs.take 16).length = 16 :=
      List.length_take_of_le (hkivL ▸ (by decide : 16 ≤ 28))
    refine copyAeadKeyK_false_wp (keyBs := keyIvBs.take 16) hk16L
      (by fperm hm1) fun m2 hm2 => ?_
    iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
    let nonce := tls13RecordNonce (keyIvBs.drop 16) (UInt64.ofBitVec seq_num)
    have hdropL : (keyIvBs.drop 16).length = 12 := by rw [List.length_drop, hkivL]
    have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ hdropL
    refine stepNonce_wp hNonce (ivBs := keyIvBs.drop 16) hdropL
      (by fperm hm2) fun m3 hm3 => ?_
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
    rw [show aux + 28#64 = inner_pt from hiptDef.symm]
    refine copyBytesInlineK_wp (sbs := contentBs) (hclen ▸ Nat.le_refl _)
      (hclen ▸ Nat.le_of_lt hclLt) (by fperm hm3) fun m4 hm4 => ?_
    rw [List.take_of_length_le (hclen ▸ Nat.le_refl _)] at hm4
    refine wp_store_ctype_byte (by fperm hm4) fun m5 hm5 => ?_
    obtain ⟨oldPad, holdPadL, hm5P⟩ := region_sep_elim (by fperm hm5 :
      (region (inner_pt + content_len + 1#64) pad ⋆ _) m5)
    have hpadNat : (ctype_and_pad >>> (8 : Nat)).toNat = pad := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    refine stepGcmMemzero_wp hZero (n := pad) (holdPadL ▸ hpdLt) holdPadL
      (BitVec.eq_of_toNat_eq (by
        dsimp only [Arg.val]; rw [hpadNat, bv64_ofNat_toNat_lt hpdLt]))
      hm5P fun m6 hm6 => ?_
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp_copy, vals, Arg.val]
    let knBs := keyIvBs.take 16 ++ nonce
    let inner := tls13PackInnerPlaintext contentBs ctype8 pad
    have hknL : knBs.length = 28 := by rw [List.length_append, hk16L, hnonceL]
    have hinnerL : inner.length = innerLen := by
      rw [tls13PackInnerPlaintext_length, ← hclen]
    have hEqKn : (Eq ((keyIvBs.take 16).At aux) ⋆ Eq (nonce.At (aux + 16#64))) =
        Eq (knBs.At aux) := eq_append_off hk16L (by rw [hk16L, hnonceL]; decide)
    have hEqInner := eq_inner_bytes (inner_pt := inner_pt) (ctype8 := ctype8) (pad := pad)
      (hclen ▸ hclBv) (hclen ▸ hcl1Le) (hclen ▸ hinnerLe)
    have hm6S : (region out5 (innerLen + 944) ⋆ (Eq (knBs.At aux) ⋆ Eq (inner.At inner_pt) ⋆
        Eq (aad.At out_ws) ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R)) m6 := by
      rw [← hEqKn, ← hEqInner, hKeySplit]; fperm [bytes] hm6
    obtain ⟨ws0, hws0L, hm6W⟩ := region_sep_elim hm6S
    let ctTag := AesGcm.aes128GcmSealBytes (keyIvBs.take 16) nonce aad inner
    have hknTk : knBs.take 16 = keyIvBs.take 16 := by simp [knBs, hk16L]
    have hknDp : knBs.drop 16 = nonce := by simp [knBs, hk16L]
    let Rs := Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R
    refine HmacHkdf.stepCall (fun (ok, ()) m7 => ok = 1#64 ∧
        (Eq ((ctTag ++ List.replicate AesGcm.aes128GcmWorkBytes 0).At out5) ⋆
          Eq (knBs.At aux) ⋆ Eq (aad.At out_ws) ⋆ Eq (inner.At inner_pt) ⋆ Rs) m7)
      (hSeal _ m6 _ X (Or.inr ⟨ws0, knBs, aad, inner, Rs,
        by rw [hws0L, hinnerL]; rfl, hknL, by rw [tls13RecordAad_length]; decide,
        hinnerL ▸ hinnerMax, by dsimp only [Arg.val]; rw [tls13RecordAad_length]; rfl,
        by dsimp only [Arg.val]; rw [hinnerL],
        by dsimp only [Arg.val]; fperm [Rs] hm6W,
        fun _ h => ⟨rfl, by rwa [hknTk, hknDp] at h⟩⟩))
      fun ⟨ok, ⟨⟩⟩ m7 ⟨hok1, hm7⟩ => ?_
    subst hok1
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
    refine stepGcmMemzero_wp hZero (bs := knBs ++ inner) (n := 28 + innerLen)
      (by rw [List.length_append, hknL, hinnerL]; exact hauxInnerLt)
      (by rw [List.length_append, hknL, hinnerL])
      (by dsimp only [Arg.val]; rw [Nat.add_comm 28 innerLen]
          exact HmacHkdf.add_u64_nat innerLen 28#64 hinnerAuxLt rfl)
      (by rw [← eq_append_off hknL (by rw [hknL, hinnerL]; exact Nat.le_of_lt hauxInnerLt),
            ← hiptDef]
          fperm [Rs] hm7)
      fun m8 hm8 => ?_
    have hctTagL : ctTag.length = encLen := by
      have h := AesGcm.aes128GcmSeal_lengths (keyIvBs.take 16) nonce aad inner
      dsimp only [ctTag, AesGcm.aes128GcmSealBytes]
      rw [List.length_append, h.1, h.2, hinnerL]
    rw [eq_append_At out5 ctTag (List.replicate AesGcm.aes128GcmWorkBytes 0)
      (by rw [hctTagL, List.length_replicate]; exact hencWorkLe), hctTagL] at hm8
    rw [wp_ret]; refine hQ m8 ?_
    rw [show tls13RecordSeal .aes128GcmSha256 ⟨keyIvBs.take 16, keyIvBs.drop 16⟩
          (UInt64.ofBitVec seq_num) contentBs ctype8 pad = aad ++ ctTag by
        dsimp only [tls13RecordSeal, tls13AeadSeal, aad, ctTag,
          AesGcm.aes128GcmSealBytes, encLen, inner, nonce]; rw [hinnerL],
      ← eq_append_off (tls13RecordAad_length encLen)
        (by rw [tls13RecordAad_length, hctTagL]; exact h5EncLe), ← hout5,
      show Eq ((List.replicate (innerLen + tls13RecordAesSealWorkBytes) 0).At
          (out_ws + BitVec.ofNat 64 (5 + encLen))) =
          (Eq ((List.replicate AesGcm.aes128GcmWorkBytes 0).At
              (out5 + BitVec.ofNat 64 encLen)) ⋆
            Eq ((List.replicate (28 + innerLen) 0).At aux)) by
        rw [show innerLen + tls13RecordAesSealWorkBytes =
            AesGcm.aes128GcmWorkBytes + (28 + innerLen) from
              (Nat.add_comm innerLen (928 + 28)).trans (Nat.add_assoc 928 28 innerLen),
          HmacHkdf.rep_add_u8 AesGcm.aes128GcmWorkBytes (28 + innerLen) 0,
          eq_append_At (out_ws + BitVec.ofNat 64 (5 + encLen)) _ _
            (by rw [List.length_replicate, List.length_replicate]; exact hworkAuxLe),
          List.length_replicate, hauxDef,
          show out_ws + BitVec.ofNat 64 (5 + encLen) = out5 + BitVec.ofNat 64 encLen by
            rw [hout5]; exact (HmacHkdf.bv_add_ofNat_add out_ws 5 encLen).symm,
          show BitVec.ofNat 64 AesGcm.aes128GcmWorkBytes = 928#64 from rfl]]
    fperm [aad] hm8
  · rw [ite_eq_right hnv] at hspec; exact hspec

/-- Functional contract for `tls13_record_open_aes128`. -/
@[expose] public def tls13RecordOpenAes128Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let out_ws := args.1; let key_iv := args.2.1; let seq_num := args.2.2.1
    let recP := args.2.2.2.1; let rec_len := args.2.2.2.2.1
    if 21 ≤ rec_len.toNat ∧ rec_len.toNat < 65541 then
      let innerLen := rec_len.toNat - 21
      ∃ (keyIvBs recBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 28 ∧ rec_len.toNat = recBs.length ∧
        (region out_ws (16 + innerLen + tls13RecordAesOpenWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At recP) ⋆ R) m ∧
        let keys : Tls13TrafficKeys := ⟨keyIvBs.take 16, keyIvBs.drop 16⟩
        Option.casesOn (tls13RecordOpen .aes128GcmSha256 keys (UInt64.ofBitVec seq_num) recBs)
          (if recBs.take 5 = tls13RecordAad (recBs.length - 5) then
            ∀ m', (Eq ((List.replicate (16 + innerLen) 0).At out_ws) ⋆
              Eq ((List.replicate tls13RecordAesOpenWorkBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At recP) ⋆ R) m' → Q (0#64, ()) m'
          else
            ∀ m', (region out_ws (16 + innerLen + tls13RecordAesOpenWorkBytes) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At recP) ⋆ R) m' → Q (0#64, ()) m')
          (fun p =>
            ∀ m',
              let outBs := tls13UnpadMetaBytes p.1.length p.2 ++
                tls13PackInnerPlaintext p.1 p.2 (innerLen - 1 - p.1.length)
              (Eq (outBs.At out_ws) ⋆
                Eq ((List.replicate tls13RecordAesOpenWorkBytes 0).At
                  (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
                Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At recP) ⋆ R) m' → Q (1#64, ()) m')
    else Q (0#64, ()) m

private theorem tls13RecordOpenAes128_wp (Γ : Env)
    (hAad : ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Γ "tls13_build_record_aad" [i64, i64] [] xs m Q X)
    (hNonce : ∀ xs m Q X, tls13MakeNonceSpec xs m Q X →
      Γ "tls13_make_nonce" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, AesGcm.gcmMemzeroSpec xs m Q X →
      Γ "gcm_memzero" [i64, i64] [] xs m Q X)
    (hUnpad : ∀ xs m Q X, tls13UnpadInnerCtSpec xs m Q X →
      Γ "tls13_unpad_inner_ct" [i64, i64, i64] [i64] xs m Q X)
    (hOpen : ∀ xs m Q X, AesGcm.aes128GcmOpenSpec xs m Q X →
      Γ "aes128_gcm_open" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hMask : ∀ xs m Q X, AesGcm.gcmCtMaskBytesSpec xs m Q X →
      Γ "gcm_ct_mask_bytes" [i64, i64, .bool] [] xs m Q X) :
    ∀ xs m Q X, tls13RecordOpenAes128Spec xs m Q X →
      Func.wp Γ tls13RecordOpenAes128Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (rec : BitVec 64), (rec_len : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, tls13RecordOpenAes128Fn, tls13RecordOpenBody, callRecordAeadOpenK,
    callRecordCtMaskK, callRecordMemzeroK, tls13RecordOpenAes128Spec] at hspec ⊢
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine wp_open_guards out_ws rec_len 944#64 _ (fun hmin hmax => ?_) (fun hnv => ?_)
  · rw [ite_eq_left ⟨hmin, hmax⟩] at hspec
    rcases hspec with ⟨keyIvBs, recBs, R, hkivL, hrecL, hm, hQ⟩
    have hb := open_nat_bounds hmin hmax (openWork := 944) (by decide)
    rcases hb with ⟨h5Le, hencLt, _, _, hinnerLt, hinner65, hinnerMax, hinner16Eq, hinnerWorkLe,
      h16InnerLt, h16InnerLe, hinner16Lt, h5EncLe, hopenBnd, hNotLt16, hDropSub16⟩
    let encLen := rec_len.toNat - 5; let innerLen := rec_len.toNat - 21
    obtain ⟨out_pt, aux, hoptDef, hauxDef⟩ :
        ∃ a b, a = out_ws + 16#64 ∧ b = a + BitVec.ofNat 64 innerLen + 944#64 :=
      ⟨_, _, rfl, rfl⟩
    have hspOut : region out_ws (16 + innerLen + tls13RecordAesOpenWorkBytes) =
        (region out_ws 16 ⋆ region out_pt (innerLen + 944) ⋆ region aux 5 ⋆
          region (aux + 5#64) 3 ⋆ region (aux + 8#64) 16 ⋆ region (aux + 24#64) 12) := by
      have h := split_open_region out_ws innerLen 16 944 0 out_pt aux hoptDef hauxDef
        hinner65 (by decide) (by decide) (by decide)
      exact h.trans (by rw [region_zero, sep_emp])
    dsimp only
    rw [show out_ws + 16#64 = out_pt from hoptDef.symm,
      show out_pt + BitVec.ofNat 64 innerLen + 944#64 = aux from hauxDef.symm]
    have hmS := hm; rw [hspOut] at hmS; let aad := tls13RecordAad encLen
    have haadL : aad.length = 5 := tls13RecordAad_length encLen
    have hRec5 : (recBs.take 5).length = 5 := List.length_take_of_le (hrecL ▸ h5Le)
    have hRecSplit : Eq (recBs.At rec) =
        (Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64))) := by
      conv => lhs; rw [← List.take_append_drop 5 recBs]
      rw [eq_append_At rec _ _ (by rw [hRec5, List.length_drop, ← hrecL]; exact h5EncLe), hRec5]
    have hopenBnd' : ¬ (recBs.length < 5 + 16 ∨ 5 + 65536 ≤ recBs.length) := hrecL ▸ hopenBnd
    have hencRec : recBs.length - 5 = encLen := hrecL ▸ rfl
    refine stepAad_wp hAad (n := encLen) (by dsimp only [Arg.val]; exact bv64_ofNat_toNat_lt hencLt)
      (by fperm hmS) fun m1 hm1 => ?_
    rw [hRecSplit] at hm1; refine wp_check_record_hdr5 hRec5 haadL (by fperm hm1) ?_
    dsimp only; rw [wp_let]; dsimp only [Op.wp, OpCode.wp_copy, vals, Arg.val]
    by_cases hhdr : recBs.take 5 = aad
    · refine ⟨fun _ => ?_, fun h => Bool.noConfusion ((decide_eq_true hhdr).symm.trans h)⟩
      have hk16L : (keyIvBs.take 16).length = 16 :=
        List.length_take_of_le (hkivL ▸ (by decide : 16 ≤ 28))
      have hKeySplit := split_keyIv (key_iv := key_iv) (klen := 16) hkivL (by decide)
      rw [hKeySplit] at hm1
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
      rw [show aux + (8 : BitVec 64) = aux + 8#64 from rfl]
      refine copyAeadKeyK_false_wp (keyBs := keyIvBs.take 16) hk16L
        (by fperm [bytes] hm1) fun m2 hm2 => ?_
      let nonce := tls13RecordNonce (keyIvBs.drop 16) (UInt64.ofBitVec seq_num)
      have hdropL : (keyIvBs.drop 16).length = 12 := by rw [List.length_drop, hkivL]
      have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ hdropL
      iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
      rw [show aux + 8#64 + 16#64 = aux + 24#64 by rw [BitVec.add_assoc]; rfl]
      refine stepNonce_wp hNonce (ivBs := keyIvBs.drop 16) hdropL
        (by fperm [bytes] hm2) fun m3 hm3 => ?_
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
      let knBs := keyIvBs.take 16 ++ nonce
      have hknL : knBs.length = 28 := by rw [List.length_append, hk16L, hnonceL]
      have hEqKn : (Eq ((keyIvBs.take 16).At (aux + 8#64)) ⋆ Eq (nonce.At (aux + 24#64))) =
          Eq (knBs.At (aux + 8#64)) := by
        rw [show aux + 24#64 = aux + 8#64 + 16#64 from (HmacHkdf.bv_add_ofNat_add aux 8 16).symm]
        exact eq_append_off hk16L (by rw [hk16L, hnonceL]; decide)
      let Ro := Eq (aad.At aux) ⋆ region out_ws 16 ⋆ region (aux + 5#64) 3 ⋆
        Eq (keyIvBs.At key_iv) ⋆ R
      have hm3S : (region out_pt (innerLen + 944) ⋆ (Eq (knBs.At (aux + 8#64)) ⋆
          Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64)) ⋆ Ro)) m3 := by
        dsimp only [Ro]; rw [← hEqKn, hKeySplit]; fperm [bytes] hm3
      obtain ⟨ws0, hws0L, hm3W⟩ := region_sep_elim hm3S
      let ctTag := recBs.drop 5
      have hctTagL : ctTag.length = innerLen + 16 := by
        rw [List.length_drop, ← hrecL]; exact hinner16Eq.symm
      have hknTk : knBs.take 16 = keyIvBs.take 16 := by simp [knBs, hk16L]
      have hknDp : knBs.drop 16 = nonce := by simp [knBs, hk16L]
      let opened := AesGcm.aes128GcmOpen (keyIvBs.take 16) nonce aad
        (ctTag.take innerLen) (ctTag.drop innerLen)
      let ptOut := opened.getD (List.replicate innerLen 0)
      have hptOutL : ptOut.length = innerLen := by
        have h := gcmOpen_out_length false (keyIvBs.take 16) nonce aad
          (ctTag.take innerLen) (ctTag.drop innerLen)
        have htk : (ctTag.take innerLen).length = innerLen :=
          List.length_take_of_le (hctTagL ▸ Nat.le_add_right innerLen 16)
        simpa [ptOut, opened, htk] using h
      refine HmacHkdf.stepCall (fun (rcA, ()) m4 =>
          rcA = (if opened.isSome then 1#64 else 0#64) ∧
          (Eq ((ptOut ++ List.replicate AesGcm.aes128GcmOpenWorkBytes 0).At out_pt) ⋆
            Eq (knBs.At (aux + 8#64)) ⋆ Eq ((recBs.take 5).At rec) ⋆
            Eq (ctTag.At (rec + 5#64)) ⋆ Ro) m4)
        (hOpen _ m3 _ X (Or.inr ⟨ws0, knBs, recBs.take 5, ctTag, innerLen, Ro,
          hctTagL, hws0L, hknL, by rw [hRec5]; decide, hinnerMax,
          by dsimp only [Arg.val]; rw [hRec5]; rfl,
          by dsimp only [Arg.val]; rw [hinner16Eq],
          by dsimp only [Arg.val]; fperm hm3W, fun _ h => by
            dsimp only [Arg.val] at h ⊢; rw [hknTk, hknDp, hhdr] at h ⊢; exact ⟨rfl, h⟩⟩))
        fun ⟨rcA, ⟨⟩⟩ m4 ⟨hrcA, hm4⟩ => ?_
      subst hrcA
      rw [eq_append_At out_pt ptOut (List.replicate AesGcm.aes128GcmOpenWorkBytes 0)
        (by rw [hptOutL, List.length_replicate]; exact hinnerWorkLe), hptOutL] at hm4
      let uSt := tls13UnpadRevLoop ptOut ptOut.length (false, 0, 0)
      let Ru := Eq ((List.replicate AesGcm.aes128GcmOpenWorkBytes 0).At
          (out_pt + BitVec.ofNat 64 innerLen)) ⋆ Eq (knBs.At (aux + 8#64)) ⋆
        Eq ((recBs.take 5).At rec) ⋆ Eq (ctTag.At (rec + 5#64)) ⋆
        Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆ Eq (keyIvBs.At key_iv) ⋆ R
      refine HmacHkdf.stepCall (fun (rcU, ()) m5 => rcU = (if uSt.1 then 1#64 else 0#64) ∧
          (Eq (ptOut.At out_pt) ⋆
            Eq ((tls13UnpadMetaBytes uSt.2.1 uSt.2.2).At out_ws) ⋆ Ru) m5)
        (hUnpad _ m4 _ X ⟨ptOut, Ru, by
            dsimp only [vals, Arg.val]; rw [bv64_ofNat_toNat_lt hinnerLt, hptOutL],
          by dsimp only [vals, Arg.val]; fperm [Ro, Ru] hm4, fun _ h => ⟨rfl, h⟩⟩)
        fun ⟨rcU, ⟨⟩⟩ m5 ⟨hrcU, hm5⟩ => ?_
      subst hrcU
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp_and, vals, Arg.val, lift2]
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
      rw [show ((if opened.isSome then (1#64 : BitVec 64) else 0#64) &&&
          (if uSt.1 then 1#64 else 0#64)) = if opened.isSome && uSt.1 then 1#64 else 0#64 by
            cases opened.isSome <;> cases uSt.1 <;> decide,
        show decide ((if opened.isSome && uSt.1 then (1#64 : BitVec 64) else 0#64) = 1) =
          (opened.isSome && uSt.1) by cases opened.isSome && uSt.1 <;> decide]
      let outComb := tls13UnpadMetaBytes uSt.2.1 uSt.2.2 ++ ptOut
      let maskedOut :=
        if opened.isSome && uSt.1 then outComb else List.replicate (16 + innerLen) 0
      have houtCombL : outComb.length = 16 + innerLen := by
        rw [List.length_append, tls13UnpadMetaBytes_length, hptOutL]
      have hOutMerge : (Eq ((tls13UnpadMetaBytes uSt.2.1 uSt.2.2).At out_ws) ⋆
          Eq (ptOut.At out_pt)) = Eq (outComb.At out_ws) := by
        rw [hoptDef]
        exact eq_append_off (tls13UnpadMetaBytes_length _ _)
          (by rw [tls13UnpadMetaBytes_length, hptOutL]; exact h16InnerLe)
      let Rm := Eq ((List.replicate AesGcm.aes128GcmOpenWorkBytes 0).At
          (out_pt + BitVec.ofNat 64 innerLen)) ⋆ Eq (knBs.At (aux + 8#64)) ⋆
        Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
      refine HmacHkdf.stepCall (fun () m6 => (Eq (maskedOut.At out_ws) ⋆ Rm) m6)
        (hMask _ m5 _ X ⟨outComb, Rm, houtCombL ▸ h16InnerLt, by
            rw [houtCombL, BitVec.add_comm, Nat.add_comm 16 innerLen]
            exact HmacHkdf.add_u64_nat innerLen (c := 16) 16 hinner16Lt,
          by dsimp only [Rm, Arg.val]; rw [← hOutMerge, hRecSplit]; fperm [Ru, ctTag] hm5,
          fun _ h => by dsimp only [maskedOut]; rwa [houtCombL] at h⟩) fun () m6 hm6 => ?_
      obtain ⟨pad3, hpad3L, hm6P⟩ := region_sep_elim (by
        fperm [Rm] hm6 : (region (aux + 5#64) 3 ⋆ _) m6)
      let aux36 := aad ++ pad3 ++ knBs
      refine stepGcmMemzero_wp hZero (bs := aux36) (n := 36)
        (by rw [List.length_append, List.length_append, haadL, hpad3L, hknL]; decide)
        (by rw [List.length_append, List.length_append, haadL, hpad3L, hknL]) rfl
        (by rw [show Eq (aux36.At aux) =
              (Eq (aad.At aux) ⋆ Eq (pad3.At (aux + 5#64)) ⋆ Eq (knBs.At (aux + 8#64))) by
              dsimp only [aux36]
              rw [eq_append_At aux (aad ++ pad3) knBs
                  (by rw [List.length_append, haadL, hpad3L, hknL]; decide),
                eq_append_At aux aad pad3 (by rw [haadL, hpad3L]; decide),
                haadL, List.length_append, haadL, hpad3L]]; fperm hm6P) fun m7 hm7 => ?_
      have hm7' : (Eq (maskedOut.At out_ws) ⋆
          (Eq ((List.replicate tls13RecordAesOpenWorkBytes 0).At
            (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R)) m7 := by
        rw [show Eq ((List.replicate tls13RecordAesOpenWorkBytes 0).At
              (out_ws + BitVec.ofNat 64 (16 + innerLen))) =
            (Eq ((List.replicate AesGcm.aes128GcmOpenWorkBytes 0).At
                (out_pt + BitVec.ofNat 64 innerLen)) ⋆
              Eq ((List.replicate 36 0).At aux)) by
          rw [show tls13RecordAesOpenWorkBytes = AesGcm.aes128GcmOpenWorkBytes + 36 from rfl,
            HmacHkdf.rep_add_u8 AesGcm.aes128GcmOpenWorkBytes 36 0,
            eq_append_At (out_ws + BitVec.ofNat 64 (16 + innerLen)) _ _
              (by rw [List.length_replicate, List.length_replicate]; decide),
            List.length_replicate, hauxDef,
            show out_ws + BitVec.ofNat 64 (16 + innerLen) = out_pt + BitVec.ofNat 64 innerLen by
              rw [hoptDef]; exact (HmacHkdf.bv_add_ofNat_add out_ws 16 innerLen).symm,
            show BitVec.ofNat 64 AesGcm.aes128GcmOpenWorkBytes = 944#64 from rfl]]; fperm hm7
      rw [wp_ret]
      exact recordOpen_finish
        (c := .aes128GcmSha256) (keys := ⟨keyIvBs.take 16, keyIvBs.drop 16⟩)
        (seq_num := seq_num) (recBs := recBs)
        (opened := opened) (okAead := opened.isSome) (ptOut := ptOut)
        (fun content ct m' hro hm' => by
          rw [hro] at hQ; exact hQ m' (by simpa only [sep_assoc] using hm'))
        (fun m' hro hm' => by
          rw [hro] at hQ; dsimp only at hQ; rw [hencRec, ite_eq_left hhdr] at hQ
          exact hQ m' (by simpa only [sep_assoc] using hm'))
        (by dsimp only [tls13RecordOpen, tls13AeadOpen]
            rw [ite_eq_right hopenBnd', hencRec, hhdr, beq_self_eq_true, ite_eq_left rfl,
              ite_eq_right (hctTagL.symm ▸ hNotLt16),
              show (recBs.drop 5).length - 16 = innerLen from hctTagL.symm ▸ hDropSub16]
            change (match opened with
              | some inner => tls13UnpadInnerPlaintext inner | none => none) = _
            cases opened <;> rfl)
        (by dsimp only [ptOut]; cases opened <;> simp)
        (by cases opened <;> simp)
        hptOutL hm7'
    · refine ⟨fun h => Bool.noConfusion ((decide_eq_false hhdr).symm.trans h), fun _ => ?_⟩
      let Ra := region out_ws 16 ⋆ region out_pt (innerLen + 944) ⋆ region (aux + 5#64) 3 ⋆
        region (aux + 8#64) 16 ⋆ region (aux + 24#64) 12 ⋆
        Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
      refine stepGcmMemzero_wp hZero (bs := aad) (n := 5) (R := Ra)
        (by rw [haadL]; decide) haadL rfl
        (by rw [← hRecSplit] at hm1; fperm [bytes, aad, Ra] hm1) fun m2 hm2 => ?_
      rw [wp_ret]
      rw [show tls13RecordOpen .aes128GcmSha256 ⟨keyIvBs.take 16, keyIvBs.drop 16⟩
            (UInt64.ofBitVec seq_num) recBs = none by
        dsimp only [tls13RecordOpen]; rw [ite_eq_right hopenBnd', hencRec]
        simp only [aad, show (recBs.take 5 == aad) = false from
          Bool.eq_false_iff.mpr fun h => hhdr (eq_of_beq h),
          Bool.false_eq_true, ↓reduceIte]] at hQ
      dsimp only at hQ; rw [hencRec, ite_eq_right hhdr] at hQ
      refine hQ m2 ?_; rw [hspOut]; sep_frame [bytes, Ra] hm2 using [rep0_to_reg]
  · rw [ite_eq_right hnv] at hspec; exact hspec

/-- Parametric functional contract environment for 25-function TLS 1.3 AES-GCM record modules. -/
@[expose] public def tls13RecordAesEnvOf (sealNm : Sym)
    (sealSpec : Spec [i64, i64, i64, i64, i64, i64] [i64]) (openNm : Sym)
    (openSpec : Spec [i64, i64, i64, i64, i64] [i64]) : Env := fun f as rs =>
  let fb := AesGcm.aesGcmEnv f
  if f == "tls13_make_nonce" then
    if h : as = [i64, i64, i64] ∧ rs = [] then h.1 ▸ h.2 ▸ tls13MakeNonceSpec else fb as rs
  else if f == "tls13_build_record_aad" then
    if h : as = [i64, i64] ∧ rs = [] then h.1 ▸ h.2 ▸ tls13BuildRecordAadSpec else fb as rs
  else if f == "tls13_unpad_inner_ct" then
    if h : as = [i64, i64, i64] ∧ rs = [i64] then h.1 ▸ h.2 ▸ tls13UnpadInnerCtSpec else fb as rs
  else if f == sealNm then
    if h : as = [i64, i64, i64, i64, i64, i64] ∧ rs = [i64] then h.1 ▸ h.2 ▸ sealSpec else fb as rs
  else if f == openNm then
    if h : as = [i64, i64, i64, i64, i64] ∧ rs = [i64] then h.1 ▸ h.2 ▸ openSpec else fb as rs
  else fb as rs

/-- Complete functional contract environment for `tls13RecordAesMod` (`25` functions). -/
@[expose] public def tls13RecordAesEnv : Env :=
  tls13RecordAesEnvOf "tls13_record_seal_aes128" tls13RecordSealAes128Spec
    "tls13_record_open_aes128" tls13RecordOpenAes128Spec

private theorem aesGcmEnv_refines_recordAesOf {sealNm openNm : Sym}
    {sealSpec : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    {openSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    (hs : ∀ a r x m P E, ¬ AesGcm.aesGcmEnv sealNm a r x m P E)
    (ho : ∀ a r x m P E, ¬ AesGcm.aesGcmEnv openNm a r x m P E) :
    ∀ g as bs xs m P E, AesGcm.aesGcmEnv g as bs xs m P E →
      tls13RecordAesEnvOf sealNm sealSpec openNm openSpec g as bs xs m P E := by
  intro g as bs xs m P E h; dsimp only [tls13RecordAesEnvOf]
  cases h1 : (g == "tls13_make_nonce"); case true => rw [eq_of_beq h1] at h; exact h.elim
  cases h2 : (g == "tls13_build_record_aad"); case true => rw [eq_of_beq h2] at h; exact h.elim
  cases h3 : (g == "tls13_unpad_inner_ct"); case true => rw [eq_of_beq h3] at h; exact h.elim
  cases h4 : (g == sealNm); case true => rw [eq_of_beq h4] at h; exact (hs _ _ _ _ _ _ h).elim
  cases h5 : (g == openNm); case true => rw [eq_of_beq h5] at h; exact (ho _ _ _ _ _ _ h).elim
  exact h

/-- Closed `ModuleOk` certificate for all 25 functions in `tls13RecordAesMod` (`<= std3`). -/
public theorem tls13RecordAesMod_ok : ModuleOk tls13RecordAesEnv tls13RecordAesMod := by
  have href := aesGcmEnv_refines_recordAesOf (sealNm := "tls13_record_seal_aes128")
    (openNm := "tls13_record_open_aes128") (sealSpec := tls13RecordSealAes128Spec)
    (openSpec := tls13RecordOpenAes128Spec) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
  let lift {f : Sym} {as rs : List Ty} {S : Spec as rs} (hEq : AesGcm.aesGcmEnv f as rs = S) :
      ∀ xs m Q X, S xs m Q X → tls13RecordAesEnv f as rs xs m Q X :=
    fun xs m Q X h => href f as rs xs m Q X (hEq.symm ▸ h)
  refine Module.moduleOk_of_checkAcyclic tls13RecordAesMod_acyclic (fun fn h => by
      rcases List.mem_append.mp h with hA | hT
      · exact moduleOk_fn_wf AesGcm.aesGcmMod_ok hA
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl <;> first
          | exact tls13MakeNonce_wf | exact tls13BuildRecordAad_wf | exact tls13UnpadInnerCt_wf
          | exact tls13RecordSealAes128_wf | exact tls13RecordOpenAes128_wf)
    fun fn h xs m Q X hc => by
      rcases List.mem_append.mp h with hA | hT
      · refine moduleOk_fn_wp AesGcm.aesGcmMod_ok href hA (fun _ _ _ _ hsp => ?_) xs m Q X hc
        simp only [AesGcm.aesGcmFns, List.mem_cons, List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl
        · exact tls13MakeNonce_wp tls13RecordAesEnv xs m Q X hc
        · exact tls13BuildRecordAad_wp tls13RecordAesEnv xs m Q X hc
        · exact tls13UnpadInnerCt_wp tls13RecordAesEnv xs m Q X hc
        · exact tls13RecordSealAes128_wp _ (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (lift rfl) (lift rfl) xs m Q X hc
        · exact tls13RecordOpenAes128_wp _ (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (lift rfl)
            (fun _ _ _ _ h => h) (lift rfl) (lift rfl) xs m Q X hc

/-! ## 4. Full `tls13RecordAes256Mod` (`AES-256-GCM`) WP & `ModuleOk` (`<= std3`) -/

/-- Functional contract for `tls13_record_seal_aes256`. -/
@[expose] public def tls13RecordSealAes256Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let out_ws := args.1; let key_iv := args.2.1; let seq_num := args.2.2.1
    let content := args.2.2.2.1; let content_len := args.2.2.2.2.1
    let ctype_and_pad := args.2.2.2.2.2.1
    if tls13SealValid content_len ctype_and_pad then
      let ctype8 : UInt8 := UInt8.ofNat (ctype_and_pad.toNat % 256)
      let pad : Nat := ctype_and_pad.toNat / 256
      let innerLen : Nat := content_len.toNat + 1 + pad; let encLen : Nat := innerLen + 16
      ∃ (keyIvBs contentBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 44 ∧ content_len.toNat = contentBs.length ∧
        (region out_ws (5 + encLen + innerLen + tls13RecordAes256SealWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m ∧
        let keys : Tls13TrafficKeys := ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
        let recBs := tls13RecordSeal .aes256GcmSha384 keys
          (UInt64.ofBitVec seq_num) contentBs ctype8 pad
        ∀ m', (Eq (recBs.At out_ws) ⋆
          Eq ((List.replicate (innerLen + tls13RecordAes256SealWorkBytes) 0).At
            (out_ws + BitVec.ofNat 64 (5 + encLen))) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m' → Q (1#64, ()) m'
    else Q (0#64, ()) m

private theorem tls13RecordSealAes256_wp (Γ : Env)
    (hAad : ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Γ "tls13_build_record_aad" [i64, i64] [] xs m Q X)
    (hNonce : ∀ xs m Q X, tls13MakeNonceSpec xs m Q X →
      Γ "tls13_make_nonce" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, AesGcm.gcmMemzeroSpec xs m Q X →
      Γ "gcm_memzero" [i64, i64] [] xs m Q X)
    (hSeal : ∀ xs m Q X, AesGcm.aes256GcmSealSpec xs m Q X →
      Γ "aes256_gcm_seal" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, tls13RecordSealAes256Spec xs m Q X →
      Func.wp Γ tls13RecordSealAes256Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (content : BitVec 64), (content_len : BitVec 64), (ctype_and_pad : BitVec 64), ⟨⟩⟩
    m Q X hspec
  dsimp only [Func.wp, tls13RecordSealAes256Fn, tls13RecordSealAes256Body,
    tls13RecordSealAes256Spec] at hspec ⊢
  refine wp_seal_guards content_len ctype_and_pad _ (fun hv => ?_) (fun hnv => ?_)
  · rw [ite_eq_left hv] at hspec
    rcases hv with ⟨_, hcl, hpd, henc⟩
    rcases hspec with ⟨keyIvBs, contentBs, R, hkivL, hclen, hm, hQ⟩
    have hb := seal_nat_bounds hcl hpd henc (auxB := 44) (workB := 1184) (by decide) (by decide)
    rcases hb with ⟨hclLt, hpdLt, _, hinnerLt, hencLt, hinnerMax, hauxInnerLt, hinnerAuxLt,
      hencWorkLe, h5EncLe, hworkAuxLe, hcl1Le, hinnerLe⟩
    let ctype8 : UInt8 := UInt8.ofNat (ctype_and_pad.toNat % 256)
    let pad := ctype_and_pad.toNat / 256
    let innerLen := content_len.toNat + 1 + pad; let encLen := innerLen + 16
    obtain ⟨out5, aux, inner_pt, hout5, hauxDef, hiptDef⟩ :
        ∃ a b c, a = out_ws + 5#64 ∧ b = a + BitVec.ofNat 64 encLen + 1184#64 ∧
          c = b + 44#64 := ⟨_, _, _, rfl, rfl, rfl⟩
    have hclBv : content_len = BitVec.ofNat 64 content_len.toNat :=
      BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_lt hclLt).symm
    have hKeySplit := split_keyIv (key_iv := key_iv) (klen := 32) hkivL (by decide)
    have hReg := split_seal_region out_ws content_len.toNat pad 32 1184 out5 aux inner_pt
      hout5 hauxDef hiptDef henc (by decide) (by decide)
    dsimp only at hReg ⊢
    change (region out_ws (5 + encLen + innerLen + (1184 + (32 + 12))) ⋆
      Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R) m at hm
    rw [hReg, hKeySplit, ← hclBv] at hm
    let aad := tls13RecordAad encLen
    refine stepAad_wp hAad (n := encLen) (by dsimp only [Arg.val]; exact bv64_ofNat_toNat_lt hencLt)
      (by fperm hm) fun m1 hm1 => ?_
    iterate 3 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
    rw [show out_ws + (5 : BitVec 64) = out5 from hout5.symm,
      show BitVec.ofNat 64 AesGcm.aes256GcmWorkBytes = 1184#64 from rfl,
      show out5 + BitVec.ofNat 64 encLen + 1184#64 = aux from hauxDef.symm]
    have hk32L : (keyIvBs.take 32).length = 32 :=
      List.length_take_of_le (hkivL ▸ (by decide : 32 ≤ 44))
    refine copyAeadKeyK_true_wp (keyBs := keyIvBs.take 32) hk32L
      (by fperm hm1) fun m2 hm2 => ?_
    iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
    let nonce := tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num)
    have hdropL : (keyIvBs.drop 32).length = 12 := by rw [List.length_drop, hkivL]
    have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ hdropL
    rw [show key_iv + (32 : BitVec 64) = key_iv + 32#64 from rfl,
      show aux + (32 : BitVec 64) = aux + 32#64 from rfl]
    refine stepNonce_wp hNonce (ivBs := keyIvBs.drop 32) hdropL
      (by fperm hm2) fun m3 hm3 => ?_
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
    rw [show aux + BitVec.ofNat 64 tls13RecordSealAes256AuxBytes = inner_pt from hiptDef.symm]
    refine copyBytesInlineK_wp (sbs := contentBs) (hclen ▸ Nat.le_refl _)
      (hclen ▸ Nat.le_of_lt hclLt) (by fperm hm3) fun m4 hm4 => ?_
    rw [List.take_of_length_le (hclen ▸ Nat.le_refl _)] at hm4
    refine wp_store_ctype_byte (by fperm hm4) fun m5 hm5 => ?_
    obtain ⟨oldPad, holdPadL, hm5P⟩ := region_sep_elim (by fperm hm5 :
      (region (inner_pt + content_len + 1#64) pad ⋆ _) m5)
    have hpadNat : (ctype_and_pad >>> (8 : Nat)).toNat = pad := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    refine stepGcmMemzero_wp hZero (n := pad) (holdPadL ▸ hpdLt) holdPadL
      (BitVec.eq_of_toNat_eq (by
        dsimp only [Arg.val]; rw [hpadNat, bv64_ofNat_toNat_lt hpdLt]))
      hm5P fun m6 hm6 => ?_
    let knBs := keyIvBs.take 32 ++ nonce
    let inner := tls13PackInnerPlaintext contentBs ctype8 pad
    have hknL : knBs.length = 44 := by rw [List.length_append, hk32L, hnonceL]
    have hinnerL : inner.length = innerLen := by
      rw [tls13PackInnerPlaintext_length, ← hclen]
    have hEqKn : (Eq ((keyIvBs.take 32).At aux) ⋆ Eq (nonce.At (aux + 32#64))) =
        Eq (knBs.At aux) := eq_append_off hk32L (by rw [hk32L, hnonceL]; decide)
    have hEqInner := eq_inner_bytes (inner_pt := inner_pt) (ctype8 := ctype8) (pad := pad)
      (hclen ▸ hclBv) (hclen ▸ hcl1Le) (hclen ▸ hinnerLe)
    have hm6S : (region out5 (innerLen + 1200) ⋆ (Eq (knBs.At aux) ⋆ Eq (inner.At inner_pt) ⋆
        Eq (aad.At out_ws) ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R)) m6 := by
      dsimp only at hm6; rw [← hEqKn, ← hEqInner, hKeySplit]; fperm [bytes] hm6
    obtain ⟨ws0, hws0L, hm6W⟩ := region_sep_elim hm6S
    let ctTag := AesGcm.aes256GcmSealBytes (keyIvBs.take 32) nonce aad inner
    have hknTk : knBs.take 32 = keyIvBs.take 32 := by simp [knBs, hk32L]
    have hknDp : knBs.drop 32 = nonce := by simp [knBs, hk32L]
    let Rs := Eq (keyIvBs.At key_iv) ⋆ Eq (contentBs.At content) ⋆ R
    refine HmacHkdf.stepCall (fun (ok, ()) m7 => ok = 1#64 ∧
        (Eq ((ctTag ++ List.replicate AesGcm.aes256GcmWorkBytes 0).At out5) ⋆
          Eq (knBs.At aux) ⋆ Eq (aad.At out_ws) ⋆ Eq (inner.At inner_pt) ⋆ Rs) m7)
      (hSeal _ m6 _ X (Or.inr ⟨ws0, knBs, aad, inner, Rs,
        by rw [hws0L, hinnerL]; rfl, hknL, by rw [tls13RecordAad_length]; decide,
        hinnerL ▸ hinnerMax, by dsimp only [Arg.val]; rw [tls13RecordAad_length]; rfl,
        by dsimp only [Arg.val]; rw [hinnerL],
        by dsimp only [Arg.val]; fperm [Rs] hm6W,
        fun _ h => ⟨rfl, by rwa [hknTk, hknDp] at h⟩⟩))
      fun ⟨ok, ⟨⟩⟩ m7 ⟨hok1, hm7⟩ => ?_
    subst hok1
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
    refine stepGcmMemzero_wp hZero (bs := knBs ++ inner) (n := 44 + innerLen)
      (by rw [List.length_append, hknL, hinnerL]; exact hauxInnerLt)
      (by rw [List.length_append, hknL, hinnerL])
      (by dsimp only [Arg.val, tls13RecordSealAes256AuxBytes]; rw [Nat.add_comm 44 innerLen]
          exact HmacHkdf.add_u64_nat innerLen 44#64 hinnerAuxLt rfl)
      (by rw [← eq_append_off hknL (by rw [hknL, hinnerL]; exact Nat.le_of_lt hauxInnerLt),
            ← hiptDef]
          fperm [Rs] hm7)
      fun m8 hm8 => ?_
    have hctTagL : ctTag.length = encLen := by
      have h := AesGcm.aes256GcmSeal_lengths (keyIvBs.take 32) nonce aad inner
      dsimp only [ctTag, AesGcm.aes256GcmSealBytes]
      rw [List.length_append, h.1, h.2, hinnerL]
    rw [eq_append_At out5 ctTag (List.replicate AesGcm.aes256GcmWorkBytes 0)
      (by rw [hctTagL, List.length_replicate]; exact hencWorkLe), hctTagL] at hm8
    rw [wp_ret]; refine hQ m8 ?_
    rw [show tls13RecordSeal .aes256GcmSha384 ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
          (UInt64.ofBitVec seq_num) contentBs ctype8 pad = aad ++ ctTag by
        dsimp only [tls13RecordSeal, tls13AeadSeal, aad, ctTag,
          AesGcm.aes256GcmSealBytes, encLen, inner, nonce]; rw [hinnerL],
      ← eq_append_off (tls13RecordAad_length encLen)
        (by rw [tls13RecordAad_length, hctTagL]; exact h5EncLe), ← hout5,
      show Eq ((List.replicate (innerLen + tls13RecordAes256SealWorkBytes) 0).At
          (out_ws + BitVec.ofNat 64 (5 + encLen))) =
          (Eq ((List.replicate AesGcm.aes256GcmWorkBytes 0).At
              (out5 + BitVec.ofNat 64 encLen)) ⋆
            Eq ((List.replicate (44 + innerLen) 0).At aux)) by
        rw [show innerLen + tls13RecordAes256SealWorkBytes =
            AesGcm.aes256GcmWorkBytes + (44 + innerLen) from
              (Nat.add_comm innerLen (1184 + 44)).trans (Nat.add_assoc 1184 44 innerLen),
          HmacHkdf.rep_add_u8 AesGcm.aes256GcmWorkBytes (44 + innerLen) 0,
          eq_append_At (out_ws + BitVec.ofNat 64 (5 + encLen)) _ _
            (by rw [List.length_replicate, List.length_replicate]; exact hworkAuxLe),
          List.length_replicate, hauxDef,
          show out_ws + BitVec.ofNat 64 (5 + encLen) = out5 + BitVec.ofNat 64 encLen by
            rw [hout5]; exact (HmacHkdf.bv_add_ofNat_add out_ws 5 encLen).symm,
          show BitVec.ofNat 64 AesGcm.aes256GcmWorkBytes = 1184#64 from rfl]]
    fperm [aad] hm8
  · rw [ite_eq_right hnv] at hspec; exact hspec

/-- Active wiped scratch size for `tls13_record_open_aes256` (`1200` GCM + `52` aux = `1252` B;
the trailing `12` bytes of the `64`-byte aux allocation remain untouched). -/
@[expose] public def tls13RecordAes256OpenWipeBytes : Nat :=
  AesGcm.aes256GcmOpenWorkBytes + 52

/-- Functional contract for `tls13_record_open_aes256`. -/
@[expose] public def tls13RecordOpenAes256Spec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    let out_ws := args.1; let key_iv := args.2.1; let seq_num := args.2.2.1
    let recP := args.2.2.2.1; let rec_len := args.2.2.2.2.1
    if 21 ≤ rec_len.toNat ∧ rec_len.toNat < 65541 then
      let innerLen := rec_len.toNat - 21
      ∃ (keyIvBs recBs : List UInt8) (R : Mem 64 → Prop),
        keyIvBs.length = 44 ∧ rec_len.toNat = recBs.length ∧
        (region out_ws (16 + innerLen + tls13RecordAes256OpenWorkBytes) ⋆
          Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At recP) ⋆ R) m ∧
        let keys : Tls13TrafficKeys := ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
        Option.casesOn (tls13RecordOpen .aes256GcmSha384 keys (UInt64.ofBitVec seq_num) recBs)
          (if recBs.take 5 = tls13RecordAad (recBs.length - 5) then
            ∀ m', (Eq ((List.replicate (16 + innerLen) 0).At out_ws) ⋆
              Eq ((List.replicate tls13RecordAes256OpenWipeBytes 0).At
                (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
              region (out_ws + BitVec.ofNat 64 (16 + innerLen + tls13RecordAes256OpenWipeBytes))
                12 ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At recP) ⋆ R) m' → Q (0#64, ()) m'
          else
            ∀ m', (region out_ws (16 + innerLen + tls13RecordAes256OpenWorkBytes) ⋆
              Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At recP) ⋆ R) m' → Q (0#64, ()) m')
          (fun p =>
            ∀ m',
              let outBs := tls13UnpadMetaBytes p.1.length p.2 ++
                tls13PackInnerPlaintext p.1 p.2 (innerLen - 1 - p.1.length)
              (Eq (outBs.At out_ws) ⋆
                Eq ((List.replicate tls13RecordAes256OpenWipeBytes 0).At
                  (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
                region (out_ws + BitVec.ofNat 64 (16 + innerLen + tls13RecordAes256OpenWipeBytes))
                  12 ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At recP) ⋆ R) m' → Q (1#64, ()) m')
    else Q (0#64, ()) m

private theorem tls13RecordOpenAes256_wp (Γ : Env)
    (hAad : ∀ xs m Q X, tls13BuildRecordAadSpec xs m Q X →
      Γ "tls13_build_record_aad" [i64, i64] [] xs m Q X)
    (hNonce : ∀ xs m Q X, tls13MakeNonceSpec xs m Q X →
      Γ "tls13_make_nonce" [i64, i64, i64] [] xs m Q X)
    (hZero : ∀ xs m Q X, AesGcm.gcmMemzeroSpec xs m Q X →
      Γ "gcm_memzero" [i64, i64] [] xs m Q X)
    (hUnpad : ∀ xs m Q X, tls13UnpadInnerCtSpec xs m Q X →
      Γ "tls13_unpad_inner_ct" [i64, i64, i64] [i64] xs m Q X)
    (hOpen : ∀ xs m Q X, AesGcm.aes256GcmOpenSpec xs m Q X →
      Γ "aes256_gcm_open" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hMask : ∀ xs m Q X, AesGcm.gcmCtMaskBytesSpec xs m Q X →
      Γ "gcm_ct_mask_bytes" [i64, i64, .bool] [] xs m Q X) :
    ∀ xs m Q X, tls13RecordOpenAes256Spec xs m Q X →
      Func.wp Γ tls13RecordOpenAes256Fn.body xs m Q X := by
  rintro ⟨(out_ws : BitVec 64), (key_iv : BitVec 64), (seq_num : BitVec 64),
    (rec : BitVec 64), (rec_len : BitVec 64), ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, tls13RecordOpenAes256Fn, tls13RecordOpenAes256Body,
    tls13RecordOpenAes256Spec] at hspec ⊢
  refine wp_open_guards out_ws rec_len 1200#64 _ (fun hmin hmax => ?_) (fun hnv => ?_)
  · rw [ite_eq_left ⟨hmin, hmax⟩] at hspec
    rcases hspec with ⟨keyIvBs, recBs, R, hkivL, hrecL, hm, hQ⟩
    have hb := open_nat_bounds hmin hmax (openWork := 1200) (by decide)
    rcases hb with ⟨h5Le, hencLt, _, _, hinnerLt, hinner65, hinnerMax, hinner16Eq, hinnerWorkLe,
      h16InnerLt, h16InnerLe, hinner16Lt, h5EncLe, hopenBnd, hNotLt16, hDropSub16⟩
    let encLen := rec_len.toNat - 5; let innerLen := rec_len.toNat - 21
    obtain ⟨out_pt, aux, hoptDef, hauxDef⟩ :
        ∃ a b, a = out_ws + 16#64 ∧ b = a + BitVec.ofNat 64 innerLen + 1200#64 :=
      ⟨_, _, rfl, rfl⟩
    have hspOut : region out_ws (16 + innerLen + tls13RecordAes256OpenWorkBytes) =
        (region out_ws 16 ⋆ region out_pt (innerLen + 1200) ⋆ region aux 5 ⋆
          region (aux + 5#64) 3 ⋆ region (aux + 8#64) 32 ⋆ region (aux + 40#64) 12 ⋆
          region (aux + 52#64) 12) :=
      split_open_region out_ws innerLen 32 1200 12 out_pt aux hoptDef hauxDef
        hinner65 (by decide) (by decide) (by decide)
    dsimp only
    rw [show out_ws + 16#64 = out_pt from hoptDef.symm,
      show out_pt + BitVec.ofNat 64 innerLen + 1200#64 = aux from hauxDef.symm]
    have hmS := hm; rw [hspOut] at hmS; let aad := tls13RecordAad encLen
    have haadL : aad.length = 5 := tls13RecordAad_length encLen
    have hRec5 : (recBs.take 5).length = 5 := List.length_take_of_le (hrecL ▸ h5Le)
    have hRecSplit : Eq (recBs.At rec) =
        (Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64))) := by
      conv => lhs; rw [← List.take_append_drop 5 recBs]
      rw [eq_append_At rec _ _ (by rw [hRec5, List.length_drop, ← hrecL]; exact h5EncLe), hRec5]
    have hopenBnd' : ¬ (recBs.length < 5 + 16 ∨ 5 + 65536 ≤ recBs.length) := hrecL ▸ hopenBnd
    have hencRec : recBs.length - 5 = encLen := hrecL ▸ rfl
    refine stepAad_wp hAad (n := encLen) (by dsimp only [Arg.val]; exact bv64_ofNat_toNat_lt hencLt)
      (by fperm hmS) fun m1 hm1 => ?_
    rw [hRecSplit] at hm1; refine wp_check_record_hdr5 hRec5 haadL (by fperm hm1) ?_
    dsimp only; by_cases hhdr : recBs.take 5 = aad
    · refine ⟨fun _ => ?_, fun h => Bool.noConfusion ((decide_eq_true hhdr).symm.trans h)⟩
      have hk32L : (keyIvBs.take 32).length = 32 :=
        List.length_take_of_le (hkivL ▸ (by decide : 32 ≤ 44))
      have hKeySplit := split_keyIv (key_iv := key_iv) (klen := 32) hkivL (by decide)
      rw [hKeySplit] at hm1
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
      rw [show aux + (8 : BitVec 64) = aux + 8#64 from rfl]
      refine copyAeadKeyK_true_wp (keyBs := keyIvBs.take 32) hk32L
        (by fperm [bytes] hm1) fun m2 hm2 => ?_
      let nonce := tls13RecordNonce (keyIvBs.drop 32) (UInt64.ofBitVec seq_num)
      have hdropL : (keyIvBs.drop 32).length = 12 := by rw [List.length_drop, hkivL]
      have hnonceL : nonce.length = 12 := tls13RecordNonce_length _ _ hdropL
      iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2])
      rw [show aux + 8#64 + (32 : BitVec 64) = aux + 40#64 by rw [BitVec.add_assoc]; rfl,
        show key_iv + (32 : BitVec 64) = key_iv + 32#64 from rfl]
      refine stepNonce_wp hNonce (ivBs := keyIvBs.drop 32) hdropL
        (by fperm [bytes] hm2) fun m3 hm3 => ?_
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
      let knBs := keyIvBs.take 32 ++ nonce
      have hknL : knBs.length = 44 := by rw [List.length_append, hk32L, hnonceL]
      have hEqKn : (Eq ((keyIvBs.take 32).At (aux + 8#64)) ⋆ Eq (nonce.At (aux + 40#64))) =
          Eq (knBs.At (aux + 8#64)) := by
        rw [show aux + 40#64 = aux + 8#64 + 32#64 from (HmacHkdf.bv_add_ofNat_add aux 8 32).symm]
        exact eq_append_off hk32L (by rw [hk32L, hnonceL]; decide)
      let Ro := Eq (aad.At aux) ⋆ region out_ws 16 ⋆ region (aux + 5#64) 3 ⋆
        region (aux + 52#64) 12 ⋆ Eq (keyIvBs.At key_iv) ⋆ R
      have hm3S : (region out_pt (innerLen + 1200) ⋆ (Eq (knBs.At (aux + 8#64)) ⋆
          Eq ((recBs.take 5).At rec) ⋆ Eq ((recBs.drop 5).At (rec + 5#64)) ⋆ Ro)) m3 := by
        dsimp only [Ro]; rw [← hEqKn, hKeySplit]; fperm [bytes] hm3
      obtain ⟨ws0, hws0L, hm3W⟩ := region_sep_elim hm3S
      let ctTag := recBs.drop 5
      have hctTagL : ctTag.length = innerLen + 16 := by
        rw [List.length_drop, ← hrecL]; exact hinner16Eq.symm
      have hknTk : knBs.take 32 = keyIvBs.take 32 := by simp [knBs, hk32L]
      have hknDp : knBs.drop 32 = nonce := by simp [knBs, hk32L]
      let opened := AesGcm.aes256GcmOpen (keyIvBs.take 32) nonce aad
        (ctTag.take innerLen) (ctTag.drop innerLen)
      let ptOut := opened.getD (List.replicate innerLen 0)
      have hptOutL : ptOut.length = innerLen := by
        have h := gcmOpen_out_length true (keyIvBs.take 32) nonce aad
          (ctTag.take innerLen) (ctTag.drop innerLen)
        have htk : (ctTag.take innerLen).length = innerLen :=
          List.length_take_of_le (hctTagL ▸ Nat.le_add_right innerLen 16)
        simpa [ptOut, opened, htk] using h
      refine HmacHkdf.stepCall (fun (rcA, ()) m4 =>
          rcA = (if opened.isSome then 1#64 else 0#64) ∧
          (Eq ((ptOut ++ List.replicate AesGcm.aes256GcmOpenWorkBytes 0).At out_pt) ⋆
            Eq (knBs.At (aux + 8#64)) ⋆ Eq ((recBs.take 5).At rec) ⋆
            Eq (ctTag.At (rec + 5#64)) ⋆ Ro) m4)
        (hOpen _ m3 _ X (Or.inr ⟨ws0, knBs, recBs.take 5, ctTag, innerLen, Ro,
          hctTagL, hws0L, hknL, by rw [hRec5]; decide, hinnerMax,
          by dsimp only [Arg.val]; rw [hRec5]; rfl,
          by dsimp only [Arg.val]; rw [hinner16Eq],
          by dsimp only [Arg.val]; fperm hm3W, fun _ h => by
            dsimp only [Arg.val] at h ⊢; rw [hknTk, hknDp, hhdr] at h ⊢; exact ⟨rfl, h⟩⟩))
        fun ⟨rcA, ⟨⟩⟩ m4 ⟨hrcA, hm4⟩ => ?_
      subst hrcA
      rw [eq_append_At out_pt ptOut (List.replicate AesGcm.aes256GcmOpenWorkBytes 0)
        (by rw [hptOutL, List.length_replicate]; exact hinnerWorkLe), hptOutL] at hm4
      let uSt := tls13UnpadRevLoop ptOut ptOut.length (false, 0, 0)
      let Ru := Eq ((List.replicate AesGcm.aes256GcmOpenWorkBytes 0).At
          (out_pt + BitVec.ofNat 64 innerLen)) ⋆ Eq (knBs.At (aux + 8#64)) ⋆
        Eq ((recBs.take 5).At rec) ⋆ Eq (ctTag.At (rec + 5#64)) ⋆
        Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆ region (aux + 52#64) 12 ⋆
        Eq (keyIvBs.At key_iv) ⋆ R
      refine HmacHkdf.stepCall (fun (rcU, ()) m5 => rcU = (if uSt.1 then 1#64 else 0#64) ∧
          (Eq (ptOut.At out_pt) ⋆
            Eq ((tls13UnpadMetaBytes uSt.2.1 uSt.2.2).At out_ws) ⋆ Ru) m5)
        (hUnpad _ m4 _ X ⟨ptOut, Ru, by
            dsimp only [vals, Arg.val]; rw [bv64_ofNat_toNat_lt hinnerLt, hptOutL],
          by dsimp only [vals, Arg.val]; fperm [Ro, Ru] hm4, fun _ h => ⟨rfl, h⟩⟩)
        fun ⟨rcU, ⟨⟩⟩ m5 ⟨hrcU, hm5⟩ => ?_
      subst hrcU
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp_and, vals, Arg.val, lift2]
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, CmpOp.evalBits, vals, Arg.val, liftCmp]
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp_add, vals, Arg.val, lift2]
      rw [show ((if opened.isSome then (1#64 : BitVec 64) else 0#64) &&&
          (if uSt.1 then 1#64 else 0#64)) = if opened.isSome && uSt.1 then 1#64 else 0#64 by
            cases opened.isSome <;> cases uSt.1 <;> decide,
        show decide ((if opened.isSome && uSt.1 then (1#64 : BitVec 64) else 0#64) = 1) =
          (opened.isSome && uSt.1) by cases opened.isSome && uSt.1 <;> decide]
      let outComb := tls13UnpadMetaBytes uSt.2.1 uSt.2.2 ++ ptOut
      let maskedOut :=
        if opened.isSome && uSt.1 then outComb else List.replicate (16 + innerLen) 0
      have houtCombL : outComb.length = 16 + innerLen := by
        rw [List.length_append, tls13UnpadMetaBytes_length, hptOutL]
      have hOutMerge : (Eq ((tls13UnpadMetaBytes uSt.2.1 uSt.2.2).At out_ws) ⋆
          Eq (ptOut.At out_pt)) = Eq (outComb.At out_ws) := by
        rw [hoptDef]
        exact eq_append_off (tls13UnpadMetaBytes_length _ _)
          (by rw [tls13UnpadMetaBytes_length, hptOutL]; exact h16InnerLe)
      let Rm := Eq ((List.replicate AesGcm.aes256GcmOpenWorkBytes 0).At
          (out_pt + BitVec.ofNat 64 innerLen)) ⋆ Eq (knBs.At (aux + 8#64)) ⋆
        Eq (aad.At aux) ⋆ region (aux + 5#64) 3 ⋆ region (aux + 52#64) 12 ⋆
        Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
      refine HmacHkdf.stepCall (fun () m6 => (Eq (maskedOut.At out_ws) ⋆ Rm) m6)
        (hMask _ m5 _ X ⟨outComb, Rm, houtCombL ▸ h16InnerLt, by
            rw [houtCombL, BitVec.add_comm, Nat.add_comm 16 innerLen]
            exact HmacHkdf.add_u64_nat innerLen (c := 16) 16 hinner16Lt,
          by dsimp only [Rm, Arg.val]; rw [← hOutMerge, hRecSplit]; fperm [Ru, ctTag] hm5,
          fun _ h => by dsimp only [maskedOut]; rwa [houtCombL] at h⟩) fun () m6 hm6 => ?_
      obtain ⟨pad3, hpad3L, hm6P⟩ := region_sep_elim (by
        fperm [Rm] hm6 : (region (aux + 5#64) 3 ⋆ _) m6)
      let aux52 := aad ++ pad3 ++ knBs
      refine stepGcmMemzero_wp hZero (bs := aux52) (n := 52)
        (by rw [List.length_append, List.length_append, haadL, hpad3L, hknL]; decide)
        (by rw [List.length_append, List.length_append, haadL, hpad3L, hknL]) rfl
        (by rw [show Eq (aux52.At aux) =
              (Eq (aad.At aux) ⋆ Eq (pad3.At (aux + 5#64)) ⋆ Eq (knBs.At (aux + 8#64))) by
              dsimp only [aux52]
              rw [eq_append_At aux (aad ++ pad3) knBs
                  (by rw [List.length_append, haadL, hpad3L, hknL]; decide),
                eq_append_At aux aad pad3 (by rw [haadL, hpad3L]; decide),
                haadL, List.length_append, haadL, hpad3L]]; fperm hm6P) fun m7 hm7 => ?_
      have hPad52 : aux + 52#64 =
          out_ws + BitVec.ofNat 64 (16 + innerLen + tls13RecordAes256OpenWipeBytes) := by
        rw [hauxDef, hoptDef]
        dsimp only [tls13RecordAes256OpenWipeBytes, AesGcm.aes256GcmOpenWorkBytes]
        rw [HmacHkdf.bv_add_ofNat_add, HmacHkdf.bv_add_ofNat_add, HmacHkdf.bv_add_ofNat_add,
          ← Nat.add_assoc]
      have hm7' : (Eq (maskedOut.At out_ws) ⋆
          (Eq ((List.replicate tls13RecordAes256OpenWipeBytes 0).At
            (out_ws + BitVec.ofNat 64 (16 + innerLen))) ⋆
          region (out_ws + BitVec.ofNat 64 (16 + innerLen + tls13RecordAes256OpenWipeBytes))
            12 ⋆ Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R)) m7 := by
        rw [← hPad52, show Eq ((List.replicate tls13RecordAes256OpenWipeBytes 0).At
              (out_ws + BitVec.ofNat 64 (16 + innerLen))) =
            (Eq ((List.replicate AesGcm.aes256GcmOpenWorkBytes 0).At
                (out_pt + BitVec.ofNat 64 innerLen)) ⋆
              Eq ((List.replicate 52 0).At aux)) by
          rw [show tls13RecordAes256OpenWipeBytes = AesGcm.aes256GcmOpenWorkBytes + 52 from rfl,
            HmacHkdf.rep_add_u8 AesGcm.aes256GcmOpenWorkBytes 52 0,
            eq_append_At (out_ws + BitVec.ofNat 64 (16 + innerLen)) _ _
              (by rw [List.length_replicate, List.length_replicate]; decide),
            List.length_replicate, hauxDef,
            show out_ws + BitVec.ofNat 64 (16 + innerLen) = out_pt + BitVec.ofNat 64 innerLen by
              rw [hoptDef]; exact (HmacHkdf.bv_add_ofNat_add out_ws 16 innerLen).symm,
            show BitVec.ofNat 64 AesGcm.aes256GcmOpenWorkBytes = 1200#64 from rfl]]; fperm hm7
      rw [wp_ret]
      exact recordOpen_finish
        (c := .aes256GcmSha384) (keys := ⟨keyIvBs.take 32, keyIvBs.drop 32⟩)
        (seq_num := seq_num) (recBs := recBs)
        (opened := opened) (okAead := opened.isSome) (ptOut := ptOut)
        (fun content ct m' hro hm' => by
          rw [hro] at hQ; exact hQ m' (by simpa only [sep_assoc] using hm'))
        (fun m' hro hm' => by
          rw [hro] at hQ; dsimp only at hQ; rw [hencRec, ite_eq_left hhdr] at hQ
          exact hQ m' (by simpa only [sep_assoc] using hm'))
        (by dsimp only [tls13RecordOpen, tls13AeadOpen]
            rw [ite_eq_right hopenBnd', hencRec, hhdr, beq_self_eq_true, ite_eq_left rfl,
              ite_eq_right (hctTagL.symm ▸ hNotLt16),
              show (recBs.drop 5).length - 16 = innerLen from hctTagL.symm ▸ hDropSub16]
            change (match opened with
              | some inner => tls13UnpadInnerPlaintext inner | none => none) = _
            cases opened <;> rfl)
        (by dsimp only [ptOut]; cases opened <;> simp)
        (by cases opened <;> simp)
        hptOutL hm7'
    · refine ⟨fun h => Bool.noConfusion ((decide_eq_false hhdr).symm.trans h), fun _ => ?_⟩
      let Ra := region out_ws 16 ⋆ region out_pt (innerLen + 1200) ⋆ region (aux + 5#64) 3 ⋆
        region (aux + 8#64) 32 ⋆ region (aux + 40#64) 12 ⋆ region (aux + 52#64) 12 ⋆
        Eq (keyIvBs.At key_iv) ⋆ Eq (recBs.At rec) ⋆ R
      refine stepGcmMemzero_wp hZero (bs := aad) (n := 5) (R := Ra)
        (by rw [haadL]; decide) haadL rfl
        (by rw [← hRecSplit] at hm1; fperm [bytes, aad, Ra] hm1) fun m2 hm2 => ?_
      rw [wp_ret]
      rw [show tls13RecordOpen .aes256GcmSha384 ⟨keyIvBs.take 32, keyIvBs.drop 32⟩
            (UInt64.ofBitVec seq_num) recBs = none by
        dsimp only [tls13RecordOpen]; rw [ite_eq_right hopenBnd', hencRec]
        simp only [aad, show (recBs.take 5 == aad) = false from
          Bool.eq_false_iff.mpr fun h => hhdr (eq_of_beq h),
          Bool.false_eq_true, ↓reduceIte]] at hQ
      dsimp only at hQ; rw [hencRec, ite_eq_right hhdr] at hQ
      refine hQ m2 ?_; rw [hspOut]; sep_frame [bytes, Ra] hm2 using [rep0_to_reg]
  · rw [ite_eq_right hnv] at hspec; exact hspec

/-- Complete functional contract environment for `tls13RecordAes256Mod` (`25` functions). -/
@[expose] public def tls13RecordAes256Env : Env :=
  tls13RecordAesEnvOf "tls13_record_seal_aes256" tls13RecordSealAes256Spec
    "tls13_record_open_aes256" tls13RecordOpenAes256Spec

/-- Closed `ModuleOk` certificate for all 25 functions in `tls13RecordAes256Mod` (`<= std3`). -/
public theorem tls13RecordAes256Mod_ok : ModuleOk tls13RecordAes256Env tls13RecordAes256Mod := by
  have href := aesGcmEnv_refines_recordAesOf (sealNm := "tls13_record_seal_aes256")
    (openNm := "tls13_record_open_aes256") (sealSpec := tls13RecordSealAes256Spec)
    (openSpec := tls13RecordOpenAes256Spec) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
  let lift {f : Sym} {as rs : List Ty} {S : Spec as rs} (hEq : AesGcm.aesGcmEnv f as rs = S) :
      ∀ xs m Q X, S xs m Q X → tls13RecordAes256Env f as rs xs m Q X :=
    fun xs m Q X h => href f as rs xs m Q X (hEq.symm ▸ h)
  refine Module.moduleOk_of_checkAcyclic tls13RecordAes256Mod_acyclic (fun fn h => by
      rcases List.mem_append.mp h with hA | hT
      · exact moduleOk_fn_wf AesGcm.aesGcmMod_ok hA
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl <;> first
          | exact tls13MakeNonce_wf | exact tls13BuildRecordAad_wf | exact tls13UnpadInnerCt_wf
          | exact tls13RecordSealAes256_wf | exact tls13RecordOpenAes256_wf)
    fun fn h xs m Q X hc => by
      rcases List.mem_append.mp h with hA | hT
      · refine moduleOk_fn_wp AesGcm.aesGcmMod_ok href hA (fun _ _ _ _ hsp => ?_) xs m Q X hc
        simp only [AesGcm.aesGcmFns, List.mem_cons, List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl
        · exact tls13MakeNonce_wp tls13RecordAes256Env xs m Q X hc
        · exact tls13BuildRecordAad_wp tls13RecordAes256Env xs m Q X hc
        · exact tls13UnpadInnerCt_wp tls13RecordAes256Env xs m Q X hc
        · exact tls13RecordSealAes256_wp _ (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
            (lift rfl) (lift rfl) xs m Q X hc
        · exact tls13RecordOpenAes256_wp _ (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (lift rfl)
            (fun _ _ _ _ h => h) (lift rfl) (lift rfl) xs m Q X hc

end LeanQbe.T.Examples.Crypto.Tls13
