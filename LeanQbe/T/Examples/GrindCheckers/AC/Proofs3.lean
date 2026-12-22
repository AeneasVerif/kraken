/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.AC.Program
import LeanQbe.T.Examples.GrindCheckers.AC.Proofs2
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.AC.Proofs3`: WP proofs for `ac_check_mode1`, `ac_check_bytes`, & `ModuleOk`

Completes the WP verification (`<= std3`) of `ac_module`:
`ac_check_mode1`, `ac_check_bytes`, `acEnv`, and `acModule_ok : ModuleOk acEnv ac_module`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.AC

open LeanQbe.T LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Arithmetic, BitVec, `sep`, & Head-Only WP Helpers -/

private theorem addr_mul4_imm (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 i * 4#64 = p + BitVec.ofNat 64 (i32.bytes * i) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]; rfl

private theorem toNat_shr2_nat (x : BitVec 64) : (x >>> (2 : Nat)).toNat = x.toNat / 4 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem toNat_shr4_nat (x : BitVec 64) : (x >>> (4 : Nat)).toNat = x.toNat / 16 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem toNat_mod16_of_and15 (x : BitVec 64) (h : x &&& 15#64 = 0#64) :
    x.toNat % 16 = 0 := by
  have h1 : (x &&& 15#64).toNat = 0 := congrArg BitVec.toNat h
  rw [LeanQbe.T.bv_toNat_and_two_pow_sub_one (k := 4)] at h1; exact h1

private theorem eq_mul_div {d n : Nat} (h : n % d = 0) : n = d * (n / d) := by
  have h1 := Nat.div_add_mod n d; rw [h, Nat.add_zero] at h1; exact h1.symm

private theorem bv64_add_u32_toNat (a : BitVec 64) (b : BitVec 32) (ha : a.toNat < 2 ^ 60) :
    (a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, setWidth64_toNat_32,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add ha b.isLt) (by decide))]

private theorem bytes32_len {xs : List (BitVec 32)} {bs : List UInt8}
    (hb : bytesOf (t := i32) xs = bs) : 4 * xs.length = bs.length := by
  have h := congrArg List.length hb; rw [bytesOf_length (t := i32) xs] at h; exact h

private theorem sep_r {A P Q : Mem 64 → Prop} {m : Mem 64}
    (f : ∀ {m}, P m → Q m) (h : (A ⋆ P) m) : (A ⋆ Q) m :=
  let ⟨m1, m2, hd, hu, h1, h2⟩ := sep_iff.mp h; sep_iff.mpr ⟨m1, m2, hd, hu, h1, f h2⟩

private theorem sep_pullA {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B) ⋆ C ⋆ D ⋆ E ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ R)) m :=
  sep_r sep4_1_back (sep2_1 (sep4_1 h))

private theorem sep_pushA {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ R)) m) : ((A ⋆ B) ⋆ C ⋆ D ⋆ E ⋆ R) m :=
  sep4_1_back (sep2_1_back (sep_r sep4_1 h))

private theorem wp_step_zext32_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (a, ())) k) m := by
  rw [wp_let_zext_eq]; exact hk

private theorem wp_jnz_eq32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {t e : Expr Val Cont rs}
    (ht : a.val = b.val → wp Γ Q X t m) (he : a.val ≠ b.val → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i32, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_eq_beq]
  exact ⟨fun h => ht (beq_iff_eq.mp h), fun h => he (beq_eq_false_iff_ne.mp h)⟩

private theorem wp_jnz_ne32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {t e : Expr Val Cont rs}
    (ht : a.val ≠ b.val → wp Γ Q X t m) (he : a.val = b.val → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i32 .bool rfl) (a, b, ()))
      fun p => .jnz (.var p.1) t e) m := by
  rw [wp_let_cmp_eq]; dsimp only [cast_eq, liftCmp, i32, Ty.hasFloat]
  rw [wp_jnz]; dsimp only [Arg.val]; rw [evalBits_ne_bne]
  exact ⟨fun h => ht (bne_iff_ne.mp h), fun h => he (bne_eq_false_iff_eq.mp h)⟩

private theorem wp_load32_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    {k : BitVec 32 → Expr Val Cont rs} (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.let_ (op2 (.mul i64) (.imm (BitVec.ofNat 64 i)) (.imm 4#64)) fun p1 =>
      .let_ (op2 (.add i64) (.var base) (.var p1.1)) fun p2 => .load i32 (.var p2.1) k) m :=
  wp_mul_add (wp_load_array i32_bytes_le_pow64 (addr_mul4_imm base i) hi hm hk)

private theorem mode1_finish_valid {ps : List (BitVec 32)}
    {va vb cur0 curF nb offs1 : List (BitVec 32)} {posEnd : Nat}
    (hps5 : 5 ≤ ps.length) (hpsLt : ps.length < 2 ^ 32)
    (hp0 : ps[0]? = some (BitVec.ofNat 32 acMagic)) (hp1 : ps[1]? = some 1#32)
    (hposR_lt : 5 + ps[4].toNat < ps.length)
    (hendB_le : 5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat ≤ ps.length)
    (hflA : rpnFlatRun (slice32 ps 5 ps[4].toNat) = some (1, va))
    (hflB : rpnFlatRun (slice32 ps (5 + ps[4].toNat + 1) ps[5 + ps[4].toNat].toNat) = some (1, vb))
    (hscanRel : ScanHypsRel ps (5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat)
      posEnd (offs1.take (ps.getD 3 0#32).toNat))
    (hnHypsOffs : (ps.getD 3 0#32).toNat ≤ offs1.length)
    (hnCur0 : NormRel ps[2] cur0 va)
    (hchain : ChainStepsRel ps (ps.getD 2 0#32) (offs1.take (ps.getD 3 0#32).toNat) cur0 curF)
    (hnB : NormRel ps[2] nb vb) (heqFinal : curF = nb) : AcMode1Valid ps := by
  have h2 : 2 < ps.length := Nat.lt_of_lt_of_le (by decide) hps5
  have h3 : 3 < ps.length := Nat.lt_of_lt_of_le (by decide) hps5
  have h4 : 4 < ps.length := Nat.lt_of_lt_of_le (by decide) hps5
  have hps2Get : ps.getD 2 0#32 = ps[2] := getD_eq_getElem _ _ 0#32 h2
  have hps3Get : ps.getD 3 0#32 = ps[3] := getD_eq_getElem _ _ 0#32 h3
  rw [hps2Get, hps3Get] at hchain; rw [hps3Get] at hscanRel hnHypsOffs
  exact ⟨hpsLt, hps5, by rw [hp0]; rfl, by rw [hp1]; rfl, ps[2], ps[3], va, vb, cur0, curF, nb,
    offs1.take ps[3].toNat, posEnd, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3,
    ⟨h4, Nat.le_of_lt hposR_lt, hflA⟩, ⟨h4, ⟨hposR_lt, hendB_le, hflB⟩, hposR_lt, hscanRel⟩,
    List.length_take_of_le hnHypsOffs, hnCur0, hchain, hnB, heqFinal⟩

/-! ## 2. `ac_check_mode1` WP Proof -/

private theorem ac_check_mode1_wp (Γ : Env)
    (hScan : Γ.Has "ac_scan_hyps" scanHypsSpec)
    (hFlat : Γ.Has "ac_flatten_rpn" flattenRpnSpec)
    (hNorm : Γ.Has "ac_norm_seq" normSeqSpec)
    (hStep : Γ.Has "ac_step_mode1" stepMode1Spec)
    (hSeqEq : Γ.Has "ac_seq_eq" seqEqSpec) :
    ∀ xs m Q X, mode1Spec xs m Q X → Func.wp Γ ac_check_mode1_body xs m Q X := by
  rintro ⟨(prob : BitVec 64), (pwords : BitVec 64), (cert : BitVec 64), (cwords : BitVec 64),
      (work : BitVec 64), (cap : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨ps, cs, s0, s1, s2, s3, R, hm, hpwords, hcwords, hps5, hpsLt, hcsLt,
      hs0, hs1, hs2, hs3, hcapLt, hp0, hp1, hQ⟩
  rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt,
    ← ptr_offs_eq work cap hcapLt] at hm
  have herr : ∀ (a' b' t' o' : List (BitVec 32)) (m' : Mem 64),
      a'.length = cap.toNat → b'.length = cap.toNat →
      t'.length = cap.toNat → o'.length = cap.toNat →
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆ array (t := i32) work a' ⋆
        array (t := i32) (work + cap * 4#64) b' ⋆ array (t := i32) (work + 2#64 * cap * 4#64) t' ⋆
        array (t := i32) (work + 3#64 * cap * 4#64) o' ⋆ R) m' → Q (0#64, ()) m' := by
    intro a' b' t' o' m' ha hb ht ho hm'
    rw [ptr_b_eq work cap hcapLt, ptr_tmp_eq work cap hcapLt, ptr_offs_eq work cap hcapLt] at hm'
    exact hQ 0#64 a' b' t' o' m' ha hb ht ho (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hpsLt60 : ps.length < 2 ^ 60 := Nat.lt_trans hpsLt (by decide)
  have hcap60 : cap.toNat < 2 ^ 60 := Nat.lt_trans hcapLt (by decide)
  have h2 : 2 < ps.length := Nat.lt_of_lt_of_le (by decide) hps5
  have h3 : 3 < ps.length := Nat.lt_of_lt_of_le (by decide) hps5
  have h4 : 4 < ps.length := Nat.lt_of_lt_of_le (by decide) hps5
  have hps3Get : ps.getD 3 0#32 = ps[3] := getD_eq_getElem _ _ 0#32 h3
  have herr0 := herr s0 s1 s2 s3 mem hs0 hs1 hs2 hs3 hm
  dsimp only [Func.wp, ac_check_mode1_body, op1, op2]
  refine wp_jnz_ult (fun _ => herr0) fun hcw1 => ?_
  have hcsPos : 0 < cs.length := hcwords ▸ hcw1
  refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_step_mul_i64 (wp_mul_add
    (wp_load32_imm 2 h2 (sep2_1 (sep5_1 hm))
    (wp_load32_imm 3 h3 (sep2_1 (sep5_1 hm)) (wp_step_zext32_64
    (wp_load32_imm 4 h4 (sep2_1 (sep5_1 hm)) (wp_step_zext32_64
    (wp_jnz_ugt (fun _ => herr0) fun _ => wp_step_add_i64
    (wp_jnz_uge (fun _ => herr0) fun hlhs_lt => ?_)))))))))))
  have hrhsPos : ((5 : BitVec 64) + BitVec.setWidth 64 ps[4]).toNat = 5 + ps[4].toNat :=
    bv64_add_u32_toNat 5#64 ps[4] (by decide)
  have hlhsLtP : 5 + ps[4].toNat < ps.length := hpwords ▸ hrhsPos ▸ hlhs_lt
  refine wp_step_add_i64 (wp_mul_add (wp_load_array i32_bytes_le_pow64 (Common.addr_mul4 prob _)
    (hrhsPos.symm ▸ hlhsLtP) (sep2_1 (sep5_1 hm)) (wp_step_zext32_64
    (wp_jnz_ugt (fun _ => herr0) fun _ => wp_step_add_i64 (wp_step_add_i64
      (wp_jnz_ugt (fun _ => herr0) fun hrhs_end_le => ?_))))))
  have hpeq5 : ps[((5 : BitVec 64) + BitVec.setWidth 64 ps[4]).toNat]'(hrhsPos.symm ▸ hlhsLtP) =
      ps[5 + ps[4].toNat]'hlhsLtP := by congr 1
  have hrhsPos1 : ((5 : BitVec 64) + BitVec.setWidth 64 ps[4] + (1 : BitVec 64)).toNat =
      5 + ps[4].toNat + 1 := by
    change (_ + 1#64).toNat = _
    rw [bv64_add1_lt60 (hrhsPos.symm ▸ Nat.lt_trans hlhsLtP hpsLt60), hrhsPos]
  have hhypsPos : ((5 : BitVec 64) + BitVec.setWidth 64 ps[4] + (1 : BitVec 64) +
      BitVec.setWidth 64 ps[5 + ps[4].toNat]).toNat =
      5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat := by
    rw [bv64_add_u32_toNat _ _ (hrhsPos1.symm ▸ Nat.lt_trans (Nat.succ_lt_succ hlhsLtP)
      (Nat.lt_trans (Nat.succ_lt_succ hpsLt) (by decide))), hrhsPos1]
  have hhypsLeP : 5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat ≤ ps.length := by
    dsimp only [Arg.val] at hrhs_end_le; rw [← hpwords, ← hhypsPos, ← hpeq5]; exact hrhs_end_le
  refine wp_step_add_i64 (wp_step_add_i64 (call_step hScan
    ⟨ps, s3, _, sep2_2_back (sep_r sep_pullA (sep5_5 hm)), hpwords, hs3.symm, hpsLt,
      hs3.symm ▸ hcap60, fun rScan offs1 ml1 hoffs1 hrScan01 hm1 hscanOk => ?_⟩))
  have hm1c := sep4_4_back (A := _ ⋆ _ ⋆ _) (sep_r sep_pushA (sep2_2 hm1))
  have hoffs1Len : offs1.length = cap.toNat := hoffs1.trans hs3
  refine wp_jnz_eq (fun _ => herr s0 s1 s2 offs1 ml1 hs0 hs1 hs2 hoffs1Len hm1c) fun hscan0 => ?_
  obtain ⟨hnHypsCap, posEnd, hscanRel⟩ := hscanOk (hrScan01.resolve_left hscan0)
  dsimp only [Arg.val] at hnHypsCap hscanRel
  rw [hpeq5, hhypsPos, setWidth64_toNat_32, ← hps3Get] at hscanRel
  rw [setWidth64_toNat_32, ← hps3Get] at hnHypsCap
  have hnHypsOffs : (ps.getD 3 0#32).toNat ≤ offs1.length := hoffs1.symm ▸ hnHypsCap
  refine call_step hFlat ⟨ps, s0, _, sep2_2_back (sep_r sep_pullA (sep5_2 hm1c)),
    by dsimp only [Arg.val]
       rw [show (5 : BitVec 64).toNat = 5 from rfl, setWidth64_toNat_32]
       exact Nat.le_of_lt hlhsLtP,
    Nat.zero_le _, hs0.symm ▸ Nat.le_refl _, hpsLt60, hs0.symm ▸ hcap60,
    fun curLen0 cur0 ml2 hcur0 hm2 hcur0Res => ?_⟩
  have hm2c :=
    sep4_1_back (sep2_2_back (sep_r (fun h => sep2_1_back (sep_r sep4_1 h)) (sep2_2 hm2)))
  have hcur0Len : cur0.length = cap.toNat := hcur0.trans hs0
  refine wp_jnz_eq (fun _ => herr cur0 s1 s2 offs1 ml2 hcur0Len hs1 hs2 hoffs1Len hm2c)
    fun hclFail => ?_
  obtain ⟨va, hcur0Gt, hcur0Le, hflA, hcur0Tk⟩ := hcur0Res hclFail
  dsimp only [Arg.val] at hcur0Gt hflA hcur0Tk
  rw [show (0 : BitVec 64).toNat = 0 from rfl] at hcur0Gt hcur0Tk
  rw [show (5 : BitVec 64).toNat = 5 from rfl, setWidth64_toNat_32] at hflA
  rw [List.take_zero, List.nil_append] at hcur0Tk
  refine call_step hNorm ⟨cur0, s2, _, sep2_2_back (sep_r sep4_2 (sep5_4 hm2c)), hcur0Gt,
    hcur0Len.symm ▸ hcur0Le, hs2.symm ▸ hcur0Le, hcur0Len.symm ▸ hcap60, hs2.symm ▸ hcap60,
    fun curLen1 cur1 tmp1 ml3 hcur1 htmp1 hcur1Ge hcur1Le hnCur0 hm3 => ?_⟩
  have hm3c := sep4_3_back (A := _ ⋆ _ ⋆ _) (sep_r sep4_2_back (sep2_2 hm3))
  dsimp only [Arg.val] at hnCur0; rw [hcur0Tk] at hnCur0
  have hcur1Len : cur1.length = cap.toNat := hcur1.trans hcur0Len
  have htmp1Len : tmp1.length = cap.toNat := htmp1.trans hs2
  clear hm hm1 hm1c hm2 hm2c hm3
  refine wp_load32_imm 0 hcsPos (sep2_2 (sep5_1 hm3c)) (wp_step_zext32_64 ?_)
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (curLen, cpos, s, ()) mlL => ∃ (curL candL tmpL : List (BitVec 32)),
      curL.length = cap.toNat ∧ candL.length = cap.toNat ∧ tmpL.length = cap.toNat ∧
      1 ≤ curLen.toNat ∧ curLen.toNat ≤ cap.toNat ∧
      ChainStepsRel ps (ps.getD 2 0#32) (offs1.take (ps.getD 3 0#32).toNat)
        (cur1.take curLen1.toNat) (curL.take curLen.toNat) ∧
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆ array (t := i32) work curL ⋆
        array (t := i32) (work + cap * 4#64) candL ⋆
        array (t := i32) (work + 2#64 * cap * 4#64) tmpL ⋆
        array (t := i32) (work + 3#64 * cap * 4#64) offs1 ⋆ R) mlL)
    (fun (_, _, s, ()) _ => cs[0].toNat - s.toNat)
    (fun _ hJL => by
      rw [wp_jump]; exact hJL (curLen1, 1#64, 0#64, ()) ml3
        ⟨cur1, s1, tmp1, hcur1Len, hs1, htmp1Len, hcur1Ge, Nat.le_trans hcur1Le hcur0Le,
          ChainStepsRel.refl, hm3c⟩)
    (fun _ (curLen, cpos, s, ()) mlL hiL ihL => ?_)
  rcases hiL with ⟨curL, candL, tmpL, hcurL, hcandL, htmpL, hcurGe, hcurLe, hchain, hmlL⟩
  clear hm3c
  have herrL := herr curL candL tmpL offs1 mlL hcurL hcandL htmpL hoffs1Len hmlL
  refine wp_jnz_ult (fun hsLtRaw => ?_) fun _ => ?_
  · refine wp_jnz_ugt (fun _ => herrL) fun hcpos_le =>
      wp_step_sub_i64 (wp_jnz_ult (fun _ => herrL) fun hcpos_rem4 => ?_)
    have hsLtNat : s.toNat < cs[0].toNat := by
      dsimp only [Arg.val] at hsLtRaw; rwa [setWidth64_toNat_32] at hsLtRaw
    have hcpos_le' : cpos.toNat ≤ cs.length := hcwords ▸ hcpos_le
    have hcpos4 : cpos.toNat + 4 ≤ cs.length := by
      dsimp only [Arg.val] at hcpos_le hcpos_rem4
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcpos_le), hcwords] at hcpos_rem4
      exact Nat.add_sub_of_le hcpos_le' ▸ Nat.add_le_add_left hcpos_rem4 cpos.toNat
    have hcpos2 : cpos.toNat + 2 < cs.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hcpos4
    have hcpos3 : cpos.toNat + 3 < cs.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hcpos4
    have hcpos60 : cpos.toNat + 3 < 2 ^ 60 := Nat.lt_trans hcpos3 (Nat.lt_trans hcsLt (by decide))
    refine wp_add_mul_add (wp_load_array i32_bytes_le_pow64
      (Common.addr_add_mul4 cert cpos 2#64 (Nat.lt_trans (Nat.lt_succ_self _) hcpos60))
      hcpos2 (sep2_2 (sep5_1 hmlL)) (wp_step_zext32_64
      (wp_add_mul_add (wp_load_array i32_bytes_le_pow64
        (Common.addr_add_mul4 cert cpos 3#64 hcpos60) hcpos3 (sep2_2 (sep5_1 hmlL))
        (wp_step_zext32_64 (wp_jnz_ugt (fun _ => herrL) fun _ =>
          wp_jnz_ugt (fun _ => herrL) fun _ =>
            wp_step_add_i64 (wp_step_add_i64 (wp_step_add_i64
              (wp_jnz_ugt (fun _ => herrL) fun hcend_le => ?_)))))))))
    have h4Eq : (cpos + 4#64).toNat = cpos.toNat + 4 :=
      bv64_add_toNat cpos 4#64 (Nat.lt_trans (Nat.lt_of_le_of_lt hcpos4 hcsLt) (by decide))
    have h4Pre : (cpos + 4#64 + BitVec.setWidth 64 cs[cpos.toNat + 2]).toNat =
        cpos.toNat + 4 + cs[cpos.toNat + 2].toNat := by
      rw [bv64_add_u32_toNat _ _ (h4Eq.symm ▸ Nat.lt_trans (Nat.lt_of_le_of_lt hcpos4 hcsLt)
        (by decide)), h4Eq]
    have h4PreSuf : (cpos + 4#64 + BitVec.setWidth 64 cs[cpos.toNat + 2] +
        BitVec.setWidth 64 cs[cpos.toNat + 3]).toNat =
        cpos.toNat + 4 + cs[cpos.toNat + 2].toNat + cs[cpos.toNat + 3].toNat := by
      have hlt59 : cpos.toNat + 4 + cs[cpos.toNat + 2].toNat < 2 ^ 60 :=
        Nat.lt_trans (Nat.add_lt_add (Nat.lt_of_le_of_lt hcpos4 hcsLt) cs[cpos.toNat + 2].isLt)
          (by decide)
      rw [bv64_add_u32_toNat _ _ (h4Pre.symm ▸ hlt59), h4Pre]
    have hcEnd : cpos.toNat + 4 + (cs.getD (cpos.toNat + 2) 0#32).toNat +
        (cs.getD (cpos.toNat + 3) 0#32).toNat ≤ cs.length := by
      dsimp only [Arg.val] at hcend_le
      rw [getD_eq_getElem _ _ 0#32 hcpos2, getD_eq_getElem _ _ 0#32 hcpos3, ← h4PreSuf, ← hcwords]
      exact hcend_le
    rw [ptr_b_eq work cap hcapLt, ptr_tmp_eq work cap hcapLt, ptr_offs_eq work cap hcapLt] at hmlL
    refine call_step hStep ⟨ps, cs, curL, candL, tmpL, offs1, _, posEnd, R, hmlL,
      hps5, hpsLt, hcsLt, hcurL, hcandL, htmpL, hoffs1Len, hcapLt, hcurGe, hcurLe, hnHypsOffs,
      hscanRel, hcpos3, hcEnd,
      fun curNext cur2 cand2 tmp2 mlS hcur2 hcand2 htmp2 hmS hstepRes => ?_⟩
    dsimp only [Arg.val] at hmS
    rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt,
      ← ptr_offs_eq work cap hcapLt] at hmS
    refine wp_jnz_eq (fun _ => herr cur2 cand2 tmp2 offs1 mlS hcur2 hcand2 htmp2 hoffs1Len hmS)
      fun hcn0 => ?_
    obtain ⟨hcn1, hcnCap, hchStep⟩ := hstepRes hcn0
    have hs1 : (s + 1#64).toNat = s.toNat + 1 :=
      bv64_add1_lt60 (Nat.lt_trans hsLtNat (Nat.lt_trans cs[0].isLt (by decide)))
    refine wp_step_add_i64 (wp_step_add_i64 (wp_step_add_i64 (wp_step_add_i64 ?_)))
    rw [wp_jump]; exact ihL (curNext, cpos + 4#64 + BitVec.setWidth 64 cs[cpos.toNat + 2] +
        BitVec.setWidth 64 cs[cpos.toNat + 3], s + 1#64, ()) mlS
      (by dsimp only; rw [hs1]; exact Nat.sub_succ_lt_self _ _ hsLtNat)
      ⟨cur2, cand2, tmp2, hcur2, hcand2, htmp2, hcn1, hcnCap, hchStep _ hchain, hmS⟩
  · refine wp_step_add_i64 (call_step hFlat
      ⟨ps, candL, _, sep2_2_back (sep_r sep_pullA (sep5_3 hmlL)),
      by dsimp only [Arg.val]; rw [hrhsPos1, setWidth64_toNat_32, hpeq5]; exact hhypsLeP,
      Nat.zero_le _, hcandL.symm ▸ Nat.le_refl _, hpsLt60, hcandL.symm ▸ hcap60,
      fun rlen0 candF1 mlF1 hcandF1 hmF1 hrlen0Res => ?_⟩)
    have hmF1c := sep4_2_back (A := _ ⋆ _ ⋆ _) (sep_r sep_pushA (sep2_2 hmF1))
    have hcandF1Len : candF1.length = cap.toNat := hcandF1.trans hcandL
    refine wp_jnz_eq (fun _ => herr curL candF1 tmpL offs1 mlF1 hcurL hcandF1Len htmpL hoffs1Len
      hmF1c) fun hrlFail => ?_
    obtain ⟨vb, hr0Gt, hr0Le, hflB', hcandF1Tk⟩ := hrlen0Res hrlFail
    dsimp only [Arg.val] at hr0Gt hflB' hcandF1Tk
    rw [show (0 : BitVec 64).toNat = 0 from rfl] at hr0Gt hcandF1Tk
    rw [hrhsPos1, setWidth64_toNat_32] at hflB'
    rw [List.take_zero, List.nil_append] at hcandF1Tk
    refine call_step hNorm ⟨candF1, tmpL, _, sep2_2_back (sep_r sep4_3 (sep5_4 hmF1c)), hr0Gt,
      hcandF1Len.symm ▸ hr0Le, htmpL.symm ▸ hr0Le, hcandF1Len.symm ▸ hcap60, htmpL.symm ▸ hcap60,
      fun rlen1 candF2 tmpF mlF2 hcandF2 htmpF _ hr1Le hnB hmF2 => ?_⟩
    have hmF2c := sep4_3_back (A := _ ⋆ _ ⋆ _) (sep_r sep4_3_back (sep2_2 hmF2))
    have hcandF2Len : candF2.length = cap.toNat := hcandF2.trans hcandF1Len
    have htmpFlen : tmpF.length = cap.toNat := htmpF.trans htmpL
    refine call_step hSeqEq ⟨curL, candF2, _, sep2_2_back (sep_r sep4_2 (sep5_3 hmF2c)),
      hcurL.symm ▸ hcurLe, hcandF2Len.symm ▸ Nat.le_trans hr1Le hr0Le, hcurL.symm ▸ hcap60,
      hcandF2Len.symm ▸ hcap60, fun rFinal hrF01 hrFinalEq => ?_⟩
    change (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆ array (t := i32) work curL ⋆
      array (t := i32) (work + cap * 4#64) candF2 ⋆
      array (t := i32) (work + 2#64 * cap * 4#64) tmpF ⋆
      array (t := i32) (work + 3#64 * cap * 4#64) offs1 ⋆ R) mlF2 at hmF2c
    rw [ptr_b_eq work cap hcapLt, ptr_tmp_eq work cap hcapLt, ptr_offs_eq work cap hcapLt] at hmF2c
    refine hQ rFinal curL candF2 tmpF offs1 mlF2 hcurL hcandF2Len htmpFlen hoffs1Len hrF01 hmF2c
      fun hr1 => ?_
    dsimp only [Arg.val] at hnB; rw [hcandF1Tk] at hnB
    exact mode1_finish_valid hps5 hpsLt hp0 hp1 hlhsLtP hhypsLeP hflA (hpeq5 ▸ hflB')
      hscanRel hnHypsOffs hnCur0 hchain hnB (hrFinalEq hr1)

/-! ## 3. `ac_check_bytes` WP Proof & `ModuleOk` -/

private theorem check_bytes_finish {prob cert work : BitVec 64} {capNat : Nat}
    {pb cb wb : List UInt8} {ps cs s0' s1' s2' s3' : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml : Mem 64} {r : BitVec 64} {Q : Post [i64]} {P : Prop}
    (hpsBytes : bytesOf (t := i32) ps = pb) (hcsBytes : bytesOf (t := i32) cs = cb)
    (hpbLt : pb.length < 2 ^ 60) (hcbLt : cb.length < 2 ^ 60)
    (hw16Eq : 16 * capNat = wb.length) (hcapLt58 : capNat < 2 ^ 58)
    (hs0' : s0'.length = capNat) (hs1' : s1'.length = capNat)
    (hs2' : s2'.length = capNat) (hs3' : s3'.length = capNat) (hr01 : r = 0#64 ∨ r = 1#64)
    (hmJoin : (array (t := i32) work s0' ⋆
      array (t := i32) (work + BitVec.ofNat 64 (4 * capNat)) s1' ⋆
      array (t := i32) (work + BitVec.ofNat 64 (8 * capNat)) s2' ⋆
      array (t := i32) (work + BitVec.ofNat 64 (12 * capNat)) s3' ⋆
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆ R)) ml)
    (hok : r = 1#64 → P)
    (hQ : ∀ (r : BitVec 64) (wb' : List UInt8) (mem' : Mem 64),
      wb'.length = wb.length → (r = 0#64 ∨ r = 1#64) →
      (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb' ⋆ R) mem' →
      (r = 1#64 → P) → Q (r, ()) mem') : Q (r, ()) ml := by
  have hp4 : 4 * ps.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_trans (bytes32_len hpsBytes ▸ hpbLt) (by decide))
  have hc4 : 4 * cs.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_trans (bytes32_len hcsBytes ▸ hcbLt) (by decide))
  have h16 : 16 * capNat ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hcapLt58 (by decide)) (by decide))
  rw [array32_eq_bytes prob ps hp4, hpsBytes, array32_eq_bytes cert cs hc4, hcsBytes] at hmJoin
  obtain ⟨wb', hwb'Len, hmBytes⟩ :=
    array32_join4_to_bytes work s0' s1' s2' s3' capNat hs0' hs1' hs2' hs3' h16 hmJoin
  exact hQ r wb' ml (hwb'Len.trans hw16Eq) hr01 (sep3_3_back hmBytes) hok

/-- `ac_check_bytes` satisfies `checkBytesSpec`. -/
public theorem ac_check_bytes_wp (Γ : Env)
    (hMode0 : Γ.Has "ac_check_mode0" mode0Spec)
    (hMode1 : Γ.Has "ac_check_mode1" mode1Spec) :
    ∀ xs m Q X, checkBytesSpec xs m Q X → Func.wp Γ ac_check_bytes_body xs m Q X := by
  rintro ⟨(prob : BitVec 64), (plen : BitVec 64), (cert : BitVec 64), (clen : BitVec 64),
      (work : BitVec 64), (wlen : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hplen, hclen, hwlen, hpbLt, hcbLt, hwbLt, hQ⟩
  have herr0 : Q (0#64, ()) mem :=
    hQ 0#64 wb mem rfl (Or.inl rfl) hm (fun h => absurd h (by decide))
  dsimp only [Func.wp, ac_check_bytes_body, op1, op2]
  refine wp_step_and_i64 (wp_jnz_ne (fun _ => herr0) fun hpA =>
    wp_step_and_i64 (wp_jnz_ne (fun _ => herr0) fun hcA =>
      wp_step_and_i64 (wp_jnz_ne (fun _ => herr0) fun hwA =>
        wp_step_lshr_i64 (wp_step_lshr_i64 (wp_step_lshr_i64
          (wp_jnz_ult (fun _ => herr0) fun hpSmall =>
            wp_jnz_ugt (fun _ => herr0) fun hpBig =>
              wp_jnz_ult (fun _ => herr0) fun _ => ?_))))))
  have hpDiv : pb.length = 4 * (plen >>> (2 : Nat)).toNat := by
    rw [toNat_shr2_nat, hplen]; exact eq_mul_div (hplen ▸ toNat_mod4_of_and3 plen hpA)
  have hcDiv : cb.length = 4 * (clen >>> (2 : Nat)).toNat := by
    rw [toNat_shr2_nat, hclen]; exact eq_mul_div (hclen ▸ toNat_mod4_of_and3 clen hcA)
  have hw16Eq : 16 * (wlen >>> (4 : Nat)).toNat = wb.length := by
    rw [toNat_shr4_nat, hwlen]; exact (eq_mul_div (hwlen ▸ toNat_mod16_of_and15 wlen hwA)).symm
  have hwDiv : wb.length = 4 * (4 * (wlen >>> (4 : Nat)).toNat) := by
    rw [← Nat.mul_assoc]; exact hw16Eq.symm
  obtain ⟨ps, hpsLen, hpsBytes⟩ := exists_words32 _ pb hpDiv
  obtain ⟨cs, hcsLen, hcsBytes⟩ := exists_words32 _ cb hcDiv
  obtain ⟨ws, hwsLen, hwsBytes⟩ := exists_words32 _ wb hwDiv
  have hle64 : ∀ {n}, n < 2 ^ 60 → n ≤ 2 ^ 64 := fun h => Nat.le_of_lt (Nat.lt_trans h (by decide))
  obtain ⟨s0, s1, s2, s3, hs0, hs1, hs2, hs3, hsplit⟩ := array32_split4 work ws
    (wlen >>> (4 : Nat)).toNat hwsLen (hle64 (hw16Eq ▸ hwbLt))
  rw [← hpsBytes, ← array32_eq_bytes prob ps (hle64 (hpsLen.symm ▸ hpDiv ▸ hpbLt)),
    ← hcsBytes, ← array32_eq_bytes cert cs (hle64 (hcsLen.symm ▸ hcDiv ▸ hcbLt)),
    ← hwsBytes, ← array32_eq_bytes work ws (hle64 (hwsLen.symm ▸ hwDiv ▸ hwbLt)), hsplit] at hm
  have hmSplit := sep5_1_back (sep2_1 (A := array (t := i32) prob ps ⋆ array (t := i32) cert cs) hm)
  have hcapLt58 : (wlen >>> (4 : Nat)).toNat < 2 ^ 58 := by
    rw [toNat_shr4_nat, hwlen]; exact Nat.div_lt_of_lt_mul (Nat.lt_trans hwbLt (by decide))
  have hcsLt58 : cs.length < 2 ^ 58 := by
    rw [hcsLen, toNat_shr2_nat, hclen]; exact Nat.div_lt_of_lt_mul hcbLt
  have hp5 : 5 ≤ ps.length := hpsLen.symm ▸ hpSmall
  have hpLt32 : ps.length < 2 ^ 32 := Nat.lt_of_le_of_lt (hpsLen.symm ▸ hpBig) (by decide)
  have h0 : 0 < ps.length := Nat.lt_of_lt_of_le (by decide) hp5
  have h1 : 1 < ps.length := Nat.lt_of_lt_of_le (by decide) hp5
  have h2 : 2 < ps.length := Nat.lt_of_lt_of_le (by decide) hp5
  have h3 : 3 < ps.length := Nat.lt_of_lt_of_le (by decide) hp5
  refine wp_load32_imm 0 h0 (sep2_1 (sep5_1 hmSplit)) (wp_jnz_ne32 (fun _ => herr0) fun hp0_eq =>
    wp_load32_imm 1 h1 (sep2_1 (sep5_1 hmSplit)) (wp_load32_imm 2 h2 (sep2_1 (sep5_1 hmSplit)) ?_))
  rw [wp_let_and_eq]; dsimp only [lift2, i32]
  refine wp_jnz_ne32 (fun _ => herr0) fun _ => ?_
  have hp0Opt : ps[0]? = some (BitVec.ofNat 32 acMagic) :=
    (List.getElem?_eq_getElem h0).trans (congrArg some hp0_eq)
  refine wp_jnz_eq32 (fun hmode0 => ?_) fun _ =>
    wp_jnz_eq32 (fun hmode1 => ?_) (fun _ => herr0)
  · refine wp_jnz_ne (fun _ => herr0) fun _ =>
      wp_load32_imm 3 h3 (sep2_1 (sep5_1 hmSplit)) (wp_jnz_ne32 (fun _ => herr0) fun hp3_eq0 => ?_)
    have hp1Opt0 : ps[1]? = some 0#32 := (List.getElem?_eq_getElem h1).trans (congrArg some hmode0)
    have hp3Opt0 : ps[3]? = some 0#32 := (List.getElem?_eq_getElem h3).trans (congrArg some hp3_eq0)
    exact call_step hMode0 ⟨ps, s0, s1, s2, s3, array (t := i32) cert cs ⋆ R,
      sep2_1 (sep2_2_back (sep_r sep5_1_back (sep2_2 (sep5_1 hmSplit)))),
      hpsLen.symm, hp5, hpLt32, hs0, hs1, hs2, hs3, hcapLt58, hp0Opt, hp1Opt0,
      List.getElem?_eq_getElem h2, hp3Opt0,
      fun r0 s0' s1' s2' s3' ml0 hs0' hs1' hs2' hs3' hr0_01 hm0 hvalid0 =>
        check_bytes_finish hpsBytes hcsBytes hpbLt hcbLt hw16Eq hcapLt58
          hs0' hs1' hs2' hs3' hr0_01 (sep_r sep2_1_back (sep2_1 (sep2_2_back (sep5_1 hm0))))
          (fun hr1 => ⟨ps, hpsBytes, Or.inl (hvalid0 hr1)⟩) hQ⟩
  · have hp1Opt1 : ps[1]? = some 1#32 := (List.getElem?_eq_getElem h1).trans (congrArg some hmode1)
    exact call_step hMode1 ⟨ps, cs, s0, s1, s2, s3, R, hmSplit, hpsLen.symm, hcsLen.symm, hp5,
      hpLt32, hcsLt58, hs0, hs1, hs2, hs3, hcapLt58, hp0Opt, hp1Opt1,
      fun r1 s0' s1' s2' s3' ml1 hs0' hs1' hs2' hs3' hr1_01 hm1 hvalid1 =>
        check_bytes_finish hpsBytes hcsBytes hpbLt hcbLt hw16Eq hcapLt58
          hs0' hs1' hs2' hs3' hr1_01 (sep2_1 (sep2_2_back (sep5_1 hm1)))
          (fun hr1 => ⟨ps, hpsBytes, Or.inr (hvalid1 hr1)⟩) hQ⟩

/-- Contract environment binding all 15 functions of `ac_module`. -/
@[expose] public def acEnv : Env
  | "ac_copy_u32", [.bits 64, .bits 64, .bits 64], [.bits 64] => copySpec
  | "ac_flatten_rpn",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => flattenRpnSpec
  | "ac_erase0", [.bits 64, .bits 64], [.bits 64] => erase0Spec
  | "ac_merge_run",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mergeRunSpec
  | "ac_merge_pass", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mergePassSpec
  | "ac_sort_u32", [.bits 64, .bits 64, .bits 64], [.bits 64] => sortSpec
  | "ac_erase_dup", [.bits 64, .bits 64], [.bits 64] => eraseDupSpec
  | "ac_norm_seq", [.bits 64, .bits 64, .bits 64, .bits 32], [.bits 64] => normSeqSpec
  | "ac_seq_eq", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => seqEqSpec
  | "ac_scan_hyps",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => scanHypsSpec
  | "ac_build_framed",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => buildFramedSpec
  | "ac_check_mode0",
      [.bits 64, .bits 64, .bits 32, .bits 64, .bits 64], [.bits 64] => mode0Spec
  | "ac_step_mode1",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => stepMode1Spec
  | "ac_check_mode1",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => mode1Spec
  | "ac_check_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => checkBytesSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem forall_cons {P : Fn → Prop} {a : Fn} {l : List Fn}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x :=
  fun _ hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (hl _)

private theorem forall_15 {x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Fn}
    (hx : x ∈ [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]) (P : Fn → Prop)
    (h1 : P a1) (h2 : P a2) (h3 : P a3) (h4 : P a4) (h5 : P a5) (h6 : P a6) (h7 : P a7)
    (h8 : P a8) (h9 : P a9) (h10 : P a10) (h11 : P a11) (h12 : P a12) (h13 : P a13) (h14 : P a14)
    (h15 : P a15) : P x :=
  forall_cons h1 (forall_cons h2 (forall_cons h3 (forall_cons h4 (forall_cons h5 (forall_cons h6
    (forall_cons h7 (forall_cons h8 (forall_cons h9 (forall_cons h10 (forall_cons h11
    (forall_cons h12 (forall_cons h13 (forall_cons h14 (fun _ h =>
      List.mem_singleton.mp h ▸ h15)))))))))))))) x hx

private theorem ac_module_acyclic : ac_module.checkAcyclic = true := by t_kernel_rfl

/-- Every function of `ac_module` is well formed and satisfies its contract. -/
public theorem acModule_ok : ModuleOk acEnv ac_module := by
  refine Module.moduleOk_of_checkAcyclic ac_module_acyclic (fun _ h => ?_) (fun _ h => ?_)
  · dsimp only [ac_module, ac_fns] at h
    exact forall_15 h (fun f => f.body.Wf) ac_copy_u32_wf ac_flatten_rpn_wf ac_erase0_wf
      ac_merge_run_wf ac_merge_pass_wf ac_sort_u32_wf ac_erase_dup_wf ac_norm_seq_wf ac_seq_eq_wf
      ac_scan_hyps_wf ac_build_framed_wf ac_check_mode0_wf ac_step_mode1_wf ac_check_mode1_wf
      ac_check_bytes_wf
  · let hId : ∀ {as bs : List Ty} {S : Spec as bs}, ∀ xs m Q X, S xs m Q X → S xs m Q X :=
      fun _ _ _ _ h => h
    dsimp only [ac_module, ac_fns] at h
    exact forall_15 h (fun f => ∀ xs m Q X,
        acEnv f.name f.as f.rs xs m Q X → Func.wp acEnv f.body xs m Q X)
      (ac_copy_u32_wp acEnv) (ac_flatten_rpn_wp acEnv) (ac_erase0_wp acEnv) (ac_merge_run_wp acEnv)
      (ac_merge_pass_wp acEnv hId) (ac_sort_u32_wp acEnv hId hId) (ac_erase_dup_wp acEnv)
      (ac_norm_seq_wp acEnv hId hId hId) (ac_seq_eq_wp acEnv) (ac_scan_hyps_wp acEnv)
      (ac_build_framed_wp acEnv hId) (ac_check_mode0_wp acEnv hId hId hId)
      (ac_step_mode1_wp acEnv hId hId hId) (ac_check_mode1_wp acEnv hId hId hId hId hId)
      (ac_check_bytes_wp acEnv hId hId)

end LeanQbe.T.Examples.GrindCheckers.AC
