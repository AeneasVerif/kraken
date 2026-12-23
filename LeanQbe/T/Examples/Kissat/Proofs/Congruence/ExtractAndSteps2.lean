/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractAndHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractAndSteps
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Subsequent-Candidate Step Proof (`Proofs.Congruence.ExtractAndSteps2`)

Small-footprint `O(1)` head-step proof (`0` `FullMem`, `0` `Proof.*`) for:
1. `ae_cinz_scan_k_wp` (private helper)
2. `ae_cinz_step_wp`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Watch

@[expose] public noncomputable def aeCinzScanKExpr {V : Ty → Type} {L : List Ty → Type}
    (ticks off64 wend64 tick_lim nlits : V i64) (not_lhs : V i32)
    (wstk lm wsort : V i64) (J8 : L [i64, i64, i32]) : Expr V L [i64] :=
  .group (sig := [[i64, i64, i32]]) (fun (J9, ()) =>
    .cons (fun (tki, (wi, (sc, ()))) => aeCmp64 .ult (.var wi) (.var wend64) fun hwi =>
      .jnz (.var hwi) (aeCmp64 .ult (.var tki) (.var tick_lim) fun htk => .jnz (.var htk) (
        aeLd32Idx wstk wi fun w0 => aeL2 (.add i64) (.var wi) (.imm (1 : BitVec 64)) fun w1 =>
        aeL2 (.add i64) (.var tki) (.imm (1 : BitVec 64)) fun t1 =>
        .group (sig := [[i64, i32]]) (fun (_J10, ()) => .cons (fun (wn, (sn', ())) =>
          .jump J9 (.var t1, (.var wn, (.var sn', ())))) .nil) fun (J10, ()) =>
        aeL2 (.and i32) (.var w0) (.imm (2147483648 : BitVec 32)) fun b =>
        aeCmp32 .ne (.var b) (.imm (0 : BitVec 32)) fun hb =>
        .jnz (.var hb) (
          aeL2 (.and i32) (.var w0) (.imm (2147483647 : BitVec 32)) fun ot =>
          .group (sig := [[i32]]) (fun (_J11, ()) =>
            .cons (fun (sn', ()) => .jump J10 (.var w1, (.var sn', ()))) .nil) fun (J11, ()) =>
          aeL1 (.zext 32 64) (.var ot) fun ot64 =>
            aeCmp64 .ult (.var ot64) (.var nlits) fun hol =>
          .jnz (.var hol) (aeCmp32 .ne (.var ot) (.var not_lhs) fun hne => .jnz (.var hne) (
            aeLd8 lm ot fun lmo => aeByteAndEq .eq lmo (5 : BitVec 32) (1 : BitVec 32) fun h5 =>
            .jnz (.var h5) (
              aeL1 (.zext 32 64) (.var ot) fun o64 =>
                aeL2 (.add i64) (.var lm) (.var o64) fun p =>
              aeLd8 lm ot fun lmo2 => aeL1 (.trunc 32 8) (.imm (4 : BitVec 32)) fun f4 =>
              aeL1 (.zext 8 32) (.var lmo2) fun b32 => aeL1 (.zext 8 32) (.var f4) fun f32 =>
              aeL2 (.or i32) (.var b32) (.var f32) fun o32 =>
                aeL1 (.trunc 32 8) (.var o32) fun v8 =>
              .store (t := i8) (.var v8) (.var p) (aeSt32 wsort sc (.var ot) (
                aeL2 (.add i32) (.var sc) (.imm (1 : BitVec 32)) fun sc1 =>
                  .jump J11 (.var sc1, ())))
            ) (.jump J11 (.var sc, ()))
          ) (.jump J11 (.var sc, ()))) (.jump J11 (.var sc, ()))
        ) (aeCmp64 .uge (.var w1) (.var wend64) fun hge => .jnz (.var hge)
          (.jump J8 (.var t1, (.var w1, (.var sc, ()))))
          (aeL2 (.add i64) (.var w1) (.imm (1 : BitVec 64)) fun w2 =>
            .jump J10 (.var w2, (.var sc, ()))))
      ) (.jump J8 (.var tki, (.var wi, (.var sc, ())))))
      (.jump J8 (.var tki, (.var wi, (.var sc, ()))))) .nil) fun (J9, ()) =>
  .jump J9 (.var ticks, (.var off64, (.imm (0 : BitVec 32), ())))

@[expose] public noncomputable def aeCinzStepExpr {V : Ty → Type} {L : List Ty → Type}
    (g_cur ticks : V i64) (sn lhs not_lhs : V i32) (nlits : V i64) (arity : V i32)
    (tick_lim : V i64) (usz : V i32) (scr base mclr wsort wvec wstk lm : V i64)
    (J6 : L [i64, i64, i32]) : Expr V L [i64] :=
  .group (sig := [[i64, i64, i32]]) (fun (_J7, ()) =>
    .cons (fun (gx, (tx, (sx, ()))) => .jump J6 (.var gx, (.var tx, (.var sx, ()))))
    .nil) fun (J7, ()) =>
  aeLd8 lm not_lhs fun b => aeByteAndEq .ne b (2 : BitVec 32) (0 : BitVec 32) fun hb2 =>
  .jnz (.var hb2) (
    aeLdWvec wvec not_lhs false fun off64 => aeLdWvec wvec not_lhs true fun wlen64 =>
    aeL2 (.add i64) (.var off64) (.var wlen64) fun wend64 =>
    .group (sig := [[i64, i64, i32]]) (fun (_J8, ()) =>
      .cons (fun (tkw, (_wp, (seen_n, ()))) =>
        .group (sig := [[i64]]) (fun (_J9, ()) =>
          .cons (fun (gn, ()) => .group (sig := [[i32, i32]]) (fun (J10, ()) =>
            .cons (fun (sw, (sr, ())) => aeCmp32 .ult (.var sr) (.var sn) fun hsr =>
              .jnz (.var hsr) (
                aeLd32 mclr sr fun sl =>
                .group (sig := [[i32]]) (fun (_J11, ()) => .cons (fun (sw', ()) =>
                  aeL2 (.add i32) (.var sr) (.imm (1 : BitVec 32)) fun sr1 =>
                  .jump J10 (.var sw', (.var sr1, ()))) .nil) fun (J11, ()) =>
                aeLd8 lm sl fun lms => aeByteAndEq .ne lms (4 : BitVec 32) (0 : BitVec 32)
                  fun hb4 => .jnz (.var hb4) (
                  aeSt32 mclr sw (.var sl) (aeL2 (.add i32) (.var sw) (.imm (1 : BitVec 32))
                    fun sw1 => .jump J11 (.var sw1, ()))
                ) (aeL1 (.zext 32 64) (.var sl) fun sl64 =>
                  aeL2 (.add i64) (.var lm) (.var sl64) fun p =>
                  aeL1 (.trunc 32 8) (.imm (1 : BitVec 32)) fun u1 =>
                  .store (t := i8) (.var u1) (.var p) (.jump J11 (.var sw, ())))
              ) (.group (sig := [[i32]]) (fun (J11, ()) => .cons (fun (sc, ()) =>
                aeCmp32 .ult (.var sc) (.var seen_n) fun hsc => .jnz (.var hsc) (
                  aeLd32 wsort sc fun sl =>
                  aeL1 (.zext 32 64) (.var sl) fun p_d =>
                    aeL2 (.add i64) (.var lm) (.var p_d) fun p =>
                  aeLd8 lm sl fun lms => aeL1 (.trunc 32 8) (.imm (3 : BitVec 32)) fun m3 =>
                  aeL1 (.zext 8 32) (.var lms) fun b32 => aeL1 (.zext 8 32) (.var m3) fun m32 =>
                  aeL2 (.and i32) (.var b32) (.var m32) fun a32 =>
                    aeL1 (.trunc 32 8) (.var a32) fun v8 =>
                  .store (t := i8) (.var v8) (.var p) (
                    aeL2 (.add i32) (.var sc) (.imm (1 : BitVec 32)) fun sc1 =>
                      .jump J11 (.var sc1, ()))
                ) (.jump J7 (.var gn, (.var tkw, (.var sw, ()))))) .nil) fun (J11, ()) =>
                .jump J11 (.imm (0 : BitVec 32), ()))
            ) .nil) fun (J10, ()) =>
              .jump J10 (.imm (0 : BitVec 32), (.imm (0 : BitVec 32), ()))) .nil) fun (J9, ()) =>
        aeCmp32 .eq (.var seen_n) (.var arity) fun heq => .jnz (.var heq)
          (aeEmitGateExpr g_cur lhs arity usz scr base J9) (.jump J9 (.var g_cur, ())))
      .nil) fun (J8, ()) =>
    aeCinzScanKExpr ticks off64 wend64 tick_lim nlits not_lhs wstk lm wsort J8
  ) (.jump J7 (.var g_cur, (.var ticks, (.var sn, ()))))

/-! ## 0. Pure Bounds, Separation & `O(1)` Head-Step Micro-Kit -/

private def aeScanKOuterInv (hp : BitVec 64) (F_cur : List (List Nat)) (h : FullHdr)
    (alen : Nat) (ar : List (BitVec 32)) (vs : ArrVals) (usz isel : Nat)
    (lhs : BitVec 32) (tmp mclr scr : List (BitVec 32)) (R : Mem 64 → Prop)
    (wend64 widx : BitVec 64) (seen_nc : BitVec 32) (mw : Mem 64) : Prop :=
  widx.toNat ≤ wend64.toNat ∧
  aeSliceOk F_cur h alen ar vs.watch_stk lhs widx wend64 ∧
  ∃ lmw wsortw, aeScanKInv hp F_cur h vs usz isel lhs tmp mclr scr R seen_nc lmw wsortw mw

private def aeSurvLoopInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (usz sn seen_n : Nat) (tmp wsortw scr3 : List (BitVec 32)) (R : Mem 64 → Prop)
    (sw : BitVec 32) (srn : Nat) (mk : Mem 64) : Prop :=
  srn ≤ sn ∧ sw.toNat ≤ srn ∧
  ∃ lmf mclrf, lmf.length = 2 * h.max_vars.toNat ∧ mclrf.length = h.max_vars.toNat ∧
    aeMarkInv h.max_vars.toNat vs.work_stk2 usz lmf ∧
    (∀ k, k < usz → (lmf[litNeg (vs.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) = 1#8) ∧
    (∀ l, l < 2 * h.max_vars.toNat → (lmf[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
      ∃ r, r < seen_n ∧ (wsortw[r]?.getD 0#32).toNat = l) ∧
    aeSurvOk vs.work_stk2 mclrf usz sw.toNat ∧
    (∀ r, srn ≤ r → r < sn → ∃ k, k < usz ∧
      (mclrf[r]?.getD 0#32).toNat = litNeg (vs.work_stk2[k]?.getD 0#32).toNat) ∧
    (Eq (h.At hp) ⋆ ae_mem h vs tmp mclrf wsortw scr3 lmf ⋆ R) mk

private def aeSeenClrInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (usz _sw seen_n : Nat) (tmp mclrf wsortw scr3 : List (BitVec 32)) (R : Mem 64 → Prop)
    (sc : BitVec 32) (mc : Mem 64) : Prop :=
  sc.toNat ≤ seen_n ∧
  ∃ lmc, lmc.length = 2 * h.max_vars.toNat ∧ aeMarkInv h.max_vars.toNat vs.work_stk2 usz lmc ∧
    (∀ k, k < usz → (lmc[litNeg (vs.work_stk2[k]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) = 1#8) ∧
    (∀ l, l < 2 * h.max_vars.toNat → (lmc[l]?.getD 0#8 &&& 4#8) ≠ 0#8 →
      ∃ r, sc.toNat ≤ r ∧ r < seen_n ∧ (wsortw[r]?.getD 0#32).toNat = l) ∧
    (Eq (h.At hp) ⋆ ae_mem h vs tmp mclrf wsortw scr3 lmc ⋆ R) mc

section Kit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
  {tmp mclr wsort scr : List (BitVec 32)} {lm : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}

private theorem ae2_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem ae2_add32_1 {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem ae2_addr4 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]; rfl)
private theorem ae2_addr8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [ae_bv32_zext64_toNat, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))])
private theorem ae2_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem ae2_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem ae2_mid_ld {A B C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B ⋆ C) m) (hl : ∀ {m1}, B m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  ae2_ld_l hm fun h1 => ae2_ld_l (sep_comm A B ▸ h1) hl
private theorem ae2_mid_st {A B B' C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B ⋆ C) m) (hs : ∀ {m1}, B m1 → storeOk m1 t a ∧ B' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A ⋆ B' ⋆ C) (storeMem m t a v) :=
  ae2_st_l hm fun h1 =>
    let ⟨hok, h'⟩ := ae2_st_l (sep_comm A B ▸ h1) hs; ⟨hok, sep_comm B' A ▸ h'⟩
private theorem ae2_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ hm)
private theorem ae2_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ hm); ⟨h1, sep_comm _ P ▸ h2⟩

private theorem ae2_ld_l3 {A B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B ⋆ C ⋆ D) m) (hl : ∀ {m1}, A m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v := ae2_ld_l hm fun h1 => ae2_ld_l h1 fun h2 => ae2_ld_l h2 hl
private theorem ae2_st_l3 {A A' B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B ⋆ C ⋆ D) m) (hs : ∀ {m1}, A m1 → storeOk m1 t a ∧ A' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A' ⋆ B ⋆ C ⋆ D) (storeMem m t a v) :=
  ae2_st_l hm fun h1 => ae2_st_l h1 fun h2 => ae2_st_l h2 hs
private theorem ae2_ld_wvec {i : Nat}
    (hm : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R) m) (hi : i < vs.watch_vec.length) :
    loadVal m i32 (h.watch_vec + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.watch_vec[i]'hi) :=
  ae2_mid_ld hm fun h0 => ae2_ld_l3 (ae_mem_eq_scan ▸ h0) fun h1 =>
    ae2_ld_l3 h1 fun h2 => ae2_ld_l h2 fun h3 => ae2_arr_r (by decide) hi h3
private theorem ae2_ld_wstk {i : Nat}
    (hm : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R) m) (hi : i < vs.watch_stk.length) :
    loadVal m i32 (h.watch_stk + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.watch_stk[i]'hi) :=
  ae2_mid_ld hm fun h0 => ae2_ld_l3 (ae_mem_eq_scan ▸ h0) fun h1 =>
    ae2_ld_l3 h1 fun h2 => ae2_arr_r (by decide) hi h2
private theorem ae2_ld_lm {i : Nat}
    (hm : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R) m) (hi : i < lm.length) :
    loadVal m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) = some (lm[i]'hi) :=
  ae2_mid_ld hm fun h0 => ae2_ld_l3 (ae_mem_eq_scan ▸ h0) fun h1 =>
    ae2_ld_l h1 fun h2 => ae2_ld_l h2 fun h3 => ae2_arr_r (by decide) hi h3
private theorem ae2_st_lm {i : Nat}
    (hm : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R) m) (hi : i < lm.length)
    (v : BitVec 8) : storeOk m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) ∧
    (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr (lm.set i v) ⋆ R)
      (storeMem m i8 (h.lit_mark + BitVec.ofNat 64 (i8.bytes * i)) v) :=
  ae2_mid_st hm fun h0 => by
    rw [ae_mem_eq_scan] at h0; unfold ae_scan_mem at h0
    exact And.imp_right (ae_mem_eq_scan.symm ▸ ·) <| ae2_st_l3 h0 fun h1 =>
      ae2_st_l h1 fun h2 => ae2_st_l h2 fun h3 => ae2_st_r (t := i8) v (by decide) hi h3
private theorem ae2_ld_mclr {i : Nat}
    (hm : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R) m) (hi : i < mclr.length) :
    loadVal m i32 (h.min_clr + BitVec.ofNat 64 (i32.bytes * i)) = some (mclr[i]'hi) :=
  ae2_mid_ld hm fun h0 => ae2_ld_l (ae_carve_sort ▸ h0) fun h1 => ae2_arr_r (by decide) hi h1
private theorem ae2_st_mclr {i : Nat}
    (hm : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R) m) (hi : i < mclr.length)
    (v : BitVec 32) : storeOk m i32 (h.min_clr + BitVec.ofNat 64 (i32.bytes * i)) ∧
    (Eq (h.At hp) ⋆ ae_mem h vs tmp (mclr.set i v) wsort scr lm ⋆ R)
      (storeMem m i32 (h.min_clr + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  ae2_mid_st hm fun h0 => by
    rw [ae_carve_sort] at h0; unfold ae_sort_mem at h0
    exact And.imp_right (ae_carve_sort.symm ▸ ·) <|
      ae2_st_l h0 fun h1 => ae2_st_r (t := i32) v (by decide) hi h1
private theorem ae2_ld_wsort {i : Nat}
    (hm : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R) m) (hi : i < wsort.length) :
    loadVal m i32 (h.wsort + BitVec.ofNat 64 (i32.bytes * i)) = some (wsort[i]'hi) :=
  ae2_mid_ld hm fun h0 => ae2_ld_l3 (ae_mem_eq_scan ▸ h0) fun h1 => ae2_arr_r (by decide) hi h1
private theorem ae2_st_wsort {i : Nat}
    (hm : (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr wsort scr lm ⋆ R) m) (hi : i < wsort.length)
    (v : BitVec 32) : storeOk m i32 (h.wsort + BitVec.ofNat 64 (i32.bytes * i)) ∧
    (Eq (h.At hp) ⋆ ae_mem h vs tmp mclr (wsort.set i v) scr lm ⋆ R)
      (storeMem m i32 (h.wsort + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  ae2_mid_st hm fun h0 => by
    rw [ae_mem_eq_scan] at h0; unfold ae_scan_mem at h0
    exact And.imp_right (ae_mem_eq_scan.symm ▸ ·) <|
      ae2_st_l3 h0 fun h1 => ae2_st_r (t := i32) v (by decide) hi h1
private theorem ae2_wp_ld32Idx {arr idx : BitVec 64} {v : BitVec 32}
    {k : BitVec 32 → Expr Val Cont [i64]}
    (hl : loadVal m i32 (arr + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (aeLd32Idx (V := Val) (L := Cont) arr idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl (ae2_addr4 arr idx ▸ hl) hk
private theorem ae2_wp_ld32 {arr : BitVec 64} {idx : BitVec 32} {v : BitVec 32}
    {k : BitVec 32 → Expr Val Cont [i64]}
    (hl : loadVal m i32 (arr + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (aeLd32 (V := Val) (L := Cont) arr idx k) m :=
  head_wp_zext rfl (by decide) <| ae2_wp_ld32Idx (ae_bv32_zext64_toNat idx ▸ hl) hk
private theorem ae2_wp_st32 {arr : BitVec 64} {idx : BitVec 32} {v : Arg Val i32} {val : BitVec 32}
    {k : Expr Val Cont [i64]} {P : Mem 64 → Prop} (hv : v.val = val)
    (hs : storeOk m i32 (arr + BitVec.ofNat 64 (i32.bytes * idx.toNat)) ∧
      P (storeMem m i32 (arr + BitVec.ofNat 64 (i32.bytes * idx.toNat)) val))
    (hk : ∀ m', P m' → wp Γ Q X k m') : wp Γ Q X (aeSt32 (V := Val) (L := Cont) arr idx v k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ⟨(ae2_addr4 arr (idx.setWidth 64)).symm ▸ (ae_bv32_zext64_toNat idx ▸ hs.1),
      hk _ (hv ▸ (ae2_addr4 arr (idx.setWidth 64)).symm ▸ (ae_bv32_zext64_toNat idx ▸ hs.2))⟩
private theorem ae2_wp_ld8 {arr : BitVec 64} {idx : BitVec 32} {v : BitVec 8}
    {k : BitVec 8 → Expr Val Cont [i64]}
    (hl : loadVal m i8 (arr + BitVec.ofNat 64 (i8.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (aeLd8 (V := Val) (L := Cont) arr idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_load rfl (ae2_addr8 arr idx ▸ hl) hk
private theorem ae2_wp_ldWvec {arr : BitVec 64} {sl : BitVec 32} {isLen : Bool} {v : BitVec 32}
    {k : BitVec 64 → Expr Val Cont [i64]}
    (hl : loadVal m i32 (arr + BitVec.ofNat 64 (i32.bytes *
      (if isLen then (sl.setWidth 64 <<< 1#64) + 1#64 else sl.setWidth 64 <<< 1#64).toNat)) =
      some v) (hk : wp Γ Q X (k (v.setWidth 64)) m) :
    wp Γ Q X (aeLdWvec (V := Val) (L := Cont) arr sl isLen k) m := by
  refine head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl rfl ?_
  cases isLen <;> dsimp only at hl ⊢
  · exact ae2_wp_ld32Idx hl (head_wp_zext rfl (by decide) hk)
  · exact head_wp_add rfl rfl <| ae2_wp_ld32Idx hl (head_wp_zext rfl (by decide) hk)
private theorem ae2_jnz_ult {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (.var va, (.var vb, ()))⟩ fun (c, ()) =>
      .jnz (.var c) e₁ e₂) m := head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
  (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ae2_jnz_uge {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .uge (.bits n) .bool rfl, (.var va, (.var vb, ()))⟩ fun (c, ()) =>
      .jnz (.var c) e₁ e₂) m := head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
  (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem ae2_jnz_eq {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (.var va, (.var vb, ()))⟩ fun (c, ()) =>
      .jnz (.var c) e₁ e₂) m := head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
  (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem ae2_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (a, (b, ()))⟩ fun (c, ()) =>
      .jnz (.var c) e₁ e₂) m := head_wp_cmp_ne ha hb <| head_wp_jnz rfl
  (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem ae2_jnz_bAnd {b : BitVec 8} {mask rhs : BitVec 32} {isNe : Bool}
    {e₁ e₂ : Expr Val Cont [i64]}
    (hT : (if isNe then (b.setWidth 32 &&& (mask.setWidth 8).setWidth 32) ≠
        (rhs.setWidth 8).setWidth 32 else (b.setWidth 32 &&& (mask.setWidth 8).setWidth 32) =
        (rhs.setWidth 8).setWidth 32) → wp Γ Q X e₁ m)
    (hF : (if isNe then (b.setWidth 32 &&& (mask.setWidth 8).setWidth 32) =
        (rhs.setWidth 8).setWidth 32 else (b.setWidth 32 &&& (mask.setWidth 8).setWidth 32) ≠
        (rhs.setWidth 8).setWidth 32) → wp Γ Q X e₂ m) :
    wp Γ Q X (aeByteAndEq (V := Val) (L := Cont) (if isNe then .ne else .eq) b mask rhs fun h =>
      .jnz (.var h) e₁ e₂) m := by
  refine head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_zext rfl (by decide) <| head_wp_and rfl rfl <|
    head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) ?_
  cases isNe <;> dsimp only at hT hF ⊢
  · exact ae2_jnz_eq hT hF
  · exact ae2_jnz_ne rfl rfl hT hF
private theorem ae2_bv8_or4 (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x ||| ((4#32).setWidth 8).setWidth 32) = x ||| 4#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i; simp
private theorem ae2_bv8_and3 (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x &&& ((3#32).setWidth 8).setWidth 32) = x &&& 3#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i; simp
private theorem ae2_bv8_and4_eq0 {x : BitVec 8}
    (h : (x.setWidth 32 &&& ((4#32).setWidth 8).setWidth 32) = ((0#32).setWidth 8).setWidth 32) :
    (x &&& 4#8) = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  have hi := congrArg (fun v => v.getLsbD i) h
  by_cases hlt : i < 8
  · simp [hlt] at hi ⊢; exact hi (Nat.lt_trans hlt (by decide))
  · simp [hlt]

end Kit

/-! ## 1. Subsequent-Candidate Step Proof (`ae_cinz_step_wp`) -/

public theorem ae_cinz_step_wp {Γ : Env} {maxA : Nat} {hp : BitVec 64} {F_cur : List (List Nat)}
    {h : FullHdr} {alen : Nat} {ar : List (BitVec 32)} {vs : ArrVals} {usz : BitVec 32}
    {g_len g_cap tick_lim g_cur ticks : BitVec 64} {sn lhs : BitVec 32} {isel : Nat}
    {tmpi mclri wsorti scri : List (BitVec 32)} {lmi : List (BitVec 8)} {R : Mem 64 → Prop}
    {mi : Mem 64} {J6 : Cont [i64, i64, i32]}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hwb : WatchHdrBounds h) (hcb : CongCapBounds h) (hlen : ArrLensOk h congExtractAndArrs vs)
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat alen h.wlen.toNat h.dense_mode
      ar vs.watch_vec vs.watch_stk)
    (husz3 : 3 ≤ usz.toNat) (husz_maxA : usz.toNat - 1 ≤ maxA) (hmaxA : maxA ≤ congAndArityMax)
    (husz_cv : usz.toNat ≤ h.cur_vars.toNat) (_hg_le : g_len.toNat ≤ g_cap.toNat)
    (hg_cap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hws2_nd : ∀ j, j < usz.toNat → ∀ j2, j2 < usz.toNat → j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    (hws2_lt : ∀ i, i < usz.toNat → (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      (List.map (fun j => (vs.work_stk2[j]?.getD 0#32).toNat) (List.range usz.toNat))))
    (hisel_lt : isel < usz.toNat) (hisel_cv : isel < vs.work_stk2.length)
    (hlhs_ws : lhs = vs.work_stk2[isel]'hisel_cv)
    (hg_c1 : g_len.toNat ≤ g_cur.toNat) (hg_c2 : g_cur.toNat ≤ g_cap.toNat)
    (hg_room : g_cur.toNat + 2 + (usz.toNat - 1) ≤ g_cap.toNat)
    (hsn_le : sn.toNat ≤ usz.toNat - 1) (_hti : tmpi.length = h.max_vars.toNat)
    (hlmi : lmi.length = 2 * h.max_vars.toNat) (hmci : mclri.length = h.max_vars.toNat)
    (hwsi : wsorti.length = 2 * h.max_vars.toNat) (hscri : scri.length = h.scratch_cap.toNat)
    (hprei : ∀ idx, idx < g_len.toNat → scri[idx]? = vs.scratch_buf[idx]?)
    (hhii : ∀ idx, g_cap.toNat ≤ idx → scri[idx]? = vs.scratch_buf[idx]?)
    (hseqi : CongGateSeqOk maxA F_cur h.cur_vars.toNat scri g_cur.toNat 0)
    (hbi : aeBit0Ok h.max_vars.toNat vs.work_stk2 usz.toNat lmi)
    (hsurvi : aeSurvOk vs.work_stk2 mclri usz.toNat sn.toNat)
    (hmi : (Eq (h.At hp) ⋆ ae_mem h vs tmpi mclri wsorti scri lmi ⋆ R) mi)
    (hJ6 : ∀ g_nx tk_nx sn_nx mn,
      aeCiNextInv maxA hp F_cur h vs usz.toNat g_len g_cap tmpi R g_nx sn_nx mn →
      wp Γ Q X (.jump J6 (.var g_nx, (.var tk_nx, (.var sn_nx, ())))) mn) :
    wp Γ Q X (aeCinzStepExpr (V := Val) (L := Cont) g_cur ticks sn lhs (lhs ^^^ 1#32)
      (BitVec.ofNat 64 h.cur_vars.toNat <<< 1#64) (usz - 1#32) tick_lim usz
      h.scratch_buf h.work_stk2 h.min_clr h.wsort h.watch_vec h.watch_stk h.lit_mark J6) mi := by
  have hmxs := hwb.max_vars_lt; have hwc := hwb.wcap_lt
  unfold dimacsBound at hmxs hwc
  have hcv_le := hwb.cur_vars_le
  have hmv30 : h.max_vars.toNat < 2 ^ 30 := Nat.lt_trans hmxs (by decide)
  have hwvl : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hwsl : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have husz_mv : usz.toNat ≤ h.max_vars.toNat := Nat.le_trans husz_cv hcv_le
  have husz_u31 : usz.toNat < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (Nat.le_trans husz_mv (Nat.le_of_lt hmv30)) (by decide)
  let not_lhs := lhs ^^^ 1#32
  have hlhs_lt : lhs.toNat < 2 * h.cur_vars.toNat := by
    rw [hlhs_ws]; have q := hws2_lt isel hisel_lt
    rwa [List.getElem?_eq_getElem hisel_cv, Option.getD_some] at q
  have hnl_lt : not_lhs.toNat < 2 * h.cur_vars.toNat := ae_not_lt hlhs_lt
  have hnl_lm : not_lhs.toNat < lmi.length :=
    hlmi.symm ▸ Nat.lt_of_lt_of_le hnl_lt (Nat.mul_le_mul_left 2 hcv_le)
  have hnl_2mv : not_lhs.toNat < 2 * h.max_vars.toNat := hlmi ▸ hnl_lm
  have h2nl_lt : 2 * not_lhs.toNat + 1 < 4 * h.max_vars.toNat := by
    have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hnl_2mv)
    rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
  have h4mv_64 : 4 * h.max_vars.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv30 (by decide)) (by decide)
  have hnl_i0 : ((not_lhs.setWidth 64) <<< 1#64).toNat = 2 * not_lhs.toNat := by
    change ((not_lhs.setWidth 64) <<< (1 : Nat)).toNat = 2 * not_lhs.toNat
    have hlt64 : 2 * not_lhs.toNat < 2 ^ 64 :=
      Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans h2nl_lt h4mv_64)
    rw [ae_bv64_shl1_nat_eq (ae_bv32_zext64_toNat not_lhs ▸ hlt64), ae_bv32_zext64_toNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hnl_i1 : (((not_lhs.setWidth 64) <<< 1#64) + 1#64).toNat = 2 * not_lhs.toNat + 1 := by
    rw [ae2_add64 (by rw [hnl_i0]; exact Nat.lt_trans h2nl_lt h4mv_64), hnl_i0]; rfl
  have hnl_w0 : ((not_lhs.setWidth 64) <<< 1#64).toNat < vs.watch_vec.length :=
    hnl_i0.symm ▸ hwvl.symm ▸ Nat.lt_trans (Nat.lt_succ_self _) h2nl_lt
  have hnl_w1 : (((not_lhs.setWidth 64) <<< 1#64) + 1#64).toNat < vs.watch_vec.length :=
    hnl_i1.symm ▸ hwvl.symm ▸ h2nl_lt
  obtain ⟨hw_ub, hw_sl⟩ := ae_mode_slices hwb hwt hnl_lt
  let off64 := BitVec.setWidth 64 (vs.watch_vec[((not_lhs.setWidth 64) <<< 1#64).toNat]'hnl_w0)
  let wend64 := off64 +
    BitVec.setWidth 64 (vs.watch_vec[((not_lhs.setWidth 64) <<< 1#64 + 1#64).toNat]'hnl_w1)
  have hoff_nat : off64.toNat = watchOff vs.watch_vec not_lhs.toNat := ae_wvec_off hnl_i0 hnl_w0
  have hwend_nat : wend64.toNat = watchOff vs.watch_vec not_lhs.toNat +
      watchSize vs.watch_vec not_lhs.toNat := by
    have hlo : off64.toNat + (BitVec.setWidth 64
        (vs.watch_vec[((not_lhs.setWidth 64) <<< 1#64 + 1#64).toNat]'hnl_w1)).toNat =
        watchOff vs.watch_vec not_lhs.toNat + watchSize vs.watch_vec not_lhs.toNat := by
      dsimp only [off64]
      rw [ae_bv32_zext64_toNat, ae_bv32_zext64_toNat, ae_wvec_add_toNat hnl_i0 hnl_i1 hnl_w0 hnl_w1]
    dsimp only [wend64]
    rw [ae2_add64 (hlo.symm ▸ Nat.lt_of_le_of_lt hw_ub (Nat.lt_trans hwc (by decide)))]; exact hlo
  have hwend_bd : wend64.toNat ≤ h.wcap.toNat := hwend_nat ▸ hw_ub
  have hslice_init : aeSliceOk F_cur h alen ar vs.watch_stk not_lhs off64 wend64 := by
    simpa only [aeSliceOk, hoff_nat, hwend_nat, Nat.add_sub_cancel_left] using hw_sl
  have hnlits_eq : (BitVec.ofNat 64 h.cur_vars.toNat <<< 1#64).toNat = 2 * h.cur_vars.toNat := by
    have h2cv64 : 2 * h.cur_vars.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcv_le)
        (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv30 (by decide)) (by decide))
    have hc64 : (BitVec.ofNat 64 h.cur_vars.toNat).toNat = h.cur_vars.toNat :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h2cv64)
    change (BitVec.ofNat 64 h.cur_vars.toNat <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat
    rw [ae_bv64_shl1_nat_eq (hc64.symm ▸ h2cv64), hc64, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h2cv64]
  have hsn_mv : sn.toNat ≤ h.max_vars.toNat :=
    Nat.le_trans hsn_le (Nat.le_trans (Nat.sub_le _ _) husz_mv)
  dsimp only [aeCinzStepExpr]
  refine wp_join_group (ts := [i64, i64, i32]) (fun x mn =>
      aeCiNextInv maxA hp F_cur h vs usz.toNat g_len g_cap tmpi R x.1 x.2.2.1 mn) ?_ ?_
  · rintro _ ⟨g_nx, tk_nx, sn_nx, ⟨⟩⟩ mn hinv
    rw [Blocks.get_here]; exact hJ6 g_nx tk_nx sn_nx mn hinv
  · intro _ hJ7
    refine ae2_wp_ld8 (ae2_ld_lm hmi hnl_lm) <| ae2_jnz_bAnd (isNe := true) (fun _ => ?_) (fun _ =>
      head_wp_jump rfl rfl (hJ7 _ _ ⟨hg_c1, hg_c2, hsn_le, lmi, mclri, wsorti, scri,
        hlmi, hmci, hwsi, hscri, hprei, hhii, hseqi, hbi, hsurvi, hmi⟩))
    refine ae2_wp_ldWvec (isLen := false) (ae2_ld_wvec hmi hnl_w0) <|
      ae2_wp_ldWvec (isLen := true) (ae2_ld_wvec hmi hnl_w1) <| head_wp_add rfl rfl ?_
    refine wp_join_group (ts := [i64, i64, i32]) (fun x mw =>
        x.2.2.1.toNat ≤ usz.toNat - 1 ∧ ∃ lmw wsortw,
          aeScanKInv hp F_cur h vs usz.toNat isel not_lhs tmpi mclri scri R x.2.2.1 lmw
            wsortw mw) ?_ ?_
    · rintro _ ⟨tkw, _, seen_n, ⟨⟩⟩ mw ⟨hsnw_le, lmw, wsortw, hlwm, hws_w, hmkw, hb0w,
          hb4w, hseen_ok, hcntw, hentw, hmw⟩
      rw [Blocks.get_here]; dsimp only
      refine wp_join_group (ts := [i64]) (fun x mg =>
          aeEmitPost maxA hp F_cur h vs g_len g_cap tmpi lmw mclri wsortw R x.1 mg) ?_ ?_
      · rintro _ ⟨g_nx, ⟨⟩⟩ mg ⟨hgna, hgnb, scr3, hscr3, hpre3, hhi3, hseq3, hmg⟩
        rw [Blocks.get_here]; dsimp only
        refine wp_loop_inv (ts := [i32, i32]) (fun x mk =>
            aeSurvLoopInv hp h vs usz.toNat sn.toNat seen_n.toNat tmpi wsortw scr3 R
              x.1 x.2.1.toNat mk) (fun x _ => sn.toNat - x.2.1.toNat) ?_ ?_
        · intro _ hJf
          exact head_wp_jump rfl rfl (hJf _ _ ⟨Nat.zero_le _, Nat.zero_le _, lmw, mclri, hlwm,
            hmci, hmkw, hb0w, hb4w, fun _ h => absurd h (Nat.not_lt_zero _),
            fun _ _ hr => hsurvi _ hr, hmg⟩)
        · rintro _ ⟨sw, sr, ⟨⟩⟩ mk ⟨hsr_le, hsw_le, lmf, mclrf, hlmf, hmcf, hmkf,
              hb0f, hb4f, hsvf, htailf, hmkf_m⟩ ihf
          rw [Blocks.get_here]; dsimp only
          refine ae2_jnz_ult (fun hsr_lt => ?_) (fun _ => ?_)
          · obtain ⟨hsl_ok, htail_nx, hsv_nx⟩ :=
              ae_surv_step hsr_lt hsw_le hsn_mv hmcf hsvf htailf
            have hsr_mc : sr.toNat < mclrf.length := hmcf.symm ▸ Nat.lt_of_lt_of_le hsr_lt hsn_mv
            have hsl_lm : (mclrf[sr.toNat]'hsr_mc).toNat < lmf.length := by
              rcases hsl_ok with ⟨k, hk, hsk⟩
              have hlt := ae_not_lt (hws2_lt k hk); rw [cg_bv32_xor1_eq_litNeg] at hlt
              exact hlmf.symm ▸ hsk.symm ▸ Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left 2 hcv_le)
            have hsr1 : (sr + 1#32).toNat = sr.toNat + 1 :=
              ae2_add32_1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hsr_lt) sn.isLt)
            refine ae2_wp_ld32 (ae2_ld_mclr hmkf_m hsr_mc) ?_
            refine wp_join_group (ts := [i32]) (fun x mk' =>
                aeSurvLoopInv hp h vs usz.toNat sn.toNat seen_n.toNat tmpi wsortw scr3 R
                  x.1 (sr.toNat + 1) mk') ?_ ?_
            · rintro _ ⟨sw', ⟨⟩⟩ mk' hinv'
              rw [Blocks.get_here]; dsimp only
              exact head_wp_add rfl rfl <| head_wp_jump rfl rfl
                (ihf _ _ (hsr1 ▸ Nat.sub_lt_sub_left hsr_lt (Nat.lt_succ_self _)) (hsr1 ▸ hinv'))
            · intro _ hJs
              refine ae2_wp_ld8 (ae2_ld_lm hmkf_m hsl_lm) <|
                ae2_jnz_bAnd (isNe := true) (fun _ => ?_) (fun hc0 => ?_)
              · have hsw_mc : sw.toNat < mclrf.length := Nat.lt_of_le_of_lt hsw_le hsr_mc
                have hsw1 : (sw + 1#32).toNat = sw.toNat + 1 :=
                  ae2_add32_1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt
                    (Nat.lt_of_le_of_lt hsw_le hsr_lt)) sn.isLt)
                exact ae2_wp_st32 rfl (ae2_st_mclr hmkf_m hsw_mc _) fun m1 hm1 =>
                  head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJs _ _
                    ⟨Nat.succ_le_of_lt hsr_lt, hsw1 ▸ Nat.succ_le_succ hsw_le, lmf, _, hlmf,
                      by simp [hmcf], hmkf, hb0f, hb4f, hsw1 ▸ hsv_nx, htail_nx, hm1⟩)
              · obtain ⟨hmkf', hb0f', hb4f'⟩ := ae_surv_else_ok hlmf hmkf hb0f hb4f
                  hsl_ok hsl_lm (ae2_bv8_and4_eq0 hc0)
                exact head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
                  head_wp_trunc_lit (by decide) rfl <|
                  head_wp_store rfl (ae2_addr8 h.lit_mark _) (ae2_st_lm hmkf_m hsl_lm 1#8)
                    fun m1 hm1 => head_wp_jump rfl rfl (hJs _ _
                      ⟨Nat.succ_le_of_lt hsr_lt, Nat.le_trans hsw_le (Nat.le_succ _), _, mclrf,
                        by simp [hlmf], hmcf, hmkf', hb0f', hb4f', hsvf,
                        fun r hr1 hr2 => htailf r (Nat.le_trans (Nat.le_succ _) hr1) hr2, hm1⟩)
          · have hsw_le' : sw.toNat ≤ usz.toNat - 1 :=
              Nat.le_trans hsw_le (Nat.le_trans hsr_le hsn_le)
            refine wp_loop_inv (ts := [i32]) (fun x mc =>
                aeSeenClrInv hp h vs usz.toNat sw.toNat seen_n.toNat tmpi mclrf wsortw
                  scr3 R x.1 mc) (fun x _ => seen_n.toNat - x.1.toNat) ?_ ?_
            · intro _ hJs
              exact head_wp_jump rfl rfl (hJs _ _ ⟨Nat.zero_le _, lmf, hlmf, hmkf, hb0f,
                fun l hl hne => let ⟨r, hr, hgr⟩ := hb4f l hl hne; ⟨r, Nat.zero_le _, hr, hgr⟩,
                hmkf_m⟩)
            · rintro _ ⟨sc, ⟨⟩⟩ mc ⟨hsc_le, lmc, hlmc, hmkc, hb0c, hb4c, hmc⟩ ihs
              rw [Blocks.get_here]; dsimp only
              refine ae2_jnz_ult (fun hsc_lt => ?_) (fun hsc_ge => ?_)
              · have hsc_ws : sc.toNat < wsortw.length :=
                  hws_w.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hsc_lt hsnw_le)
                    (Nat.le_trans (Nat.le_trans (Nat.sub_le _ _) husz_mv)
                      (Nat.le_mul_of_pos_left _ (by decide)))
                have hsl_seen := hseen_ok sc.toNat hsc_lt
                rw [List.getElem?_eq_getElem hsc_ws, Option.getD_some] at hsl_seen
                have hsl_lm : (wsortw[sc.toNat]'hsc_ws).toNat < lmc.length := by
                  rcases hsl_seen with ⟨k, hk, hsk⟩
                  have hlt := ae_not_lt (hws2_lt k hk); rw [cg_bv32_xor1_eq_litNeg] at hlt
                  exact hlmc.symm ▸ hsk.symm ▸ Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left 2 hcv_le)
                have hsc1 : (sc + 1#32).toNat = sc.toNat + 1 :=
                  ae2_add32_1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hsc_lt) seen_n.isLt)
                obtain ⟨hmkc', hb0c', hb4c'⟩ := ae_seen_clr_step hlmc hmkc hb0c hb4c hsl_seen
                  hsl_lm (by rw [List.getElem?_eq_getElem hsc_ws, Option.getD_some])
                exact ae2_wp_ld32 (ae2_ld_wsort hmc hsc_ws) <|
                  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
                  ae2_wp_ld8 (ae2_ld_lm hmc hsl_lm) <| head_wp_trunc rfl (by decide) <|
                  head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
                  head_wp_and rfl rfl <| head_wp_trunc rfl (by decide) <|
                  head_wp_store (ae2_bv8_and3 _) (ae2_addr8 h.lit_mark _)
                    (ae2_st_lm hmc hsl_lm _) fun m1 hm1 => head_wp_add rfl rfl <|
                    head_wp_jump rfl rfl (ihs _ _
                      (hsc1 ▸ Nat.sub_lt_sub_left hsc_lt (Nat.lt_succ_self _))
                      ⟨hsc1 ▸ Nat.succ_le_of_lt hsc_lt, _, by simp [hlmc], hmkc', hb0c',
                        hsc1 ▸ hb4c', hm1⟩)
              · have hb4_all : ∀ l, l < 2 * h.max_vars.toNat →
                    (lmc[l]?.getD 0#8 &&& 4#8) = 0#8 := fun l hl =>
                  Classical.byContradiction fun hne =>
                    let ⟨_, hr1, hr2, _⟩ := hb4c l hl hne
                    Nat.not_lt_of_le (Nat.le_trans hsc_ge hr1) hr2
                exact head_wp_jump rfl rfl (hJ7 _ _ ⟨hgna, hgnb, hsw_le', lmc, mclrf, wsortw, scr3,
                  hlmc, hmcf, hws_w, hscr3, hpre3, hhi3, hseq3, ⟨hmkc, hb0c, hb4_all⟩, hsvf, hmc⟩)
      · intro _ hJg
        refine ae2_jnz_eq (fun heq => ?_) (fun _ => head_wp_jump rfl rfl
          (hJg _ _ ⟨hg_c1, hg_c2, scri, hscri, hprei, hhii, hseqi, hmw⟩))
        have hsn_eq : seen_n.toNat = usz.toNat - 1 := by
          rw [heq, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
            (Nat.le_trans (by decide : 1 ≤ 3) husz3))]; rfl
        rw [hsn_eq] at hcntw
        have hnl_nat : not_lhs.toNat = litNeg (vs.work_stk2[isel]?.getD 0#32).toNat := by
          dsimp only [not_lhs]
          rw [hlhs_ws, cg_bv32_xor1_eq_litNeg, List.getElem?_eq_getElem hisel_cv, Option.getD_some]
        exact ae_emit_gate_wp hwb hcb hlen husz3 hmaxA husz_maxA husz_cv hg_c1 hg_room
          hg_cap hws2_nd hws2_lt hisel_lt hisel_cv hlhs_ws hent
          (ae_all_good_m2 hisel_lt aeSeenGood hnl_nat hcntw hentw)
          hscri hprei hhii hseqi hmw (fun g_nx mn hpost => hJg (g_nx, ()) mn hpost)
    · intro _ hJw
      dsimp only [aeCinzScanKExpr]
      refine wp_loop_inv (ts := [i64, i64, i32])
        (fun x mw => off64.toNat ≤ x.2.1.toNat ∧
          aeScanKOuterInv hp F_cur h alen ar vs usz.toNat isel not_lhs tmpi mclri scri R
            wend64 x.2.1 x.2.2.1 mw)
        (fun x _ => wend64.toNat - x.2.1.toNat) ?_ ?_
      · intro _ hL0
        refine head_wp_jump rfl rfl (hL0 _ _ ?_)
        have hinit := ae_scan_init_mask_ok (F_cur := F_cur) (isel := isel) 4#8
          aeSeenGood (fun _ _ => rfl) hws2_lt hcv_le hbi.2.2 not_lhs
        exact ⟨Nat.le_refl _, hoff_nat ▸ hwend_nat ▸ Nat.le_add_right _ _, hslice_init, lmi,
          wsorti, hlmi, hwsi, hbi.1, hbi.2.1, fun l hl hne => absurd (hbi.2.2 l hl) hne,
          fun _ h => absurd h (Nat.not_lt_zero _), hinit.1, hinit.2, hmi⟩
      · rintro _ ⟨tkw, w_idx, seen_nc, ⟨⟩⟩ mw ⟨hw_ge, hw_le, hslice, lmw, wsortw, hlmw,
            hwsw, hmkw, hb0w, hb4w, hsw, hcntw, hentw, hmw⟩ ihw
        rw [Blocks.get_here]; dsimp only
        have hsn_le_w : seen_nc.toNat ≤ usz.toNat - 1 := by
          have hle := ae_countP_le_excl usz.toNat isel (aeSeenGood lmw vs.work_stk2)
          simp [hisel_lt] at hle; rw [hcntw]; exact hle
        have hw_exit := hJw (tkw, w_idx, seen_nc, ()) mw ⟨hsn_le_w,
          lmw, wsortw, hlmw, hwsw, hmkw, hb0w, hb4w, hsw, hcntw, hentw, hmw⟩
        refine ae2_jnz_ult (fun hw_lt => ?_) (fun _ => head_wp_jump rfl rfl hw_exit)
        refine ae2_jnz_ult (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hw_exit)
        obtain ⟨w0, hw0_some, hw0_cases⟩ := cg_slice_pop_step hslice (Nat.sub_pos_of_lt hw_lt)
        have hw_wstk : w_idx.toNat < vs.watch_stk.length :=
          hwsl.symm ▸ Nat.lt_of_lt_of_le hw_lt hwend_bd
        have hw0_eq : vs.watch_stk[w_idx.toNat]'hw_wstk = w0 :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem]; exact hw0_some)
        have hwi1 : (w_idx + 1#64).toNat = w_idx.toNat + 1 :=
          ae2_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hw_lt) wend64.isLt)
        refine ae2_wp_ld32Idx (ae2_ld_wstk hmw hw_wstk) <|
          head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
        rw [hw0_eq]
        refine wp_join_group (ts := [i64, i32]) (fun x mv =>
            w_idx.toNat < x.1.toNat ∧ aeScanKOuterInv hp F_cur h alen ar vs usz.toNat
              isel not_lhs tmpi mclri scri R wend64 x.1 x.2.1 mv) ?_ ?_
        · rintro _ ⟨w_nx, sn_nx, ⟨⟩⟩ mv ⟨hwn_gt, hwn_le, hsn, lmv, wsortv, hlmv, hwsv,
              hmkv, hb0v, hb4v, hsvv, hcntv, hentv, hmv⟩
          rw [Blocks.get_here]; dsimp only
          exact head_wp_jump rfl rfl (ihw _ _ (Nat.sub_lt_sub_left hw_lt hwn_gt)
            ⟨Nat.le_trans hw_ge (Nat.le_of_lt hwn_gt), hwn_le, hsn, lmv,
              wsortv, hlmv, hwsv, hmkv, hb0v, hb4v, hsvv, hcntv, hentv, hmv⟩)
        · intro _ hJv
          refine head_wp_and rfl rfl <| ae2_jnz_ne rfl rfl (fun hbin => ?_) (fun hnb => ?_)
          · rcases hw0_cases with ⟨_, hent_bin, hslice_nx⟩ | ⟨hzero, _⟩
            · have hst := ae_watch_step Nat.zero_lt_one hwi1 (hwi1 ▸ Nat.succ_le_of_lt hw_lt)
                hslice_nx
              refine head_wp_and rfl rfl <| wp_join_group (ts := [i32]) (fun x mm =>
                  ∃ lmv wsortv, aeScanKInv hp F_cur h vs usz.toNat isel not_lhs tmpi
                    mclri scri R x.1 lmv wsortv mm) ?_ ?_
              · rintro _ ⟨mc_nx, ⟨⟩⟩ mm ⟨lmv, wsortv, hinv⟩
                rw [Blocks.get_here]; dsimp only
                exact head_wp_jump rfl rfl (hJv _ _ ⟨hst.1, hst.2.1, hst.2.2, lmv, wsortv, hinv⟩)
              · intro _ hJm
                have hstay := hJm (seen_nc, ()) mw
                  ⟨lmw, wsortw, hlmw, hwsw, hmkw, hb0w, hb4w, hsw, hcntw, hentw, hmw⟩
                let other := w0 &&& 2147483647#32
                refine head_wp_zext rfl (by decide) <| ae2_jnz_ult (fun hot_lt_cv => ?_)
                  (fun _ => head_wp_jump rfl rfl hstay)
                rw [ae_bv32_zext64_toNat, hnlits_eq] at hot_lt_cv
                have hot_lt : other.toNat < 2 * h.max_vars.toNat :=
                  Nat.lt_of_lt_of_le hot_lt_cv (Nat.mul_le_mul_left 2 hcv_le)
                have hot_lm : other.toNat < lmw.length := hlmw.symm ▸ hot_lt
                refine ae2_jnz_ne rfl rfl (fun hot_ne => ?_) (fun _ => head_wp_jump rfl rfl hstay)
                refine ae2_wp_ld8 (ae2_ld_lm hmw hot_lm) <|
                  ae2_jnz_bAnd (isNe := false) (fun hmk5 => ?_)
                  (fun _ => head_wp_jump rfl rfl hstay)
                have hnl_eq : not_lhs = (vs.work_stk2[isel]?.getD 0#32) ^^^ 1#32 := by
                  dsimp only [not_lhs]
                  rw [hlhs_ws, List.getElem?_eq_getElem hisel_cv, Option.getD_some]
                have hsn_lt : seen_nc.toNat < 2 * h.max_vars.toNat :=
                  Nat.lt_of_le_of_lt hsn_le_w (Nat.lt_of_lt_of_le
                    (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.zero_lt_of_lt hisel_lt) Nat.zero_lt_one)
                      husz_mv) (Nat.le_mul_of_pos_left _ (by decide)))
                exact head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
                  ae2_wp_ld8 (ae2_ld_lm hmw hot_lm) <| head_wp_trunc rfl (by decide) <|
                  head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
                  head_wp_or rfl rfl <| head_wp_trunc rfl (by decide) <|
                  head_wp_store (ae2_bv8_or4 _) (ae2_addr8 h.lit_mark other)
                    (ae2_st_lm hmw hot_lm (lmw[other.toNat]'hot_lm ||| 4#8)) fun m1 hm1 =>
                    ae2_wp_st32 rfl (ae2_st_wsort hm1 (hwsw.symm ▸ hsn_lt) other) fun m2 hm2 =>
                      head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJm _ _
                        ⟨_, _, (ae_scank_step_ok hisel_lt hws2_nd hlmw hwsw hmkw hb0w hb4w hsw
                          hcntw hnl_eq husz_u31 husz_mv hot_lt hot_ne hot_lm hmk5 hent_bin
                          hentw hm2).2⟩)
            · exact absurd hzero hbin
          · rcases hw0_cases with ⟨hne0, _⟩ | ⟨_, hrem2, _, _, _, hslice_nx⟩
            · exact absurd hnb hne0
            · have hwi2_le : w_idx.toNat + 2 ≤ wend64.toNat :=
                Nat.add_comm 2 w_idx.toNat ▸ Nat.add_le_of_le_sub (Nat.le_of_lt hw_lt) hrem2
              refine ae2_jnz_uge (fun hge => ?_) (fun _ => ?_)
              · exfalso; change wend64.toNat ≤ (w_idx + 1#64).toNat at hge; rw [hwi1] at hge
                exact Nat.not_le_of_lt (Nat.lt_succ_self (w_idx.toNat + 1))
                  (Nat.le_trans hwi2_le hge)
              · have hw2 : (w_idx + 1#64 + 1#64).toNat = w_idx.toNat + 2 := by
                  rw [ae2_add64 (by rw [hwi1]; exact Nat.lt_of_le_of_lt hwi2_le wend64.isLt), hwi1]
                  rfl
                have hst := ae_watch_step (by decide) hw2 (hw2 ▸ hwi2_le) hslice_nx
                exact head_wp_add rfl rfl <| head_wp_jump rfl rfl (hJv _ _
                  ⟨hst.1, hst.2.1, hst.2.2, lmw, wsortw, hlmw, hwsw, hmkw, hb0w, hb4w, hsw, hcntw,
                    hentw, hmw⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
