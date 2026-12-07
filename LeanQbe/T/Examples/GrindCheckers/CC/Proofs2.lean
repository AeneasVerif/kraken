/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CC.Proofs1
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.CC.Proofs2`: WP Proofs for Congruence Propagation

Verifies (`set_option framecalc.check true`, `<= std3`) `cc_sig_probe` and `cc_drain_wl`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.CC

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 1. Pure Helpers for `CcEq`, `CongrRel`, `SoundUFRel`, & Bitwise Mask -/

public theorem ccEq_equiv (ps : List (BitVec 32)) (n nEqs eqsOff : Nat) :
    EquivRel (CcEq ps n nEqs eqsOff) :=
  ⟨CcEq.refl, fun _ _ => CcEq.symm, fun _ _ _ => CcEq.trans⟩

public theorem ccEq_congr (ps : List (BitVec 32)) (n nEqs eqsOff : Nat) :
    CongrRel ps n (CcEq ps n nEqs eqsOff) :=
  ⟨fun _ hu _ hv htU htV hs h0 => CcEq.congr1 hu hv htU htV hs h0,
   fun _ hu _ hv htU htV hs h0 h1 => CcEq.congr2 hu hv htU htV hs h0 h1⟩

public theorem soundUF_init {R : Nat → Nat → Prop} (hR : EquivRel R) (n : Nat) (hn32 : n < 2 ^ 32)
    (ws : List (BitVec 32)) (hw : n ≤ ws.length)
    (hinit : ∀ i < n, ws.getD i 0#32 = BitVec.ofNat 32 i) : SoundUFRel R n ws := by
  refine ⟨hw, fun i hi => ?_⟩
  rw [hinit i hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hi hn32)]
  exact ⟨hi, hR.1 i⟩

public theorem soundUF_of_eq_lt {R : Nat → Nat → Prop} {n : Nat} {ws ws' : List (BitVec 32)}
    (huf : SoundUFRel R n ws) (hlen : ws'.length = ws.length)
    (heq : ∀ i < n, ws'.getD i 0#32 = ws.getD i 0#32) : SoundUFRel R n ws' := by
  refine ⟨hlen ▸ huf.1, fun i hi => ?_⟩
  rw [heq i hi]
  exact huf.2 i hi

public theorem bv64_and_le (x m : BitVec 64) : (x &&& m).toNat ≤ m.toNat := by
  rw [BitVec.toNat_and]
  exact Nat.and_le_right

public theorem idx_bucket_lt (n mask x : BitVec 64) (len : Nat)
    (hfit : 10 * n.toNat + mask.toNat + 1 ≤ len) :
    10 * n.toNat + (x &&& mask).toNat < len := by
  have hle : (x &&& mask).toNat ≤ mask.toNat := bv64_and_le x mask
  omega

public theorem addr_bucket_eq (work n mask x : BitVec 64) :
    work + (10#64 * n + (x &&& mask)) * 4#64 =
      work + BitVec.ofNat 64 (4 * (10 * n.toNat + (x &&& mask).toNat)) := by
  bv_omega

public theorem addr_mul5_val (work n u : BitVec 64) (h : 5 * n.toNat + u.toNat < 2 ^ 60) :
    (Arg.var (work + (5#64 * n + u) * 4#64, PUnit.unit).fst : Arg Val i64).val =
      work + BitVec.ofNat 64 (4 * (5 * n.toNat + u.toNat)) := by
  dsimp only [Arg.val]
  have hn : n.toNat < 2 ^ 60 := by omega
  have hu : u.toNat < 2 ^ 60 := by omega
  bv_omega

public theorem addr_mul4_val (work n u : BitVec 64) (h : 4 * n.toNat + u.toNat < 2 ^ 60) :
    (Arg.var (work + (4#64 * n + u) * 4#64, PUnit.unit).fst : Arg Val i64).val =
      work + BitVec.ofNat 64 (4 * (4 * n.toNat + u.toNat)) := by
  dsimp only [Arg.val]
  have hn : n.toNat < 2 ^ 60 := by omega
  have hu : u.toNat < 2 ^ 60 := by omega
  bv_omega

private theorem sigProbe_congr1 {ps : List (BitVec 32)} {n : Nat} {R : Nat → Nat → Prop}
    (hR : EquivRel R) (hCg : CongrRel ps n R) {u cur : BitVec 64} {r0 fca0 : BitVec 64}
    (hu : u.toNat < n) (hcur : cur.toNat < n)
    (hTag : ps.getD (6 + 4 * u.toNat) 0#32 = 1#32)
    (hCtag : ps.getD (6 + 4 * cur.toNat) 0#32 = ps.getD (6 + 4 * u.toNat) 0#32)
    (hCsym : ps.getD (6 + 4 * cur.toNat + 1) 0#32 = ps.getD (6 + 4 * u.toNat + 1) 0#32)
    (hRa0 : R (ps.getD (6 + 4 * u.toNat + 2) 0#32).toNat r0.toNat)
    (hRca0 : R (ps.getD (6 + 4 * cur.toNat + 2) 0#32).toNat fca0.toNat)
    (heq : fca0 = r0) : R u.toNat cur.toNat :=
  hCg.1 u.toNat hu cur.toNat hcur hTag (hCtag.trans hTag) hCsym.symm
    (hR.2.2 _ _ _ hRa0 (hR.2.1 _ _ (heq ▸ hRca0)))

private theorem sigProbe_congr2 {ps : List (BitVec 32)} {n : Nat} {R : Nat → Nat → Prop}
    (hR : EquivRel R) (hCg : CongrRel ps n R) {u cur : BitVec 64} {r0 fca0 r1 fca1 : BitVec 64}
    (hu : u.toNat < n) (hcur : cur.toNat < n)
    (huTag0 : ps.getD (6 + 4 * u.toNat) 0#32 ≠ 0#32)
    (huTagNe1 : ps.getD (6 + 4 * u.toNat) 0#32 ≠ 1#32)
    (huTagLe2 : (ps.getD (6 + 4 * u.toNat) 0#32).toNat ≤ 2)
    (hCtag : ps.getD (6 + 4 * cur.toNat) 0#32 = ps.getD (6 + 4 * u.toNat) 0#32)
    (hCsym : ps.getD (6 + 4 * cur.toNat + 1) 0#32 = ps.getD (6 + 4 * u.toNat + 1) 0#32)
    (hRa0 : R (ps.getD (6 + 4 * u.toNat + 2) 0#32).toNat r0.toNat)
    (hRca0 : R (ps.getD (6 + 4 * cur.toNat + 2) 0#32).toNat fca0.toNat)
    (heq0 : fca0 = r0)
    (hR1 : ps.getD (6 + 4 * u.toNat) 0#32 = 2#32 →
      (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat < n ∧
      R (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat r1.toNat)
    (hRca1 : R (ps.getD (6 + 4 * cur.toNat + 3) 0#32).toNat fca1.toNat)
    (heq1 : fca1 = r1) : R u.toNat cur.toNat := by
  have hne0 : (ps.getD (6 + 4 * u.toNat) 0#32).toNat ≠ 0 :=
    fun h0 => huTag0 (BitVec.eq_of_toNat_eq h0)
  have hne1 : (ps.getD (6 + 4 * u.toNat) 0#32).toNat ≠ 1 :=
    fun h1 => huTagNe1 (BitVec.eq_of_toNat_eq h1)
  have hTag2 : ps.getD (6 + 4 * u.toNat) 0#32 = 2#32 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
  exact hCg.2 u.toNat hu cur.toNat hcur hTag2 (hCtag.trans hTag2) hCsym.symm
    (hR.2.2 _ _ _ hRa0 (hR.2.1 _ _ (heq0 ▸ hRca0)))
    (hR.2.2 _ _ _ (hR1 hTag2).2 (hR.2.1 _ _ (heq1 ▸ hRca1)))

public theorem toNat_mod4_of_and3 (x : BitVec 64) (h : x &&& 3#64 = 0#64) : x.toNat % 4 = 0 := by
  have h1 : (x &&& 3#64).toNat = 0 := congrArg BitVec.toNat h
  rw [bv_toNat_and_two_pow_sub_one (k := 2)] at h1
  exact h1

public theorem toNat_shr2 (x : BitVec 64) : (x >>> 2#64).toNat = x.toNat / 4 := by
  change (x >>> (2 : Nat)).toNat = x.toNat / 4
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem length_bytesOf32 :
    ∀ ws : List (BitVec 32), (bytesOf (t := i32) ws).length = 4 * ws.length
  | [] => rfl
  | w :: rest => by
    change (Int.toBytes 4 w.toInt ++ bytesOf (t := i32) rest).length = _
    rw [List.length_append, Int.toBytes_length, length_bytesOf32 rest, List.length_cons]
    omega

public theorem eq_of_find_roots {R : Nat → Nat → Prop} (hR : EquivRel R)
    {a b ra rb : Nat} (ha : R a ra) (hb : R b rb) (heq : ra = rb) : R a b :=
  hR.2.2 _ _ _ ha (heq ▸ hR.2.1 _ _ hb)

private theorem soundUF_set_ge_and {R : Nat → Nat → Prop} {n mask h : BitVec 64}
    {ws : List (BitVec 32)} {v : BitVec 32} (huf : SoundUFRel R n.toNat ws) :
    SoundUFRel R n.toNat (ws.set (10 * n.toNat + (h &&& mask).toNat) v) :=
  soundUF_set_ge huf (by omega)

private theorem idx_6_4_mul4 (k : BitVec 64) (hk : k.toNat < 2 ^ 32) (j : Nat) (hj : j ≤ 3) :
    ((6#64 + 4#64 * k + BitVec.ofNat 64 j) * 4#64).toNat / 4 = 6 + 4 * k.toNat + j := by
  have h1 : (4#64 * k).toNat = 4 * k.toNat := by bv_omega
  have h2 : (6#64 + 4#64 * k + BitVec.ofNat 64 j).toNat = 6 + 4 * k.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_add, h1]
    have hj64 : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
    rw [hj64]
    have h6 : (6#64 : BitVec 64).toNat = 6 := rfl
    rw [h6]
    omega
  rw [BitVec.toNat_mul, h2]
  have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
  rw [h4, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem sep_swap12 {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (Q ⋆ (P ⋆ R)) m) : (P ⋆ Q ⋆ R) m := by
  framecalc using h

private theorem sep_swap12_rev {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q ⋆ R) m) : (Q ⋆ (P ⋆ R)) m := by
  framecalc using h

private theorem mod64_6_4_mul4_div4 (k j : Nat) (hk : k < 2 ^ 32) (hj : j ≤ 3) :
    (6 + 4 % 2 ^ 64 * k + j) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = 6 + 4 * k + j := by
  omega

private theorem mod64_6_4_mul4_div4_0 (k : Nat) (hk : k < 2 ^ 32) :
    (6 + 4 % 2 ^ 64 * k) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = 6 + 4 * k := by
  omega

private theorem idx_c_mul4 (c : Nat) (hc : c ≤ 8) (n k : BitVec 64)
    (hn : n.toNat < 2 ^ 32) (hk : k.toNat < 2 ^ 32) :
    ((BitVec.ofNat 64 c * n + k) * 4#64).toNat / 4 = c * n.toNat + k.toNat := by
  have hc_lt : c < 2 ^ 64 := by omega
  have hcm_bd : c * n.toNat < 2 ^ 36 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) (by omega)
  have hcm : (BitVec.ofNat 64 c * n).toNat = c * n.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc_lt,
      Nat.mod_eq_of_lt (by omega)]
  have hsum : (BitVec.ofNat 64 c * n + k).toNat = c * n.toNat + k.toNat := by
    rw [BitVec.toNat_add, hcm, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, hsum, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem idx_6_4_mul4_0 (k : BitVec 64) (hk : k.toNat < 2 ^ 32) :
    ((6#64 + 4#64 * k) * 4#64).toNat / 4 = 6 + 4 * k.toNat := by
  simpa using idx_6_4_mul4 k hk 0 (Nat.zero_le 3)

/-! ## 2. WP Proofs (`cc_sig_probe`, `cc_drain_wl`, `cc_solve_words`, `cc_solve_bytes`) -/

/-- `cc_sig_probe` satisfies `sigProbeSpec`. -/
public theorem cc_sig_probe_wp (Γ : Env)
    (hFind : ∀ args m Q X, findSpec args m Q X → Γ "cc_find" [i64, i64, i64] [i64] args m Q X)
    (hMerge : ∀ args m Q X,
      mergeSpec args m Q X → Γ "cc_merge" [i64, i64, i64, i64, i64] [i64] args m Q X)
    (hUnlink : ∀ args m Q X,
      sigUnlinkSpec args m Q X → Γ "cc_sig_unlink" [i64, i64, i64, i64] [] args m Q X) :
    ∀ xs m Q X, sigProbeSpec xs m Q X → Func.wp Γ cc_sig_probe_body xs m Q X := by
  rintro ⟨prob, work, n, mask, u, wlTail, ⟨⟩⟩ mem Q X
    ⟨ps, ws, R, F, hm, hR, hCg, hpslen, hpslt, hn1, hn32, hfit, hwslt, hu, hwl, huf, hQ⟩
  unfold Func.wp cc_sig_probe_body
  have hu60 : u.toNat < 2 ^ 60 := by omega
  have hn60 : n.toNat < 2 ^ 60 := by omega
  have hbase0 : ((6#64 + 4#64 * u) * 4#64).toNat / 4 = 6 + 4 * u.toNat :=
    idx_6_4_mul4_0 u (by omega)
  have hbase1 : ((6#64 + 4#64 * u + 1#64) * 4#64).toNat / 4 = 6 + 4 * u.toNat + 1 :=
    idx_6_4_mul4 u (by omega) 1 (by omega)
  have hbase2 : ((6#64 + 4#64 * u + 2#64) * 4#64).toNat / 4 = 6 + 4 * u.toNat + 2 :=
    idx_6_4_mul4 u (by omega) 2 (by omega)
  sym =>
    fsteps
    · tactic => exact hQ wlTail ws mem rfl hwl huf hm
    · tactic => exact hQ wlTail ws mem rfl hwl huf hm
    · tactic => exact hQ wlTail ws mem rfl hwl huf hm
    · ftactic =>
        rename_i hc2 hc1
        have hhcIdx :
            (6 + 4 % 2 ^ 64 * u.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
            6 + 4 * u.toNat + 2 := mod64_6_4_mul4_div4 u.toNat 2 (by omega) (by omega)
        have hc' := hc
        simp only [hhcIdx] at hc'
        have ha0NatLt : (ps.getD (6 + 4 * u.toNat + 2) 0#32).toNat < n.toNat := by
          rw [getD0_eq_getElem _ _ (by omega)]
          exact Nat.lt_of_not_le (fun hle => hc' (by
            rw [Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hle))
        have ha0lt : (BitVec.setWidth 64
            (ps[((6#64 + 4#64 * u + 2#64) * 4#64).toNat / 4]'(by rw [hbase2]; omega))).toNat <
            n.toNat := by
          simp only [hbase2, ← getD0_eq_getElem ps (6 + 4 * u.toNat + 2) (by omega),
            setWidth64_toNat_32]
          exact ha0NatLt
        have huTag0 : ps.getD (6 + 4 * u.toNat) 0#32 ≠ 0#32 := by
          rw [getD0_eq_getElem _ _ (by omega)]
          intro heq
          apply hc2
          have h0 := mod64_6_4_mul4_div4_0 u.toNat (by omega)
          simp only [h0]
          exact heq
        have huTagLe2 : (ps.getD (6 + 4 * u.toNat) 0#32).toNat ≤ 2 := by
          rw [getD0_eq_getElem _ _ (by omega)]
          have h0 := mod64_6_4_mul4_div4_0 u.toNat (by omega)
          have hhc1 := hc1
          simp only [h0] at hhc1
          exact Nat.le_of_not_lt (fun hgt => hhc1 hgt)
        apply wp_call_of_spec
        dsimp only [vals, Arg.val]
        apply hFind
        refine ⟨ws, R, array (t := i32) prob ps ⋆ F, sep_swap12_rev hm,
          hR, by omega, hwslt, ha0lt, huf,
          fun r0 ws1 m1 hwl1 _hpres0 hr0 hRr0 huf1 hm1 => ?_⟩
        have hRa0 : R (ps.getD (6 + 4 * u.toNat + 2) 0#32).toNat r0.toNat := by
          simpa only [hbase2, ← getD0_eq_getElem ps (6 + 4 * u.toNat + 2) (by omega),
            setWidth64_toNat_32] using hRr0
        apply wp_join_group (ts := [i64])
          (fun (r1, ()) m2 => ∃ ws2 : List (BitVec 32),
            ws2.length = ws.length ∧ SoundUFRel R n.toNat ws2 ∧
            (array (t := i32) prob ps ⋆ array (t := i32) work ws2 ⋆ F) m2 ∧
            (ps.getD (6 + 4 * u.toNat) 0#32 = 2#32 →
              (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat < n.toNat ∧
              R (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat r1.toNat))
        · intro _ (r1, ()) m2 hm2
          rcases hm2 with ⟨ws2, hwl2, huf2, hm2', hR1⟩
          simp only [Blocks.get]
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec
              dsimp only [vals, Arg.val]
              apply hUnlink
              have hm1p : (mask + 1).toNat = mask.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              refine ⟨ws2, array (t := i32) prob ps ⋆ F, sep_swap12_rev hm2',
                hn1, (by rw [hm1p]; omega), (by rw [hm1p]; omega), by omega, hu,
                fun ws3 m3 hwl3 hpres3 hm3 => ?_⟩
              have huf3 : SoundUFRel R n.toNat ws3 := soundUF_of_eq_lt huf2 hwl3 hpres3
              have hwl3' : ws3.length = ws.length := hwl3.trans hwl2
              clear hm hc2 hc1 hc' hhcIdx ha0NatLt ha0lt hRr0
                ws1 hm1 hwl1 _hpres0 ws2 hm2' hwl2 hwl3 hpres3 huf huf1 huf2 hm1p
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_load_array (t := i32) (base := work) (xs := ws3)
                    (R := array (t := i32) prob ps ⋆ F) (by decide)
                    (addr_bucket_eq work n mask _)
                    (idx_bucket_lt n mask _ ws3.length (by omega))
                    hm3 ?_
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_loop_inv (ts := [i64, i64])
                        (fun (cur, steps, ()) ml => ∃ ws4 : List (BitVec 32),
                          ws4.length = ws.length ∧ steps.toNat ≤ n.toNat ∧
                          SoundUFRel R n.toNat ws4 ∧
                          (array (t := i32) prob ps ⋆ array (t := i32) work ws4 ⋆ F) ml)
                        (fun (_, steps, ()) _ => n.toNat - steps.toNat)
                        (fun J2 hJ2 => ?_) (fun J2 st ml hi2 ih2 => ?_)
                      · dsimp only [wp, vals, Arg.val]
                        exact hJ2 (_, 0#64, ()) m3 ⟨ws3, hwl3', Nat.zero_le _, huf3, sep_swap12 hm3⟩
                      · rcases st with ⟨cur, steps, ⟨⟩⟩
                        rcases hi2 with ⟨ws4, hwl4, hst4, huf4, hml4⟩
                        refine wp_join_group (ts := [])
                          (fun _ mExit => ∃ wsE : List (BitVec 32),
                            wsE.length = ws.length ∧ SoundUFRel R n.toNat wsE ∧
                            (array (t := i32) prob ps ⋆ array (t := i32) work wsE ⋆ F) mExit)
                          (fun _ _uArg mExit hmExit => ?_) (fun Jexit hJexit => ?_)
                        · rcases hmExit with ⟨wsE, hwlE, hufE, hmE⟩
                          simp only [Blocks.get]
                          have h5u : ((5#64 * n + u) * 4#64).toNat / 4 =
                              5 * n.toNat + u.toNat :=
                            idx_c_mul4 5 (by omega) n u (by omega) (by omega)
                          have h5uLt : ((5#64 * n + u) * 4#64).toNat / 4 < wsE.length := by
                            rw [h5u]; omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_load_array (t := i32) (base := work) (xs := wsE)
                                (R := array (t := i32) prob ps ⋆ F) (by decide)
                                (addr_bucket_eq work n mask _)
                                (idx_bucket_lt n mask _ wsE.length (by omega))
                                (sep_swap12_rev hmE) ?_
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i mE1 pk1 hpk1 hpk1Len hmE1
                                  subst pk1
                                  rcases (show ∃ wsE1 : List (BitVec 32),
                                      wsE1.length = ws.length ∧ SoundUFRel R n.toNat wsE1 ∧
                                      (array (t := i32) prob ps ⋆ array (t := i32) work wsE1 ⋆ F)
                                        mE1 by
                                    refine ⟨_, (List.length_set ..).trans hwlE, ?_,
                                      by framecalc using hmE1⟩
                                    rw [h5u]
                                    exact soundUF_set_ge hufE (by omega)) with
                                    ⟨wsE1, hwlE1, hufE1, hmE1'⟩
                                  clear hmE1 hmE hufE hpk1Len
                                  refine wp_store_array (t := i32) (base := work) (xs := wsE1)
                                    (R := array (t := i32) prob ps ⋆ F) (by decide)
                                    (addr_bucket_eq work n mask _)
                                    (idx_bucket_lt n mask _ wsE1.length (by omega))
                                    (sep_swap12_rev hmE1') fun mE2 hmE2 => ?_
                                  rcases (show ∃ wsE2 : List (BitVec 32),
                                      wsE2.length = ws.length ∧ SoundUFRel R n.toNat wsE2 ∧
                                      (array (t := i32) prob ps ⋆ array (t := i32) work wsE2 ⋆ F)
                                        mE2 by
                                    refine ⟨_, (List.length_set ..).trans hwlE1, ?_,
                                      by framecalc using hmE2⟩
                                    exact soundUF_set_ge_and hufE1) with
                                    ⟨wsE2, hwlE2, hufE2, hmE2'⟩
                                  clear hmE2 hmE1' wsE1 hwlE1 hufE1
                                  sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      rename_i mE3 pk3 hpk3Eq hpk3Len hmE3
                                      have h4u : ((4#64 * n + u) * 4#64).toNat / 4 =
                                          4 * n.toNat + u.toNat :=
                                        idx_c_mul4 4 (by omega) n u (by omega) (by omega)
                                      refine hQ wlTail pk3 mE3 (hpk3Len.trans hwlE2) hwl ?_
                                        (by framecalc using hmE3)
                                      rw [hpk3Eq, h4u]
                                      exact soundUF_set_ge hufE2 (by omega)
                        · dsimp only [Blocks.get]
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine wp_join_group (ts := [])
                                  (fun _ mCont => ∃ wsN : List (BitVec 32),
                                    wsN.length = ws.length ∧ SoundUFRel R n.toNat wsN ∧
                                    (array (t := i32) prob ps ⋆ array (t := i32) work wsN ⋆ F)
                                      mCont)
                                  (fun _ _uCont mCont hmCont => ?_) (fun Jcont hJcont => ?_)
                                · rcases hmCont with ⟨wsN, hwlN, hufN, hmN⟩
                                  try simp only [Blocks.get]
                                  have hc5 : ((5#64 * n + cur) * 4#64).toNat / 4 =
                                      5 * n.toNat + cur.toNat :=
                                    idx_c_mul4 5 (by omega) n cur (by omega) (by omega)
                                  have hc5lt : ((5#64 * n + cur) * 4#64).toNat / 4 <
                                      wsN.length := by rw [hc5]; omega
                                  have hstpLt' : steps.toNat < n.toNat := hc
                                  have hstp60 : steps.toNat < 2 ^ 60 := by omega
                                  have hstp1 : (steps + 1).toNat = steps.toNat + 1 := by
                                    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                      Nat.mod_eq_of_lt (by omega)]
                                  sym =>
                                    fsteps_nogrp
                                    · tactic => rw [hstp1]; omega
                                    · tactic =>
                                        exact ⟨wsN, hwlN, by rw [hstp1]; omega, hufN, hmN⟩
                                · have hc0 : ((6#64 + 4#64 * cur) * 4#64).toNat / 4 =
                                      6 + 4 * cur.toNat := idx_6_4_mul4_0 cur (by omega)
                                  have hc1' : ((6#64 + 4#64 * cur + 1#64) * 4#64).toNat / 4 =
                                      6 + 4 * cur.toNat + 1 :=
                                    idx_6_4_mul4 cur (by omega) 1 (by omega)
                                  have hc2' : ((6#64 + 4#64 * cur + 2#64) * 4#64).toNat / 4 =
                                      6 + 4 * cur.toNat + 2 :=
                                    idx_6_4_mul4 cur (by omega) 2 (by omega)
                                  have hc0N := mod64_6_4_mul4_div4_0 cur.toNat (by omega)
                                  have hu0N := mod64_6_4_mul4_div4_0 u.toNat (by omega)
                                  have hc1N := mod64_6_4_mul4_div4 cur.toNat 1 (by omega) (by omega)
                                  have hu1N := mod64_6_4_mul4_div4 u.toNat 1 (by omega) (by omega)
                                  clear m3 hm3 ws3 hwl3' huf3 hUnlink
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        rename_i hcurLt hstpLt hCtagRaw
                                        have hCsymRaw := hc
                                        have hCtagEq : ps.getD (6 + 4 * cur.toNat) 0#32 =
                                            ps.getD (6 + 4 * u.toNat) 0#32 := by
                                          rw [getD0_eq_getElem _ _ (by omega),
                                            getD0_eq_getElem _ _ (by omega)]
                                          simpa only [hc0N, hu0N] using hCtagRaw
                                        have hCsymEq : ps.getD (6 + 4 * cur.toNat + 1) 0#32 =
                                            ps.getD (6 + 4 * u.toNat + 1) 0#32 := by
                                          rw [getD0_eq_getElem _ _ (by omega),
                                            getD0_eq_getElem _ _ (by omega)]
                                          simpa only [hc1N, hu1N] using hCsymRaw
                                        refine wp_join_group (ts := [])
                                          (fun _ mJ => ∃ wsN : List (BitVec 32),
                                            wsN.length = ws.length ∧ SoundUFRel R n.toNat wsN ∧
                                            (array (t := i32) prob ps ⋆ array (t := i32) work wsN
                                              ⋆ F) mJ)
                                          (fun _ _uJ mJ hmJ => ?_) (fun J3 hJ3 => ?_)
                                        · rcases hmJ with ⟨wsN, hwlN, hufN, hmN⟩
                                          simp only [Blocks.get]
                                          dsimp only [wp, vals, Arg.val]
                                          exact hJcont () mJ ⟨wsN, hwlN, hufN, hmN⟩
                                        · sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hca0Nle := hc
                                                have hc2N := mod64_6_4_mul4_div4 cur.toNat 2
                                                  (by omega) (by omega)
                                                have hca0lt :
                                                    (BitVec.setWidth 64 (ps[((6#64 + 4#64 * cur +
                                                      2#64) * 4#64).toNat / 4]'(by
                                                      rw [hc2']; omega))).toNat < n.toNat := by
                                                  rw [setWidth64_toNat_32]
                                                  simp only [hc2N] at hca0Nle
                                                  rw [Nat.mod_eq_of_lt (Nat.lt_trans
                                                    (BitVec.isLt _) (by decide))] at hca0Nle
                                                  simpa only [hc2'] using hca0Nle
                                                apply wp_call_of_spec
                                                dsimp only [vals, Arg.val]
                                                apply hFind
                                                refine ⟨ws4, R, array (t := i32) prob ps ⋆ F,
                                                  sep_swap12_rev hml4, hR, by omega, by omega,
                                                  hca0lt, huf4,
                                                  fun fca0 ws5 m5 hwl5 _h5 hfca0 hRfca0 huf5
                                                    hm5 => ?_⟩
                                                have hRca0 :
                                                    R (ps.getD (6 + 4 * cur.toNat + 2) 0#32).toNat
                                                      fca0.toNat := by
                                                  simpa only [hc2', ← getD0_eq_getElem ps
                                                    (6 + 4 * cur.toNat + 2) (by omega),
                                                    setWidth64_toNat_32] using hRfca0
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      rename_i hR0eq
                                                      have hTag1 :
                                                          ps.getD (6 + 4 * u.toNat) 0#32 =
                                                            1#32 := by
                                                        rw [getD0_eq_getElem _ _ (by omega)]
                                                        have h1 := hc
                                                        simp only [hu0N] at h1
                                                        exact h1
                                                      have hRucur : R u.toNat cur.toNat :=
                                                        sigProbe_congr1 hR hCg hu hcurLt hTag1
                                                          hCtagEq hCsymEq hRa0 hRca0 hR0eq
                                                      apply wp_call_of_spec
                                                      dsimp only [vals, Arg.val]
                                                      apply hMerge
                                                      refine ⟨ws5, R, array (t := i32) prob ps ⋆ F,
                                                        hm5, hR, hn1, hn32,
                                                        by omega, by omega, hu, hcurLt, hwl,
                                                        hRucur, huf5,
                                                        fun wlT6 ws6 m6 hwl6 hwlT6 huf6 hm6 => ?_⟩
                                                      dsimp only [wp, vals, Arg.val]
                                                      exact hQ wlT6 ws6 m6
                                                        (hwl6.trans (hwl5.trans hwl4)) hwlT6
                                                        huf6 (sep_swap12 hm6)
                                                  · ftactic =>
                                                      rename_i hfca0Eq hTag0Ne1
                                                      have hca1Nle := hc
                                                      have hTagNe1Raw :
                                                          ps.getD (6 + 4 * u.toNat) 0#32 ≠
                                                            1#32 := by
                                                        rw [getD0_eq_getElem _ _ (by omega)]
                                                        intro heq
                                                        apply hTag0Ne1
                                                        simpa only [hu0N] using
                                                          (show ps[6 + 4 * u.toNat] =
                                                            (1 : BitVec 32) from heq)
                                                      have hca1Idx :
                                                          ((6#64 + 4#64 * cur + 3#64) * 4#64).toNat
                                                            / 4 = 6 + 4 * cur.toNat + 3 :=
                                                        idx_6_4_mul4 cur (by omega) 3 (by omega)
                                                      have hc3N := mod64_6_4_mul4_div4 cur.toNat 3
                                                        (by omega) (by omega)
                                                      have hca1lt :
                                                          (BitVec.setWidth 64
                                                            (ps[((6#64 + 4#64 * cur + 3#64) *
                                                              4#64).toNat / 4]'(by
                                                              rw [hca1Idx]; omega))).toNat <
                                                          n.toNat := by
                                                        rw [setWidth64_toNat_32]
                                                        simp only [hc3N] at hca1Nle
                                                        rw [Nat.mod_eq_of_lt (Nat.lt_trans
                                                          (BitVec.isLt _) (by decide))] at hca1Nle
                                                        simpa only [hca1Idx] using hca1Nle
                                                      apply wp_call_of_spec
                                                      dsimp only [vals, Arg.val]
                                                      apply hFind
                                                      refine ⟨ws5, R,
                                                        array (t := i32) prob ps ⋆ F,
                                                        hm5, hR, by omega,
                                                        by omega, hca1lt, huf5,
                                                        fun fca1 ws6 m6 hwl6 _h6 hfca1 hRfca1
                                                          huf6 hm6 => ?_⟩
                                                      have hRca1 :
                                                          R (ps.getD (6 + 4 * cur.toNat + 3)
                                                              0#32).toNat fca1.toNat := by
                                                        simpa only [hca1Idx, ← getD0_eq_getElem
                                                          ps (6 + 4 * cur.toNat + 3)
                                                          (by omega), setWidth64_toNat_32]
                                                          using hRfca1
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            have hR1eq := hc
                                                            have hRucur :
                                                                R u.toNat cur.toNat :=
                                                              sigProbe_congr2 hR hCg hu hcurLt
                                                                huTag0 hTagNe1Raw huTagLe2
                                                                hCtagEq hCsymEq hRa0 hRca0
                                                                hfca0Eq hR1 hRca1 hR1eq
                                                            apply wp_call_of_spec
                                                            dsimp only [vals, Arg.val]
                                                            apply hMerge
                                                            refine ⟨ws6, R,
                                                              array (t := i32) prob ps ⋆ F,
                                                              hm6, hR, hn1,
                                                              hn32, by omega, by omega, hu,
                                                              hcurLt, hwl, hRucur, huf6,
                                                              fun wlT7 ws7 m7 hwl7 hwlT7 huf7
                                                                hm7 => ?_⟩
                                                            dsimp only [wp, vals, Arg.val]
                                                            exact hQ wlT7 ws7 m7
                                                              (hwl7.trans (hwl6.trans
                                                                (hwl5.trans hwl4)))
                                                              hwlT7 huf7 (sep_swap12 hm7)
                                                        · tactic =>
                                                            exact ⟨ws6,
                                                              hwl6.trans (hwl5.trans hwl4),
                                                              huf6, sep_swap12 hm6⟩
                                                  · tactic =>
                                                      exact ⟨ws5, hwl5.trans hwl4, huf5,
                                                        sep_swap12 hm5⟩
                                                  · tactic =>
                                                      exact ⟨ws5, hwl5.trans hwl4, huf5,
                                                        sep_swap12 hm5⟩
                                            · tactic => exact ⟨ws4, hwl4, huf4, hml4⟩
                                    · tactic => exact ⟨ws4, hwl4, huf4, hml4⟩
                                    · tactic => exact ⟨ws4, hwl4, huf4, hml4⟩
                            · tactic => exact ⟨ws4, hwl4, huf4, hml4⟩
                            · tactic => exact ⟨ws4, hwl4, huf4, hml4⟩
        · intro J1 hJ1
          have hbase3 : ((6#64 + 4#64 * u + 3#64) * 4#64).toNat / 4 = 6 + 4 * u.toNat + 3 :=
            idx_6_4_mul4 u (by omega) 3 (by omega)
          sym =>
            fsteps_nogrp
            · tactic => exact hQ wlTail ws1 m1 hwl1 hwl huf1 (sep_swap12 hm1)
            · ftactic =>
                rename_i hTag2
                have hhc0 := mod64_6_4_mul4_div4_0 u.toNat (by omega)
                have hhc3 := mod64_6_4_mul4_div4 u.toNat 3 (by omega) (by omega)
                have ha1NatLt : (ps.getD (6 + 4 * u.toNat + 3) 0#32).toNat < n.toNat := by
                  have hc' := hc
                  simp only [hhc3] at hc'
                  rw [getD0_eq_getElem _ _ (by omega)]
                  exact Nat.lt_of_not_le (fun hle => hc' (by
                    rw [Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hle))
                have ha1lt : (BitVec.setWidth 64 (ps[((6#64 + 4#64 * u + 3#64) * 4#64).toNat /
                    4]'(by rw [hbase3]; omega))).toNat < n.toNat := by
                  simp only [hbase3, ← getD0_eq_getElem ps (6 + 4 * u.toNat + 3) (by omega),
                    setWidth64_toNat_32]
                  exact ha1NatLt
                apply wp_call_of_spec
                dsimp only [vals, Arg.val]
                apply hFind
                refine ⟨ws1, R, array (t := i32) prob ps ⋆ F, hm1,
                  hR, by omega, by omega, ha1lt, huf1,
                  fun r1 ws2 m2 hwl2 _ _ hRr1 huf2 hm2 => ?_⟩
                dsimp only [wp, vals, Arg.val]
                refine hJ1 (r1, ()) m2 ⟨ws2, hwl2.trans hwl1, huf2, sep_swap12 hm2, fun _ => ?_⟩
                refine ⟨ha1NatLt, ?_⟩
                simpa only [hbase3, ← getD0_eq_getElem ps (6 + 4 * u.toNat + 3) (by omega),
                  setWidth64_toNat_32] using hRr1
            · tactic =>
                refine ⟨ws1, hwl1, huf1, sep_swap12 hm1, fun hEq2 => ?_⟩
                exfalso
                apply hc
                have hhc0 := mod64_6_4_mul4_div4_0 u.toNat (by omega)
                simp only [hhc0]
                rw [← getD0_eq_getElem ps (6 + 4 * u.toNat) (by omega)]
                exact hEq2

/-- `cc_drain_wl` satisfies `drainWlSpec`. -/
public theorem cc_drain_wl_wp (Γ : Env)
    (hFind : ∀ args m Q X, findSpec args m Q X → Γ "cc_find" [i64, i64, i64] [i64] args m Q X)
    (hProbe : ∀ args m Q X, sigProbeSpec args m Q X →
      Γ "cc_sig_probe" [i64, i64, i64, i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, drainWlSpec xs m Q X → Func.wp Γ cc_drain_wl_body xs m Q X := by
  rintro ⟨prob, work, n, mask, wlTail, ⟨⟩⟩ mem Q X
    ⟨ps, ws, R, F, hm, hR, hCg, hpslen, hpslt, hn1, hn32, hfit, hwslt, hwl, huf, hQ⟩
  unfold Func.wp cc_drain_wl_body
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (wt, wh, ()) ml => ∃ ws' : List (BitVec 32),
          ws'.length = ws.length ∧ wh.toNat ≤ n.toNat ∧ wt.toNat ≤ n.toNat ∧
          SoundUFRel R n.toNat ws' ∧
          (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) ml)
        (fun (_, wh, ()) _ => n.toNat - wh.toNat)
        (fun J hJ => ?_) (fun J st ml hi ih => ?_)
      · sym =>
          fsteps_nogrp
          tactic => exact ⟨ws, rfl, by bv_omega, hwl, huf, by framecalc using hm⟩
      · rcases st with ⟨wt, wh, ⟨⟩⟩
        rcases hi with ⟨ws', hwl', hwh, hwt, huf', hml⟩
        simp only [Blocks.get]
        have hidx3 : ((3#64 * n + wh) * 4#64).toNat / 4 = 3 * n.toNat + wh.toNat := by bv_omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hltWt := hc
              have hidx3lt : ((3#64 * n + wh) * 4#64).toNat / 4 < ws'.length := by
                rw [hidx3]; omega
              refine wp_join_group (ts := [i64])
                (fun (wt', ()) mJ => ∃ wsJ : List (BitVec 32),
                  wsJ.length = ws.length ∧ wt'.toNat ≤ n.toNat ∧
                  SoundUFRel R n.toNat wsJ ∧
                  (array (t := i32) prob ps ⋆ array (t := i32) work wsJ ⋆ F) mJ)
                (fun _ stJ mJ hmJ => ?_) (fun J1 hJ1 => ?_)
              · rcases stJ with ⟨wt', ⟨⟩⟩
                rcases hmJ with ⟨wsJ, hwlJ, hwtJ, hufJ, hmJ⟩
                simp only [Blocks.get]
                have hwh60 : wh.toNat < 2 ^ 60 := by omega
                have hwh1 : (wh + 1).toNat = wh.toNat + 1 := by bv_omega
                sym =>
                  fsteps_nogrp
                  · tactic => rw [hwh1]; omega
                  · tactic => exact ⟨wsJ, hwlJ, by omega, hwtJ, hufJ, by framecalc using hmJ⟩
              · have h3eq : ((3#64 * n + wh) * 4#64).toNat / 4 = 3 * n.toNat + wh.toNat := hidx3
                have h3lt' : 3 * n.toNat + wh.toNat < ws'.length := by omega
                have hidx2 : ((2#64 * n +
                    BitVec.setWidth 64 (ws'[3 * n.toNat + wh.toNat]'h3lt')) * 4#64).toNat / 4 =
                    2 * n.toNat + (ws'[3 * n.toNat + wh.toNat]'h3lt').toNat := by
                  have : (ws'[3 * n.toNat + wh.toNat]'h3lt').toNat < 2 ^ 32 := BitVec.isLt _
                  bv_omega
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hle := hc
                      have h3N : (3 % 2 ^ 64 * n.toNat + wh.toNat) % 2 ^ 64 * (4 % 2 ^ 64) %
                          2 ^ 64 / 4 = 3 * n.toNat + wh.toNat := by omega
                      have holdLt : (ws'[3 * n.toNat + wh.toNat]'h3lt').toNat < n.toNat := by
                        simp only [h3N] at hle
                        rw [Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))] at hle
                        exact hle
                      have h2lt : ((2#64 * n + BitVec.setWidth 64
                          (ws'[((3#64 * n + wh) * 4#64).toNat / 4]'(by rw [h3eq]; omega))) *
                          4#64).toNat / 4 < ws'.length := by
                        simpa only [h3eq, hidx2] using (by omega : 2 * n.toNat +
                          (ws'[3 * n.toNat + wh.toNat]'h3lt').toNat < ws'.length)
                      rename_i mOld pkOld hpkOld hpkLen hmOld
                      subst pkOld
                      rcases (show ∃ wsI0 : List (BitVec 32),
                          wsI0.length = ws.length ∧ SoundUFRel R n.toNat wsI0 ∧
                          (array (t := i32) prob ps ⋆ array (t := i32) work wsI0 ⋆ F) mOld by
                        refine ⟨_, (List.length_set ..).trans hwl', ?_,
                          by framecalc using hmOld⟩
                        exact soundUF_set_ge huf' (by
                          have hidx2' : ((2#64 * n + BitVec.setWidth 64
                              (ws'[((3#64 * n + wh) * 4#64).toNat / 4]'(by rw [h3eq]; omega))) *
                              4#64).toNat / 4 =
                              2 * n.toNat + (ws'[3 * n.toNat + wh.toNat]'h3lt').toNat := by
                            simpa only [h3eq] using hidx2
                          rw [hidx2']; omega)) with
                        ⟨wsI0, hwlI0, hufI0, hmI0⟩
                      clear hmOld hml hpkLen huf'
                      refine wp_loop_inv (ts := [i64, i64, i64])
                        (fun (wt2, e, steps, ()) m2 => ∃ ws2 : List (BitVec 32),
                          ws2.length = ws.length ∧ wt2.toNat ≤ n.toNat ∧
                          steps.toNat ≤ 2 * n.toNat ∧ SoundUFRel R n.toNat ws2 ∧
                          (array (t := i32) prob ps ⋆ array (t := i32) work ws2 ⋆ F) m2)
                        (fun (_, _, steps, ()) _ => 2 * n.toNat - steps.toNat)
                        (fun J2 hJ2 => ?_) (fun J2 st2 m2 hi2 ih2 => ?_)
                      · dsimp only [wp, vals, Arg.val]
                        exact hJ2 (wt, _, 0#64, ()) mOld
                          ⟨wsI0, hwlI0, hwt, Nat.zero_le _, hufI0, hmI0⟩
                      · rcases st2 with ⟨wt2, e, steps, ⟨⟩⟩
                        rcases hi2 with ⟨ws2, hwl2, hwt2, hstp2, huf2, hml2⟩
                        simp only [Blocks.get]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hstpLt := hc
                              rename_i heLt
                              have heLtNat : e.toNat < 2 * n.toNat := by bv_omega
                              have hidx8 : ((8#64 * n + e) * 4#64).toNat / 4 =
                                  8 * n.toNat + e.toNat := by bv_omega
                              have hidx6 : ((6#64 * n + e) * 4#64).toNat / 4 =
                                  6 * n.toNat + e.toNat := by bv_omega
                              have h8lt : ((8#64 * n + e) * 4#64).toNat / 4 < ws2.length := by
                                rw [hidx8]; omega
                              have h6lt : ((6#64 * n + e) * 4#64).toNat / 4 < ws2.length := by
                                rw [hidx6]; omega
                              apply wp_call_of_spec
                              dsimp only [vals, Arg.val]
                              apply hFind
                              refine ⟨ws2, R, array (t := i32) prob ps ⋆ F,
                                by framecalc using hml2, hR, by omega, by omega,
                                (by rw [setWidth64_toNat_32]; simpa only [h3eq] using holdLt), huf2,
                                fun nr ws3 m3 hwl3 _h3 hnr _hRnr huf3 hm3 => ?_⟩
                              have hidx2nr : ((2#64 * n + nr) * 4#64).toNat / 4 =
                                  2 * n.toNat + nr.toNat := by bv_omega
                              have h2nrLt : ((2#64 * n + nr) * 4#64).toNat / 4 < ws3.length := by
                                rw [hidx2nr]; omega
                              have h8lt3 : ((8#64 * n + e) * 4#64).toNat / 4 < ws3.length := by
                                rw [hidx8]; omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i mS1 pk1 hpk1 hpk1Len hmS1 mS2 pk2 hpk2 hpk2Len hmS2
                                  subst pk2 pk1
                                  rcases (show ∃ ws5 : List (BitVec 32),
                                      ws5.length = ws.length ∧ SoundUFRel R n.toNat ws5 ∧
                                      (array (t := i32) prob ps ⋆ array (t := i32) work ws5 ⋆ F)
                                        mS2 by
                                    refine ⟨_, (List.length_set ..).trans
                                      ((List.length_set ..).trans (hwl3.trans hwl2)), ?_,
                                      by framecalc using hmS2⟩
                                    exact soundUF_set_ge
                                      (soundUF_set_ge huf3 (by rw [hidx8]; omega))
                                      (by rw [hidx2nr]; omega)) with
                                    ⟨ws5, hwl5, huf5, hm5'⟩
                                  clear hmS2 hmS1 hm3 hpk1Len hpk2Len hwl3 _h3 huf3
                                  refine wp_join_group (ts := [i64])
                                    (fun (wt3, ()) mJ2 => ∃ wsJ2 : List (BitVec 32),
                                      wsJ2.length = ws.length ∧ wt3.toNat ≤ n.toNat ∧
                                      SoundUFRel R n.toNat wsJ2 ∧
                                      (array (t := i32) prob ps ⋆
                                        array (t := i32) work wsJ2 ⋆ F) mJ2)
                                    (fun _ stJ2 mJ2 hmJ2 => ?_) (fun J3 hJ3 => ?_)
                                  · rcases stJ2 with ⟨wt3, ⟨⟩⟩
                                    rcases hmJ2 with ⟨wsJ2, hwlJ2, hwtJ2, hufJ2, hmJ2⟩
                                    simp only [Blocks.get]
                                    have hstp60 : steps.toNat < 2 ^ 60 := by omega
                                    have hstp1 : (steps + 1).toNat = steps.toNat + 1 := by
                                      bv_omega
                                    sym =>
                                      fsteps_nogrp
                                      · tactic => bv_omega
                                      · tactic =>
                                          exact ⟨wsJ2, hwlJ2, hwtJ2, by bv_omega,
                                            hufJ2, hmJ2⟩
                                  · sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hpLt := hc
                                          have hpNat : (BitVec.setWidth 64
                                              (ws2[((6#64 * n + e) * 4#64).toNat / 4]'
                                                h6lt)).toNat < n.toNat := by
                                            rw [setWidth64_toNat_32]
                                            have : (6 % 2 ^ 64 * n.toNat + e.toNat) %
                                                2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                                6 * n.toNat + e.toNat := by omega
                                            simp only [this] at hpLt
                                            rw [Nat.mod_eq_of_lt (Nat.lt_trans
                                              (BitVec.isLt _) (by decide))] at hpLt
                                            simpa only [hidx6] using hpLt
                                          apply wp_call_of_spec
                                          dsimp only [vals, Arg.val]
                                          apply hProbe
                                          refine ⟨ps, ws5, R, F,
                                            hm5', hR, hCg, hpslen, hpslt, hn1, hn32,
                                            (by rw [hwl5]; exact hfit),
                                            (by rw [hwl5]; exact hwslt), hpNat, hwt2, huf5,
                                            fun wt3 ws6 m6 hwl6 hwt3 huf6 hm6 => ?_⟩
                                          sym =>
                                            fsteps_nogrp
                                            tactic =>
                                              exact ⟨ws6, hwl6.trans hwl5, hwt3, huf6, hm6⟩
                                      · tactic => exact ⟨ws5, hwl5, hwt2, huf5, hm5'⟩
                          · tactic => exact ⟨ws2, hwl2, hwt2, huf2, hml2⟩
                          · tactic => exact ⟨ws2, hwl2, hwt2, huf2, hml2⟩
                  · tactic => exact ⟨ws', hwl', hwt, huf', by framecalc using hml⟩
          · tactic => exact hQ wt ws' ml hwl' huf' hml

end LeanQbe.T.Examples.GrindCheckers.CC
