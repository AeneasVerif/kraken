/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor
public import LeanQbe.T.Examples.Kissat.Src.Factor
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Factor.TryLitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.TryLitWp
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas

/-!
# WP Soundness Proof for `kissat_factor_try_literal`
(`Proofs.Factor.kissat_factor_try_literal`)

Verifies `Src.Factor.kissat_factor_try_literal_body` against `Spec.Factor.factorTryLiteralSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Src.Factor

/-! ## 0. Pure `Nat`/`BitVec`, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem tl_zext64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem tl_trunc32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
private theorem tl_add32 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem tl_add1_32 {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 := tl_add32 h
private theorem tl_ofNat32 {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
private theorem tl_ofNat32_eq {x : BitVec 32} {n : Nat} (h : x.toNat = n) :
    x = BitVec.ofNat 32 n := BitVec.eq_of_toNat_eq (by rw [h, tl_ofNat32 (h ▸ x.isLt)])
private theorem tl_mul4_eq (idx : BitVec 64) :
    idx * 4#64 = BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), show i32.bytes = 4 from rfl, Nat.mul_comm])
private theorem tl_addr32 (base : BitVec 64) {idx : BitVec 32} {n : Nat} (hn : idx.toNat = n) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by
  rw [tl_mul4_eq, tl_zext64, hn]
private theorem tl_addr32_64 (base : BitVec 64) {idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) := by rw [tl_mul4_eq, hn]
private theorem tl_addr8 (base : BitVec 64) {idx : BitVec 32} {n : Nat} (hn : idx.toNat = n) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * n) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [tl_zext64, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul, hn,
    Nat.mod_eq_of_lt (Nat.lt_trans (hn ▸ idx.isLt) (by decide))]
private theorem tl_2_lt_2mv {a cv mv : Nat} (ha : a < 2 * cv) (hcv : cv ≤ mv) : a < 2 * mv :=
  Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left 2 hcv)
private theorem tl_2f0_1_lt {f0 cv mv : Nat} (hf : f0 < 2 * cv) (hcv : cv ≤ mv) :
    2 * f0 + 1 < 4 * mv := by
  have h1 : 2 * (f0 + 1) ≤ 2 * (2 * mv) :=
    Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (tl_2_lt_2mv hf hcv))
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem tl_sc_mul_add_lt {k sc s : Nat} (hk : k ≤ 3) (hs : s < sc) : k * sc + s < 4 * sc :=
  Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hs _)
    (Nat.mul_le_mul_right sc (Nat.succ_le_succ hk))
private theorem tl_s_lt_4sc {sc s : Nat} (hs : s < sc) : s < 4 * sc :=
  Nat.lt_of_lt_of_le hs (Nat.le_mul_of_pos_left sc (by decide))
private theorem tl_1sc_add_lt {sc s : Nat} (hs : s < sc) : sc + s < 4 * sc := by
  simpa only [Nat.one_mul] using tl_sc_mul_add_lt (k := 1) (by decide) hs
private theorem tl_2sc_add_lt {sc s : Nat} (hs : s < sc) : 2 * sc + s < 4 * sc :=
  tl_sc_mul_add_lt (k := 2) (by decide) hs
private theorem tl_3sc_add_lt {sc s : Nat} (hs : s < sc) : 3 * sc + s < 4 * sc :=
  tl_sc_mul_add_lt (k := 3) (by decide) hs
private theorem tl_sc_mul_lt {k1 k2 sc s1 s2 : Nat} (hk : k1 < k2) (hs1 : s1 < sc) :
    k1 * sc + s1 < k2 * sc + s2 := by
  have h1 : k1 * sc + s1 < (k1 + 1) * sc := by
    rw [Nat.succ_mul]; exact Nat.add_lt_add_left hs1 _
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_right sc hk) (Nat.le_add_right _ _))
private theorem tl_ksc_toNat {k : Nat} {sc : BitVec 32} (hk : k ≤ 3) (hsc : sc.toNat ≤ 4096) :
    (BitVec.ofNat 32 k * sc).toNat = k * sc.toNat := by
  have hk32 : k < 2 ^ 32 := Nat.lt_of_le_of_lt hk (by decide)
  have hm : k * sc.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mul_le_mul hk hsc) (by decide)
  rw [BitVec.toNat_mul, tl_ofNat32 hk32, Nat.mod_eq_of_lt hm]
private theorem tl_ksc_add_toNat {k : Nat} {sc s : BitVec 32} (hk : k ≤ 3)
    (hsc : sc.toNat ≤ 4096) (hs : s.toNat ≤ sc.toNat) :
    (BitVec.ofNat 32 k * sc + s).toNat = k * sc.toNat + s.toNat := by
  have hm : k * sc.toNat + s.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul hk hsc) (Nat.le_trans hs hsc)) (by decide)
  rw [tl_add32 (by rw [tl_ksc_toNat hk hsc]; exact hm), tl_ksc_toNat hk hsc]
private theorem tl_sc_add_toNat {sc s : BitVec 32} (hsc : sc.toNat ≤ 4096)
    (hs : s.toNat ≤ sc.toNat) : (sc + s).toNat = sc.toNat + s.toNat :=
  tl_add32 (Nat.lt_of_le_of_lt (Nat.add_le_add hsc (Nat.le_trans hs hsc)) (by decide))
private theorem tl_sc_add_sub1 {sc s : BitVec 32} (hsc : sc.toNat ≤ 4096)
    (hs1 : 1 ≤ s.toNat) (hs : s.toNat ≤ sc.toNat) :
    (sc + s - 1#32).toNat = sc.toNat + (s.toNat - 1) := by
  have ha := tl_sc_add_toNat hsc hs
  have h1 : (1#32 : BitVec 32).toNat ≤ (sc + s).toNat :=
    ha.symm ▸ Nat.le_trans hs1 (Nat.le_add_left _ _)
  rw [BitVec.toNat_sub_of_le h1, ha, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.add_sub_assoc hs1]
private theorem tl_shl1_64 {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hx (by decide)) (by decide))]
private theorem tl_shl1_add1_64 {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x <<< (1 : Nat) + 1#64).toNat = 2 * x.toNat + 1 := by
  have hs := tl_shl1_64 hx
  have hlt : 2 * x.toNat + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left hx (by decide))) (by decide)
  rw [BitVec.toNat_add, hs, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt]
private theorem tl_shl2_32 {sc : BitVec 32} (hsc : sc.toNat ≤ 4096) :
    (sc <<< (2 : Nat)).toNat = 4 * sc.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 2 = 4 from rfl, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hsc) (by decide))]
private theorem tl_rem_toNat {cap : BitVec 64} {bump : BitVec 32}
    (hb : bump.toNat ≤ cap.toNat) (hcap : cap.toNat < 2 ^ 32) :
    (((cap - bump.setWidth 64).setWidth 32) >>> (1 : Nat)).toNat =
      (cap.toNat - bump.toNat) / 2 := by
  have hsub : (cap - bump.setWidth 64).toNat = cap.toNat - bump.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, tl_zext64]; exact hb), tl_zext64]
  have htr : ((cap - bump.setWidth 64).setWidth 32).toNat = cap.toNat - bump.toNat :=
    (tl_trunc32 (hsub.symm ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) hcap)).trans hsub
  rw [BitVec.toNat_ushiftRight, htr, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem tl_row0_max_props {cap : BitVec 64} {sc : BitVec 32}
    (hsc : sc.toNat ≤ 4096) (h4sc : 4 * sc.toNat ≤ cap.toNat) (hcap : cap.toNat < 2 ^ 32) :
    let hdr := sc <<< (2 : Nat)
    let rmax := ((cap - hdr.setWidth 64) / 3#64).setWidth 32
    hdr.toNat = 4 * sc.toNat ∧ 4 * sc.toNat + rmax.toNat ≤ cap.toNat := by
  intro hdr rmax
  have hhdr : hdr.toNat = 4 * sc.toNat := tl_shl2_32 hsc
  have hsub : (cap - hdr.setWidth 64).toNat = cap.toNat - 4 * sc.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, tl_zext64, hhdr]; exact h4sc),
      tl_zext64, hhdr]
  have hdiv : ((cap - hdr.setWidth 64) / 3#64).toNat = (cap.toNat - 4 * sc.toNat) / 3 := by
    rw [BitVec.toNat_udiv, hsub]; rfl
  have hle_sub : (cap.toNat - 4 * sc.toNat) / 3 ≤ cap.toNat - 4 * sc.toNat := Nat.div_le_self _ 3
  have hrm : rmax.toNat = (cap.toNat - 4 * sc.toNat) / 3 :=
    (tl_trunc32 (hdiv.symm ▸ Nat.lt_of_le_of_lt (Nat.le_trans hle_sub (Nat.sub_le _ _)) hcap)).trans
      hdiv
  exact ⟨hhdr, hrm.symm ▸ Nat.add_comm _ _ ▸ Nat.add_le_of_le_sub h4sc hle_sub⟩

private theorem tl_sr {A B C : Mem 64 → Prop} {m : Mem 64} (h : ((A ⋆ B) ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h
private theorem tl_sl {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    ((A ⋆ B) ⋆ C) m := (sep_assoc A B C).symm ▸ h
private theorem tl_rot2 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (B ⋆ (A ⋆ C)) m := by rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem tl_rot3 {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ (C ⋆ D))) m) :
    (C ⋆ (A ⋆ (B ⋆ D))) m := tl_rot2 (sep_mono_r (fun _ => tl_rot2) h)
private theorem tl_rot4 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ E)))) m :=
  tl_rot2 (sep_mono_r (fun _ => tl_rot3) h)
private theorem tl_rot5 {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m) : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ F))))) m :=
  tl_rot2 (sep_mono_r (fun _ => tl_rot4) h)
private theorem tl_carve_sub {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {sub rest : List ArrayFieldTag} {R : Mem 64 → Prop} {m : Mem 64}
    (hsp : ArrSet h factorTryLitArrs vs = (ArrSet h sub vs ⋆ ArrSet h rest vs))
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆ (ArrSet h rest vs ⋆ R)) m :=
  tl_sl (sep_mono_r (fun _ => tl_sr) (tl_sr (hsp ▸ hm)))
private theorem tl_uncarve_sub {hp : BitVec 64} {h h' : FullHdr} {vs vs' : ArrVals}
    {sub rest : List ArrayFieldTag} {R : Mem 64 → Prop} {m : Mem 64}
    (hsp : ArrSet h' factorTryLitArrs vs' = (ArrSet h' sub vs' ⋆ ArrSet h' rest vs'))
    (hrest : ArrSet h' rest vs' = ArrSet h rest vs)
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆ (ArrSet h rest vs ⋆ R)) m) :
    (Eq (h'.At hp) ⋆ ArrSet h' factorTryLitArrs vs' ⋆ R) m := by
  rw [hsp, hrest]; exact tl_sl (sep_mono_r (fun _ => tl_sl) (tl_sr hm))
private theorem tl_split_clear {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs ⋆ R) m) :
    (array (t := i8) h.lit_mark vs.lit_mark ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (Eq (h.At hp) ⋆ ArrSet h tryLitClearRest vs ⋆ R)) m := by
  rw [tryLit_split_clear_eq] at hm; simp only [sep_assoc] at hm ⊢
  exact sep_mono_r (fun _ => tl_rot2) (tl_rot2 hm)
private theorem tl_unsplit_clear {hp : BitVec 64} {h : FullHdr} {vs vs' : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hrest : ArrSet h tryLitClearRest vs' = ArrSet h tryLitClearRest vs)
    (hm : (array (t := i8) h.lit_mark vs'.lit_mark ⋆
      array (t := i32) h.scratch_buf vs'.scratch_buf ⋆
      (Eq (h.At hp) ⋆ ArrSet h tryLitClearRest vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs' ⋆ R) m := by
  rw [tryLit_split_clear_eq, hrest]; simp only [sep_assoc] at hm ⊢
  exact tl_rot2 (sep_mono_r (fun _ => tl_rot2) hm)
private theorem tl_focus_clear_sb {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs ⋆ R) m) :
    (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ (array (t := i8) h.lit_mark vs.lit_mark ⋆
      (Eq (h.At hp) ⋆ ArrSet h tryLitClearRest vs ⋆ R))) m :=
  tl_rot2 (tl_sr (tl_split_clear hm))
private theorem tl_split_r0 {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs ⋆ R) m) :
    (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        ArrSet h tryLitRow0Rest vs ⋆ R)) m := by
  rw [tryLit_split_row0_eq] at hm; simp only [sep_assoc] at hm ⊢
  exact sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => tl_rot3)))
    (sep_mono_r (fun _ => sep_mono_r (fun _ => tl_rot3))
      (sep_mono_r (fun _ => tl_rot3) (tl_rot2 hm)))
private theorem tl_unsplit_r0_sb {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {sb : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.scratch_buf sb ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        ArrSet h tryLitRow0Rest vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs (vs.set .scratch_buf sb) ⋆ R) m := by
  rw [tryLit_split_row0_eq, ArrSet.set_of_not_mem (a := .scratch_buf) (by decide) sb]
  simp only [sep_assoc] at hm ⊢
  exact sep_mono_r (fun _ => sep_mono_r (fun _ => tl_rot4)) (tl_rot5 hm)
private theorem tl_focus_r0_val {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs ⋆ R) m) :
    (array (t := i8) h.values vs.values ⋆ (array (t := i32) h.arena vs.arena ⋆
      (array (t := i32) h.watch_stk vs.watch_stk ⋆ (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
          ArrSet h tryLitRow0Rest vs ⋆ R))))) m :=
  tl_sr (tl_sr (tl_sr (tl_split_r0 hm)))
private theorem tl_focus_r0_wv {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        ArrSet h tryLitRow0Rest vs ⋆ R)) m) :
    (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i8) h.values vs.values ⋆
      (array (t := i32) h.arena vs.arena ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
        (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
          (Eq (h.At hp) ⋆ (ArrSet h tryLitRow0Rest vs ⋆ R))))))) m := by
  simp only [sep_assoc] at hm
  exact tl_rot2 (sep_mono_r (fun _ => tl_rot5) hm)

private def tlLdHdr (hp : BitVec 64) (off : Nat)
    (k : BitVec 64 → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p => .load i64 (.var p.1) k
private def tlStHdr (hp : BitVec 64) (off : Nat) (v : Arg Val i64)
    (k : Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
    .store (t := i64) v (.var p.1) k
private def tlLd32 (b : BitVec 64) (idx : BitVec 32)
    (k : BitVec 32 → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var b, .var p2.1, ())) fun p3 => .load i32 (.var p3.1) k
private def tlLd32_64 (b idx : BitVec 64)
    (k : BitVec 32 → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  .let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var b, .var p2.1, ())) fun p3 => .load i32 (.var p3.1) k
private def tlSt32 (b : BitVec 64) (idx : BitVec 32) (v : Arg Val i32)
    (k : Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var b, .var p2.1, ())) fun p3 => .store (t := i32) v (.var p3.1) k
private def tlSt32_64 (b idx : BitVec 64) (v : Arg Val i32)
    (k : Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  .let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun p2 =>
  .let_ (Op.mk (.add i64) (.var b, .var p2.1, ())) fun p3 => .store (t := i32) v (.var p3.1) k
private def tlLd8 (b : BitVec 64) (idx : BitVec 32)
    (k : BitVec 8 → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var b, .var p1.1, ())) fun p2 => .load i8 (.var p2.1) k
private def tlSt8 (b : BitVec 64) (idx v : BitVec 32)
    (k : Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
  .let_ (Op.mk (.add i64) (.var b, .var p1.1, ())) fun p2 =>
  .let_ (Op.mk (.trunc 32 8) (.imm v, ())) fun p3 => .store (t := i8) (.var p3.1) (.var p2.1) k
private def tlJnzCmp (op : CmpOp) {n : Nat} (a b : Arg Val (.bits n))
    (e₁ e₂ : Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  .let_ (Op.mk (.cmp op (.bits n) .bool rfl) (a, b, ())) fun c => .jnz (.var c.1) e₁ e₂

section HeadKit
variable {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
private theorem tl_ld_hdr {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : BitVec 64 → Expr Val Cont [Ty.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) : wp Γ Q X (tlLdHdr hp off k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)
private theorem tl_st_hdr {hp : BitVec 64} {h h' : FullHdr} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont [Ty.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X (tlStHdr hp off v k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'
private theorem tl_ld_i32_32 {R : Mem 64 → Prop} {base : BitVec 64} {idx : BitVec 32}
    {xs : List (BitVec 32)} {n : Nat} {k : BitVec 32 → Expr Val Cont [Ty.bool]}
    (hn : idx.toNat = n) (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[n]'hlt)) m) : wp Γ Q X (tlLd32 base idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (tl_addr32 base hn) hlt hm hk
private theorem tl_ld_i32_64 {R : Mem 64 → Prop} {base idx : BitVec 64}
    {xs : List (BitVec 32)} {n : Nat} {k : BitVec 32 → Expr Val Cont [Ty.bool]}
    (hn : idx.toNat = n) (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[n]'hlt)) m) : wp Γ Q X (tlLd32_64 base idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (tl_addr32_64 base hn) hlt hm hk
private theorem tl_st_i32_32 {R : Mem 64 → Prop} {base : BitVec 64} {idx : BitVec 32}
    {xs : List (BitVec 32)} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont [Ty.bool]}
    (hn : idx.toNat = n) (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (tlSt32 base idx v k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (tl_addr32 base hn) hlt hm hk
private theorem tl_st_i32_64 {R : Mem 64 → Prop} {base idx : BitVec 64}
    {xs : List (BitVec 32)} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont [Ty.bool]}
    (hn : idx.toNat = n) (hlt : n < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (tlSt32_64 base idx v k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (tl_addr32_64 base hn) hlt hm hk
private theorem tl_ld_i8_32 {R : Mem 64 → Prop} {base : BitVec 64} {idx : BitVec 32}
    {xs : List (BitVec 8)} {n : Nat} {k : BitVec 8 → Expr Val Cont [Ty.bool]}
    (hn : idx.toNat = n) (hlt : n < xs.length) (hm : (array (t := i8) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[n]'hlt)) m) : wp Γ Q X (tlLd8 base idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (tl_addr8 base hn) hlt hm hk
private theorem tl_st_i8_32 {R : Mem 64 → Prop} {base : BitVec 64} {idx v : BitVec 32}
    {xs : List (BitVec 8)} {n : Nat} {k : Expr Val Cont [Ty.bool]}
    (hn : idx.toNat = n) (hlt : n < xs.length) (hm : (array (t := i8) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i8) base (xs.set n (v.setWidth 8)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (tlSt8 base idx v k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    wp_store_array (t := i8) (by decide) (tl_addr8 base hn) hlt hm hk
private theorem tl_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [Ty.bool]}
    (h1 : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (h2 : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (tlJnzCmp .ult a b e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => h1 (of_decide_eq_true ht)) (fun hf => h2 (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem tl_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [Ty.bool]}
    (h1 : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₁ m)
    (h2 : b.val.toNat < a.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (tlJnzCmp .ule a b e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
    (fun ht => h1 (of_decide_eq_true ht)) (fun hf => h2 (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem tl_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [Ty.bool]}
    (h1 : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (h2 : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (tlJnzCmp .ugt a b e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => h1 (of_decide_eq_true ht)) (fun hf => h2 (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem tl_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [Ty.bool]}
    (h1 : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₁ m)
    (h2 : a.val.toNat < b.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (tlJnzCmp .uge a b e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun ht => h1 (of_decide_eq_true ht)) (fun hf => h2 (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem tl_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont [Ty.bool]}
    (h1 : a.val = b.val → wp Γ Q X e₁ m) (h2 : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (tlJnzCmp .eq a b e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => h1 (beq_iff_eq.mp ht)) (fun hf => h2 (beq_eq_false_iff_ne.mp hf))
end HeadKit

/-! ## 1. Exact C0 Phase ASTs & State Predicates -/

private noncomputable def tryLitPostRow0Expr (hp lmPtr scrPtr cap initLits : BitVec 64)
    (sc f0 hdr_sz r0n : BitVec 32) (fticks : BitVec 64) : Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i64]])
    (fun _ => Blocks.cons (fun p_39 =>
      tlStHdr hp 1136 (.var p_39.fst) <| tlJnzCmp .ult (.var r0n) (.imm 2) (.ret (.imm false, ()))
      (tlLdHdr hp 1008 fun ld_12 =>
       cLet (OpCode.sext 32 64) (.imm (t := i32) 0, ()) fun p_43 =>
       tlSt32_64 scrPtr p_43.fst (.var f0) <| tlSt32 scrPtr sc (.var hdr_sz) <|
       cLet (OpCode.mul i32) (.imm 2, .var sc, ()) fun p_49 =>
       tlSt32 scrPtr p_49.fst (.var r0n) <|
       cLet (OpCode.mul i32) (.imm 3, .var sc, ()) fun p_53 =>
       tlSt32 scrPtr p_53.fst (.var hdr_sz) <|
       cLet (OpCode.add i32) (.var hdr_sz, .var r0n, ()) fun p_57 =>
       tlSt8 lmPtr f0 1 <|
       tryLitStepLoopExpr hp lmPtr scrPtr cap initLits ld_12 sc f0 p_57.fst r0n)) Blocks.nil)
    (fun Js => tlLdHdr hp 1136 fun ld => tlJnzCmp .ugt (.var ld) (.var fticks)
      (tlLdHdr hp 1136 fun ld => cLet (OpCode.sub i64) (.var ld, .var fticks, ()) fun p =>
       .jump Js.fst (.var p.fst, ()))
      (.jump Js.fst (.imm (t := i64) 0, ())))

private noncomputable def tryLitRow0PhaseExpr
    (hp init_cv valPtr wvPtr arPtr stkPtr lmPtr scrPtr cap : BitVec 64)
    (sc f0 : BitVec 32) : Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i64]])
    (fun _ => Blocks.cons (fun p_17 =>
      cLet (OpCode.shl i32) (.var sc, .imm 2, ()) fun p_18 =>
      cLet (OpCode.zext 32 64) (.var p_18.fst, ()) fun p_19 =>
      cLet (OpCode.sub i64) (.var cap, .var p_19.fst, ()) fun p_20 =>
      cLet (OpCode.udiv 64) (.var p_20.fst, .imm 3, ()) fun p_21 =>
      cLet (OpCode.trunc 64 32) (.var p_21.fst, ()) fun p_22 =>
      tlJnzCmp .ult (.var p_22.fst) (.imm 2) (.ret (.imm false, ()))
      (cLet (OpCode.zext 32 64) (.var f0, ()) fun p_24 =>
       cLet (OpCode.sext 32 64) (.imm (t := i32) 1, ()) fun p_25 =>
       cLet (OpCode.shl i64) (.var p_24.fst, .var p_25.fst, ()) fun p_26 =>
       tlLd32_64 wvPtr p_26.fst fun ld_10 =>
       cLet (OpCode.zext 32 64) (.var ld_10, ()) fun p_29 =>
       cLet (OpCode.zext 32 64) (.var f0, ()) fun p_30 =>
       cLet (OpCode.sext 32 64) (.imm (t := i32) 1, ()) fun p_31 =>
       cLet (OpCode.shl i64) (.var p_30.fst, .var p_31.fst, ()) fun p_32 =>
       cLet (OpCode.add i64) (.var p_32.fst, .imm 1, ()) fun p_33 =>
       tlLd32_64 wvPtr p_33.fst fun ld_11 =>
       cLet (OpCode.zext 32 64) (.var ld_11, ()) fun p_36 =>
       tryLitRow0LoopExpr valPtr arPtr stkPtr scrPtr p_29.fst p_36.fst p_18.fst p_22.fst f0
         fun p_37 =>
       tryLitPostRow0Expr hp lmPtr scrPtr cap p_17.fst sc f0 p_18.fst p_37.snd.fst
         p_37.snd.snd.fst)) Blocks.nil)
    (fun Js => tlLdHdr hp 776 fun ld => tlJnzCmp .ule (.var init_cv) (.var ld)
      (cLet (OpCode.sext 32 64) (.imm (t := i32) 1, ()) fun p =>
       cLet (OpCode.shl i64) (.var init_cv, .var p.fst, ()) fun p => .jump Js.fst (.var p.fst, ()))
      (tlLdHdr hp 776 fun ld => cLet (OpCode.sext 32 64) (.imm (t := i32) 1, ()) fun p =>
       cLet (OpCode.shl i64) (.var ld, .var p.fst, ()) fun p => .jump Js.fst (.var p.fst, ())))

private noncomputable def tryLitCheckValExpr (hp init_cv cap : BitVec 64) (sc f0 : BitVec 32) :
    Expr Val Cont [Ty.bool] :=
  tlLdHdr hp 64 fun ld_3 => tlLdHdr hp 104 fun ld_4 => tlLdHdr hp 120 fun ld_5 =>
  tlLdHdr hp 112 fun ld_6 => tlLdHdr hp 808 fun ld_7 => tlLdHdr hp 920 fun ld_8 =>
  tlLd8 ld_3 f0 fun ld_9 =>
  cLet (OpCode.trunc 32 8) (.imm (t := i32) 0, ()) fun p_13 =>
  cLet (OpCode.sext 8 32) (.var ld_9, ()) fun p_14 =>
  cLet (OpCode.sext 8 32) (.var p_13.fst, ()) fun p_15 =>
  tlJnzCmp .ne (.var p_14.fst) (.var p_15.fst) (.ret (.imm false, ()))
    (tryLitRow0PhaseExpr hp init_cv ld_3 ld_4 ld_6 ld_5 ld_7 ld_8 cap sc f0)

private noncomputable def tryLitBodySkel (a : Tup Val [i64, i32, i64]) : Expr Val Cont [Ty.bool] :=
  tlLdHdr a.fst 928 fun ld =>
  Expr.call (as := [i64]) (bs := [i32]) "kissat_factor_steps_cap" (.var ld, ()) fun p =>
  tlLdHdr a.fst 776 fun ld_1 => tlLdHdr a.fst 768 fun ld_2 =>
  tlJnzCmp .uge (.var ld_1) (.var ld_2) (.ret (.imm false, ()))
    (tlJnzCmp .eq (.var p.fst) (.imm 0) (.ret (.imm false, ()))
      (tryLitCheckValExpr a.fst a.snd.snd.fst ld p.fst a.snd.fst))

private theorem tryLit_body_eq (a : Tup Val [i64, i32, i64]) :
    tryLitBodySkel a = kissat_factor_try_literal_body Val Cont a := rfl

private def TryLitExitInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h h_0 : FullHdr) (vs : ArrVals) (hp : BitVec 64) (sc : BitVec 32)
    (R : Mem 64 → Prop) (bump_bv step best_k : BitVec 32)
    (h_e : FullHdr) (vs_e : ArrVals) (m' : Mem 64) : Prop :=
  h_e = h.set_ant_sz h_e.ant_sz ∧
  FactorHdrBounds h_e ∧ ArrLensOk h_e factorTryLitArrs vs_e ∧
  FactorWitnessInv F0 F_cur h_e vs_e ∧ ArenaVarsNodup h_e.arena_len.toNat vs_e.arena ∧
  MrkZero h_e vs_e ∧ h_e.dense_mode ≠ 0#64 ∧ h_e.cur_level = 0#64 ∧
  (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
    r ∈ arenaClauseRefs vs_e.arena h_e.arena_len.toNat) ∧
  vs_e.glue_used = vs.glue_used ∧ h_e.lit_mark = h_0.lit_mark ∧
  h_e.scratch_buf = h_0.scratch_buf ∧ h_e.scratch_cap = h_0.scratch_cap ∧
  1 ≤ step.toNat ∧ step.toNat ≤ sc.toNat ∧ 4 * sc.toNat ≤ bump_bv.toNat ∧
  bump_bv.toNat ≤ h_e.scratch_cap.toNat ∧
  (best_k = 0#32 ∨ (1 ≤ best_k.toNat ∧ best_k.toNat < step.toNat)) ∧
  TryLitClearInv h_e vs_e 0 step.toNat ∧
  FactorBvaMatrixInv F_cur h_e vs_e step.toNat bump_bv.toNat ∧
  FactorBvaLayout h_e vs_e step.toNat ∧
  (Eq (h_e.At hp) ⋆ ArrSet h_e factorTryLitArrs vs_e ⋆ R) m'

private def TryLitPostQ (F0 : CNF Nat) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (hp : BitVec 64) (Q : Post [Ty.bool]) : Prop :=
  ∀ (ok : Bool) (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom'
      bva' asz' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
    have h' := factorTryLitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
      oom' bva' asz' rsz'
    FactorHdrBounds h' → ArrLensOk h' factorTryLitArrs vs' →
      (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → LmZero h' vs' →
      h'.dense_mode ≠ 0#64 → h.cur_vars.toNat ≤ h'.cur_vars.toNat →
      h.arena_len.toNat ≤ h'.arena_len.toNat →
      (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
        r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      h.trail_end.toNat ≤ h'.trail_end.toNat →
      vs'.glue_used[23]? = vs.glue_used[23]? →
      (ok = true → h.cur_vars.toNat < h'.cur_vars.toNat ∧
        ∃ bk, FactorBvaCommittedOk h' vs' bk) →
      (Eq (h'.At hp) ⋆ ArrSet h' factorTryLitArrs vs' ⋆ R) m' → Q (ok, ()) m'

/-! ## 2. After-Filter & Pick-Post WP Proofs -/

private noncomputable def tryLitAfterFilterExpr (lmPtr scrPtr elimBound : BitVec 64)
    (sc bump_bv step best_k : BitVec 32) (best_red : BitVec 64)
    (par_off best_lit new_qn : BitVec 32)
    (Js Js_1 : Cont [i32, i32, i32, i32, i64]) : Expr Val Cont [Ty.bool] :=
  tlJnzCmp .ult (.var new_qn) (.imm 2)
    (tlSt8 lmPtr best_lit 0 <|
     .jump Js (.var bump_bv, .var step, .var new_qn, .var best_k, .var best_red, ()))
    (tlSt32 scrPtr step (.var best_lit) <|
     cLet (OpCode.add i32) (.var sc, .var step, ()) fun p_88 =>
     tlSt32 scrPtr p_88.fst (.var bump_bv) <|
     cLet (OpCode.mul i32) (.imm 2, .var sc, ()) fun p_92 =>
     cLet (OpCode.add i32) (.var p_92.fst, .var step, ()) fun p_93 =>
     tlSt32 scrPtr p_93.fst (.var new_qn) <|
     cLet (OpCode.mul i32) (.imm 3, .var sc, ()) fun p =>
     cLet (OpCode.add i32) (.var p.fst, .var step, ()) fun p =>
     tlSt32 scrPtr p.fst (.var par_off) <|
     cLet (OpCode.add i32) (.var par_off, .var new_qn, ()) fun p =>
     cLet (OpCode.add i32) (.var step, .imm 1, ()) fun p_100 =>
     cLet (OpCode.zext 32 64) (.var p_100.fst, ()) fun p_101 =>
     cLet (OpCode.zext 32 64) (.var new_qn, ()) fun p_102 =>
     cLet (OpCode.mul i64) (.var p_101.fst, .var p_102.fst, ()) fun p_103 =>
     cLet (OpCode.add i64) (.var p_101.fst, .var p_102.fst, ()) fun p_104 =>
     Expr.group (sig := [[i32, i64]])
       (fun _ => Blocks.cons (fun p_105 =>
         .jump Js_1 (.var p.fst, .var p_100.fst, .var new_qn, .var p_105.fst,
           .var p_105.snd.fst, ())) Blocks.nil)
       (fun Js_3 => tryLitBestRedExpr elimBound step best_k p_100.fst best_red p_103.fst
         p_104.fst Js_3.fst))

private theorem tryLitAfterFilter_raw_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {lmPtr scrPtr elimBound : BitVec 64}
    {sc bump_bv step best_k max_new best_lit new_qn : BitVec 32}
    {best_red : BitVec 64} {lm1 : List (BitVec 8)} {sb_f : List (BitVec 32)}
    {R_ls : Mem 64 → Prop} {m_f : Mem 64}
    {Js Js_1 : Cont [i32, i32, i32, i32, i64]}
    (hsc_le : sc.toNat ≤ 4096) (hstep1 : 1 ≤ step.toNat) (hstep_lt : step.toNat < sc.toNat)
    (hblo : 4 * sc.toNat ≤ bump_bv.toNat) (hbhi : bump_bv.toNat ≤ sb_f.length)
    (hbk : best_k = 0#32 ∨ (1 ≤ best_k.toNat ∧ best_k.toNat < step.toNat))
    (h_bl_lm : best_lit.toNat < lm1.length)
    (hm_ls : (array (t := i8) lmPtr lm1 ⋆ array (t := i32) scrPtr sb_f ⋆ R_ls) m_f)
    (hLt2 : ∀ m_clr,
      (array (t := i8) lmPtr (lm1.set best_lit.toNat 0#8) ⋆ array (t := i32) scrPtr sb_f ⋆ R_ls)
        m_clr → Js (bump_bv, step, new_qn, best_k, best_red, ()) m_clr)
    (hGe2 : 2 ≤ new_qn.toNat →
      let pk1 := sb_f.set step.toNat best_lit
      let pk2 := pk1.set (sc.toNat + step.toNat) bump_bv
      let pk3 := pk2.set (2 * sc.toNat + step.toNat) new_qn
      let pk4 := pk3.set (3 * sc.toNat + step.toNat) (bump_bv + max_new)
      ∀ (bk' : BitVec 32) (br' : BitVec 64) (m_5 : Mem 64),
        (bk' = 0#32 ∨ (1 ≤ bk'.toNat ∧ bk'.toNat < (step + 1#32).toNat)) →
        (array (t := i8) lmPtr lm1 ⋆ array (t := i32) scrPtr pk4 ⋆ R_ls) m_5 →
        Js_1 ((bump_bv + max_new) + new_qn, step + 1#32, new_qn, bk', br', ()) m_5) :
    wp Γ Q X (tryLitAfterFilterExpr lmPtr scrPtr elimBound sc bump_bv step best_k
      best_red (bump_bv + max_new) best_lit new_qn Js Js_1) m_f := by
  unfold tryLitAfterFilterExpr
  refine tl_jnz_ult
    (fun _ => tl_st_i8_32 rfl h_bl_lm (tl_sr hm_ls) fun m_clr hm_clr =>
      head_wp_jump rfl rfl (hLt2 m_clr (tl_sl hm_clr)))
    (fun hnqn_ge2 => ?_)
  have h4sc_sb : 4 * sc.toNat ≤ sb_f.length := Nat.le_trans hblo hbhi
  have h0_lt : step.toNat < sb_f.length := Nat.lt_of_lt_of_le (tl_s_lt_4sc hstep_lt) h4sc_sb
  have h1_lt : sc.toNat + step.toNat < (sb_f.set step.toNat best_lit).length := by
    rw [List.length_set]; exact Nat.lt_of_lt_of_le (tl_1sc_add_lt hstep_lt) h4sc_sb
  have h2_lt : 2 * sc.toNat + step.toNat <
      ((sb_f.set step.toNat best_lit).set (sc.toNat + step.toNat) bump_bv).length := by
    rw [List.length_set, List.length_set]; exact Nat.lt_of_lt_of_le (tl_2sc_add_lt hstep_lt) h4sc_sb
  have h3_lt : 3 * sc.toNat + step.toNat <
      (((sb_f.set step.toNat best_lit).set (sc.toNat + step.toNat) bump_bv).set
        (2 * sc.toNat + step.toNat) new_qn).length := by
    rw [List.length_set, List.length_set, List.length_set]
    exact Nat.lt_of_lt_of_le (tl_3sc_add_lt hstep_lt) h4sc_sb
  have hs_le := Nat.le_of_lt hstep_lt
  refine tl_st_i32_32 rfl h0_lt (tl_rot2 (tl_sr hm_ls)) fun m1 hm1 =>
    head_wp_add rfl rfl <| tl_st_i32_32 (tl_sc_add_toNat hsc_le hs_le) h1_lt hm1 fun m2 hm2 =>
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    tl_st_i32_32 (tl_ksc_add_toNat (k := 2) (by decide) hsc_le hs_le) h2_lt hm2 fun m3 hm3 =>
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    tl_st_i32_32 (tl_ksc_add_toNat (k := 3) (by decide) hsc_le hs_le) h3_lt hm3 fun m_5 hm_5 =>
    head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_join_state (α := BitVec 32 × BitVec 64) (fun st => (st.1, st.2, ()))
      (fun st m'' =>
        (st.1 = 0#32 ∨ (1 ≤ st.1.toNat ∧ st.1.toNat < (step + 1#32).toNat)) ∧ m'' = m_5)
      (fun _ st _ hst => by
        rcases hst with ⟨hbk', hmeq⟩; rw [hmeq]; dsimp only [Blocks.get]
        exact head_wp_jump rfl rfl (hGe2 hnqn_ge2 st.1 st.2 m_5 hbk' (tl_sl (tl_rot2 hm_5))))
      fun _ hJs_3 => tryLitBestRed_wp hstep1
        (Nat.lt_trans hstep_lt (Nat.lt_of_le_of_lt hsc_le (by decide))) hbk
        fun bk br hbk' => hJs_3 (bk, br) m_5 ⟨hbk', rfl⟩

private theorem tryLitAfterFilter_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h_0 h_s h_f : FullHdr} {vs vs_p : ArrVals} {R : Mem 64 → Prop} {m_f : Mem 64}
    {hp elimBound : BitVec 64} {sc bump_bv step best_k max_new best_lit new_qn : BitVec 32}
    {best_red : BitVec 64} {sb_f : List (BitVec 32)}
    {Js Js_1 : Cont [i32, i32, i32, i32, i64]}
    (h_is_f : h_f = h_s.set_ant_sz h_f.ant_sz) (h_ant_s : h_s = h.set_ant_sz h_s.ant_sz)
    (hb_s : FactorHdrBounds h_s) (hlen_p : ArrLensOk h_s factorTryLitArrs vs_p)
    (hw_p : FactorWitnessInv F0 F_cur h_s vs_p)
    (hnod_p : ArenaVarsNodup h_s.arena_len.toNat vs_p.arena)
    (hmrk_p : MrkZero h_s vs_p) (hdm_s : h_s.dense_mode ≠ 0#64) (hlv_s : h_s.cur_level = 0#64)
    (har_p : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs vs_p.arena h_s.arena_len.toNat)
    (hgu_p : vs_p.glue_used = vs.glue_used)
    (hlmp_s : h_s.lit_mark = h_0.lit_mark) (hscp_s : h_s.scratch_buf = h_0.scratch_buf)
    (hscc_s : h_s.scratch_cap = h_0.scratch_cap)
    (hsc_def : sc.toNat = factorStepsCap h_0.scratch_cap.toNat) (hsc_le : sc.toNat ≤ 4096)
    (hstep1 : 1 ≤ step.toNat) (hstep_lt : step.toNat < sc.toNat)
    (hblo : 4 * sc.toNat ≤ bump_bv.toNat) (hbhi : bump_bv.toNat ≤ h_s.scratch_cap.toNat)
    (hbk : best_k = 0#32 ∨ (1 ≤ best_k.toNat ∧ best_k.toNat < step.toNat))
    (hcnt_p : TryLitCountedInv h_s vs_p step.toNat)
    (hmat_p : FactorBvaMatrixInv F_cur h_s vs_p step.toNat bump_bv.toNat)
    (hlay_p : FactorBvaLayout h_s vs_p step.toNat)
    (hbest_lt : best_lit.toNat < 2 * h_s.cur_vars.toNat)
    (hbump2_le : bump_bv.toNat + 2 * max_new.toNat ≤ h_s.scratch_cap.toNat)
    (hpar_eq : (bump_bv + max_new).toNat = bump_bv.toNat + max_new.toNat)
    (hcur_qn_nat : (vs_p.scratch_buf[2 * factorStepsCap h_s.scratch_cap.toNat +
        (step.toNat - 1)]?.getD 0#32).toNat =
      (vs_p.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32).toNat)
    (hcur_le : new_qn.toNat ≤
      (vs_p.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32).toNat)
    (hsb_len : sb_f.length = h_s.scratch_cap.toNat) (hnqn_le : new_qn.toNat ≤ max_new.toNat)
    (hsb_pres : ∀ idx < h_s.scratch_cap.toNat,
      ¬(bump_bv.toNat ≤ idx ∧ idx < bump_bv.toNat + max_new.toNat) →
      ¬((bump_bv + max_new).toNat ≤ idx ∧ idx < (bump_bv + max_new).toNat + max_new.toNat) →
      sb_f[idx]? = vs_p.scratch_buf[idx]?)
    (hnm : ∀ nm < new_qn.toNat,
      have sc_n := factorStepsCap h_s.scratch_cap.toNat
      have pi := (sb_f[bump_bv.toNat + max_new.toNat + nm]?.getD 0#32).toNat
      have nw := sb_f[bump_bv.toNat + nm]?.getD 0#32
      pi < (vs_p.scratch_buf[2 * sc_n + (step.toNat - 1)]?.getD 0#32).toNat ∧
        ∃ res, (∀ x ∈ res, x < 2 * h_s.cur_vars.toNat) ∧ (res.map (· / 2)).Nodup ∧
          FactorRowEntryOk F_cur h_s.cur_vars.toNat h_s.arena_len.toNat vs_p.arena
            (vs_p.scratch_buf[step.toNat - 1]?.getD 0#32).toNat
            (vs_p.scratch_buf[(vs_p.scratch_buf[sc_n + (step.toNat - 1)]?.getD
              0#32).toNat + pi]?.getD 0#32) res ∧
          FactorRowEntryOk F_cur h_s.cur_vars.toNat h_s.arena_len.toNat vs_p.arena
            best_lit.toNat nw res ∧
          (∀ t < step.toNat,
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause ((vs_p.scratch_buf[t]?.getD 0#32).toNat :: res))) ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause (best_lit.toNat :: res)))
    (hm_f : (Eq (h_f.At hp) ⋆ ArrSet h_f factorTryLitArrs
      ((vs_p.set .lit_mark (vs_p.lit_mark.set best_lit.toNat 1#8)).set .scratch_buf sb_f) ⋆ R) m_f)
    (hJs : ∀ b s cq bk br h_x vs_x m',
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m' →
      Js (b, s, cq, bk, br, ()) m')
    (hJs1 : ∀ b s cq bk br h_x vs_x m',
      sc.toNat - s.toNat < sc.toNat - step.toNat →
      cq = vs_x.scratch_buf[2 * sc.toNat + (s.toNat - 1)]?.getD 0#32 →
      TryLitCountedInv h_x vs_x s.toNat →
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m' →
      Js_1 (b, s, cq, bk, br, ()) m') :
    wp Γ Q X (tryLitAfterFilterExpr h_s.lit_mark h_s.scratch_buf elimBound sc bump_bv step best_k
      best_red (bump_bv + max_new) best_lit new_qn Js Js_1) m_f := by
  let lm1 := vs_p.lit_mark.set best_lit.toNat 1#8
  let vs_f0 := vs_p.set .scratch_buf sb_f
  let vs_f := (vs_p.set .lit_mark lm1).set .scratch_buf sb_f
  have h_is_ant_f : h_f = h.set_ant_sz h_f.ant_sz := by rw [h_is_f, h_ant_s]; rfl
  have h_cfg_f : h_s.CfgEq h_f := by rw [h_is_f]; exact FullHdr.CfgEq.refl h_s
  have hb_f : FactorHdrBounds h_f := by rw [h_is_f]; exact factorHdrBounds_set_ant_sz hb_s _
  have hlm_p_len : vs_p.lit_mark.length = 2 * h_s.max_vars.toNat := hlen_p .lit_mark (by decide)
  have hlm1_len : lm1.length = 2 * h_s.max_vars.toNat := List.length_set.trans hlm_p_len
  have hlen_f : ArrLensOk h_f factorTryLitArrs vs_f :=
    tryLit_arrLensOk_congr_hdr h_cfg_f
      (tryLit_arrLensOk_set hsb_len (tryLit_arrLensOk_set hlm1_len hlen_p))
  have hw_f : FactorWitnessInv F0 F_cur h_f vs_f := by
    rw [h_is_f]
    exact tryLit_witnessInv_congr_ws hw_p hlv_s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hnod_f : ArenaVarsNodup h_f.arena_len.toNat vs_f.arena := by rw [h_is_f]; exact hnod_p
  have hmrk_f : MrkZero h_f vs_f := by rw [h_is_f]; exact tryLit_mrkZero_of_eq_arr rfl rfl hmrk_p
  have hdm_f : h_f.dense_mode ≠ 0#64 := by rw [h_is_f]; exact hdm_s
  have hlv_f : h_f.cur_level = 0#64 := by rw [h_is_f]; exact hlv_s
  have har_f : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs vs_f.arena h_f.arena_len.toNat := by
    rw [show h_f.arena_len = h_s.arena_len from by rw [h_is_f]; rfl]; exact har_p
  have hlmp_f : h_f.lit_mark = h_0.lit_mark := by rw [h_is_f]; exact hlmp_s
  have hscp_f : h_f.scratch_buf = h_0.scratch_buf := by rw [h_is_f]; exact hscp_s
  have hscc_f : h_f.scratch_cap = h_0.scratch_cap := by rw [h_is_f]; exact hscc_s
  have h_lm_sf : h_s.lit_mark = h_f.lit_mark := by rw [h_is_f]; rfl
  have h_sc_sf : h_s.scratch_buf = h_f.scratch_buf := by rw [h_is_f]; rfl
  have hcv_f : h_f.cur_vars = h_s.cur_vars := by rw [h_is_f]; rfl
  have hmv_f : h_f.max_vars = h_s.max_vars := by rw [h_is_f]; rfl
  have hsc_cap_f : h_f.scratch_cap = h_s.scratch_cap := by rw [h_is_f]; rfl
  have hsc_fs : h_f.scratch_cap.toNat = h_s.scratch_cap.toNat := congrArg BitVec.toNat hsc_cap_f
  have hsc_s : factorStepsCap h_s.scratch_cap.toNat = sc.toNat := by rw [hscc_s, ← hsc_def]
  have hsb_below : ∀ idx < bump_bv.toNat, sb_f[idx]? = vs_p.scratch_buf[idx]? := fun idx hi =>
    hsb_pres idx (Nat.lt_of_lt_of_le hi hbhi) (fun h => Nat.not_le_of_gt hi h.1)
      (fun h => Nat.not_le_of_gt hi (Nat.le_trans (Nat.le_add_right _ _) (hpar_eq ▸ h.1)))
  have hcnt_f0 : TryLitCountedInv h_f vs_f0 step.toNat :=
    tryLitCountedInv_congr_scan hcv_f hmv_f
      (fun r hr => hsb_below r (Nat.lt_of_lt_of_le (tl_s_lt_4sc (Nat.lt_trans hr hstep_lt)) hblo))
      rfl hcnt_p
  have ⟨hmat_p', hlay_p'⟩ := tryLit_bvaMatrix_preserve_ge hmat_p hlay_p hsb_below
  have hmat_f : FactorBvaMatrixInv F_cur h_f vs_f step.toNat bump_bv.toNat :=
    tryLit_bvaMatrix_congr hsc_cap_f hcv_f (by rw [h_is_f]; rfl) rfl rfl hmat_p'
  have hlay_f : FactorBvaLayout h_f vs_f step.toNat :=
    tryLit_bvaLayout_congr hsc_cap_f rfl hlay_p'
  have h_bl_lm : best_lit.toNat < lm1.length :=
    hlm1_len.symm ▸ tl_2_lt_2mv hbest_lt hb_s.cur_vars_le
  have hm_ls : (array (t := i8) h_s.lit_mark lm1 ⋆ array (t := i32) h_s.scratch_buf sb_f ⋆
      (Eq (h_f.At hp) ⋆ ArrSet h_f tryLitClearRest vs_f ⋆ R)) m_f := by
    rw [h_lm_sf, h_sc_sf]; exact tl_split_clear (vs := vs_f) hm_f
  refine tryLitAfterFilter_raw_wp hsc_le hstep1 hstep_lt hblo (hsb_len.symm ▸ hbhi) hbk h_bl_lm
    hm_ls (fun m_clr hm_clr => ?_) (fun hnqn_ge2 bk' br' m_5 hbk' hm_5 => ?_)
  · let clr_lm := lm1.set best_lit.toNat 0#8
    let vs_clr := vs_f.set .lit_mark clr_lm
    have hclr_len' : clr_lm.length = 2 * h_f.max_vars.toNat := by
      rw [List.length_set, hlm1_len, hmv_f]
    have hcl_clr : TryLitClearInv h_f vs_clr 0 step.toNat := by
      have hraw := tryLitClearInv_set_zero hb_f (hmv_f.symm ▸ hlm_p_len)
        (congrArg BitVec.toNat hcv_f ▸ hbest_lt) hcnt_f0
      unfold TryLitClearInv at hraw ⊢
      change (∀ r < step.toNat, (sb_f[r]?.getD 0#32).toNat < 2 * h_f.max_vars.toNat) ∧
        (∀ l < 2 * h_f.max_vars.toNat, clr_lm[l]?.getD 0#8 ≠ 0#8 →
          ∃ r, 0 ≤ r ∧ r < step.toNat ∧ (sb_f[r]?.getD 0#32).toNat = l)
      exact hraw
    have hm_clr' : (Eq (h_f.At hp) ⋆ ArrSet h_f factorTryLitArrs vs_clr ⋆ R) m_clr := by
      rw [h_lm_sf, h_sc_sf] at hm_clr
      exact tl_unsplit_clear (ArrSet.set_of_not_mem (a := .lit_mark) (by decide) clr_lm) hm_clr
    exact hJs bump_bv step new_qn best_k best_red h_f vs_clr m_clr
      ⟨h_is_ant_f, hb_f, tryLit_arrLensOk_set hclr_len' hlen_f,
        tryLit_witnessInv_congr_ws hw_f hlv_f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
        hnod_f, tryLit_mrkZero_of_eq_arr rfl rfl hmrk_f, hdm_f, hlv_f, har_f, hgu_p, hlmp_f,
        hscp_f, hscc_f, hstep1, Nat.le_of_lt hstep_lt, hblo, hsc_fs.symm ▸ hbhi, hbk, hcl_clr,
        tryLit_bvaMatrix_congr rfl rfl rfl rfl rfl hmat_f,
        tryLit_bvaLayout_congr rfl rfl hlay_f, hm_clr'⟩
  · let pk1 := sb_f.set step.toNat best_lit
    let pk2 := pk1.set (sc.toNat + step.toNat) bump_bv
    let pk3 := pk2.set (2 * sc.toNat + step.toNat) new_qn
    let pk4 := pk3.set (3 * sc.toNat + step.toNat) (bump_bv + max_new)
    have h4sc_sb : 4 * sc.toNat ≤ sb_f.length := hsb_len.symm ▸ Nat.le_trans hblo hbhi
    have h0_lt : step.toNat < sb_f.length := Nat.lt_of_lt_of_le (tl_s_lt_4sc hstep_lt) h4sc_sb
    have h1_lt : sc.toNat + step.toNat < pk1.length := by
      rw [List.length_set]; exact Nat.lt_of_lt_of_le (tl_1sc_add_lt hstep_lt) h4sc_sb
    have h2_lt : 2 * sc.toNat + step.toNat < pk2.length := by
      rw [List.length_set, List.length_set]
      exact Nat.lt_of_lt_of_le (tl_2sc_add_lt hstep_lt) h4sc_sb
    have h3_lt : 3 * sc.toNat + step.toNat < pk3.length := by
      rw [List.length_set, List.length_set, List.length_set]
      exact Nat.lt_of_lt_of_le (tl_3sc_add_lt hstep_lt) h4sc_sb
    have hpk4_len : pk4.length = h_f.scratch_cap.toNat := by
      rw [List.length_set, List.length_set, List.length_set, List.length_set, hsb_len, hsc_fs]
    have hstep1_eq : (step + 1#32).toNat = step.toNat + 1 :=
      tl_add1_32 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hstep_lt)
        (Nat.lt_of_le_of_lt hsc_le (by decide)))
    let par_off := bump_bv + max_new
    have hbm_nqn_le : bump_bv.toNat + max_new.toNat + new_qn.toNat ≤ h_s.scratch_cap.toNat :=
      Nat.le_trans (Nat.add_le_add_left hnqn_le _)
        (by rw [Nat.add_assoc, ← Nat.two_mul]; exact hbump2_le)
    have hcap32 : h_s.scratch_cap.toNat < 2 ^ 32 := Nat.lt_trans hb_s.scratch_cap_lt (by decide)
    have hnext_bump : (par_off + new_qn).toNat = bump_bv.toNat + max_new.toNat + new_qn.toNat := by
      rw [tl_add32 (by rw [hpar_eq]; exact Nat.lt_of_le_of_lt hbm_nqn_le hcap32), hpar_eq]
    let vs_next := vs_f.set .scratch_buf pk4
    have hm_next : (Eq (h_f.At hp) ⋆ ArrSet h_f factorTryLitArrs vs_next ⋆ R) m_5 := by
      rw [h_lm_sf, h_sc_sf] at hm_5
      exact tl_unsplit_clear (ArrSet.set_of_not_mem (a := .scratch_buf) (by decide) pk4) hm_5
    have hsb_next_pres : ∀ idx < bump_bv.toNat, idx ≠ step.toNat →
        idx ≠ factorStepsCap h_s.scratch_cap.toNat + step.toNat →
        idx ≠ 2 * factorStepsCap h_s.scratch_cap.toNat + step.toNat →
        idx ≠ 3 * factorStepsCap h_s.scratch_cap.toNat + step.toNat →
        pk4[idx]? = vs_p.scratch_buf[idx]? := by
      intro idx hbi hn0 hn1 hn2 hn3; rw [hsc_s] at hn1 hn2 hn3
      rw [List.getElem?_set_ne (Ne.symm hn3), List.getElem?_set_ne (Ne.symm hn2),
        List.getElem?_set_ne (Ne.symm hn1), List.getElem?_set_ne (Ne.symm hn0)]
      exact hsb_below idx hbi
    have hsb_next_hi : ∀ idx, bump_bv.toNat ≤ idx →
        idx < bump_bv.toNat + max_new.toNat + max_new.toNat → pk4[idx]? = sb_f[idx]? := by
      intro idx hlo _
      have hbi := Nat.le_trans hblo hlo
      rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (tl_3sc_add_lt hstep_lt) hbi)),
        List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (tl_2sc_add_lt hstep_lt) hbi)),
        List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (tl_1sc_add_lt hstep_lt) hbi)),
        List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (tl_s_lt_4sc hstep_lt) hbi))]
    have hp0 : pk4[step.toNat]? = some best_lit := by
      have h03 : step.toNat < 3 * sc.toNat + step.toNat := by
        simpa only [Nat.zero_mul, Nat.zero_add] using
          tl_sc_mul_lt (k1 := 0) (k2 := 3) (by decide) hstep_lt
      have h02 : step.toNat < 2 * sc.toNat + step.toNat := by
        simpa only [Nat.zero_mul, Nat.zero_add] using
          tl_sc_mul_lt (k1 := 0) (k2 := 2) (by decide) hstep_lt
      have h01 : step.toNat < sc.toNat + step.toNat := by
        simpa only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] using
          tl_sc_mul_lt (k1 := 0) (k2 := 1) (by decide) hstep_lt
      rw [List.getElem?_set_ne (Nat.ne_of_gt h03), List.getElem?_set_ne (Nat.ne_of_gt h02),
        List.getElem?_set_ne (Nat.ne_of_gt h01), List.getElem?_set_self h0_lt]
    have hp1 : pk4[factorStepsCap h_s.scratch_cap.toNat + step.toNat]? =
        some (BitVec.ofNat 32 bump_bv.toNat) := by
      have h13 : sc.toNat + step.toNat < 3 * sc.toNat + step.toNat := by
        simpa only [Nat.one_mul] using tl_sc_mul_lt (k1 := 1) (k2 := 3) (by decide) hstep_lt
      have h12 : sc.toNat + step.toNat < 2 * sc.toNat + step.toNat := by
        simpa only [Nat.one_mul] using tl_sc_mul_lt (k1 := 1) (k2 := 2) (by decide) hstep_lt
      rw [hsc_s, List.getElem?_set_ne (Nat.ne_of_gt h13), List.getElem?_set_ne (Nat.ne_of_gt h12),
        List.getElem?_set_self h1_lt]
      exact congrArg some (tl_ofNat32_eq rfl)
    have hp2 : pk4[2 * factorStepsCap h_s.scratch_cap.toNat + step.toNat]? =
        some (BitVec.ofNat 32 new_qn.toNat) := by
      have h23 : 2 * sc.toNat + step.toNat < 3 * sc.toNat + step.toNat :=
        tl_sc_mul_lt (k1 := 2) (k2 := 3) (by decide) hstep_lt
      rw [hsc_s, List.getElem?_set_ne (Nat.ne_of_gt h23), List.getElem?_set_self h2_lt]
      exact congrArg some (tl_ofNat32_eq rfl)
    have hp3 : pk4[3 * factorStepsCap h_s.scratch_cap.toNat + step.toNat]? =
        some (BitVec.ofNat 32 (bump_bv.toNat + max_new.toNat)) := by
      rw [hsc_s, List.getElem?_set_self h3_lt]; exact congrArg some (tl_ofNat32_eq hpar_eq)
    have ⟨hmat_raw, hlay_raw⟩ := tryLit_bvaMatrix_step (F_cur := F_cur) (h := h_s) (vs := vs_p)
      (step := step.toNat) (bump := bump_bv.toNat) (max_new := max_new.toNat)
      (new_qn := new_qn.toNat) (best_lit := best_lit) (sb_f := sb_f) (sb' := pk4)
      hmat_p hlay_p (hsc_s.symm ▸ hstep_lt) hbump2_le hnqn_ge2 hnqn_le
      (hcur_qn_nat.symm ▸ hcur_le) hbest_lt hb_s hnm hsb_next_pres hsb_next_hi hp0 hp1 hp2 hp3
    have hmat_next : FactorBvaMatrixInv F_cur h_f vs_next (step.toNat + 1)
        (par_off + new_qn).toNat :=
      hnext_bump.symm ▸
        tryLit_bvaMatrix_congr hsc_cap_f hcv_f (by rw [h_is_f]; rfl) rfl rfl hmat_raw
    have hlay_next : FactorBvaLayout h_f vs_next (step.toNat + 1) :=
      tryLit_bvaLayout_congr hsc_cap_f rfl hlay_raw
    have hcnt_raw := tryLitCountedInv_step hb_s hlm_p_len hbest_lt
      (fun r hr =>
        have hr_sc : r < sc.toNat := Nat.lt_trans hr hstep_lt
        have hr1 : r < sc.toNat + step.toNat := by
          simpa only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] using
            tl_sc_mul_lt (k1 := 0) (k2 := 1) (s1 := r) (s2 := step.toNat) (by decide) hr_sc
        have hr2 : r < 2 * sc.toNat + step.toNat := by
          simpa only [Nat.zero_mul, Nat.zero_add] using
            tl_sc_mul_lt (k1 := 0) (k2 := 2) (s1 := r) (s2 := step.toNat) (by decide) hr_sc
        have hr3 : r < 3 * sc.toNat + step.toNat := by
          simpa only [Nat.zero_mul, Nat.zero_add] using
            tl_sc_mul_lt (k1 := 0) (k2 := 3) (s1 := r) (s2 := step.toNat) (by decide) hr_sc
        hsb_next_pres r (Nat.lt_of_lt_of_le (tl_s_lt_4sc hr_sc) hblo) (Nat.ne_of_lt hr)
          (hsc_s.symm ▸ Nat.ne_of_lt hr1) (hsc_s.symm ▸ Nat.ne_of_lt hr2)
          (hsc_s.symm ▸ Nat.ne_of_lt hr3))
      hp0 hcnt_p
    have hcnt_next : TryLitCountedInv h_f vs_next (step.toNat + 1) :=
      tryLitCountedInv_congr_scan (vs' := vs_next) hcv_f hmv_f (fun _ _ => rfl) rfl hcnt_raw
    have hcl_next : TryLitClearInv h_f vs_next 0 (step.toNat + 1) :=
      tryLitClearInv_of_counted hb_f hcnt_next
    have hcur_next : new_qn =
        vs_next.scratch_buf[2 * sc.toNat + ((step + 1#32).toNat - 1)]?.getD 0#32 := by
      rw [hstep1_eq, Nat.add_sub_cancel]
      change new_qn = pk4[2 * sc.toNat + step.toNat]?.getD 0#32
      rw [← hsc_s, hp2, Option.getD_some]; exact tl_ofNat32_eq rfl
    exact hJs1 (par_off + new_qn) (step + 1#32) new_qn bk' br' h_f vs_next m_5
      (hstep1_eq.symm ▸ Nat.sub_lt_sub_left hstep_lt (Nat.lt_succ_self _))
      hcur_next (hstep1_eq.symm ▸ hcnt_next)
      ⟨h_is_ant_f, hb_f, tryLit_arrLensOk_set hpk4_len hlen_f,
        tryLit_witnessInv_congr_ws hw_f hlv_f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
        hnod_f, tryLit_mrkZero_of_eq_arr rfl rfl hmrk_f, hdm_f, hlv_f, har_f, hgu_p, hlmp_f,
        hscp_f, hscc_f, hstep1_eq.symm ▸ Nat.succ_le_succ (Nat.zero_le _),
        hstep1_eq.symm ▸ Nat.succ_le_of_lt hstep_lt,
        hnext_bump.symm ▸ Nat.le_trans hblo (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_add_right _ _)),
        (hsc_fs.symm ▸ hnext_bump.symm ▸ hbm_nqn_le), hbk',
        hstep1_eq.symm ▸ hcl_next, hstep1_eq.symm ▸ hmat_next, hstep1_eq.symm ▸ hlay_next, hm_next⟩

private noncomputable def tryLitPickPostExpr (hp elimBound lmPtr scrPtr cap : BitVec 64)
    (sc bump_bv step cur_qn best_k : BitVec 32) (best_red : BitVec 64)
    (row_off best_lit : BitVec 32) (Js Js_1 : Cont [i32, i32, i32, i32, i64]) :
    Expr Val Cont [Ty.bool] :=
  tlJnzCmp .eq (.var best_lit) (.imm 4294967295)
    (.jump Js (.var bump_bv, .var step, .var cur_qn, .var best_k, .var best_red, ()))
    (tlLdHdr hp 1136 fun ld_15 => tlJnzCmp .eq (.var ld_15) (.imm 0)
      (.jump Js (.var bump_bv, .var step, .var cur_qn, .var best_k, .var best_red, ()))
      (cLet (OpCode.zext 32 64) (.var bump_bv, ()) fun p_76 =>
       cLet (OpCode.sub i64) (.var cap, .var p_76.fst, ()) fun p_77 =>
       cLet (OpCode.trunc 64 32) (.var p_77.fst, ()) fun p_78 =>
       cLet (OpCode.lshr i32) (.var p_78.fst, .imm 1, ()) fun p_79 =>
       Expr.group (sig := [[i32]])
         (fun _ => Blocks.cons (fun p_80 =>
           tlJnzCmp .ult (.var p_80.fst) (.imm 2)
             (.jump Js (.var bump_bv, .var step, .var cur_qn, .var best_k, .var best_red, ()))
             (cLet (OpCode.add i32) (.var bump_bv, .var p_80.fst, ()) fun p_82 =>
              tlSt8 lmPtr best_lit 1 <|
              Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32])
                "kissat_factor_filter_row"
                (.var hp, .var row_off, .var bump_bv, .var p_82.fst, .var cur_qn, .var best_lit, ())
                fun p_83 =>
              tryLitAfterFilterExpr lmPtr scrPtr elimBound sc bump_bv step best_k best_red
                p_82.fst best_lit p_83.fst Js Js_1)) Blocks.nil)
         (fun Js_2 => tlJnzCmp .ugt (.var p_79.fst) (.var cur_qn)
           (.jump Js_2.fst (.var cur_qn, ())) (.jump Js_2.fst (.var p_79.fst, ())))))

private theorem tryLitPickPost_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h_0 h_s : FullHdr} {vs vs_p : ArrVals} {R : Mem 64 → Prop} {m_p : Mem 64}
    {hp elimBound : BitVec 64} {sc bump_bv step cur_qn best_k row_off best_lit : BitVec 32}
    {best_red : BitVec 64} {Js Js_1 : Cont [i32, i32, i32, i32, i64]}
    (h_is_ant_s : h_s = h.set_ant_sz h_s.ant_sz)
    (hb_s : FactorHdrBounds h_s) (hlen_p : ArrLensOk h_s factorTryLitArrs vs_p)
    (hw_p : FactorWitnessInv F0 F_cur h_s vs_p)
    (hnod_e : ArenaVarsNodup h_s.arena_len.toNat vs_p.arena)
    (hmrk_p : MrkZero h_s vs_p) (hdm_e : h_s.dense_mode ≠ 0#64) (hlv_e : h_s.cur_level = 0#64)
    (har_e : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs vs_p.arena h_s.arena_len.toNat)
    (hgu_e : vs_p.glue_used = vs.glue_used)
    (hlmp_s : h_s.lit_mark = h_0.lit_mark) (hscp_s : h_s.scratch_buf = h_0.scratch_buf)
    (hscc_s : h_s.scratch_cap = h_0.scratch_cap)
    (hsc_def : sc.toNat = factorStepsCap h_0.scratch_cap.toNat)
    (hsc_pos : 1 ≤ sc.toNat) (hsc_le : sc.toNat ≤ 4096)
    (hstep1 : 1 ≤ step.toNat) (hstep_lt : step.toNat < sc.toNat)
    (hblo : 4 * sc.toNat ≤ bump_bv.toNat) (hbhi : bump_bv.toNat ≤ h_s.scratch_cap.toNat)
    (hbk : best_k = 0#32 ∨ (1 ≤ best_k.toNat ∧ best_k.toNat < step.toNat))
    (hcnt_p : TryLitCountedInv h_s vs_p step.toNat)
    (hmat_p : FactorBvaMatrixInv F_cur h_s vs_p step.toNat bump_bv.toNat)
    (hlay_p : FactorBvaLayout h_s vs_p step.toNat)
    (hbest : best_lit = 4294967295#32 ∨ best_lit.toNat < 2 * h_s.cur_vars.toNat)
    (h_ro_nat : (vs_p.scratch_buf[factorStepsCap h_s.scratch_cap.toNat +
        (step.toNat - 1)]?.getD 0#32).toNat = row_off.toNat)
    (h_qn_nat : (vs_p.scratch_buf[2 * factorStepsCap h_s.scratch_cap.toNat +
        (step.toNat - 1)]?.getD 0#32).toNat = cur_qn.toNat)
    (hcur_qn : cur_qn = vs_p.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32)
    (hm_p_tl : (Eq (h_s.At hp) ⋆ ArrSet h_s factorTryLitArrs vs_p ⋆ R) m_p)
    (hJs : ∀ b s cq bk br h_x vs_x m_x,
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m_x →
      Js (b, s, cq, bk, br, ()) m_x)
    (hJs1 : ∀ b s cq bk br h_x vs_x m_x,
      sc.toNat - s.toNat < sc.toNat - step.toNat →
      cq = vs_x.scratch_buf[2 * sc.toNat + (s.toNat - 1)]?.getD 0#32 →
      TryLitCountedInv h_x vs_x s.toNat →
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m_x →
      Js_1 (b, s, cq, bk, br, ()) m_x) :
    wp Γ Q X (tryLitPickPostExpr hp elimBound h_s.lit_mark h_s.scratch_buf h_s.scratch_cap sc
      bump_bv step cur_qn best_k best_red row_off best_lit Js Js_1) m_p := by
  have hsc_e : factorStepsCap h_s.scratch_cap.toNat = sc.toNat := by rw [hscc_s, ← hsc_def]
  have h_ex_p : Js (bump_bv, step, cur_qn, best_k, best_red, ()) m_p :=
    hJs bump_bv step cur_qn best_k best_red h_s vs_p m_p
      ⟨h_is_ant_s, hb_s, hlen_p, hw_p, hnod_e, hmrk_p, hdm_e, hlv_e, har_e, hgu_e,
        hlmp_s, hscp_s, hscc_s, hstep1, Nat.le_of_lt hstep_lt, hblo, hbhi, hbk,
        tryLitClearInv_of_counted hb_s hcnt_p, hmat_p, hlay_p, hm_p_tl⟩
  unfold tryLitPickPostExpr
  refine tl_jnz_eq (fun _ => head_wp_jump rfl rfl h_ex_p) fun hbl_ne =>
    tl_ld_hdr (by decide) (FullHdr.slice_ant_sz h_s) (tl_sr hm_p_tl) <|
    tl_jnz_eq (fun _ => head_wp_jump rfl rfl h_ex_p) fun _ =>
    head_wp_zext rfl (by decide) <| head_wp_sub rfl rfl <|
    head_wp_trunc rfl (by decide) <| head_wp_lshr_imm (c := 1) rfl (by decide) <| ?_
  have hbest_lt : best_lit.toNat < 2 * h_s.cur_vars.toNat := hbest.resolve_left hbl_ne
  have hcap_lt32 : h_s.scratch_cap.toNat < 2 ^ 32 := Nat.lt_trans hb_s.scratch_cap_lt (by decide)
  have hrem := tl_rem_toNat hbhi hcap_lt32
  refine wp_join_state1 (fun x : BitVec 32 => x)
    (fun max_new m'' =>
      max_new.toNat = min ((h_s.scratch_cap.toNat - bump_bv.toNat) / 2) cur_qn.toNat ∧ m'' = m_p)
    (fun _ max_new _ hmx => ?_)
    fun _ hJs2 => tl_jnz_ugt
      (fun hlt => head_wp_jump rfl rfl <|
        hJs2 cur_qn m_p ⟨(Nat.min_eq_right (Nat.le_of_lt (hrem ▸ hlt))).symm, rfl⟩)
      (fun hle => head_wp_jump rfl rfl <|
        hJs2 _ m_p ⟨hrem.trans (Nat.min_eq_left (hrem ▸ hle)).symm, rfl⟩)
  rcases hmx with ⟨hmax_nat, hmeq⟩; rw [hmeq, Blocks.get_here]
  refine tl_jnz_ult (fun _ => head_wp_jump rfl rfl h_ex_p) fun _ => ?_
  let par_off := bump_bv + max_new
  have hbump2_le : bump_bv.toNat + 2 * max_new.toNat ≤ h_s.scratch_cap.toNat :=
    Nat.add_comm _ _ ▸ Nat.add_le_of_le_sub hbhi
      (Nat.le_trans (Nat.mul_le_mul_left 2 (hmax_nat ▸ Nat.min_le_left _ _)) (Nat.mul_div_le _ 2))
  have hpar_eq : par_off.toNat = bump_bv.toNat + max_new.toNat :=
    tl_add32 (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _
      (by decide)) _) hbump2_le) hcap_lt32)
  have hlm_len : vs_p.lit_mark.length = 2 * h_s.max_vars.toNat := hlen_p .lit_mark (by decide)
  have h_bl_lm : best_lit.toNat < vs_p.lit_mark.length :=
    hlm_len.symm ▸ tl_2_lt_2mv hbest_lt hb_s.cur_vars_le
  refine head_wp_add rfl rfl <|
    tl_st_i8_32 rfl h_bl_lm (tl_sr (tl_split_clear hm_p_tl)) fun m_m hm_m => ?_
  let lm1 := vs_p.lit_mark.set best_lit.toNat 1#8
  let vs_m : ArrVals := { vs_p with lit_mark := lm1 }
  have hvs_m : vs_m = vs_p.set .lit_mark lm1 := rfl
  have hlen_m : ArrLensOk h_s factorTryLitArrs vs_m :=
    hvs_m.symm ▸ tryLit_arrLensOk_set (List.length_set.trans hlm_len) hlen_p
  have hm_m_tl : (Eq (h_s.At hp) ⋆ ArrSet h_s factorTryLitArrs vs_m ⋆ R) m_m :=
    hvs_m.symm ▸
      tl_unsplit_clear (ArrSet.set_of_not_mem (a := .lit_mark) (by decide) lm1) (tl_sl hm_m)
  have hpre_flt := tryLitCountedInv_to_filter_pre_mark hb_s hlm_len hbest_lt hcnt_p
  refine head_wp_call rfl <|
    hFilter (hp, row_off, bump_bv, par_off, cur_qn, best_lit, ()) m_m _ X
      ⟨F_cur, h_s, vs_m, step.toNat, bump_bv.toNat,
        (ArrSet h_s (factorTryLitArrs.filter fun t => !(t ∈ factorFilterRowArrs)) vs_m ⋆ R),
        hb_s, tryLit_arrLensOk_mono (by decide) hlen_m, hw_p.arena, hw_p.watches, hnod_e,
        hlv_e, hdm_e, hsc_e.symm ▸ hsc_pos, hstep1, hsc_e.symm ▸ hstep_lt,
        h_ro_nat.symm, h_qn_nat.symm, rfl, hpar_eq.symm ▸ Nat.le_add_right _ _,
        by rw [hpar_eq, Nat.add_sub_cancel_left, Nat.add_assoc, ← Nat.two_mul]; exact hbump2_le,
        hbest_lt, hmat_p, hpre_flt.1, hpre_flt.2,
        tl_carve_sub (tryLitArrs_split_filter h_s vs_m) hm_m_tl, ?_⟩
  intro new_qn sb_f ant_f m_f h_f vs_f max_new_n hsb_f_len hnqn_le hsb_pres hnm hm_f
  have hmax_eq : max_new_n = max_new.toNat := by
    dsimp only [max_new_n]; rw [hpar_eq, Nat.add_sub_cancel_left]
  rw [hmax_eq] at hnqn_le hsb_pres
  have hr_flt : ArrSet h_f (factorTryLitArrs.filter fun t => !(t ∈ factorFilterRowArrs)) vs_f =
      ArrSet h_s (factorTryLitArrs.filter fun t => !(t ∈ factorFilterRowArrs)) vs_m := by
    rw [ArrSet.congr_hdr (FullHdr.CfgEq.symm (FullHdr.CfgEq.refl h_s))]
    exact ArrSet.set_of_not_mem (a := .scratch_buf) (by decide) sb_f
  have hm_f_tl := tl_uncarve_sub (tryLitArrs_split_filter h_f vs_f) hr_flt hm_f
  have hcur_le : new_qn.toNat ≤
      (vs_p.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32).toNat :=
    hcur_qn ▸ Nat.le_trans hnqn_le (hmax_nat ▸ Nat.min_le_right _ _)
  exact tryLitAfterFilter_wp rfl h_is_ant_s hb_s hlen_p hw_p hnod_e hmrk_p hdm_e hlv_e har_e
    hgu_e hlmp_s hscp_s hscc_s hsc_def hsc_le hstep1 hstep_lt hblo hbhi hbk hcnt_p hmat_p hlay_p
    hbest_lt hbump2_le hpar_eq (by rw [hsc_e]) hcur_le hsb_f_len hnqn_le
    (fun idx h1 h2 h3 => hsb_pres idx h1 h2 (by simpa only [par_off, Arg.val, hpar_eq] using h3))
    (fun nm hnm' => by
      have h_it := hnm nm hnm'
      dsimp only; rw [h_qn_nat, h_ro_nat]; simpa only [vs_m, par_off, Arg.val, hpar_eq] using h_it)
    hm_f_tl hJs hJs1

/-! ## 3. Step-Body & Step-Loop WP Proofs -/

private noncomputable def tryLitStepBodyExpr (hp initLits elimBound lmPtr scrPtr cap : BitVec 64)
    (sc f0 bump_bv step cur_qn best_k : BitVec 32) (best_red : BitVec 64)
    (row_off : BitVec 32) (Js Js_1 : Cont [i32, i32, i32, i32, i64]) : Expr Val Cont [Ty.bool] :=
  Expr.call (as := [i64, i32, i32, i64]) (bs := [i32]) "kissat_factor_scan_candidates"
    (.var hp, .var row_off, .var cur_qn, .var initLits, ()) fun p_71 =>
  Expr.call (as := [i64, i32, i32]) (bs := [i32]) "kissat_factor_pick_candidate"
    (.var hp, .var p_71.fst, .var f0, ()) fun p_72 =>
  tryLitPickPostExpr hp elimBound lmPtr scrPtr cap sc bump_bv step cur_qn best_k best_red
    row_off p_72.fst Js Js_1

private theorem tryLitStepBody_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h_0 h_e : FullHdr} {vs vs_e : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    {hp initLits elimBound : BitVec 64} {sc f0 bump_bv step cur_qn best_k row_off : BitVec 32}
    {best_red : BitVec 64} {Js Js_1 : Cont [i32, i32, i32, i32, i64]}
    (h_is_ant0 : h_0 = h.set_ant_sz h_0.ant_sz)
    (hsc_def : sc.toNat = factorStepsCap h_0.scratch_cap.toNat)
    (hsc_pos : 1 ≤ sc.toNat) (hsc_le : sc.toNat ≤ 4096)
    (hf0 : f0.toNat < 2 * h_0.cur_vars.toNat) (hstep_lt : step.toNat < sc.toNat)
    (hcur_qn : cur_qn = vs_e.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32)
    (hrow_def : row_off = vs_e.scratch_buf[sc.toNat + (step.toNat - 1)]?.getD 0#32)
    (hcnt : TryLitCountedInv h_e vs_e step.toNat)
    (hInv : TryLitExitInv F0 F_cur h h_0 vs hp sc R bump_bv step best_k h_e vs_e m')
    (hJs : ∀ b s cq bk br h_x vs_x m_x,
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m_x →
      Js (b, s, cq, bk, br, ()) m_x)
    (hJs1 : ∀ b s cq bk br h_x vs_x m_x,
      sc.toNat - s.toNat < sc.toNat - step.toNat →
      cq = vs_x.scratch_buf[2 * sc.toNat + (s.toNat - 1)]?.getD 0#32 →
      TryLitCountedInv h_x vs_x s.toNat →
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m_x →
      Js_1 (b, s, cq, bk, br, ()) m_x) :
    wp Γ Q X (tryLitStepBodyExpr hp initLits elimBound h_0.lit_mark h_0.scratch_buf
      h_0.scratch_cap sc f0 bump_bv step cur_qn best_k best_red row_off Js Js_1) m' := by
  rcases hInv with ⟨h_ant, hb_e, hlen_e, hw_e, hnod_e, hmrk_e, hdm_e, hlv_e, har_e, hgu_e,
    hlmp, hscp, hscc, hstep1, _, hblo, hbhi, hbk, _, hmat, hlay, hm'⟩
  have hrow_m := hmat.2.2.2.2.2 (step.toNat - 1) (Nat.sub_lt hstep1 Nat.zero_lt_one)
  have hsc_e : factorStepsCap h_e.scratch_cap.toNat = sc.toNat := by rw [hscc, ← hsc_def]
  have h_ro_nat : (vs_e.scratch_buf[factorStepsCap h_e.scratch_cap.toNat +
      (step.toNat - 1)]?.getD 0#32).toNat = row_off.toNat := by rw [hsc_e, ← hrow_def]
  have h_qn_nat : (vs_e.scratch_buf[2 * factorStepsCap h_e.scratch_cap.toNat +
      (step.toNat - 1)]?.getD 0#32).toNat = cur_qn.toNat := by rw [hsc_e, ← hcur_qn]
  have h_row_bnd : row_off.toNat + cur_qn.toNat ≤ h_e.scratch_cap.toNat := by
    have h1 := hrow_m.2.2.2.1; rw [h_ro_nat, h_qn_nat] at h1; exact Nat.le_trans h1 hbhi
  have h_row_ent : ∀ i < cur_qn.toNat,
      FactorScanEntryOk h_e.cur_vars.toNat h_e.arena_len.toNat vs_e.arena
        (vs_e.scratch_buf[row_off.toNat + i]?.getD 0#32) := by
    intro i hi
    have ⟨res, _, _, hr, _, _⟩ := hrow_m.2.2.2.2.2 i (h_qn_nat.symm ▸ hi)
    rw [h_ro_nat] at hr; unfold FactorRowEntryOk at hr; unfold FactorScanEntryOk
    by_cases hf : vs_e.scratch_buf[row_off.toNat + i]?.getD 0#32 &&& 2147483648#32 ≠ 0#32
    · simp only [eq_true hf, ite_true] at hr ⊢; exact hr.1
    · simp only [eq_false hf, ite_false] at hr ⊢; exact ⟨hr.1, hr.2.1⟩
  unfold tryLitStepBodyExpr
  refine head_wp_call rfl <| hScan (hp, row_off, cur_qn, initLits, ()) m' _ X
    ⟨F_cur, h_e, vs_e,
      (ArrSet h_e (factorTryLitArrs.filter fun t => !(t ∈ factorScanArrs)) vs_e ⋆ R),
      hb_e, tryLit_arrLensOk_mono (by decide) hlen_e, hw_e.arena, hw_e.watches, hlv_e, hdm_e,
      tryLitCountedInv_to_scan_pre hcnt, h_row_bnd, h_row_ent,
      tl_carve_sub (tryLitArrs_split_scan h_e vs_e) hm', ?_⟩
  intro ncntd ar_s ws_s ws1_s ws2_s ant_s m_s h_s vs_s hlen_s har_pt_s hncnt_le hws1_s hm_s
  let vs_s0 : ArrVals :=
    { vs_e with arena := ar_s, wsort := ws_s, work_stk1 := ws1_s, work_stk2 := ws2_s }
  have hvs_s0 : vs_s = vs_s0 := rfl
  rw [hvs_s0] at hlen_s hm_s
  have h_is_ant_s : h_s = h.set_ant_sz h_s.ant_sz := by
    change h_e.set_ant_sz ant_s = h.set_ant_sz (h_e.set_ant_sz ant_s).ant_sz; rw [h_ant]; rfl
  have h_cfg_s : h_e.CfgEq h_s := FullHdr.CfgEq.refl h_e
  have hb_s : FactorHdrBounds h_s := factorHdrBounds_set_ant_sz hb_e ant_s
  have hlen_s_tl : ArrLensOk h_s factorTryLitArrs vs_s0 := hvs_s0 ▸
    tryLit_arrLensOk_congr_hdr h_cfg_s
      (tryLit_arrLensOk_set (hlen_s .work_stk2 (by decide))
        (tryLit_arrLensOk_set (hlen_s .work_stk1 (by decide))
          (tryLit_arrLensOk_set (hlen_s .wsort (by decide))
            (tryLit_arrLensOk_set (hlen_s .arena (by decide)) hlen_e))))
  have ⟨har_refs_es, hw_ar, hnod_ar, hmat_ar⟩ :=
    tryLit_scan_ar_preserve hb_e (hlen_e .arena (by decide)) (hlen_s .arena (by decide))
      hw_e hnod_e hmat har_pt_s
  have hw_s : FactorWitnessInv F0 F_cur h_s vs_s0 :=
    tryLit_witnessInv_congr_ws hw_ar hlv_e rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmrk_s : MrkZero h_s vs_s0 := tryLit_mrkZero_of_eq_arr rfl rfl hmrk_e
  have hscc_es : h_s.scratch_cap = h_e.scratch_cap := rfl
  have hcv_es : h_s.cur_vars = h_e.cur_vars := rfl
  have hmv_es : h_s.max_vars = h_e.max_vars := rfl
  have hal_es : h_s.arena_len = h_e.arena_len := rfl
  have har_s_eq : vs_s0.arena = (vs_e.set .arena ar_s).arena := rfl
  have hsb_s_eq : vs_s0.scratch_buf = vs_e.scratch_buf := rfl
  have hlm_s_eq : vs_s0.lit_mark = vs_e.lit_mark := rfl
  have hws1_s_eq : vs_s0.work_stk1 = ws1_s := rfl
  have hcnt_s : TryLitCountedInv h_s vs_s0 step.toNat :=
    tryLitCountedInv_congr_scan hcv_es hmv_es (fun _ _ => by rw [hsb_s_eq]) hlm_s_eq hcnt
  have hmat_s : FactorBvaMatrixInv F_cur h_s vs_s0 step.toNat bump_bv.toNat :=
    tryLit_bvaMatrix_congr hscc_es hcv_es hal_es har_s_eq hsb_s_eq hmat_ar
  have hlay_s : FactorBvaLayout h_s vs_s0 step.toNat :=
    tryLit_bvaLayout_congr hscc_es hsb_s_eq hlay
  have har_refs_s : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      r ∈ arenaClauseRefs vs_s0.arena h_s.arena_len.toNat := fun r hr => by
    rw [hal_es, har_s_eq]; exact har_refs_es r (har_e r hr)
  have hr_sc : ArrSet h_s (factorTryLitArrs.filter fun t => !(t ∈ factorScanArrs)) vs_s0 =
      ArrSet h_e (factorTryLitArrs.filter fun t => !(t ∈ factorScanArrs)) vs_e := by
    rw [ArrSet.congr_hdr (FullHdr.CfgEq.symm h_cfg_s), ← hvs_s0]
    dsimp only [vs_s]
    exact (ArrSet.set_of_not_mem (a := .work_stk2) (by decide) ws2_s).trans
      ((ArrSet.set_of_not_mem (a := .work_stk1) (by decide) ws1_s).trans
        ((ArrSet.set_of_not_mem (a := .wsort) (by decide) ws_s).trans
          (ArrSet.set_of_not_mem (a := .arena) (by decide) ar_s)))
  have hm_s_tl := tl_uncarve_sub (tryLitArrs_split_scan h_s vs_s0) hr_sc hm_s
  have hf0_s : f0.toNat < 2 * h_s.cur_vars.toNat := by
    rw [hcv_es]
    have hc_eq : h_e.cur_vars = h_0.cur_vars := by rw [h_ant, h_is_ant0]; rfl
    exact hc_eq.symm ▸ hf0
  refine head_wp_call rfl <| hPick (hp, ncntd, f0, ()) m_s _ X
    ⟨h_s, vs_s0,
      (ArrSet h_s (factorTryLitArrs.filter fun t => !(t ∈ factorPickCandArrs)) vs_s0 ⋆ R),
      hb_s.max_vars_lt, hb_s.cur_vars_le, tryLit_arrLensOk_mono (by decide) hlen_s_tl,
      hf0_s, hncnt_le, fun i hi => by rw [hcv_es, hws1_s_eq]; exact (hws1_s i hi).2,
      tl_carve_sub (tryLitArrs_split_pick h_s vs_s0) hm_s_tl, ?_⟩
  intro best_lit ws_p m_p vs_p hws_p hbest hm_p
  let vs_p0 : ArrVals := { vs_s0 with wsort := ws_p }
  have hvs_p0 : vs_p = vs_p0 := rfl
  rw [hvs_p0] at hm_p
  have hlen_p : ArrLensOk h_s factorTryLitArrs vs_p0 :=
    hvs_p0 ▸ tryLit_arrLensOk_set hws_p hlen_s_tl
  have hw_p : FactorWitnessInv F0 F_cur h_s vs_p0 :=
    tryLit_witnessInv_congr_ws hw_s hlv_e rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmrk_p : MrkZero h_s vs_p0 := tryLit_mrkZero_of_eq_arr rfl rfl hmrk_s
  have hsb_p_eq : vs_p0.scratch_buf = vs_s0.scratch_buf := rfl
  have har_p_eq : vs_p0.arena = vs_s0.arena := rfl
  have hlm_p_eq : vs_p0.lit_mark = vs_s0.lit_mark := rfl
  have hcnt_p : TryLitCountedInv h_s vs_p0 step.toNat :=
    tryLitCountedInv_congr_scan rfl rfl (fun _ _ => by rw [hsb_p_eq]) hlm_p_eq hcnt_s
  have hmat_p : FactorBvaMatrixInv F_cur h_s vs_p0 step.toNat bump_bv.toNat :=
    tryLit_bvaMatrix_congr rfl rfl rfl har_p_eq hsb_p_eq hmat_s
  have hlay_p : FactorBvaLayout h_s vs_p0 step.toNat :=
    tryLit_bvaLayout_congr rfl hsb_p_eq hlay_s
  have hm_p_tl := tl_uncarve_sub (tryLitArrs_split_pick h_s vs_p0)
    (hvs_p0 ▸ ArrSet.set_of_not_mem (a := .wsort) (by decide) ws_p) hm_p
  have hlmp_s : h_s.lit_mark = h_0.lit_mark := hlmp
  have hscp_s : h_s.scratch_buf = h_0.scratch_buf := hscp
  have hscc_s : h_s.scratch_cap = h_0.scratch_cap := hscc
  have h_ro_p : (vs_p0.scratch_buf[factorStepsCap h_s.scratch_cap.toNat +
      (step.toNat - 1)]?.getD 0#32).toNat = row_off.toNat := by
    rw [hscc_es, hsb_p_eq, hsb_s_eq]; exact h_ro_nat
  have h_qn_p : (vs_p0.scratch_buf[2 * factorStepsCap h_s.scratch_cap.toNat +
      (step.toNat - 1)]?.getD 0#32).toNat = cur_qn.toNat := by
    rw [hscc_es, hsb_p_eq, hsb_s_eq]; exact h_qn_nat
  have hcur_p : cur_qn = vs_p0.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32 := by
    rw [hsb_p_eq, hsb_s_eq]; exact hcur_qn
  have hnod_p : ArenaVarsNodup h_s.arena_len.toNat vs_p0.arena := by
    rw [har_p_eq]; exact hnod_ar
  have hdm_s : h_s.dense_mode ≠ 0#64 := hdm_e
  have hlv_s : h_s.cur_level = 0#64 := hlv_e
  rw [← hlmp_s, ← hscp_s, ← hscc_s]
  exact tryLitPickPost_wp hFilter h_is_ant_s hb_s hlen_p hw_p hnod_p hmrk_p hdm_s hlv_s
    (fun r hr => by rw [har_p_eq]; exact har_refs_s r hr) hgu_e hlmp_s hscp_s hscc_s hsc_def
    hsc_pos hsc_le hstep1 hstep_lt hblo hbhi hbk hcnt_p hmat_p hlay_p hbest h_ro_p h_qn_p
    hcur_p hm_p_tl hJs hJs1

private theorem tryLitStepLoop_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h_0 : FullHdr} {vs vs_0 : ArrVals} {R : Mem 64 → Prop} {m_0 : Mem 64}
    {hp initLits elimBound : BitVec 64} {sc f0 bump0 r0n0 : BitVec 32}
    (h_is_ant0 : h_0 = h.set_ant_sz h_0.ant_sz)
    (hb_0 : FactorHdrBounds h_0) (hlen_0 : ArrLensOk h_0 factorTryLitArrs vs_0)
    (hw_0 : FactorWitnessInv F0 F_cur h_0 vs_0)
    (hnod_0 : ArenaVarsNodup h_0.arena_len.toNat vs_0.arena)
    (hmrk_0 : MrkZero h_0 vs_0) (hdm_0 : h_0.dense_mode ≠ 0#64) (hlv_0 : h_0.cur_level = 0#64)
    (h_ar_eq : vs_0.arena = vs.arena) (h_gu_eq : vs_0.glue_used = vs.glue_used)
    (hsc_def : sc.toNat = factorStepsCap h_0.scratch_cap.toNat)
    (hsc_pos : 1 ≤ sc.toNat) (hsc_le : sc.toNat ≤ 4096)
    (h4sc_le : 4 * sc.toNat ≤ h_0.scratch_cap.toNat)
    (hbump0_lo : 4 * sc.toNat ≤ bump0.toNat) (hbump0_hi : bump0.toNat ≤ h_0.scratch_cap.toNat)
    (hf0 : f0.toNat < 2 * h_0.cur_vars.toNat)
    (hcnt_0 : TryLitCountedInv h_0 vs_0 1)
    (hmat_0 : FactorBvaMatrixInv F_cur h_0 vs_0 1 bump0.toNat)
    (hlay_0 : FactorBvaLayout h_0 vs_0 1)
    (hcur_0 : r0n0 = vs_0.scratch_buf[2 * sc.toNat]?.getD 0#32)
    (hm_0 : (Eq (h_0.At hp) ⋆ ArrSet h_0 factorTryLitArrs vs_0 ⋆ R) m_0)
    (hQ : ∀ (ok : Bool) (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom'
        bva' asz' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorTryLitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' asz' rsz'
      FactorHdrBounds h' → ArrLensOk h' factorTryLitArrs vs' →
        (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → LmZero h' vs' →
        h'.dense_mode ≠ 0#64 → h'.cur_level = 0#64 →
        h.cur_vars.toNat ≤ h'.cur_vars.toNat → h.arena_len.toNat ≤ h'.arena_len.toNat →
        (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
          r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        (ok = true → h'.cur_vars.toNat = h.cur_vars.toNat + 1 ∧
          ∃ k, FactorBvaCommittedOk h' vs' k) →
        (Eq (h'.At hp) ⋆ ArrSet h' factorTryLitArrs vs' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (tryLitStepLoopExpr hp h_0.lit_mark h_0.scratch_buf h_0.scratch_cap initLits
      elimBound sc f0 bump0 r0n0) m_0 := by
  let proj : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 64 × FullHdr × ArrVals →
      Tup Val [i32, i32, i32, i32, i64] :=
    fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, ())
  unfold tryLitStepLoopExpr; dsimp only [tryLitStepLoopSub]
  refine wp_join_state proj
    (fun st m' => TryLitExitInv F0 F_cur h h_0 vs hp sc R st.1 st.2.1 st.2.2.2.1
      st.2.2.2.2.2.1 st.2.2.2.2.2.2 m') ?_ ?_
  · rintro _ ⟨bump_bv, step, _cur_qn, best_k, _best_red, h_e, vs_e⟩ m' hInv
    dsimp only at hInv
    rcases hInv with ⟨h_ant, hb_e, hlen_e, hw_e, hnod_e, hmrk_e, hdm_e, hlv_e, har_e, hgu_e,
      hlmp, hscp, hscc, _, hstep_sc, _, _, hbk, hcl, hmat, hlay, hm'⟩
    rw [Blocks.get_here, ← hlmp, ← hscp]
    refine tryLitClearCommit_wp hCommit h_ant hb_e hlen_e hw_e hnod_e hmrk_e hdm_e hlv_e
      (fun r hr => (show h_e.arena_len = h.arena_len from by rw [h_ant]; rfl) ▸ har_e r hr)
      hgu_e (by rw [hscc, ← hsc_def]) hstep_sc (hscc.symm ▸ h4sc_le)
      hcl hbk hmat hlay hm' fun ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' asz' rsz' vs' m'' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hgu' hok hm'' =>
      hQ ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz'
        rsz' vs' m'' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hgu'
        (fun hok' => ⟨(hok hok').1, best_k.toNat, (hok hok').2⟩) hm''
  · intro Js hJs
    refine wp_while_state proj (fun st => sc.toNat - st.2.1.toNat)
      (fun st m' =>
        st.2.2.1 = st.2.2.2.2.2.2.scratch_buf[2 * sc.toNat + (st.2.1.toNat - 1)]?.getD 0#32 ∧
        TryLitCountedInv st.2.2.2.2.2.1 st.2.2.2.2.2.2 st.2.1.toNat ∧
        TryLitExitInv F0 F_cur h h_0 vs hp sc R st.1 st.2.1 st.2.2.2.1 st.2.2.2.2.2.1
          st.2.2.2.2.2.2 m')
      (fun _ hJs1 => head_wp_jump rfl rfl <|
        hJs1 (bump0, 1#32, r0n0, 0#32, 0#64, h_0, vs_0) m_0
          ⟨by rw [show (1#32 : BitVec 32).toNat - 1 = 0 from rfl, Nat.add_zero]; exact hcur_0,
            hcnt_0,
            ⟨h_is_ant0, hb_0, hlen_0, hw_0, hnod_0, hmrk_0, hdm_0, hlv_0,
              fun r hr => by
                have hal0 : h_0.arena_len = h.arena_len := by rw [h_is_ant0]; rfl
                rw [hal0, h_ar_eq]; exact hr,
              h_gu_eq, rfl, rfl, rfl, show 1 ≤ (1#32 : BitVec 32).toNat by decide,
              hsc_pos, hbump0_lo, hbump0_hi, Or.inl rfl,
              tryLitClearInv_of_counted hb_0 hcnt_0, hmat_0, hlay_0, hm_0⟩⟩)
      ?_
    rintro _ ⟨bump_bv, step, cur_qn, best_k, best_red, h_e, vs_e⟩ m' ⟨hcur_qn, hcnt_e, hInv⟩ hrec
    dsimp only at hcur_qn hcnt_e hInv
    have hExit : Js (bump_bv, step, cur_qn, best_k, best_red, ()) m' :=
      hJs (bump_bv, step, cur_qn, best_k, best_red, h_e, vs_e) m' hInv
    rcases hInv with ⟨h_ant, hb_e, hlen_e, hw_e, hnod_e, hmrk_e, hdm_e, hlv_e, har_e, hgu_e,
      hlmp, hscp, hscc, hstep1, hstep_sc, hblo, hbhi, hbk, hcl, hmat, hlay, hm_e⟩
    have hInv : TryLitExitInv F0 F_cur h h_0 vs hp sc R bump_bv step best_k h_e vs_e m' :=
      ⟨h_ant, hb_e, hlen_e, hw_e, hnod_e, hmrk_e, hdm_e, hlv_e, har_e, hgu_e,
        hlmp, hscp, hscc, hstep1, hstep_sc, hblo, hbhi, hbk, hcl, hmat, hlay, hm_e⟩
    rw [Blocks.get_here, ← hlmp, ← hscp, ← hscc]; dsimp only [proj]
    refine tl_jnz_ult
      (fun hstep_lt => tl_jnz_uge
        (fun _ => tl_ld_hdr (by decide) (FullHdr.slice_ant_sz h_e) (tl_sr hm_e) <|
          tl_jnz_ugt (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hExit))
        (fun _ => head_wp_jump rfl rfl hExit))
      (fun _ => head_wp_jump rfl rfl hExit)
    have hsb_len : vs_e.scratch_buf.length = h_e.scratch_cap.toNat :=
      hlen_e .scratch_buf (by decide)
    have h_sb_idx := tl_sc_add_sub1 hsc_le hstep1 hstep_sc
    have h_sb_lt : sc.toNat + (step.toNat - 1) < vs_e.scratch_buf.length :=
      hsb_len.symm ▸ Nat.lt_of_lt_of_le
        (tl_1sc_add_lt (Nat.lt_trans (Nat.sub_lt hstep1 Nat.zero_lt_one) hstep_lt))
        (Nat.le_trans hblo hbhi)
    refine head_wp_add rfl rfl <| head_wp_sub rfl rfl <|
      tl_ld_i32_32 h_sb_idx h_sb_lt (tl_focus_clear_sb hm_e) ?_
    have hrow_d : vs_e.scratch_buf[sc.toNat + (step.toNat - 1)]'h_sb_lt =
        vs_e.scratch_buf[sc.toNat + (step.toNat - 1)]?.getD 0#32 := by
      rw [List.getElem?_eq_getElem h_sb_lt, Option.getD_some]
    rw [hrow_d, hlmp, hscp, hscc]
    exact tryLitStepBody_wp hScan hPick hFilter h_is_ant0 hsc_def hsc_pos hsc_le hf0
      hstep_lt hcur_qn rfl hcnt_e hInv
      (fun b s cq bk br h_x vs_x m_x hx => hJs (b, s, cq, bk, br, h_x, vs_x) m_x hx)
      (fun b s cq bk br h_x vs_x m_x hmeas hcq hcnt_x hx =>
        hrec (b, s, cq, bk, br, h_x, vs_x) m_x hmeas ⟨hcq, hcnt_x, hx⟩)

/-! ## 4. Post-Row0, Row0-Phase, CheckVal & Top-Level WP Proofs -/

private theorem tryLitPostRow0_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m_r0 : Mem 64}
    {hp : BitVec 64} {sc f0 hdr_sz r0n : BitVec 32} {initLits fticks : BitVec 64}
    {sb : List (BitVec 32)}
    (hb : FactorHdrBounds h) (hlen : ArrLensOk h factorTryLitArrs vs)
    (hw : FactorWitnessInv F0 F_cur h vs) (hnod : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hmrk : MrkZero h vs) (hlm_zero : LmZero h vs) (hdm : h.dense_mode ≠ 0#64)
    (hf0 : f0.toNat < 2 * h.cur_vars.toNat)
    (hsc_def : sc.toNat = factorStepsCap h.scratch_cap.toNat)
    (hsc_pos : 1 ≤ sc.toNat) (hsc_le : sc.toNat ≤ 4096)
    (hhdr32 : hdr_sz.toNat = 4 * sc.toNat) (h4sc_le : 4 * sc.toNat ≤ h.scratch_cap.toNat)
    (hrm_le : 4 * sc.toNat + r0n.toNat ≤ h.scratch_cap.toNat)
    (hsb_r0_len : sb.length = vs.scratch_buf.length)
    (hinv_r0 : TryLitRow0Inv F_cur h (vs.set .scratch_buf sb) f0.toNat sc.toNat r0n.toNat)
    (hm_r0 : (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs (vs.set .scratch_buf sb) ⋆ R) m_r0)
    (hQ : TryLitPostQ F0 h vs R hp Q) :
    wp Γ Q X (tryLitPostRow0Expr hp h.lit_mark h.scratch_buf h.scratch_cap initLits
      sc f0 hdr_sz r0n fticks) m_r0 := by
  unfold TryLitPostQ at hQ
  let vs_r0 := vs.set .scratch_buf sb
  have hlv : h.cur_level = 0#64 := hw.cur_level_zero
  have hsb_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hr0_sb_len : vs_r0.scratch_buf.length = h.scratch_cap.toNat := hsb_r0_len.trans hsb_len
  have hlen_r0 : ArrLensOk h factorTryLitArrs vs_r0 := tryLit_arrLensOk_set hr0_sb_len hlen
  have hw_r0 : FactorWitnessInv F0 F_cur h vs_r0 :=
    tryLit_witnessInv_congr_ws hw hlv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmrk_r0 : MrkZero h vs_r0 := tryLit_mrkZero_of_eq_arr rfl rfl hmrk
  have hlm_r0 : LmZero h vs_r0 := tryLit_lmZero_of_eq_arr rfl rfl hlm_zero
  unfold tryLitPostRow0Expr
  refine wp_join_state1 (fun x : BitVec 64 => x) (fun _ m'' => m'' = m_r0) ?_
    (fun _ hJs' => tl_ld_hdr (by decide) (FullHdr.slice_ant_sz h) (tl_sr hm_r0) <|
      tl_jnz_ugt
        (fun _ => tl_ld_hdr (by decide) (FullHdr.slice_ant_sz h) (tl_sr hm_r0) <|
          head_wp_sub rfl rfl <| head_wp_jump rfl rfl (hJs' _ m_r0 rfl))
        (fun _ => head_wp_jump rfl rfl (hJs' 0#64 m_r0 rfl)))
  rintro _ asz' _ hmeq; rw [hmeq, Blocks.get_here]
  let h_0 := h.set_ant_sz asz'
  have hb_0 : FactorHdrBounds h_0 := factorHdrBounds_set_ant_sz hb asz'
  have hlen_0 : ArrLensOk h_0 factorTryLitArrs vs_r0 :=
    tryLit_arrLensOk_congr_hdr (FullHdr.CfgEq.refl h) hlen_r0
  have hw_0 : FactorWitnessInv F0 F_cur h_0 vs_r0 :=
    tryLit_witnessInv_congr_ws hw_r0 hlv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h_hdr0 := tryLit_hdr_after_ant h asz'
  refine tl_st_hdr (by decide) (FullHdr.slice_ant_sz h) (FullHdr.set_ant_sz_toBytes h asz')
    (tl_sr hm_r0) fun m_ant hm_ant => ?_
  have hm_ant_tl : (Eq (h_0.At hp) ⋆ ArrSet h_0 factorTryLitArrs vs_r0 ⋆ R) m_ant :=
    tl_sl (tryLit_arrSet_congr_set_ant asz' factorTryLitArrs vs_r0 ▸ hm_ant)
  refine tl_jnz_ult
    (fun _ => head_wp_ret rfl <| hQ false h_0.cur_vars h_0.arena_len h_0.arena_garbage h_0.wlen
      h_0.wusable h_0.trail_end h_0.unassigned h_0.unflushed h_0.num_irred h_0.num_binary
      h_0.heap_len h_0.q_first h_0.q_last h_0.inconsistent h_0.oom h_0.bva_cnt asz' h_0.res_sz
      vs_r0 m_ant (h_hdr0 ▸ hb_0) (h_hdr0 ▸ hlen_0) ⟨F_cur, h_hdr0 ▸ hw_0⟩ (h_hdr0 ▸ hnod)
      (h_hdr0 ▸ hmrk_r0) (h_hdr0 ▸ hlm_r0) (h_hdr0 ▸ hdm) (Nat.le_refl _)
      (Nat.le_refl _) (fun _ hr => h_hdr0 ▸ hr) (Nat.le_refl _) rfl
      (fun hf => Bool.noConfusion hf) (h_hdr0 ▸ hm_ant_tl))
    fun h_r0n_ge2 => ?_
  have h4sc_sb : 4 * sc.toNat ≤ sb.length := hr0_sb_len.symm ▸ h4sc_le
  have h0_lt : 0 < sb.length := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) hsc_pos) h4sc_sb
  have h1_lt : sc.toNat < (sb.set 0 f0).length := by
    rw [List.length_set]
    exact Nat.lt_of_lt_of_le (Nat.add_zero sc.toNat ▸ tl_1sc_add_lt hsc_pos) h4sc_sb
  have h2_lt : 2 * sc.toNat < ((sb.set 0 f0).set sc.toNat hdr_sz).length := by
    rw [List.length_set, List.length_set]
    exact Nat.lt_of_lt_of_le (Nat.add_zero (2 * sc.toNat) ▸ tl_2sc_add_lt hsc_pos) h4sc_sb
  have h3_lt : 3 * sc.toNat <
      (((sb.set 0 f0).set sc.toNat hdr_sz).set (2 * sc.toNat) r0n).length := by
    rw [List.length_set, List.length_set, List.length_set]
    exact Nat.lt_of_lt_of_le (Nat.add_zero (3 * sc.toNat) ▸ tl_3sc_add_lt hsc_pos) h4sc_sb
  have hf0_lm : f0.toNat < vs_r0.lit_mark.length := hlm_len.symm ▸ tl_2_lt_2mv hf0 hb.cur_vars_le
  refine tl_ld_hdr (by decide) (FullHdr.slice_elim_bound h_0) (tl_sr hm_ant_tl) <|
    head_wp_sext rfl (by decide) <|
    tl_st_i32_64 (n := 0) (by decide) h0_lt (tl_focus_clear_sb hm_ant_tl) fun m1 hm1 =>
    tl_st_i32_32 rfl h1_lt hm1 fun m2 hm2 =>
    head_wp_mul rfl rfl <| tl_st_i32_32 (tl_ksc_toNat (k := 2) (by decide) hsc_le) h2_lt hm2
      fun m3 hm3 =>
    head_wp_mul rfl rfl <| tl_st_i32_32 (tl_ksc_toNat (k := 3) (by decide) hsc_le) h3_lt hm3
      fun m4 hm4 =>
    head_wp_add rfl rfl <| tl_st_i8_32 rfl hf0_lm (tl_rot2 hm4) fun m_0 hm_0_raw => ?_
  let pk4 := (((sb.set 0 f0).set sc.toNat hdr_sz).set (2 * sc.toNat) r0n).set (3 * sc.toNat) hdr_sz
  let pk_lm := vs_r0.lit_mark.set f0.toNat 1#8
  let vs_0 : ArrVals := { vs_r0 with scratch_buf := pk4, lit_mark := pk_lm }
  have hvs_0 : vs_0 = (vs_r0.set .scratch_buf pk4).set .lit_mark pk_lm := rfl
  have hm_0 : (Eq (h_0.At hp) ⋆ ArrSet h_0 factorTryLitArrs vs_0 ⋆ R) m_0 := hvs_0.symm ▸
    tl_unsplit_clear
      ((ArrSet.set_of_not_mem (a := .lit_mark) (by decide) pk_lm).trans
        (ArrSet.set_of_not_mem (a := .scratch_buf) (by decide) pk4))
      (tl_sl hm_0_raw)
  have hpk4_len : pk4.length = h_0.scratch_cap.toNat := by
    rw [List.length_set, List.length_set, List.length_set, List.length_set]; exact hr0_sb_len
  have hlen_0' : ArrLensOk h_0 factorTryLitArrs vs_0 := hvs_0.symm ▸
    tryLit_arrLensOk_set (List.length_set.trans hlm_len) (tryLit_arrLensOk_set hpk4_len hlen_0)
  have hw_0' : FactorWitnessInv F0 F_cur h_0 vs_0 :=
    tryLit_witnessInv_congr_ws hw_0 hlv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hs0 : pk4[0]? = some f0 := by
    rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.mul_pos (by decide) hsc_pos)),
      List.getElem?_set_ne (Nat.ne_of_gt (Nat.mul_pos (by decide) hsc_pos)),
      List.getElem?_set_ne (Nat.ne_of_gt hsc_pos), List.getElem?_set_self h0_lt]
  have hs1 : pk4[sc.toNat]? = some (BitVec.ofNat 32 (4 * sc.toNat)) := by
    have h13 : sc.toNat < 3 * sc.toNat := by
      simpa only [Nat.one_mul, Nat.add_zero] using
        tl_sc_mul_lt (k1 := 1) (k2 := 3) (s1 := 0) (s2 := 0) (by decide) hsc_pos
    have h12 : sc.toNat < 2 * sc.toNat := by
      simpa only [Nat.one_mul, Nat.add_zero] using
        tl_sc_mul_lt (k1 := 1) (k2 := 2) (s1 := 0) (s2 := 0) (by decide) hsc_pos
    rw [List.getElem?_set_ne (Nat.ne_of_gt h13), List.getElem?_set_ne (Nat.ne_of_gt h12),
      List.getElem?_set_self h1_lt]
    exact congrArg some (tl_ofNat32_eq hhdr32)
  have hs2 : pk4[2 * sc.toNat]? = some (BitVec.ofNat 32 r0n.toNat) := by
    have h23 : 2 * sc.toNat < 3 * sc.toNat := by
      simpa only [Nat.add_zero] using
        tl_sc_mul_lt (k1 := 2) (k2 := 3) (s1 := 0) (s2 := 0) (by decide) hsc_pos
    rw [List.getElem?_set_ne (Nat.ne_of_gt h23), List.getElem?_set_self h2_lt]
    exact congrArg some (tl_ofNat32_eq rfl)
  have hrow : ∀ m' < r0n.toNat, pk4[4 * sc.toNat + m']? = vs_r0.scratch_buf[4 * sc.toNat + m']? :=
    fun m' _ => by
      have h34 : 3 * sc.toNat < 4 * sc.toNat + m' :=
        Nat.lt_of_lt_of_le (Nat.add_zero (3 * sc.toNat) ▸ tl_3sc_add_lt hsc_pos)
          (Nat.le_add_right _ _)
      have h24 : 2 * sc.toNat < 4 * sc.toNat + m' :=
        Nat.lt_of_lt_of_le (Nat.add_zero (2 * sc.toNat) ▸ tl_2sc_add_lt hsc_pos)
          (Nat.le_add_right _ _)
      have h14 : sc.toNat < 4 * sc.toNat + m' :=
        Nat.lt_of_lt_of_le (Nat.add_zero sc.toNat ▸ tl_1sc_add_lt hsc_pos) (Nat.le_add_right _ _)
      have h04 : 0 < 4 * sc.toNat + m' :=
        Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) hsc_pos) (Nat.le_add_right _ _)
      rw [List.getElem?_set_ne (Nat.ne_of_lt h34), List.getElem?_set_ne (Nat.ne_of_lt h24),
        List.getElem?_set_ne (Nat.ne_of_lt h14), List.getElem?_set_ne (Nat.ne_of_lt h04)]; rfl
  have ⟨hmat_0_raw, hlay_0_raw⟩ := tryLit_row0_init_matrix hb hsc_pos hsc_def hrm_le h_r0n_ge2
    hf0 hinv_r0 hs0 hs1 hs2 hrow
  have hcnt_0 : TryLitCountedInv h_0 vs_0 1 :=
    tryLitCountedInv_congr_scan (h := h) (h' := h_0) rfl rfl (fun _ _ => rfl) rfl
      (tryLitCountedInv_init hlm_r0 hb hlm_len hf0 hs0)
  have hbump0_eq : (hdr_sz + r0n).toNat = 4 * sc.toNat + r0n.toNat :=
    (tl_add32 (hhdr32.symm ▸
      Nat.lt_of_le_of_lt hrm_le (Nat.lt_trans hb.scratch_cap_lt (by decide)))).trans
      (by rw [hhdr32])
  have hcur_0 : r0n = vs_0.scratch_buf[2 * sc.toNat]?.getD 0#32 := by
    change r0n = pk4[2 * sc.toNat]?.getD 0#32; rw [hs2, Option.getD_some]; exact tl_ofNat32_eq rfl
  refine tryLitStepLoop_wp (h := h) (h_0 := h_0) (vs := vs) (vs_0 := vs_0) hScan hPick hFilter
    hCommit rfl hb_0 hlen_0' hw_0' hnod (tryLit_mrkZero_of_eq_arr rfl rfl hmrk_r0) hdm hlv rfl rfl
    hsc_def hsc_pos hsc_le h4sc_le (hbump0_eq.symm ▸ Nat.le_add_right _ _)
    (hbump0_eq.symm ▸ hrm_le) hf0 hcnt_0
    (hbump0_eq.symm ▸ tryLit_bvaMatrix_congr rfl rfl rfl rfl rfl hmat_0_raw)
    (tryLit_bvaLayout_congr rfl rfl hlay_0_raw) hcur_0 hm_0 ?_
  intro ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz'' rsz'
    vs_fin m_fin h1 h2 h3 h4 h5 h6 h7 h8 _ h9 h10 h11 h12 hgu' h13 hm_fin
  exact hQ ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz'' rsz'
    vs_fin m_fin h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hgu'
    (fun hok => ⟨(h13 hok).1.symm ▸ Nat.lt_succ_self _, (h13 hok).2⟩) hm_fin

private theorem tryLitRow0Phase_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {hp init_cv : BitVec 64} {sc f0 : BitVec 32}
    (hb : FactorHdrBounds h) (hlen : ArrLensOk h factorTryLitArrs vs)
    (hw : FactorWitnessInv F0 F_cur h vs) (hnod : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hmrk : MrkZero h vs) (hlm_zero : LmZero h vs) (hdm : h.dense_mode ≠ 0#64)
    (hf0 : f0.toNat < 2 * h.cur_vars.toNat)
    (hsc_def : sc.toNat = factorStepsCap h.scratch_cap.toNat) (hsc_pos : 1 ≤ sc.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs ⋆ R) m)
    (hfail : Q (false, ()) m) (hQ : TryLitPostQ F0 h vs R hp Q) :
    wp Γ Q X (tryLitRow0PhaseExpr hp init_cv h.values h.watch_vec h.arena h.watch_stk
      h.lit_mark h.scratch_buf h.scratch_cap sc f0) m := by
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hstk_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hsb_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hcv_lt32 : h.cur_vars.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hb.cur_vars_le (Nat.lt_trans hb.max_vars_lt (by decide))
  have hm_r0 := tl_split_r0 hm
  unfold tryLitRow0PhaseExpr
  refine wp_join_state1 (fun x : BitVec 64 => x)
    (fun initLits m'' => initLits.toNat ≤ 2 * h.cur_vars.toNat ∧ m'' = m) ?_
    (fun _ hJs => tl_ld_hdr (by decide) (FullHdr.slice_cur_vars h) (tl_sr hm) <|
      tl_jnz_ule
        (fun hle => head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
          head_wp_jump rfl rfl <|
            hJs _ m ⟨tl_shl1_64 (Nat.lt_of_le_of_lt hle hcv_lt32) ▸ Nat.mul_le_mul_left 2 hle, rfl⟩)
        (fun _ => tl_ld_hdr (by decide) (FullHdr.slice_cur_vars h) (tl_sr hm) <|
          head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
          head_wp_jump rfl rfl <|
            hJs _ m ⟨by dsimp only [Arg.val]; rw [tl_shl1_64 hcv_lt32]; exact Nat.le_refl _, rfl⟩))
  rintro _ initLits _ ⟨_, hmeq⟩; rw [hmeq, Blocks.get_here]
  have hsc_le : sc.toNat ≤ 4096 := hsc_def.symm ▸ factorStepsCap_le_4096 _
  have h4sc_le : 4 * sc.toNat ≤ h.scratch_cap.toNat :=
    hsc_def.symm ▸ factorStepsCap_mul4_le (hsc_def ▸ hsc_pos)
  have hcap32 : h.scratch_cap.toNat < 2 ^ 32 := Nat.lt_trans hb.scratch_cap_lt (by decide)
  have ⟨hhdr_sc, hrm_sc⟩ := tl_row0_max_props hsc_le h4sc_le hcap32
  have hf0_lt32 : (f0.setWidth 64).toNat < 2 ^ 32 := tl_zext64 f0 ▸ f0.isLt
  have hshl_e : (f0.setWidth 64 <<< (1 : Nat)).toNat = 2 * f0.toNat := by
    rw [tl_shl1_64 hf0_lt32, tl_zext64]
  have hshl_o : (f0.setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * f0.toNat + 1 := by
    rw [tl_shl1_add1_64 hf0_lt32, tl_zext64]
  have hwv_o : 2 * f0.toNat + 1 < vs.watch_vec.length :=
    hwv_len.symm ▸ tl_2f0_1_lt hf0 hb.cur_vars_le
  have hwv_e : 2 * f0.toNat < vs.watch_vec.length := Nat.lt_of_succ_lt hwv_o
  have ⟨hwl_bnd, hws_f0⟩ := tryLit_watch_bounds_of_inv hw.watches hf0
    (List.getElem?_eq_getElem hwv_e) (List.getElem?_eq_getElem hwv_o)
  refine head_wp_shl_imm (c := 2) rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_sub rfl rfl <| head_wp_udiv rfl rfl (by decide) <| head_wp_trunc rfl (by decide) <|
    tl_jnz_ult (fun _ => head_wp_ret rfl hfail) fun _ =>
    head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm (c := 1) rfl (by decide) <| tl_ld_i32_64 hshl_e hwv_e (tl_focus_r0_wv hm_r0) <|
    head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
    head_wp_add rfl rfl <| tl_ld_i32_64 hshl_o hwv_o (tl_focus_r0_wv hm_r0) <|
    head_wp_zext rfl (by decide) <| ?_
  have hwv_bnd : ((vs.watch_vec[2 * f0.toNat]'hwv_e).setWidth 64).toNat +
      ((vs.watch_vec[2 * f0.toNat + 1]'hwv_o).setWidth 64).toNat ≤ vs.watch_stk.length := by
    rw [tl_zext64, tl_zext64, hstk_len]; exact Nat.le_trans hwl_bnd hb.wlen_le
  refine tryLitRow0Loop_wp hhdr_sc (hsb_len.symm ▸ hrm_sc) hb hlen hw hnod hwv_bnd hws_f0 hm_r0 ?_
  intro _ r0n fticks sb m_r0 hr0n_le hsb_r0_len hinv_r0 hm_r0_out
  exact tryLitPostRow0_wp hScan hPick hFilter hCommit hb hlen hw hnod hmrk hlm_zero hdm hf0
    hsc_def hsc_pos hsc_le hhdr_sc h4sc_le
    (Nat.le_trans (Nat.add_le_add_left hr0n_le _) hrm_sc) hsb_r0_len
    (hsc_def ▸ hinv_r0) (tl_unsplit_r0_sb hm_r0_out) hQ

private theorem tryLitCheckVal_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {hp init_cv : BitVec 64} {sc f0 : BitVec 32}
    (hb : FactorHdrBounds h) (hlen : ArrLensOk h factorTryLitArrs vs)
    (hw : FactorWitnessInv F0 F_cur h vs) (hnod : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hmrk : MrkZero h vs) (hlm_zero : LmZero h vs) (hdm : h.dense_mode ≠ 0#64)
    (hf0 : f0.toNat < 2 * h.cur_vars.toNat)
    (hsc_def : sc.toNat = factorStepsCap h.scratch_cap.toNat) (hsc_pos : 1 ≤ sc.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs ⋆ R) m)
    (hfail : Q (false, ()) m) (hQ : TryLitPostQ F0 h vs R hp Q) :
    wp Γ Q X (tryLitCheckValExpr hp init_cv h.scratch_cap sc f0) m := by
  have hf0_val : f0.toNat < vs.values.length :=
    (hlen .values (by decide)).symm ▸ tl_2_lt_2mv hf0 hb.cur_vars_le
  unfold tryLitCheckValExpr
  exact tl_ld_hdr (by decide) (FullHdr.slice_values h) (tl_sr hm) <|
    tl_ld_hdr (by decide) (FullHdr.slice_watch_vec h) (tl_sr hm) <|
    tl_ld_hdr (by decide) (FullHdr.slice_watch_stk h) (tl_sr hm) <|
    tl_ld_hdr (by decide) (FullHdr.slice_arena h) (tl_sr hm) <|
    tl_ld_hdr (by decide) (FullHdr.slice_lit_mark h) (tl_sr hm) <|
    tl_ld_hdr (by decide) (FullHdr.slice_scratch_buf h) (tl_sr hm) <|
    tl_ld_i8_32 rfl hf0_val (tl_focus_r0_val hm) <|
    head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
      (fun _ => head_wp_ret rfl hfail)
      (fun _ => tryLitRow0Phase_wp hScan hPick hFilter hCommit hb hlen hw hnod hmrk hlm_zero
        hdm hf0 hsc_def hsc_pos hm hfail hQ)

private theorem tryLitSkel_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec)
    (hp init_cv : BitVec 64) (f0 : BitVec 32) (m : Mem 64)
    (hspec : factorTryLiteralSpec (hp, f0, init_cv, ()) m Q X) :
    wp Γ Q X (tryLitBodySkel (hp, f0, init_cv, ())) m := by
  rcases hspec with ⟨F0, F_cur, h, vs, R, hb, hlen, hw, hnod, hmrk, hlm_zero, hdm, hf0, hm, hQ⟩
  have hfail : Q (false, ()) m := by
    have h_as := tryLit_hdr_after_ant h h.ant_sz
    exact hQ false h.cur_vars h.arena_len h.arena_garbage h.wlen h.wusable h.trail_end h.unassigned
      h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last h.inconsistent h.oom
      h.bva_cnt h.ant_sz h.res_sz vs m (h_as ▸ hb) (h_as ▸ hlen) ⟨F_cur, h_as ▸ hw⟩ (h_as ▸ hnod)
      (h_as ▸ hmrk) (h_as ▸ hlm_zero) (by rw [← h_as]; exact hdm) (Nat.le_refl _) (Nat.le_refl _)
      (fun _ hr => by rw [← h_as]; exact hr) (Nat.le_refl _) rfl
      (fun hb_f => Bool.noConfusion hb_f) (h_as ▸ hm)
  unfold tryLitBodySkel
  refine tl_ld_hdr (by decide) (FullHdr.slice_scratch_cap h) (tl_sr hm) <|
    head_wp_call rfl <| hCap (h.scratch_cap, ()) m _ X ?_
  unfold factorStepsCapSpec; dsimp only
  generalize hsc_bv : BitVec.ofNat 32 (factorStepsCap h.scratch_cap.toNat) = sc
  refine tl_ld_hdr (by decide) (FullHdr.slice_cur_vars h) (tl_sr hm) <|
    tl_ld_hdr (by decide) (FullHdr.slice_max_vars h) (tl_sr hm) <|
    tl_jnz_uge (fun _ => head_wp_ret rfl hfail) fun _ =>
    tl_jnz_eq (fun _ => head_wp_ret rfl hfail) fun hsc_ne => ?_
  have hsc_def : sc.toNat = factorStepsCap h.scratch_cap.toNat := by
    rw [← hsc_bv, tl_ofNat32 (Nat.lt_of_le_of_lt (factorStepsCap_le_4096 _) (by decide))]
  have hsc_pos : 1 ≤ sc.toNat := Nat.pos_of_ne_zero fun hz => hsc_ne (BitVec.eq_of_toNat_eq hz)
  exact tryLitCheckVal_wp hScan hPick hFilter hCommit hb hlen hw hnod hmrk
    hlm_zero hdm hf0 hsc_def hsc_pos hm hfail hQ

public theorem kissat_factor_try_literal_wp (Γ : Env)
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hScan : Γ.Has "kissat_factor_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec) :
    ∀ a m Q X, factorTryLiteralSpec a m Q X →
      Func.wp Γ kissat_factor_try_literal_body a m Q X := by
  intro a m Q X hspec
  rcases a with ⟨hp, f0, init_cv, ⟨⟩⟩
  change wp Γ Q X (kissat_factor_try_literal_body Val Cont (hp, f0, init_cv, ())) m
  rw [← tryLit_body_eq (hp, f0, init_cv, ())]
  exact tryLitSkel_wp hCap hScan hPick hFilter hCommit hp init_cv f0 m hspec

end LeanQbe.T.Examples.Kissat.Proofs.Factor
