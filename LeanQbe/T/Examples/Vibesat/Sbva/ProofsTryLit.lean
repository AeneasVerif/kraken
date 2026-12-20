/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Vibesat.Sbva.Src
public import LeanQbe.T.Examples.Vibesat.Sbva.Spec
public import LeanQbe.T.Examples.Kissat.Spec.Factor
import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Factor.TryLitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Factor.TryLitWp
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas

/-! # `vibesat_sbva_try_literal` WP Soundness Proof (`Vibesat.Sbva.ProofsTryLit`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Sbva.ProofsTryLit

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Examples.Kissat.Ref
  LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
  LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
  LeanQbe.T.Examples.Kissat.Spec.Factor LeanQbe.T.Examples.Kissat.Proofs.Factor
  LeanQbe.T.Examples.Vibesat.Sbva.Src LeanQbe.T.Examples.Vibesat.Sbva.Spec

/-! ## 0. Pure `Nat`/`BitVec`, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem t32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) : (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
private theorem add32 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem ofN32 {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
private theorem ofN32Eq {x : BitVec 32} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 32 n :=
  BitVec.eq_of_toNat_eq (by rw [h, ofN32 (h ▸ x.isLt)])
private theorem add32C {x : BitVec 32} (c : Nat) (hc : c < 2 ^ 32 := by decide) :
    (x.setWidth 64 + BitVec.ofNat 64 c).toNat = x.toNat + c := by
  have hc64 : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hc (by decide))]
  rw [add64 (by rw [z64, hc64]; exact Nat.lt_trans (Nat.add_lt_add x.isLt hc) (by decide)),
    z64, hc64]
private theorem add3j (cr j : BitVec 32) :
    (cr.setWidth 64 + 3#64 + j.setWidth 64).toNat = cr.toNat + 3 + j.toNat := by
  have h3 := add32C (x := cr) 3
  have hlt : cr.toNat + 3 + j.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right cr.isLt 3) j.isLt) (by decide)
  rw [add64 (by rw [h3, z64]; exact hlt), h3, z64]
private theorem mul4Eq (idx : BitVec 64) : idx * 4#64 = BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), show i32.bytes = 4 from rfl, Nat.mul_comm])
private theorem addr32 (b : BitVec 64) {idx : BitVec 32} {n : Nat} (hn : idx.toNat = n) :
    b + idx.setWidth 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) := by rw [mul4Eq, z64, hn]
private theorem addr32_64 (b : BitVec 64) {idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) := by rw [mul4Eq, hn]
private theorem addr8 (b : BitVec 64) {idx : BitVec 32} {n : Nat} (hn : idx.toNat = n) :
    b + idx.setWidth 64 = b + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by rw [z64, BitVec.toNat_ofNat,
    show i8.bytes = 1 from rfl, Nat.one_mul, hn,
    Nat.mod_eq_of_lt (Nat.lt_trans (hn ▸ idx.isLt) (by decide))]
private theorem lt2mv {a cv mv : Nat} (ha : a < 2 * cv) (hcv : cv ≤ mv) : a < 2 * mv :=
  Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left 2 hcv)
private theorem f0OddLt {f0 cv mv : Nat} (hf : f0 < 2 * cv) (hcv : cv ≤ mv) :
    2 * f0 + 1 < 4 * mv := by
  have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (lt2mv hf hcv))
  rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
private theorem kscLt4 {k sc s : Nat} (hk : k ≤ 3) (hs : s < sc) : k * sc + s < 4 * sc :=
  Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hs _)
    (Nat.mul_le_mul_right sc (Nat.succ_le_succ hk))
private theorem kscLt {k1 k2 sc s1 s2 : Nat} (hk : k1 < k2) (hs1 : s1 < sc) :
    k1 * sc + s1 < k2 * sc + s2 :=
  Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hs1 _)
    (Nat.le_trans (Nat.mul_le_mul_right sc hk) (Nat.le_add_right _ _))
private theorem ksc0Lt4 {k sc : Nat} (hk : k ≤ 3) (hp : 0 < sc) : k * sc < 4 * sc := by
  simpa only [Nat.add_zero] using kscLt4 hk hp
private theorem sc1Lt4 {sc s : Nat} (hs : s < sc) : sc + s < 4 * sc := by
  simpa only [Nat.one_mul] using kscLt4 (k := 1) (by decide) hs
private theorem sc0Lt4 {sc : Nat} (hp : 0 < sc) : sc < 4 * sc := by
  simpa only [Nat.add_zero] using sc1Lt4 hp
private theorem rLtKsc {k sc r s : Nat} (hk : 0 < k) (hr : r < sc) : r < k * sc + s := by
  simpa only [Nat.zero_mul, Nat.zero_add] using kscLt (k1 := 0) (k2 := k) (s1 := r) (s2 := s) hk hr
private theorem kscToNat {k : Nat} {sc : BitVec 32} (hk : k ≤ 3) (hsc : sc.toNat ≤ 4096) :
    (BitVec.ofNat 32 k * sc).toNat = k * sc.toNat := by
  rw [BitVec.toNat_mul, ofN32 (Nat.lt_of_le_of_lt hk (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul hk hsc) (by decide))]
private theorem kscAddToNat {k : Nat} {sc s : BitVec 32} (hk : k ≤ 3) (hsc : sc.toNat ≤ 4096)
    (hs : s.toNat ≤ sc.toNat) : (BitVec.ofNat 32 k * sc + s).toNat = k * sc.toNat + s.toNat := by
  have hm := Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul hk hsc) (Nat.le_trans hs hsc))
    (by decide : 3 * 4096 + 4096 < 2 ^ 32)
  rw [add32 (by rw [kscToNat hk hsc]; exact hm), kscToNat hk hsc]
private theorem scAddSub1 {sc s : BitVec 32} (hsc : sc.toNat ≤ 4096) (hs1 : 1 ≤ s.toNat)
    (hs : s.toNat ≤ sc.toNat) : (sc + s - 1#32).toNat = sc.toNat + (s.toNat - 1) := by
  have ha := add32 (a := sc) (b := s) (Nat.lt_of_le_of_lt (Nat.add_le_add hsc
    (Nat.le_trans hs hsc)) (by decide))
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (ha.symm ▸ Nat.le_trans hs1 (Nat.le_add_left _ _))),
    ha, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.add_sub_assoc hs1]
private theorem shl1_64 {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hx (by decide)) (by decide))]
private theorem shl1Add1 {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x <<< (1 : Nat) + 1#64).toNat = 2 * x.toNat + 1 := by
  have hs := shl1_64 hx
  have hlt : 2 * x.toNat + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left hx (by decide : 0 < 2))) (by decide)
  rw [add64 (by rw [hs]; exact hlt), hs]; rfl
private theorem remToNat {cap : BitVec 64} {bump : BitVec 32} (hb : bump.toNat ≤ cap.toNat)
    (hcap : cap.toNat < 2 ^ 32) : (((cap - bump.setWidth 64).setWidth 32) >>> (1 : Nat)).toNat =
      (cap.toNat - bump.toNat) / 2 := by
  have hsub : (cap - bump.setWidth 64).toNat = cap.toNat - bump.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, z64]; exact hb), z64]
  have htr := (t32 (hsub.symm ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) hcap)).trans hsub
  rw [BitVec.toNat_ushiftRight, htr, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem row0MaxProps {cap : BitVec 64} {sc : BitVec 32} (hsc : sc.toNat ≤ 4096)
    (h4sc : 4 * sc.toNat ≤ cap.toNat) (hcap : cap.toNat < 2 ^ 32) : (sc <<< (2 : Nat)).toNat =
      4 * sc.toNat ∧ 4 * sc.toNat +
      (((cap - (sc <<< (2 : Nat)).setWidth 64) / 3#64).setWidth 32).toNat ≤ cap.toNat := by
  have hhdr : (sc <<< (2 : Nat)).toNat = 4 * sc.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 2 = 4 from rfl, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hsc) (by decide))]
  have hsub : (cap - (sc <<< (2 : Nat)).setWidth 64).toNat = cap.toNat - 4 * sc.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, z64, hhdr]; exact h4sc), z64, hhdr]
  have hdiv : ((cap - (sc <<< (2 : Nat)).setWidth 64) / 3#64).toNat =
      (cap.toNat - 4 * sc.toNat) / 3 := by rw [BitVec.toNat_udiv, hsub]; rfl
  have hle := Nat.div_le_self (cap.toNat - 4 * sc.toNat) 3
  have hrm := (t32 (hdiv.symm ▸ Nat.lt_of_le_of_lt (Nat.le_trans hle (Nat.sub_le _ _)) hcap)).trans
    hdiv
  exact ⟨hhdr, hrm.symm ▸ Nat.add_comm _ _ ▸ Nat.add_le_of_le_sub h4sc hle⟩

section Sep
variable {A B C D E F R : Mem 64 → Prop} {hp : BitVec 64} {h h' : FullHdr} {vs vs' : ArrVals}
  {m : Mem 64}
private theorem sr (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h
private theorem sl (h : (A ⋆ (B ⋆ C)) m) : ((A ⋆ B) ⋆ C) m := (sep_assoc A B C).symm ▸ h
private theorem rot2 (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem rot3 (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ (B ⋆ D))) m :=
  rot2 (sep_mono_r (fun _ => rot2) h)
private theorem rot4 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ E)))) m :=
  rot2 (sep_mono_r (fun _ => rot3) h)
private theorem unrot4 (h : (D ⋆ (A ⋆ (B ⋆ (C ⋆ E)))) m) : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m :=
  sep_mono_r (fun _ => sep_mono_r (fun _ => rot2)) (sep_mono_r (fun _ => rot2) (rot2 h))
private theorem rot5 (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m) : (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ F))))) m :=
  rot2 (sep_mono_r (fun _ => rot4) h)
private theorem carveSub {sub rest : List ArrayFieldTag}
    (hsp : ArrSet h factorTryLitArrs vs = (ArrSet h sub vs ⋆ ArrSet h rest vs))
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆ (ArrSet h rest vs ⋆ R)) m :=
  sl (sep_mono_r (fun _ => sr) (sr (hsp ▸ hm)))
private theorem uncarveSub {sub rest : List ArrayFieldTag}
    (hsp : ArrSet h' factorTryLitArrs vs' = (ArrSet h' sub vs' ⋆ ArrSet h' rest vs'))
    (hrest : ArrSet h' rest vs' = ArrSet h rest vs)
    (hm : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆ (ArrSet h rest vs ⋆ R)) m) :
    (Eq (h'.At hp) ⋆ ArrSet h' factorTryLitArrs vs' ⋆ R) m := by
  rw [hsp, hrest]; exact sl (sep_mono_r (fun _ => sl) (sr hm))
private theorem splitClear (hm : (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs ⋆ R) m) :
    (array (t := i8) h.lit_mark vs.lit_mark ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (Eq (h.At hp) ⋆ ArrSet h tryLitClearRest vs ⋆ R)) m := by
  rw [tryLit_split_clear_eq] at hm; simp only [sep_assoc] at hm ⊢
  exact sep_mono_r (fun _ => rot2) (rot2 hm)
private theorem unsplitClear (hrest : ArrSet h tryLitClearRest vs' = ArrSet h tryLitClearRest vs)
    (hm : (array (t := i8) h.lit_mark vs'.lit_mark ⋆ array (t := i32) h.scratch_buf vs'.scratch_buf
      ⋆ (Eq (h.At hp) ⋆ ArrSet h tryLitClearRest vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs' ⋆ R) m := by
  rw [tryLit_split_clear_eq, hrest]; simp only [sep_assoc] at hm ⊢
  exact rot2 (sep_mono_r (fun _ => rot2) hm)
private theorem splitR0 (hm : (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs vs ⋆ R) m) :
    (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        ArrSet h tryLitRow0Rest vs ⋆ R)) m := by
  rw [tryLit_split_row0_eq] at hm; simp only [sep_assoc] at hm ⊢
  exact sep_mono_r (fun _ => sep_mono_r (fun _ => sep_mono_r (fun _ => rot3)))
    (sep_mono_r (fun _ => sep_mono_r (fun _ => rot3)) (sep_mono_r (fun _ => rot3) (rot2 hm)))
private theorem unsplitR0Sb {sb : List (BitVec 32)}
    (hm : (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.scratch_buf sb ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        ArrSet h tryLitRow0Rest vs ⋆ R)) m) :
    (Eq (h.At hp) ⋆ ArrSet h factorTryLitArrs (vs.set .scratch_buf sb) ⋆ R) m := by
  rw [tryLit_split_row0_eq, ArrSet.set_of_not_mem (a := .scratch_buf) (by decide) sb]
  simp only [sep_assoc] at hm ⊢; exact sep_mono_r (fun _ => sep_mono_r (fun _ => rot4)) (rot5 hm)
private theorem focusR0Wv
    (hm : (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
        ArrSet h tryLitRow0Rest vs ⋆ R)) m) :
    (array (t := i32) h.watch_vec vs.watch_vec ⋆ (array (t := i8) h.values vs.values ⋆
      (array (t := i32) h.arena vs.arena ⋆ (array (t := i32) h.watch_stk vs.watch_stk ⋆
        (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
          (Eq (h.At hp) ⋆ (ArrSet h tryLitRow0Rest vs ⋆ R))))))) m := by
  simp only [sep_assoc] at hm; exact rot2 (sep_mono_r (fun _ => rot5) hm)
end Sep

section Kit
variable {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64} {R : Mem 64 → Prop}
  {hp b : BitVec 64} {h h' : FullHdr} {n : Nat} {a a' : Arg Val (.bits n)}
  {e₁ e₂ : Expr Val Cont [Ty.bool]}
private theorem sLdHdr {off : Nat} {val : BitVec 64} {k : BitVec 64 → Expr Val Cont [Ty.bool]}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) : wp Γ Q X (.let_ (Op.mk (.add i64)
      (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p => .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hs] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)
private theorem sStHdr {off : Nat} {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont [Ty.bool]}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m) (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hs] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_; show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'
private theorem sLd32 {idx : BitVec 32} {xs : List (BitVec 32)} {i : Nat}
    {k : BitVec 32 → Expr Val Cont [Ty.bool]} (hn : idx.toNat = i) (hlt : i < xs.length)
    (hm : (array (t := i32) b xs ⋆ R) m) (hk : wp Γ Q X (k (xs[i]'hlt)) m) : wp Γ Q X (.let_
      (Op.mk (.zext 32 64) (.var idx, ())) fun p1 => .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4#64,
      ())) fun p2 => .let_ (Op.mk (.add i64) (.var b, .var p2.1, ())) fun p3 =>
      .load i32 (.var p3.1) k) m := head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
  head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide) (addr32 b hn) hlt hm hk
private theorem sLd32_64 {idx : BitVec 64} {xs : List (BitVec 32)} {i : Nat}
    {k : BitVec 32 → Expr Val Cont [Ty.bool]} (hn : idx.toNat = i) (hlt : i < xs.length)
    (hm : (array (t := i32) b xs ⋆ R) m) (hk : wp Γ Q X (k (xs[i]'hlt)) m) : wp Γ Q X (.let_
      (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun p2 => .let_ (Op.mk (.add i64) (.var b,
      .var p2.1, ())) fun p3 => .load i32 (.var p3.1) k) m := head_wp_mul rfl rfl <|
  head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide) (addr32_64 b hn) hlt hm hk
private theorem sSt32 {idx : BitVec 32} {xs : List (BitVec 32)} {i : Nat} {v : Arg Val i32}
    {k : Expr Val Cont [Ty.bool]} (hn : idx.toNat = i) (hlt : i < xs.length)
    (hm : (array (t := i32) b xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) b (xs.set i v.val) ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X (.let_
      (Op.mk (.zext 32 64) (.var idx, ())) fun p1 => .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4#64,
      ())) fun p2 => .let_ (Op.mk (.add i64) (.var b, .var p2.1, ())) fun p3 => .store (t := i32) v
      (.var p3.1) k) m := head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
  head_wp_add rfl rfl <| wp_store_array (t := i32) (by decide) (addr32 b hn) hlt hm hk
private theorem sSt32_64 {idx : BitVec 64} {xs : List (BitVec 32)} {i : Nat} {v : Arg Val i32}
    {k : Expr Val Cont [Ty.bool]} (hn : idx.toNat = i) (hlt : i < xs.length)
    (hm : (array (t := i32) b xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) b (xs.set i v.val) ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X (.let_
      (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun p2 => .let_ (Op.mk (.add i64) (.var b,
      .var p2.1, ())) fun p3 => .store (t := i32) v (.var p3.1) k) m := head_wp_mul rfl rfl <|
  head_wp_add rfl rfl <| wp_store_array (t := i32) (by decide) (addr32_64 b hn) hlt hm hk
private theorem sLd8 {idx : BitVec 32} {xs : List (BitVec 8)} {i : Nat}
    {k : BitVec 8 → Expr Val Cont [Ty.bool]} (hn : idx.toNat = i) (hlt : i < xs.length)
    (hm : (array (t := i8) b xs ⋆ R) m) (hk : wp Γ Q X (k (xs[i]'hlt)) m) : wp Γ Q X (.let_
      (Op.mk (.zext 32 64) (.var idx, ())) fun p1 => .let_ (Op.mk (.add i64) (.var b, .var p1.1,
      ())) fun p2 => .load i8 (.var p2.1) k) m := head_wp_zext rfl (by decide) <|
  head_wp_add rfl rfl <| wp_load_array (t := i8) (by decide) (addr8 b hn) hlt hm hk
private theorem sSt8 {idx v : BitVec 32} {xs : List (BitVec 8)} {i : Nat}
    {k : Expr Val Cont [Ty.bool]} (hn : idx.toNat = i) (hlt : i < xs.length)
    (hm : (array (t := i8) b xs ⋆ R) m)
    (hk : ∀ m', (array (t := i8) b (xs.set i (v.setWidth 8)) ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 => .let_ (Op.mk (.add i64) (.var b,
      .var p1.1, ())) fun p2 => .let_ (Op.mk (.trunc 32 8) (.imm v, ())) fun p3 => .store (t := i8)
      (.var p3.1) (.var p2.1) k) m := head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
  head_wp_trunc rfl (by decide) <| wp_store_array (t := i8) (by decide) (addr8 b hn) hlt hm hk
private theorem jUlt (h1 : a.val.toNat < a'.val.toNat → wp Γ Q X e₁ m)
    (h2 : a'.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (.let_ (Op.mk
      (.cmp .ult (.bits n) .bool rfl) (a, a', ())) fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun t => h1 (of_decide_eq_true t))
    (fun f => h2 (Nat.le_of_not_lt (of_decide_eq_false f)))
private theorem jUle (h1 : a.val.toNat ≤ a'.val.toNat → wp Γ Q X e₁ m)
    (h2 : a'.val.toNat < a.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (.let_ (Op.mk
      (.cmp .ule (.bits n) .bool rfl) (a, a', ())) fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl (fun t => h1 (of_decide_eq_true t))
    (fun f => h2 (Nat.lt_of_not_le (of_decide_eq_false f)))
private theorem jUgt (h1 : a'.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (h2 : a.val.toNat ≤ a'.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (.let_ (Op.mk
      (.cmp .ugt (.bits n) .bool rfl) (a, a', ())) fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun t => h1 (of_decide_eq_true t))
    (fun f => h2 (Nat.le_of_not_lt (of_decide_eq_false f)))
private theorem jUge (h1 : a'.val.toNat ≤ a.val.toNat → wp Γ Q X e₁ m)
    (h2 : a.val.toNat < a'.val.toNat → wp Γ Q X e₂ m) : wp Γ Q X (.let_ (Op.mk
      (.cmp .uge (.bits n) .bool rfl) (a, a', ())) fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun t => h1 (of_decide_eq_true t))
    (fun f => h2 (Nat.lt_of_not_le (of_decide_eq_false f)))
private theorem jEq (h1 : a.val = a'.val → wp Γ Q X e₁ m) (h2 : a.val ≠ a'.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, a', ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
  (fun t => h1 (beq_iff_eq.mp t)) (fun f => h2 (beq_eq_false_iff_ne.mp f))
private theorem jNe (h1 : a.val ≠ a'.val → wp Γ Q X e₁ m) (h2 : a.val = a'.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, a', ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
  (fun t => h1 (bne_iff_ne.mp t)) (fun f => h2 (bne_eq_false_iff_eq.mp f))
private theorem sJ {ts} {L : Cont ts} {args : Tup (Arg Val) ts} (h : L (vals args) m) :
    wp Γ Q X (.jump L args) m := head_wp_jump rfl rfl h
private theorem sA {k : K1 [Ty.bool] (.bits n)} (h : wp Γ Q X (k (a.val + a'.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add (.bits n)) (a, a', ())) k) m := head_wp_add rfl rfl h
private theorem sZ {x : Arg Val i32} {k : K1 [Ty.bool] i64} (h : wp Γ Q X (k (x.val.setWidth 64,
    ())) m) : wp Γ Q X (.let_ (Op.mk (.zext 32 64) (x, ())) k) m := head_wp_zext rfl (by decide) h
private theorem sI8Cmp0 {o : CmpOp} {v : BitVec 8} (h1 : wp Γ Q X e₁ m) (h2 : wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p0 => .let_ (Op.mk (.sext 8 32)
      (.var v, ())) fun s1 => .let_ (Op.mk (.sext 8 32) (.var p0.1, ())) fun s2 => .let_ (Op.mk
      (.cmp o i32 .bool rfl) (.var s1.1, .var s2.1, ())) fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <|
  head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl (fun _ => h1) fun _ => h2
private theorem sHdrCheck {sc : BitVec 32} (hm : (Eq (h.At hp) ⋆ R) m) (hf : Q (false, ()) m)
    (hk : sc ≠ 0#32 → wp Γ Q X e₁ m) : wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm 776#64, ()))
      fun p1 => .load i64 (.var p1.1) fun v1 => .let_ (Op.mk (.add i64) (.var hp, .imm 768#64, ()))
      fun p2 => .load i64 (.var p2.1) fun v2 => .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var v1,
      .var v2, ())) fun c1 => .jnz (.var c1.1) (.ret (.imm false, ())) (.let_ (Op.mk (.cmp .eq i32
      .bool rfl) (.var sc, .imm 0#32, ())) fun c2 => .jnz (.var c2.1) (.ret (.imm false, ())) e₁))
      m := sLdHdr (by decide) h.slice_cur_vars hm <| sLdHdr (by decide) h.slice_max_vars hm <|
  jUge (fun _ => head_wp_ret rfl hf) fun _ => jEq (fun _ => head_wp_ret rfl hf) hk
private theorem sRow0Max {cap : BitVec 64} {hdr : BitVec 32} {k : K1 [Ty.bool] i32}
    (hk : wp Γ Q X (k (((cap - hdr.setWidth 64) / 3#64).setWidth 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var hdr, ())) fun p1 => .let_ (Op.mk (.sub i64)
      (.var cap, .var p1.1, ())) fun p2 => .let_ (Op.mk (.udiv 64) (.var p2.1, .imm 3#64, ()))
      fun p3 => .let_ (Op.mk (.trunc 64 32) (.var p3.1, ())) k) m :=
  sZ <| head_wp_sub rfl rfl <| head_wp_udiv rfl rfl (by decide) <| head_wp_trunc rfl (by decide) hk
private theorem sWvecLd0 {R : Mem 64 → Prop} {wvPtr : BitVec 64} {f0 : BitVec 32}
    {wv : List (BitVec 32)} {k : K1 [Ty.bool] i64}
    (he : (f0.setWidth 64 <<< (1 : Nat)).toNat = 2 * f0.toNat) (hwe : 2 * f0.toNat < wv.length)
    (hm : (array (t := i32) wvPtr wv ⋆ R) m)
    (hk : wp Γ Q X (k ((wv[2 * f0.toNat]'hwe).setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var f0, ())) fun z1 => .let_ (Op.mk (.sext 32 64)
      (.imm 1#32, ())) fun s1 => .let_ (Op.mk (.shl i64) (.var z1.1, .var s1.1, ())) fun sh1 =>
      .let_ (Op.mk (.mul i64) (.var sh1.1, .imm 4#64, ())) fun m1 => .let_ (Op.mk (.add i64)
      (.var wvPtr, .var m1.1, ())) fun a1 => .load i32 (.var a1.1) fun l1 => .let_ (Op.mk
      (.zext 32 64) (.var l1, ())) k) m :=
  sZ <| head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
  sLd32_64 he hwe hm <| sZ hk
private theorem sWvecLd1 {R : Mem 64 → Prop} {wvPtr : BitVec 64} {f0 : BitVec 32}
    {wv : List (BitVec 32)} {k : K1 [Ty.bool] i64}
    (ho : (f0.setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * f0.toNat + 1)
    (hwo : 2 * f0.toNat + 1 < wv.length) (hm : (array (t := i32) wvPtr wv ⋆ R) m)
    (hk : wp Γ Q X (k ((wv[2 * f0.toNat + 1]'hwo).setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var f0, ())) fun z2 => .let_ (Op.mk (.sext 32 64)
      (.imm 1#32, ())) fun s2 => .let_ (Op.mk (.shl i64) (.var z2.1, .var s2.1, ())) fun sh2 =>
      .let_ (Op.mk (.add i64) (.var sh2.1, .imm 1#64, ())) fun sh3 => .let_ (Op.mk (.mul i64)
      (.var sh3.1, .imm 4#64, ())) fun m2 => .let_ (Op.mk (.add i64) (.var wvPtr, .var m2.1, ()))
      fun a2 => .load i32 (.var a2.1) fun l2 => .let_ (Op.mk (.zext 32 64) (.var l2, ())) k) m :=
  sZ <| head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <| sA <|
  sLd32_64 ho hwo hm <| sZ hk
private theorem sRemHalf {cap : BitVec 64} {bump : BitVec 32}
    {k : K1 [Ty.bool] i32} (hk : wp Γ Q X (k (((cap - bump.setWidth 64).setWidth 32) >>> (1 : Nat),
      ())) m) : wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var bump, ())) fun p1 =>
      .let_ (Op.mk (.sub i64) (.var cap, .var p1.1, ())) fun p2 =>
      .let_ (Op.mk (.trunc 64 32) (.var p2.1, ())) fun p3 =>
      .let_ (Op.mk (.lshr i32) (.var p3.1, .imm 1#32, ())) k) m :=
  sZ <| head_wp_sub rfl rfl <| head_wp_trunc rfl (by decide) <|
  head_wp_lshr_imm (c := 1) rfl (by decide) hk
private theorem sSt4Init {R : Mem 64 → Prop} {scrPtr : BitVec 64} {sc f0 hdr_sz r0n : BitVec 32}
    {sb : List (BitVec 32)} {k : Expr Val Cont [Ty.bool]} (hsc : sc.toNat ≤ 4096)
    (h0 : 0 < sb.length) (h1 : sc.toNat < sb.length) (h2 : 2 * sc.toNat < sb.length)
    (h3 : 3 * sc.toNat < sb.length) (hm : (array (t := i32) scrPtr sb ⋆ R) m)
    (hk : ∀ m', (array (t := i32) scrPtr ((((sb.set 0 f0).set sc.toNat hdr_sz).set (2 * sc.toNat)
      r0n).set (3 * sc.toNat) hdr_sz) ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X (.let_ (Op.mk (.sext 32
      64) (.imm 0#32, ())) fun z0 => .let_ (Op.mk (.mul i64) (.var z0.1, .imm 4#64, ())) fun m0 =>
      .let_ (Op.mk (.add i64) (.var scrPtr, .var m0.1, ())) fun a0 => .store (t := i32) (.var f0)
      (.var a0.1) (.let_ (Op.mk (.zext 32 64) (.var sc, ())) fun z1 => .let_ (Op.mk (.mul i64)
      (.var z1.1, .imm 4#64, ())) fun m1 => .let_ (Op.mk (.add i64) (.var scrPtr, .var m1.1, ()))
      fun a1 => .store (t := i32) (.var hdr_sz) (.var a1.1) (.let_ (Op.mk (.mul i32) (.imm 2#32,
      .var sc, ())) fun i2 => .let_ (Op.mk (.zext 32 64) (.var i2.1, ())) fun z2 => .let_ (Op.mk
      (.mul i64) (.var z2.1, .imm 4#64, ())) fun m2 => .let_ (Op.mk (.add i64) (.var scrPtr,
      .var m2.1, ())) fun a2 => .store (t := i32) (.var r0n) (.var a2.1) (.let_ (Op.mk (.mul i32)
      (.imm 3#32, .var sc, ())) fun i3 => .let_ (Op.mk (.zext 32 64) (.var i3.1, ())) fun z3 =>
      .let_ (Op.mk (.mul i64) (.var z3.1, .imm 4#64, ())) fun m3 => .let_ (Op.mk (.add i64)
      (.var scrPtr, .var m3.1, ())) fun a3 => .store (t := i32) (.var hdr_sz) (.var a3.1) k)))) m :=
  head_wp_sext rfl (by decide) <| sSt32_64 (i := 0) (by decide) h0 hm fun _ hm1 =>
  sSt32 rfl (by rw [List.length_set]; exact h1) hm1 fun _ hm2 => head_wp_mul rfl rfl <|
  sSt32 (kscToNat (k := 2) (by decide) hsc) (by rw [List.length_set, List.length_set]; exact h2)
    hm2 fun _ hm3 => head_wp_mul rfl rfl <| sSt32 (kscToNat (k := 3) (by decide) hsc)
    (by rw [List.length_set, List.length_set, List.length_set]; exact h3) hm3 hk
private theorem sSt4Step {R : Mem 64 → Prop} {scrPtr : BitVec 64}
    {sc step best_lit bump_bv new_qn par_off : BitVec 32} {sb : List (BitVec 32)}
    {k : Expr Val Cont [Ty.bool]} (hsc : sc.toNat ≤ 4096) (hs : step.toNat ≤ sc.toNat)
    (h0 : step.toNat < sb.length) (h1 : sc.toNat + step.toNat < sb.length)
    (h2 : 2 * sc.toNat + step.toNat < sb.length) (h3 : 3 * sc.toNat + step.toNat < sb.length)
    (hm : (array (t := i32) scrPtr sb ⋆ R) m) (hk : ∀ m', (array (t := i32) scrPtr
      ((((sb.set step.toNat best_lit).set (sc.toNat + step.toNat) bump_bv).set
      (2 * sc.toNat + step.toNat) new_qn).set (3 * sc.toNat + step.toNat) par_off) ⋆ R) m' →
      wp Γ Q X k m') : wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var step, ())) fun z0 => .let_ (Op.mk
      (.mul i64) (.var z0.1, .imm 4#64, ())) fun m0 => .let_ (Op.mk (.add i64) (.var scrPtr,
      .var m0.1, ())) fun a0 => .store (t := i32) (.var best_lit) (.var a0.1) (.let_ (Op.mk
      (.add i32) (.var sc, .var step, ())) fun i1 => .let_ (Op.mk (.zext 32 64) (.var i1.1, ()))
      fun z1 => .let_ (Op.mk (.mul i64) (.var z1.1, .imm 4#64, ())) fun m1 => .let_ (Op.mk
      (.add i64) (.var scrPtr, .var m1.1, ())) fun a1 => .store (t := i32) (.var bump_bv)
      (.var a1.1) (.let_ (Op.mk (.mul i32) (.imm 2#32, .var sc, ())) fun j2 => .let_ (Op.mk
      (.add i32) (.var j2.1, .var step, ())) fun i2 => .let_ (Op.mk (.zext 32 64) (.var i2.1, ()))
      fun z2 => .let_ (Op.mk (.mul i64) (.var z2.1, .imm 4#64, ())) fun m2 => .let_ (Op.mk
      (.add i64) (.var scrPtr, .var m2.1, ())) fun a2 => .store (t := i32) (.var new_qn) (.var a2.1)
      (.let_ (Op.mk (.mul i32) (.imm 3#32, .var sc, ())) fun j3 => .let_ (Op.mk (.add i32)
      (.var j3.1, .var step, ())) fun i3 => .let_ (Op.mk (.zext 32 64) (.var i3.1, ())) fun z3 =>
      .let_ (Op.mk (.mul i64) (.var z3.1, .imm 4#64, ())) fun m3 => .let_ (Op.mk (.add i64)
      (.var scrPtr, .var m3.1, ())) fun a3 => .store (t := i32) (.var par_off) (.var a3.1) k))))
      m := sSt32 rfl h0 hm fun _ hm1 => sA <| sSt32 (add32 (Nat.lt_of_le_of_lt (Nat.add_le_add hsc
    (Nat.le_trans hs hsc)) (by decide))) (by rw [List.length_set]; exact h1) hm1 fun _ hm2 =>
  head_wp_mul rfl rfl <| sA <| sSt32 (kscAddToNat (k := 2) (by decide) hsc hs)
    (by rw [List.length_set, List.length_set]; exact h2) hm2 fun _ hm3 => head_wp_mul rfl rfl <|
  sA <| sSt32 (kscAddToNat (k := 3) (by decide) hsc hs)
    (by rw [List.length_set, List.length_set, List.length_set]; exact h3) hm3 hk
end Kit

/-! ## 1. Pure Invariant & Helper Lemmas -/

private def TryLitExitInv (F0 : CNF Nat) (F_cur : List (List Nat)) (h h_0 : FullHdr)
    (vs : ArrVals) (hp : BitVec 64) (sc : BitVec 32) (R : Mem 64 → Prop)
    (bump_bv step best_k : BitVec 32) (h_e : FullHdr) (vs_e : ArrVals) (m' : Mem 64) : Prop :=
  h_e = h.set_ant_sz h_e.ant_sz ∧ FactorHdrBounds h_e ∧ ArrLensOk h_e factorTryLitArrs vs_e ∧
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
  FactorBvaLayout h_e vs_e step.toNat ∧ (Eq (h_e.At hp) ⋆ ArrSet h_e factorTryLitArrs vs_e ⋆ R) m'

private theorem witnessSame {F0 : CNF Nat} {F_cur : List (List Nat)} {h h' : FullHdr}
    {vs vs' : ArrVals} (hw : FactorWitnessInv F0 F_cur h vs)
    (h1 : vs'.arena = vs.arena := by rfl) (h2 : vs'.watch_vec = vs.watch_vec := by rfl)
    (h3 : vs'.watch_stk = vs.watch_stk := by rfl) (h4 : vs'.trail = vs.trail := by rfl)
    (h5 : vs'.values = vs.values := by rfl) (h6 : vs'.level = vs.level := by rfl)
    (h7 : vs'.trail_pos = vs.trail_pos := by rfl) (h8 : vs'.reason = vs.reason := by rfl)
    (hcl : h'.cur_level = h.cur_level := by rfl) (hcv : h'.cur_vars = h.cur_vars := by rfl)
    (hi : h'.inconsistent = h.inconsistent := by rfl) (ha : h'.arena_len = h.arena_len := by rfl)
    (hwl : h'.wlen = h.wlen := by rfl) (hte : h'.trail_end = h.trail_end := by rfl) :
    FactorWitnessInv F0 F_cur h' vs' :=
  tryLit_witnessInv_congr_ws hw (hcl.trans hw.cur_level_zero) hcv hi ha hwl hte h1 h2 h3 h4 h5 h6
    h7 h8

private theorem sbSet4 {sb0 : List (BitVec 32)} {i0 i1 i2 i3 : Nat} {v0 v1 v2 v3 : BitVec 32}
    (h01 : i0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) (h3 : i3 < sb0.length) :
    let pk := (((sb0.set i0 v0).set i1 v1).set i2 v2).set i3 v3
    pk.length = sb0.length ∧ pk[i0]? = some v0 ∧ pk[i1]? = some v1 ∧ pk[i2]? = some v2 ∧
    pk[i3]? = some v3 ∧
    ∀ idx, idx ≠ i0 → idx ≠ i1 → idx ≠ i2 → idx ≠ i3 → pk[idx]? = sb0[idx]? := by
  have h2 := Nat.lt_trans h23 h3; have h1 := Nat.lt_trans h12 h2; have h0 := Nat.lt_trans h01 h1
  have h02 := Nat.lt_trans h01 h12; have h03 := Nat.lt_trans h02 h23
  have h13 := Nat.lt_trans h12 h23
  exact ⟨by rw [List.length_set, List.length_set, List.length_set, List.length_set],
    by rw [List.getElem?_set_ne (Nat.ne_of_gt h03), List.getElem?_set_ne (Nat.ne_of_gt h02),
        List.getElem?_set_ne (Nat.ne_of_gt h01), List.getElem?_set_self h0],
    by rw [List.getElem?_set_ne (Nat.ne_of_gt h13), List.getElem?_set_ne (Nat.ne_of_gt h12),
        List.getElem?_set_self (by rw [List.length_set]; exact h1)],
    by rw [List.getElem?_set_ne (Nat.ne_of_gt h23),
        List.getElem?_set_self (by rw [List.length_set, List.length_set]; exact h2)],
    by rw [List.getElem?_set_self
        (by rw [List.length_set, List.length_set, List.length_set]; exact h3)],
    fun idx n0 n1 n2 n3 => by rw [List.getElem?_set_ne n3.symm, List.getElem?_set_ne n2.symm,
      List.getElem?_set_ne n1.symm, List.getElem?_set_ne n0.symm]⟩

private theorem largeLitsLt {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {w0 cfl csz : BitVec 32} (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvl : vs.values.length = 2 * h.max_vars.toNat)
    (hac : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (href : w0.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hw0 : w0.toNat < vs.arena.length) (hcr : w0.toNat + 3 + csz.toNat ≤ vs.arena.length)
    (hcfl : vs.arena[w0.toNat]'hw0 = cfl) (hfl : cfl &&& (524288#32 ||| 4194304#32) = 0#32)
    (hcsz : arenaClauseSize vs.arena w0.toNat = csz.toNat) : ∀ k (hk : k < csz.toNat),
    (vs.arena[w0.toNat + 3 + k]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hcr)).toNat <
      vs.values.length := fun k hk => by
  have hgarb : arenaClauseGarb vs.arena w0.toNat = false := by
    unfold arenaClauseGarb arenaHdr
    rw [List.getElem?_eq_getElem hw0, Option.getD_some, hcfl, tryLit_cfl_garb_false hfl]; rfl
  have hlen :
      k < ((vs.arena.drop (w0.toNat + 3)).take (arenaClauseSize vs.arena w0.toNat)).length := by
    rw [List.length_take, List.length_drop, hcsz,
      Nat.min_eq_left (Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hcr))]; exact hk
  exact hvl.symm ▸ lt2mv (hac.lits_lt w0.toNat href hgarb _ (by
    rw [arenaClauseLits]
    refine List.mem_map.mpr ⟨_, List.mem_iff_getElem.mpr ⟨k, hlen, ?_⟩, rfl⟩
    rw [List.getElem_take, List.getElem_drop])) hcv

/-! ## 2. Large-Clause Scan & Step-Body WP Lemmas -/

private theorem sbvaLargeScan_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {valPtr arPtr : BitVec 64} {values : List (BitVec 8)} {ar : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {f0 cr csz : BitVec 32}
    {kExit : Tup Val [i32, Ty.bool, Ty.bool] → Expr Val Cont [Ty.bool]}
    (hcr : cr.toNat + 3 + csz.toNat ≤ ar.length)
    (hlits : ∀ k (hk : k < csz.toNat),
      (ar[cr.toNat + 3 + k]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hcr)).toNat <
        values.length)
    (hm : (array (t := i8) valPtr values ⋆ (array (t := i32) arPtr ar ⋆ R)) m)
    (hk : ∀ (j : BitVec 32) (has_f0 sat : Bool),
      (sat = false → has_f0 = true → ∃ k < csz.toNat, ar[cr.toNat + 3 + k]? = some f0) →
      wp Γ Q X (kExit (j, has_f0, sat, ())) m) :
    wp Γ Q X (.group (sig := [[i32, Ty.bool, Ty.bool]]) (fun _ => Blocks.cons kExit Blocks.nil)
      fun Js => .group (sig := [[i32, Ty.bool]]) (fun Js_2 => Blocks.cons (fun p =>
      .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p.1, .var csz, ())) fun c => .jnz (.var c.1)
      (.let_ (Op.mk (.zext 32 64) (.var cr, ())) fun a1 => .let_ (Op.mk (.add i64) (.var a1.1,
      .imm 3#64, ())) fun a2 => .let_ (Op.mk (.zext 32 64) (.var p.1, ())) fun a3 => .let_ (Op.mk
      (.add i64) (.var a2.1, .var a3.1, ())) fun a4 => .let_ (Op.mk (.mul i64) (.var a4.1,
      .imm 4#64, ())) fun a5 => .let_ (Op.mk (.add i64) (.var arPtr, .var a5.1, ())) fun a6 =>
      .load i32 (.var a6.1) fun ld => .let_ (Op.mk (.zext 32 64) (.var ld, ())) fun v1 => .let_
      (Op.mk (.add i64) (.var valPtr, .var v1.1, ())) fun v2 => .load i8 (.var v2.1) fun lv =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z0 => .let_ (Op.mk (.sext 8 32) (.var lv,
      ())) fun s1 => .let_ (Op.mk (.sext 8 32) (.var z0.1, ())) fun s2 => .let_ (Op.mk (.cmp .sgt
      i32 .bool rfl) (.var s1.1, .var s2.1, ())) fun sg => .jnz (.var sg.1) (.jump Js.1 (.var p.1,
      .var p.2.1, .imm true, ())) (.group (sig := [[Ty.bool]]) (fun _ => Blocks.cons (fun q =>
      .let_ (Op.mk (.add i32) (.var p.1, .imm 1#32, ())) fun j1 => .jump Js_2.1 (.var j1.1,
      .var q.1, ())) Blocks.nil) fun Js_3 => .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var ld,
      .var f0, ())) fun eq => .jnz (.var eq.1) (.jump Js_3.1 (.imm true, ())) (.jump Js_3.1
      (.var p.2.1, ())))) (.jump Js.1 (.var p.1, .var p.2.1, .imm false, ()))) Blocks.nil)
      fun Js_2 => .jump Js_2.1 (.imm 0#32, .imm false, ())) m := by
  refine wp_while_break_state (α := BitVec 32 × Bool) (β := BitVec 32 × Bool × Bool)
    (fun s => (s.1, s.2.1, s.2.2, ())) (fun s m' => m' = m ∧ (s.2.2 = false → s.2.1 = true →
      ∃ k < csz.toNat, ar[cr.toNat + 3 + k]? = some f0)) (fun s => (s.1, s.2, ()))
    (fun s => csz.toNat - s.1.toNat) (fun s m' => m' = m ∧ s.1.toNat ≤ csz.toNat ∧
      (s.2 = true → ∃ k < s.1.toNat, ar[cr.toNat + 3 + k]? = some f0))
    (fun _ s _ hs => by rw [hs.1, Blocks.get_here]; exact hk s.1 s.2.1 s.2.2 hs.2) ?_
    (fun _ _ _ hL => sJ <| hL (0#32, false) m ⟨rfl, Nat.zero_le _, fun h => Bool.noConfusion h⟩)
  rintro B L ⟨j, hf⟩ m' hB hL ⟨hmeq, hj_le, hhf⟩; cases hmeq; rw [Blocks.get_here]; dsimp only
  refine jUlt (fun hj_lt => ?_) fun hj_ge => sJ <|
    hB (j, hf, false) m ⟨rfl, fun _ h => (Nat.le_antisymm hj_le hj_ge) ▸ hhf h⟩
  have hlt_ar : cr.toNat + 3 + j.toNat < ar.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) hcr
  have hj1 : (j + 1#32).toNat = j.toNat + 1 :=
    add32 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj_lt) csz.isLt)
  refine sZ <| sA <| sZ <| sA <| sLd32_64 (add3j cr j) hlt_ar (rot2 hm) <|
    sLd8 rfl (hlits j.toNat hj_lt) hm <| sI8Cmp0 (sJ <| hB (j, hf, true) m
      ⟨rfl, fun h => Bool.noConfusion h⟩) <| wp_join_state1 (fun x : Bool => x) (fun nhf m'' =>
        m'' = m ∧ (nhf = true → ∃ k < j.toNat + 1, ar[cr.toNat + 3 + k]? = some f0))
      (fun _ nhf _ h => by
        rw [h.1, Blocks.get_here]
        exact sA <| sJ <| hL (j + 1#32, nhf) m
          (hj1.symm ▸ Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self _))
          ⟨rfl, hj1.symm ▸ Nat.succ_le_of_lt hj_lt, hj1.symm ▸ h.2⟩)
      fun _ hJ2 => jEq
        (fun heq => sJ <| hJ2 true m ⟨rfl, fun _ => ⟨j.toNat, Nat.lt_succ_self _,
          by dsimp only [Arg.val] at heq; rw [List.getElem?_eq_getElem hlt_ar, heq]⟩⟩)
        (fun _ => sJ <| hJ2 hf m ⟨rfl, fun h =>
          let ⟨k, hkl, hke⟩ := hhf h; ⟨k, Nat.lt_succ_of_lt hkl, hke⟩⟩)

private theorem sbvaStepBody_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hScan : Γ.Has "vibesat_sbva_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h h_0 h_e : FullHdr} {vs vs_e : ArrVals}
    {R : Mem 64 → Prop} {m' : Mem 64} {hp initLits elimBound best_red : BitVec 64}
    {sc f0 bump_bv step cur_qn best_k row_off : BitVec 32}
    {Js Js_1 : Cont [i32, i32, i32, i32, i64]}
    (h_is_ant0 : h_0 = h.set_ant_sz h_0.ant_sz)
    (hsc_def : sc.toNat = factorStepsCap h_0.scratch_cap.toNat) (hsc_pos : 1 ≤ sc.toNat)
    (hsc_le : sc.toNat ≤ 4096) (hf0 : f0.toNat < 2 * h_0.cur_vars.toNat)
    (hstep_lt : step.toNat < sc.toNat)
    (hcur_qn : cur_qn = vs_e.scratch_buf[2 * sc.toNat + (step.toNat - 1)]?.getD 0#32)
    (hrow_d : row_off = vs_e.scratch_buf[sc.toNat + (step.toNat - 1)]?.getD 0#32)
    (hcnt_e : TryLitCountedInv h_e vs_e step.toNat)
    (hInv : TryLitExitInv F0 F_cur h h_0 vs hp sc R bump_bv step best_k h_e vs_e m')
    (hJs : ∀ b s cq bk br h_x vs_x m_x,
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m_x → Js (b, s, cq, bk, br, ()) m_x)
    (hJs1 : ∀ b s cq bk br h_x vs_x m_x, sc.toNat - s.toNat < sc.toNat - step.toNat →
      cq = vs_x.scratch_buf[2 * sc.toNat + (s.toNat - 1)]?.getD 0#32 →
      TryLitCountedInv h_x vs_x s.toNat →
      TryLitExitInv F0 F_cur h h_0 vs hp sc R b s bk h_x vs_x m_x →
      Js_1 (b, s, cq, bk, br, ()) m_x) :
    wp Γ Q X (.call (as := [i64, i32, i32, i64]) (bs := [i32]) "vibesat_sbva_scan_candidates"
      (.var hp, .var row_off, .var cur_qn, .var initLits, ()) fun p_73 =>
    .call (as := [i64, i32, i32]) (bs := [i32]) "kissat_factor_pick_candidate"
      (.var hp, .var p_73.1, .var f0, ()) fun p_74 =>
    .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p_74.1, .imm 4294967295#32, ())) fun p_75 =>
    .jnz (.var p_75.1) (.jump Js (.var bump_bv, .var step, .var cur_qn, .var best_k, .var best_red,
      ())) (.let_ (Op.mk (.add i64) (.var hp, .imm 1136#64, ())) fun p_76 => .load i64 (.var p_76.1)
      fun ld_15 => .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var ld_15, .imm 0#64, ())) fun p_77 =>
      .jnz (.var p_77.1) (.jump Js (.var bump_bv, .var step, .var cur_qn, .var best_k,
      .var best_red, ())) (.let_ (Op.mk (.zext 32 64) (.var bump_bv, ())) fun p_78 => .let_ (Op.mk
      (.sub i64) (.var h_0.scratch_cap, .var p_78.1, ())) fun p_79 => .let_ (Op.mk (.trunc 64 32)
      (.var p_79.1, ())) fun p_80 => .let_ (Op.mk (.lshr i32) (.var p_80.1, .imm 1#32, ()))
      fun p_81 => .group (sig := [[i32]]) (fun _ => Blocks.cons (fun p_82 => .let_ (Op.mk (.cmp .ult
      i32 .bool rfl) (.var p_82.1, .imm 2#32, ())) fun p_83 => .jnz (.var p_83.1) (.jump Js
      (.var bump_bv, .var step, .var cur_qn, .var best_k, .var best_red, ())) (.let_ (Op.mk
      (.add i32) (.var bump_bv, .var p_82.1, ())) fun p_84 => .let_ (Op.mk (.zext 32 64)
      (.var p_74.1, ())) fun p_85 => .let_ (Op.mk (.add i64) (.var h_0.lit_mark, .var p_85.1, ()))
      fun p_86 => .let_ (Op.mk (.trunc 32 8) (.imm 1#32, ())) fun p_87 => .store (t := i8)
      (.var p_87.1) (.var p_86.1) (.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [i32])
      "kissat_factor_filter_row" (.var hp, .var row_off, .var bump_bv, .var p_84.1, .var cur_qn,
      .var p_74.1, ()) fun p => .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p.1, .imm 2#32, ()))
      fun p_88 => .jnz (.var p_88.1) (.let_ (Op.mk (.zext 32 64) (.var p_74.1, ())) fun q1 => .let_
      (Op.mk (.add i64) (.var h_0.lit_mark, .var q1.1, ())) fun q2 => .let_ (Op.mk (.trunc 32 8)
      (.imm 0#32, ())) fun q3 => .store (t := i8) (.var q3.1) (.var q2.1) (.jump Js (.var bump_bv,
      .var step, .var p.1, .var best_k, .var best_red, ()))) (.let_ (Op.mk (.zext 32 64) (.var step,
      ())) fun q1 => .let_ (Op.mk (.mul i64) (.var q1.1, .imm 4#64, ())) fun q2 => .let_ (Op.mk
      (.add i64) (.var h_0.scratch_buf, .var q2.1, ())) fun q3 => .store (t := i32) (.var p_74.1)
      (.var q3.1) (.let_ (Op.mk (.add i32) (.var sc, .var step, ())) fun p_92 => .let_ (Op.mk
      (.zext 32 64) (.var p_92.1, ())) fun q1 => .let_ (Op.mk (.mul i64) (.var q1.1, .imm 4#64, ()))
      fun q2 => .let_ (Op.mk (.add i64) (.var h_0.scratch_buf, .var q2.1, ())) fun q3 => .store
      (t := i32) (.var bump_bv) (.var q3.1) (.let_ (Op.mk (.mul i32) (.imm 2#32, .var sc, ()))
      fun p_96 => .let_ (Op.mk (.add i32) (.var p_96.1, .var step, ())) fun p_97 => .let_ (Op.mk
      (.zext 32 64) (.var p_97.1, ())) fun q1 => .let_ (Op.mk (.mul i64) (.var q1.1, .imm 4#64, ()))
      fun q2 => .let_ (Op.mk (.add i64) (.var h_0.scratch_buf, .var q2.1, ())) fun q3 => .store
      (t := i32) (.var p.1) (.var q3.1) (.let_ (Op.mk (.mul i32) (.imm 3#32, .var sc, ()))
      fun p_101 => .let_ (Op.mk (.add i32) (.var p_101.1, .var step, ())) fun p_102 => .let_ (Op.mk
      (.zext 32 64) (.var p_102.1, ())) fun q1 => .let_ (Op.mk (.mul i64) (.var q1.1, .imm 4#64,
      ())) fun q2 => .let_ (Op.mk (.add i64) (.var h_0.scratch_buf, .var q2.1, ())) fun q3 => .store
      (t := i32) (.var p_84.1) (.var q3.1) (.let_ (Op.mk (.add i32) (.var p_84.1, .var p.1, ()))
      fun p_106 => .let_ (Op.mk (.add i32) (.var step, .imm 1#32, ())) fun p_107 => .let_ (Op.mk
      (.zext 32 64) (.var p_107.1, ())) fun p_108 => .let_ (Op.mk (.zext 32 64) (.var p.1, ()))
      fun p_109 => .let_ (Op.mk (.mul i64) (.var p_108.1, .var p_109.1, ())) fun p_110 => .let_
      (Op.mk (.add i64) (.var p_108.1, .var p_109.1, ())) fun p_111 => .group (sig := [[i32, i64]])
      (fun _ => Blocks.cons (fun p_112 => .jump Js_1 (.var p_106.1, .var p_107.1, .var p.1,
      .var p_112.1, .var p_112.2.1, ())) Blocks.nil) fun Js_3 => tryLitBestRedExpr elimBound step
      best_k p_107.1 best_red p_110.1 p_111.1 Js_3.1)))))))) Blocks.nil) fun Js_2 => .let_ (Op.mk
      (.cmp .ugt i32 .bool rfl) (.var p_81.1, .var cur_qn, ())) fun p => .jnz (.var p.1)
      (.jump Js_2.1 (.var cur_qn, ())) (.jump Js_2.1 (.var p_81.1, ()))))) m' := by
  rcases hInv with ⟨h_ant, hb_e, hlen_e, hw_e, hnod_e, hmrk_e, hdm_e, hlv_e, har_e, hgu_e,
    hlmp, hscp, hscc, hstep1, _, hblo, hbhi, hbk, _, hmat, hlay, hm'⟩
  have hrow_m := hmat.2.2.2.2.2 (step.toNat - 1) (Nat.sub_lt hstep1 Nat.zero_lt_one)
  have hsc_e : factorStepsCap h_e.scratch_cap.toNat = sc.toNat := by rw [hscc, ← hsc_def]
  have h_ro_nat : (vs_e.scratch_buf[factorStepsCap h_e.scratch_cap.toNat +
      (step.toNat - 1)]?.getD 0#32).toNat = row_off.toNat := by rw [hsc_e, ← hrow_d]
  have h_qn_nat : (vs_e.scratch_buf[2 * factorStepsCap h_e.scratch_cap.toNat +
      (step.toNat - 1)]?.getD 0#32).toNat = cur_qn.toNat := by rw [hsc_e, ← hcur_qn]
  refine head_wp_call rfl <| hScan (hp, row_off, cur_qn, initLits, ()) m' _ X
    ⟨F_cur, h_e, vs_e, (ArrSet h_e (factorTryLitArrs.filter fun t => !(t ∈ factorScanArrs))
      vs_e ⋆ R), hb_e, tryLit_arrLensOk_mono (by decide) hlen_e, hw_e.arena, hw_e.watches, hlv_e,
      hdm_e, tryLitCountedInv_to_scan_pre hcnt_e,
      (by have h1 := hrow_m.2.2.2.1; rw [h_ro_nat, h_qn_nat] at h1; exact Nat.le_trans h1 hbhi),
      fun i hi => by
        have ⟨res, _, _, hr, _, _⟩ := hrow_m.2.2.2.2.2 i (h_qn_nat.symm ▸ hi)
        rw [h_ro_nat] at hr; unfold FactorRowEntryOk at hr; unfold FactorScanEntryOk
        by_cases hf : vs_e.scratch_buf[row_off.toNat + i]?.getD 0#32 &&& 2147483648#32 ≠ 0#32
        · simp only [eq_true hf, ite_true] at hr ⊢; exact hr.1
        · simp only [eq_false hf, ite_false] at hr ⊢; exact ⟨hr.1, hr.2.1⟩,
      carveSub (tryLitArrs_split_scan h_e vs_e) hm', ?_⟩
  intro ncntd ar_s ws_s ws1_s ws2_s ant_s m_s h_s vs_s hlen_s har_pt_s hncnt_le hws1_s hm_s
  let vs_s0 : ArrVals :=
    { vs_e with arena := ar_s, wsort := ws_s, work_stk1 := ws1_s, work_stk2 := ws2_s }
  have hvs_s0 : vs_s = vs_s0 := rfl; rw [hvs_s0] at hlen_s hm_s
  have h_is_ant_s : h_s = h.set_ant_sz h_s.ant_sz := by change h_e.set_ant_sz _ = _; rw [h_ant]; rfl
  have hb_s := factorHdrBounds_set_ant_sz hb_e ant_s
  have hlen_s_tl : ArrLensOk h_s factorTryLitArrs vs_s0 := hvs_s0 ▸ tryLit_arrLensOk_congr_hdr
    (FullHdr.CfgEq.refl h_e) (tryLit_arrLensOk_set (hlen_s .work_stk2 (by decide))
      (tryLit_arrLensOk_set (hlen_s .work_stk1 (by decide)) (tryLit_arrLensOk_set
        (hlen_s .wsort (by decide)) (tryLit_arrLensOk_set (hlen_s .arena (by decide)) hlen_e))))
  have ⟨har_refs_es, hw_ar, hnod_ar, hmat_ar⟩ := tryLit_scan_ar_preserve hb_e
    (hlen_e .arena (by decide)) (hlen_s .arena (by decide)) hw_e hnod_e hmat har_pt_s
  have hm_s_tl := uncarveSub (tryLitArrs_split_scan h_s vs_s0) (by
    rw [ArrSet.congr_hdr (FullHdr.CfgEq.symm (FullHdr.CfgEq.refl h_e)), ← hvs_s0]
    exact (ArrSet.set_of_not_mem (a := .work_stk2) (by decide) ws2_s).trans
      ((ArrSet.set_of_not_mem (a := .work_stk1) (by decide) ws1_s).trans
        ((ArrSet.set_of_not_mem (a := .wsort) (by decide) ws_s).trans
          (ArrSet.set_of_not_mem (a := .arena) (by decide) ar_s)))) hm_s
  refine head_wp_call rfl <| hPick (hp, ncntd, f0, ()) m_s _ X
    ⟨h_s, vs_s0, (ArrSet h_s (factorTryLitArrs.filter fun t => !(t ∈ factorPickCandArrs))
      vs_s0 ⋆ R), hb_s.max_vars_lt, hb_s.cur_vars_le, tryLit_arrLensOk_mono (by decide) hlen_s_tl,
      (by have hc : h_e.cur_vars = h_0.cur_vars := by rw [h_ant, h_is_ant0]; rfl
          exact hc.symm ▸ hf0),
      hncnt_le, fun i hi => (hws1_s i hi).2, carveSub (tryLitArrs_split_pick h_s vs_s0) hm_s_tl, ?_⟩
  intro best_lit ws_p m_p vs_p hws_p hbest hm_p
  let vs_p0 : ArrVals := { vs_s0 with wsort := ws_p }; have hvs_p0 : vs_p = vs_p0 := rfl
  rw [hvs_p0] at hm_p
  have hlen_p : ArrLensOk h_s factorTryLitArrs vs_p0 := hvs_p0 ▸ tryLit_arrLensOk_set hws_p
    hlen_s_tl; have hw_p : FactorWitnessInv F0 F_cur h_s vs_p0 := witnessSame (witnessSame hw_ar)
  have hcnt_p : TryLitCountedInv h_s vs_p0 step.toNat := tryLitCountedInv_congr_scan rfl rfl
    (fun _ _ => rfl) rfl hcnt_e; have hmat_p : FactorBvaMatrixInv F_cur h_s vs_p0 step.toNat
    bump_bv.toNat := tryLit_bvaMatrix_congr rfl rfl rfl rfl rfl hmat_ar
  have hlay_p : FactorBvaLayout h_s vs_p0 step.toNat := tryLit_bvaLayout_congr rfl rfl hlay
  have hm_p_tl := uncarveSub (tryLitArrs_split_pick h_s vs_p0)
    (hvs_p0 ▸ ArrSet.set_of_not_mem (a := .wsort) (by decide) ws_p) hm_p
  have h_ex_p := hJs bump_bv step cur_qn best_k best_red h_s vs_p0 m_p ⟨h_is_ant_s, hb_s, hlen_p,
    hw_p, hnod_ar, tryLit_mrkZero_of_eq_arr rfl rfl hmrk_e, hdm_e, hlv_e,
    fun r hr => har_refs_es r (har_e r hr), hgu_e, hlmp, hscp, hscc, hstep1, Nat.le_of_lt hstep_lt,
    hblo, hbhi, hbk, tryLitClearInv_of_counted hb_s hcnt_p, hmat_p, hlay_p, hm_p_tl⟩
  have hlmp_s : h_s.lit_mark = h_0.lit_mark := hlmp; have hscp_s : h_s.scratch_buf = h_0.scratch_buf
    := hscp; have hscc_s : h_s.scratch_cap = h_0.scratch_cap := hscc
  rw [← hlmp_s, ← hscp_s, ← hscc_s]
  refine jEq (fun _ => sJ h_ex_p) fun hbl_ne => sLdHdr (by decide) h_s.slice_ant_sz (sr hm_p_tl) <|
    jEq (fun _ => sJ h_ex_p) fun _ => sRemHalf ?_
  have hbest_lt := hbest.resolve_left hbl_ne; have hcap_lt32 : h_s.scratch_cap.toNat < 2 ^ 32 :=
    Nat.lt_trans hb_s.scratch_cap_lt (by decide); have hrem := remToNat hbhi hcap_lt32
  refine wp_join_state1 (fun x : BitVec 32 => x) (fun max_new m'' => max_new.toNat = min
      ((h_s.scratch_cap.toNat - bump_bv.toNat) / 2) cur_qn.toNat ∧ m'' = m_p)
    (fun _ max_new _ hmx => ?_) fun _ hJs2 => jUgt
      (fun hlt => sJ <| hJs2 cur_qn m_p ⟨(Nat.min_eq_right (Nat.le_of_lt (hrem ▸ hlt))).symm, rfl⟩)
      (fun hle => sJ <| hJs2 _ m_p ⟨hrem.trans (Nat.min_eq_left (hrem ▸ hle)).symm, rfl⟩)
  rw [hmx.2, Blocks.get_here]; refine jUlt (fun _ => sJ h_ex_p) fun _ => ?_
  have hbump2_le : bump_bv.toNat + 2 * max_new.toNat ≤ h_s.scratch_cap.toNat :=
    Nat.add_comm _ _ ▸ Nat.add_le_of_le_sub hbhi
      (Nat.le_trans (Nat.mul_le_mul_left 2 (hmx.1 ▸ Nat.min_le_left _ _)) (Nat.mul_div_le _ 2))
  have hpar_eq : (bump_bv + max_new).toNat = bump_bv.toNat + max_new.toNat := add32
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide)) _)
      hbump2_le) hcap_lt32)
  have hlm_len : vs_p0.lit_mark.length = 2 * h_s.max_vars.toNat := hlen_p .lit_mark (by decide)
  refine sA <| sSt8 rfl (hlm_len.symm ▸ lt2mv hbest_lt hb_s.cur_vars_le) (sr (splitClear hm_p_tl))
    fun m_m hm_m => ?_
  let lm1 := vs_p0.lit_mark.set best_lit.toNat 1#8
  let vs_m : ArrVals := { vs_p0 with lit_mark := lm1 }; have hvs_m : vs_m = vs_p0.set .lit_mark lm1
    := rfl; have hlm1_len : lm1.length = 2 * h_s.max_vars.toNat := List.length_set.trans hlm_len
  have hlen_m : ArrLensOk h_s factorTryLitArrs vs_m := hvs_m.symm ▸ tryLit_arrLensOk_set hlm1_len
    hlen_p; have hm_m_tl := hvs_m.symm ▸ unsplitClear (ArrSet.set_of_not_mem (a := .lit_mark)
    (by decide) lm1) (sl hm_m)
  have hpre_flt := tryLitCountedInv_to_filter_pre_mark hb_s hlm_len hbest_lt hcnt_p
  refine head_wp_call rfl <| hFilter (hp, row_off, bump_bv, bump_bv + max_new, cur_qn, best_lit, ())
    m_m _ X ⟨F_cur, h_s, vs_m, step.toNat, bump_bv.toNat, (ArrSet h_s (factorTryLitArrs.filter
      fun t => !(t ∈ factorFilterRowArrs)) vs_m ⋆ R), hb_s, tryLit_arrLensOk_mono (by decide)
      hlen_m, hw_p.arena, hw_p.watches, hnod_ar, hlv_e, hdm_e, hsc_e.symm ▸ hsc_pos, hstep1,
      hsc_e.symm ▸ hstep_lt, h_ro_nat.symm, h_qn_nat.symm, rfl, hpar_eq.symm ▸ Nat.le_add_right _ _,
      by rw [hpar_eq, Nat.add_sub_cancel_left, Nat.add_assoc, ← Nat.two_mul]; exact hbump2_le,
      hbest_lt, hmat_p, hpre_flt.1, hpre_flt.2, carveSub (tryLitArrs_split_filter h_s vs_m)
      hm_m_tl, ?_⟩
  intro new_qn sb_f ant_f m_f h_f vs_f max_new_n hsb_len hnqn_le hsb_pres hnm hm_f
  have hmax_eq : max_new_n = max_new.toNat := by dsimp only [max_new_n]; rw [hpar_eq,
    Nat.add_sub_cancel_left]
  rw [hmax_eq] at hnqn_le hsb_pres
  let vs_f0 : ArrVals := { vs_p0 with scratch_buf := sb_f }
  let vs_f1 : ArrVals := { vs_m with scratch_buf := sb_f }; have hvs_f1 : vs_f = vs_f1 := rfl
  have hm_f_tl : (Eq (h_f.At hp) ⋆ ArrSet h_f factorTryLitArrs vs_f1 ⋆ R) m_f := hvs_f1 ▸
    uncarveSub (tryLitArrs_split_filter h_f vs_f) (by
      rw [ArrSet.congr_hdr (FullHdr.CfgEq.symm (FullHdr.CfgEq.refl h_s))]
      exact ArrSet.set_of_not_mem (a := .scratch_buf) (by decide) sb_f) hm_f
  have h_is_ant_f : h_f = h.set_ant_sz h_f.ant_sz := by change h_s.set_ant_sz _ = _; rw [h_is_ant_s]
                                                        rfl
  have hb_f := factorHdrBounds_set_ant_sz hb_s ant_f; have hlen_f : ArrLensOk h_f factorTryLitArrs
    vs_f1 := hvs_f1 ▸ tryLit_arrLensOk_congr_hdr (FullHdr.CfgEq.refl h_s) (tryLit_arrLensOk_set
    hsb_len hlen_m); have hw_f : FactorWitnessInv F0 F_cur h_f vs_f1 := witnessSame hw_p
  have hsb_below : ∀ idx < bump_bv.toNat, sb_f[idx]? = vs_p0.scratch_buf[idx]? := fun idx hi =>
    hsb_pres idx (Nat.lt_of_lt_of_le hi hbhi) (fun h => Nat.not_le_of_gt hi h.1)
      (fun h => Nat.not_le_of_gt hi (Nat.le_trans (Nat.le_add_right _ _) (hpar_eq ▸ h.1)))
  have hcnt_f0 : TryLitCountedInv h_f vs_f0 step.toNat := tryLitCountedInv_congr_scan rfl rfl
    (fun r hr => hsb_below r (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_trans hr hstep_lt)
      (Nat.le_mul_of_pos_left _ (by decide))) hblo)) rfl hcnt_p
  have ⟨hmat_p', hlay_p'⟩ := tryLit_bvaMatrix_preserve_ge hmat_p hlay_p hsb_below
  have h_lm_fs : h_f.lit_mark = h_s.lit_mark := rfl; have h_sc_fs : h_f.scratch_buf =
    h_s.scratch_buf := rfl
  have hm_ls : (array (t := i8) h_s.lit_mark lm1 ⋆ array (t := i32) h_s.scratch_buf sb_f ⋆
      (Eq (h_f.At hp) ⋆ ArrSet h_f tryLitClearRest vs_f1 ⋆ R)) m_f := by
    rw [← h_lm_fs, ← h_sc_fs]; exact splitClear (vs := vs_f1) hm_f_tl
  refine jUlt (fun _ => sSt8 rfl (hlm1_len.symm ▸ lt2mv hbest_lt hb_s.cur_vars_le) (sr hm_ls)
    fun m_clr hm_clr => sJ ?_) fun hnqn_ge2 => ?_
  · let clr_lm := lm1.set best_lit.toNat 0#8; let vs_clr : ArrVals := { vs_f1 with lit_mark :=
      clr_lm }
    exact hJs bump_bv step new_qn best_k best_red h_f vs_clr m_clr ⟨h_is_ant_f, hb_f,
      tryLit_arrLensOk_set (a := .lit_mark) (List.length_set.trans hlm1_len) hlen_f,
      witnessSame hw_f, hnod_ar, tryLit_mrkZero_of_eq_arr rfl rfl hmrk_e, hdm_e, hlv_e,
      fun r hr => har_refs_es r (har_e r hr), hgu_e, hlmp_s, hscp_s, hscc_s, hstep1,
      Nat.le_of_lt hstep_lt, hblo, hbhi, hbk,
      tryLitClearInv_set_zero (vs := vs_f0) hb_f hlm_len hbest_lt hcnt_f0,
      tryLit_bvaMatrix_congr rfl rfl rfl rfl rfl hmat_p', tryLit_bvaLayout_congr rfl rfl hlay_p',
      (unsplitClear (ArrSet.set_of_not_mem (a := .lit_mark) (by decide) clr_lm)
        (by rw [h_lm_fs, h_sc_fs]; exact sl hm_clr))⟩
  · have h4sc_sb : 4 * sc.toNat ≤ sb_f.length := hsb_len.symm ▸ Nat.le_trans hblo hbhi
    have h01 : step.toNat < sc.toNat + step.toNat := by
      simpa only [Nat.one_mul] using rLtKsc (k := 1) (by decide) hstep_lt
    have h12 : sc.toNat + step.toNat < 2 * sc.toNat + step.toNat := by
      simpa only [Nat.one_mul] using kscLt (k1 := 1) (k2 := 2) (by decide) hstep_lt
    have h23 := kscLt (k1 := 2) (k2 := 3) (s1 := step.toNat) (s2 := step.toNat) (by decide) hstep_lt
    have h3 := Nat.lt_of_lt_of_le (kscLt4 (k := 3) (by decide) hstep_lt) h4sc_sb
    have h2 := Nat.lt_trans h23 h3; have h1 := Nat.lt_trans h12 h2; have h0 := Nat.lt_trans h01 h1
    refine sSt4Step hsc_le (Nat.le_of_lt hstep_lt) h0 h1 h2 h3 (rot2 (sr hm_ls)) fun m_5 hm_5 =>
      sA <| sA <| sZ <| sZ <| head_wp_mul rfl rfl <| sA <| wp_join_state (α := BitVec 32 ×
        BitVec 64) (fun s => (s.1, s.2, ())) (fun s m'' =>
        (s.1 = 0#32 ∨ (1 ≤ s.1.toNat ∧ s.1.toNat < (step + 1#32).toNat)) ∧ m'' = m_5)
        (fun _ s _ hs => ?_) fun _ hJs_3 => tryLitBestRed_wp hstep1
          (Nat.lt_trans hstep_lt (Nat.lt_of_le_of_lt hsc_le (by decide))) hbk
          fun bk br hbk' => hJs_3 (bk, br) m_5 ⟨hbk', rfl⟩
    rw [hs.2, Blocks.get_here]; refine sJ ?_
    let pk4 := (((sb_f.set step.toNat best_lit).set (sc.toNat + step.toNat) bump_bv).set
      (2 * sc.toNat + step.toNat) new_qn).set (3 * sc.toNat + step.toNat) (bump_bv + max_new)
    obtain ⟨hpk4_l, hp0, hp1_r, hp2_r, hp3_r, hpres4⟩ := sbSet4 h01 h12 h23 h3
    have hstep1_eq : (step + 1#32).toNat = step.toNat + 1 := add32
      (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hstep_lt) (Nat.lt_of_le_of_lt hsc_le (by decide)))
    have hbm_nqn_le : bump_bv.toNat + max_new.toNat + new_qn.toNat ≤ h_s.scratch_cap.toNat :=
      Nat.le_trans (Nat.add_le_add_left hnqn_le _)
        (by rw [Nat.add_assoc, ← Nat.two_mul]; exact hbump2_le)
    have hnext_bump : (bump_bv + max_new + new_qn).toNat = bump_bv.toNat + max_new.toNat +
      new_qn.toNat := (add32 (hpar_eq.symm ▸ Nat.lt_of_le_of_lt hbm_nqn_le hcap_lt32)).trans
      (by rw [hpar_eq])
    have hsc_s : factorStepsCap h_s.scratch_cap.toNat = sc.toNat := hsc_e
    have h_qn_s : (vs_p0.scratch_buf[2 * factorStepsCap h_s.scratch_cap.toNat +
        (step.toNat - 1)]?.getD 0#32).toNat = cur_qn.toNat := h_qn_nat
    have h_ro_s : (vs_p0.scratch_buf[factorStepsCap h_s.scratch_cap.toNat +
        (step.toNat - 1)]?.getD 0#32).toNat = row_off.toNat := h_ro_nat
    let vs_next : ArrVals := { vs_f1 with scratch_buf := pk4 }
    have hsb_next_pres : ∀ idx < bump_bv.toNat, idx ≠ step.toNat →
        idx ≠ factorStepsCap h_s.scratch_cap.toNat + step.toNat →
        idx ≠ 2 * factorStepsCap h_s.scratch_cap.toNat + step.toNat →
        idx ≠ 3 * factorStepsCap h_s.scratch_cap.toNat + step.toNat →
        pk4[idx]? = vs_p0.scratch_buf[idx]? := fun idx hbi n0 n1 n2 n3 => by
      rw [hsc_s] at n1 n2 n3; exact (hpres4 idx n0 n1 n2 n3).trans (hsb_below idx hbi)
    have hp1 : pk4[factorStepsCap h_s.scratch_cap.toNat + step.toNat]? = some (BitVec.ofNat 32
      bump_bv.toNat) := hsc_s.symm ▸ hp1_r.trans (congrArg some (ofN32Eq rfl))
    have hp2 : pk4[2 * factorStepsCap h_s.scratch_cap.toNat + step.toNat]? = some (BitVec.ofNat 32
      new_qn.toNat) := hsc_s.symm ▸ hp2_r.trans (congrArg some (ofN32Eq rfl))
    have hp3 : pk4[3 * factorStepsCap h_s.scratch_cap.toNat + step.toNat]? = some (BitVec.ofNat 32
      (bump_bv.toNat + max_new.toNat)) := hsc_s.symm ▸ hp3_r.trans (congrArg some (ofN32Eq hpar_eq))
    have ⟨hmat_raw, hlay_raw⟩ := tryLit_bvaMatrix_step (F_cur := F_cur) (h := h_s) (vs := vs_p0)
      (step := step.toNat) (bump := bump_bv.toNat) (max_new := max_new.toNat) (new_qn :=
      new_qn.toNat) (best_lit := best_lit) (sb_f := sb_f) (sb' := pk4) hmat_p hlay_p
      (hsc_s.symm ▸ hstep_lt) hbump2_le hnqn_ge2 hnqn_le (h_qn_s.symm ▸ Nat.le_trans hnqn_le
        (hmx.1 ▸ Nat.min_le_right _ _)) hbest_lt hb_s (fun nm hnm' => by
        have h_it := hnm nm hnm'; dsimp only; rw [h_qn_s, h_ro_s]
        simpa only [vs_m, hpar_eq] using h_it) hsb_next_pres (fun idx hlo _ =>
        have hbi := Nat.le_trans hblo hlo
        hpres4 idx (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hstep_lt
            (Nat.le_mul_of_pos_left _ (by decide))) hbi))
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le (sc1Lt4 hstep_lt) hbi))
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le (kscLt4 (k := 2) (by decide) hstep_lt) hbi))
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le (kscLt4 (k := 3) (by decide) hstep_lt) hbi)))
      hp0 hp1 hp2 hp3
    have hcnt_next : TryLitCountedInv h_f vs_next (step.toNat + 1) := tryLitCountedInv_congr_scan
      (h := h_s) (h' := h_f) (vs' := vs_next) rfl rfl (fun _ _ => rfl) rfl (tryLitCountedInv_step
      hb_s hlm_len hbest_lt (fun r hr => have hr_sc := Nat.lt_trans hr hstep_lt; hsb_next_pres r
        (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hr_sc (Nat.le_mul_of_pos_left _ (by decide))) hblo)
        (Nat.ne_of_lt hr) (hsc_s.symm ▸ Nat.ne_of_lt (Nat.one_mul sc.toNat ▸ rLtKsc (k := 1)
          (by decide) hr_sc)) (hsc_s.symm ▸ Nat.ne_of_lt (rLtKsc (k := 2) (by decide) hr_sc))
        (hsc_s.symm ▸ Nat.ne_of_lt (rLtKsc (k := 3) (by decide) hr_sc))) hp0 hcnt_p)
    exact hJs1 (bump_bv + max_new + new_qn) (step + 1#32) new_qn s.1 s.2 h_f vs_next m_5
      (hstep1_eq.symm ▸ Nat.sub_lt_sub_left hstep_lt (Nat.lt_succ_self _))
      (by rw [hstep1_eq, Nat.add_sub_cancel]; change new_qn = pk4[2 * sc.toNat + step.toNat]?.getD _
          rw [← hsc_s, hp2, Option.getD_some]; exact ofN32Eq rfl) (hstep1_eq.symm ▸ hcnt_next)
      ⟨h_is_ant_f, hb_f, tryLit_arrLensOk_set (a := .scratch_buf) (hpk4_l.trans hsb_len) hlen_f,
        witnessSame hw_f, hnod_ar, tryLit_mrkZero_of_eq_arr rfl rfl hmrk_e, hdm_e, hlv_e,
        fun r hr => har_refs_es r (har_e r hr), hgu_e, hlmp_s, hscp_s, hscc_s,
        hstep1_eq.symm ▸ Nat.succ_le_succ (Nat.zero_le _), hstep1_eq.symm ▸ Nat.succ_le_of_lt
          hstep_lt, hnext_bump.symm ▸ Nat.le_trans hblo (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_add_right _ _)), hnext_bump.symm ▸ hbm_nqn_le, hs.1,
        hstep1_eq.symm ▸ tryLitClearInv_of_counted hb_f hcnt_next,
        hstep1_eq.symm ▸ hnext_bump.symm ▸ tryLit_bvaMatrix_congr rfl rfl rfl rfl rfl hmat_raw,
        hstep1_eq.symm ▸ tryLit_bvaLayout_congr rfl rfl hlay_raw,
        (unsplitClear (ArrSet.set_of_not_mem (a := .scratch_buf) (by decide) pk4)
          (by rw [h_lm_fs, h_sc_fs]; exact sl (rot2 hm_5)))⟩

/-! ## 3. Top-Level `vibesat_sbva_try_literal_wp` Proof -/

public theorem vibesat_sbva_try_literal_wp (Γ : Env)
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hScan : Γ.Has "vibesat_sbva_scan_candidates" factorScanCandidatesSpec)
    (hPick : Γ.Has "kissat_factor_pick_candidate" factorPickCandidateSpec)
    (hFilter : Γ.Has "kissat_factor_filter_row" factorFilterRowSpec)
    (hCommit : Γ.Has "kissat_factor_commit" factorCommitSpec) :
    ∀ a m Q X, factorTryLiteralSpec a m Q X → Func.wp Γ vibesat_sbva_try_literal_body a m Q X := by
  rintro ⟨hp, f0, init_cv, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, vs, R, hb, hlen, hw, hnod, hmrk, hlm_zero, hdm, hf0, hm, hQ⟩
  have hfail_ant : ∀ (asz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      let h_a := h.set_ant_sz asz'
      ArrLensOk h_a factorTryLitArrs vs' → FactorWitnessInv F0 F_cur h_a vs' →
      vs'.arena = vs.arena → vs'.glue_used = vs.glue_used → MrkZero h_a vs' → LmZero h_a vs' →
      (Eq (h_a.At hp) ⋆ ArrSet h_a factorTryLitArrs vs' ⋆ R) m' → Q (false, ()) m' :=
    fun asz' vs' m' hlen' hw' har' hgu' hmrk' hlm' hm' =>
      have h_as := tryLit_hdr_after_ant h asz'
      hQ false h.cur_vars h.arena_len h.arena_garbage h.wlen h.wusable h.trail_end h.unassigned
        h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last h.inconsistent h.oom
        h.bva_cnt asz' h.res_sz vs' m' (h_as ▸ factorHdrBounds_set_ant_sz hb asz') (h_as ▸ hlen')
        ⟨F_cur, h_as ▸ hw'⟩ (h_as ▸ (har'.symm ▸ hnod : ArenaVarsNodup _ vs'.arena))
        (h_as ▸ hmrk') (h_as ▸ hlm') (by rw [← h_as]; exact hdm) (Nat.le_refl _) (Nat.le_refl _)
        (fun _ hr => by rw [← h_as]; change _ ∈ arenaClauseRefs vs'.arena _; rwa [har'])
        (Nat.le_refl _) (by rw [hgu']) (fun hb_f => Bool.noConfusion hb_f) (h_as ▸ hm')
  have hfail := hfail_ant h.ant_sz vs m hlen hw rfl rfl hmrk hlm_zero hm
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have har_len : vs.arena.length = h.arena_cap.toNat := hlen .arena (by decide)
  have hstk_len : vs.watch_stk.length = h.wcap.toNat := hlen .watch_stk (by decide)
  have hsb_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hlm_len : vs.lit_mark.length = 2 * h.max_vars.toNat := hlen .lit_mark (by decide)
  have hcv_lt32 : h.cur_vars.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hb.cur_vars_le (Nat.lt_trans
    hb.max_vars_lt (by decide)); have hcap_lt32 : h.scratch_cap.toNat < 2 ^ 32 := Nat.lt_trans
    hb.scratch_cap_lt (by decide); have hlv := hw.cur_level_zero
  show wp Γ Q X (@vibesat_sbva_try_literal_body Val Cont (hp, f0, init_cv, ())) m
  dsimp only [vibesat_sbva_try_literal_body]
  refine sLdHdr (by decide) h.slice_scratch_cap (sr hm) <| head_wp_call rfl <|
    hCap (h.scratch_cap, ()) m _ X ?_
  unfold factorStepsCapSpec; dsimp only
  generalize hsc_bv : BitVec.ofNat 32 (factorStepsCap h.scratch_cap.toNat) = sc
  refine sHdrCheck (sr hm) hfail fun hsc_ne => ?_
  have hsc_def : sc.toNat = factorStepsCap h.scratch_cap.toNat :=
    hsc_bv ▸ ofN32 (Nat.lt_of_le_of_lt (factorStepsCap_le_4096 _) (by decide))
  have hsc_pos : 1 ≤ sc.toNat := Nat.pos_of_ne_zero fun hz => hsc_ne (BitVec.eq_of_toNat_eq hz)
  have hsc_le : sc.toNat ≤ 4096 := hsc_def.symm ▸ factorStepsCap_le_4096 _
  have h4sc_le := hsc_def.symm ▸ factorStepsCap_mul4_le (hsc_def ▸ hsc_pos)
  have ⟨hhdr_sc, hrm_sc⟩ := row0MaxProps hsc_le h4sc_le hcap_lt32; have hm_r0 := splitR0 hm
  refine sLdHdr (by decide) h.slice_values (sr hm) <| sLdHdr (by decide) h.slice_watch_vec (sr hm)
    <| sLdHdr (by decide) h.slice_watch_stk (sr hm) <| sLdHdr (by decide) h.slice_arena (sr hm) <|
    sLdHdr (by decide) h.slice_lit_mark (sr hm) <| sLdHdr (by decide) h.slice_scratch_buf (sr hm) <|
    sLd8 rfl (hval_len.symm ▸ lt2mv hf0 hb.cur_vars_le) (sr (sr (sr hm_r0))) <|
    sI8Cmp0 (head_wp_ret rfl hfail) <| wp_join_state1 (fun x : BitVec 64 => x)
      (fun initLits m'' => initLits.toNat ≤ 2 * h.cur_vars.toNat ∧ m'' = m) ?_
      (fun _ hJs => sLdHdr (by decide) h.slice_cur_vars (sr hm) <| jUle
        (fun hle => head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
          sJ <| hJs _ m ⟨shl1_64 (Nat.lt_of_le_of_lt hle hcv_lt32) ▸ Nat.mul_le_mul_left 2 hle,
            rfl⟩)
        (fun _ => sLdHdr (by decide) h.slice_cur_vars (sr hm) <| head_wp_sext rfl (by decide) <|
          head_wp_shl_imm (c := 1) rfl (by decide) <| sJ <|
            hJs _ m ⟨by dsimp only [Arg.val]; rw [shl1_64 hcv_lt32]; exact Nat.le_refl _, rfl⟩))
  rintro _ initLits _ ⟨_, hmeq⟩; rw [hmeq, Blocks.get_here]
  have hf0_lt32 : (f0.setWidth 64).toNat < 2 ^ 32 := z64 f0 ▸ f0.isLt
  have hshl_e : (f0.setWidth 64 <<< (1 : Nat)).toNat = 2 * f0.toNat :=
    (shl1_64 hf0_lt32).trans (congrArg (2 * ·) (z64 f0))
  have hshl_o : (f0.setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * f0.toNat + 1 :=
    (shl1Add1 hf0_lt32).trans (congrArg (2 * · + 1) (z64 f0))
  have hwv_o : 2 * f0.toNat + 1 < vs.watch_vec.length := hwv_len.symm ▸ f0OddLt hf0 hb.cur_vars_le
  have hwv_e := Nat.lt_of_succ_lt hwv_o
  have ⟨hwl_bnd, hws_f0⟩ := tryLit_watch_bounds_of_inv hw.watches hf0
    (List.getElem?_eq_getElem hwv_e) (List.getElem?_eq_getElem hwv_o)
  refine head_wp_shl_imm (c := 2) rfl (by decide) <| sRow0Max <|
    jUlt (fun _ => head_wp_ret rfl hfail) fun _ => sWvecLd0 hshl_e hwv_e (focusR0Wv hm_r0) <|
    sWvecLd1 hshl_o hwv_o (focusR0Wv hm_r0) ?_
  let hdr_sz := sc <<< (2 : Nat); let off0 := (vs.watch_vec[2 * f0.toNat]'hwv_e).setWidth 64
  let row0_max := ((h.scratch_cap - hdr_sz.setWidth 64) / 3#64).setWidth 32
  let sz0 := (vs.watch_vec[2 * f0.toNat + 1]'hwv_o).setWidth 64
  have hoff_sz : off0.toNat + sz0.toNat ≤ vs.watch_stk.length := by
    dsimp only [off0, sz0]; rw [z64, z64, hstk_len]; exact Nat.le_trans hwl_bnd hb.wlen_le
  let R0Frame := Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
    ArrSet h tryLitRow0Rest vs ⋆ R
  refine wp_while_state (α := BitVec 64 × BitVec 32 × BitVec 64 × List (BitVec 32))
    (fun s => (s.1, s.2.1, s.2.2.1, ())) (fun s => sz0.toNat - s.1.toNat)
    (fun s m' => s.1.toNat ≤ sz0.toNat ∧ s.2.1.toNat ≤ row0_max.toNat ∧
      s.2.2.2.length = vs.scratch_buf.length ∧
      FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk f0.toNat
        (off0.toNat + s.1.toNat) (sz0.toNat - s.1.toNat) ∧
      TryLitRow0Inv F_cur h (vs.set .scratch_buf s.2.2.2) f0.toNat sc.toNat s.2.1.toNat ∧
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.scratch_buf s.2.2.2 ⋆ R0Frame) m')
    (fun _ hJ => sJ <| hJ (0#64, 0#32, 0#64, vs.scratch_buf) m ⟨Nat.zero_le _, Nat.zero_le _, rfl,
      by dsimp only [off0, sz0]; rw [z64, z64, BitVec.toNat_zero, Nat.add_zero, Nat.sub_zero]
         exact hws_f0, tryLitRow0Inv_zero, hm_r0⟩) ?_
  rintro _ ⟨wi, r0n, fticks, sb⟩ m_r0 ⟨hwi_le, hr0n_le, hsb_r0_len, hws_wi, hinv_r0, hm_r0_out⟩ hrec
  rw [Blocks.get_here]; dsimp only
  refine wp_join0 (fun m'' => m'' = m_r0) ?_ fun _ hJ1 => jUlt (fun hwi_lt => jUlt
    (fun hr0n_lt => ?_) (fun _ => sJ (hJ1 m_r0 rfl))) (fun _ => sJ (hJ1 m_r0 rfl))
  · intro _ _ hmeq; rw [hmeq, Blocks.get_here]
    let vs_r0 := vs.set .scratch_buf sb; have hm_r0_tl := unsplitR0Sb hm_r0_out
    have hr0_sb_len : vs_r0.scratch_buf.length = h.scratch_cap.toNat := hsb_r0_len.trans hsb_len
    have hlen_r0 : ArrLensOk h factorTryLitArrs vs_r0 := tryLit_arrLensOk_set hr0_sb_len hlen
    have hw_r0 : FactorWitnessInv F0 F_cur h vs_r0 := witnessSame hw
    have hmrk_r0 := tryLit_mrkZero_of_eq_arr (vs' := vs_r0) rfl rfl hmrk
    have hlm_r0 := tryLit_lmZero_of_eq_arr (vs' := vs_r0) rfl rfl hlm_zero
    have hrm_le' := Nat.le_trans (Nat.add_le_add_left hr0n_le _) hrm_sc
    refine wp_join_state1 (fun x : BitVec 64 => x) (fun _ m'' => m'' = m_r0) ?_
      (fun _ hJs' => sLdHdr (by decide) h.slice_ant_sz (sr hm_r0_tl) <| jUgt
        (fun _ => sLdHdr (by decide) h.slice_ant_sz (sr hm_r0_tl) <| head_wp_sub rfl rfl <|
          sJ (hJs' _ m_r0 rfl)) (fun _ => sJ (hJs' 0#64 m_r0 rfl)))
    rintro _ asz' _ hmeq2; rw [hmeq2, Blocks.get_here]
    let h_0 := h.set_ant_sz asz'; have hb_0 := factorHdrBounds_set_ant_sz hb asz'
    have hlen_0 := tryLit_arrLensOk_congr_hdr (FullHdr.CfgEq.refl h) hlen_r0
    have hw_0 : FactorWitnessInv F0 F_cur h_0 vs_r0 := witnessSame hw_r0
    refine sStHdr (by decide) h.slice_ant_sz (h.set_ant_sz_toBytes asz') (sr hm_r0_tl)
      fun m_ant hm_ant => ?_
    have hm_ant_tl : (Eq (h_0.At hp) ⋆ ArrSet h_0 factorTryLitArrs vs_r0 ⋆ R) m_ant :=
      sl (tryLit_arrSet_congr_set_ant asz' factorTryLitArrs vs_r0 ▸ hm_ant)
    refine jUlt (fun _ => head_wp_ret rfl <| hfail_ant asz' vs_r0 m_ant hlen_0 hw_0 rfl rfl hmrk_r0
      hlm_r0 hm_ant_tl) fun h_r0n_ge2 => ?_
    have h4sc_sb : 4 * sc.toNat ≤ sb.length := hr0_sb_len.symm ▸ h4sc_le
    have h01 : 0 < sc.toNat := hsc_pos
    have h12 : sc.toNat < 2 * sc.toNat := by
      simpa only [Nat.one_mul, Nat.add_zero] using kscLt (k1 := 1) (k2 := 2) (s1 := 0) (s2 := 0)
        (by decide) hsc_pos
    have h23 : 2 * sc.toNat < 3 * sc.toNat := by
      simpa only [Nat.add_zero] using kscLt (k1 := 2) (k2 := 3) (s1 := 0) (s2 := 0)
        (by decide) hsc_pos
    have h3 := Nat.lt_of_lt_of_le (ksc0Lt4 (k := 3) (by decide) hsc_pos) h4sc_sb
    have h2 := Nat.lt_trans h23 h3; have h1 := Nat.lt_trans h12 h2; have h0 := Nat.lt_trans h01 h1
    refine sLdHdr (by decide) h_0.slice_elim_bound (sr hm_ant_tl) <|
      sSt4Init hsc_le h0 h1 h2 h3 (rot2 (sr (splitClear hm_ant_tl))) fun _ hm4 => sA <|
      sSt8 rfl (hlm_len.symm ▸ lt2mv hf0 hb.cur_vars_le) (rot2 hm4) fun m_0 hm_0_raw => ?_
    let pk4 := (((sb.set 0 f0).set sc.toNat hdr_sz).set (2 * sc.toNat) r0n).set (3 * sc.toNat)
      hdr_sz; let pk_lm := vs_r0.lit_mark.set f0.toNat 1#8
    let vs_0 : ArrVals := { vs_r0 with scratch_buf := pk4, lit_mark := pk_lm }
    have hvs_0 : vs_0 = (vs_r0.set .scratch_buf pk4).set .lit_mark pk_lm := rfl
    obtain ⟨hpk4_l, hs0, hs1_r, hs2_r, _, hpres0⟩ := sbSet4 h01 h12 h23 h3
    have hm_0 : (Eq (h_0.At hp) ⋆ ArrSet h_0 factorTryLitArrs vs_0 ⋆ R) m_0 := hvs_0.symm ▸
      unsplitClear ((ArrSet.set_of_not_mem (a := .lit_mark) (by decide) pk_lm).trans
        (ArrSet.set_of_not_mem (a := .scratch_buf) (by decide) pk4)) (sl hm_0_raw)
    have hlen_0' : ArrLensOk h_0 factorTryLitArrs vs_0 := hvs_0.symm ▸
      tryLit_arrLensOk_set (List.length_set.trans hlm_len)
        (tryLit_arrLensOk_set (hpk4_l.trans hr0_sb_len) hlen_0)
    have hs1 := hs1_r.trans (congrArg some (ofN32Eq hhdr_sc))
    have hs2 := hs2_r.trans (congrArg some (ofN32Eq (n := r0n.toNat) rfl))
    have ⟨hmat_0_raw, hlay_0_raw⟩ := tryLit_row0_init_matrix hb hsc_pos hsc_def hrm_le' h_r0n_ge2
      hf0 hinv_r0 hs0 hs1 hs2 fun m' _ => hpres0 (4 * sc.toNat + m')
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) hsc_pos) (Nat.le_add_right _ _)))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (sc0Lt4 hsc_pos) (Nat.le_add_right _ _)))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (ksc0Lt4 (k := 2) (by decide) hsc_pos)
          (Nat.le_add_right _ _)))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (ksc0Lt4 (k := 3) (by decide) hsc_pos)
          (Nat.le_add_right _ _)))
    have hcnt_0 : TryLitCountedInv h_0 vs_0 1 := tryLitCountedInv_congr_scan (h := h) (h' := h_0)
      rfl rfl (fun _ _ => rfl) rfl (tryLitCountedInv_init hlm_r0 hb hlm_len hf0 hs0)
    have hbump0_eq : (hdr_sz + r0n).toNat = 4 * sc.toNat + r0n.toNat :=
      (add32 (hhdr_sc.symm ▸ Nat.lt_of_le_of_lt hrm_le' hcap_lt32)).trans (by rw [hhdr_sc])
    let proj : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 64 × FullHdr × ArrVals →
        Tup Val [i32, i32, i32, i32, i64] :=
      fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ())
    rw [show h.lit_mark = h_0.lit_mark from rfl, show h.scratch_buf = h_0.scratch_buf from rfl,
      show h.scratch_cap = h_0.scratch_cap from rfl]
    refine wp_join_state proj (fun s m' => TryLitExitInv F0 F_cur h h_0 vs hp sc R s.1 s.2.1
      s.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 m') ?_ fun Js hJs =>
      wp_while_state proj (fun s => sc.toNat - s.2.1.toNat) (fun s m' =>
          s.2.2.1 = s.2.2.2.2.2.2.scratch_buf[2 * sc.toNat + (s.2.1.toNat - 1)]?.getD 0#32 ∧
          TryLitCountedInv s.2.2.2.2.2.1 s.2.2.2.2.2.2 s.2.1.toNat ∧
          TryLitExitInv F0 F_cur h h_0 vs hp sc R s.1 s.2.1 s.2.2.2.1
            s.2.2.2.2.2.1 s.2.2.2.2.2.2 m')
        (fun _ hJs1 => sJ <| hJs1 (hdr_sz + r0n, 1#32, r0n, 0#32, 0#64, h_0, vs_0) m_0
          ⟨by rw [show (1#32 : BitVec 32).toNat - 1 = 0 from rfl, Nat.add_zero]
              change r0n = pk4[2 * sc.toNat]?.getD 0#32
              rw [hs2, Option.getD_some]; exact ofN32Eq rfl,
            hcnt_0, ⟨rfl, hb_0, hlen_0', witnessSame hw_0, hnod,
              tryLit_mrkZero_of_eq_arr rfl rfl hmrk_r0, hdm, hlv, fun _ hr => hr, rfl, rfl, rfl,
              rfl, show 1 ≤ (1#32 : BitVec 32).toNat by decide, hsc_pos,
              hbump0_eq.symm ▸ Nat.le_add_right _ _, hbump0_eq.symm ▸ hrm_le', Or.inl rfl,
              tryLitClearInv_of_counted hb_0 hcnt_0,
              hbump0_eq.symm ▸ tryLit_bvaMatrix_congr rfl rfl rfl rfl rfl hmat_0_raw,
              tryLit_bvaLayout_congr rfl rfl hlay_0_raw, hm_0⟩⟩) ?_
    · rintro _ ⟨_, step, _, best_k, _, h_e, vs_e⟩ m' hInv; dsimp only at hInv
      rcases hInv with ⟨h_ant, hb_e, hlen_e, hw_e, hnod_e, hmrk_e, hdm_e, hlv_e, har_e, hgu_e,
        hlmp, hscp, hscc, _, hstep_sc, _, _, hbk, hcl, hmat, hlay, hm'⟩
      rw [Blocks.get_here, ← hlmp, ← hscp]
      refine tryLitClearCommit_wp hCommit h_ant hb_e hlen_e hw_e hnod_e hmrk_e hdm_e hlv_e
        (fun r hr => (show h_e.arena_len = h.arena_len from by rw [h_ant]; rfl) ▸ har_e r hr)
        hgu_e (by rw [hscc]; exact hsc_def) hstep_sc (hscc.symm ▸ h4sc_le) hcl hbk hmat hlay hm'
        fun ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz'' rsz'
          vs' m'' h1 h2 h3 h4 h5 h6 h7 _ h9 h10 h11 h12 hgu' hok hm'' =>
        hQ ok cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz'' rsz'
          vs' m'' h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h12 hgu'
          (fun hok' => ⟨(hok hok').1.symm ▸ Nat.lt_succ_self _, best_k.toNat, (hok hok').2⟩) hm''
    · rintro _ ⟨bump_bv, step, cur_qn, best_k, best_red, h_e, vs_e⟩ m' ⟨hcur_qn, hcnt_e, hInv⟩ hrec
      dsimp only at hcur_qn hcnt_e hInv
      have hExit := hJs (bump_bv, step, cur_qn, best_k, best_red, h_e, vs_e) m' hInv
      rcases hInv with ⟨h_ant, hb_e, hlen_e, hw_e, hnod_e, hmrk_e, hdm_e, hlv_e, har_e, hgu_e,
        hlmp, hscp, hscc, hstep1, hstep_sc, hblo, hbhi, hbk, hcl, hmat, hlay, hm_e⟩
      have hInv : TryLitExitInv F0 F_cur h h_0 vs hp sc R bump_bv step best_k h_e vs_e m' :=
        ⟨h_ant, hb_e, hlen_e, hw_e, hnod_e, hmrk_e, hdm_e, hlv_e, har_e, hgu_e,
          hlmp, hscp, hscc, hstep1, hstep_sc, hblo, hbhi, hbk, hcl, hmat, hlay, hm_e⟩
      rw [Blocks.get_here]; dsimp only [proj]
      refine jUlt (fun hstep_lt => jUge (fun _ =>
        sLdHdr (by decide) h_e.slice_ant_sz (sr hm_e) <|
        jUgt (fun _ => ?_) (fun _ => sJ hExit)) (fun _ => sJ hExit)) (fun _ => sJ hExit)
      have h_sb_lt : sc.toNat + (step.toNat - 1) < vs_e.scratch_buf.length :=
        (hlen_e .scratch_buf (by decide)).symm ▸ Nat.lt_of_lt_of_le (sc1Lt4 (Nat.lt_trans
          (Nat.sub_lt hstep1 Nat.zero_lt_one) hstep_lt)) (Nat.le_trans hblo hbhi)
      rw [← hscp]
      refine sA <| head_wp_sub rfl rfl <|
        sLd32 (scAddSub1 hsc_le hstep1 hstep_sc) h_sb_lt (rot2 (sr (splitClear hm_e))) ?_
      dsimp only [Arg.val]
      rw [hscp, show vs_e.scratch_buf[sc.toNat + (step.toNat - 1)]'h_sb_lt =
        vs_e.scratch_buf[sc.toNat + (step.toNat - 1)]?.getD 0#32 by
        rw [List.getElem?_eq_getElem h_sb_lt, Option.getD_some]]
      exact sbvaStepBody_wp hScan hPick hFilter rfl hsc_def hsc_pos hsc_le hf0 hstep_lt hcur_qn rfl
        hcnt_e hInv (fun b s cq bk br hx vx mx hxI => hJs (b, s, cq, bk, br, hx, vx) mx hxI)
        (fun b s cq bk br hx vx mx hm' hcq hcx hxI =>
          hrec (b, s, cq, bk, br, hx, vx) mx hm' ⟨hcq, hcx, hxI⟩)
  · have hstk_idx := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hwi_lt _) hoff_sz
    have hoff_wi := add64 (Nat.lt_trans hstk_idx (hstk_len.symm ▸ Nat.lt_trans hb.wcap_lt
      (by decide)))
    have hwi1 : (wi + 1#64).toNat = wi.toNat + 1 :=
      add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hwi_lt) sz0.isLt)
    have hr0n1 : (r0n + 1#32).toNat = r0n.toNat + 1 :=
      add32 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hr0n_lt) row0_max.isLt)
    have hsb_idx : (hdr_sz + r0n).toNat = 4 * sc.toNat + r0n.toNat :=
      (add32 (hhdr_sc.symm ▸ Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr0n_lt _)
        hrm_sc) hcap_lt32)).trans (by rw [hhdr_sc])
    have hsb_lt : 4 * sc.toNat + r0n.toNat < sb.length :=
      (hsb_r0_len.trans hsb_len).symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr0n_lt _) hrm_sc
    let w0 := vs.watch_stk[off0.toNat + wi.toNat]'hstk_idx
    have hw0_get : vs.watch_stk[off0.toNat + wi.toNat]? = some w0 :=
      List.getElem?_eq_getElem hstk_idx
    have hws_next : FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
        vs.watch_stk f0.toNat (off0.toNat + (wi + 1#64).toNat) (sz0.toNat - (wi + 1#64).toNat) := by
      rw [hwi1, ← Nat.add_assoc, ← Nat.sub_sub]
      exact if hb0 : w0 &&& 2147483648#32 = 0#32
        then (tryLit_rowEntry_occ hws_wi (Nat.sub_pos_of_lt hwi_lt) hw0_get hb0).2.2
        else (tryLit_rowEntry_bin hws_wi (Nat.sub_pos_of_lt hwi_lt) hw0_get hb0).2.2
    let RPost : BitVec 32 × List (BitVec 32) → Mem 64 → Prop := fun s m'' =>
      s.1.toNat ≤ row0_max.toNat ∧ s.2.length = vs.scratch_buf.length ∧
      TryLitRow0Inv F_cur h (vs.set .scratch_buf s.2) f0.toNat sc.toNat s.1.toNat ∧
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆
        array (t := i32) h.scratch_buf s.2 ⋆ R0Frame) m''
    have hnoop : RPost (r0n, sb) m_r0 := ⟨hr0n_le, hsb_r0_len, hinv_r0, hm_r0_out⟩
    have pushR0 : ∀ (J : Cont [i32]), (∀ s m'', RPost s m'' → J (s.1, ()) m'') →
        (∃ res, (∀ x ∈ res, x < 2 * h.cur_vars.toNat) ∧ (res.map (· / 2)).Nodup ∧
          FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena f0.toNat w0 res ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause (f0.toNat :: res))) →
        wp Γ Q X (.let_ (Op.mk (.add i32) (.var hdr_sz, .var r0n, ())) fun p =>
          .let_ (Op.mk (.zext 32 64) (.var p.1, ())) fun q1 => .let_ (Op.mk (.mul i64) (.var q1.1,
          .imm 4#64, ())) fun q2 => .let_ (Op.mk (.add i64) (.var h.scratch_buf, .var q2.1, ()))
          fun q3 => .store (t := i32) (.var w0) (.var q3.1) (.let_ (Op.mk (.add i32) (.var r0n,
          .imm 1#32, ())) fun q4 => .jump J (.var q4.1, ()))) m_r0 := fun _ hJ hok =>
      sA <| sSt32 hsb_idx hsb_lt (rot4 (sr (sr (sr hm_r0_out)))) fun m'' hm'' => sA <| sJ <|
        hJ (r0n + 1#32, sb.set (4 * sc.toNat + r0n.toNat) w0) m''
          ⟨hr0n1.symm ▸ Nat.succ_le_of_lt hr0n_lt, List.length_set.trans hsb_r0_len,
            hr0n1.symm ▸ tryLitRow0Inv_push (vs := vs.set .scratch_buf sb) (hsb_r0_len.trans
              hsb_len) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr0n_lt _) hrm_sc) hinv_r0 hok,
            sl (sl (sl (unrot4 hm'')))⟩
    refine sA <| sLd32_64 hoff_wi hstk_idx (rot3 (sr (sr (sr hm_r0_out)))) <| sA <| sA <|
      wp_join_state1 (α := BitVec 32 × List (BitVec 32)) Prod.fst RPost (fun _ s m'' hp => by
          rw [Blocks.get_here]
          exact sJ <| hrec (wi + 1#64, s.1, fticks + 1#64, s.2) m''
            (hwi1.symm ▸ Nat.sub_lt_sub_left hwi_lt (Nat.lt_succ_self _))
            ⟨hwi1.symm ▸ Nat.succ_le_of_lt hwi_lt, hp.1, hp.2.1, hws_next, hp.2.2.1, hp.2.2.2⟩)
        fun _ hJ2 => head_wp_and rfl rfl <| jNe (fun hbin => pushR0 _ hJ2
          (tryLit_rowEntry_bin hws_wi (Nat.sub_pos_of_lt hwi_lt) hw0_get hbin).2.1) fun hocc => ?_
    have hocc_ok := tryLit_rowEntry_occ hws_wi (Nat.sub_pos_of_lt hwi_lt) hw0_get hocc
    have href_wf := hw.arena.refs_wf w0.toNat hocc_ok.2.1
    have hcr_al := Nat.le_trans href_wf.2.2.1 href_wf.2.2.2.1
    have hcr2_lt : w0.toNat + 2 < vs.arena.length := har_len.symm ▸ Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_add_right _ _) hcr_al))
      hb.arena_len_le
    have hw0_al := Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hcr2_lt
    have hcsz_eq : arenaClauseSize vs.arena w0.toNat = (vs.arena[w0.toNat + 2]'hcr2_lt).toNat := by
      unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some]
    refine sZ <| sA <| sLd32_64 (add32C 2) hcr2_lt (rot2 (sr (sr (sr hm_r0_out)))) <|
      sLd32 rfl hw0_al (rot2 (sr (sr (sr hm_r0_out)))) <|
      wp_join_state1 (α := BitVec 32 × List (BitVec 32)) Prod.fst RPost
        (fun _ s m'' hp => by rw [Blocks.get_here]; exact sJ (hJ2 s m'' hp))
        fun _ hJ3 => let j3 := hJ3 (r0n, sb) m_r0 hnoop; head_wp_or rfl rfl <| head_wp_and rfl rfl
          <| jEq (fun hfl_eq => jUge (fun hcsz_ge3 => jUle (fun hcsz_le5 => ?_) fun _ => sJ j3)
          fun _ => sJ j3) fun _ => sJ j3
    have hcr_bnd : w0.toNat + 3 + (vs.arena[w0.toNat + 2]'hcr2_lt).toNat ≤ vs.arena.length :=
      har_len.symm ▸ Nat.le_trans (hcsz_eq ▸ hcr_al) hb.arena_len_le
    refine sbvaLargeScan_wp (ar := vs.arena) hcr_bnd
      (largeLitsLt hb.cur_vars_le hval_len hw.arena hocc_ok.2.1 hw0_al hcr_bnd rfl hfl_eq hcsz_eq)
      (sr (sr (sr hm_r0_out))) fun _ has_f0 sat hscan_post =>
      wp_join_state1 (α := BitVec 32 × List (BitVec 32)) Prod.fst RPost
        (fun _ s m'' hp => by rw [Blocks.get_here]; exact sJ (hJ3 s m'' hp))
        fun _ hJ4 => let j4 := hJ4 (r0n, sb) m_r0 hnoop; head_wp_jnz rfl (fun _ => sJ j4)
          fun hsat_f => head_wp_jnz rfl (fun hhf_t => ?_) fun _ => sJ j4
    have ⟨k, hk, hk_eq⟩ := hscan_post hsat_f hhf_t; dsimp only [Arg.val] at hk_eq
    exact pushR0 _ hJ4 <| tryLit_large_entry_ok (cfl := vs.arena[w0.toNat]'hw0_al)
      (csz := vs.arena[w0.toNat + 2]'hcr2_lt) hw.arena hnod (har_len.symm ▸ hb.arena_len_le)
      hocc_ok.2.1 hocc (by rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some])
      (by rw [List.getElem?_eq_getElem hw0_al, Option.getD_some]) hfl_eq hcsz_ge3 hcsz_le5
      ⟨k, hk, by rw [hk_eq, Option.getD_some]⟩

end LeanQbe.T.Examples.Vibesat.Sbva.ProofsTryLit
