/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Witness
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_enter_dense_mode_opts`
(`Proofs.Dense.kissat_enter_dense_mode_opts`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat`, `BitVec`, Separation & `O(1)` Head-Step Kit -/

private def EdScanRest : List ArrayFieldTag :=
  [.flags, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk, .phases, .q_prev,
   .q_next, .q_stamp, .heap, .pos, .score, .frame_trail, .phases_target, .phases_best, .wsort,
   .last_learned, .delayed, .scratch_buf, .lit_mark, .glue_used]

private def EdArenaRest : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk, .phases,
   .q_prev, .q_next, .q_stamp, .heap, .pos, .score, .frame_trail, .phases_target, .phases_best,
   .wsort, .last_learned, .delayed, .scratch_buf, .lit_mark, .glue_used]

private theorem ed_lt_half_of_dimacs {n : Nat} (h : n < 2 * dimacsBound) : n < 0x80000000 :=
  Nat.lt_trans h (by decide)

private theorem ed_bv32_add1 {x y : BitVec 32} (h : x.toNat < y.toNat) :
    (x + 1#32).toNat = x.toNat + 1 :=
  Common.bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)

private theorem ed_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)

private theorem ed_ne_of_not_mem {a b : ArrayFieldTag} {as : List ArrayFieldTag}
    (hn : a ∉ as) (hb : b ∈ as) : a ≠ b := fun he => hn (he ▸ hb)

private theorem ed_mul4 (idx : BitVec 64) : idx * 4#64 = BitVec.ofNat 64 (4 * idx.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm])

private theorem ed_addr4 {base x : BitVec 64} {n : Nat} (hx : x.toNat = n) :
    base + x * 4#64 = base + BitVec.ofNat 64 (4 * n) :=
  congrArg (base + ·) (hx ▸ ed_mul4 x)

private theorem ed_addr_add3_u32 (base p : BitVec 64) (idx : BitVec 32) :
    base + (p + 3#64 + idx.setWidth 64) * 4#64 =
      base + BitVec.ofNat 64 (4 * (p.toNat + 3 + idx.toNat)) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, Common.bv32_setWidth64_toNat,
      show (3#64 : BitVec 64).toNat = 3 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mod_add_mod, Nat.mul_comm, Nat.mul_mod_mod])

private theorem ed_addr8_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [Common.bv32_setWidth64_toNat, show i8.bytes = 1 from rfl, Nat.one_mul,
      bv64_ofNat_toNat (Nat.lt_trans idx.isLt (by decide))])

private theorem ed_addr8_shl1_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + (idx.setWidth 64 <<< (1 : Nat)) = base + BitVec.ofNat 64 (i8.bytes * (2 * idx.toNat)) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    have h63 : (idx.setWidth 64).toNat < 2 ^ 63 :=
      Common.bv32_setWidth64_toNat idx ▸ Nat.lt_trans idx.isLt (by decide)
    rw [Common.bv64_shl1_lt63_toNat h63, Common.bv32_setWidth64_toNat, show i8.bytes = 1 from rfl,
      Nat.one_mul, bv64_ofNat_toNat (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left idx.isLt (by decide))
        (by decide))])

section SepKit
variable {A A' B C D E P Q Q' R : Mem 64 → Prop} {m : Mem 64}

private theorem sep_f1 (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h
private theorem sep_u1 (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := (sep_assoc A B C).symm ▸ h
private theorem sep_rot2 (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h

private theorem ed_emp_intro (hp : BitVec 64) (h : FullHdr) (hm : (P ⋆ R) m) :
    (P ⋆ denseEmpFrame hp h ⋆ R) m := by rw [denseEmpFrame, sep_emp]; exact hm

private theorem ed_emp_elim (hp : BitVec 64) (h : FullHdr) (hm : (P ⋆ denseEmpFrame hp h ⋆ R) m) :
    (P ⋆ R) m := by rw [denseEmpFrame, sep_emp] at hm; exact hm

private theorem ed_load_l {t : Ty} {a : BitVec 64} {v : Val t} (h : (P ⋆ Q) m)
    (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v := by
  obtain ⟨_, hp, hm⟩ := sep_extract_eq2 h; exact loadVal_frame hm (hl hp)

private theorem ed_store_l {t : Ty} {a : BitVec 64} {v : Val t} (h : (P ⋆ Q) m)
    (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ A' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A' ⋆ Q) (storeMem m t a v) := by
  obtain ⟨_, hp, hm⟩ := sep_extract_eq2 h; have h1 := hs hp
  exact ⟨storeOk_frame hm h1.1, sep_eq_subst h1.2 (storeMem_frame hm h1.1 v)⟩

private theorem ed_load_r {t : Ty} {a : BitVec 64} {v : Val t} (h : (P ⋆ Q) m)
    (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  ed_load_l (sep_comm P Q ▸ h) hl

private theorem ed_store_r {t : Ty} {a : BitVec 64} {v : Val t} (h : (P ⋆ Q) m)
    (hs : ∀ {m1}, Q m1 → storeOk m1 t a ∧ Q' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ Q') (storeMem m t a v) :=
  have h1 := ed_store_l (sep_comm P Q ▸ h) hs
  ⟨h1.1, sep_comm Q' P ▸ h1.2⟩

private theorem ed_load_arr {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : array (t := t) a xs m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi ((sep_emp (array (t := t) a xs)).symm ▸ h)

private theorem ed_store_arr {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : array (t := t) a xs m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    array (t := t) a (xs.set i v) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  have h1 := store_array v hb hi ((sep_emp (array (t := t) a xs)).symm ▸ h)
  ⟨h1.1, sep_emp (array (t := t) a (xs.set i v)) ▸ h1.2⟩

private theorem ed_carve_ar_step (h : (A ⋆ (E ⋆ ((B ⋆ C) ⋆ R))) m) :
    (A ⋆ B ⋆ (E ⋆ C ⋆ R)) m :=
  sep_u1 <| sep_mono_r (fun _ x => sep_mono_r (fun _ => sep_u1)
    (sep_rot2 (sep_mono_r (fun _ => sep_f1) x))) h

private theorem ed_scan_arrays_step (h : (A ⋆ (E ⋆ ((B ⋆ C ⋆ D) ⋆ R))) m) :
    (B ⋆ C ⋆ (A ⋆ (E ⋆ (D ⋆ R)))) m :=
  sep_rot2 (sep_mono_r (fun _ x => sep_rot2 (sep_mono_r (fun _ => sep_f1) x)) h)

end SepKit

private theorem ed_hdr_loadVal {hp : BitVec 64} {h : FullHdr} {off : Nat} {val : BitVec 64}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hh : Eq (h.At hp) m1) :
    loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : bytes hp h.toBytes m1 := hh; rw [hsp] at hm1
  exact loadVal_cell64 hm1

private theorem ed_hdr_store {hp : BitVec 64} {h h' : FullHdr} {off : Nat} {v0 v : BitVec 64}
    {m1 : Mem 64} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hset : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hh : Eq (h.At hp) m1) :
    storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
    Eq (h'.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  have hsr := bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; rw [hset] at hsr
  have hm1 : bytes hp h.toBytes m1 := hh; rw [hsp] at hm1
  obtain ⟨hok, hm2⟩ := store_cell64 v hm1
  have hm3 : bytes hp h'.toBytes (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := hsr.symm ▸ hm2
  exact ⟨hok, hm3⟩

/-- Right-associated full-heap spatial predicate (`Eq (h.At hp)` exposed on the left). -/
private def EdMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ (array64 (hp - 2304#64) ext ⋆ (ArrSet h enterDenseArrs vs ⋆ R))) m

/-- Focused spatial layout for the `sat = true` mark-elim + mark-garbage phase. -/
private def EdMarkMem (hp : BitVec 64) (hL hC : FullHdr) (ext3 : List (BitVec 64))
    (vals : List (BitVec 8)) (ar fl : List (BitVec 32)) (vsL : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hC.At hp) ⋆ (array (t := i8) hL.values vals ⋆ (array (t := i32) hL.arena ar ⋆
    (array (t := i32) hL.flags fl ⋆
      (array64 (hp - 2304#64) ext3 ⋆ (ArrSet hL EdScanRest.tail vsL ⋆ R)))))

private theorem edMem_of_spec {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ R) m) :
    EdMem hp h ext vs R m := sep_f1 (sep_f1 hm)

private theorem edMem_to_spec {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (hm : EdMem hp h ext vs R m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ R) m :=
  sep_u1 (sep_u1 hm)

private theorem edMem_to_emp_frame {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (hm : EdMem hp h ext vs R m) :
    (Eq (h.At hp) ⋆ ArrSet h enterDenseArrs vs ⋆ denseEmpFrame hp h ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) m :=
  ed_emp_intro hp h (sep_u1 (sep_mono_r (fun _ => sep_rot2) hm))

private theorem edMem_from_emp_frame {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h enterDenseArrs vs ⋆ denseEmpFrame hp h ⋆
      (array64 (hp - 2304#64) ext ⋆ R)) m) : EdMem hp h ext vs R m :=
  sep_mono_r (fun _ => sep_rot2) (sep_f1 (ed_emp_elim hp h hm))

private theorem edMem_congr_hdr {hp : BitVec 64} {h h' : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ (array64 (hp - 2304#64) ext ⋆ (ArrSet h enterDenseArrs vs ⋆ R))) m) :
    EdMem hp h' ext vs R m :=
  sep_mono_r (fun _ => sep_mono_r fun _ => sep_mono fun _ x => ArrSet.congr_hdr hcfg ▸ x) hm

private theorem ed_load_arena_of_full {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < vs.arena.length)
    (hm : EdMem hp h ext vs R m) :
    loadVal m i32 (h.arena + BitVec.ofNat 64 (4 * i)) = some (vs.arena[i]'hi) := by
  unfold EdMem at hm; rw [arrSet_carve_enterDense_arena] at hm
  exact ed_load_l (ed_carve_ar_step hm) fun h1 =>
    ed_load_r h1 (ed_load_arr (t := i32) (by decide) hi)

private theorem ed_scan_arrays_of_full {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (hm : EdMem hp h ext vs R m) :
    (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
      (Eq (h.At hp) ⋆ (array64 (hp - 2304#64) ext ⋆ (ArrSet h EdScanRest vs ⋆ R)))) m := by
  unfold EdMem at hm; exact ed_scan_arrays_step (arrSet_carve_enterDense_scan h vs ▸ hm)

private theorem edMarkMem_of_full {hp : BitVec 64} {hL : FullHdr} {ext3 : List (BitVec 64)}
    {vsL : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} (hm : EdMem hp hL ext3 vsL R m) :
    EdMarkMem hp hL hL ext3 vsL.values vsL.arena vsL.flags vsL R m := by
  unfold EdMem at hm; rw [arrSet_carve_enterDense_scan] at hm; unfold EdMarkMem
  exact sep_mono_r (fun _ x =>
    sep_mono_r (fun _ => sep_mono_r fun _ y => sep_rot2 (sep_mono_r (fun _ => sep_f1) y))
      (sep_f1 (sep_rot2 (sep_mono_r (fun _ => sep_f1) x)))) hm

private theorem edMarkMem_to_full {hp : BitVec 64} {hL hC : FullHdr} {ext3 : List (BitVec 64)}
    {ar fl : List (BitVec 32)} {vsL : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : hL.CfgEq hC) (hm : EdMarkMem hp hL hC ext3 vsL.values ar fl vsL R m) :
    EdMem hp hC ext3 ((vsL.set .arena ar).set .flags fl) R m := by
  let vs' := (vsL.set .arena ar).set .flags fl
  have hrest : ArrSet hL EdScanRest.tail vs' = ArrSet hL EdScanRest.tail vsL :=
    (ArrSet.set_of_not_mem (a := .flags) (by decide) fl).trans
      (ArrSet.set_of_not_mem (a := .arena) (by decide) ar)
  unfold EdMem; rw [← ArrSet.congr_hdr hcfg, arrSet_carve_enterDense_scan]
  change (Eq (hC.At hp) ⋆ (array64 (hp - 2304#64) ext3 ⋆
    ((array (t := i8) hL.values vsL.values ⋆ array (t := i32) hL.arena ar ⋆
      (array (t := i32) hL.flags fl ⋆ ArrSet hL EdScanRest.tail vs')) ⋆ R))) m
  rw [hrest]; unfold EdMarkMem at hm
  exact sep_mono_r (fun _ x => sep_mono_r (fun _ => sep_u1) <| sep_rot2 <| sep_u1 <|
    sep_mono_r (fun _ => sep_mono_r fun _ y => sep_mono_r (fun _ => sep_u1) (sep_rot2 y)) x) hm

section HeadKit
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}

private theorem ed_blocks_here {ts : List Ty} {bs : List (List Ty)}
    {b : Tup Val ts → Expr Val Cont [.bool]} {rest : Blocks Val Cont [.bool] bs} {xs : Tup Val ts}
    (h : wp Γ Q X (b xs) m) : wp Γ Q X (Blocks.get (Blocks.cons b rest) .here xs) m := h

private theorem ed_ld_hdr {hp : BitVec 64} {h : FullHdr} {Rest : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ Rest) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl ⟨val, ed_load_l hm (ed_hdr_loadVal hoff hslice), hk⟩

private theorem ed_st_hdr {hp : BitVec 64} {h h' : FullHdr} {Rest : Mem 64 → Prop} {off : Nat}
    {v0 v : BitVec 64} {k : Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hset : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : (Eq (h.At hp) ⋆ Rest) m) {a : Arg Val i64} (ha : a.val = v)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ Rest) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) a (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_store ha rfl (ed_store_l hm (ed_hdr_store hoff hslice hset)) hk

private theorem ed_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem ed_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem ed_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem ed_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem ed_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem ed_ld_ar_add3 {base p : BitVec 64} {idx val : BitVec 32}
    {k : Val i32 → Expr Val Cont [.bool]}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (4 * (p.toNat + 3 + idx.toNat))) = some val)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var p, .imm 3#64, ())) fun p3 =>
      .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun ik =>
      .let_ (Op.mk (.add i64) (.var p3.1, .var ik.1, ())) fun s =>
      .let_ (Op.mk (.mul i64) (.var s.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun ptr =>
      .load i32 (.var ptr.1) k) m :=
  head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨val, ed_addr_add3_u32 base p idx ▸ hl, hk⟩

private theorem ed_ld_ar32 {base idx : BitVec 64} {n : Nat} {val : BitVec 32}
    {k : Val i32 → Expr Val Cont [.bool]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (4 * n)) = some val) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun off =>
      .let_ (Op.mk (.add i64) (.var base, .var off.1, ())) fun ptr =>
      .load i32 (.var ptr.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨val, ed_addr4 hn ▸ hl, hk⟩

private theorem ed_jnz_i8_cmp0 {op : CmpOp} {v : BitVec 8} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : op.evalBits (v.signExtend 32) ((0#32).setWidth 8 |>.signExtend 32) = true →
      wp Γ Q X e₁ m)
    (hF : op.evalBits (v.signExtend 32) ((0#32).setWidth 8 |>.signExtend 32) = false →
      wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p_z8 =>
      .let_ (Op.mk (.sext 8 32) (.var v, ())) fun p_v32 =>
      .let_ (Op.mk (.sext 8 32) (.var p_z8.1, ())) fun p_z32 =>
      .let_ (Op.mk (.cmp op i32 .bool rfl) (.var p_v32.1, .var p_z32.1, ())) fun p_c =>
      .jnz (.var p_c.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl hT hF

/-- Fused `connect_large = true` header-load prelude (passes the outer loop AST once). -/
private theorem ed_connect_prelude {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop}
    {k : Val i64 → Val i64 → Tup Val [i64] → Expr Val Cont [.bool]}
    (hm : EdMem hp h ext vs R m)
    (hk : wp Γ Q X (k h.values h.arena (h.cur_vars <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm 64#64, ())) fun p1 =>
      .load i64 (.var p1.1) fun v1 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 112#64, ())) fun p2 =>
      .load i64 (.var p2.1) fun v2 =>
      .let_ (Op.mk (.add i64) (.var hp, .imm 776#64, ())) fun p3 =>
      .load i64 (.var p3.1) fun v3 =>
      .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var v3, .var s.1, ())) fun nl => k v1 v2 nl) m :=
  ed_ld_hdr (by decide) h.slice_values hm <| ed_ld_hdr (by decide) h.slice_arena hm <|
    ed_ld_hdr (by decide) h.slice_cur_vars hm <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm rfl rfl hk

/-- Fused `oom != 0` / `dense_mode != 0` / `flush_trail != 1` prelude. -/
private theorem ed_entry_checks {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} {k : Expr Val Cont [.bool]} (hm : EdMem hp h ext vs R m)
    (hOom : h.oom ≠ 0#64 → Q (false, ()) m)
    (hDm : h.oom = 0#64 → h.dense_mode ≠ 0#64 → Q (true, ()) m)
    (hFlush : h.oom = 0#64 → h.dense_mode = 0#64 → ∀ (Q' : Post [i64]),
      (∀ r m', (r.1 ≠ 1#64 → Q (false, ()) m') → (r.1 = 1#64 → wp Γ Q X k m') → Q' r m') →
      Γ "kissat_flush_trail" [i64] [i64] (hp, ()) m Q' X) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm 760#64, ())) fun p1 =>
      .load i64 (.var p1.1) fun ld1 =>
      .let_ (Op.mk (.cmp .ne i64 .bool rfl) (.var ld1, .imm 0#64, ())) fun c1 =>
      .jnz (.var c1.1) (.ret (.imm false, ()))
        (.let_ (Op.mk (.add i64) (.var hp, .imm 1016#64, ())) fun p2 =>
        .load i64 (.var p2.1) fun ld2 =>
        .let_ (Op.mk (.cmp .ne i64 .bool rfl) (.var ld2, .imm 0#64, ())) fun c2 =>
        .jnz (.var c2.1) (.ret (.imm true, ()))
          (.call (as := [i64]) (bs := [i64]) "kissat_flush_trail" (.var hp, ()) fun r =>
          .let_ (Op.mk (.cmp .ne i64 .bool rfl) (.var r.1, .imm 1#64, ())) fun c3 =>
          .jnz (.var c3.1) (.ret (.imm false, ())) k))) m :=
  ed_ld_hdr (by decide) h.slice_oom hm <| ed_jnz_ne rfl rfl (fun hne => head_wp_ret rfl (hOom hne))
    fun hz => ed_ld_hdr (by decide) h.slice_dense_mode hm <| ed_jnz_ne rfl rfl
      (fun hne => head_wp_ret rfl (hDm hz hne)) fun hdm =>
        head_wp_call (vs := (hp, ())) rfl <| hFlush hz hdm _ fun r _ hne heq =>
          ed_jnz_ne (va := r.1) (vb := 1#64) rfl rfl (fun h => head_wp_ret rfl (hne h)) heq

end HeadKit

/-! ## 1. Public Framed Spec, Balanced Invariant Bundles & Bridges -/

/-- Framed `enterDenseArrs` + `M6HdrExt` specification for `kissat_enter_dense_mode_opts`. -/
@[expose] public def enterDenseOptsSpecWith
    (HFr : FullHdr → FullHdr → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, .bool, .bool] [.bool] :=
  fun (hp, _connect_large, _flush_bins, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h enterDenseArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      (h.dense_mode ≠ 0#64 → h.oom = 0#64) ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' →
        HFr h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        h'.fuel.toNat ≤ h.fuel.toNat → h'.cur_level = 0#64 →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        (ok = true → h'.dense_mode ≠ 0#64) → (ok = false → h'.dense_mode = 0#64) →
        (ok = false → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
          ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' enterDenseArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

public theorem enterDenseOptsSpecWith_le_spec :
    (enterDenseOptsSpecWith DenseHdrFrame M6ExtW2aRel denseEmpFrame).Le
      enterDenseModeOptsSpec := by
  rintro ⟨hp, cl, fb, ⟨⟩⟩ m Q X ⟨h, F0, ext, vs, R, hbody⟩
  exact ⟨h, F0, ext, vs, R,
    And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right (And.imp_right
      (And.imp_right (And.imp_right (And.imp_right (And.imp_right fun hpq =>
        ⟨ed_emp_elim hp h hpq.1,
         fun ok h' ext' vs' m' a b c d e f g i j k l n o p q r hm' =>
           hpq.2 ok h' ext' vs' m' a b c d e f g i j k l n o p q r
             (ed_emp_intro hp h' hm')⟩))))))))) hbody⟩

private def EdPostQ (F0 : CNF Nat) (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
    M6Geom hp ext' → M6ExtW2aRel ext ext' → DenseHdrFrame h h' → DenseHdrBounds h' →
    ArrLensOk h' enterDenseArrs vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
    LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
    FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
    h'.fuel.toNat ≤ h.fuel.toNat → h'.cur_level = 0#64 →
    (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
    (ok = true → h'.dense_mode ≠ 0#64) → (ok = false → h'.dense_mode = 0#64) →
    (ok = false → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
    vs'.glue_used[23]? = vs.glue_used[23]? →
    ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
      ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) →
    EdMem hp h' ext' vs' R m' → Q (ok, ()) m'

private def EdCore (h hD : FullHdr) (vsD : ArrVals) : Prop :=
  (DenseHdrFrame h hD ∧ DenseHdrBounds hD) ∧
  (DenseM6CapBounds hD ∧ ArrLensOk hD enterDenseArrs vsD)

private def EdArenaWf (hD : FullHdr) (vsD : ArrVals) : Prop :=
  ArenaVarsNodup hD.arena_len.toNat vsD.arena ∧
  (LastLearnedWf hD.arena_len.toNat vsD.arena vsD.last_learned ∧
    FirstReducibleOk hD.arena_len.toNat hD.first_reducible vsD.arena)

private def EdMeta (h hD : FullHdr) (vs vsD : ArrVals) : Prop :=
  (hD.fuel.toNat ≤ h.fuel.toNat ∧ hD.cur_level = 0#64) ∧
  (vsD.glue_used[23]? = vs.glue_used[23]? ∧
    ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
      ∀ l < 2 * hD.max_vars.toNat, vsD.lit_mark[l]?.getD 0#8 = 0#8))

private def EdDenseReady (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr)
    (vs : ArrVals) (ext : List (BitVec 64)) (R : Mem 64 → Prop)
    (hD : FullHdr) (vsD : ArrVals) (mD : Mem 64) : Prop :=
  (EdCore h hD vsD ∧ CoreWitnessInv F0 F_cur hD vsD ∧
    DenseWatchesInv F_cur hD.cur_vars.toNat hD.arena_len.toNat hD.wlen.toNat
      vsD.arena vsD.watch_vec vsD.watch_stk) ∧
  (EdArenaWf hD vsD ∧ EdMeta h hD vs vsD ∧ hD.dense_mode = 0#64 ∧ EdMem hp hD ext vsD R mD)

private def EdLoopEq (h4 hL : FullHdr) : Prop :=
  (hL.arena_len = h4.arena_len ∧ hL.arena_cap = h4.arena_cap ∧ hL.cur_vars = h4.cur_vars) ∧
  (hL.max_vars = h4.max_vars ∧ hL.values = h4.values ∧ hL.arena = h4.arena)

private def EdClauseSt (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64) (h h4 : FullHdr)
    (vs : ArrVals) (ext : List (BitVec 64)) (R : Mem 64 → Prop) (arL : List (BitVec 32))
    (hN : FullHdr) (vsN : ArrVals) (mN : Mem 64) : Prop :=
  EdDenseReady F0 F_cur hp h vs ext R hN vsN mN ∧ EdLoopEq h4 hN ∧
  arenaClauseRefs vsN.arena h4.arena_len.toNat = arenaClauseRefs arL h4.arena_len.toNat

private def EdPreOk (F0 : CNF Nat) (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) (hS : FullHdr) (extS : List (BitVec 64))
    (vsS : ArrVals) (mS : Mem 64) : Prop :=
  ((M6Geom hp extS ∧ M6ExtW2aRel ext extS) ∧
    (EdCore h hS vsS ∧ (∃ F_curS, CoreWitnessInv F0 F_curS hS vsS))) ∧
  (((hS.oom = 0#64 → DenseWatchLargeOk hS vsS) ∧ EdArenaWf hS vsS) ∧
    (EdMeta h hS vs vsS ∧ EdMem hp hS extS vsS R mS))

private theorem ed_postQ_of_spec {F0 : CNF Nat} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {Q : Post [.bool]}
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      M6Geom hp ext' → M6ExtW2aRel ext ext' → DenseHdrFrame h h' → DenseHdrBounds h' →
      ArrLensOk h' enterDenseArrs vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      h'.fuel.toNat ≤ h.fuel.toNat → h'.cur_level = 0#64 →
      (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
      (ok = true → h'.dense_mode ≠ 0#64) → (ok = false → h'.dense_mode = 0#64) →
      (ok = false → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
      vs'.glue_used[23]? = vs.glue_used[23]? →
      ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
        ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' enterDenseArrs vs' ⋆ R) m' →
      Q (ok, ()) m') : EdPostQ F0 hp h ext vs R Q :=
  fun ok h' ext' vs' m' a b c d e f g i j k l n o p q r hm' =>
    hQ ok h' ext' vs' m' a b c d e f g i j k l n o p q r (edMem_to_spec hm')

private theorem ed_postQ_of_pre {F0 : CNF Nat} {hp : BitVec 64} {h h1 : FullHdr}
    {ext : List (BitVec 64)} {vs vs1 : ArrVals} {R : Mem 64 → Prop} {Q : Post [.bool]}
    {m1 : Mem 64} {ok : Bool} (hQ : EdPostQ F0 hp h ext vs R Q)
    (hpre : EdPreOk F0 hp h ext vs R h1 ext vs1 m1)
    (hT : ok = true → h1.dense_mode ≠ 0#64) (hF : ok = false → h1.dense_mode = 0#64)
    (hW : ok = false → h1.oom = 0#64 → DenseWatchLargeOk h1 vs1) : Q (ok, ()) m1 :=
  hQ ok h1 ext vs1 m1 hpre.1.1.1 hpre.1.1.2 hpre.1.2.1.1.1 hpre.1.2.1.1.2 hpre.1.2.1.2.2
    hpre.2.1.2.1 hpre.2.1.2.2.1 hpre.2.1.2.2.2 hpre.2.2.1.1.1 hpre.2.2.1.1.2 hpre.1.2.2
    hT hF hW hpre.2.2.1.2.1 hpre.2.2.1.2.2 hpre.2.2.2

private theorem ed_arenaWf_of_eq {h1 h2 : FullHdr} {vs1 vs2 : ArrVals}
    (hal : h2.arena_len = h1.arena_len) (hfr : h2.first_reducible = h1.first_reducible)
    (har : vs2.arena = vs1.arena) (hll : vs2.last_learned = vs1.last_learned)
    (h : EdArenaWf h1 vs1) : EdArenaWf h2 vs2 :=
  ⟨hal.symm ▸ har.symm ▸ h.1, hal.symm ▸ har.symm ▸ hll.symm ▸ h.2.1,
   hal.symm ▸ hfr.symm ▸ har.symm ▸ h.2.2⟩

private theorem ed_litMark_comp {h h1 h2 : FullHdr} {vs vs1 vs2 : ArrVals}
    (hcfg : h1.CfgEq h2) (hlm2 : vs2.lit_mark = vs1.lit_mark)
    (hlm1 : (∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
      ∀ l < 2 * h1.max_vars.toNat, vs1.lit_mark[l]?.getD 0#8 = 0#8) :
    (∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
      ∀ l < 2 * h2.max_vars.toNat, vs2.lit_mark[l]?.getD 0#8 = 0#8 := fun hl0 l hl =>
  have hmv : h2.max_vars = h1.max_vars := congrArg FullHdrCfg.max_vars hcfg
  hlm2.symm ▸ hlm1 hl0 l (hmv ▸ hl)

/-! ## 2. Callee Bridges & Invariant Preservation Helpers -/

private theorem ed_m6cap_of_cfg {h1 h2 : FullHdr}
    (hm6 : DenseM6CapBounds h1) (hcfg : h1.CfgEq h2) : DenseM6CapBounds h2 :=
  ⟨by have hd : h2.delayed_cap = h1.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
      rw [hd]; exact hm6.delayed_cap_lt,
   by have hs : h2.scratch_cap = h1.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
      rw [hs]; exact hm6.scratch_cap_lt⟩

private theorem ed_binOnlySlice_to_dense {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p s : Nat}
    (hs : BinOnlyWatchSliceOk F_cur cv wstk lit p s) :
    DenseWatchSliceOk F_cur cv alen ar wstk lit p s := by
  induction hs with
  | empty => exact DenseWatchSliceOk.empty
  | bin h0 hflg hne hlt hent _ ih => exact DenseWatchSliceOk.bin h0 hflg hne hlt hent ih

private theorem ed_binOnlySlice_to_watch {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p s : Nat}
    (hs : BinOnlyWatchSliceOk F_cur cv wstk lit p s) :
    WatchSliceOk F_cur cv alen ar wstk lit p s := by
  induction hs with
  | empty => exact WatchSliceOk.empty
  | bin h0 hflg hne hlt hent _ ih => exact WatchSliceOk.bin h0 hflg hne hlt hent ih

private theorem ed_dedup_vs_not_mem (vs : ArrVals) (fl' : List (BitVec 32))
    (lm' : List (BitVec 8)) (wvec' wstk' wsort' : List (BitVec 32))
    {a : ArrayFieldTag} (hn : a ∉ collectFlushLargeDedupArrs) :
    (((((vs.set .flags fl').set .lit_mark lm').set .watch_vec wvec').set .watch_stk wstk').set
      .wsort wsort') a = vs a :=
  (ArrVals.get_set_ne _ (ed_ne_of_not_mem hn (by decide : .wsort ∈ collectFlushLargeDedupArrs))
    _).trans <|
  (ArrVals.get_set_ne _ (ed_ne_of_not_mem hn (by decide : .watch_stk ∈ collectFlushLargeDedupArrs))
    _).trans <|
  (ArrVals.get_set_ne _ (ed_ne_of_not_mem hn (by decide : .watch_vec ∈ collectFlushLargeDedupArrs))
    _).trans <|
  (ArrVals.get_set_ne _ (ed_ne_of_not_mem hn (by decide : .lit_mark ∈ collectFlushLargeDedupArrs))
    _).trans <|
  ArrVals.get_set_ne _ (ed_ne_of_not_mem hn (by decide : .flags ∈ collectFlushLargeDedupArrs)) _

private theorem ed_flush_dedup_pre {F0 : CNF Nat} {F_cur2 : List (List Nat)} {hp : BitVec 64}
    {h h2 : FullHdr} {ext2 : List (BitVec 64)} {vs vs2 : ArrVals} {R : Mem 64 → Prop}
    {m2 : Mem 64} {Q : Post []} {X : XPost}
    (hfr02 : DenseHdrFrame h h2) (hb2 : DenseHdrBounds h2) (hm6c2 : DenseM6CapBounds h2)
    (hlen2 : ArrLensOk h2 enterDenseArrs vs2) (hw2 : CoreWitnessInv F0 F_cur2 h2 vs2)
    (hawf2 : EdArenaWf h2 vs2) (hmeta02 : EdMeta h h2 vs vs2) (hdm2 : h2.dense_mode = 0#64)
    (hm2 : EdMem hp h2 ext2 vs2 R m2)
    (hK : ∀ h3 vs3 m3, EdDenseReady F0 F_cur2 hp h vs ext2 R h3 vs3 m3 → Q () m3) :
    flushLargeWatchesDedupSpec (hp, ()) m2 Q X := by
  have hsub : collectFlushLargeDedupArrs ⊆ enterDenseArrs := by decide
  have hnd : collectFlushLargeDedupArrs.Nodup := by decide
  have hm0 : (Eq (h2.At hp) ⋆ ArrSet h2 collectFlushLargeDedupArrs vs2 ⋆
      (ArrSet h2 (enterDenseArrs.filter (· ∉ collectFlushLargeDedupArrs)) vs2 ⋆
        (array64 (hp - 2304#64) ext2 ⋆ R))) m2 := by
    have h1 := sep_mono_r (fun _ => sep_rot2) hm2
    rw [ArrSet.carve collectFlushLargeDedupArrs hsub enterDenseArrs_nodup hnd] at h1
    exact sep_u1 (sep_mono_r (fun _ => sep_f1) h1)
  refine ⟨h2, F_cur2, h2.arena_len.toNat, vs2.arena, vs2,
    ArrSet h2 (enterDenseArrs.filter (· ∉ collectFlushLargeDedupArrs)) vs2 ⋆
      (array64 (hp - 2304#64) ext2 ⋆ R),
    ⟨hb2.max_vars_lt, hb2.wcap_lt, hb2.cur_vars_le, hb2.wlen_le⟩,
    arrLensOk_mono hsub hlen2, hw2.watches, hm0, ?_⟩
  intro fl' lm' wvec' wstk' wsort' wlen' wu' nb' m3 h3 vs3 hwhb3 hlen3 hbin3 _ hlm0 hlmge hm3
  have hcfg : h2.CfgEq h3 := rfl
  have hrest : ArrSet h3 (enterDenseArrs.filter (· ∉ collectFlushLargeDedupArrs)) vs3 =
      ArrSet h2 (enterDenseArrs.filter (· ∉ collectFlushLargeDedupArrs)) vs2 :=
    (ArrSet.congr_hdr hcfg.symm).trans <| ArrSet.congr_vals fun a ha =>
      ed_dedup_vs_not_mem vs2 fl' lm' wvec' wstk' wsort'
        (of_decide_eq_true (List.mem_filter.mp ha).2)
  have hlen3' : ArrLensOk h3 enterDenseArrs vs3 := fun a ha => by
    by_cases hs : a ∈ collectFlushLargeDedupArrs
    · exact hlen3 a hs
    · rw [ed_dedup_vs_not_mem vs2 fl' lm' wvec' wstk' wsort' hs, expectedArrLen_congr_hdr hcfg]
      exact hlen2 a ha
  have hmw3 : ModeWatchesInv F_cur2 h3.cur_vars.toNat h3.arena_len.toNat h3.wlen.toNat
      h3.dense_mode vs3.arena vs3.watch_vec vs3.watch_stk := by
    change (if h2.dense_mode = 0#64 then WatchesInv F_cur2 h3.cur_vars.toNat h3.arena_len.toNat
        h3.wlen.toNat vs3.arena vs3.watch_vec vs3.watch_stk
      else DenseWatchesInv F_cur2 h3.cur_vars.toNat h3.arena_len.toNat h3.wlen.toNat
        vs3.arena vs3.watch_vec vs3.watch_stk)
    simp only [hdm2, ↓reduceIte]
    exact ⟨hbin3.layout, fun l hl => ed_binOnlySlice_to_watch (hbin3.slices l hl)⟩
  have hlm3 : (∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
      ∀ l < 2 * h3.max_vars.toNat, vs3.lit_mark[l]?.getD 0#8 = 0#8 := by
    intro hl0 l hl; change lm'[l]?.getD 0#8 = 0#8
    by_cases hcv : l < 2 * h2.cur_vars.toNat
    · exact hlm0 l hcv
    · rw [hlmge l (Nat.le_of_not_lt hcv)]; exact hmeta02.2.2 hl0 l hl
  have hm3' : EdMem hp h3 ext2 vs3 R m3 := by
    unfold EdMem; rw [ArrSet.carve collectFlushLargeDedupArrs hsub enterDenseArrs_nodup hnd, hrest]
    exact sep_mono_r (fun _ => sep_rot2) (sep_mono_r (fun _ => sep_u1) (sep_f1 hm3))
  exact hK h3 vs3 m3
    ⟨⟨⟨⟨hfr02.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        { hb2 with wlen_le := hwhb3.wlen_le }⟩, ⟨{ hm6c2 with }, hlen3'⟩⟩,
      { hw2 with watches := hmw3 },
      ⟨hbin3.layout, fun l hl => ed_binOnlySlice_to_dense (hbin3.slices l hl)⟩⟩,
     ⟨hawf2, ⟨hmeta02.1, hmeta02.2.1, hlm3⟩, hdm2, hm3'⟩⟩

private theorem ed_denseWatches_of_push {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    {lit w0 cref : BitVec 32} {ok : Bool}
    (hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk)
    (hpost : PushWatchPost h wvec wstk lit w0 cref 2#32 ok wlen' wvec' wstk' wsort')
    (hw0_flag : (w0 &&& 0x80000000#32) = 0#32) (hw0_ge3 : 3 ≤ w0.toNat)
    (hcref_lt : cref.toNat < 0x80000000)
    (hcref_mem : cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat) :
    DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar wvec' wstk' := by
  obtain ⟨_, _, _, _, hlay', hoth, honT, honF⟩ := hpost
  refine ⟨hlay', fun l hl => ?_⟩
  by_cases hll : l = lit.toNat
  · subst hll
    cases ok with
    | false =>
      obtain ⟨hsz, hpre⟩ := honF rfl hl
      rw [hsz]; exact denseWatchSliceOk_relocate hpre (hdw.slices lit.toNat hl)
    | true =>
      obtain ⟨_, _, hsz, hpre, hw0', hw1'⟩ := honT rfl
      rw [hsz]
      exact denseWatchSliceOk_append_occ hpre (hdw.slices lit.toNat hl) hw0' (hw1' rfl)
        hw0_flag hw0_ge3 hcref_lt hcref_mem
  · obtain ⟨hsz, hpre⟩ := hoth l hl hll
    rw [hsz]; exact denseWatchSliceOk_relocate hpre (hdw.slices l hl)

private theorem ed_push_upd {F0 : CNF Nat} {F_cur : List (List Nat)} {h hL : FullHdr}
    {vsL : ArrVals} {wlen' wu' : BitVec 64} {wvec' wstk' wsort' : List (BitVec 32)}
    {lit w0 cref : BitVec 32} {ok : Bool}
    (hcore : EdCore h hL vsL) (hwL : CoreWitnessInv F0 F_cur hL vsL)
    (hdwL : DenseWatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat hL.wlen.toNat
      vsL.arena vsL.watch_vec vsL.watch_stk)
    (hdmL : hL.dense_mode = 0#64)
    (hpost : PushWatchPost hL vsL.watch_vec vsL.watch_stk lit w0 cref 2#32 ok
      wlen' wvec' wstk' wsort')
    (hw0_flag : (w0 &&& 0x80000000#32) = 0#32) (hw0_ge3 : 3 ≤ w0.toNat)
    (hcref_lt : cref.toNat < 0x80000000)
    (hcref_mem : cref.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat) :
    let h' := (hL.set_wlen wlen').set_wusable wu'
    let vs' := { vsL with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
    EdCore h h' vs' ∧ CoreWitnessInv F0 F_cur h' vs' ∧
    DenseWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk := by
  intro h' vs'
  have hdw' := ed_denseWatches_of_push hdwL hpost hw0_flag hw0_ge3 hcref_lt hcref_mem
  have hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    change (if hL.dense_mode = 0#64 then WatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat
        wlen'.toNat vsL.arena wvec' wstk'
      else DenseWatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat wlen'.toNat
        vsL.arena wvec' wstk')
    simp only [hdmL, ↓reduceIte]; exact denseWatchesInv_toWatchesInv hdw'
  refine ⟨⟨⟨hcore.1.1.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      { hcore.1.2 with wlen_le := hpost.1 }⟩,
    ⟨{ hcore.2.1 with }, fun a ha => ?_⟩⟩, { hwL with watches := hmw' }, hdw'⟩
  by_cases h1 : a = .wsort
  · subst h1; exact hpost.2.2.2.1
  · by_cases h2 : a = .watch_stk
    · subst h2; exact hpost.2.2.1
    · by_cases h3 : a = .watch_vec
      · subst h3; exact hpost.2.1
      · have hget : vs' a = vsL a :=
          (ArrVals.get_set_ne ((vsL.set .watch_vec wvec').set .watch_stk wstk') h1 wsort').trans <|
          (ArrVals.get_set_ne (vsL.set .watch_vec wvec') h2 wstk').trans <|
          ArrVals.get_set_ne vsL h3 wvec'
        rw [hget]; exact hcore.2.2 a ha

private theorem ed_mark_garb_upd {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h hL : FullHdr} {extL : List (BitVec 64)} {vs vsL : ArrVals} {fl' : List (BitVec 32)}
    {R : Mem 64 → Prop} {p ag' ni' : BitVec 64} {m' mG : Mem 64}
    (hreadyL : EdDenseReady F0 F_cur hp h vs extL R hL vsL m')
    (hp_mem : p.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hp_lt : p.toNat < vsL.arena.length) (hfl'_len : fl'.length = vsL.flags.length)
    (hmG : EdMarkMem hp hL ((hL.set_arena_garbage ag').set_num_irred ni') extL vsL.values
      (vsL.arena.set p.toNat (vsL.arena[p.toNat]'hp_lt ||| 0x00080000#32)) fl' vsL R mG) :
    let h' := (hL.set_arena_garbage ag').set_num_irred ni'
    let ar' := vsL.arena.set p.toNat (arenaHdr vsL.arena p.toNat ||| 0x00080000#32)
    let vs' := (vsL.set .arena ar').set .flags fl'
    EdDenseReady F0 F_cur hp h vs extL R h' vs' mG ∧
    arenaClauseRefs vs'.arena hL.arena_len.toNat =
      arenaClauseRefs vsL.arena hL.arena_len.toNat := by
  intro h' ar' vs'
  have hcore := hreadyL.1.1; have hbL := hcore.1.2; have hlenL := hcore.2.2
  have hwL := hreadyL.1.2.1; have hdwL := hreadyL.1.2.2
  have hawf := hreadyL.2.1; have hmeta := hreadyL.2.2.1
  have har_len : vsL.arena.length = hL.arena_cap.toNat := hlenL .arena (by decide)
  have hfl_len : vsL.flags.length = hL.max_vars.toNat := hlenL .flags (by decide)
  obtain ⟨hrefs, hw', hnd', hll', hfrok'⟩ :=
    coreWitnessInv_markGarb_level0 (har_len.symm ▸ hbL.arena_len_le) hwL hmeta.1.2 hp_mem ag' ni'
  have hhdr : arenaHdr vsL.arena p.toNat = vsL.arena[p.toNat]'hp_lt := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hp_lt, Option.getD_some]
  have hdw' : DenseWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk :=
    ⟨hdwL.layout, fun l hl =>
      denseWatchSliceOk_mono (by rw [CNF.entails_def]; exact fun _ p => p) (Nat.le_refl _)
        (fun r hr => hrefs.symm ▸ hr) (fun _ _ => rfl) (hdwL.slices l hl)⟩
  have har'_eq : vsL.arena.set p.toNat (vsL.arena[p.toNat]'hp_lt ||| 0x00080000#32) = ar' := by
    dsimp only [ar']; rw [hhdr]
  refine ⟨⟨⟨⟨⟨hcore.1.1.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, { hbL with }⟩,
        ⟨{ hcore.2.1 with }, ?_⟩⟩, { hw' with }, hdw'⟩,
    ⟨⟨hnd' hawf.1, hll' hawf.2.1, hfrok' hawf.2.2⟩, hmeta, hreadyL.2.2.2.1,
      edMarkMem_to_full (hL := hL) (hC := h') rfl (har'_eq ▸ hmG)⟩⟩, hrefs⟩
  intro a ha
  by_cases h1 : a = .flags
  · subst h1; change fl'.length = hL.max_vars.toNat; rw [hfl'_len]; exact hfl_len
  · by_cases h2 : a = .arena
    · subst h2; change (vsL.arena.set _ _).length = hL.arena_cap.toNat
      rw [List.length_set]; exact har_len
    · have hget : vs' a = vsL a :=
        (ArrVals.get_set_ne (vsL.set .arena ar') h1 fl').trans (ArrVals.get_set_ne vsL h2 ar')
      rw [hget]; exact hlenL a ha

/-! ## 3. Inner Loop ASTs & WP Lemmas (`edSatScan`, `edPushLoop`, `edMarkElim`) -/

private def edSatScanAst (arenaPtr valuesPtr nlits p : BitVec 64) (sz : BitVec 32)
    (J : Cont [.bool, i32]) : Expr Val Cont [.bool] :=
  .group (fun (Js : Tup Cont [[i32]]) => Blocks.cons (fun (p_1 : Tup Val [i32]) =>
    .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p_1.1, .var sz, ())) fun p_2 => .jnz (.var p_2.1)
      (.let_ (Op.mk (.add i64) (.var p, .imm 3#64, ())) fun p_a =>
      .let_ (Op.mk (.zext 32 64) (.var p_1.1, ())) fun p_3 =>
      .let_ (Op.mk (.add i64) (.var p_a.1, .var p_3.1, ())) fun p_b =>
      .let_ (Op.mk (.mul i64) (.var p_b.1, .imm 4#64, ())) fun p_c =>
      .let_ (Op.mk (.add i64) (.var arenaPtr, .var p_c.1, ())) fun p_d =>
      .load i32 (.var p_d.1) fun ld => .group (fun (_ : Tup Cont [[]]) =>
        Blocks.cons (fun (_ : Tup Val []) =>
          .let_ (Op.mk (.add i32) (.var p_1.1, .imm 1#32, ())) fun p_e =>
          .jump Js.1 (.var p_e.1, ())) Blocks.nil) fun Js_2 =>
        .let_ (Op.mk (.zext 32 64) (.var ld, ())) fun p_e =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p_e.1, .var nlits, ())) fun p_f =>
        .jnz (.var p_f.1)
          (.let_ (Op.mk (.zext 32 64) (.var ld, ())) fun p_g =>
          .let_ (Op.mk (.add i64) (.var valuesPtr, .var p_g.1, ())) fun p_h =>
          .load i8 (.var p_h.1) fun ld_1 =>
          .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p_i =>
          .let_ (Op.mk (.sext 8 32) (.var ld_1, ())) fun p_4 =>
          .let_ (Op.mk (.sext 8 32) (.var p_i.1, ())) fun p_j =>
          .let_ (Op.mk (.cmp .sgt i32 .bool rfl) (.var p_4.1, .var p_j.1, ())) fun p_k =>
          .jnz (.var p_k.1) (.jump (J, ()).1 (.imm true, .var p_1.1, ())) (.jump Js_2.1 ()))
          (.jump Js_2.1 ()))
      (.jump (J, ()).1 (.imm false, .var p_1.1, ()))) Blocks.nil)
    fun Js => .jump Js.1 (.imm 0#32, ())

private theorem ed_sat_scan_wp (Γ : Env) (Q : Post [.bool]) (X : XPost)
    (arenaPtr valuesPtr nlits p : BitVec 64) (sz : BitVec 32) (J : Cont [.bool, i32])
    (cv : Nat) (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (R_scan : Mem 64 → Prop) (ml : Mem 64)
    (hnlits : nlits.toNat = 2 * cv) (hvals_le : 2 * cv ≤ vals.length)
    (hbd_p : p.toNat + 3 + sz.toNat ≤ ar.length)
    (hm_scan : (array (t := i8) valuesPtr vals ⋆ array (t := i32) arenaPtr ar ⋆ R_scan) ml)
    (hSatDone : ∀ xs mS, mS = ml → J xs mS) :
    wp Γ Q X (edSatScanAst arenaPtr valuesPtr nlits p sz J) ml := by
  unfold edSatScanAst
  refine wp_while_state_pure (α := BitVec 32) (fun kk => (kk, ())) (fun kk => sz.toNat - kk.toNat)
    (fun kk => kk.toNat ≤ sz.toNat)
    (fun _ hIn => head_wp_jump rfl rfl <| hIn 0#32 (Nat.zero_le _)) ?_
  intro _ kk _ hIn
  refine ed_blocks_here <| ed_jnz_ult rfl rfl (fun hkk_lt => ?_)
    (fun _ => head_wp_jump rfl rfl <| hSatDone (false, kk, ()) ml rfl)
  have hkar : p.toNat + 3 + kk.toNat < ar.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkk_lt (p.toNat + 3)) hbd_p
  have hnk := ed_bv32_add1 hkk_lt
  refine ed_ld_ar_add3 (ed_load_l hm_scan fun h =>
      ed_load_r h (ed_load_arr (t := i32) (by decide) hkar)) <|
    wp_join_state_pure (α := Unit) (fun _ => ()) (fun _ => True)
      (fun _ _ _ => ed_blocks_here <| head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hIn (kk + 1#32) (hnk ▸ ed_sub_succ hkk_lt) (hnk ▸ Nat.succ_le_of_lt hkk_lt))
      fun _ hInc => head_wp_zext rfl (by decide) <| ed_jnz_ult rfl rfl (fun hlt => ?_)
        (fun _ => head_wp_jump rfl rfl <| hInc () trivial)
  have hlt' : ((ar[p.toNat + 3 + kk.toNat]'hkar).setWidth 64).toNat < nlits.toNat := hlt
  have hld_lt : (ar[p.toNat + 3 + kk.toNat]'hkar).toNat < vals.length :=
    Nat.lt_of_lt_of_le (by rwa [Common.bv32_setWidth64_toNat, hnlits] at hlt') hvals_le
  exact head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_load rfl (ed_addr8_u32 valuesPtr _ ▸
      ed_load_l hm_scan fun h => ed_load_l h (ed_load_arr (t := i8) (by decide) hld_lt)) <|
    ed_jnz_i8_cmp0 (op := .sgt)
      (fun _ => head_wp_jump rfl rfl <| hSatDone (true, kk, ()) ml rfl)
      (fun _ => head_wp_jump rfl rfl <| hInc () trivial)

private def edPushLoopAst (hp arenaPtr p : BitVec 64) (sz : BitVec 32)
    (J : Cont [i32]) : Expr Val Cont [.bool] :=
  .group (fun (Js : Tup Cont [[i32]]) => Blocks.cons (fun (p_1 : Tup Val [i32]) =>
    .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p_1.1, .var sz, ())) fun p_2 => .jnz (.var p_2.1)
      (.let_ (Op.mk (.add i64) (.var p, .imm 3#64, ())) fun p_3 =>
      .let_ (Op.mk (.zext 32 64) (.var p_1.1, ())) fun p_4 =>
      .let_ (Op.mk (.add i64) (.var p_3.1, .var p_4.1, ())) fun p_5 =>
      .let_ (Op.mk (.mul i64) (.var p_5.1, .imm 4#64, ())) fun p_6 =>
      .let_ (Op.mk (.add i64) (.var arenaPtr, .var p_6.1, ())) fun p_7 =>
      .load i32 (.var p_7.1) fun ld =>
      .let_ (Op.mk (.and i32) (.var sz, .imm 2147483647#32, ())) fun p_8 =>
      .let_ (Op.mk (.trunc 64 32) (.var p, ())) fun p_9 =>
      .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
        (.var hp, .var ld, .var p_8.1, .var p_9.1, .imm 2#32, ()) fun p_r => .jnz (.var p_r.1)
        (.let_ (Op.mk (.add i32) (.var p_1.1, .imm 1#32, ())) fun p_10 =>
          .jump Js.1 (.var p_10.1, ()))
        (.let_ (Op.mk (.add i64) (.var hp, .imm 760#64, ())) fun p_10 =>
          .store (t := i64) (.imm 1#64) (.var p_10.1)
            (.call (as := [i64]) (bs := [i64]) "kissat_sparse_collect" (.var hp, ())
              fun _ => .ret (.imm false, ()))))
      (.jump (J, ()).1 (.var p_1.1, ()))) Blocks.nil)
    fun Js => .jump Js.1 (.imm 0#32, ())

private theorem ed_push_loop_wp (Γ : Env)
    (hCollect : Γ.Has "kissat_sparse_collect" sparseCollectSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (Q : Post [.bool]) (X : XPost) (hp p : BitVec 64) (sz : BitVec 32) (J : Cont [i32])
    (h h4 hL : FullHdr) (F0 : CNF Nat) (F_cur3 : List (List Nat))
    (ext ext3 : List (BitVec 64)) (vs vsL : ArrVals) (R : Mem 64 → Prop) (mS : Mem 64)
    (hm6g3 : M6Geom hp ext3) (hm6r3 : M6ExtW2aRel ext ext3)
    (hreadyL : EdDenseReady F0 F_cur3 hp h vs ext3 R hL vsL mS) (heqL : EdLoopEq h4 hL)
    (hp_mem : p.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hsz3 : 3 ≤ sz.toNat) (hbd_p : p.toNat + 3 + sz.toNat ≤ vsL.arena.length)
    (hJ : ∀ kk hN vsN mN, EdClauseSt F0 F_cur3 hp h h4 vs ext3 R vsL.arena hN vsN mN →
      J (kk, ()) mN)
    (hQ : EdPostQ F0 hp h ext vs R Q) :
    wp Γ Q X (edPushLoopAst hp h4.arena p sz J) mS := by
  have hbL := hreadyL.1.1.1.2
  have har_len : vsL.arena.length = hL.arena_cap.toNat := hreadyL.1.1.2.2 .arena (by decide)
  have har_half : vsL.arena.length < 0x80000000 :=
    ed_lt_half_of_dimacs (har_len.symm ▸ hbL.arena_cap_lt)
  have hp_half : p.toNat < 0x80000000 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right p.toNat 3)
      (Nat.le_trans (Nat.le_add_right _ _) hbd_p)) har_half
  have hp32 : (p.setWidth 32).toNat = p.toNat :=
    Common.bv64_setWidth32_toNat (Nat.lt_trans hp_half (by decide))
  have hp32_ne : p.setWidth 32 ≠ 0xFFFFFFFF#32 := fun he =>
    absurd (hp32.symm.trans (congrArg BitVec.toNat he))
      (Nat.ne_of_lt (Nat.lt_trans hp_half (by decide)))
  have hsz_lt31 : sz.toNat < 0x80000000 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left sz.toNat (p.toNat + 3)) hbd_p) har_half
  have h7f := bv32_mask_7fffffff_props hsz3 hsz_lt31
  let PSt := BitVec 32 × FullHdr × ArrVals
  let PInv : PSt → Mem 64 → Prop := fun st mP =>
    st.1.toNat ≤ sz.toNat ∧ EdDenseReady F0 F_cur3 hp h vs ext3 R st.2.1 st.2.2 mP ∧
    EdLoopEq h4 st.2.1 ∧ st.2.2.arena = vsL.arena
  unfold edPushLoopAst
  refine wp_while_state1 (α := PSt) (fun st => st.1) (fun st => sz.toNat - st.1.toNat) PInv
    (fun _ hPLoop => head_wp_jump rfl rfl <| hPLoop (0#32, hL, vsL) mS
      ⟨Nat.zero_le _, hreadyL, heqL, rfl⟩) ?_
  intro _ st mP hst hPLoop
  let kk := st.1; let hP := st.2.1; let vsP := st.2.2
  have hreadyP := hst.2.1; have heqP := hst.2.2.1; have harP := hst.2.2.2
  refine ed_blocks_here <| ed_jnz_ult rfl rfl (fun hkk_lt => ?_)
    (fun _ => head_wp_jump rfl rfl <|
      hJ kk hP vsP mP ⟨hreadyP, heqP, congrArg (arenaClauseRefs · h4.arena_len.toNat) harP⟩)
  have hcoreP := hreadyP.1.1; have hbP := hcoreP.1.2; have hlenP := hcoreP.2.2
  have hwP := hreadyP.1.2.1; have hdwP := hreadyP.1.2.2
  have hawfP := hreadyP.2.1; have hmetaP := hreadyP.2.2.1
  have hdmP := hreadyP.2.2.2.1; have hmP := hreadyP.2.2.2.2
  have hkar : p.toNat + 3 + kk.toNat < vsP.arena.length :=
    harP.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkk_lt (p.toNat + 3)) hbd_p
  have hnk := ed_bv32_add1 hkk_lt
  refine ed_ld_ar_add3 (heqP.2.2.2 ▸ ed_load_arena_of_full hkar hmP) <|
    head_wp_and rfl rfl <| head_wp_trunc rfl (by decide) <|
    head_wp_call (vs := (hp, vsP.arena[p.toNat + 3 + kk.toNat]'hkar, sz &&& 0x7FFFFFFF#32,
      p.setWidth 32, 2#32, ())) rfl <|
    hPush _ mP _ X (pushWatchSpecWith_of_spec enterDenseArrs_nodup (by decide) _ mP _ X
      ⟨hP, vsP, array64 (hp - 2304#64) ext3 ⋆ R,
        hbP.max_vars_lt, hbP.arena_cap_lt, hbP.wcap_lt,
        hbP.cur_vars_le, hbP.arena_len_le, hbP.wlen_le, hlenP, hdwP.layout,
        (fun h1 => by cases h1), (fun _ => ⟨(bv32_mask_7fffffff_basic _).2, hp32_ne⟩),
        edMem_to_emp_frame hmP, ?_⟩)
  intro okP wlenP wuP wvecP wstkP wsortP mP1 hP1 vsP1 hpostP hmP1
  have hupd := ed_push_upd (wu' := wuP) hcoreP hwP hdwP hdmP hpostP h7f.1 h7f.2.2
    (hp32.symm ▸ hp_half) (hp32.symm ▸ heqP.1.1.symm ▸ harP.symm ▸ heqL.1.1 ▸ hp_mem)
  have hcoreP1 := hupd.1; have hwP1 := hupd.2.1; have hdwP1 := hupd.2.2
  have hmP1' : EdMem hp hP1 ext3 vsP1 R mP1 := edMem_from_emp_frame hmP1
  refine head_wp_jnz rfl (fun _ => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
      hPLoop (kk + 1#32, hP1, vsP1) mP1 (hnk ▸ ed_sub_succ hkk_lt)
        ⟨hnk ▸ Nat.succ_le_of_lt hkk_lt,
          ⟨⟨hcoreP1, hwP1, hdwP1⟩, ⟨hawfP, hmetaP, hdmP, hmP1'⟩⟩, heqP, harP⟩)
    fun _ => ed_st_hdr (by decide) hP1.slice_oom (hP1.set_oom_toBytes 1#64) hmP1' rfl fun mP2
      hmP2 => ?_
  let hP2 := hP1.set_oom 1#64
  have hmP2' : EdMem hp hP2 ext3 vsP1 R mP2 := edMem_congr_hdr (h := hP1) (h' := hP2) rfl hmP2
  refine head_wp_call_ret (vs := (hp, ())) rfl rfl <| hCollect _ mP2 _ X
    (sparseCollectCoreSpecWith_of_spec _ mP2 _ X ⟨hP2, F0, F_cur3, vsP1,
      array64 (hp - 2304#64) ext3 ⋆ R, { hcoreP1.1.2 with }, { hcoreP1.2.1 with }, hcoreP1.2.2,
      { hwP1 with }, Or.inr hdwP1, hawfP.1, hawfP.2.1, hmetaP.1.2, hdmP,
      edMem_to_emp_frame hmP2', ?_⟩)
  intro _ hC vsC mC hfrC hbC hlenC hwC hwatC hndC hllC hfrokC hl0C hdmC hflC _ _ hguC hlmC hmC
  exact hQ false hC ext3 vsC mC hm6g3 hm6r3
    ((hcoreP1.1.1.trans (h₃ := hP2) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).trans hfrC)
    hbC hlenC hndC hllC hfrokC (hflC.symm ▸ hmetaP.1.1) hl0C ⟨F_cur3, hwC⟩
    Bool.noConfusion (fun _ => hdmC) (fun _ _ => hwatC) (hguC.trans hmetaP.2.1)
    (ed_litMark_comp hfrC.cfg hlmC hmetaP.2.2) (edMem_from_emp_frame hmC)

private theorem ed_arena_next_pre {F0 : CNF Nat} {F_cur3 : List (List Nat)} {hp p : BitVec 64}
    {h h4 hN : FullHdr} {ext3 : List (BitVec 64)} {vs vsN : ArrVals} {arL : List (BitVec 32)}
    {R : Mem 64 → Prop} {mN : Mem 64} {Q : Post [i32]} {X : XPost}
    (hreadyN : EdDenseReady F0 F_cur3 hp h vs ext3 R hN vsN mN)
    (halN : hN.arena_len = h4.arena_len)
    (hrefN : arenaClauseRefs vsN.arena h4.arena_len.toNat =
      arenaClauseRefs arL h4.arena_len.toNat)
    (hp_mem : p.toNat ∈ arenaClauseRefs arL h4.arena_len.toNat)
    (hK : ∀ (np32 : BitVec 32),
      (np32.setWidth 64).toNat = arenaNextOff vsN.arena hN.arena_len.toNat p.toNat →
      h4.arena_len.toNat - (np32.setWidth 64).toNat < h4.arena_len.toNat - p.toNat →
      ((np32.setWidth 64).toNat = h4.arena_len.toNat ∨
        (np32.setWidth 64).toNat ∈ arenaClauseRefs vsN.arena h4.arena_len.toNat) →
      Q (np32, ()) mN) :
    arenaNextSpec (hp, p.setWidth 32, ()) mN Q X := by
  have hbN := hreadyN.1.1.1.2; have hlenN := hreadyN.1.1.2.2
  have hwN := hreadyN.1.2.1; have hmN := hreadyN.2.2.2.2
  have hp_memN : p.toNat ∈ arenaClauseRefs vsN.arena hN.arena_len.toNat := by
    rw [halN, hrefN]; exact hp_mem
  have hpwfN := hwN.arena.refs_wf p.toNat hp_memN
  have harN_len : vsN.arena.length = hN.arena_cap.toNat := hlenN .arena (by decide)
  have halen_lt : hN.arena_len.toNat < 2 * dimacsBound :=
    Nat.lt_of_le_of_lt hbN.arena_len_le hbN.arena_cap_lt
  have hp_lt : p.toNat < hN.arena_len.toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hpwfN.1
  have hp32 : (p.setWidth 32).toNat = p.toNat :=
    Common.bv64_setWidth32_toNat (Nat.lt_trans (Nat.lt_trans hp_lt halen_lt) (by decide))
  have hnp_lt32 : arenaNextOff vsN.arena hN.arena_len.toNat p.toNat < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hpwfN.2.2.2.1 halen_lt) (by decide)
  have hnp_gt : p.toNat < arenaNextOff vsN.arena hN.arena_len.toNat p.toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
      (Nat.le_add_right _ _)) hpwfN.2.2.1
  unfold EdMem at hmN; rw [arrSet_carve_enterDense_arena] at hmN
  refine ⟨hN, vsN.arena, array64 (hp - 2304#64) ext3 ⋆ ArrSet hN EdArenaRest vsN ⋆ R,
    ⟨hbN.arena_len_le, harN_len, Nat.lt_trans hbN.arena_cap_lt (by decide)⟩,
    ed_carve_ar_step hmN, ?_⟩
  rw [hp32]
  let np32 := BitVec.ofNat 32 (arenaNextOff vsN.arena hN.arena_len.toNat p.toNat)
  have hnp_n : (np32.setWidth 64).toNat = arenaNextOff vsN.arena hN.arena_len.toNat p.toNat := by
    dsimp only [np32]; rw [Common.bv32_setWidth64_toNat, bv32_ofNat_toNat hnp_lt32]
  exact hK np32 hnp_n
    (halN ▸ hnp_n.symm ▸ Nat.sub_lt_sub_left hp_lt hnp_gt)
    (halN ▸ hnp_n.symm ▸ arenaClauseRefs_next_mem hwN.arena hp_memN)

private def edMarkElimAst (hp arenaPtr valuesPtr p : Val i64) (sz : Val i32)
    (k : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm 800#64, ())) fun p_fl =>
  .load i64 (.var p_fl.1) fun fl_s =>
  .let_ (Op.mk (.add i64) (.var hp, .imm 776#64, ())) fun p_cv =>
  .load i64 (.var p_cv.1) fun cv_s =>
  .group (fun (Js : Tup Cont [[i32]]) => Blocks.cons (fun (p_mk : Tup Val [i32]) =>
    .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p_mk.1, .var sz, ())) fun p_c => .jnz (.var p_c.1)
      (.let_ (Op.mk (.add i64) (.var p, .imm 3#64, ())) fun p_3 =>
      .let_ (Op.mk (.zext 32 64) (.var p_mk.1, ())) fun p_mk64 =>
      .let_ (Op.mk (.add i64) (.var p_3.1, .var p_mk64.1, ())) fun p_idx =>
      .let_ (Op.mk (.mul i64) (.var p_idx.1, .imm 4#64, ())) fun p_off =>
      .let_ (Op.mk (.add i64) (.var arenaPtr, .var p_off.1, ())) fun p_ptr =>
      .load i32 (.var p_ptr.1) fun ld_l =>
      .let_ (Op.mk (.lshr i32) (.var ld_l, .imm 1#32, ())) fun p_mv =>
      .group (fun (_ : Tup Cont [[]]) => Blocks.cons (fun (_ : Tup Val []) =>
        .let_ (Op.mk (.add i32) (.var p_mk.1, .imm 1#32, ())) fun p_n =>
        .jump Js.1 (.var p_n.1, ())) Blocks.nil) fun Jn =>
      .let_ (Op.mk (.zext 32 64) (.var p_mv.1, ())) fun p_mv64 =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p_mv64.1, .var cv_s, ())) fun p_lt =>
      .jnz (.var p_lt.1)
        (.let_ (Op.mk (.zext 32 64) (.var p_mv.1, ())) fun p_mv64b =>
        .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun p_sh1 =>
        .let_ (Op.mk (.shl i64) (.var p_mv64b.1, .var p_sh1.1, ())) fun p_vidx =>
        .let_ (Op.mk (.add i64) (.var valuesPtr, .var p_vidx.1, ())) fun p_vptr =>
        .load i8 (.var p_vptr.1) fun ld_v =>
        .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p_z8 =>
        .let_ (Op.mk (.sext 8 32) (.var ld_v, ())) fun p_v32 =>
        .let_ (Op.mk (.sext 8 32) (.var p_z8.1, ())) fun p_z32 =>
        .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p_v32.1, .var p_z32.1, ())) fun p_vz =>
        .jnz (.var p_vz.1)
          (.let_ (Op.mk (.zext 32 64) (.var p_mv.1, ())) fun p_f1 =>
          .let_ (Op.mk (.mul i64) (.var p_f1.1, .imm 4#64, ())) fun p_fo1 =>
          .let_ (Op.mk (.add i64) (.var fl_s, .var p_fo1.1, ())) fun p_fp1 =>
          .let_ (Op.mk (.zext 32 64) (.var p_mv.1, ())) fun p_f2 =>
          .let_ (Op.mk (.mul i64) (.var p_f2.1, .imm 4#64, ())) fun p_fo2 =>
          .let_ (Op.mk (.add i64) (.var fl_s, .var p_fo2.1, ())) fun p_fp2 =>
          .load i32 (.var p_fp2.1) fun ld_f =>
          .let_ (Op.mk (.or i32) (.var ld_f, .imm 16#32, ())) fun p_fn =>
          .store (.var p_fn.1) (.var p_fp1.1) (.jump Jn.1 ())) (.jump Jn.1 ())) (.jump Jn.1 ()))
      k) Blocks.nil)
    fun Js => .jump Js.1 (.imm 0#32, ())

private theorem ed_mark_elim_wp (Γ : Env) (Q : Post [.bool]) (X : XPost)
    (hp arenaPtr valuesPtr p : BitVec 64) (sz : BitVec 32) (hL : FullHdr)
    (ext3 : List (BitVec 64)) (vsL : ArrVals) (R : Mem 64 → Prop) (mS : Mem 64)
    (k : Expr Val Cont [.bool]) (hap : hL.arena = arenaPtr) (hvp : hL.values = valuesPtr)
    (hbL : DenseHdrBounds hL) (hflL_len : vsL.flags.length = hL.max_vars.toNat)
    (hvals_len : vsL.values.length = 2 * hL.max_vars.toNat)
    (hbd_p : p.toNat + 3 + sz.toNat ≤ vsL.arena.length)
    (hmS : EdMarkMem hp hL hL ext3 vsL.values vsL.arena vsL.flags vsL R mS)
    (hk : ∀ (flM : List (BitVec 32)) (mM : Mem 64), flM.length = vsL.flags.length →
      EdMarkMem hp hL hL ext3 vsL.values vsL.arena flM vsL R mM → wp Γ Q X k mM) :
    wp Γ Q X (edMarkElimAst hp arenaPtr valuesPtr p sz k) mS := by
  unfold edMarkElimAst
  refine ed_ld_hdr (by decide) hL.slice_flags hmS <|
    ed_ld_hdr (by decide) hL.slice_cur_vars hmS <|
    wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
      (fun st => sz.toNat - st.1.toNat)
      (fun st mM => st.1.toNat ≤ sz.toNat ∧ st.2.length = vsL.flags.length ∧
        EdMarkMem hp hL hL ext3 vsL.values vsL.arena st.2 vsL R mM)
      (fun _ hMLoop => head_wp_jump rfl rfl <|
        hMLoop (0#32, vsL.flags) mS ⟨Nat.zero_le _, rfl, hmS⟩) ?_
  intro _ st mM hst hMLoop
  let mk := st.1; let flM := st.2; have hflM_len := hst.2.1; have hmM := hst.2.2
  refine ed_blocks_here <| ed_jnz_ult rfl rfl (fun hmk_lt => ?_) (fun _ => hk flM mM hflM_len hmM)
  have hmk_ar : p.toNat + 3 + mk.toNat < vsL.arena.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmk_lt (p.toNat + 3)) hbd_p
  have hmk1 := ed_bv32_add1 hmk_lt
  refine ed_ld_ar_add3 (hap ▸ ed_load_r hmM fun h => ed_load_r h fun h1 =>
      ed_load_l h1 (ed_load_arr (t := i32) (by decide) hmk_ar)) <|
    head_wp_lshr_imm rfl rfl <|
    wp_join_state0 (α := List (BitVec 32)) (fun flJ mJ => flJ.length = vsL.flags.length ∧
        EdMarkMem hp hL hL ext3 vsL.values vsL.arena flJ vsL R mJ)
      (fun _ flJ mJ hJ => ed_blocks_here <| head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hMLoop (mk + 1#32, flJ) mJ (hmk1 ▸ ed_sub_succ hmk_lt)
          ⟨hmk1 ▸ Nat.succ_le_of_lt hmk_lt, hJ.1, hJ.2⟩)
      fun _ hMJ => head_wp_zext rfl (by decide) <| ed_jnz_ult rfl rfl (fun hmv_lt => ?_)
        (fun _ => head_wp_jump rfl rfl <| hMJ flM mM ⟨hflM_len, hmM⟩)
  let mv := (vsL.arena[p.toNat + 3 + mk.toNat]'hmk_ar) >>> (1 : Nat)
  have hmv_mv : mv.toNat < hL.max_vars.toNat :=
    Nat.lt_of_lt_of_le (Common.bv32_setWidth64_toNat mv ▸ hmv_lt) hbL.cur_vars_le
  have hmv_val : 2 * mv.toNat < vsL.values.length :=
    hvals_len.symm ▸ Nat.mul_lt_mul_of_pos_left hmv_mv (by decide)
  have hmv_fl : mv.toNat < flM.length := hflM_len.symm ▸ hflL_len.symm ▸ hmv_mv
  have hfl_addr : hL.flags + mv.setWidth 64 * 4#64 = hL.flags + BitVec.ofNat 64 (4 * mv.toNat) :=
    ed_addr4 (Common.bv32_setWidth64_toNat mv)
  refine head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_shl_imm rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (ed_addr8_shl1_u32 valuesPtr mv ▸ hvp ▸
      ed_load_r hmM fun h => ed_load_l h (ed_load_arr (t := i8) (by decide) hmv_val)) <|
    ed_jnz_i8_cmp0 (op := .eq) (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl <| hMJ flM mM ⟨hflM_len, hmM⟩)
  exact head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (hfl_addr ▸ ed_load_r hmM fun h => ed_load_r h fun h1 =>
      ed_load_r h1 fun h2 => ed_load_l h2 (ed_load_arr (t := i32) (by decide) hmv_fl)) <|
    head_wp_or rfl rfl <|
    head_wp_store rfl rfl (hfl_addr ▸ ed_store_r hmM fun h => ed_store_r h fun h1 =>
      ed_store_r h1 fun h2 => ed_store_l h2 (ed_store_arr _ (t := i32) (by decide) hmv_fl))
      fun m1 hm1 => head_wp_jump rfl rfl <| hMJ _ m1 ⟨by rw [List.length_set]; exact hflM_len, hm1⟩

/-! ## 4. Outer Connect Loop AST & WP Proof -/

private def edConnectLoopAst (hp valuesPtr arenaPtr nlits : BitVec 64)
    (Jconn : Cont []) : Expr Val Cont [.bool] :=
  .group (fun (Js_1 : Tup Cont [[i64]]) => Blocks.cons (fun (p_14 : Tup Val [i64]) =>
    .let_ (Op.mk (.add i64) (.var hp, .imm 48#64, ())) fun p_15 =>
    .load i64 (.var p_15.1) fun ld_3 =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p_14.1, .var ld_3, ())) fun p_16 =>
    .jnz (.var p_16.1)
      (.let_ (Op.mk (.mul i64) (.var p_14.1, .imm 4#64, ())) fun p_17 =>
      .let_ (Op.mk (.add i64) (.var arenaPtr, .var p_17.1, ())) fun p_18 =>
      .load i32 (.var p_18.1) fun ld_4 =>
      .let_ (Op.mk (.add i64) (.var p_14.1, .imm 2#64, ())) fun p_19 =>
      .let_ (Op.mk (.mul i64) (.var p_19.1, .imm 4#64, ())) fun p_20 =>
      .let_ (Op.mk (.add i64) (.var arenaPtr, .var p_20.1, ())) fun p_21 =>
      .load i32 (.var p_21.1) fun ld_5 =>
      .group (fun (_ : Tup Cont [[]]) => Blocks.cons (fun (_ : Tup Val []) =>
        .let_ (Op.mk (.trunc 64 32) (.var p_14.1, ())) fun p_23 =>
        .call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next" (.var hp, .var p_23.1, ())
          fun p => .let_ (Op.mk (.zext 32 64) (.var p.1, ())) fun p => .jump Js_1.1 (.var p.1, ()))
        Blocks.nil) fun Js =>
      .let_ (Op.mk (.or i32) (.imm 524288#32, .imm 4194304#32, ())) fun p_22 =>
      .let_ (Op.mk (.and i32) (.var ld_4, .var p_22.1, ())) fun p_23 =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p_23.1, .imm 0#32, ())) fun p_24 =>
      .jnz (.var p_24.1)
        (.let_ (Op.mk (.cmp .uge i32 .bool rfl) (.var ld_5, .imm 3#32, ())) fun p_25 =>
        .jnz (.var p_25.1)
          (.group (fun (_ : Tup Cont [[.bool, i32]]) =>
            Blocks.cons (fun (p_26 : Tup Val [.bool, i32]) =>
            .group (fun (_ : Tup Cont [[i32]]) =>
              Blocks.cons (fun (_ : Tup Val [i32]) => .jump Js.1 ()) Blocks.nil) fun Js_3 =>
            .jnz (.var p_26.1)
              (edMarkElimAst hp arenaPtr valuesPtr p_14.1 ld_5
                (.let_ (Op.mk (.mul i64) (.var p_14.1, .imm 4#64, ())) fun p_27 =>
                .let_ (Op.mk (.add i64) (.var arenaPtr, .var p_27.1, ())) fun p_28 =>
                .let_ (Op.mk (.or i32) (.var ld_4, .imm 524288#32, ())) fun p_29 =>
                .store (.var p_29.1) (.var p_28.1)
                  (.let_ (Op.mk (.add i64) (.var hp, .imm 472#64, ())) fun p_30 =>
                  .load i64 (.var p_30.1) fun ld =>
                  .let_ (Op.mk (.add i64) (.var ld, .imm 3#64, ())) fun p_31 =>
                  .let_ (Op.mk (.zext 32 64) (.var ld_5, ())) fun p_32 =>
                  .let_ (Op.mk (.add i64) (.var p_31.1, .var p_32.1, ())) fun p_33 =>
                  .let_ (Op.mk (.add i64) (.var hp, .imm 472#64, ())) fun p_34 =>
                  .store (.var p_33.1) (.var p_34.1)
                    (.group (fun (_ : Tup Cont [[]]) => Blocks.cons (fun (_ : Tup Val []) =>
                      .jump Js_3.1 (.var p_26.2.1, ())) Blocks.nil) fun Js_4 =>
                    .let_ (Op.mk (.add i64) (.var hp, .imm 488#64, ())) fun p_35 =>
                    .load i64 (.var p_35.1) fun ld =>
                    .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var ld, .imm 0#64, ())) fun p_36 =>
                    .jnz (.var p_36.1)
                      (.let_ (Op.mk (.add i64) (.var hp, .imm 488#64, ())) fun p_37 =>
                      .load i64 (.var p_37.1) fun ld =>
                      .let_ (Op.mk (.sub i64) (.var ld, .imm 1#64, ())) fun p_38 =>
                      .let_ (Op.mk (.add i64) (.var hp, .imm 488#64, ())) fun p =>
                      .store (.var p_38.1) (.var p.1) (.jump Js_4.1 ())) (.jump Js_4.1 ())))))
              (edPushLoopAst hp arenaPtr p_14.1 ld_5 Js_3.1)) Blocks.nil) fun Js_2 =>
            edSatScanAst arenaPtr valuesPtr nlits p_14.1 ld_5 Js_2.1)
          (.jump Js.1 ())) (.jump Js.1 ())) (.jump Jconn ())) Blocks.nil)
    fun Js_1 => .jump Js_1.1 (.imm 0#64, ())

private theorem ed_connect_loop_wp (Γ : Env)
    (hCollect : Γ.Has "kissat_sparse_collect" sparseCollectSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (Q : Post [.bool]) (X : XPost) (hp : BitVec 64) (Jconn : Cont [])
    (h h4 : FullHdr) (F0 : CNF Nat) (F_cur3 : List (List Nat))
    (ext ext3 : List (BitVec 64)) (vs vs4 : ArrVals) (R : Mem 64 → Prop) (m4 : Mem 64)
    (hm6g3 : M6Geom hp ext3) (hm6r3 : M6ExtW2aRel ext ext3)
    (hready4 : EdDenseReady F0 F_cur3 hp h vs ext3 R h4 vs4 m4)
    (hJconn : ∀ hF' vsF mF, EdDenseReady F0 F_cur3 hp h vs ext3 R hF' vsF mF → Jconn () mF)
    (hQ : EdPostQ F0 hp h ext vs R Q) :
    wp Γ Q X (edConnectLoopAst hp h4.values h4.arena (h4.cur_vars <<< (1 : Nat)) Jconn) m4 := by
  let St := BitVec 64 × FullHdr × ArrVals
  let Inv : St → Mem 64 → Prop := fun st ml =>
    EdDenseReady F0 F_cur3 hp h vs ext3 R st.2.1 st.2.2 ml ∧ EdLoopEq h4 st.2.1 ∧
    (st.1.toNat = h4.arena_len.toNat ∨ st.1.toNat ∈ arenaClauseRefs st.2.2.arena h4.arena_len.toNat)
  unfold edConnectLoopAst
  refine wp_while_state1 (α := St) (fun st => st.1) (fun st => h4.arena_len.toNat - st.1.toNat) Inv
    (fun _ hLoop => head_wp_jump rfl rfl <| hLoop (0#64, h4, vs4) m4
      ⟨hready4, ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩, by
        by_cases hz : h4.arena_len.toNat = 0
        · exact Or.inl hz.symm
        · exact Or.inr (arenaClauseRefs_zero_mem hready4.1.2.1.arena (Nat.pos_of_ne_zero hz))⟩) ?_
  intro _ st ml hst hLoop
  let p := st.1; let hL := st.2.1; let vsL := st.2.2
  have hreadyL := hst.1; have heqL := hst.2.1; have hpL := hst.2.2
  have hbL := hreadyL.1.1.1.2; have hlenL := hreadyL.1.1.2.2
  have hwL := hreadyL.1.2.1; have hmL := hreadyL.2.2.2.2
  have har_len : vsL.arena.length = hL.arena_cap.toNat := hlenL .arena (by decide)
  have hvals_len : vsL.values.length = 2 * hL.max_vars.toNat := hlenL .values (by decide)
  have hnlits : (h4.cur_vars <<< (1 : Nat)).toNat = 2 * h4.cur_vars.toNat :=
    Common.bv64_shl1_lt63_toNat
      (heqL.1.2.2 ▸ Nat.lt_of_le_of_lt hbL.cur_vars_le (Nat.lt_trans hbL.max_vars_lt (by decide)))
  refine ed_blocks_here <| ed_ld_hdr (by decide) hL.slice_arena_len hmL <|
    ed_jnz_ult rfl rfl (fun hp_lt => ?_)
      (fun _ => head_wp_jump rfl rfl <| hJconn hL vsL ml hreadyL)
  have hp_mem : p.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat :=
    heqL.1.1.symm ▸ hpL.resolve_left (Nat.ne_of_lt (heqL.1.1 ▸ hp_lt))
  have hpwf := hwL.arena.refs_wf p.toNat hp_mem
  have hbd_p : p.toNat + 3 + arenaClauseSize vsL.arena p.toNat ≤ vsL.arena.length :=
    har_len.symm ▸ Nat.le_trans (Nat.le_trans hpwf.2.2.1 hpwf.2.2.2.1) hbL.arena_len_le
  have hp_ar : p.toNat < vsL.arena.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
      (Nat.le_add_right _ _)) hbd_p
  have hp2_ar : p.toNat + 2 < vsL.arena.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) p.toNat)
      (Nat.le_add_right _ _)) hbd_p
  have hp2_64 : p.toNat + 2 < 2 ^ 64 :=
    Nat.lt_trans hp2_ar (har_len.symm ▸ Nat.lt_trans hbL.arena_cap_lt (by decide))
  let sz := vsL.arena[p.toNat + 2]'hp2_ar
  have hsz_eq : sz.toNat = arenaClauseSize vsL.arena p.toNat := by
    dsimp only [sz]; unfold arenaClauseSize
    rw [List.getElem?_eq_getElem hp2_ar, Option.getD_some]
  refine ed_ld_ar32 rfl (heqL.2.2.2 ▸ ed_load_arena_of_full hp_ar hmL) <| head_wp_add rfl rfl <|
    ed_ld_ar32 (Common.bv64_add2_toNat hp2_64) (heqL.2.2.2 ▸ ed_load_arena_of_full hp2_ar hmL) <|
    wp_join_state0 (α := FullHdr × ArrVals)
      (fun sN mN => EdClauseSt F0 F_cur3 hp h h4 vs ext3 R vsL.arena sN.1 sN.2 mN)
      (fun _ sN mN hN =>
        ed_blocks_here <| head_wp_trunc rfl (by decide) <|
          head_wp_call (vs := (hp, p.setWidth 32, ())) rfl <|
          hNext _ mN _ X (ed_arena_next_pre hN.1 hN.2.1.1.1 hN.2.2 (heqL.1.1 ▸ hp_mem) fun np32 _
            hlt hmem => head_wp_zext rfl (by decide) <| head_wp_jump rfl rfl <|
              hLoop (np32.setWidth 64, sN.1, sN.2) mN hlt ⟨hN.1, hN.2.1, hmem⟩))
      fun _ hAfterClause => head_wp_or rfl rfl <| head_wp_and rfl rfl <|
        ed_jnz_eq rfl rfl (fun _ => ?_)
          (fun _ => head_wp_jump rfl rfl <| hAfterClause (hL, vsL) ml ⟨hreadyL, heqL, rfl⟩)
  refine ed_jnz_uge rfl rfl (fun hsz3 => ?_)
    (fun _ => head_wp_jump rfl rfl <| hAfterClause (hL, vsL) ml ⟨hreadyL, heqL, rfl⟩)
  refine wp_join_state_pure (α := Bool × BitVec 32) (fun s => (s.1, s.2, ())) (fun _ => True) ?_
    (fun Js hSatDone => ed_sat_scan_wp Γ Q X h4.arena h4.values (h4.cur_vars <<< (1 : Nat)) p sz
      Js h4.cur_vars.toNat vsL.arena vsL.values _ ml hnlits
      (hvals_len.symm ▸ heqL.1.2.2 ▸ Nat.mul_le_mul_left 2 hbL.cur_vars_le) (hsz_eq.symm ▸ hbd_p)
      (heqL.2.2.1 ▸ heqL.2.2.2 ▸ ed_scan_arrays_of_full hmL)
      fun xs mS hmS => hmS ▸ hSatDone (xs.1, xs.2.1) trivial)
  intro _ sSat _
  refine ed_blocks_here <| wp_join_state1 (α := BitVec 32 × FullHdr × ArrVals) (fun s => s.1)
    (fun s mN => EdClauseSt F0 F_cur3 hp h h4 vs ext3 R vsL.arena s.2.1 s.2.2 mN)
    (fun _ s mN hN => ed_blocks_here <| head_wp_jump rfl rfl <| hAfterClause s.2 mN hN)
    fun Jp hAfterP => head_wp_jnz rfl (fun _ => ?_) fun _ =>
      ed_push_loop_wp Γ hCollect hPush Q X hp p sz Jp h h4 hL F0 F_cur3 ext ext3 vs vsL R ml
        hm6g3 hm6r3 hreadyL heqL hp_mem hsz3 (hsz_eq.symm ▸ hbd_p)
        (fun kk hN vsN mN hst => hAfterP (kk, hN, vsN) mN hst) hQ
  refine ed_mark_elim_wp Γ Q X hp h4.arena h4.values p sz hL ext3 vsL R ml _
    heqL.2.2.2 heqL.2.2.1 hbL (hlenL .flags (by decide)) hvals_len (hsz_eq.symm ▸ hbd_p)
    (edMarkMem_of_full hmL) fun flM mM hflM_len hmM => ?_
  let ar' := vsL.arena.set p.toNat (vsL.arena[p.toNat]'hp_ar ||| 0x00080000#32)
  let ag' := hL.arena_garbage + 3#64 + sz.setWidth 64
  let h1 := hL.set_arena_garbage ag'
  exact head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_or rfl rfl <|
    head_wp_store rfl rfl (ed_addr4 rfl ▸ heqL.2.2.2 ▸
      ed_store_r hmM fun h => ed_store_r h fun h1 =>
        ed_store_l h1 (ed_store_arr _ (t := i32) (by decide) hp_ar)) fun m1 hm1 =>
    ed_ld_hdr (by decide) hL.slice_arena_garbage hm1 <|
    head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    ed_st_hdr (by decide) hL.slice_arena_garbage (hL.set_arena_garbage_toBytes ag') hm1 rfl
      fun m2 hm2 => wp_join_state0 (α := BitVec 64)
        (fun ni' mG => EdMarkMem hp hL (h1.set_num_irred ni') ext3 vsL.values ar' flM vsL R mG)
        (fun _ ni' mG hmG =>
          have hmg := ed_mark_garb_upd hreadyL hp_mem hp_ar hflM_len hmG
          ed_blocks_here <| head_wp_jump rfl rfl <|
            hAfterP (sSat.2, _, _) mG ⟨hmg.1, heqL, heqL.1.1 ▸ hmg.2⟩)
        fun _ hNi => ed_ld_hdr (by decide) h1.slice_num_irred hm2 <| ed_jnz_ugt rfl rfl
          (fun _ => ed_ld_hdr (by decide) h1.slice_num_irred hm2 <| head_wp_sub rfl rfl <|
            ed_st_hdr (by decide) h1.slice_num_irred
              (h1.set_num_irred_toBytes (h1.num_irred - 1#64)) hm2 rfl fun m3 hm3 =>
              head_wp_jump rfl rfl <| hNi (h1.num_irred - 1#64) m3 hm3)
          fun _ => head_wp_jump rfl rfl <| hNi hL.num_irred m2 hm2

/-! ## 5. Public WP Soundness Proof -/

/-- Unframed small-footprint WP soundness proof for `kissat_enter_dense_mode_opts`. -/
public theorem kissat_enter_dense_mode_opts_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hFlush : Γ.Has "kissat_flush_trail" flushTrailSpec)
    (hCollect : Γ.Has "kissat_sparse_collect" sparseCollectSpec)
    (hFlushBin : Γ.Has "kissat_flush_binary_watches" flushBinaryWatchesSpec)
    (hFlushDedup : Γ.Has "kissat_flush_large_watches_dedup" flushLargeWatchesDedupSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    ∀ a m Q X, enterDenseModeOptsSpec a m Q X →
      Func.wp Γ kissat_enter_dense_mode_opts_body a m Q X := by
  rintro ⟨hp, connect_large, flush_bins, ⟨⟩⟩ m Q X ⟨h, F0, ext, vs, R, hs⟩
  have hs4 := hs.2.2.2.2; have hs8 := hs4.2.2.2.2
  have hm6g0 := hs.1; have hb0 := hs.2.1; have hm6c0 := hs.2.2.1; have hlen0 := hs.2.2.2.1
  have hw0ex := hs4.1; have hwat0 := hs4.2.1
  have hawf0 : EdArenaWf h vs := ⟨hs4.2.2.1, hs4.2.2.2.1, hs8.1⟩
  have hoom0 := hs8.2.1
  have hm0' : EdMem hp h ext vs R m := edMem_of_spec hs8.2.2.1
  have hQ : EdPostQ F0 hp h ext vs R Q := ed_postQ_of_spec hs8.2.2.2
  obtain ⟨F_cur0, hw0⟩ := hw0ex
  dsimp only [Func.wp, kissat_enter_dense_mode_opts_body]
  refine wp_join_state0 (α := FullHdr × ArrVals)
    (fun s1 m1 => EdPreOk F0 hp h ext vs R s1.1 ext s1.2 m1 ∧
      (s1.1.dense_mode ≠ 0#64 → s1.1.oom = 0#64)) ?_
    (fun _ hAfterBt => ed_ld_hdr (by decide) h.slice_cur_level hm0' <| ed_jnz_ne rfl rfl
      (fun hcl_ne => head_wp_call (vs := (hp, 0#64, ())) rfl <| hBt _ m _ X
        ⟨h, F0, F_cur0, vs, array64 (hp - 2304#64) ext ⋆ R, hb0, hlen0, hw0, hwat0, rfl, hcl_ne,
         edMem_to_emp_frame hm0',
         fun h1 vs1 m1 hfr1 hb1 hlen1 hw1 hwat1 hl01 hdm1 hoom1 hfl1 hal1 hfred1 har1 hll1 hgu1
             hlm1 hm1 => head_wp_jump rfl rfl <| hAfterBt (h1, vs1) m1
           ⟨⟨⟨⟨hm6g0, m6ExtW2aRel_refl ext⟩, ⟨⟨⟨hfr1, hb1⟩,
              ⟨ed_m6cap_of_cfg hm6c0 hfr1.cfg, hlen1⟩⟩, ⟨F_cur0, hw1⟩⟩⟩,
            ⟨⟨hwat1, ed_arenaWf_of_eq hal1 hfred1 har1 hll1 hawf0⟩,
             ⟨⟨⟨hfl1.symm ▸ Nat.le_refl _, hl01⟩, hgu1, ed_litMark_comp hfr1.cfg hlm1 id⟩,
              edMem_from_emp_frame hm1⟩⟩⟩,
            hdm1.symm ▸ hoom1.symm ▸ hoom0⟩⟩)
      fun hcl0 => head_wp_jump rfl rfl <| hAfterBt (h, vs) m
        ⟨⟨⟨⟨hm6g0, m6ExtW2aRel_refl ext⟩, ⟨⟨⟨DenseHdrFrame.refl h, hb0⟩, ⟨hm6c0, hlen0⟩⟩,
          ⟨F_cur0, hw0⟩⟩⟩,
         ⟨⟨hwat0, hawf0⟩, ⟨⟨⟨Nat.le_refl _, hcl0⟩, ⟨rfl, id⟩⟩, hm0'⟩⟩⟩, hoom0⟩)
  intro _ s1 m1 hs1
  let h1 := s1.1; let vs1 := s1.2; have hpre1 := hs1.1; have hoom1 := hs1.2
  have hcore1 := hpre1.1.2.1; have hawf1 := hpre1.2.1.2; have hmeta1 := hpre1.2.2.1
  refine ed_blocks_here <| ed_entry_checks hpre1.2.2.2
    (fun hoom_ne => ed_postQ_of_pre hQ hpre1 Bool.noConfusion
      (fun _ => by by_cases hdm : h1.dense_mode = 0#64; exact hdm; exact absurd (hoom1 hdm) hoom_ne)
      (fun _ hoom1' => absurd hoom1' hoom_ne))
    (fun _ hdm_ne => ed_postQ_of_pre hQ hpre1 (fun _ => hdm_ne) Bool.noConfusion Bool.noConfusion)
    fun hoom_z hdm1 Q' hK => hFlush _ m1 Q' X ⟨h1, F0, ext, vs1, R, hpre1.1.1.1, hcore1.1.2,
      hcore1.2.1, hcore1.2.2, hpre1.1.2.2, hpre1.2.1.1 hoom_z, hawf1.1, hawf1.2.1, hawf1.2.2,
      hmeta1.1.2, hdm1, ed_emp_intro hp h1 (edMem_to_spec hpre1.2.2.2), ?_⟩
  intro fr1 h2 ext2 vs2 m2 hm6g2 hm6r2 hfr2 hb2 hlen2 hw2 hwat2 hnd2 hll2 hfrok2
    hl02 hdm2 hfl2 hgu2 hlm2 hm2_raw
  have hm2 : EdMem hp h2 ext2 vs2 R m2 := edMem_of_spec (ed_emp_elim hp h2 hm2_raw)
  have hfr02 := hcore1.1.1.trans hfr2
  have hm6c2 := ed_m6cap_of_cfg hcore1.2.1 hfr2.cfg
  have hfl02 : h2.fuel.toNat ≤ h.fuel.toNat := Nat.le_trans hfl2 hmeta1.1.1
  have hgu02 : vs2.glue_used[23]? = vs.glue_used[23]? := hgu2.trans hmeta1.2.1
  have hlm02 := ed_litMark_comp hfr2.cfg hlm2 hmeta1.2.2
  refine hK (fr1, ()) m2 (fun _ => hQ false h2 ext2 vs2 m2 hm6g2 hm6r2 hfr02 hb2 hlen2 hnd2 hll2
    hfrok2 hfl02 hl02 hw2 Bool.noConfusion (fun _ => hdm2) (fun _ _ => hwat2)
    hgu02 hlm02 hm2) fun _ => hw2.elim fun F_cur2 hw2' => ?_
  refine wp_join_state0 (α := FullHdr × ArrVals)
    (fun s3 m3 => EdDenseReady F0 F_cur2 hp h vs ext2 R s3.1 s3.2 m3) ?_
    fun _ hAfterFl => head_wp_jnz rfl
      (fun _ => head_wp_call (vs := (hp, ())) rfl <| hFlushBin _ m2 _ X
        ⟨h2, F0, F_cur2, vs2, array64 (hp - 2304#64) ext2 ⋆ R, hb2, hlen2, hw2', hwat2, hl02,
         hdm2, edMem_to_emp_frame hm2,
         fun h3 vs3 m3 hfr3 hb3 hlen3 hw3 hdw3 hl03 hdm3 hfl3 hal3 hfred3 har3 hll3' hgu3 hlm3
             hm3 => head_wp_jump rfl rfl <| hAfterFl (h3, vs3) m3
           ⟨⟨⟨⟨hfr02.trans hfr3, hb3⟩, ⟨ed_m6cap_of_cfg hm6c2 hfr3.cfg, hlen3⟩⟩, hw3, hdw3⟩,
            ⟨ed_arenaWf_of_eq hal3 hfred3 har3 hll3' ⟨hnd2, hll2, hfrok2⟩,
             ⟨⟨hfl3.symm ▸ hfl02, hl03⟩, hgu3.trans hgu02, ed_litMark_comp hfr3.cfg hlm3 hlm02⟩,
             hdm3, edMem_from_emp_frame hm3⟩⟩⟩)
      (fun _ => head_wp_call (vs := (hp, ())) rfl <| hFlushDedup _ m2 _ X
        (ed_flush_dedup_pre (X := X) hfr02 hb2 hm6c2 hlen2 hw2' ⟨hnd2, hll2, hfrok2⟩
          ⟨⟨hfl02, hl02⟩, hgu02, hlm02⟩ hdm2 hm2
          fun h3 vs3 m3 hr3 => hAfterFl (h3, vs3) m3 hr3))
  intro _ s3 m3 hready3
  refine ed_blocks_here <| wp_join_state0 (α := FullHdr × ArrVals)
    (fun sF mF => EdDenseReady F0 F_cur2 hp h vs ext2 R sF.1 sF.2 mF) ?_
    fun Jconn hConnDone => head_wp_jnz rfl
      (fun _ => ed_connect_prelude hready3.2.2.2.2 <|
        ed_connect_loop_wp Γ hCollect hPush hNext Q X hp Jconn h s3.1 F0 F_cur2 ext ext2
          vs s3.2 R m3 hm6g2 hm6r2 hready3 (fun hF' vsF mF hr => hConnDone (hF', vsF) mF hr) hQ)
      fun _ => head_wp_jump rfl rfl <| hConnDone s3 m3 hready3
  intro _ sF mF hreadyF
  let hF' := sF.1; let vsF := sF.2
  have hcoreF := hreadyF.1.1; have hwF := hreadyF.1.2.1; have hdwF := hreadyF.1.2.2
  have hawfF := hreadyF.2.1; have hmetaF := hreadyF.2.2.1; have hmF := hreadyF.2.2.2.2
  refine ed_blocks_here <|
    ed_st_hdr (by decide) hF'.slice_dense_mode (hF'.set_dense_mode_toBytes 1#64) hmF rfl
    fun mD hmD => head_wp_ret rfl ?_
  let hD := hF'.set_dense_mode 1#64
  have hmwD : ModeWatchesInv F_cur2 hD.cur_vars.toNat hD.arena_len.toNat hD.wlen.toNat
      hD.dense_mode vsF.arena vsF.watch_vec vsF.watch_stk := by
    change (if (1#64 : BitVec 64) = 0#64 then WatchesInv F_cur2 hD.cur_vars.toNat hD.arena_len.toNat
        hD.wlen.toNat vsF.arena vsF.watch_vec vsF.watch_stk
      else DenseWatchesInv F_cur2 hD.cur_vars.toNat hD.arena_len.toNat hD.wlen.toNat
        vsF.arena vsF.watch_vec vsF.watch_stk)
    simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]; exact hdwF
  exact hQ true hD ext2 vsF mD hm6g2 hm6r2
    (hcoreF.1.1.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) { hcoreF.1.2 with } hcoreF.2.2
    hawfF.1 hawfF.2.1 hawfF.2.2 hmetaF.1.1 hmetaF.1.2 ⟨F_cur2, { hwF with watches := hmwD }⟩
    (fun _ => by change (1#64 : BitVec 64) ≠ 0#64; decide)
    Bool.noConfusion Bool.noConfusion hmetaF.2.1 hmetaF.2.2
    (edMem_congr_hdr (h := hF') (h' := hD) rfl hmD)

end LeanQbe.T.Examples.Kissat.Proofs.Dense
