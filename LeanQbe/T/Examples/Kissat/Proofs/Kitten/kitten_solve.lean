/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Base
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Solve
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2SolvePrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalcExt.SubExprSyntax
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kitten_solve` (`Proofs.Kitten.kitten_solve`)

Certifies `kitten_solve_full_wp` (`KittenSolveFullPre`/`KittenSolveFullPost`) and
`kitten_solve_full_wp_spec` (`kittenSolveFullSpec`) against `Src.Kitten.kitten_solve_body`
using pure `O(1)` `FC.Head` + `MemLemmas` + `ControlComb`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC.Ext FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 0. Pure Arithmetic, Opaque Views, Separation & `FC.Head` Micro-Kit -/

private theorem ks_z64_eq (x : BitVec 32) : BitVec.ofNat 64 x.toNat = x.setWidth 64 :=
  BitVec.eq_of_toNat_eq <| by
    have hx : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]
private theorem ks_addr4 (b : BitVec 64) {x : BitVec 32} {i : Nat} (hi : x.toNat = i) :
    b + x.setWidth 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * i) := by
  subst hi; congr 1; rw [← ks_z64_eq]
  change BitVec.ofNat 64 x.toNat * 4#64 = BitVec.ofNat 64 (4 * x.toNat)
  rw [BitVec.ofNat_mul, BitVec.mul_comm]
private theorem ks_addr1 (b : BitVec 64) {x : BitVec 32} {i : Nat} (hi : x.toNat = i) :
    b + x.setWidth 64 = b + BitVec.ofNat 64 (i8.bytes * i) := by
  subst hi; congr 1; rw [← ks_z64_eq]; exact congrArg (BitVec.ofNat 64) (Nat.one_mul _).symm
private theorem ks_add1_32 {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem ks_sub1_64 {x : BitVec 64} (h : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  have h1 : (1#64 : BitVec 64).toNat ≤ x.toNat := h
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)]; rfl
private theorem ks_bv32_ne0 {x : BitVec 32} (h : 0 < x.toNat) : x ≠ 0#32 :=
  fun hz => Nat.ne_of_gt h (by rw [hz]; rfl)
private theorem ks_bv32_pos {x : BitVec 32} (h : x ≠ 0#32) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)
private theorem ks_ne_ff_of_lt {x : BitVec 32} {n : Nat} (hx : x.toNat < n)
    (hn : n ≤ (0xFFFFFFFF#32 : BitVec 32).toNat) : x ≠ 0xFFFFFFFF#32 :=
  fun h => Nat.lt_irrefl _ (h ▸ Nat.lt_of_lt_of_le hx hn)
private theorem ks_div2_lt {a b : Nat} (h : a < 2 * b) : a / 2 < b :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (Nat.mul_comm 2 b ▸ h)
private theorem ks_and1_lt2 (x : BitVec 32) : (x &&& 1#32).toNat < 2 := by
  rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  exact Nat.mod_lt _ (by decide)
private theorem ks_2mul_xor1 (n : Nat) : 2 * n + 1 = (2 * n) ^^^ 1 := by
  rcases k1_nat_xor1_cases (2 * n) with ⟨_, hx⟩ | ⟨hm, _⟩
  · exact hx.symm
  · rw [Nat.mul_mod_right] at hm; exact absurd hm (by decide)
private theorem ks_2mul_succ_lt {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b := by
  have h1 : 2 * (a + 1) ≤ 2 * b := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h)
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * a + 1)) h1
private theorem ks_u8_eq_sw32 (b : BitVec 8) (c : BitVec 32) :
    (b.setWidth 32 == (c.setWidth 8).setWidth 32) = true ↔ b = c.setWidth 8 := by
  rw [beq_iff_eq]; constructor
  · intro h; apply BitVec.eq_of_toNat_eq; have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide)),
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (c.setWidth 8).isLt (by decide))] at h1
    exact h1
  · intro h; rw [h]
private theorem ks_hdr_lt32 {ks : KittenState} (hkh : (kittenHdrWords ks).length = 32)
    {i : Nat} (hi : i < 32) : i < (kittenHdrWords ks).length := hkh.symm ▸ hi

private def ksSetLvl (ks : KittenState) (v : BitVec 32) : KittenState := { ks with lvl := v }
private def ksSetStatus (ks : KittenState) (v : BitVec 32) : KittenState := { ks with status := v }
private def ksSetQsearch (ks : KittenState) (v : BitVec 32) : KittenState :=
  { ks with qsearch := v }
private def ksSetIncons (ks : KittenState) (v : BitVec 32) : KittenState := { ks with incons := v }
private def ksSetFailCid (ks : KittenState) (v : BitVec 32) : KittenState :=
  { ks with hdrTail := ks.hdrTail.set 1 v }

private def K2SMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  K2SolveMem E kPtr ks h hp R m

private def K2Fin (E : KittenSub) (P : (Nat → Bool) → Prop) (ks0 : KittenState)
    (kPtr : BitVec 64) (h : FullHdr) (hp : BitVec 64) (Rtail : Mem 64 → Prop)
    (Q : Post [i64]) : Prop :=
  ∀ (r fuel' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
    KittenInv E.cap P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
    fuel'.toNat ≤ h.fuel.toNat → K2SolveFrame E.cap ks0 ks' →
    (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
    (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32 → r = 20#64) →
    (r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks')).Sat β) →
    K2SMem E kPtr ks' (h.set_fuel fuel') hp Rtail m' → Q (r, ()) m'

private def K2LoopIh (E : KittenSub) (P : (Nat → Bool) → Prop) (ks0 : KittenState)
    (kPtr : BitVec 64) (h : FullHdr) (hp : BitVec 64) (Rtail : Mem 64 → Prop)
    (fuel_m : BitVec 64) (Jm : Cont [i32, i64]) : Prop :=
  ∀ (st' : BitVec 32 × KittenState × BitVec 64) (m'' : Mem 64),
    st'.2.2.toNat < fuel_m.toNat →
    (st'.2.2.toNat ≤ h.fuel.toNat ∧ K2SolveLoopInv E.cap P ks0 st'.2.1 st'.1 ∧
      K2SMem E kPtr st'.2.1 h hp Rtail m'') → Jm (st'.1, st'.2.2, ()) m''

private def K2PickOk (km : KittenState) (p : BitVec 32) : Prop :=
  p = 0xFFFFFFFF#32 ∨ (p.toNat < km.nv.toNat ∧ km.vals[2 * p.toNat]?.getD 0#8 = 0#8)

private def K2DecStepPost (E : KittenSub) (P : (Nat → Bool) → Prop) (ks0 ks' : KittenState) :
    Prop :=
  KittenInv E.cap P ks' ∧ KittenTrailSynced ks' ∧ K2SolveFrame E.cap ks0 ks' ∧
  K2LvlUpper ks' ∧
  (0 < ks'.lvl.toNat → ∃ i < ks'.trl_end.toNat,
    (ks'.lvlArr[(ks'.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = ks'.lvl.toNat) ∧
  K2AssumpBelow ks' ∧ K2FreeDecLate ks'

private theorem ks_to_raw {E kPtr ks h hp R m} (hm : K2SMem E kPtr ks h hp R m) :
    (kittenMem E kPtr ks ⋆ (Eq (h.At hp) ⋆ R)) m := by rw [kittenMem_eq_solve]; exact hm
private theorem ks_of_raw {E kPtr ks h hp R m}
    (hm : (kittenMem E kPtr ks ⋆ (Eq (h.At hp) ⋆ R)) m) : K2SMem E kPtr ks h hp R m := by
  change K2SolveMem E kPtr ks h hp R m; rw [← kittenMem_eq_solve]; exact hm

private theorem ks_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; loadVal_frame hm (hl hp)
private theorem ks_ld_r {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  ks_ld_l (sep_comm P Q ▸ h) hl
private theorem ks_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; let ⟨hok, hp'⟩ := hs hp
  ⟨storeOk_frame hm hok, sep_eq_subst hp' (storeMem_frame hm hok v)⟩
private theorem ks_st_r {P Q Q' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, Q m1 → storeOk m1 t a ∧ Q' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ Q') (storeMem m t a v) :=
  let ⟨hok, h'⟩ := ks_st_l (sep_comm P Q ▸ h) hs; ⟨hok, sep_comm Q' P ▸ h'⟩

private theorem ks_hdr_ld_base {hp val : BitVec 64} {h : FullHdr} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h.At hp = m1) : loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m1 := hh
  rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem ks_hdr_st_base {hp v0 v : BitVec 64} {h h1 : FullHdr} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h.At hp = m1) : storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h1.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h
  have hsp := FC.bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m1 := hh
  rw [hsp] at hm1; have hr := store_cell64 v hm1
  refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hu, FC.bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]
  exact hr.2

section MemOps
variable {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
variable {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}

private theorem ks_ld_hdr {i : Nat} (hi : i < (kittenHdrWords ks).length)
    (hm : K2SMem E kPtr ks h hp R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * i)) = some ((kittenHdrWords ks)[i]'hi) :=
  loadVal_array (by decide) hi hm
private theorem ks_st_lvl (v : BitVec 32) (hkh : (kittenHdrWords ks).length = 32)
    (hm : K2SMem E kPtr ks h hp R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 2)) ∧
    K2SMem E kPtr (ksSetLvl ks v) h hp R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 2)) v) :=
  store_array (t := i32) v (by decide) (ks_hdr_lt32 hkh (by decide)) hm
private theorem ks_st_incons (v : BitVec 32) (hkh : (kittenHdrWords ks).length = 32)
    (hm : K2SMem E kPtr ks h hp R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 6)) ∧
    K2SMem E kPtr (ksSetIncons ks v) h hp R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 6)) v) :=
  store_array (t := i32) v (by decide) (ks_hdr_lt32 hkh (by decide)) hm
private theorem ks_st_qsearch (v : BitVec 32) (hkh : (kittenHdrWords ks).length = 32)
    (hm : K2SMem E kPtr ks h hp R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 9)) ∧
    K2SMem E kPtr (ksSetQsearch ks v) h hp R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 9)) v) :=
  store_array (t := i32) v (by decide) (ks_hdr_lt32 hkh (by decide)) hm
private theorem ks_st_status (v : BitVec 32) (hkh : (kittenHdrWords ks).length = 32)
    (hm : K2SMem E kPtr ks h hp R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 18)) ∧
    K2SMem E kPtr (ksSetStatus ks v) h hp R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 18)) v) :=
  store_array (t := i32) v (by decide) (ks_hdr_lt32 hkh (by decide)) hm
private theorem ks_st_fail_cid (v : BitVec 32) (hkh : (kittenHdrWords ks).length = 32)
    (hm : K2SMem E kPtr ks h hp R m) :
    storeOk m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 26)) ∧
    K2SMem E kPtr (ksSetFailCid ks v) h hp R
      (storeMem m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 26)) v) :=
  store_array (t := i32) v (by decide) (ks_hdr_lt32 hkh (by decide)) hm
private theorem ks_ld_qprev {i : Nat} (hi : i < ks.qprev.length) (hm : K2SMem E kPtr ks h hp R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oQPrev) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.qprev[i]'hi) := ks_ld_r hm fun h1 => loadVal_array (by decide) hi h1
private theorem ks_ld_flags {i : Nat} (hi : i < ks.flags.length) (hm : K2SMem E kPtr ks h hp R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oFlags) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.flags[i]'hi) :=
  ks_ld_r hm fun h1 => ks_ld_r h1 fun h2 => loadVal_array (by decide) hi h2
private theorem ks_ld_assump {i : Nat} (hi : i < ks.assump.length)
    (hm : K2SMem E kPtr ks h hp R m) :
    loadVal m i32 (kPtr + BitVec.ofNat 64 (4 * E.oAssump) + BitVec.ofNat 64 (i32.bytes * i)) =
      some (ks.assump[i]'hi) :=
  ks_ld_r hm fun h1 => ks_ld_r h1 fun h2 => ks_ld_r h2 fun h3 => loadVal_array (by decide) hi h3
private theorem ks_ld_vals {i : Nat} (hi : i < ks.vals.length) (hm : K2SMem E kPtr ks h hp R m) :
    loadVal m i8 (kPtr + BitVec.ofNat 64 (4 * E.oVals) + BitVec.ofNat 64 (i8.bytes * i)) =
      some (ks.vals[i]'hi) :=
  ks_ld_r hm fun h1 => ks_ld_r h1 fun h2 => ks_ld_r h2 fun h3 => ks_ld_r h3 fun h4 =>
    loadVal_array (by decide) hi h4
private theorem ks_ld_fuel (hm : K2SMem E kPtr ks h hp R m) :
    loadVal m i64 (hp + BitVec.ofNat 64 168) = some h.fuel :=
  ks_ld_r hm fun h1 => ks_ld_r h1 fun h2 => ks_ld_r h2 fun h3 => ks_ld_r h3 fun h4 =>
    ks_ld_r h4 fun h5 => ks_ld_l h5 (ks_hdr_ld_base (by decide) h.slice_fuel)
private theorem ks_st_fuel (fl' : BitVec 64) (hm : K2SMem E kPtr ks h hp R m) :
    storeOk m i64 (hp + BitVec.ofNat 64 168) ∧
    K2SMem E kPtr ks (h.set_fuel fl') hp R
      (storeMem m i64 (hp + BitVec.ofNat 64 168) fl') :=
  ks_st_r hm fun h1 => ks_st_r h1 fun h2 => ks_st_r h2 fun h3 => ks_st_r h3 fun h4 =>
    ks_st_r h4 fun h5 => ks_st_l h5
      (ks_hdr_st_base (h1 := h.set_fuel fl') (by decide) h.slice_fuel (h.set_fuel_toBytes fl'))
end MemOps

section HeadComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem ks_wp_addr4 {base : BitVec 64} {idx : Arg Val i32} {i : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs} (hi : idx.val.toNat = i)
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (i32.bytes * i), ())) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ks_addr4 base hi ▸ hk
private theorem ks_wp_ld32 {base : BitVec 64} {idx : Arg Val i32} {i : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont rs}
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hi : idx.val.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 => .load i32 (.var p3.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load (ks_addr4 base hi) hl hk
private theorem ks_wp_st32_at {a : BitVec 64} {val : Arg Val i32} {vv : BitVec 32}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs} (hv : val.val = vv)
    (hs : storeOk m i32 a ∧ P (storeMem m i32 a vv)) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) val (.var a) k) m := ⟨hs.1, hk _ (hv ▸ hs.2)⟩
private theorem ks_wp_st32 {base : BitVec 64} {idx val : Arg Val i32} {i : Nat} {vv : BitVec 32}
    {P : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hs : storeOk m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) ∧
      P (storeMem m i32 (base + BitVec.ofNat 64 (i32.bytes * i)) vv))
    (hi : idx.val.toNat = i) (hv : val.val = vv) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ fun p3 =>
      .store (t := i32) val (.var p3.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ⟨ks_addr4 base hi ▸ hs.1, hk _ (hv ▸ ks_addr4 base hi ▸ hs.2)⟩
private theorem ks_wp_inc_lvl {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hkh : (kittenHdrWords ks).length = 32) (hm : K2SMem E kPtr ks h hp R m)
    (hk : ∀ m', K2SMem E kPtr (ksSetLvl ks (ks.lvl + 1#32)) h hp R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.imm 2, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var kPtr, .var p2.1, ())⟩ fun p3 =>
      .let_ ⟨.zext 32 64, (.imm 2, ())⟩ fun p4 =>
      .let_ ⟨.mul i64, (.var p4.1, .imm 4, ())⟩ fun p5 =>
      .let_ ⟨.add i64, (.var kPtr, .var p5.1, ())⟩ fun p6 =>
      .load i32 (.var p6.1) fun ld =>
      .let_ ⟨.add i32, (.var ld, .imm 1, ())⟩ fun p7 =>
      .store (t := i32) (.var p7.1) (.var p3.1) k) m :=
  ks_wp_addr4 rfl <| ks_wp_ld32 (ks_ld_hdr (i := 2) (ks_hdr_lt32 hkh (by decide)) hm) rfl <|
    head_wp_add rfl rfl <| ks_wp_st32_at rfl (ks_st_lvl (ks.lvl + 1#32) hkh hm) hk
private theorem ks_wp_ld8 {base : BitVec 64} {idx : Arg Val i32} {i : Nat} {v : BitVec 8}
    {k : Val i8 → Expr Val Cont rs}
    (hl : loadVal m i8 (base + BitVec.ofNat 64 (i8.bytes * i)) = some v)
    (hi : idx.val.toNat = i) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, .var p1.1, ())⟩ fun p2 => .load i8 (.var p2.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_load (ks_addr1 base hi) hl hk
private theorem ks_wp_ld_fhdr {hp val : BitVec 64} {h : FullHdr} {P R : Mem 64 → Prop}
    {off : Nat} {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ P ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <|
    head_wp_load rfl (ks_ld_l hm fun a => ks_ld_l a (ks_hdr_ld_base hoff hs)) hk
private theorem ks_wp_ld_fuel {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hm : K2SMem E kPtr ks h hp R m) (hk : wp Γ Q X (k h.fuel) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm 168, ())⟩ fun p => .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (ks_ld_fuel hm) hk
private theorem ks_wp_st_fuel {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {fl' : BitVec 64} {k : Expr Val Cont rs}
    (hm : K2SMem E kPtr ks h hp R m)
    (hk : ∀ m', K2SMem E kPtr ks (h.set_fuel fl') hp R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm 168, ())⟩ fun p =>
      .store (t := i64) (.var fl') (.var p.1) k) m :=
  head_wp_add rfl rfl <| let hs := ks_st_fuel fl' hm; ⟨hs.1, hk _ hs.2⟩
private theorem ks_wp_ptr_step {base res : BitVec 64} {idx : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (heq : base + idx.val.setWidth 64 * 4#64 = res) (hk : wp Γ Q X (k (res, ())) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <| heq ▸ hk
private theorem ks_wp_ptr_add {base res : BitVec 64} {a b : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (heq : base + (a.val + b.val).setWidth 64 * 4#64 = res) (hk : wp Γ Q X (k (res, ())) m) :
    wp Γ Q X (.let_ ⟨.add i32, (a, b, ())⟩ fun p0 =>
      .let_ ⟨.zext 32 64, (.var p0.1, ())⟩ fun p1 =>
      .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
      .let_ ⟨.add i64, (.var base, .var p2.1, ())⟩ k) m :=
  head_wp_add rfl rfl <| ks_wp_ptr_step heq hk
private theorem ks_wp_ptr_lin {base res : BitVec 64} {c a b : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (heq : base + (c.val + a.val * b.val).setWidth 64 * 4#64 = res)
    (hk : wp Γ Q X (k (res, ())) m) :
    wp Γ Q X (.let_ ⟨.mul i32, (a, b, ())⟩ fun pm =>
      .let_ ⟨.add i32, (c, .var pm.1, ())⟩ fun pa =>
      .let_ ⟨.zext 32 64, (.var pa.1, ())⟩ fun pz =>
      .let_ ⟨.mul i64, (.var pz.1, .imm 4, ())⟩ fun p4 =>
      .let_ ⟨.add i64, (.var base, .var p4.1, ())⟩ k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| ks_wp_ptr_step heq hk
private theorem ks_wp_ptr_cloff {base res : BitVec 64} {mv mc : BitVec 32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (heq : base + (32#32 + 12#32 * mv + (mv >>> (1 : Nat)) + (mc <<< (2 : Nat))).setWidth 64 *
      4#64 = res)
    (hk : wp Γ Q X (k (res, ())) m) :
    wp Γ Q X (.let_ ⟨.mul i32, (.imm 12, .var mv, ())⟩ fun p0 =>
      .let_ ⟨.add i32, (.imm 32, .var p0.1, ())⟩ fun p1 =>
      .let_ ⟨.lshr i32, (.var mv, .imm 1, ())⟩ fun p2 =>
      .let_ ⟨.add i32, (.var p1.1, .var p2.1, ())⟩ fun p3 =>
      .let_ ⟨.shl i32, (.var mc, .imm 2, ())⟩ fun p4 =>
      .let_ ⟨.add i32, (.var p3.1, .var p4.1, ())⟩ fun p5 =>
      .let_ ⟨.zext 32 64, (.var p5.1, ())⟩ fun p6 =>
      .let_ ⟨.mul i64, (.var p6.1, .imm 4, ())⟩ fun p7 =>
      .let_ ⟨.add i64, (.var base, .var p7.1, ())⟩ k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_lshr_imm (c := 1) rfl (by decide) <|
  head_wp_add rfl rfl <| head_wp_shl_imm (c := 2) rfl (by decide) <| head_wp_add rfl rfl <|
  ks_wp_ptr_step heq hk
private theorem ks_wp_ptr_shl_step {base res : BitVec 64} {a : Arg Val i32} {s : BitVec 32}
    {c : Nat} {k : Tup Val [i64] → Expr Val Cont rs} (hc : s.toNat % 32 = c)
    (heq : base + (a.val <<< c).setWidth 64 * 4#64 = res) (hk : wp Γ Q X (k (res, ())) m) :
    wp Γ Q X (.let_ ⟨.shl i32, (a, .imm s, ())⟩ fun ps =>
      .let_ ⟨.zext 32 64, (.var ps.1, ())⟩ fun pz =>
      .let_ ⟨.mul i64, (.var pz.1, .imm 4, ())⟩ fun p4 =>
      .let_ ⟨.add i64, (.var base, .var p4.1, ())⟩ k) m :=
  head_wp_shl_imm rfl hc <| ks_wp_ptr_step heq hk
private theorem ks_wp_ptr_mul_step {base res : BitVec 64} {a b : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (heq : base + (a.val * b.val).setWidth 64 * 4#64 = res) (hk : wp Γ Q X (k (res, ())) m) :
    wp Γ Q X (.let_ ⟨.mul i32, (a, b, ())⟩ fun pm =>
      .let_ ⟨.zext 32 64, (.var pm.1, ())⟩ fun pz =>
      .let_ ⟨.mul i64, (.var pz.1, .imm 4, ())⟩ fun p4 =>
      .let_ ⟨.add i64, (.var base, .var p4.1, ())⟩ k) m :=
  head_wp_mul rfl rfl <| ks_wp_ptr_step heq hk
private theorem ks_jnz_eq {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem ks_jnz_ne {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem ks_jnz_ult {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ks_jnz_ugt {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ks_jnz_uge {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem ks_u8_jnz_eq {b : BitVec 8} {c : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (hT : b = c.setWidth 8 → wp Γ Q X e₁ m) (hF : b ≠ c.setWidth 8 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.trunc 32 8, (.imm c, ())⟩ fun p1 =>
      .let_ ⟨.zext 8 32, (.var b, ())⟩ fun p2 =>
      .let_ ⟨.zext 8 32, (.var p1.1, ())⟩ fun p3 =>
      .let_ ⟨.cmp .eq i32 .bool rfl, (.var p2.1, .var p3.1, ())⟩ fun p4 =>
      .jnz (.var p4.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
      (fun ht => hT ((ks_u8_eq_sw32 b c).mp ht))
      (fun hf => hF fun heq => Bool.false_ne_true (hf.symm.trans ((ks_u8_eq_sw32 b c).mpr heq)))

end HeadComb

/-! ## 1. Extracted Entry, Pick-Loop & Branch WP Lemmas -/

private theorem k2_assign_lvl_inc_pre {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks) (hup : K2LvlUpper ks) :
    let ks_l := ksSetLvl ks (ks.lvl + 1#32)
    KittenInv E.cap P ks_l ∧ KittenTrailSynced ks_l ∧ ks_l.lvl ≠ 0#32 ∧
    (∀ i < ks_l.trl_end.toNat,
      ks_l.lvlArr[(ks_l.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 ≠ ks_l.lvl) := by
  intro ks_l
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hmE := (kittenSub_effV_bounds hE).2.1
  have hle_te := k2_lvl_le_nassump_add_trl_end hinv hup
  have hte_eff : ks.trl_end.toNat ≤ E.effV := Nat.le_trans hinv.assign.trl_end_le hcl.nv_le
  have hlvl_bd : ks.lvl.toNat + 1 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.le_trans hle_te
      (Nat.add_le_add (Nat.le_trans hcl.nassump_le hmE) (Nat.le_trans hte_eff hmE)))) (by decide)
  have hlvl1 : (ks.lvl + 1#32).toNat = ks.lvl.toNat + 1 := ks_add1_32 hlvl_bd
  have hne0 : ks.lvl + 1#32 ≠ 0#32 := ks_bv32_ne0 (hlvl1 ▸ Nat.succ_pos _)
  have hinv_l := k2_inv_set_lvl hinv (ks.lvl + 1#32) fun w hw => by
    change (ks.lvlArr[w]?.getD 0#32).toNat ≤ (ks.lvl + 1#32).toNat
    rw [hlvl1]; exact Nat.le_trans (hinv.assign.trl_lvl_le w hw) (Nat.le_succ _)
  refine ⟨hinv_l, kittenTrailSynced_cast hsync, hne0, fun i hi heq => ?_⟩
  have hte_l : ks.trl_end.toNat ≤ ks.trl.length := hsh.trl_len.symm ▸ hte_eff
  have hli := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hi hte_l)
  have hle := hinv.assign.trl_lvl_le ((ks.trl[i]?.getD 0#32).toNat / 2) (ks_div2_lt hli)
  have hcon := congrArg BitVec.toNat heq; dsimp only [ks_l, ksSetLvl] at hcon; rw [hlvl1] at hcon
  exact Nat.ne_of_lt (Nat.lt_succ_of_le hle) hcon

private theorem k2_maxv_spec_elim {cap : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h : Q (BitVec.ofNat 64 (kittenMaxVars cap.toNat), ()) m) :
    kittenMaxVarsSpec (cap, ()) m Q X := h

private c0_subexpr_slice! k2sEntrySub from kitten_solve_body at []
  cut [cont at [to_jnz, jnzF, to_group]]

private theorem k2s_entry_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {P : (Nat → Bool) → Prop} {h : FullHdr} {hp : BitVec 64}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Val i64 → Val i32 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i32 →
      Expr Val Cont [i64]}
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hpre : KittenSolveFullPre P h scr)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hCont :
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks0 := kittenStateOfScratch L scr
      let E := kittenSubOf L ks0.max_v.toNat
      let kPtr := L.kPtr h.scratch_buf
      E.Valid → KittenInv E.cap P ks0 → ks0.max_v = E.mv32 →
      K2SMem E kPtr ks0 h hp (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R) m →
      wp Γ Q X (cont kPtr ks0.nv
        (kPtr + BitVec.ofNat 64 32 * 4)
        (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
        (kPtr + BitVec.ofNat 64 (4 * E.oQPrev))
        (kPtr + BitVec.ofNat 64 (4 * E.oQStamp))
        (kPtr + BitVec.ofNat 64 (4 * E.oTrl))
        (kPtr + BitVec.ofNat 64 (4 * E.oFlags))
        (kPtr + BitVec.ofNat 64 (4 * E.oAssump))
        (kPtr + BitVec.ofNat 64 (4 * E.oVals))
        (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
        (kPtr + BitVec.ofNat 64 (4 * E.oUnits))
        (kPtr + BitVec.ofNat 64 (4 * E.oArena))
        ks0.qsearch) m) :
    wp Γ Q X (k2sEntrySub hp cont) m := by
  have hL : (kittenLayoutOfCap h.scratch_cap.toNat).Valid :=
    kittenLayoutOfCap_valid hpre.scr_ge hpre.scr_lt
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks0 := kittenStateOfScratch L scr
  let E := kittenSubOf L ks0.max_v.toNat
  let kPtr := L.kPtr h.scratch_buf
  let Rtail := array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R
  have hE : E.Valid := kittenSubOf_valid hL ks0.max_v.toNat
  have hinv0 : KittenInv E.cap P ks0 := by rw [kittenSubOf_cap L ks0.max_v.toNat]; exact hpre.inv
  have hmv0 : ks0.max_v = E.mv32 := hpre.inv.clauses.max_v_eq
  have hm0 : K2SMem E kPtr ks0 h hp Rtail m := k2_solve_mem_in hpre hm
  have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  have hkh0 : (kittenHdrWords ks0).length = 32 := kittenHdrWords_length hsh0.hdrTail_len
  have h21 : (kittenHdrWords ks0)[21]'(ks_hdr_lt32 hkh0 (by decide)) = E.mv32 := hmv0
  have h23 : (kittenHdrWords ks0)[23]'(ks_hdr_lt32 hkh0 (by decide)) = E.mc32 := hcl0.max_cl_eq
  have hld21 : loadVal m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 21)) = some E.mv32 :=
    h21 ▸ ks_ld_hdr (i := 21) (ks_hdr_lt32 hkh0 (by decide)) hm0
  have hld23 : loadVal m i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 23)) = some E.mc32 :=
    h23 ▸ ks_ld_hdr (i := 23) (ks_hdr_lt32 hkh0 (by decide)) hm0
  have hmv_eq : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 :=
    kittenHdr_mv32_eq hpre.scr_ge
  unfold k2sEntrySub
  refine ks_wp_ld_fhdr (off := 928) (by decide) h.slice_scratch_cap hm ?_
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hMaxV
  refine k2_maxv_spec_elim <| head_wp_trunc (va := BitVec.ofNat 64 _) rfl (by decide) <|
    ks_jnz_eq (fun hmv0' => ?_) fun _ =>
      ks_wp_ld_fhdr (off := 920) (by decide) h.slice_scratch_buf hm <|
      head_wp_shl_imm (va := (BitVec.ofNat 64 _).setWidth 32) (c := 1) rfl (by decide) <|
      head_wp_add (va := 1280#32) rfl rfl <|
      head_wp_zext rfl (by decide) <| head_wp_mul (vb := 4#64) rfl rfl <|
      head_wp_add (va := h.scratch_buf) rfl rfl ?_
  · exfalso; dsimp only at hmv0'; rw [hmv_eq] at hmv0'
    have hpos := hL.1; rw [← kittenLayout_mv32_toNat hL, hmv0'] at hpos
    exact absurd hpos (by decide)
  · have hkptr : h.scratch_buf + ((1280#32 + (L.mv32 <<< (1 : Nat))).setWidth 64) * 4#64 = kPtr :=
      k1_flip_kPtr_eq_c0 _ hL h.scratch_buf
    dsimp only [Arg.val]; rw [hmv_eq, hkptr]
    exact ks_wp_ld32 hld21 rfl <| ks_wp_ld32 hld23 rfl <|
      ks_wp_ld32 (ks_ld_hdr (i := 0) (ks_hdr_lt32 hkh0 (by decide)) hm0) rfl <|
      ks_wp_ptr_step (res := kPtr + BitVec.ofNat 64 32 * 4) rfl <|
      ks_wp_ptr_add (k1_ptr_rsn kPtr hE) <| ks_wp_ptr_lin (k1_ptr_qprev kPtr hE) <|
      ks_wp_ptr_lin (k1_ptr_qstamp kPtr hE) <| ks_wp_ptr_lin (k1_ptr_trl kPtr hE) <|
      ks_wp_ptr_lin (k1_ptr_flags kPtr hE) <| ks_wp_ptr_lin (k2_ptr_assump kPtr hE) <|
      ks_wp_ptr_lin (k1_ptr_vals kPtr hE) <| ks_wp_ptr_cloff (k2s_ptr_cloff kPtr hE) <|
      ks_wp_ptr_step (k2s_ptr_clsz kPtr hE) <| ks_wp_ptr_step (k2s_ptr_wtail kPtr hE) <|
      ks_wp_ptr_shl_step (c := 1) (by decide) (k2s_ptr_units kPtr hE) <|
      ks_wp_ptr_step (k2s_ptr_wtail kPtr hE) <| ks_wp_ptr_mul_step (k2s_ptr_arena kPtr hE) <|
      ks_wp_ld32 (ks_ld_hdr (i := 9) (ks_hdr_lt32 hkh0 (by decide)) hm0) rfl
        (hCont hE hinv0 hmv0 hm0)

private def k2sQlistExpr (E : KittenSub) (kPtr : BitVec 64) (nv initC : BitVec 32)
    (fbArg : Arg Val i32) (afterBody : Tup Val [i32, i32, i32] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .group (sig := [[i32, i32, i32]]) (fun _ => .cons afterBody .nil) fun Js =>
    .group (sig := [[i32, i32]]) (fun Js_1 => .cons (fun p =>
      .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.1, .var nv, ())⟩ fun p_1 =>
      .jnz (.var p_1.1)
        (.let_ ⟨.cmp .ult i32 .bool rfl, (.var p.2.1, .var nv, ())⟩ fun p_2 =>
        .jnz (.var p_2.1)
          (.let_ ⟨.shl i32, (.var p.1, .imm 1, ())⟩ fun p_3 =>
          .let_ ⟨.zext 32 64, (.var p_3.1, ())⟩ fun p_4 =>
          .let_ ⟨.add i64, (.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), .var p_4.1, ())⟩
            fun p_5 =>
          .load i8 (.var p_5.1) fun ld =>
          .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p_6 =>
          .let_ ⟨.zext 8 32, (.var ld, ())⟩ fun p_7 =>
          .let_ ⟨.zext 8 32, (.var p_6.1, ())⟩ fun p_8 =>
          .let_ ⟨.cmp .eq i32 .bool rfl, (.var p_7.1, .var p_8.1, ())⟩ fun p_9 =>
          .jnz (.var p_9.1)
            (.jump Js.1 (.var p.1, .var p.1, .var p.2.1, ()))
            (.let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun p_10 =>
            .let_ ⟨.mul i64, (.var p_10.1, .imm 4, ())⟩ fun p_11 =>
            .let_ ⟨.add i64, (.var (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)), .var p_11.1, ())⟩
              fun p_12 =>
            .load i32 (.var p_12.1) fun ld =>
            .let_ ⟨.add i32, (.var p.2.1, .imm 1, ())⟩ fun p =>
            .jump Js_1.1 (.var ld, .var p.1, ())))
          (.jump Js.1 (.var p.1, fbArg, .var p.2.1, ())))
        (.jump Js.1 (.var p.1, fbArg, .var p.2.1, ()))) .nil)
      fun Js_1 => .jump Js_1.1 (.var initC, .imm 0, ())

private def k2sLinearExpr (E : KittenSub) (kPtr : BitVec 64) (nv pick2 : BitVec 32)
    (afterBody : Tup Val [i32, i32] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i32, i32]]) (fun _ => .cons afterBody .nil) fun Js =>
    .group (sig := [[i32]]) (fun Js_1 => .cons (fun p_2 =>
      .let_ ⟨.cmp .ult i32 .bool rfl, (.var p_2.1, .var nv, ())⟩ fun p_3 =>
      .jnz (.var p_3.1)
        (.let_ ⟨.shl i32, (.var p_2.1, .imm 1, ())⟩ fun p =>
        .let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun p =>
        .let_ ⟨.add i64, (.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), .var p.1, ())⟩ fun p =>
        .load i8 (.var p.1) fun ld =>
        .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p =>
        .let_ ⟨.zext 8 32, (.var ld, ())⟩ fun p_4 =>
        .let_ ⟨.zext 8 32, (.var p.1, ())⟩ fun p =>
        .let_ ⟨.cmp .eq i32 .bool rfl, (.var p_4.1, .var p.1, ())⟩ fun p =>
        .jnz (.var p.1)
          (.jump Js.1 (.var p_2.1, .var p_2.1, ()))
          (.let_ ⟨.add i32, (.var p_2.1, .imm 1, ())⟩ fun p => .jump Js_1.1 (.var p.1, ())))
        (.jump Js.1 (.var p_2.1, .var pick2, ()))) .nil)
      fun Js_1 => .jump Js_1.1 (.imm 0, ())

private theorem k2_solve_qlist_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {km : KittenState} {h : FullHdr} {hp : BitVec 64}
    {Rtail : Mem 64 → Prop} {nv initC : BitVec 32} {fbArg : Arg Val i32} {m0 : Mem 64}
    {afterBody : Tup Val [i32, i32, i32] → Expr Val Cont [i64]}
    (hE : E.Valid) (hsh_m : km.ShapesOk E) (hnv_m : km.nv.toNat ≤ E.effV) (hnv_eq : km.nv = nv)
    (hfb : K2PickOk km fbArg.val) (hm0 : K2SMem E kPtr km h hp Rtail m0)
    (hAfter : ∀ (c p s : BitVec 32) (m_v : Mem 64),
      (K2PickOk km p ∧ K2SMem E kPtr km h hp Rtail m_v) →
      wp Γ Q X (afterBody (c, p, s, ())) m_v) :
    wp Γ Q X (k2sQlistExpr E kPtr nv initC fbArg afterBody) m0 := by
  have hmE2 := (kittenSub_effV_bounds hE).2.1
  unfold k2sQlistExpr
  refine wp_while_break_state (brkTs := [i32, i32, i32]) (lpTs := [i32, i32])
    (β := BitVec 32 × BitVec 32 × BitVec 32) (fun bst => (bst.1, bst.2.1, bst.2.2, ()))
    (fun bst m_v => K2PickOk km bst.2.1 ∧ K2SMem E kPtr km h hp Rtail m_v)
    (α := BitVec 32 × BitVec 32) (fun st => (st.1, st.2, ()))
    (fun st => km.nv.toNat - st.2.toNat)
    (fun st m_v => st.2.toNat ≤ km.nv.toNat ∧ K2SMem E kPtr km h hp Rtail m_v) ?_ ?_ ?_
  · rintro _ ⟨c_, p_, s_⟩ m_v hp_
    rw [Blocks.get_here]; exact hAfter c_ p_ s_ m_v hp_
  · rintro B L' ⟨c', s'⟩ m_v hB hL ⟨_, hm_v⟩
    rw [Blocks.get_here]; dsimp only
    have hfb_jmp : wp Γ Q X (.jump B (.var c', fbArg, .var s', ())) m_v := by
      cases fbArg with
      | imm v => exact head_wp_jump rfl rfl (hB (c', v, s') m_v ⟨hfb, hm_v⟩)
      | var v => exact head_wp_jump rfl rfl (hB (c', v, s') m_v ⟨hfb, hm_v⟩)
    refine ks_jnz_ult (fun hc_lt => ks_jnz_ult (fun hs_lt => ?_) (fun _ => hfb_jmp))
      (fun _ => hfb_jmp)
    rw [← hnv_eq] at hc_lt hs_lt
    obtain ⟨hc_shl, hc_2e, hc_e⟩ := k2_solve_pick_bounds hmE2 hnv_m hc_lt
    have hshl_v : (c' <<< (1 : Nat)).toNat < km.vals.length := hsh_m.vals_len.symm ▸ hc_2e
    have hqp_l : c'.toNat < km.qprev.length := hsh_m.qprev_len.symm ▸ hc_e
    have hs_1 : (s' + 1#32).toNat = s'.toNat + 1 := ks_add1_32
      (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hs_lt)
        (Nat.lt_of_le_of_lt hnv_m (Nat.lt_of_le_of_lt hmE2 (by decide))))
    refine head_wp_shl_imm (c := 1) rfl (by decide) <|
      ks_wp_ld8 (ks_ld_vals hshl_v hm_v) rfl <|
      ks_u8_jnz_eq (fun hv0 => ?_) (fun _ => ?_)
    · have hv0' : km.vals[2 * c'.toNat]?.getD 0#8 = 0#8 := by
        rw [← hc_shl]; change km.vals[(c' <<< (1 : Nat)).toNat]?.getD 0#8 = 0#8
        rw [List.getElem?_eq_getElem hshl_v, Option.getD_some]; exact hv0
      exact head_wp_jump rfl rfl (hB (c', c', s') m_v ⟨Or.inr ⟨hc_lt, hv0'⟩, hm_v⟩)
    · exact ks_wp_ld32 (ks_ld_qprev hqp_l hm_v) rfl <| head_wp_add rfl rfl <|
        head_wp_jump rfl rfl <| hL (km.qprev[c'.toNat]'hqp_l, s' + 1#32) m_v
          (by dsimp only; rw [hs_1]; exact Nat.sub_succ_lt_self _ _ hs_lt)
          ⟨by dsimp only; rw [hs_1]; exact Nat.succ_le_of_lt hs_lt, hm_v⟩
  · intro _ _ _ hL
    exact head_wp_jump rfl rfl (hL (initC, 0#32) m0 ⟨Nat.zero_le _, hm0⟩)

private theorem k2_solve_linear_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {km : KittenState} {h : FullHdr} {hp : BitVec 64}
    {Rtail : Mem 64 → Prop} {nv pick2 : BitVec 32} {m0 : Mem 64}
    {afterBody : Tup Val [i32, i32] → Expr Val Cont [i64]}
    (hE : E.Valid) (hsh_m : km.ShapesOk E) (hnv_m : km.nv.toNat ≤ E.effV) (hnv_eq : km.nv = nv)
    (hfb : K2PickOk km pick2) (hm0 : K2SMem E kPtr km h hp Rtail m0)
    (hAfter : ∀ (c p : BitVec 32) (m_v : Mem 64),
      (K2PickOk km p ∧ K2SMem E kPtr km h hp Rtail m_v) →
      wp Γ Q X (afterBody (c, p, ())) m_v) :
    wp Γ Q X (k2sLinearExpr E kPtr nv pick2 afterBody) m0 := by
  have hmE2 := (kittenSub_effV_bounds hE).2.1
  unfold k2sLinearExpr
  refine wp_while_break_state (brkTs := [i32, i32]) (lpTs := [i32])
    (β := BitVec 32 × BitVec 32) (fun bst => (bst.1, bst.2, ()))
    (fun bst m_v => K2PickOk km bst.2 ∧ K2SMem E kPtr km h hp Rtail m_v)
    (α := BitVec 32) (fun st => (st, ()))
    (fun st => km.nv.toNat - st.toNat)
    (fun st m_v => st.toNat ≤ km.nv.toNat ∧ K2SMem E kPtr km h hp Rtail m_v) ?_ ?_ ?_
  · rintro _ ⟨c3, p3⟩ m_v3 hp3
    rw [Blocks.get_here]; exact hAfter c3 p3 m_v3 hp3
  · rintro B3 L3 c3 m_v3 hB3 hL3 ⟨_, hm_v3⟩
    rw [Blocks.get_here]; dsimp only
    refine ks_jnz_ult (fun hc3_lt => ?_)
      (fun _ => head_wp_jump rfl rfl (hB3 (c3, pick2) m_v3 ⟨hfb, hm_v3⟩))
    rw [← hnv_eq] at hc3_lt
    obtain ⟨hc3_shl, hc3_2e, _⟩ := k2_solve_pick_bounds hmE2 hnv_m hc3_lt
    have hshl_v : (c3 <<< (1 : Nat)).toNat < km.vals.length := hsh_m.vals_len.symm ▸ hc3_2e
    have hc3_1 : (c3 + 1#32).toNat = c3.toNat + 1 := ks_add1_32
      (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hc3_lt)
        (Nat.lt_of_le_of_lt hnv_m (Nat.lt_of_le_of_lt hmE2 (by decide))))
    refine head_wp_shl_imm (c := 1) rfl (by decide) <|
      ks_wp_ld8 (ks_ld_vals hshl_v hm_v3) rfl <|
      ks_u8_jnz_eq (fun hv0 => ?_) (fun _ => ?_)
    · have hv0' : km.vals[2 * c3.toNat]?.getD 0#8 = 0#8 := by
        rw [← hc3_shl]; change km.vals[(c3 <<< (1 : Nat)).toNat]?.getD 0#8 = 0#8
        rw [List.getElem?_eq_getElem hshl_v, Option.getD_some]; exact hv0
      exact head_wp_jump rfl rfl (hB3 (c3, c3) m_v3 ⟨Or.inr ⟨hc3_lt, hv0'⟩, hm_v3⟩)
    · exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hL3 (c3 + 1#32) m_v3 (by rw [hc3_1]; exact Nat.sub_succ_lt_self _ _ hc3_lt)
          ⟨by rw [hc3_1]; exact Nat.succ_le_of_lt hc3_lt, hm_v3⟩
  · intro _ _ _ hL3
    exact head_wp_jump rfl rfl (hL3 0#32 m0 ⟨Nat.zero_le _, hm0⟩)

private theorem k2s_pick_dec_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks_a : KittenState} {h : FullHdr} {hp : BitVec 64}
    {Rtail : Mem 64 → Prop} {nv : BitVec 32} {m_a : Mem 64}
    {kDecStep : Tup Val [i32, i32] → Expr Val Cont [i64]}
    (hE : E.Valid) (hsh_a : ks_a.ShapesOk E) (hnv_m : ks_a.nv.toNat ≤ E.effV)
    (hnv_eq_a : ks_a.nv = nv) (hm_a : K2SMem E kPtr ks_a h hp Rtail m_a)
    (hDecStep : ∀ (c3 pick3 : BitVec 32) (m_v3 : Mem 64),
      K2PickOk ks_a pick3 → K2SMem E kPtr ks_a h hp Rtail m_v3 →
      wp Γ Q X (kDecStep (c3, pick3, ())) m_v3) :
    wp Γ Q X
      (.let_ ⟨.zext 32 64, (.imm 9, ())⟩ fun p1 =>
       .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
       .let_ ⟨.add i64, (.var kPtr, .var p2.1, ())⟩ fun p3 =>
       .load i32 (.var p3.1) fun qs =>
       k2sQlistExpr E kPtr nv qs (.imm 4294967295) fun q1 =>
         .group (sig := [[i32, i32, i32]]) (fun _ => .cons (fun q2 =>
           .group (sig := [[i32, i32]]) (fun _ => .cons kDecStep .nil) fun J3 =>
           .let_ ⟨.cmp .eq i32 .bool rfl, (.var q2.2.1, .imm 4294967295, ())⟩ fun c3 =>
           .jnz (.var c3.1)
             (k2sLinearExpr E kPtr nv q2.2.1 fun q3 => .jump J3.1 (.var q3.1, .var q3.2.1, ()))
             (.jump J3.1 (.var q2.1, .var q2.2.1, ()))) .nil) fun J2 =>
         .let_ ⟨.cmp .eq i32 .bool rfl, (.var q1.2.1, .imm 4294967295, ())⟩ fun c2 =>
         .jnz (.var c2.1)
           (.let_ ⟨.zext 32 64, (.imm 8, ())⟩ fun r1 =>
            .let_ ⟨.mul i64, (.var r1.1, .imm 4, ())⟩ fun r2 =>
            .let_ ⟨.add i64, (.var kPtr, .var r2.1, ())⟩ fun r3 =>
            .load i32 (.var r3.1) fun ql =>
            k2sQlistExpr E kPtr nv ql (.var q1.2.1) fun q2 =>
              .jump J2.1 (.var q2.1, .var q2.2.1, .var q2.2.2.1, ()))
           (.jump J2.1 (.var q1.1, .var q1.2.1, .var q1.2.2.1, ()))) m_a := by
  have hkh_a : (kittenHdrWords ks_a).length = 32 := kittenHdrWords_length hsh_a.hdrTail_len
  refine ks_wp_ld32 (ks_ld_hdr (i := 9) (ks_hdr_lt32 hkh_a (by decide)) hm_a) rfl <|
    k2_solve_qlist_loop_wp hE hsh_a hnv_m hnv_eq_a (Or.inl rfl) hm_a fun _c1 pick1 _s1 m_v1 hp1 =>
    ?_
  refine wp_join_state
    (proj := fun p : BitVec 32 × BitVec 32 × BitVec 32 => (p.1, p.2.1, p.2.2, ()))
    (fun p m_v2 => K2PickOk ks_a p.2.1 ∧ K2SMem E kPtr ks_a h hp Rtail m_v2) ?_ ?_
  · intro _ ⟨_c2, pick2, _s2⟩ m_v2 hp2
    rw [Blocks.get_here]
    refine wp_join_state
      (proj := fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
      (fun p m_v3 => K2PickOk ks_a p.2 ∧ K2SMem E kPtr ks_a h hp Rtail m_v3) ?_ ?_
    · intro _ ⟨c3, pick3⟩ m_v3 ⟨hpick3, hm_v3⟩
      rw [Blocks.get_here]; exact hDecStep c3 pick3 m_v3 hpick3 hm_v3
    · intro _ hJ3
      exact ks_jnz_eq
        (fun _ => k2_solve_linear_loop_wp hE hsh_a hnv_m hnv_eq_a hp2.1 hp2.2
          fun c3 p3 m_v3 hp3 => head_wp_jump rfl rfl (hJ3 (c3, p3) m_v3 hp3))
        (fun _ => head_wp_jump rfl rfl (hJ3 (_c2, pick2) m_v2 hp2))
  · intro _ hJ2
    exact ks_jnz_eq
      (fun _ => ks_wp_ld32 (ks_ld_hdr (i := 8) (ks_hdr_lt32 hkh_a (by decide)) hp1.2) rfl <|
        k2_solve_qlist_loop_wp hE hsh_a hnv_m hnv_eq_a hp1.1 hp1.2
          fun c2 p2 s2 m_v2 hp2 => head_wp_jump rfl rfl (hJ2 (c2, p2, s2) m_v2 hp2))
      (fun _ => head_wp_jump rfl rfl (hJ2 (_c1, pick1, _s1) m_v1 hp1))

private theorem k2_solve_confl_lvl0_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRecIncons : Γ.Has "kitten_record_inconsistent_cid" kittenRecordInconsistentCidSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 km : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {confl_m : BitVec 32}
    {fuel_m : BitVec 64} {m_l : Mem 64}
    (hE : E.Valid) (hfin : K2Fin E P ks0 kPtr h hp Rtail Q)
    (hno_inc : ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32))
    (hconfl_ne : confl_m ≠ 0xFFFFFFFF#32) (hlvl0_m : km.lvl = 0#32)
    (hfuel_le1 : (fuel_m - 1#64).toNat ≤ h.fuel.toNat)
    (hsi_m : K2SolveLoopInv E.cap P ks0 km confl_m) (hmv_m : km.max_v = E.mv32)
    (hm_l : K2SMem E kPtr km h hp Rtail m_l) :
    wp Γ Q X
      (.let_ ⟨.add i64, (.var hp, .imm 168, ())⟩ fun p_330 =>
      .store (t := i64) (.var (fuel_m - 1#64)) (.var p_330.1)
        (.let_ ⟨.zext 32 64, (.imm 26, ())⟩ fun p_331 =>
        .let_ ⟨.mul i64, (.var p_331.1, .imm 4, ())⟩ fun p_332 =>
        .let_ ⟨.add i64, (.var kPtr, .var p_332.1, ())⟩ fun p_333 =>
        .call (as := [i64, i32]) (bs := [i32]) "kitten_record_inconsistent_cid"
          (.var kPtr, .var confl_m, ()) fun p_334 =>
        .store (t := i32) (.var p_334.1) (.var p_333.1)
          (.let_ ⟨.zext 32 64, (.imm 6, ())⟩ fun p_335 =>
          .let_ ⟨.mul i64, (.var p_335.1, .imm 4, ())⟩ fun p_336 =>
          .let_ ⟨.add i64, (.var kPtr, .var p_336.1, ())⟩ fun p_337 =>
          .store (t := i32) (.imm 1) (.var p_337.1)
            (.let_ ⟨.zext 32 64, (.imm 18, ())⟩ fun p_338 =>
            .let_ ⟨.mul i64, (.var p_338.1, .imm 4, ())⟩ fun p_339 =>
            .let_ ⟨.add i64, (.var kPtr, .var p_339.1, ())⟩ fun p_340 =>
            .store (t := i32) (.imm 20) (.var p_340.1) (.ret (.imm 20, ())))))) m_l := by
  obtain ⟨hc_lt, hc_fals⟩ := hsi_m.confl_ok hconfl_ne
  have huns := kitten_conflict_unsat_lvl0 hsi_m.inv hlvl0_m hc_lt hc_fals
  refine ks_wp_st_fuel hm_l fun m_f hm_f => ks_wp_addr4 rfl ?_
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hRecIncons
  refine ⟨E, P, km, Eq ((h.set_fuel (fuel_m - 1#64)).At hp) ⋆ Rtail,
    hE, hsi_m.inv, hsi_m.sync, hmv_m, hlvl0_m, Or.inr hc_lt, fun _ => hc_fals, ks_to_raw hm_f,
    fun fcid ks1 m1 hinv1 hsync1 htail1 hnv1 _ hna1 has1 _ hneq1 hfcid1 hm1 => ?_⟩
  have hmv1 : ks1.max_v = E.mv32 := htail1.2.1.trans hmv_m
  have hsh1 := kittenInv_shapes_at hE hinv1 hmv1
  have hkh1 : (kittenHdrWords ks1).length = 32 := kittenHdrWords_length hsh1.hdrTail_len
  have hkh1a : (kittenHdrWords (ksSetFailCid ks1 fcid)).length = 32 :=
    kittenHdrWords_length (List.length_set.trans hsh1.hdrTail_len)
  have hkh1b : (kittenHdrWords (ksSetIncons (ksSetFailCid ks1 fcid) 1#32)).length = 32 := hkh1a
  refine ks_wp_st32_at rfl (ks_st_fail_cid fcid hkh1 (ks_of_raw hm1)) fun ma hma =>
    ks_wp_st32 (ks_st_incons 1#32 hkh1a hma) rfl rfl fun mb hmb =>
    ks_wp_st32 (ks_st_status 20#32 hkh1b hmb) rfl rfl fun m2 hm2 => head_wp_ret rfl ?_
  let ks2 := ksSetStatus (ksSetIncons (ksSetFailCid ks1 fcid) 1#32) 20#32
  have hinv2 : KittenInv E.cap P ks2 :=
    kittenSetStatus_preserves_inv
      (kittenSetIncons_preserves_inv (k2_inv_set_fail_cid hinv1 hfcid1) huns) 20#32
  have hframe2 : K2SolveFrame E.cap ks0 ks2 :=
    K2SolveFrame.trans hsi_m.frame
      ⟨hnv1, kittenTailEq_trans htail1
        (kittenTailEq_trans (k2_tailEq_set_fail_cid fcid) (k2_tailEq_set_hdr _ _ _ _ _)),
       hna1, has1, hneq1⟩
  exact hfin 20#64 (fuel_m - 1#64) ks2 m2 hinv2 hmv1 (kittenTrailSynced_cast hsync1) hfuel_le1
    hframe2 (Or.inr (Or.inr rfl)) (fun h0 => absurd h0 hno_inc)
    (fun _ β hP _ => huns β hP) hm2

private theorem k2s_fuel_status_ret_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 ks_ex : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {fuel' : BitVec 64}
    {st32 : BitVec 32} {ret64 : BitVec 64} {mEx : Mem 64}
    (hE : E.Valid) (hmv_ex : ks_ex.max_v = E.mv32) (hfin : K2Fin E P ks0 kPtr h hp Rtail Q)
    (hno_inc : ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32))
    (hfuel_ex : fuel'.toNat ≤ h.fuel.toNat)
    (hdom : ret64 = 0#64 ∨ ret64 = 10#64 ∨ ret64 = 20#64)
    (huns : ret64 = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks_ex)).Sat β)
    (hinv_ex : KittenInv E.cap P ks_ex) (hsync_ex : KittenTrailSynced ks_ex)
    (hfr_ex : K2SolveFrame E.cap ks0 ks_ex) (hmEx : K2SMem E kPtr ks_ex h hp Rtail mEx) :
    wp Γ Q X
      (.let_ ⟨.add i64, (.var hp, .imm 168, ())⟩ fun p =>
       .store (t := i64) (.var fuel') (.var p.1)
         (.let_ ⟨.zext 32 64, (.imm 18, ())⟩ fun p =>
          .let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p =>
          .let_ ⟨.add i64, (.var kPtr, .var p.1, ())⟩ fun p =>
          .store (t := i32) (.imm st32) (.var p.1) (.ret (.imm ret64, ())))) mEx := by
  have hsh_ex := kittenInv_shapes_at hE hinv_ex hmv_ex
  have hkh_ex : (kittenHdrWords ks_ex).length = 32 := kittenHdrWords_length hsh_ex.hdrTail_len
  refine ks_wp_st_fuel hmEx fun m1 hm1 =>
    ks_wp_st32 (ks_st_status st32 hkh_ex hm1) rfl rfl fun m2 hm2 => head_wp_ret rfl <|
      hfin ret64 fuel' (ksSetStatus ks_ex st32) m2
        (kittenSetStatus_preserves_inv hinv_ex st32)
        hmv_ex (kittenTrailSynced_cast hsync_ex) hfuel_ex
        (K2SolveFrame.trans hfr_ex ⟨rfl, k2_tailEq_set_hdr _ _ _ _ _, rfl, rfl, rfl⟩)
        hdom (fun h0 => absurd h0 hno_inc) huns hm2

private theorem k2s_assign_prop_jump_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 ks_l : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {lit : BitVec 32}
    {fuel_m : BitVec 64} {m_l : Mem 64} {Jm : Cont [i32, i64]}
    (hE : E.Valid) (hinv_l : KittenInv E.cap P ks_l) (hsync_l : KittenTrailSynced ks_l)
    (hmv : ks_l.max_v = E.mv32) (hlit_lt : lit.toNat < 2 * ks_l.nv.toNat)
    (hte_lt : ks_l.trl_end.toNat < ks_l.nv.toNat) (hlit_0 : ks_l.vals[lit.toNat]? = some 0#8)
    (hlvl_ne0 : ks_l.lvl ≠ 0#32)
    (hdec_l : ∀ i < ks_l.trl_end.toNat,
      ks_l.lvlArr[(ks_l.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 ≠ ks_l.lvl)
    (hfuel_le1 : (fuel_m - 1#64).toNat ≤ h.fuel.toNat)
    (hfuel_sub : (fuel_m - 1#64).toNat = fuel_m.toNat - 1)
    (hfuel_pos : 0 < fuel_m.toNat)
    (hpost_step : K2DecStepPost E P ks0 (kittenAssignStep ks_l lit 0xFFFFFFFF#32))
    (hm_l : K2SMem E kPtr ks_l h hp Rtail m_l)
    (ih_m : K2LoopIh E P ks0 kPtr h hp Rtail fuel_m Jm) :
    wp Γ Q X
      (.call (as := [i64, i32, i32]) (bs := []) "kitten_assign"
        (.var kPtr, .var lit, .imm 4294967295, ()) fun _ =>
      .call (as := [i64]) (bs := [i32]) "kitten_propagate" (.var kPtr, ()) fun p =>
      .jump Jm (.var p.1, .var (fuel_m - 1#64), ())) m_l := by
  obtain ⟨hinv_d, hsync_d, hframe_d, hup_d, htop_d, hab_d, hlate_d⟩ := hpost_step
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hAssign
  refine ⟨E, P, ks_l, Eq (h.At hp) ⋆ Rtail,
    hE, hinv_l, hsync_l, hmv, hlit_lt, hte_lt, hlit_0,
    fun h0 => absurd h0 hlvl_ne0, fun _ _ => hdec_l, Or.inl rfl,
    ks_to_raw hm_l, fun ksA mA hpost_a hmA => ?_⟩
  have hksA : ksA = kittenAssignStep ks_l lit 0xFFFFFFFF#32 :=
    hpost_a.step_non_lvl0 (Or.inr rfl)
  subst hksA
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hProp
  refine ⟨E, P, kittenAssignStep ks_l lit 0xFFFFFFFF#32,
    Eq (h.At hp) ⋆ Rtail, ⟨hE, hinv_d, hmv, hsync_d⟩, hmA,
    fun confl_p2 ks_p2 m_p2 hpost_p2 hm_p2 => ?_⟩
  exact head_wp_jump rfl rfl <| ih_m (confl_p2, ks_p2, fuel_m - 1#64) m_p2
    (by dsimp only; rw [hfuel_sub]; exact Nat.sub_lt hfuel_pos (by decide))
    ⟨hfuel_le1, k2_solveLoopInv_of_propagate hinv_d hsync_d
      hframe_d hup_d htop_d hab_d hlate_d hpost_p2, ks_of_raw hm_p2⟩

private theorem k2_solve_confl_analyze_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAna : Γ.Has "kitten_analyze" kittenAnalyzeSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 km : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {confl_m : BitVec 32}
    {fuel_m : BitVec 64} {m_l : Mem 64} {Jm : Cont [i32, i64]}
    (hE : E.Valid) (hfin : K2Fin E P ks0 kPtr h hp Rtail Q)
    (hno_inc : ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32))
    (hconfl_ne : confl_m ≠ 0xFFFFFFFF#32) (hlvl_ne0 : km.lvl ≠ 0#32)
    (hfuel_le1 : (fuel_m - 1#64).toNat ≤ h.fuel.toNat)
    (hfuel_sub : (fuel_m - 1#64).toNat = fuel_m.toNat - 1)
    (hfuel_pos : 0 < fuel_m.toNat)
    (hsi_m : K2SolveLoopInv E.cap P ks0 km confl_m) (hmv_m : km.max_v = E.mv32)
    (hm_l : K2SMem E kPtr km h hp Rtail m_l)
    (ih_m : K2LoopIh E P ks0 kPtr h hp Rtail fuel_m Jm) :
    wp Γ Q X
      (.call (as := [i64, i32]) (bs := [.bool]) "kitten_analyze"
        (.var kPtr, .var confl_m, ()) fun p =>
        .jnz (.var p.1)
          (.call (as := [i64]) (bs := [i32]) "kitten_propagate" (.var kPtr, ()) fun p =>
            .jump Jm (.var p.1, .var (fuel_m - 1#64), ()))
          (.let_ ⟨.add i64, (.var hp, .imm 168, ())⟩ fun p =>
          .store (t := i64) (.var (fuel_m - 1#64)) (.var p.1)
            (.let_ ⟨.zext 32 64, (.imm 18, ())⟩ fun p =>
            .let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p =>
            .let_ ⟨.add i64, (.var kPtr, .var p.1, ())⟩ fun p =>
            .store (t := i32) (.imm 0) (.var p.1) (.ret (.imm 0, ()))))) m_l := by
  have hlvl_pos : 0 < km.lvl.toNat := ks_bv32_pos hlvl_ne0
  obtain ⟨hc_lt, hc_fals⟩ := hsi_m.confl_ok hconfl_ne
  obtain ⟨iw, hiw, hiw_lvl⟩ := hsi_m.topne hconfl_ne hlvl_pos
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hAna
  refine ⟨E, P, km, Eq (h.At hp) ⋆ Rtail,
    ⟨hE, hsi_m.inv, hmv_m, hsi_m.sync, hlvl_pos,
     ⟨iw, hiw, BitVec.eq_of_toNat_eq hiw_lvl⟩, hc_lt, hc_fals⟩,
    ks_to_raw hm_l, fun ok_a ks_a m_a hpost_a hm_a => ?_⟩
  have hmv_a : ks_a.max_v = E.mv32 := hpost_a.tail.2.1.trans hmv_m
  refine head_wp_jnz rfl (fun hok_t => ?_) (fun _ => ?_)
  · subst hok_t
    obtain ⟨hinv_a, hsync_a, hframe_a, hup_a, htop_a, hab_a, hlate_a⟩ :=
      k2_solveLoopInv_of_analyze hsi_m.inv hsi_m.sync hsi_m.frame
        hsi_m.lvlup hsi_m.assumpBelow hsi_m.late hpost_a
    apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hProp
    refine ⟨E, P, ks_a, Eq (h.At hp) ⋆ Rtail, ⟨hE, hinv_a, hmv_a, hsync_a⟩, hm_a,
      fun confl_p2 ks_p2 m_p2 hpost_p2 hm_p2 => ?_⟩
    exact head_wp_jump rfl rfl <| ih_m (confl_p2, ks_p2, fuel_m - 1#64) m_p2
      (by dsimp only; rw [hfuel_sub]; exact Nat.sub_lt hfuel_pos (by decide))
      ⟨hfuel_le1, k2_solveLoopInv_of_propagate hinv_a hsync_a hframe_a hup_a
        htop_a hab_a hlate_a hpost_p2, ks_of_raw hm_p2⟩
  · exact k2s_fuel_status_ret_wp hE hmv_a hfin hno_inc hfuel_le1 (Or.inl rfl)
      (fun h20 => absurd h20 (by decide)) hpost_a.inv hpost_a.sync
      (K2SolveFrame.trans hsi_m.frame
        ⟨hpost_a.nv_eq, hpost_a.tail, hpost_a.nassump_eq, hpost_a.assump_eq, hpost_a.neq_eq⟩)
      (ks_of_raw hm_a)

private theorem k2s_assump_fals_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCompFail : Γ.Has "kitten_compute_failing_cid" kittenComputeFailingCidSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 ks : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {alit : BitVec 32}
    {fuel_m : BitVec 64} {m_a : Mem 64}
    (hE : E.Valid) (hfin : K2Fin E P ks0 kPtr h hp Rtail Q)
    (hno_inc : ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32))
    (hfuel_le1 : (fuel_m - 1#64).toNat ≤ h.fuel.toNat)
    (hsi : K2SolveLoopInv E.cap P ks0 ks 0xFFFFFFFF#32) (hmv : ks.max_v = E.mv32)
    (hlvl_lt : ks.lvl.toNat < ks.nassump.toNat)
    (halit_eq : ks.assump[ks.lvl.toNat]?.getD 0#32 = alit)
    (halit_lt : alit.toNat < 2 * ks.nv.toNat) (hav2_lit : ks.vals[alit.toNat]? = some 2#8)
    (hm_a : K2SMem E kPtr ks h hp Rtail m_a) :
    wp Γ Q X
      (.let_ ⟨.zext 32 64, (.imm 26, ())⟩ fun p_499 =>
      .let_ ⟨.mul i64, (.var p_499.1, .imm 4, ())⟩ fun p_500 =>
      .let_ ⟨.add i64, (.var kPtr, .var p_500.1, ())⟩ fun p_501 =>
      .call (as := [i64, i32]) (bs := [i32]) "kitten_compute_failing_cid"
        (.var kPtr, .var alit, ()) fun p_502 =>
      .store (t := i32) (.var p_502.1) (.var p_501.1)
        (.let_ ⟨.add i64, (.var hp, .imm 168, ())⟩ fun p_503 =>
        .store (t := i64) (.var (fuel_m - 1#64)) (.var p_503.1)
          (.let_ ⟨.zext 32 64, (.imm 18, ())⟩ fun p_504 =>
          .let_ ⟨.mul i64, (.var p_504.1, .imm 4, ())⟩ fun p_505 =>
          .let_ ⟨.add i64, (.var kPtr, .var p_505.1, ())⟩ fun p_506 =>
          .store (t := i32) (.imm 20) (.var p_506.1) (.ret (.imm 20, ()))))) m_a := by
  have hav2' : ks.vals[(ks.assump[ks.lvl.toNat]?.getD 0#32).toNat]? = some 2#8 :=
    halit_eq.symm ▸ hav2_lit
  refine ks_wp_addr4 rfl ?_
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hCompFail
  refine ⟨E, P, ks, Eq (h.At hp) ⋆ Rtail,
    hE, hsi.inv, hsi.sync, hmv, Or.inr halit_lt, fun _ => hav2_lit, ks_to_raw hm_a,
    fun fcid ks1 m1 hinv1 hsync1 htail1 hnv1 _ hna1 has1 _ hneq1 hfcid1 hm1 => ?_⟩
  have hmv1 : ks1.max_v = E.mv32 := htail1.2.1.trans hmv
  have hsh1 := kittenInv_shapes_at hE hinv1 hmv1
  have hkh1 : (kittenHdrWords ks1).length = 32 := kittenHdrWords_length hsh1.hdrTail_len
  refine ks_wp_st32_at rfl (ks_st_fail_cid fcid hkh1 (ks_of_raw hm1)) fun m1' hm1' => ?_
  have hass_eq : kittenAssumpLits (ksSetFailCid ks1 fcid) = kittenAssumpLits ks := by
    unfold kittenAssumpLits ksSetFailCid; dsimp only; rw [hna1, has1]
  exact k2s_fuel_status_ret_wp (ks_ex := ksSetFailCid ks1 fcid) hE hmv1 hfin hno_inc hfuel_le1
    (Or.inr (Or.inr rfl))
    (fun _ β hP hsat => by
      rw [hass_eq] at hsat
      exact k2_allDecisionsInAssumps_of_late hsi.inv hsi.sync hsi.late hlvl_lt hav2' β hP hsat)
    (k2_inv_set_fail_cid hinv1 hfcid1) (kittenTrailSynced_cast hsync1)
    (K2SolveFrame.trans hsi.frame
      ⟨hnv1, kittenTailEq_trans htail1 (k2_tailEq_set_fail_cid fcid), hna1, has1, hneq1⟩)
    hm1'

private theorem k2_solve_assump_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCompFail : Γ.Has "kitten_compute_failing_cid" kittenComputeFailingCidSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 km : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {na : BitVec 32}
    {fuel_m : BitVec 64} {m_l : Mem 64}
    {afterAssump : Tup Val [i32] → Expr Val Cont [i64]}
    (hE : E.Valid) (hfin : K2Fin E P ks0 kPtr h hp Rtail Q)
    (hno_inc : ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32))
    (hfuel_le1 : (fuel_m - 1#64).toNat ≤ h.fuel.toNat)
    (hsi_m : K2SolveLoopInv E.cap P ks0 km 0xFFFFFFFF#32)
    (hmv_m : km.max_v = E.mv32) (hna_eq : km.nassump = na)
    (hm_l : K2SMem E kPtr km h hp Rtail m_l)
    (hAfter : ∀ (dec_lit : BitVec 32) (ks_a : KittenState) (m_a : Mem 64),
      K2SolveLoopInv E.cap P ks0 ks_a 0xFFFFFFFF#32 →
      ks_a.max_v = E.mv32 →
      ((dec_lit = 0xFFFFFFFF#32 ∧ ks_a.nassump.toNat ≤ ks_a.lvl.toNat) ∨
       (dec_lit ≠ 0xFFFFFFFF#32 ∧ ks_a.lvl.toNat < ks_a.nassump.toNat ∧
        dec_lit = ks_a.assump[ks_a.lvl.toNat]?.getD 0#32 ∧
        dec_lit.toNat < 2 * ks_a.nv.toNat ∧ ks_a.vals[dec_lit.toNat]? = some 0#8)) →
      K2SMem E kPtr ks_a h hp Rtail m_a →
      wp Γ Q X (afterAssump (dec_lit, ())) m_a) :
    wp Γ Q X
      (.group (sig := [[i32]]) (fun _ => .cons afterAssump .nil) fun Js_476 =>
        .group (sig := [[]]) (fun Js_477 => .cons (fun _ =>
          .let_ ⟨.zext 32 64, (.imm 2, ())⟩ fun p_479 =>
          .let_ ⟨.mul i64, (.var p_479.1, .imm 4, ())⟩ fun p_480 =>
          .let_ ⟨.add i64, (.var kPtr, .var p_480.1, ())⟩ fun p_481 =>
          .load i32 (.var p_481.1) fun ld_482 =>
          .let_ ⟨.cmp .ult i32 .bool rfl, (.var ld_482, .var na, ())⟩ fun p_483 =>
          .jnz (.var p_483.1)
            (.let_ ⟨.zext 32 64, (.imm 2, ())⟩ fun p_484 =>
            .let_ ⟨.mul i64, (.var p_484.1, .imm 4, ())⟩ fun p_485 =>
            .let_ ⟨.add i64, (.var kPtr, .var p_485.1, ())⟩ fun p_486 =>
            .load i32 (.var p_486.1) fun ld_487 =>
            .let_ ⟨.zext 32 64, (.var ld_487, ())⟩ fun p_488 =>
            .let_ ⟨.mul i64, (.var p_488.1, .imm 4, ())⟩ fun p_489 =>
            .let_ ⟨.add i64, (.var (kPtr + BitVec.ofNat 64 (4 * E.oAssump)), .var p_489.1, ())⟩
              fun p_490 =>
            .load i32 (.var p_490.1) fun ld_491 =>
            .let_ ⟨.zext 32 64, (.var ld_491, ())⟩ fun p_492 =>
            .let_ ⟨.add i64, (.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), .var p_492.1, ())⟩
              fun p_493 =>
            .load i8 (.var p_493.1) fun ld_494 =>
            .let_ ⟨.trunc 32 8, (.imm 2, ())⟩ fun p_495 =>
            .let_ ⟨.zext 8 32, (.var ld_494, ())⟩ fun p_496 =>
            .let_ ⟨.zext 8 32, (.var p_495.1, ())⟩ fun p_497 =>
            .let_ ⟨.cmp .eq i32 .bool rfl, (.var p_496.1, .var p_497.1, ())⟩ fun p_498 =>
            .jnz (.var p_498.1)
              (.let_ ⟨.zext 32 64, (.imm 26, ())⟩ fun p_499 =>
              .let_ ⟨.mul i64, (.var p_499.1, .imm 4, ())⟩ fun p_500 =>
              .let_ ⟨.add i64, (.var kPtr, .var p_500.1, ())⟩ fun p_501 =>
              .call (as := [i64, i32]) (bs := [i32]) "kitten_compute_failing_cid"
                (.var kPtr, .var ld_491, ()) fun p_502 =>
              .store (t := i32) (.var p_502.1) (.var p_501.1)
                (.let_ ⟨.add i64, (.var hp, .imm 168, ())⟩ fun p_503 =>
                .store (t := i64) (.var (fuel_m - 1#64)) (.var p_503.1)
                  (.let_ ⟨.zext 32 64, (.imm 18, ())⟩ fun p_504 =>
                  .let_ ⟨.mul i64, (.var p_504.1, .imm 4, ())⟩ fun p_505 =>
                  .let_ ⟨.add i64, (.var kPtr, .var p_505.1, ())⟩ fun p_506 =>
                  .store (t := i32) (.imm 20) (.var p_506.1) (.ret (.imm 20, ())))))
              (.let_ ⟨.trunc 32 8, (.imm 1, ())⟩ fun p_507 =>
              .let_ ⟨.zext 8 32, (.var ld_494, ())⟩ fun p_508 =>
              .let_ ⟨.zext 8 32, (.var p_507.1, ())⟩ fun p_509 =>
              .let_ ⟨.cmp .eq i32 .bool rfl, (.var p_508.1, .var p_509.1, ())⟩ fun p_510 =>
              .jnz (.var p_510.1)
                (.let_ ⟨.zext 32 64, (.imm 2, ())⟩ fun p_511 =>
                .let_ ⟨.mul i64, (.var p_511.1, .imm 4, ())⟩ fun p_512 =>
                .let_ ⟨.add i64, (.var kPtr, .var p_512.1, ())⟩ fun p_513 =>
                .let_ ⟨.zext 32 64, (.imm 2, ())⟩ fun p_514 =>
                .let_ ⟨.mul i64, (.var p_514.1, .imm 4, ())⟩ fun p_515 =>
                .let_ ⟨.add i64, (.var kPtr, .var p_515.1, ())⟩ fun p_516 =>
                .load i32 (.var p_516.1) fun ld_517 =>
                .let_ ⟨.add i32, (.var ld_517, .imm 1, ())⟩ fun p_518 =>
                .store (t := i32) (.var p_518.1) (.var p_513.1) (.jump Js_477.1 ()))
                (.jump Js_476.1 (.var ld_491, ()))))
            (.jump Js_476.1 (.imm 4294967295, ()))) .nil)
          fun Js_519 => .jump Js_519.1 ()) m_l := by
  refine wp_while_break_state (brkTs := [i32]) (lpTs := [])
    (β := BitVec 32 × KittenState) (fun bst => (bst.1, ()))
    (fun bst m_b =>
      K2SolveLoopInv E.cap P ks0 bst.2 0xFFFFFFFF#32 ∧ bst.2.max_v = E.mv32 ∧
      ((bst.1 = 0xFFFFFFFF#32 ∧ bst.2.nassump.toNat ≤ bst.2.lvl.toNat) ∨
       (bst.1 ≠ 0xFFFFFFFF#32 ∧ bst.2.lvl.toNat < bst.2.nassump.toNat ∧
        bst.1 = bst.2.assump[bst.2.lvl.toNat]?.getD 0#32 ∧
        bst.1.toNat < 2 * bst.2.nv.toNat ∧ bst.2.vals[bst.1.toNat]? = some 0#8)) ∧
      K2SMem E kPtr bst.2 h hp Rtail m_b)
    (α := KittenState) (fun _ => ()) (fun st => na.toNat - st.lvl.toNat)
    (fun st m_a =>
      K2SolveLoopInv E.cap P ks0 st 0xFFFFFFFF#32 ∧ st.max_v = E.mv32 ∧
      st.nassump = na ∧ K2SMem E kPtr st h hp Rtail m_a) ?_ ?_ ?_
  · rintro _ ⟨dec_lit, ks_a⟩ m_a ⟨hsi_a, hmv_a, hdec, hm_a⟩
    rw [Blocks.get_here]; exact hAfter dec_lit ks_a m_a hsi_a hmv_a hdec hm_a
  · rintro B L0 ks m_a hB hL ⟨hsi, hmv, hna, hm_a⟩
    rw [Blocks.get_here]
    have hsh := kittenInv_shapes_at hE hsi.inv hmv
    have hcl := kittenInv_clauses_at hE hsi.inv hmv
    have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
    have hld2 : loadVal m_a i32 (kPtr + BitVec.ofNat 64 (i32.bytes * 2)) = some ks.lvl :=
      ks_ld_hdr (i := 2) (ks_hdr_lt32 hkh (by decide)) hm_a
    refine ks_wp_ld32 hld2 rfl <| ks_jnz_ult (fun hlvl_lt => ?_) (fun hge => ?_)
    · rw [← hna] at hlvl_lt
      have hmE := (kittenSub_effV_bounds hE).2.1
      have hlvl_as : ks.lvl.toNat < ks.assump.length :=
        hsh.assump_len.symm ▸ Nat.lt_of_lt_of_le hlvl_lt hcl.nassump_le
      let alit := ks.assump[ks.lvl.toNat]'hlvl_as
      have halit_eq : ks.assump[ks.lvl.toNat]?.getD 0#32 = alit := by
        rw [List.getElem?_eq_getElem hlvl_as, Option.getD_some]
      have halit_lt : alit.toNat < 2 * ks.nv.toNat := by
        rw [← halit_eq]; exact hcl.assump_ok ks.lvl.toNat hlvl_lt
      have halit_vl : alit.toNat < ks.vals.length :=
        hsh.vals_len.symm ▸ Nat.lt_of_lt_of_le halit_lt (Nat.mul_le_mul_left 2 hcl.nv_le)
      have hlvl1 : (ks.lvl + 1#32).toNat = ks.lvl.toNat + 1 := ks_add1_32
        (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlvl_lt)
          (Nat.lt_of_le_of_lt hcl.nassump_le (Nat.lt_of_le_of_lt hmE (by decide))))
      refine ks_wp_ld32 hld2 rfl <| ks_wp_ld32 (ks_ld_assump hlvl_as hm_a) rfl <|
        ks_wp_ld8 (ks_ld_vals halit_vl hm_a) rfl <|
        ks_u8_jnz_eq
          (fun hav2 => k2s_assump_fals_wp hCompFail hE hfin hno_inc hfuel_le1 hsi hmv hlvl_lt
            halit_eq halit_lt ((List.getElem?_eq_getElem halit_vl).trans (congrArg some hav2)) hm_a)
          (fun hne2 => ks_u8_jnz_eq (fun hav1 => ?_) (fun hne1 => ?_))
      · have hav1' : ks.vals[(ks.assump[ks.lvl.toNat]?.getD 0#32).toNat]? = some 1#8 :=
          halit_eq.symm ▸ (List.getElem?_eq_getElem halit_vl).trans (congrArg some hav1)
        have hsi' := k2_inc_lvl_sat_preserves hE.1 hsi.inv hsi.sync hsi.frame
          hsi.assumpBelow hsi.late hlvl_lt hav1'
        exact ks_wp_inc_lvl hkh hm_a fun m_inc hm_inc =>
          head_wp_jump rfl rfl <| hL (ksSetLvl ks (ks.lvl + 1#32)) m_inc
            (by dsimp only [ksSetLvl]; rw [hlvl1, ← hna]; exact Nat.sub_succ_lt_self _ _ hlvl_lt)
            ⟨hsi', hmv, hna, hm_inc⟩
      · have hav0 : ks.vals[alit.toNat]? = some 0#8 := by
          have hdom := hsi.inv.assign.vals_dom alit.toNat halit_lt
          rw [List.getElem?_eq_getElem halit_vl, Option.getD_some] at hdom
          rcases hdom with h0 | h1 | h2
          · rw [List.getElem?_eq_getElem halit_vl, h0]
          · exact absurd h1 hne1
          · exact absurd h2 hne2
        have halit_ne : alit ≠ 0xFFFFFFFF#32 := ks_ne_ff_of_lt halit_lt
          (Nat.le_trans (Nat.mul_le_mul_left 2 hcl.nv_le)
            (Nat.le_trans (Nat.mul_le_mul_left 2 hmE) (by decide)))
        exact head_wp_jump rfl rfl <| hB (alit, ks) m_a
          ⟨hsi, hmv, Or.inr ⟨halit_ne, hlvl_lt, halit_eq.symm, halit_lt, hav0⟩, hm_a⟩
    · rw [← hna] at hge
      exact head_wp_jump rfl rfl <| hB (0xFFFFFFFF#32, ks) m_a ⟨hsi, hmv, Or.inl ⟨rfl, hge⟩, hm_a⟩
  · intro _ _ _ hL0
    exact head_wp_jump rfl rfl (hL0 km m_l ⟨hsi_m, hmv_m, hna_eq, hm_l⟩)

private theorem k2s_assump_dec_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 ks_a : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {dec_lit : BitVec 32}
    {fuel_m : BitVec 64} {m_a : Mem 64} {Jm : Cont [i32, i64]}
    (hE : E.Valid)
    (hfuel_le1 : (fuel_m - 1#64).toNat ≤ h.fuel.toNat)
    (hfuel_sub : (fuel_m - 1#64).toNat = fuel_m.toNat - 1)
    (hfuel_pos : 0 < fuel_m.toNat)
    (hsi_a : K2SolveLoopInv E.cap P ks0 ks_a 0xFFFFFFFF#32)
    (hmv_a : ks_a.max_v = E.mv32)
    (hlvl_lt : ks_a.lvl.toNat < ks_a.nassump.toNat)
    (hdec_eq : dec_lit = ks_a.assump[ks_a.lvl.toNat]?.getD 0#32)
    (hdec_lt : dec_lit.toNat < 2 * ks_a.nv.toNat)
    (hdec_0 : ks_a.vals[dec_lit.toNat]? = some 0#8)
    (hm_a : K2SMem E kPtr ks_a h hp Rtail m_a)
    (ih_m : K2LoopIh E P ks0 kPtr h hp Rtail fuel_m Jm) :
    wp Γ Q X
      (.let_ ⟨.zext 32 64, (.imm 2, ())⟩ fun p =>
       .let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p =>
       .let_ ⟨.add i64, (.var kPtr, .var p.1, ())⟩ fun p1 =>
       .let_ ⟨.zext 32 64, (.imm 2, ())⟩ fun p =>
       .let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p =>
       .let_ ⟨.add i64, (.var kPtr, .var p.1, ())⟩ fun p2 =>
       .load i32 (.var p2.1) fun ld =>
       .let_ ⟨.add i32, (.var ld, .imm 1, ())⟩ fun p3 =>
       .store (t := i32) (.var p3.1) (.var p1.1)
         (.call (as := [i64, i32, i32]) (bs := []) "kitten_assign"
            (.var kPtr, .var dec_lit, .imm 4294967295, ()) fun _ =>
          .call (as := [i64]) (bs := [i32]) "kitten_propagate" (.var kPtr, ()) fun p4 =>
          .jump Jm (.var p4.1, .var (fuel_m - 1#64), ()))) m_a := by
  have hsh_a := kittenInv_shapes_at hE hsi_a.inv hmv_a
  have hcl_a := kittenInv_clauses_at hE hsi_a.inv hmv_a
  have hkh_a : (kittenHdrWords ks_a).length = 32 := kittenHdrWords_length hsh_a.hdrTail_len
  have hte_lt := kitten_trl_end_lt_of_unassigned hsh_a hcl_a.nv_le
    hsi_a.inv.assign hdec_lt (by rw [hdec_0]; rfl)
  obtain ⟨hinv_l, hsync_l, hlvl_ne0, hdec_l⟩ :=
    k2_assign_lvl_inc_pre hE hsi_a.inv hmv_a hsi_a.sync hsi_a.lvlup
  exact ks_wp_inc_lvl hkh_a hm_a fun m_al hm_al =>
    k2s_assign_prop_jump_wp hAssign hProp hE hinv_l hsync_l hmv_a hdec_lt hte_lt hdec_0
      hlvl_ne0 hdec_l hfuel_le1 hfuel_sub hfuel_pos
      (k2_decide_step_preserves hE.1 hsi_a.inv hsi_a.sync hsi_a.frame
        hsi_a.lvlup hsi_a.assumpBelow hsi_a.late hdec_lt hdec_0 (Or.inl ⟨hlvl_lt, hdec_eq⟩))
      hm_al ih_m

private theorem k2_solve_decide_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 km : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {pick3 phase : BitVec 32}
    {fuel_m : BitVec 64} {m_v3 : Mem 64} {Jm : Cont [i32, i64]}
    (hE : E.Valid) (hfin : K2Fin E P ks0 kPtr h hp Rtail Q)
    (hno_inc : ¬ (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32))
    (hfuel_le1 : (fuel_m - 1#64).toNat ≤ h.fuel.toNat)
    (hfuel_sub : (fuel_m - 1#64).toNat = fuel_m.toNat - 1)
    (hfuel_pos : 0 < fuel_m.toNat)
    (hsi_m : K2SolveLoopInv E.cap P ks0 km 0xFFFFFFFF#32) (hmv_m : km.max_v = E.mv32)
    (hsh_m : km.ShapesOk E) (hnv_m : km.nv.toNat ≤ E.effV)
    (hge : km.nassump.toNat ≤ km.lvl.toNat)
    (hpick3 : K2PickOk km pick3) (hm_v3 : K2SMem E kPtr km h hp Rtail m_v3)
    (ih_m : K2LoopIh E P ks0 kPtr h hp Rtail fuel_m Jm) :
    wp Γ Q X
      (.let_ ⟨.cmp .eq i32 .bool rfl, (.var pick3, .imm 4294967295, ())⟩ fun p =>
      .jnz (.var p.1)
        (.let_ ⟨.add i64, (.var hp, .imm 168, ())⟩ fun p =>
        .store (t := i64) (.var (fuel_m - 1#64)) (.var p.1)
          (.let_ ⟨.zext 32 64, (.imm 18, ())⟩ fun p =>
          .let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p =>
          .let_ ⟨.add i64, (.var kPtr, .var p.1, ())⟩ fun p =>
          .store (t := i32) (.imm 10) (.var p.1) (.ret (.imm 10, ()))))
        (.let_ ⟨.zext 32 64, (.imm 9, ())⟩ fun p =>
        .let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p =>
        .let_ ⟨.add i64, (.var kPtr, .var p.1, ())⟩ fun p =>
        .store (t := i32) (.var pick3) (.var p.1)
          (.let_ ⟨.zext 32 64, (.var pick3, ())⟩ fun p =>
          .let_ ⟨.mul i64, (.var p.1, .imm 4, ())⟩ fun p =>
          .let_ ⟨.add i64, (.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)), .var p.1, ())⟩ fun p =>
          .load i32 (.var p.1) fun ld =>
          .let_ ⟨.xor i32, (.var ld, .var phase, ())⟩ fun p =>
          .let_ ⟨.and i32, (.var p.1, .imm 1, ())⟩ fun p =>
          .let_ ⟨.zext 32 64, (.imm 2, ())⟩ fun p_1 =>
          .let_ ⟨.mul i64, (.var p_1.1, .imm 4, ())⟩ fun p_2 =>
          .let_ ⟨.add i64, (.var kPtr, .var p_2.1, ())⟩ fun p_3 =>
          .let_ ⟨.zext 32 64, (.imm 2, ())⟩ fun p_4 =>
          .let_ ⟨.mul i64, (.var p_4.1, .imm 4, ())⟩ fun p_5 =>
          .let_ ⟨.add i64, (.var kPtr, .var p_5.1, ())⟩ fun p_6 =>
          .load i32 (.var p_6.1) fun ld =>
          .let_ ⟨.add i32, (.var ld, .imm 1, ())⟩ fun p_7 =>
          .store (t := i32) (.var p_7.1) (.var p_3.1)
            (.let_ ⟨.shl i32, (.var pick3, .imm 1, ())⟩ fun p_8 =>
            .let_ ⟨.or i32, (.var p_8.1, .var p.1, ())⟩ fun p =>
            .call (as := [i64, i32, i32]) (bs := []) "kitten_assign"
              (.var kPtr, .var p.1, .imm 4294967295, ()) fun _ =>
            .call (as := [i64]) (bs := [i32]) "kitten_propagate" (.var kPtr, ()) fun p =>
            .jump Jm (.var p.1, .var (fuel_m - 1#64), ()))))) m_v3 := by
  refine ks_jnz_eq (fun _ =>
    k2s_fuel_status_ret_wp hE hmv_m hfin hno_inc hfuel_le1 (Or.inr (Or.inl rfl))
      (fun h20 => absurd h20 (by decide)) hsi_m.inv hsi_m.sync hsi_m.frame hm_v3)
    fun hpk_ne => ?_
  rcases hpick3 with rfl | ⟨hpk_lt, hpk_val⟩
  · exact absurd rfl hpk_ne
  have hpk_eff : pick3.toNat < E.effV := Nat.lt_of_lt_of_le hpk_lt hnv_m
  have hpk_fl : pick3.toNat < km.flags.length := hsh_m.flags_len.symm ▸ hpk_eff
  let ks_q := ksSetQsearch km pick3
  let ph : BitVec 32 := ((km.flags[pick3.toNat]'hpk_fl) ^^^ phase) &&& 1#32
  have hph_eq : (km.flags[pick3.toNat]?.getD 0#32 ^^^ phase) &&& 1#32 = ph := by
    dsimp only [ph]; rw [List.getElem?_eq_getElem hpk_fl, Option.getD_some]
  let lit_d := (pick3 <<< (1 : Nat)) ||| ph
  let ks_l := ksSetLvl ks_q (ks_q.lvl + 1#32)
  have hph_lt : ph.toNat < 2 := ks_and1_lt2 _
  have hmE := (kittenSub_effV_bounds hE).2.1
  have hlit_d := k2_bv32_shl1_or_bit hpk_lt hnv_m hmE hph_lt
  have h2pk_nv : 2 * pick3.toNat < 2 * km.nv.toNat := Nat.mul_lt_mul_of_pos_left hpk_lt (by decide)
  have h2pk_eff : 2 * pick3.toNat < 2 * E.effV := Nat.mul_lt_mul_of_pos_left hpk_eff (by decide)
  have hlit_0 : ks_l.vals[lit_d.toNat]? = some 0#8 := by
    rcases (Nat.lt_succ_iff_lt_or_eq.mp hph_lt) with h0 | h1
    · rw [hlit_d.1, Nat.lt_one_iff.mp h0, Nat.add_zero]
      exact k2_vals_some hsh_m h2pk_eff hpk_val
    · have hxor := ks_2mul_xor1 pick3.toNat
      rw [hlit_d.1, h1, hxor]
      exact k2_vals_some hsh_m (hxor ▸ ks_2mul_succ_lt hpk_eff)
        (kitten_vals_xor1_zero hsi_m.inv h2pk_nv hpk_val)
  have hprep := k2_solve_decide_prep hE hsi_m.inv hmv_m hsi_m.sync
    hsi_m.frame hsi_m.lvlup hsi_m.assumpBelow hsi_m.late (phase := phase) hpk_lt hpk_val hge
  have hte_lt : ks_l.trl_end.toNat < ks_l.nv.toNat := hprep.2.1
  have hpost_d : K2DecStepPost E P ks0 (kittenAssignStep ks_l lit_d 0xFFFFFFFF#32) := by
    dsimp only [lit_d]; rw [← hph_eq]; exact hprep.2.2
  have hinv_q := k2_inv_set_qsearch hsi_m.inv pick3
  have hkh_m : (kittenHdrWords km).length = 32 := kittenHdrWords_length hsh_m.hdrTail_len
  have hkh_q : (kittenHdrWords ks_q).length = 32 := hkh_m
  obtain ⟨hinv_l, hsync_l, hlvl_ne0, hdec_l⟩ :=
    k2_assign_lvl_inc_pre hE hinv_q hmv_m (kittenTrailSynced_cast hsi_m.sync) hsi_m.lvlup
  exact ks_wp_st32 (ks_st_qsearch pick3 hkh_m hm_v3) rfl rfl fun m_qs hm_qs =>
    ks_wp_ld32 (ks_ld_flags (ks := ks_q) hpk_fl hm_qs) rfl <|
    head_wp_xor rfl rfl <| head_wp_and rfl rfl <| ks_wp_inc_lvl hkh_q hm_qs fun m_d hm_d =>
    head_wp_shl_imm (c := 1) rfl (by decide) <| head_wp_or rfl rfl <|
    k2s_assign_prop_jump_wp hAssign hProp hE hinv_l hsync_l hmv_m hlit_d.2 hte_lt hlit_0
      hlvl_ne0 hdec_l hfuel_le1 hfuel_sub hfuel_pos hpost_d hm_d ih_m

/-! ## 2. Factored Pure-AST Shell Combinators (Zero Extra `c0_subexpr`) -/

private theorem k2s_after_assump_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 ks_a : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop}
    {tlim confl_m dec_lit : BitVec 32} {fuel_m : BitVec 64}
    {B : Cont [i32, i64]} {m_a : Mem 64}
    {kUnsat kAssumpDec kPickDec : Expr Val Cont [i64]}
    (hE : E.Valid) (hconfl_ff : confl_m = 0xFFFFFFFF#32)
    (hfuel_le1 : (fuel_m - 1#64).toNat ≤ h.fuel.toNat)
    (hsi_a : K2SolveLoopInv E.cap P ks0 ks_a 0xFFFFFFFF#32)
    (hmv_a : ks_a.max_v = E.mv32) (hm_a : K2SMem E kPtr ks_a h hp Rtail m_a)
    (hB : ∀ (bst : BitVec 32 × BitVec 64 × KittenState) (mEx : Mem 64),
      (bst.2.1.toNat ≤ h.fuel.toNat ∧ K2SolveLoopInv E.cap P ks0 bst.2.2 bst.1 ∧
        K2SMem E kPtr bst.2.2 h hp Rtail mEx) → B (bst.1, bst.2.1, ()) mEx)
    (hUnsat : wp Γ Q X kUnsat m_a)
    (hAssumpDec : dec_lit ≠ 0xFFFFFFFF#32 → wp Γ Q X kAssumpDec m_a)
    (hPickDec : dec_lit = 0xFFFFFFFF#32 → wp Γ Q X kPickDec m_a) :
    wp Γ Q X
      (.let_ ⟨.zext 32 64, (.imm 5, ())⟩ fun p1 =>
       .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
       .let_ ⟨.add i64, (.var kPtr, .var p2.1, ())⟩ fun p3 =>
       .load i32 (.var p3.1) fun ld1 =>
       .let_ ⟨.cmp .eq i32 .bool rfl, (.var ld1, .imm 0, ())⟩ fun c1 =>
       .jnz (.var c1.1) kUnsat
         (.let_ ⟨.zext 32 64, (.imm 11, ())⟩ fun p4 =>
          .let_ ⟨.mul i64, (.var p4.1, .imm 4, ())⟩ fun p5 =>
          .let_ ⟨.add i64, (.var kPtr, .var p5.1, ())⟩ fun p6 =>
          .load i32 (.var p6.1) fun ld2 =>
          .let_ ⟨.cmp .uge i32 .bool rfl, (.var ld2, .var tlim, ())⟩ fun c2 =>
          .jnz (.var c2.1) (.jump B (.var confl_m, .var (fuel_m - 1#64), ()))
            (.let_ ⟨.cmp .ne i32 .bool rfl, (.var dec_lit, .imm 4294967295, ())⟩ fun c3 =>
             .jnz (.var c3.1) kAssumpDec kPickDec))) m_a := by
  have hsh_a := kittenInv_shapes_at hE hsi_a.inv hmv_a
  have hkh_a : (kittenHdrWords ks_a).length = 32 := kittenHdrWords_length hsh_a.hdrTail_len
  exact ks_wp_ld32 (ks_ld_hdr (i := 5) (ks_hdr_lt32 hkh_a (by decide)) hm_a) rfl <|
    ks_jnz_eq (fun _ => hUnsat) fun _ =>
      ks_wp_ld32 (ks_ld_hdr (i := 11) (ks_hdr_lt32 hkh_a (by decide)) hm_a) rfl <|
      ks_jnz_uge
        (fun _ => head_wp_jump rfl rfl <| hB (confl_m, fuel_m - 1#64, ks_a) m_a
          ⟨hfuel_le1, by rw [hconfl_ff]; exact hsi_a, hm_a⟩)
        (fun _ => ks_jnz_ne hAssumpDec hPickDec)

private theorem k2s_loop_head_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {ks0 ks_p : KittenState} {kPtr : BitVec 64}
    {h : FullHdr} {hp : BitVec 64} {Rtail : Mem 64 → Prop} {confl_p : BitVec 32} {m_p : Mem 64}
    {kExit : Tup Val [i32, i64] → Expr Val Cont [i64]}
    {kConfl0 : Tup Val [i32, i64] → Tup Val [i64] → Expr Val Cont [i64]}
    {kConflAna : Tup Cont [[i32, i64]] → Tup Val [i32, i64] → Tup Val [i64] → Expr Val Cont [i64]}
    {kAssump : Val i32 → Val i32 → Tup Cont [[i32, i64]] → Tup Cont [[i32, i64]] →
      Tup Val [i32, i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hE : E.Valid) (hmv0 : ks0.max_v = E.mv32)
    (hkh_p : (kittenHdrWords ks_p).length = 32) (hc_ff : confl_p = 0xFFFFFFFF#32)
    (hframe_p : K2SolveFrame E.cap ks0 ks_p)
    (hsi_p : K2SolveLoopInv E.cap P ks0 ks_p 0xFFFFFFFF#32)
    (hm_p : K2SMem E kPtr ks_p h hp Rtail m_p)
    (hExit : ∀ (c_ex : BitVec 32) (fuel_ex : BitVec 64) (ks_ex : KittenState) (mEx : Mem 64),
      fuel_ex.toNat ≤ h.fuel.toNat → ks_ex.max_v = E.mv32 →
      KittenInv E.cap P ks_ex → KittenTrailSynced ks_ex → K2SolveFrame E.cap ks0 ks_ex →
      K2SMem E kPtr ks_ex h hp Rtail mEx → wp Γ Q X (kExit (c_ex, fuel_ex, ())) mEx)
    (hConfl0 : ∀ (confl_m : BitVec 32) (fuel_m : BitVec 64) (km : KittenState) (m_l : Mem 64),
      confl_m ≠ 0xFFFFFFFF#32 → km.lvl = 0#32 → (fuel_m - 1#64).toNat ≤ h.fuel.toNat →
      K2SolveLoopInv E.cap P ks0 km confl_m → km.max_v = E.mv32 →
      K2SMem E kPtr km h hp Rtail m_l →
      wp Γ Q X (kConfl0 (confl_m, fuel_m, ()) (fuel_m - 1#64, ())) m_l)
    (hConflAna : ∀ (Jm : Cont [i32, i64]) (confl_m : BitVec 32) (fuel_m : BitVec 64)
        (km : KittenState) (m_l : Mem 64),
      confl_m ≠ 0xFFFFFFFF#32 → km.lvl ≠ 0#32 → (fuel_m - 1#64).toNat ≤ h.fuel.toNat →
      (fuel_m - 1#64).toNat = fuel_m.toNat - 1 → 0 < fuel_m.toNat →
      K2SolveLoopInv E.cap P ks0 km confl_m → km.max_v = E.mv32 →
      K2SMem E kPtr km h hp Rtail m_l → K2LoopIh E P ks0 kPtr h hp Rtail fuel_m Jm →
      wp Γ Q X (kConflAna (Jm, ()) (confl_m, fuel_m, ()) (fuel_m - 1#64, ())) m_l)
    (hAssump : ∀ (B Jm : Cont [i32, i64]) (confl_m : BitVec 32) (fuel_m : BitVec 64)
        (km : KittenState) (m_l : Mem 64),
      confl_m = 0xFFFFFFFF#32 → (fuel_m - 1#64).toNat ≤ h.fuel.toNat →
      (fuel_m - 1#64).toNat = fuel_m.toNat - 1 → 0 < fuel_m.toNat →
      K2SolveLoopInv E.cap P ks0 km 0xFFFFFFFF#32 → km.max_v = E.mv32 →
      km.nassump = ks_p.nassump → K2SMem E kPtr km h hp Rtail m_l →
      (∀ (bst : BitVec 32 × BitVec 64 × KittenState) (mEx : Mem 64),
        (bst.2.1.toNat ≤ h.fuel.toNat ∧ K2SolveLoopInv E.cap P ks0 bst.2.2 bst.1 ∧
          K2SMem E kPtr bst.2.2 h hp Rtail mEx) → B (bst.1, bst.2.1, ()) mEx) →
      K2LoopIh E P ks0 kPtr h hp Rtail fuel_m Jm →
      wp Γ Q X (kAssump ks_p.nassump ((kittenHdrWords ks_p)[19]'(ks_hdr_lt32 hkh_p (by decide)))
        (B, ()) (Jm, ()) (confl_m, fuel_m, ()) (fuel_m - 1#64, ())) m_l) :
    wp Γ Q X
      (.let_ ⟨.zext 32 64, (.imm 15, ())⟩ fun p1 =>
       .let_ ⟨.mul i64, (.var p1.1, .imm 4, ())⟩ fun p2 =>
       .let_ ⟨.add i64, (.var kPtr, .var p2.1, ())⟩ fun p3 =>
       .load i32 (.var p3.1) fun na =>
       .let_ ⟨.zext 32 64, (.imm 19, ())⟩ fun p4 =>
       .let_ ⟨.mul i64, (.var p4.1, .imm 4, ())⟩ fun p5 =>
       .let_ ⟨.add i64, (.var kPtr, .var p5.1, ())⟩ fun p6 =>
       .load i32 (.var p6.1) fun phase =>
       .let_ ⟨.add i64, (.var hp, .imm 168, ())⟩ fun p7 =>
       .load i64 (.var p7.1) fun fl0 =>
       .group (sig := [[i32, i64]]) (fun _ => .cons kExit .nil) fun JsB =>
       .group (sig := [[i32, i64]]) (fun JsL => .cons (fun p =>
         .let_ ⟨.cmp .ugt i64 .bool rfl, (.var p.2.1, .imm 0, ())⟩ fun c1 =>
         .jnz (.var c1.1)
           (.let_ ⟨.sub i64, (.var p.2.1, .imm 1, ())⟩ fun fl1 =>
            .let_ ⟨.cmp .ne i32 .bool rfl, (.var p.1, .imm 4294967295, ())⟩ fun c2 =>
            .jnz (.var c2.1)
              (.let_ ⟨.zext 32 64, (.imm 2, ())⟩ fun q1 =>
               .let_ ⟨.mul i64, (.var q1.1, .imm 4, ())⟩ fun q2 =>
               .let_ ⟨.add i64, (.var kPtr, .var q2.1, ())⟩ fun q3 =>
               .load i32 (.var q3.1) fun lv =>
               .let_ ⟨.cmp .eq i32 .bool rfl, (.var lv, .imm 0, ())⟩ fun c3 =>
               .jnz (.var c3.1) (kConfl0 p fl1) (kConflAna JsL p fl1))
              (kAssump na phase JsB JsL p fl1))
           (.jump JsB.1 (.var p.1, .var p.2.1, ()))) .nil)
         fun JsL => .jump JsL.1 (.var confl_p, .var fl0, ())) m_p := by
  refine ks_wp_ld32 (ks_ld_hdr (i := 15) (ks_hdr_lt32 hkh_p (by decide)) hm_p) rfl <|
    ks_wp_ld32 (ks_ld_hdr (i := 19) (ks_hdr_lt32 hkh_p (by decide)) hm_p) rfl <|
    ks_wp_ld_fuel hm_p ?_
  refine wp_while_break_state (brkTs := [i32, i64]) (lpTs := [i32, i64])
    (β := BitVec 32 × BitVec 64 × KittenState)
    (fun bst => (bst.1, bst.2.1, ()))
    (fun bst mEx => bst.2.1.toNat ≤ h.fuel.toNat ∧
      K2SolveLoopInv E.cap P ks0 bst.2.2 bst.1 ∧ K2SMem E kPtr bst.2.2 h hp Rtail mEx)
    (α := BitVec 32 × KittenState × BitVec 64)
    (fun st => (st.1, st.2.2, ())) (fun st => st.2.2.toNat)
    (fun st m_l => st.2.2.toNat ≤ h.fuel.toNat ∧
      K2SolveLoopInv E.cap P ks0 st.2.1 st.1 ∧ K2SMem E kPtr st.2.1 h hp Rtail m_l) ?_ ?_ ?_
  · rintro _ ⟨c_ex, fuel_ex, ks_ex⟩ mEx ⟨hfuel_ex, hsi_ex, hmEx⟩
    rw [Blocks.get_here]
    exact hExit c_ex fuel_ex ks_ex mEx hfuel_ex (hsi_ex.frame.tail.2.1.trans hmv0)
      hsi_ex.inv hsi_ex.sync hsi_ex.frame hmEx
  · rintro B Jm ⟨confl_m, km, fuel_m⟩ m_l hB ih_m ⟨hfuel_m, hsi_m, hm_l⟩
    rw [Blocks.get_here]; dsimp only at hfuel_m hsi_m hm_l ⊢
    have hmv_m : km.max_v = E.mv32 := hsi_m.frame.tail.2.1.trans hmv0
    have hsh_m := kittenInv_shapes_at hE hsi_m.inv hmv_m
    have hkh_m : (kittenHdrWords km).length = 32 := kittenHdrWords_length hsh_m.hdrTail_len
    have hna_eq_p : km.nassump = ks_p.nassump := hsi_m.frame.nassump.trans hframe_p.nassump.symm
    refine ks_jnz_ugt (fun hfuel_pos => ?_)
      (fun _ => head_wp_jump rfl rfl (hB (confl_m, fuel_m, km) m_l ⟨hfuel_m, hsi_m, hm_l⟩))
    have hfuel_sub : (fuel_m - 1#64).toNat = fuel_m.toNat - 1 := ks_sub1_64 hfuel_pos
    have hfuel_le1 : (fuel_m - 1#64).toNat ≤ h.fuel.toNat :=
      hfuel_sub ▸ Nat.le_trans (Nat.sub_le _ 1) hfuel_m
    refine head_wp_sub rfl rfl <| ks_jnz_ne (fun hconfl_ne => ?_) (fun hconfl_ff => ?_)
    · exact ks_wp_ld32 (ks_ld_hdr (i := 2) (ks_hdr_lt32 hkh_m (by decide)) hm_l) rfl <|
        ks_jnz_eq
          (fun hlvl0 => hConfl0 confl_m fuel_m km m_l hconfl_ne hlvl0 hfuel_le1 hsi_m hmv_m hm_l)
          (fun hlvl_ne => hConflAna Jm confl_m fuel_m km m_l hconfl_ne hlvl_ne hfuel_le1
            hfuel_sub hfuel_pos hsi_m hmv_m hm_l ih_m)
    · exact hAssump B Jm confl_m fuel_m km m_l hconfl_ff hfuel_le1 hfuel_sub hfuel_pos
        (by rwa [hconfl_ff] at hsi_m) hmv_m hna_eq_p hm_l hB ih_m
  · intro _ _ _ hJm; rw [hc_ff]
    exact head_wp_jump rfl rfl
      (hJm (0xFFFFFFFF#32, ks_p, h.fuel) m_p ⟨Nat.le_refl _, hsi_p, hm_p⟩)

/-! ## 3. Full-Strength `Func.wp` Proof for `kitten_solve` -/

/-- Full-strength `FullMem`-free `Func.wp` proof for `kitten_solve`. -/
public theorem kitten_solve_full_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hRecIncons : Γ.Has "kitten_record_inconsistent_cid" kittenRecordInconsistentCidSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    (hAna : Γ.Has "kitten_analyze" kittenAnalyzeSpec)
    (hCompFail : Γ.Has "kitten_compute_failing_cid" kittenComputeFailingCidSpec) :
    ∀ (hp tick_lim : BitVec 64) (P : (Nat → Bool) → Prop) (h : FullHdr)
      (scr : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      KittenSolveFullPre P h scr →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m →
      (∀ (r fuel' : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
        KittenSolveFullPost P h scr scr' r fuel' →
        (Eq ({ h with fuel := fuel' }.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (r, ()) m') →
      Func.wp Γ kitten_solve_body (hp, tick_lim, ()) m Q X := by
  intro hp tick_lim P h scr R m Q X hpre hm hQ
  have hfin_all := fun (r fuel' : BitVec 64) => k2_solve_post_finish hpre hQ r fuel'
  fsplit_wp (k2s_entry_wp hMaxV hpre hm)
  intro L ks0 E kPtr hE hinv0 hmv0 hm0
  let Rtail := array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R
  have hfin : K2Fin E P ks0 kPtr h hp Rtail Q := hfin_all
  clear hm hpre hQ hMaxV hfin_all
  refine k2_solve_v2_prelude_wp hRecIncons hAssign hProp hE hinv0 hmv0 hfin hm0 ?_
  intro tlim confl_p ks_p m_p hno_inc hkh_p hc_ff hframe_p hsi_p hm_p
  clear hinv0 hm0
  refine k2s_loop_head_wp hE hmv0 hkh_p hc_ff hframe_p hsi_p hm_p ?_ ?_ ?_ ?_
  · intro _ fuel_ex ks_ex mEx hfuel_ex hmv_ex hinv_ex hsync_ex hfr_ex hmEx
    exact k2s_fuel_status_ret_wp hE hmv_ex hfin hno_inc hfuel_ex
      (Or.inl rfl) (fun h20 => absurd h20 (by decide)) hinv_ex hsync_ex hfr_ex hmEx
  · intro confl_m fuel_m km m_l hconfl_ne hlvl0_m hfuel_le1 hsi_m hmv_m hm_l
    exact k2_solve_confl_lvl0_wp hRecIncons hE hfin hno_inc hconfl_ne
      hlvl0_m hfuel_le1 hsi_m hmv_m hm_l
  · intro Jm confl_m fuel_m km m_l hconfl_ne hlvl_ne0 hfuel_le1 hfuel_sub hfuel_pos
      hsi_m hmv_m hm_l ih_m
    exact k2_solve_confl_analyze_wp hAna hProp hE hfin hno_inc hconfl_ne hlvl_ne0
      hfuel_le1 hfuel_sub hfuel_pos hsi_m hmv_m hm_l ih_m
  · intro B Jm confl_m fuel_m km m_l hconfl_ff hfuel_le1 hfuel_sub hfuel_pos
      hsi_m hmv_m hna_eq_p hm_l hB ih_m
    refine k2_solve_assump_loop_wp hCompFail hE hfin hno_inc hfuel_le1
      hsi_m hmv_m hna_eq_p hm_l fun dec_lit ks_a m_a hsi_a hmv_a hdec hm_a => ?_
    refine k2s_after_assump_wp hE hconfl_ff hfuel_le1 hsi_a hmv_a hm_a hB ?_ ?_ ?_
    · exact k2s_fuel_status_ret_wp hE hmv_a hfin hno_inc hfuel_le1
        (Or.inr (Or.inl rfl)) (fun h20 => absurd h20 (by decide))
        hsi_a.inv hsi_a.sync hsi_a.frame hm_a
    · intro hdec_ne
      rcases hdec with ⟨hff, _⟩ | ⟨_, hlvl_lt, hdec_eq, hdec_lt, hdec_0⟩
      · exact absurd hff hdec_ne
      exact k2s_assump_dec_wp hAssign hProp hE hfuel_le1 hfuel_sub hfuel_pos hsi_a hmv_a
        hlvl_lt hdec_eq hdec_lt hdec_0 hm_a ih_m
    · intro hdec_ff
      rcases hdec with ⟨_, hge_a⟩ | ⟨hne, _⟩
      · have hsh_a := kittenInv_shapes_at hE hsi_a.inv hmv_a
        have hcl_a := kittenInv_clauses_at hE hsi_a.inv hmv_a
        refine k2s_pick_dec_wp hE hsh_a hcl_a.nv_le hsi_a.frame.nv hm_a
          fun _ pick3 m_v3 hpick3 hm_v3 => ?_
        exact k2_solve_decide_step_wp hAssign hProp hE hfin hno_inc hfuel_le1
          hfuel_sub hfuel_pos hsi_a hmv_a hsh_a hcl_a.nv_le hge_a hpick3 hm_v3 ih_m
      · exact absurd hdec_ff hne

/-! ## 4. Public `kittenSolveFullSpec` Wrapper -/

/-- Public `kittenSolveFullSpec` `Func.wp` theorem derived directly from `kitten_solve_full_wp`. -/
public theorem kitten_solve_full_wp_spec (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hRecIncons : Γ.Has "kitten_record_inconsistent_cid" kittenRecordInconsistentCidSpec)
    (hAssign : Γ.Has "kitten_assign" kittenAssignSpec)
    (hProp : Γ.Has "kitten_propagate" kittenPropagateSpec)
    (hAna : Γ.Has "kitten_analyze" kittenAnalyzeSpec)
    (hCompFail : Γ.Has "kitten_compute_failing_cid" kittenComputeFailingCidSpec) :
    ∀ args m Q X, kittenSolveFullSpec args m Q X → Func.wp Γ kitten_solve_body args m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m Q X ⟨P, h, scr, R, hpre, hm, hQ⟩
  exact kitten_solve_full_wp Γ hMaxV hRecIncons hAssign hProp hAna hCompFail hp tick_lim P h scr R
    m Q X hpre hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
