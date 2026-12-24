module

public import LeanQbe.T.Examples.Kissat.Spec.Factor
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Src.Factor
import LeanQbe.T.Examples.Kissat.Proofs.Factor.CommitPhase2
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Spec.Clause

/-! ## 0. Pure Arithmetic, Separation & `O(1)` `FC.Head` Micro-Kit -/

private theorem fc_addr_u64 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]; rfl)
private theorem fc_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  rw [fc_addr_u64, Common.bv32_setWidth64_toNat]
private theorem fc_off2 (x : BitVec 32) : (BitVec.setWidth 64 x + 2#64).toNat = x.toNat + 2 := by
  rw [BitVec.toNat_add, Common.bv32_setWidth64_toNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right x.isLt 2) (by decide))]
private theorem fc_div2_lt {a b : Nat} (h : a < 2 * b) : a / 2 < b :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (Nat.mul_comm 2 b ▸ h)
private theorem fc_sub_succ_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem fc_add_lt_le {a b c d : Nat} (hb : b < c) (hle : a + c ≤ d) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb a) hle
private theorem fc_scap_lt32 {h : FullHdr} (hb : FactorHdrBounds h) :
    h.scratch_cap.toNat < 2 ^ 32 := Nat.lt_trans hb.scratch_cap_lt (by decide)
private theorem fc_sc_lt32 (n : Nat) : factorStepsCap n < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (factorStepsCap_le n) (by decide)
private theorem fc_add1_lt32 {a b : Nat} (h : a < b) (hb : b < 2 ^ 32) : a + 1 < 2 ^ 32 :=
  Nat.lt_of_le_of_lt h hb
private theorem fc_2mul_add1_lt {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b := by
  have h1 := Nat.mul_le_mul_left 2 h; rw [Nat.mul_succ] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1

section SepKit
variable {H A1 A2 A3 A4 A5 A6 A7 A8 A9 Rest A B C R : Mem 64 → Prop}
private theorem fc_sw : ((A ⋆ B) ⋆ C) = ((A ⋆ C) ⋆ B) := by
  rw [sep_assoc, sep_comm B C, ← sep_assoc]
private theorem fc_s2 : (A ⋆ B ⋆ C) = (B ⋆ A ⋆ C) := by rw [sep_comm A B]
private theorem fc_cm_hdr_eq : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R)) =
    (H ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R))) := by repeat rw [sep_assoc H]
private theorem fc_cm_ar_eq : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R)) =
    (A3 ⋆ (H ⋆ A1 ⋆ A2 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R))) := by
  rw [sep_comm (H ⋆ A1 ⋆ A2) A3]; repeat rw [sep_assoc A3]
private theorem fc_cm_fl_eq : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R)) =
    (A7 ⋆ (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R))) := by
  rw [sep_comm (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6) A7]; repeat rw [sep_assoc A7]
private theorem fc_cm_sb_eq : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R)) =
    (A9 ⋆ (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ Rest ⋆ R)) := by
  rw [sep_comm (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8) A9, sep_assoc A9,
    ← sep_assoc (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8) Rest]
private theorem fc_cm_hdr_sb_eq : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R)) =
    (H ⋆ A9 ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ Rest ⋆ R)) := by
  rw [fc_cm_hdr_eq, sep_comm (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8) A9, sep_assoc A9,
    ← sep_assoc (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8) Rest, ← sep_assoc H A9]
private theorem fc_cm_hdr_rw_eq : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R)) =
    (H ⋆ A8 ⋆ A6 ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A9 ⋆ (Rest ⋆ R))) := by
  rw [fc_cm_hdr_eq, sep_comm (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) A6, sep_assoc A6 (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) A7,
    sep_comm (A6 ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A7)) A8, ← sep_assoc A8 A6,
    sep_assoc (A8 ⋆ A6) _ A9, sep_assoc (A8 ⋆ A6) _ (Rest ⋆ R),
    ← sep_assoc H (A8 ⋆ A6), ← sep_assoc H A8]
private theorem fc_hrw_to_rep : (H ⋆ A ⋆ B ⋆ R) = (A ⋆ (H ⋆ B ⋆ R)) := by
  rw [fc_s2 (A := H) (B := A), sep_assoc (A ⋆ H) B R, sep_assoc A H (B ⋆ R), ← sep_assoc H B R]
private theorem fc_rep_to_ws : (A ⋆ (H ⋆ B ⋆ R)) = (B ⋆ (H ⋆ A ⋆ R)) := by
  rw [← fc_hrw_to_rep, fc_sw (A := H) (B := A) (C := B), fc_hrw_to_rep]
private theorem fc_ws_to_hrw : (B ⋆ (H ⋆ A ⋆ R)) = (H ⋆ A ⋆ B ⋆ R) := by
  rw [← fc_hrw_to_rep, fc_sw (A := H) (B := B) (C := A)]
private theorem fc_cm_p1a_eq : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R)) =
    (A9 ⋆ A6 ⋆ (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ (Rest ⋆ R))) := by
  rw [sep_comm (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) A6]
  repeat rw [sep_assoc A6]
  rw [sep_comm (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8) A9, sep_assoc A9, ← sep_assoc A6 A9,
    sep_comm A6 A9]
private theorem fc_cm_p1b_eq : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R)) =
    (A3 ⋆ A9 ⋆ A6 ⋆ (H ⋆ A1 ⋆ A2 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ (Rest ⋆ R))) := by
  rw [fc_cm_p1a_eq, sep_comm (H ⋆ A1 ⋆ A2) A3]; repeat rw [sep_assoc A3]
  rw [← sep_assoc (A9 ⋆ A6) A3, sep_comm (A9 ⋆ A6) A3, ← sep_assoc A3 (A9 ⋆ A6), ← sep_assoc A3 A9]
private theorem fc_cm_p2a_eq : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R)) =
    (A9 ⋆ A6 ⋆ A2 ⋆ (H ⋆ A1 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ (Rest ⋆ R))) := by
  rw [fc_cm_p1a_eq, sep_comm (H ⋆ A1) A2]; repeat rw [sep_assoc A2]
  rw [← sep_assoc (A9 ⋆ A6) A2]
private theorem fc_cm_p2b_eq : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ (Rest ⋆ R)) =
    (A3 ⋆ A9 ⋆ A6 ⋆ A2 ⋆ (H ⋆ A1 ⋆ A4 ⋆ A5 ⋆ A7 ⋆ A8 ⋆ (Rest ⋆ R))) := by
  rw [fc_cm_p1b_eq, sep_comm (H ⋆ A1) A2]; repeat rw [sep_assoc A2]
  rw [← sep_assoc (A3 ⋆ A9 ⋆ A6) A2]
end SepKit

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem fc_hdr_sp {h : FullHdr} {hp v : Val i64} {off : Nat} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt) :
    bytes hp h.toBytes = (cell64 (hp + BitVec.ofNat 64 off) v ⋆
      (bytes hp (h.toBytes.take off) ⋆ bytes (hp + BitVec.ofNat 64 (off + 8))
        (h.toBytes.drop (off + 8)))) := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rwa [hs] at hsp
private theorem fc_ld_hdr {h : FullHdr} {hp : Val i64} {off : Nat} {v : BitVec 64}
    {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt)
    (hm : ∃ R, (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (cwFld hp (BitVec.ofNat 64 off) k) m :=
  Exists.elim hm fun R hmR => head_wp_add (va := hp) (vb := BitVec.ofNat 64 off) rfl rfl (by
    have hm1 : (bytes hp h.toBytes ⋆ R) m := hmR
    rw [fc_hdr_sp hoff hs, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)
private theorem fc_st_hdr {h h' : FullHdr} {hp v0 : Val i64} {v : Arg Val i64} {off : Nat}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (cwSetFld hp (BitVec.ofNat 64 off) v k) m :=
  head_wp_add (va := hp) (vb := BitVec.ofNat 64 off) rfl rfl (by
    have hbl := FullHdr.toBytes_length h; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
    rw [fc_hdr_sp hoff hs, sep_assoc] at hm1
    refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_; change (bytes hp h'.toBytes ⋆ R) m'
    rw [← hu, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8
      (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide)), sep_assoc]; exact hm')
private theorem fc_idx32 {ptr idx : Val i64} {xs : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont rs} (hlt : idx.toNat < xs.length)
    (hm : ∃ R, (array (t := i32) ptr xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (cwIdx32 ptr idx k) m :=
  Exists.elim hm fun _ hmR => head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := ptr) rfl rfl <|
    wp_load_array (t := i32) (by decide) (fc_addr_u64 ptr idx) hlt hmR hk
private theorem fc_zidx32 {ptr : Val i64} {idx : Val i32} {xs : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont rs} (hlt : idx.toNat < xs.length)
    (hm : ∃ R, (array (t := i32) ptr xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (cwZIdx32 ptr idx k) m :=
  Exists.elim hm fun _ hmR => head_wp_zext (va := idx) rfl (by decide) <|
    head_wp_mul (vb := 4#64) rfl rfl <| head_wp_add (va := ptr) rfl rfl <|
    wp_load_array (t := i32) (by decide) (fc_addr_u32 ptr idx) hlt hmR hk
private theorem fc_zidx32_st {ptr : Val i64} {idx : Val i32} {v : Arg Val i32}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hlt : idx.toNat < xs.length) (hm : (array (t := i32) ptr xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) ptr (xs.set idx.toNat v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (cwZIdx32Ptr ptr idx fun p => .store v (.var p) k) m :=
  head_wp_zext (va := idx) rfl (by decide) <| head_wp_mul (vb := 4#64) rfl rfl <|
    head_wp_add (va := ptr) rfl rfl <|
    wp_store_array (t := i32) (by decide) (fc_addr_u32 ptr idx) hlt hm hk
private theorem fc_cmp_eq_jnz {n : Nat} {a b : BitVec n} {tbr fbr : Expr Val Cont rs}
    (ht : a = b → wp Γ Q X tbr m) (hf : a ≠ b → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.cmp .eq (.bits n)) (.var a) (.imm b) fun c => .jnz (.var c) tbr fbr) m :=
  head_wp_cmp_eq (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl (fun h => ht (eq_of_beq h))
    (fun h => hf fun heq => Bool.false_ne_true (h.symm.trans (beq_iff_eq.mpr heq)))
private theorem fc_cmp_ne_jnz {n : Nat} {a b : BitVec n} {tbr fbr : Expr Val Cont rs}
    (ht : a ≠ b → wp Γ Q X tbr m) (hf : a = b → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.cmp .ne (.bits n)) (.var a) (.imm b) fun c => .jnz (.var c) tbr fbr) m :=
  head_wp_cmp_ne (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl (fun h => ht (bne_iff_ne.mp h))
    (fun h => hf (Classical.byContradiction fun hne =>
      Bool.false_ne_true (h.symm.trans (bne_iff_ne.mpr hne))))
private theorem fc_cmp_ult_jnz {n : Nat} {a b : BitVec n} {tbr fbr : Expr Val Cont rs}
    (ht : a.toNat < b.toNat → wp Γ Q X tbr m) (hf : ¬a.toNat < b.toNat → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.cmp .ult (.bits n)) (.var a) (.var b) fun c => .jnz (.var c) tbr fbr) m :=
  head_wp_cmp_ult (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (of_decide_eq_false h))
private theorem fc_cmp_ugt_jnz {n : Nat} {a b : BitVec n} {tbr fbr : Expr Val Cont rs}
    (ht : b.toNat < a.toNat → wp Γ Q X tbr m) (hf : ¬b.toNat < a.toNat → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.cmp .ugt (.bits n)) (.var a) (.imm b) fun c => .jnz (.var c) tbr fbr) m :=
  head_wp_cmp_ugt (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (of_decide_eq_false h))
private theorem fc_cmp_uge_jnz {n : Nat} {a b : BitVec n} {tbr fbr : Expr Val Cont rs}
    (ht : b.toNat ≤ a.toNat → wp Γ Q X tbr m) (hf : a.toNat < b.toNat → wp Γ Q X fbr m) :
    wp Γ Q X (cwB (.cmp .uge (.bits n)) (.var a) (.var b) fun c => .jnz (.var c) tbr fbr) m :=
  head_wp_cmp_uge (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => ht (of_decide_eq_true h)) (fun h => hf (Nat.lt_of_not_le (of_decide_eq_false h)))
private theorem fc_dec_hdr_cm {hp v0 : Val i64} {h h' : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {off : Nat} {j : Cont []} (hoff : off + 8 ≤ 1152) (hcfg : h.CfgEq h')
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : h.toBytes.take off ++ Int.toBytes 8 (v0 - 1#64).toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : CommitMem hp h h vs vs R m)
    (hSkip : j () m) (hUpd : ∀ m', CommitMem hp h' h' vs vs R m' → j () m') :
    wp Γ Q X (cwFld hp (BitVec.ofNat 64 off) fun v => cwB (.cmp .ugt i64) (.var v) (.imm 0#64)
      fun c => .jnz (.var c) (cwFld hp (BitVec.ofNat 64 off) fun v1 =>
        cwB (.sub i64) (.var v1) (.imm 1#64) fun v2 =>
        cwSetFld hp (BitVec.ofNat 64 off) (.var v2) (.jump j ())) (.jump j ())) m := by
  dsimp only [CommitMem] at hm; have hmh := fc_cm_hdr_eq ▸ hm
  exact fc_ld_hdr hoff hs ⟨_, hmh⟩ <| fc_cmp_ugt_jnz (fun _ =>
    fc_ld_hdr hoff hs ⟨_, hmh⟩ <| head_wp_sub (va := v0) (vb := 1#64) rfl rfl <|
      fc_st_hdr (h' := h') hoff hs hu hmh fun m1 hm1 => head_wp_jump rfl rfl <| hUpd m1 <|
        commitMem_set_hdr hcfg (by dsimp only [CommitMem]; exact fc_cm_hdr_eq.symm ▸ hm1))
    (fun _ => head_wp_jump rfl rfl hSkip)
end HeadKit

/-! ## 1. Phase 3 & Phase 4 and Epilogue -/

private noncomputable def phase4FlagExpr {rs : List Ty} (fl_p : Val i64) (lit : Val i32)
    (k : Expr Val Cont rs) : Expr Val Cont rs :=
  cwB (.lshr i32) (.var lit) (.imm 1#32) fun v1 => cwZIdx32Ptr fl_p v1 fun p =>
  cwB (.lshr i32) (.var lit) (.imm 1#32) fun v2 => cwZIdx32 fl_p v2 fun fl =>
  cwB (.or i32) (.var fl) (.imm 0x10#32) fun fl1 => .store (.var fl1) (.var p) k

private noncomputable def phase4BinDelExpr {rs : List Ty} (hp fl_p : Val i64) (v124 v132 : Val i32)
    (b126 : Val i64) (j10 : Cont [i64]) : Expr Val Cont rs :=
  cwB (.and i32) (.var v132) (.imm 0x7fffffff#32) fun v135 =>
  cwB (.or i32) (.var v135) (.imm 0x80000000#32) fun v136 =>
  .call (as := [i64, i32, i32]) (bs := []) "kissat_factor_unwatch_large"
    (.var hp, .var v124, .var v136, ()) fun _ =>
  cwB (.or i32) (.var v124) (.imm 0x80000000#32) fun v137 =>
  .call (as := [i64, i32, i32]) (bs := []) "kissat_factor_unwatch_large"
    (.var hp, .var v135, .var v137, ()) fun _ =>
  phase4FlagExpr fl_p v124 (phase4FlagExpr fl_p v135
    (.group (sig := [[]]) (fun _J13 => .cons (fun _ => .jump j10 (.var b126, ())) .nil)
      (fun J13 => cwFld hp 0x1f8#64 fun v163 =>
        cwB (.cmp .ugt i64) (.var v163) (.imm 0#64) fun v164 => .jnz (.var v164)
          (cwFld hp 0x1f8#64 fun v166 =>
           cwB (.sub i64) (.var v166) (.imm 1#64) fun v167 =>
           cwSetFld hp 0x1f8#64 (.var v167) (.jump J13.1 ()))
          (.jump J13.1 ()))))

private noncomputable def phase4LargeDelExpr {rs : List Ty} (hp fl_p ar_p : Val i64)
    (v132 : Val i32) (b126 : Val i64) (j10 : Cont [i64]) : Expr Val Cont rs :=
  cwU (.zext 32 64) (.var v132) fun v135 =>
  cwB (.add i64) (.var v135) (.imm 2#64) fun v136 =>
  cwIdx32 ar_p v136 fun v139 =>
  phase4UnwatchExpr hp fl_p ar_p v132 v139
    (.group (sig := [[i64]]) (fun _J12 => .cons (fun b => .jump j10 (.var b.1, ())) .nil)
      (fun J12 => cwZIdx32 ar_p v132 fun w0 => cwB (.and i32) (.var w0) (.imm 0x80000#32)
        fun m0 => cwB (.cmp .eq i32) (.var m0) (.imm 0#32) fun ceq => .jnz (.var ceq)
        (cwZIdx32Ptr ar_p v132 fun v144 => cwZIdx32 ar_p v132 fun v148 =>
         cwB (.or i32) (.var v148) (.imm 0x80000#32) fun v149 => .store (.var v149) (.var v144)
         (.group (sig := [[]]) (fun _J13 => .cons (fun _ =>
            cwB (.add i64) (.var b126) (.imm 3#64) fun v150 =>
            cwU (.zext 32 64) (.var v139) fun v151 =>
            cwB (.add i64) (.var v150) (.var v151) fun v152 =>
            .jump J12.1 (.var v152, ())) .nil)
           (fun J13 => cwFld hp 0x1e8#64 fun ni0 =>
             cwB (.cmp .ugt i64) (.var ni0) (.imm 0#64) fun cni => .jnz (.var cni)
               (cwFld hp 0x1e8#64 fun ni1 => cwB (.sub i64) (.var ni1) (.imm 1#64) fun ni2 =>
                cwSetFld hp 0x1e8#64 (.var ni2) (.jump J13.1 ()))
               (.jump J13.1 ()))))
        (.jump J12.1 (.var b126, ()))))

private noncomputable def phase4OuterExpr {rs : List Ty} (hp _ws_p fl_p ar_p sb_p : Val i64)
    (sc bk32 bk2 idx : Val i32) (_defr _ok : Val Ty.bool) (gd _id : Val i64)
    (onDone : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  cwB (.add i32) (.var bk32) (.imm 1#32) fun v110 =>
  .group (sig := [[i32, i64, i32]]) (fun J8 => .cons (fun b111 =>
    cwB (.cmp .ugt i32) (.var b111.2.2.1) (.imm 0#32) fun v114 => .jnz (.var v114)
      (cwB (.sub i32) (.var b111.2.2.1) (.imm 1#32) fun v115 =>
       cwB (.add i32) (.var sc) (.var v115) fun v116 => cwZIdx32 sb_p v116 fun v120 =>
       cwZIdx32 sb_p v115 fun v124 =>
       .group (sig := [[i32, i64]]) (fun J9 => .cons (fun b125 =>
         cwB (.cmp .ult i32) (.var b125.1) (.var bk2) fun v127 => .jnz (.var v127)
           (cwB (.add i32) (.var v120) (.var b125.1) fun v128 => cwZIdx32 sb_p v128 fun v132 =>
            .group (sig := [[i64]]) (fun _J10 => .cons (fun b133 =>
              cwB (.add i32) (.var b125.1) (.imm 1#32) fun v134 =>
              .jump J9.1 (.var v134, .var b133.1, ())) .nil)
              (fun J10 => cwB (.and i32) (.var v132) (.imm 0x80000000#32) fun v133 =>
                cwB (.cmp .ne i32) (.var v133) (.imm 0#32) fun v134 =>
                .jnz (.var v134) (phase4BinDelExpr hp fl_p v124 v132 b125.2.1 J10.1)
                  (phase4LargeDelExpr hp fl_p ar_p v132 b125.2.1 J10.1)))
           (.jump J8.1 (.var b125.1, .var b125.2.1, .var v115, ()))) .nil)
         fun J9 => .jump J9.1 (.imm 0#32, .var b111.2.1, ()))
      (onDone b111.2.1)) .nil) fun J8 => .jump J8.1 (.var idx, .var gd, .var v110, ())

private noncomputable def phase34Expr (hp ws_p fl_p ar_p sb_p rep_p : Val i64)
    (sc bk32 bk2 fvLit0 bk1 idx : Val i32) (defr ok : Val Ty.bool) (gd id : Val i64) :
    Expr Val Cont [Ty.bool] :=
  .jnz (.var ok)
    (phase3Expr sb_p sc bk32 bk2
      (phase4OuterExpr hp ws_p fl_p ar_p sb_p sc bk32 bk2 idx defr ok gd id fun gdEnd =>
        epilogueCommonExpr hp ws_p defr gdEnd id
          (cwZIdx32Ptr rep_p fvLit0 fun v117 => .store (.var bk1) (.var v117)
           (cwB (.xor i32) (.var fvLit0) (.imm 1#32) fun v118 =>
            cwZIdx32Ptr rep_p v118 fun v121 => .store (.var bk2) (.var v121)
            (cwFld hp 0x450#64 fun v123 => cwB (.add i64) (.var v123) (.imm 1#64) fun v124 =>
             cwSetFld hp 0x450#64 (.var v124) (.ret (.imm true, ())))))))
    (epilogueCommonExpr hp ws_p defr gd id (.ret (.imm false, ())))

private theorem phase4_flag_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {hp : Val i64} {lit : Val i32} {bk bk2_nat : Nat}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (pkg : Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h vs m)
    (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hk : ∀ vs' m', Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h vs' m' →
      vs'.arena = vs.arena → vs'.scratch_buf = vs.scratch_buf →
      vs'.repr = vs.repr → wp Γ Q X k m') :
    wp Γ Q X (phase4FlagExpr h.flags lit k) m := by
  have hfl_len : vs.flags.length = h.max_vars.toNat := pkg.st.lens .flags (by decide)
  have hv_lt : (lit >>> 1#32).toNat < vs.flags.length := by
    rw [bv32_var_toNat, hfl_len]
    exact Nat.lt_of_lt_of_le (fc_div2_lt hlit) pkg.st.bounds.toDenseHdrBounds.cur_vars_le
  have hm := pkg.mem; dsimp only [CommitMem] at hm; have hm_fl := fc_cm_fl_eq ▸ hm
  unfold phase4FlagExpr
  refine head_wp_lshr (va := lit) (vb := 1#32) rfl rfl <|
    head_wp_zext (va := lit >>> 1#32) rfl (by decide) <| head_wp_mul (vb := 4#64) rfl rfl <|
    head_wp_add (va := h.flags) rfl rfl <| head_wp_lshr (va := lit) (vb := 1#32) rfl rfl <|
    fc_zidx32 hv_lt ⟨_, hm_fl⟩ <| head_wp_or (vb := 0x10#32) rfl rfl <|
    wp_store_array (t := i32) (by decide) (fc_addr_u32 h.flags (lit >>> 1#32)) hv_lt hm_fl
      fun m' hm' => hk (vs.set .flags _) m'
        ⟨commitState_set_flags pkg.st (List.length_set ..), pkg.hcv,
          factorBvaCommittedOk_of_pres pkg.comm rfl rfl rfl rfl rfl rfl rfl, pkg.hqn,
          commitMem_set_flags_mem (fc_cm_fl_eq.symm ▸ hm')⟩ rfl rfl rfl

private theorem phase4_unwatch_one {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {hp : Val i64} {lit cref : Val i32} {bk bk2_nat : Nat}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hUwArr : Γ.Has "kissat_factor_unwatch_large" (factorUnwatchLargeArrSpec factorCommitArrs))
    (pkg : Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h vs m)
    (hk : ∀ h' vs' m', h'.cur_vars = h.cur_vars → h'.wsort = h.wsort → h'.flags = h.flags →
      h'.arena = h.arena → h'.repr = h.repr → h'.scratch_buf = h.scratch_buf →
      h'.scratch_cap = h.scratch_cap → vs'.arena = vs.arena → vs'.scratch_buf = vs.scratch_buf →
      vs'.repr = vs.repr → Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h' vs' m' →
      wp Γ Q X k m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := []) "kissat_factor_unwatch_large"
      (.var hp, .var lit, .var cref, ()) fun _ => k) m := by
  refine head_wp_call (vs := (hp, lit, cref, ())) rfl (hUwArr _ _ _ _ ?_)
  refine ⟨h, vs, R, by decide, by decide, watchHdrBounds_of_factor pkg.st.bounds, pkg.st.lens,
    pkg.st.wit.watches.layout, commitMem_to_arrSet rfl (fun _ _ _ => rfl) pkg.mem, ?_⟩
  intro wvec' wstk' wu' m' h' vs' hl' _ _ _ hfw' hm'
  have hrel := hdr_rel_ptrs (commitHdrRel_set_wusable (commitHdrRel_refl h) wu')
  exact hk h' vs' m' rfl rfl hrel.2.2.2.2.2.2.1 hrel.2.2.1 hrel.2.2.2.2.2.2.2.1
    hrel.2.2.2.2.2.2.2.2 rfl rfl rfl rfl
    ⟨commitState_unwatch pkg.st hl' fun hw => hfw' F_cur h.arena_len.toNat vs.arena hw, pkg.hcv,
      factorBvaCommittedOk_of_pres pkg.comm rfl rfl rfl rfl rfl rfl rfl, pkg.hqn,
      commitMem_of_arrSet hm'⟩

private theorem phase4_bin_del {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {hp : Val i64} {v124 v132 : Val i32} {b126 : Val i64}
    {bk bk2_nat : Nat} {R : Mem 64 → Prop} (J10 : Cont [i64])
    (hUwArr : Γ.Has "kissat_factor_unwatch_large" (factorUnwatchLargeArrSpec factorCommitArrs))
    (pkg : Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h vs m)
    (hv124 : v124.toNat < 2 * h.cur_vars.toNat) (hbin : (v132 &&& 0x80000000#32) ≠ 0#32)
    (hro : FactorRowRefOk h.cur_vars.toNat h.max_vars.toNat h.arena_len.toNat vs.arena v132)
    (hJ10 : ∀ h' vs' m', Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h' vs' m' →
      vs'.scratch_buf = vs.scratch_buf → J10 (b126, ()) m') :
    wp Γ Q X (phase4BinDelExpr hp h.flags v124 v132 b126 J10) m := by
  unfold phase4BinDelExpr
  have hlit2 : (v132 &&& 0x7fffffff#32).toNat < 2 * h.cur_vars.toNat := by
    unfold FactorRowRefOk at hro; rwa [ite_eq_left hbin] at hro
  refine head_wp_and (va := v132) (vb := 0x7fffffff#32) rfl rfl <|
    head_wp_or (vb := 0x80000000#32) rfl rfl <|
    phase4_unwatch_one hUwArr pkg fun h1 vs1 m1 hcv1 _ hfl1 _ _ _ _ _ hvs_sb1 _ pkg1 =>
    head_wp_or (va := v124) (vb := 0x80000000#32) rfl rfl <|
    phase4_unwatch_one hUwArr pkg1 fun h2 vs2 m2 hcv2 _ hfl2 _ _ _ _ _ hvs_sb2 _ pkg2 => ?_
  rw [← hfl1, ← hfl2]
  refine phase4_flag_step pkg2 (by rw [hcv2, hcv1]; exact hv124) fun vs3 m3 pkg3 _ hvs_sb3 _ =>
    phase4_flag_step pkg3 (by rw [hcv2, hcv1]; exact hlit2) fun vs4 m4 pkg4 _ hvs_sb4 _ =>
    wp_join_state0 (α := FullHdr)
      (fun h5 m5 => Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h5 vs4 m5)
      (fun _ h5 m5 pkg5 => by
        rw [Blocks.get_here]
        exact head_wp_jump rfl rfl (hJ10 h5 vs4 m5 pkg5
          (hvs_sb4.trans (hvs_sb3.trans (hvs_sb2.trans hvs_sb1)))))
      fun _ hJ13 => fc_dec_hdr_cm (off := 504) (h' := h2.set_num_binary (h2.num_binary - 1#64))
        (by decide) (by cases h2; rfl) h2.slice_num_binary (h2.set_num_binary_toBytes _) pkg4.mem
        (hJ13 h2 m4 pkg4) fun m5 hm5 => hJ13 (h2.set_num_binary (h2.num_binary - 1#64)) m5
          ⟨commitState_set_num_binary pkg4.st _, pkg4.hcv,
            factorBvaCommittedOk_of_pres pkg4.comm rfl rfl rfl rfl rfl rfl rfl, pkg4.hqn, hm5⟩

private theorem phase4_large_del {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {hp : Val i64} {v132 : Val i32} {b126 : Val i64}
    {bk bk2_nat : Nat} {R : Mem 64 → Prop} (J10 : Cont [i64])
    (hUnwatch : Γ.Has "kissat_factor_unwatch_large" factorUnwatchLargeSpec)
    (pkg : Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h vs m)
    (hnb : (v132 &&& 0x80000000#32) = 0#32)
    (hro : FactorRowRefOk h.cur_vars.toNat h.max_vars.toNat h.arena_len.toNat vs.arena v132)
    (hJ10 : ∀ h' vs' m' gd', Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h' vs' m' →
      vs'.scratch_buf = vs.scratch_buf → J10 (gd', ()) m') :
    wp Γ Q X (phase4LargeDelExpr hp h.flags h.arena v132 b126 J10) m := by
  unfold phase4LargeDelExpr
  rcases factorRowRefOk_large_props pkg.st hro hnb with ⟨hcref, hcr_bd, hc2_lt, hlits⟩
  have hm := pkg.mem; dsimp only [CommitMem] at hm
  have hc2_eq : (BitVec.setWidth 64 v132 + 2#64).toNat = v132.toNat + 2 := fc_off2 v132
  have hcsz_eq : vs.arena[(BitVec.setWidth 64 v132 + 2#64).toNat]'(hc2_eq.symm ▸ hc2_lt) =
      vs.arena[v132.toNat + 2]'hc2_lt := by congr 1
  refine head_wp_zext (va := v132) rfl (by decide) <|
    head_wp_add (va := BitVec.setWidth 64 v132) (vb := 2#64) rfl rfl <|
    fc_idx32 (hc2_eq.symm ▸ hc2_lt) ⟨_, fc_cm_ar_eq ▸ hm⟩ ?_
  rw [hcsz_eq]
  have hc2_len : arenaClauseSize vs.arena v132.toNat = (vs.arena[v132.toNat + 2]'hc2_lt).toNat := by
    dsimp only [arenaClauseSize]; rw [List.getElem?_eq_getElem hc2_lt, Option.getD_some]
  refine phase4_unwatch_large pkg.st (commitMem_to_arrSet rfl (fun _ _ _ => rfl) pkg.mem)
    hUnwatch (cref := v132) (len := vs.arena[v132.toNat + 2]'hc2_lt) (hc2_len ▸ hcr_bd)
    (hc2_len ▸ hlits) fun h1 vs1 m1 st1 hwu h1a _ h1sb hm1 => ?_
  rcases hwu with ⟨wu', rfl⟩
  have h1ar : (h.set_wusable wu').arena = h.arena := by cases h; rfl
  have hcr_bd1 : v132.toNat < vs1.arena.length :=
    h1a.symm ▸ Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hc2_lt
  have hcomm1 : FactorBvaCommittedOk (h.set_wusable wu') vs1 bk :=
    factorBvaCommittedOk_of_pres pkg.comm rfl rfl rfl rfl rfl h1sb h1a
  have hm1' := commitMem_of_arrSet hm1
  refine wp_join_state1 (t := i64) (fun st : BitVec 64 × FullHdr × ArrVals => st.1)
    (fun st m' => st.2.2.scratch_buf = vs.scratch_buf ∧
      Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R st.2.1 st.2.2 m')
    (fun _ st m' h' => by
      rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ10 st.2.1 st.2.2 m' st.1 h'.2 h'.1))
    fun _ hJ12 => ?_
  have hm1u := hm1'; dsimp only [CommitMem] at hm1u; rw [h1ar] at hm1u
  have hm1_ar := fc_cm_ar_eq ▸ hm1u
  refine fc_zidx32 hcr_bd1 ⟨_, hm1_ar⟩ <| head_wp_and (vb := 0x80000#32) rfl rfl <|
    fc_cmp_eq_jnz (fun _ => ?_) (fun _ => head_wp_jump rfl rfl
      (hJ12 (b126, h.set_wusable wu', vs1) m1
        ⟨h1sb, st1, pkg.hcv, hcomm1, fun r hr => h1sb.symm ▸ pkg.hqn r hr, hm1'⟩))
  refine head_wp_zext (va := v132) rfl (by decide) <| head_wp_mul (vb := 4#64) rfl rfl <|
    head_wp_add (va := h.arena) rfl rfl <| fc_zidx32 hcr_bd1 ⟨_, hm1_ar⟩ <|
    head_wp_or (va := vs1.arena[v132.toNat]'hcr_bd1) (vb := 0x80000#32) rfl rfl <|
    wp_store_array (t := i32) (by decide) (fc_addr_u32 h.arena v132) hcr_bd1 hm1_ar
      fun m2 hm_ar' => ?_
  dsimp only [Arg.val] at hm_ar'
  have hal1_len : (h.set_wusable wu').arena_len.toNat ≤ vs1.arena.length :=
    (st1.lens .arena (by decide)).symm ▸ st1.bounds.toDenseHdrBounds.arena_len_le
  have hcmg := commitState_mark_garb st1 (h1a.symm ▸ hcref) (h.set_wusable wu').arena_garbage
  have hcomm2 := factorBvaCommittedOk_markGarb st1.wit.arena hal1_len (h1a.symm ▸ hcref)
    hcmg.2 hcomm1 (h.set_wusable wu').arena_garbage
  have har_eq : vs1.arena.set v132.toNat (vs1.arena[v132.toNat]'hcr_bd1 ||| 0x80000#32) =
      vs1.arena.set v132.toNat (arenaHdr vs1.arena v132.toNat ||| 524288#32) := by
    rw [show (0x80000#32 : BitVec 32) = 524288#32 by decide]
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_bd1, Option.getD_some]
  have hgab : (h.set_wusable wu').set_arena_garbage (h.set_wusable wu').arena_garbage =
      h.set_wusable wu' := by cases h; rfl
  let ar_mg := vs1.arena.set v132.toNat (arenaHdr vs1.arena v132.toNat ||| 524288#32)
  have hm2 : CommitMem hp (h.set_wusable wu') (h.set_wusable wu')
      (vs1.set .arena ar_mg) (vs1.set .arena ar_mg) R m2 := by
    rw [har_eq] at hm_ar'
    have hm_mg := commitMem_mark_garb (h := h.set_wusable wu') (vs := vs1)
      (by rw [hgab, h1ar]; exact fc_cm_ar_eq.symm ▸ hm_ar')
    rwa [hgab] at hm_mg
  have hst_mg : CommitState F0 F_cur h0 vs0 (h.set_wusable wu') (vs1.set .arena ar_mg) :=
    hgab ▸ hcmg.1
  refine wp_join_state0 (α := FullHdr)
    (fun h2 m2' => Commit4Pkg F0 F_cur h0 vs0 hp bk bk2_nat R h2 (vs1.set .arena ar_mg) m2')
    (fun _ h2 m2' pkg2 => by
      rw [Blocks.get_here]
      exact head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_jump rfl rfl (hJ12 (_, h2, vs1.set .arena ar_mg) m2' ⟨h1sb, pkg2⟩))
    fun _ hJ13 =>
      let hw := h.set_wusable wu'
      fc_dec_hdr_cm (off := 488) (h' := hw.set_num_irred (hw.num_irred - 1#64))
        (by decide) (by cases h; rfl) hw.slice_num_irred (hw.set_num_irred_toBytes _) hm2
        (hJ13 hw m2 ⟨hst_mg, pkg.hcv, hcomm2, fun r hr => h1sb.symm ▸ pkg.hqn r hr, hm2⟩)
        fun m3 hm3 => hJ13 (hw.set_num_irred (hw.num_irred - 1#64)) m3
          ⟨commitState_set_num_irred hst_mg _, pkg.hcv,
            factorBvaCommittedOk_of_pres hcomm2 rfl rfl rfl rfl rfl rfl rfl,
            fun r hr => h1sb.symm ▸ pkg.hqn r hr, hm3⟩

private theorem phase3_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {F0 : Std.Internal.Sat.CNF Nat} {F0_cur F1_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {hp : Val i64} {sc bk32 bk2 : Val i32} {bk bump : Nat}
    {R : Mem 64 → Prop} {cont : Expr Val Cont rs}
    (hm0 : FactorBvaMatrixInv F0_cur h0 vs0 (bk + 1) bump) (hlay0 : FactorBvaLayout h0 vs0 (bk + 1))
    (hAr0 : ArenaClausesInv F0_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena)
    (hNd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (h0_ar : h0.arena_len.toNat ≤ vs0.arena.length)
    (hsc_eq : sc = BitVec.ofNat 32 (factorStepsCap h0.scratch_cap.toNat))
    (hbk_eq : bk32 = BitVec.ofNat 32 bk)
    (hbk2_eq : bk2 = vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + bk]?.getD 0#32)
    (st : CommitState F0 F1_cur h0 vs0 h vs) (hcv : h.cur_vars.toNat = h0.cur_vars.toNat + 1)
    (hrsz : h.res_sz = BitVec.ofNat 64 bk)
    (hpfx : ∀ i < h0.arena_len.toNat, vs.arena[i]? = vs0.arena[i]?)
    (hsb : vs.scratch_buf = vs0.scratch_buf)
    (hm : CommitMem hp h h vs vs R m)
    (hcont : ∀ vs' m', Commit4Pkg F0 F1_cur h0 vs0 hp bk bk2.toNat R h vs' m' →
      vs'.arena = vs.arena → wp Γ Q X cont m') :
    wp Γ Q X (phase3Expr h.scratch_buf sc bk32 bk2 cont) m := by
  have hsc_lt := fc_sc_lt32 h0.scratch_cap.toNat
  have hsc_toNat : sc.toNat = factorStepsCap h0.scratch_cap.toNat := by
    rw [hsc_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsc_lt]
  have hbk_toNat : bk32.toNat = bk := by
    rw [hbk_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hm0.2.2.1 hsc_lt)]
  have hscap_eq : h.scratch_cap.toNat = h0.scratch_cap.toNat :=
    congrArg BitVec.toNat (commitHdrRel_scratch_cap st.rel)
  have hscap_lt32 : h0.scratch_cap.toNat < 2 ^ 32 := hscap_eq ▸ fc_scap_lt32 st.bounds
  have hsb0_len : vs0.scratch_buf.length = h0.scratch_cap.toNat := by
    have hsl := st.lens .scratch_buf (by decide)
    dsimp only [expectedArrLen, ArrVals.get] at hsl; rwa [hsb, hscap_eq] at hsl
  have hal_len : h.arena_len.toNat ≤ vs.arena.length :=
    (st.lens .arena (by decide)).symm ▸ st.bounds.toDenseHdrBounds.arena_len_le
  have hinv0 := phase3Inv_of_bvaMatrix hm0 hlay0 hAr0 hNd0 h0_ar hsb0_len hm0.2.2.1
    st.cv_le st.bounds.toDenseHdrBounds.cur_vars_le fun r hr =>
      let hp := arenaClauseProps_of_prefix_eq hAr0 hr h0_ar (Nat.le_trans st.al_le hal_len) hpfx
      ⟨st.refs_mono r hr, hp.1, hp.2⟩
  dsimp only at hinv0
  have hbk2_n : (vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + bk]?.getD 0#32).toNat =
      bk2.toNat := by rw [hbk2_eq]
  rw [hbk2_n, ← hsc_toNat, ← hbk_toNat, ← hsb] at hinv0
  dsimp only [CommitMem] at hm
  refine phase3 (fc_cm_sb_eq ▸ hm) hinv0 hscap_lt32 fun sb' m' hinv' hm' => ?_
  have hsb'_len : sb'.length = vs.scratch_buf.length :=
    hinv'.sb_len.trans (hscap_eq.symm.trans (st.lens .scratch_buf (by decide)).symm)
  have hinv_c := hinv'; rw [hsc_toNat, hbk_toNat, ← hscap_eq] at hinv_c
  have hpc := phase3Inv_to_committed (vs := vs.set .scratch_buf sb') hinv_c hrsz
  exact hcont (vs.set .scratch_buf sb') m'
    ⟨commitState_set_scratch_buf st hsb'_len, hcv, hpc.1,
      fun r hr => hscap_eq ▸ hpc.2 r hr, commitMem_set_sb_mem hm'⟩ rfl

private theorem phase4_inner_loop {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F1_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {hp : Val i64} {sc bk2 r1 v120 v124 : Val i32} {gd : Val i64}
    {bk : Nat} {R : Mem 64 → Prop} (J8 : Cont [i32, i64, i32])
    (hUnwatch : Γ.Has "kissat_factor_unwatch_large" factorUnwatchLargeSpec)
    (hsc_toNat : sc.toNat = factorStepsCap h0.scratch_cap.toNat) (hr1_le : r1.toNat ≤ bk)
    (hv120 : v120 = vs.scratch_buf[sc.toNat + r1.toNat]?.getD 0#32)
    (hv124 : v124 = vs.scratch_buf[r1.toNat]?.getD 0#32)
    (pkg : Commit4Pkg F0 F1_cur h0 vs0 hp bk bk2.toNat R h vs m)
    (hJ8 : ∀ q' gd' h' vs' m', Commit4Pkg F0 F1_cur h0 vs0 hp bk bk2.toNat R h' vs' m' →
      vs'.scratch_buf = vs.scratch_buf → J8 (q', gd', r1, ()) m') :
    wp Γ Q X (.group (sig := [[i32, i64]]) (fun J9 => .cons (fun b125 =>
      cwB (.cmp .ult i32) (.var b125.1) (.var bk2) fun v127 => .jnz (.var v127)
        (cwB (.add i32) (.var v120) (.var b125.1) fun v128 => cwZIdx32 h.scratch_buf v128
          fun v132 =>
         .group (sig := [[i64]]) (fun _J10 => .cons (fun b133 =>
           cwB (.add i32) (.var b125.1) (.imm 1#32) fun v134 =>
           .jump J9.1 (.var v134, .var b133.1, ())) .nil)
           (fun J10 => cwB (.and i32) (.var v132) (.imm 0x80000000#32) fun v133 =>
             cwB (.cmp .ne i32) (.var v133) (.imm 0#32) fun v134 =>
             .jnz (.var v134) (phase4BinDelExpr hp h.flags v124 v132 b125.2.1 J10.1)
               (phase4LargeDelExpr hp h.flags h.arena v132 b125.2.1 J10.1)))
        (.jump J8 (.var b125.1, .var b125.2.1, .var r1, ()))) .nil)
      fun J9 => .jump J9.1 (.imm 0#32, .var gd, ())) m := by
  have hUwArr := factorUnwatchLargeArr_of_spec factorCommitArrs hUnwatch
  have hr0 := hdr_rel_ptrs pkg.st.rel
  refine wp_while_state (fun st : BitVec 32 × BitVec 64 × FullHdr × ArrVals => (st.1, st.2.1, ()))
    (fun st => bk2.toNat - st.1.toNat) (fun st m1 => st.1.toNat ≤ bk2.toNat ∧
      st.2.2.2.scratch_buf = vs.scratch_buf ∧
      Commit4Pkg F0 F1_cur h0 vs0 hp bk bk2.toNat R st.2.2.1 st.2.2.2 m1)
    (fun _ hJ9 => head_wp_jump rfl rfl (hJ9 (0#32, gd, h, vs) m ⟨Nat.zero_le _, rfl, pkg⟩)) ?_
  intro L ⟨q, gd1, h1, vs1⟩ m1 ⟨hq_le, hsb1, pkg1⟩ hL
  rw [Blocks.get_here]; dsimp only at hq_le hsb1 pkg1 ⊢
  refine wp_ult32_jnz q bk2 _ _ (fun hlt_n => ?_)
    (fun _ => head_wp_jump rfl rfl (hJ8 q gd1 h1 vs1 m1 pkg1 hsb1))
  have h1r := hdr_rel_ptrs pkg1.st.rel
  have h1fl : h.flags = h1.flags := hr0.2.2.2.2.2.2.1.trans h1r.2.2.2.2.2.2.1.symm
  have h1ar : h.arena = h1.arena := hr0.2.2.1.trans h1r.2.2.1.symm
  have h1sb : h.scratch_buf = h1.scratch_buf :=
    hr0.2.2.2.2.2.2.2.2.trans h1r.2.2.2.2.2.2.2.2.symm
  have h1sc_eq : factorStepsCap h1.scratch_cap.toNat = factorStepsCap h0.scratch_cap.toNat := by
    rw [commitHdrRel_scratch_cap pkg1.st.rel]
  have hcom := pkg1.comm.2.2 r1.toNat hr1_le
  have hq_eq : (vs1.scratch_buf[2 * factorStepsCap h1.scratch_cap.toNat + r1.toNat]?.getD
      0#32).toNat = bk2.toNat := by rw [h1sc_eq]; exact pkg1.hqn r1.toNat hr1_le
  have hro_eq : (vs1.scratch_buf[factorStepsCap h1.scratch_cap.toNat + r1.toNat]?.getD 0#32) =
      v120 := by rw [h1sc_eq, ← hsc_toNat, hsb1, ← hv120]
  have hv124_lt : v124.toNat < 2 * h1.cur_vars.toNat := by
    have := hcom.1; rwa [hsb1, ← hv124] at this
  have hro_bd : v120.toNat + bk2.toNat ≤ h1.scratch_cap.toNat := by
    have := hcom.2.1; rwa [hro_eq, hq_eq] at this
  have hqi_lt_cap : v120.toNat + q.toNat < h1.scratch_cap.toNat := fc_add_lt_le hlt_n hro_bd
  have hqi : (v120 + q).toNat = v120.toNat + q.toNat :=
    Common.bv32_add_toNat (Nat.lt_trans hqi_lt_cap (fc_scap_lt32 pkg1.st.bounds))
  have hqi_len : (v120 + q).toNat < vs1.scratch_buf.length :=
    (pkg1.st.lens .scratch_buf (by decide)).symm ▸ hqi.symm ▸ hqi_lt_cap
  let v132 := vs1.scratch_buf[(v120 + q).toNat]?.getD 0#32
  have hro_v132 : FactorRowRefOk h1.cur_vars.toNat h1.max_vars.toNat h1.arena_len.toNat
      vs1.arena v132 := by
    have := hcom.2.2 q.toNat (hq_eq.symm ▸ hlt_n); rwa [hro_eq, ← hqi] at this
  have hm1 := pkg1.mem; dsimp only [CommitMem] at hm1
  rw [h1sb]
  refine head_wp_add (va := v120) (vb := q) rfl rfl <| fc_zidx32 hqi_len ⟨_, fc_cm_sb_eq ▸ hm1⟩ <|
    wp_join_state1 (t := i64) (fun st : BitVec 64 × FullHdr × ArrVals => st.1)
      (fun st m2 => st.2.2.scratch_buf = vs.scratch_buf ∧
        Commit4Pkg F0 F1_cur h0 vs0 hp bk bk2.toNat R st.2.1 st.2.2 m2)
      (fun _ st m2 h2 => by
        rw [Blocks.get_here]; dsimp only
        have hinc : (q + 1#32).toNat = q.toNat + 1 :=
          Common.bv32_add_toNat (fc_add1_lt32 hlt_n bk2.isLt)
        refine wp_add32_jump (ts := [i32, i64]) q 1#32 L (fun q' => (Arg.var q', Arg.var st.1, ()))
          (hL (q + 1#32, st.1, st.2.1, st.2.2) m2 (hinc.symm ▸ fc_sub_succ_lt hlt_n)
            ⟨hinc.symm ▸ hlt_n, h2.1, h2.2⟩)) fun J10 hJ10 => ?_
  have hv132_eq : vs1.scratch_buf[(v120 + q).toNat]'hqi_len = v132 := by
    dsimp only [v132]; rw [List.getElem?_eq_getElem hqi_len, Option.getD_some]
  rw [hv132_eq]
  refine wp_hi_bit_jnz v132 _ _ (fun hbin => ?_) (fun hnb => ?_)
  · rw [h1fl]; exact phase4_bin_del J10 hUwArr pkg1 hv124_lt hbin hro_v132
      fun h2 vs2 m2 pkg2 hsb2 => hJ10 (gd1, h2, vs2) m2 ⟨hsb1 ▸ hsb2, pkg2⟩
  · rw [h1fl, h1ar]; exact phase4_large_del J10 hUnwatch pkg1 hnb hro_v132
      fun h2 vs2 m2 gd2 pkg2 hsb2 => hJ10 (gd2, h2, vs2) m2 ⟨hsb1 ▸ hsb2, pkg2⟩

private theorem phase34 {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {F0 : Std.Internal.Sat.CNF Nat} {F0_cur F1_cur : List (List Nat)} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {hp ws_p fl_p ar_p sb_p rep_p : Val i64}
    {sc bk32 bk2 fvLit0 bk1 idx : Val i32} {defr ok : Val Ty.bool} {gd id : Val i64}
    {bk bump : Nat} {R : Mem 64 → Prop}
    (hFill : Γ.Has "kissat_fill_u64" Limits.fillU64Spec)
    (hUnwatch : Γ.Has "kissat_factor_unwatch_large" factorUnwatchLargeSpec)
    (hm0 : FactorBvaMatrixInv F0_cur h0 vs0 (bk + 1) bump) (hlay0 : FactorBvaLayout h0 vs0 (bk + 1))
    (hAr0 : ArenaClausesInv F0_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena)
    (hNd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (h0_ar : h0.arena_len.toNat ≤ vs0.arena.length)
    (hws : ws_p = h0.wsort) (hfl : fl_p = h0.flags) (har : ar_p = h0.arena)
    (hsb_p : sb_p = h0.scratch_buf) (hrep : rep_p = h0.repr)
    (hsc_eq : sc = BitVec.ofNat 32 (factorStepsCap h0.scratch_cap.toNat))
    (hbk_eq : bk32 = BitVec.ofNat 32 bk)
    (hbk2_eq : bk2 = vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + bk]?.getD 0#32)
    (_hbk1_eq : bk1 = bk32 + 1#32) (hfv_lit : fvLit0.toNat = 2 * h0.cur_vars.toNat)
    (st : CommitState F0 F1_cur h0 vs0 h vs) (hcv : h.cur_vars.toNat = h0.cur_vars.toNat + 1)
    (hrsz : h.res_sz = BitVec.ofNat 64 bk)
    (hpfx : ∀ i < h0.arena_len.toNat, vs.arena[i]? = vs0.arena[i]?)
    (hsb : vs.scratch_buf = vs0.scratch_buf)
    (hm : CommitMem hp h h vs vs R m)
    (hQ : ∀ (ok' : Bool) (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorCommitHdr h0 cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql'
        inc' oom' bva' rsz';
      FactorHdrBounds h' → ArrLensOk h' factorCommitArrs vs' →
      (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → h'.dense_mode ≠ 0#64 →
      h0.cur_vars.toNat ≤ h'.cur_vars.toNat → h0.arena_len.toNat ≤ h'.arena_len.toNat →
      (∀ r ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      h0.trail_end.toNat ≤ h'.trail_end.toNat →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (ok' = true → h'.cur_vars.toNat = h0.cur_vars.toNat + 1 ∧
        FactorBvaCommittedOk h' vs' bk32.toNat) →
      (Eq (h'.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' → Q (ok', ()) m') :
    wp Γ Q X (phase34Expr hp ws_p fl_p ar_p sb_p rep_p sc bk32 bk2 fvLit0 bk1 idx defr ok gd id)
      m := by
  have hr0 := hdr_rel_ptrs st.rel
  unfold phase34Expr
  refine head_wp_jnz rfl (fun _ => ?_) (fun _ =>
    epilogue_common_step (ws_p := ws_p) (hws.trans hr0.2.2.2.2.2.1.symm) hFill st hm
      fun h1 vs1 m1 st1 _ _ _ _ _ _ _ _ _ hm1 => head_wp_ret rfl <|
        commitState_to_Q st1 false (fun h => absurd h Bool.false_ne_true)
          (commitMem_to_arrSet rfl (fun _ _ _ => rfl) hm1) hQ)
  rw [hsb_p, hr0.2.2.2.2.2.2.2.2.symm]
  refine phase3_step hm0 hlay0 hAr0 hNd0 h0_ar hsc_eq hbk_eq hbk2_eq st hcv hrsz hpfx hsb hm
    fun vs_p3 m_p3 pkg_p3 _ => ?_
  unfold phase4OuterExpr
  have hsc_lt := fc_sc_lt32 h0.scratch_cap.toNat
  have hsc_toNat : sc.toNat = factorStepsCap h0.scratch_cap.toNat := by
    rw [hsc_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsc_lt]
  have hbk_toNat : bk32.toNat = bk := by
    rw [hbk_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hm0.2.2.1 hsc_lt)]
  have hbk1_toNat : (bk32 + 1#32).toNat = bk + 1 := by
    rw [Common.bv32_add_toNat (hbk_toNat.symm ▸ fc_add1_lt32 hm0.2.2.1 hsc_lt), hbk_toNat]; rfl
  refine head_wp_add (va := bk32) (vb := 1#32) rfl rfl <|
    wp_while_state (fun st : BitVec 32 × BitVec 64 × BitVec 32 × FullHdr × ArrVals =>
      (st.1, st.2.1, st.2.2.1, ())) (fun st => st.2.2.1.toNat)
      (fun st m1 => st.2.2.1.toNat ≤ bk + 1 ∧
        Commit4Pkg F0 F1_cur h0 vs0 hp bk bk2.toNat R st.2.2.2.1 st.2.2.2.2 m1)
      (fun _ hJ8 => head_wp_jump rfl rfl (hJ8 (idx, gd, bk32 + 1#32, h, vs_p3) m_p3
        ⟨hbk1_toNat.symm ▸ Nat.le_refl _, pkg_p3⟩)) ?_
  intro L8 ⟨_, gd1, cur, h1, vs1⟩ m1 ⟨hcur_le, pkg1⟩ hL8
  rw [Blocks.get_here]; dsimp only at hcur_le pkg1 ⊢
  have h1r := hdr_rel_ptrs pkg1.st.rel
  have h1fl : fl_p = h1.flags := hfl.trans h1r.2.2.2.2.2.2.1.symm
  have h1ar : ar_p = h1.arena := har.trans h1r.2.2.1.symm
  have h1sb' : h.scratch_buf = h1.scratch_buf :=
    hr0.2.2.2.2.2.2.2.2.trans h1r.2.2.2.2.2.2.2.2.symm
  refine fc_cmp_ugt_jnz (fun hcur_pos => ?_) (fun _ =>
    epilogue_common_step (hws.trans h1r.2.2.2.2.2.1.symm) hFill pkg1.st pkg1.mem
      fun h2 vs2 m2 st2 hmv2 hcv2 hal2 hsc2 hrsz2 hrep2 ha2 hsb2 _ hm2 => by
        rw [hrep.trans h1r.2.2.2.2.2.2.2.1.symm, ← hrep2]
        exact epilogue_ret_true st2 hm2
          (factorBvaCommittedOk_of_pres pkg1.comm hmv2 hcv2 hal2 hsc2 hrsz2 hsb2 ha2)
          ((congrArg BitVec.toNat hcv2).trans pkg1.hcv) hbk_toNat hfv_lit hQ)
  have hcur_pos' : 0 < cur.toNat := hcur_pos
  have hr1_toNat : (cur - 1#32).toNat = cur.toNat - 1 :=
    Common.bv32_sub_toNat hcur_pos'
  have hr1_le : (cur - 1#32).toNat ≤ bk := hr1_toNat.symm ▸
    Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.sub_lt hcur_pos' (by decide)) hcur_le)
  have hr1_lt_sc : (cur - 1#32).toNat < factorStepsCap h0.scratch_cap.toNat :=
    Nat.lt_of_le_of_lt hr1_le hm0.2.2.1
  have h1sc_eq : h1.scratch_cap.toNat = h0.scratch_cap.toNat :=
    congrArg BitVec.toNat (commitHdrRel_scratch_cap pkg1.st.rel)
  have h1sb_len : vs1.scratch_buf.length = h0.scratch_cap.toNat :=
    (pkg1.st.lens .scratch_buf (by decide)).trans h1sc_eq
  have h4sc : 4 * factorStepsCap h0.scratch_cap.toNat ≤ h0.scratch_cap.toNat :=
    Nat.le_trans hm0.2.2.2.1 hm0.2.2.2.2.1
  have h2sc_le : factorStepsCap h0.scratch_cap.toNat + factorStepsCap h0.scratch_cap.toNat ≤
      h0.scratch_cap.toNat :=
    Nat.le_trans (Nat.two_mul _ ▸ Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) h4sc
  have hro_lt_cap : factorStepsCap h0.scratch_cap.toNat + (cur - 1#32).toNat <
      h0.scratch_cap.toNat := fc_add_lt_le hr1_lt_sc h2sc_le
  have hro_lt_sc : (sc + (cur - 1#32)).toNat = sc.toNat + (cur - 1#32).toNat :=
    Common.bv32_add_toNat (hsc_toNat.symm ▸
      Nat.lt_trans hro_lt_cap (h1sc_eq ▸ fc_scap_lt32 pkg1.st.bounds))
  have hro_len : (sc + (cur - 1#32)).toNat < vs1.scratch_buf.length :=
    h1sb_len.symm ▸ hro_lt_sc.symm ▸ hsc_toNat.symm ▸ hro_lt_cap
  have hr1_len : (cur - 1#32).toNat < vs1.scratch_buf.length :=
    h1sb_len.symm ▸ Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hro_lt_cap
  have hm1d := pkg1.mem; dsimp only [CommitMem] at hm1d
  rw [h1sb']
  refine head_wp_sub (va := cur) (vb := 1#32) rfl rfl <|
    head_wp_add (va := sc) (vb := cur - 1#32) rfl rfl <|
    fc_zidx32 hro_len ⟨_, fc_cm_sb_eq ▸ hm1d⟩ <| fc_zidx32 hr1_len ⟨_, fc_cm_sb_eq ▸ hm1d⟩ ?_
  rw [h1fl, h1ar]
  exact phase4_inner_loop L8 hUnwatch hsc_toNat hr1_le
    (by rw [List.getElem?_eq_getElem (hro_lt_sc ▸ hro_len), Option.getD_some]; congr 1)
    (by rw [List.getElem?_eq_getElem hr1_len, Option.getD_some]) pkg1
    fun q' gd' h2 vs2 m2 pkg2 _ =>
      hL8 (q', gd', cur - 1#32, h2, vs2) m2 (hr1_toNat.symm ▸ Nat.sub_lt hcur_pos' (by decide))
        ⟨Nat.le_trans hr1_le (Nat.le_succ bk), pkg2⟩

/-! ## 2. Preamble, Passes, Phase-1 Checks, Init-Fresh-Variable & Main Proof -/

private theorem arrSet_commitRest_set_repr_wsort (h : FullHdr) (vs : ArrVals)
    (rp ws : List (BitVec 32)) :
    ArrSet h commitRestArrs ((vs.set .repr rp).set .wsort ws) = ArrSet h commitRestArrs vs := by
  rw [ArrSet.set_of_not_mem (as := commitRestArrs) (vs := vs.set .repr rp) (a := .wsort)
    (by decide) ws, ArrSet.set_of_not_mem (as := commitRestArrs) (vs := vs) (a := .repr)
    (by decide) rp]

private noncomputable def commitInitAndStoresExpr (hp ws_p : Val i64)
    (cont : Val i64 → Tup Val [i32] → Val i64 → Val i64 → Val i64 → Expr Val Cont [Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  cwFld hp 776#64 fun fv64 => cwU (.trunc 64 32) (.var fv64) fun fv =>
  cwFld hp 776#64 fun cv64 => cwB (.add i64) (.var cv64) (.imm 1#64) fun cv1 =>
  cwSetFld hp 776#64 (.var cv1)
    (.call (as := [i64, i32]) (bs := []) "kissat_init_fresh_variable"
      (.var hp, .var fv, ()) fun _ =>
    cwFld hp 816#64 fun deg =>
    cwB (.shl i32) (.var fv) (.imm 1#32) fun f0 =>
    cwZIdx32Ptr deg f0 fun p0 => .store (.imm (t := i32) 0#32) (.var p0)
    (cwB (.shl i32) (.var fv) (.imm 1#32) fun f1 =>
     cwB (.or i32) (.var f1) (.imm 1#32) fun f1o =>
     cwZIdx32Ptr deg f1o fun p1 => .store (.imm (t := i32) 0#32) (.var p1)
     (cwB (.shl i32) (.var fv) (.imm 1#32) fun f2 =>
      cwZIdx32Ptr ws_p f2 fun p2 => .store (.imm (t := i32) 0#32) (.var p2)
      (cwB (.shl i32) (.var fv) (.imm 1#32) fun f3 =>
       cwB (.or i32) (.var f3) (.imm 1#32) fun f3o =>
       cwZIdx32Ptr ws_p f3o fun p3 => .store (.imm (t := i32) 0#32) (.var p3)
       (.let_ { sig := [i32, i32], code := .shl i32, args := (.var fv, .imm 1#32, ()) }
         fun p => cwFld hp 136#64 fun tmp => cwFld hp 64#64 fun vals =>
         cwFld hp 120#64 fun wstk => cont deg p tmp vals wstk)))))

private theorem commit_init_and_stores_step {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {m5 : Mem 64} {F0 : Std.Internal.Sat.CNF Nat} {F_cur F1_cur : List (List Nat)}
    {h0 h1 : FullHdr} {vs0 vs1 : ArrVals} {hp ws_p : Val i64} {R : Mem 64 → Prop}
    (hInitFresh : Γ.Has "kissat_init_fresh_variable" Internal.kissatInitFreshVariableSpec)
    (hc1 : CommitState F0 F_cur h0 vs0 h1 vs1) (hcv1 : h1.cur_vars = h0.cur_vars)
    (hcv_lt0 : h0.cur_vars.toNat < h0.max_vars.toNat) (hws_eq : h0.wsort = ws_p)
    (hext : Ref.ExtUnsatSound F0 (h0.cur_vars.toNat + 1) F1_cur)
    (hent : (Ref.cnfOfClauses F1_cur).Entails (Ref.cnfOfClauses F_cur))
    (hm5 : CommitMem hp h1 h1 vs1 vs1 R m5)
    (cont : Val i64 → Tup Val [i32] → Val i64 → Val i64 → Val i64 → Expr Val Cont [Ty.bool])
    (hcont : ∀ (fvLit : Val i32) (h2 : FullHdr) (vs3 : ArrVals) (m3 : Mem 64),
      CommitState F0 F1_cur h0 vs0 h2 vs3 → fvLit.toNat = 2 * h0.cur_vars.toNat →
      h2.cur_vars.toNat = h0.cur_vars.toNat + 1 → h2.arena_len = h1.arena_len →
      h2.res_sz = h1.res_sz → vs3.arena = vs1.arena → vs3.scratch_buf = vs1.scratch_buf →
      CommitMem hp h2 h2 vs3 vs3 R m3 →
      wp Γ Q X (cont h0.repr (fvLit, ()) h0.tmp_lits h0.values h0.watch_stk) m3) :
    wp Γ Q X (commitInitAndStoresExpr hp ws_p cont) m5 := by
  unfold commitInitAndStoresExpr
  have hcv_lt1 : h1.cur_vars.toNat < h1.max_vars.toNat := by
    rw [hcv1, commitHdrRel_max_vars hc1.rel]; exact hcv_lt0
  have hcv_lt32 : h1.cur_vars.toNat < 2 ^ 32 :=
    Nat.lt_trans hcv_lt1 (factorHdrBounds_max_vars_lt32 hc1.bounds)
  have hfv_toNat : (BitVec.setWidth 32 h1.cur_vars).toNat = h0.cur_vars.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hcv_lt32, hcv1]
  have hcv1_toNat : (h1.cur_vars + 1#64).toNat = h0.cur_vars.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, hcv1,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right (hcv1 ▸ hcv_lt32) 1) (by decide))]
  dsimp only [CommitMem] at hm5; have hm5_h := fc_cm_hdr_eq ▸ hm5
  refine fc_ld_hdr (off := 776) (by decide) h1.slice_cur_vars ⟨_, hm5_h⟩ <|
    head_wp_trunc (va := h1.cur_vars) rfl (by decide) <|
    fc_ld_hdr (off := 776) (by decide) h1.slice_cur_vars ⟨_, hm5_h⟩ <|
    head_wp_add (va := h1.cur_vars) (vb := 1#64) rfl rfl <|
    fc_st_hdr (h' := h1.set_cur_vars (h1.cur_vars + 1#64)) (off := 776) (by decide)
      h1.slice_cur_vars (h1.set_cur_vars_toBytes _) hm5_h fun m5' hm5' => ?_
  let h1c := h1.set_cur_vars (h1.cur_vars + 1#64)
  have hb1c : FactorHdrBounds h1c := factorHdrBounds_set_cur_vars_le hc1.bounds
    (show h1.cur_vars.toNat ≤ (h1.cur_vars + 1#64).toNat from
      hcv1_toNat.symm ▸ hcv1.symm ▸ Nat.le_succ _)
    (show (h1.cur_vars + 1#64).toNat ≤ h1.max_vars.toNat from hcv1_toNat.symm ▸ hcv1 ▸ hcv_lt1)
  have hlen1c : ArrLensOk h1c factorCommitArrs vs1 :=
    arrLensOk_of_commitRel (commitHdrRel_set_cur_vars (commitHdrRel_refl h1) _)
      hc1.lens (fun _ _ => rfl)
  refine head_wp_call (vs := (hp, BitVec.setWidth 32 h1.cur_vars, ())) rfl
    (initFreshVarCommit_of_spec hInitFresh _ _ _ _ ?_)
  refine ⟨h1c, vs1, R, hb1c,
    show (BitVec.setWidth 32 h1.cur_vars).toNat < (h1.cur_vars + 1#64).toNat from
      hfv_toNat.symm ▸ hcv1_toNat.symm ▸ Nat.lt_succ_self _,
    hlen1c, commitMem_to_arrSet rfl (fun _ _ _ => rfl)
      (commitMem_set_hdr (h' := h1c) (h := h1) rfl
        (by dsimp only [CommitMem]; exact fc_cm_hdr_eq.symm ▸ hm5')), ?_⟩
  intro unass' hl' qf' ql' vs2 m6 h2 hlens2 hpres2 hv0 hv1 hvo hm0_v hmo
    _hlvn hlvo _hrsnn hrso hwv0 hwvo hgu23 hm6
  have hfv_eq : (BitVec.setWidth 32 h1.cur_vars).toNat = h1.cur_vars.toNat :=
    hfv_toNat.trans (congrArg BitVec.toNat hcv1.symm)
  rw [hfv_eq] at hv0 hv1 hvo hm0_v hmo hlvo hrso hwv0 hwvo
  have hc_if := commitState_init_fresh hc1 hcv_lt1 hlens2 (fun a ha hno => hpres2 a ha hno)
    hv0 hv1 hvo hm0_v hmo hlvo hrso hwv0 hwvo hgu23 (hcv1.symm ▸ hext) hent
  have h2r := hdr_rel_ptrs hc_if.rel
  have hm6c := commitMem_of_arrSet hm6; dsimp only [CommitMem] at hm6c
  have hfv_lt31 : (BitVec.setWidth 32 h1.cur_vars).toNat < 2 ^ 31 :=
    hfv_toNat.symm ▸ Nat.lt_trans (hcv1 ▸ hcv_lt1)
      (Nat.lt_trans hb1c.toDenseHdrBounds.max_vars_lt (by decide))
  have heven32 : (BitVec.setWidth 32 h1.cur_vars <<< 1#32).toNat = 2 * h0.cur_vars.toNat :=
    (bv32_shl1_toNat hfv_lt31).trans (congrArg (2 * ·) hfv_toNat)
  have hodd32 : (BitVec.setWidth 32 h1.cur_vars <<< 1#32 ||| 1#32).toNat =
      2 * h0.cur_vars.toNat + 1 :=
    (bv32_shl1_or1_toNat hfv_lt31).trans (congrArg (fun x => 2 * x + 1) hfv_toNat)
  have hodd_lt : 2 * h0.cur_vars.toNat + 1 < 2 * h2.max_vars.toNat :=
    fc_2mul_add1_lt (hcv1 ▸ hcv_lt1)
  have hrep_odd : 2 * h0.cur_vars.toNat + 1 < vs2.repr.length :=
    (hc_if.lens .repr (by decide)).symm ▸ hodd_lt
  have hws_odd : 2 * h0.cur_vars.toNat + 1 < vs2.wsort.length :=
    (hc_if.lens .wsort (by decide)).symm ▸ hodd_lt
  have hm_ws : h2.wsort = ws_p := h2r.2.2.2.2.2.1.trans hws_eq
  rw [hm_ws] at hm6c
  have hm6_rw := fc_cm_hdr_rw_eq ▸ hm6c
  have hm6_h := sep_assoc (Eq (h2.At hp)) _ _ ▸ sep_assoc (Eq (h2.At hp) ⋆ _) _ _ ▸ hm6_rw
  have hm6_rep := fc_hrw_to_rep ▸ hm6_rw
  refine fc_ld_hdr (off := 816) (by decide) h2.slice_repr ⟨_, hm6_h⟩ <|
    head_wp_shl (va := BitVec.setWidth 32 h1.cur_vars) (vb := 1#32) rfl rfl <|
    fc_zidx32_st (heven32.symm ▸ Nat.lt_trans (Nat.lt_succ_self _) hrep_odd) hm6_rep fun m6a hm6a =>
    head_wp_shl (va := BitVec.setWidth 32 h1.cur_vars) (vb := 1#32) rfl rfl <|
    head_wp_or (va := BitVec.setWidth 32 h1.cur_vars <<< 1#32) (vb := 1#32) rfl rfl <|
    fc_zidx32_st (by
      change (BitVec.setWidth 32 h1.cur_vars <<< 1#32 ||| 1#32).toNat < _
      rw [List.length_set, hodd32]; exact hrep_odd) hm6a fun m6b hm6b => ?_
  have hm6b_ws := fc_rep_to_ws ▸ hm6b
  refine head_wp_shl (va := BitVec.setWidth 32 h1.cur_vars) (vb := 1#32) rfl rfl <|
    fc_zidx32_st (heven32.symm ▸ Nat.lt_trans (Nat.lt_succ_self _) hws_odd) hm6b_ws fun m6c hm6c' =>
    head_wp_shl (va := BitVec.setWidth 32 h1.cur_vars) (vb := 1#32) rfl rfl <|
    head_wp_or (va := BitVec.setWidth 32 h1.cur_vars <<< 1#32) (vb := 1#32) rfl rfl <|
    fc_zidx32_st (by
      change (BitVec.setWidth 32 h1.cur_vars <<< 1#32 ||| 1#32).toNat < _
      rw [List.length_set, hodd32]; exact hws_odd) hm6c' fun m7 hm7 => ?_
  have hm7_rw := fc_ws_to_hrw ▸ hm7
  have hm7_h := sep_assoc (Eq (h2.At hp)) _ _ ▸ sep_assoc (Eq (h2.At hp) ⋆ _) _ _ ▸ hm7_rw
  refine head_wp_shl (va := BitVec.setWidth 32 h1.cur_vars) (vb := 1#32) rfl rfl <|
    fc_ld_hdr (off := 136) (by decide) h2.slice_tmp_lits ⟨_, hm7_h⟩ <|
    fc_ld_hdr (off := 64) (by decide) h2.slice_values ⟨_, hm7_h⟩ <|
    fc_ld_hdr (off := 120) (by decide) h2.slice_watch_stk ⟨_, hm7_h⟩ ?_
  rw [h2r.1, h2r.2.2.2.1, h2r.2.2.2.2.1, h2r.2.2.2.2.2.2.2.1]
  let repr' := (vs2.repr.set (BitVec.setWidth 32 h1.cur_vars <<< 1#32).toNat 0#32).set
    (BitVec.setWidth 32 h1.cur_vars <<< 1#32 ||| 1#32).toNat 0#32
  let wsort' := (vs2.wsort.set (BitVec.setWidth 32 h1.cur_vars <<< 1#32).toNat 0#32).set
    (BitVec.setWidth 32 h1.cur_vars <<< 1#32 ||| 1#32).toNat 0#32
  let vs3 := (vs2.set .repr repr').set .wsort wsort'
  have hc3 := commitState_set_wsort (xs := wsort')
    (commitState_set_repr (xs := repr') hc_if (by rw [List.length_set, List.length_set]))
    (by dsimp only [ArrVals.set]; rw [List.length_set, List.length_set])
  refine hcont _ h2 vs3 m7 hc3 heven32 hcv1_toNat rfl rfl
    (hpres2 .arena (by decide) (by decide)) (hpres2 .scratch_buf (by decide) (by decide)) ?_
  dsimp only [CommitMem, vs3]; rw [arrSet_commitRest_set_repr_wsort]
  dsimp only [ArrVals.set]; rw [hm_ws]; exact fc_cm_hdr_rw_eq.symm ▸ hm7_rw

private noncomputable def phase1ReserveExpr (hp ws_p wat : Val i64)
    (cont : Arg Val Ty.bool → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  .group (sig := [[]]) (fun _Js5 => .cons (fun _ => .group (sig := [[Ty.bool]])
    (fun _Js6 => .cons (fun defr => .group (sig := [[]]) (fun _Js7 => .cons (fun _ =>
      .group (sig := [[]]) (fun _Js8 => .cons (fun _ => .ret (.imm false, ())) .nil)
        (fun Js8 => .jnz (.var defr.1)
          (cwFld hp 0x308#64 fun cv =>
           .call (as := [i64, i64, i64]) (bs := []) "kissat_fill_u64"
             (.var ws_p, .var cv, .imm 0#64, ()) fun _ => .jump Js8.1 ())
          (.jump Js8.1 ()))) .nil) (fun Js7 =>
      cwFld hp 0x28#64 fun wc => cwFld hp 0x38#64 fun wl =>
      cwB (.cmp .ult i64) (.var wc) (.var wl) fun p3 => .jnz (.var p3) (.jump Js7.1 ())
        (cwFld hp 0x28#64 fun wc2 => cwFld hp 0x38#64 fun wl2 =>
         cwB (.sub i64) (.var wc2) (.var wl2) fun p6 =>
         cwB (.cmp .ult i64) (.var p6) (.var wat) fun p7 =>
         .jnz (.var p7) (.jump Js7.1 ()) (cont (.var defr.1))))) .nil)
    (fun Js6 => cwFld hp 0x1d0#64 fun wu =>
      cwB (.cmp .ugt i64) (.var wu) (.imm 0#64) fun p2 => .jnz (.var p2)
        (.call (as := [i64]) (bs := []) "kissat_defrag_vectors"
           (.var hp, ()) fun _ => .jump Js6.1 (.imm true, ()))
        (.jump Js6.1 (.imm false, ())))) .nil) (fun Js5 =>
    cwFld hp 0x28#64 fun wc => cwFld hp 0x38#64 fun wl =>
    cwB (.cmp .ult i64) (.var wc) (.var wl) fun p3 => .jnz (.var p3) (.jump Js5.1 ())
      (cwFld hp 0x28#64 fun wc2 => cwFld hp 0x38#64 fun wl2 =>
       cwB (.sub i64) (.var wc2) (.var wl2) fun p6 =>
       cwB (.cmp .ult i64) (.var p6) (.var wat) fun p7 =>
       .jnz (.var p7) (.jump Js5.1 ()) (cont (.imm false))))

private noncomputable def commitPhase1CheckExpr (hp : Val i64) (h0 : FullHdr) (aw wat : Val i64)
    (cont : Tup Val [Ty.bool] → Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  cwFld hp 776#64 fun cv => cwFld hp 768#64 fun mv =>
  cwB (.cmp .uge i64) (.var cv) (.var mv) fun p0 =>
  .jnz (.var p0) (.ret (.imm false, ()))
    (cwFld hp 32#64 fun ac => cwFld hp 48#64 fun al =>
     cwB (.cmp .ult i64) (.var ac) (.var al) fun p1 =>
     .jnz (.var p1) (.ret (.imm false, ()))
       (cwFld hp 32#64 fun ac2 => cwFld hp 48#64 fun al2 =>
        cwB (.sub i64) (.var ac2) (.var al2) fun diff =>
        cwB (.cmp .ult i64) (.var diff) (.var aw) fun p2 =>
        .jnz (.var p2) (.ret (.imm false, ()))
          (.group (sig := [[Ty.bool]]) (fun _J4 => .cons cont .nil)
            fun J4 => phase1ReserveExpr hp h0.wsort wat
              (fun d => .jump (ts := [Ty.bool]) J4.1 (d, ())))))

private theorem commit_phase1_check_step {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m4 : Mem 64}
    {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 vs_w4 : ArrVals}
    {hp aw wat : Val i64} {R : Mem 64 → Prop}
    (hFill : Γ.Has "kissat_fill_u64" Limits.fillU64Spec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hc_w4 : CommitState F0 F_cur h0 vs0 h0 vs_w4)
    (hm_w4 : CommitMem hp h0 h0 vs_w4 vs_w4 R m4)
    (hQ_fail : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CommitState F0 F_cur h0 vs0 h' vs' →
      (Eq (h'.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' → Q (false, ()) m')
    (cont : Tup Val [Ty.bool] → Expr Val Cont [Ty.bool])
    (hcont : ∀ (defr : Val Ty.bool) (h1 : FullHdr) (vs1 : ArrVals) (m5 : Mem 64),
      CommitState F0 F_cur h0 vs0 h1 vs1 → h1.cur_vars = h0.cur_vars →
      h1.arena_len = h0.arena_len → h1.res_sz = h0.res_sz → vs1.arena = vs_w4.arena →
      vs1.scratch_buf = vs_w4.scratch_buf → CommitMem hp h1 h1 vs1 vs1 R m5 →
      h0.cur_vars.toNat < h0.max_vars.toNat → wp Γ Q X (cont (defr, ())) m5) :
    wp Γ Q X (commitPhase1CheckExpr hp h0 aw wat cont) m4 := by
  have hm_u := hm_w4; dsimp only [CommitMem] at hm_u
  have hm_h : ∃ R', (Eq (h0.At hp) ⋆ R') m4 := ⟨_, fc_cm_hdr_eq ▸ hm_u⟩
  have hFail : wp Γ Q X (.ret (.imm false, ())) m4 :=
    head_wp_ret rfl (hQ_fail h0 vs_w4 m4 hc_w4 (commitMem_to_arrSet rfl (fun _ _ _ => rfl) hm_w4))
  unfold commitPhase1CheckExpr
  refine fc_ld_hdr (off := 776) (by decide) h0.slice_cur_vars hm_h <|
    fc_ld_hdr (off := 768) (by decide) h0.slice_max_vars hm_h <|
    fc_cmp_uge_jnz (fun _ => hFail) fun hcv_lt0 =>
    fc_ld_hdr (off := 32) (by decide) h0.slice_arena_cap hm_h <|
    fc_ld_hdr (off := 48) (by decide) h0.slice_arena_len hm_h <|
    fc_cmp_ult_jnz (fun _ => hFail) fun _ =>
    fc_ld_hdr (off := 32) (by decide) h0.slice_arena_cap hm_h <|
    fc_ld_hdr (off := 48) (by decide) h0.slice_arena_len hm_h <|
    head_wp_sub rfl rfl <| fc_cmp_ult_jnz (fun _ => hFail) fun _ =>
    wp_join_state1 (t := Ty.bool) (fun st : Bool × FullHdr × ArrVals => st.1)
      (fun st m5 => CommitState F0 F_cur h0 vs0 st.2.1 st.2.2 ∧ st.2.1.cur_vars = h0.cur_vars ∧
        st.2.1.arena_len = h0.arena_len ∧ st.2.1.res_sz = h0.res_sz ∧
        st.2.2.arena = vs_w4.arena ∧ st.2.2.scratch_buf = vs_w4.scratch_buf ∧
        CommitMem hp st.2.1 st.2.1 st.2.2 st.2.2 R m5)
      (fun _ st m5 h5 => by
        rw [Blocks.get_here]
        exact hcont st.1 st.2.1 st.2.2 m5 h5.1 h5.2.1 h5.2.2.1 h5.2.2.2.1 h5.2.2.2.2.1
          h5.2.2.2.2.2.1 h5.2.2.2.2.2.2 hcv_lt0) fun J4 hJ4 =>
      phase1_reserve hFill hDefrag hc_w4 hm_w4 (fun d => .jump (ts := [Ty.bool]) J4 (d, ()))
        (fun a defr h1 vs1 m5 ha hc1 hcv1 hal1 hrsz1 har1 hsb1 hm5 => by
          rcases ha with rfl | ⟨rfl, rfl⟩
          · exact head_wp_jump rfl rfl
              (hJ4 (defr, h1, vs1) m5 ⟨hc1, hcv1, hal1, hrsz1, har1, hsb1, hm5⟩)
          · exact head_wp_jump rfl rfl
              (hJ4 (false, h1, vs1) m5 ⟨hc1, hcv1, hal1, hrsz1, har1, hsb1, hm5⟩))
        hQ_fail

private noncomputable def pass1AExpr {rs : List Ty} (sb_p wsort_p : Val i64) (mn32 : Val i32)
    (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  .group (fun Js => .cons (ts := [i32]) (fun p =>
    cwB (.cmp .ult i32) (.var p.1) (.var mn32) fun c => .jnz (.var c)
      (cwZIdx32 sb_p p.1 fun ld => caIncWsort wsort_p ld
        (cwB (.add i32) (.var p.1) (.imm 1#32) fun p12 => .jump Js.1 (.var p12, ())))
      cont) .nil) fun Js => .jump Js.1 (.imm 0#32, ())

private noncomputable def pass1BExpr {rs : List Ty} (best_k ro_best qn_best : Val i32)
    (ar_p sb_p wsort_p : Val i64)
    (cont : Tup Val [i64, i32] → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (fun Js => .cons (ts := [i64, i32]) (fun p =>
    cwB (.cmp .ult i32) (.var p.2.1) (.var qn_best) fun c => .jnz (.var c)
      (cwB (.add i32) (.var ro_best) (.var p.2.1) fun si => cwZIdx32 sb_p si fun ld =>
       .group (fun _Js2 => .cons (ts := [i64]) (fun p6 =>
         cwB (.add i32) (.var p.2.1) (.imm 1#32) fun p7 =>
         .jump Js.1 (.var p6.1, .var p7, ())) .nil) fun Js2 =>
       cwB (.and i32) (.var ld) (.imm 2147483648#32) fun msk =>
       cwB (.cmp .ne i32) (.var msk) (.imm 0#32) fun cbin => .jnz (.var cbin)
         (cwB (.and i32) (.var ld) (.imm 2147483647#32) fun lit =>
          caIncWsort wsort_p lit (.jump Js2.1 (.var p.1, ())))
         (cwU (.zext 32 64) (.var ld) fun zl => cwB (.add i64) (.var zl) (.imm 2#64) fun csi =>
          cwIdx32 ar_p csi fun csz => cwB (.add i64) (.var p.1) (.imm 3#64) fun aw3 =>
          cwU (.zext 32 64) (.var csz) fun zc => cwB (.add i64) (.var aw3) (.var zc) fun awn =>
          cwZIdx32 sb_p best_k fun flit =>
          caPass1BInner ar_p wsort_p ld flit csz (.jump Js2.1 (.var awn, ()))))
      (cont p)) .nil) fun Js => .jump Js.1 (.imm 16#64, .imm 0#32, ())

private noncomputable def pass2AExpr {rs : List Ty} (sb_p wsort_p wv_p : Val i64)
    (mn32 : Val i32) (wat0 : Val i64)
    (cont : Tup Val [i64, i32] → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (fun Js => .cons (ts := [i64, i32]) (fun p =>
    cwB (.cmp .ult i32) (.var p.2.1) (.var mn32) fun c => .jnz (.var c)
      (cwZIdx32 sb_p p.2.1 fun ld => cwZIdx32 wsort_p ld fun ld2 =>
       .group (fun _Js2 => .cons (ts := [i64]) (fun p8 =>
         cwB (.add i32) (.var p.2.1) (.imm 1#32) fun p9 =>
         .jump Js.1 (.var p8.1, .var p9, ())) .nil) fun Js2 =>
       caWatAdd wsort_p wv_p ld ld2 p.1 Js2.1)
      (cont p)) .nil) fun Js => .jump Js.1 (.var wat0, .imm 0#32, ())

private noncomputable def pass2BExpr {rs : List Ty} (best_k ro_best qn_best : Val i32)
    (ar_p sb_p wsort_p wv_p wat0 : Val i64)
    (cont : Tup Val [i64, i32] → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (fun Js => .cons (ts := [i64, i32]) (fun p =>
    cwB (.cmp .ult i32) (.var p.2.1) (.var qn_best) fun c => .jnz (.var c)
      (cwB (.add i32) (.var ro_best) (.var p.2.1) fun si => cwZIdx32 sb_p si fun ld =>
       .group (fun _Js2 => .cons (ts := [i64]) (fun p6 =>
         cwB (.add i32) (.var p.2.1) (.imm 1#32) fun p7 =>
         .jump Js.1 (.var p6.1, .var p7, ())) .nil) fun Js2 =>
       cwB (.and i32) (.var ld) (.imm 2147483648#32) fun msk =>
       cwB (.cmp .ne i32) (.var msk) (.imm 0#32) fun cbin => .jnz (.var cbin)
         (cwB (.and i32) (.var ld) (.imm 2147483647#32) fun lit =>
          cwZIdx32 wsort_p lit fun ld2 =>
          .group (fun _Js3 => .cons (ts := [i64]) (fun p14 =>
            .jump Js2.1 (.var p14.1, ())) .nil) fun Js3 =>
          caWatAdd wsort_p wv_p lit ld2 p.1 Js3.1)
         (cwU (.zext 32 64) (.var ld) fun zl => cwB (.add i64) (.var zl) (.imm 2#64) fun csi =>
          cwIdx32 ar_p csi fun csz => cwZIdx32 sb_p best_k fun flit =>
          caPass2BInner ar_p wsort_p wv_p ld flit csz p.1 fun w => .jump Js2.1 (.var w, ())))
      (cont p)) .nil) fun Js => .jump Js.1 (.var wat0, .imm 0#32, ())

private noncomputable def commitPassesExpr (best_k bk1 ro_best qn_best : Val i32)
    (ar_p sb_p wsort_p wv_p wat0 : Val i64)
    (cont : Tup Val [i64, i32] → Tup Val [i64, i32] → Expr Val Cont [Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  pass1AExpr sb_p wsort_p bk1
    (pass1BExpr best_k ro_best qn_best ar_p sb_p wsort_p fun p1b =>
      pass2AExpr sb_p wsort_p wv_p bk1 wat0 fun p2a =>
        pass2BExpr best_k ro_best qn_best ar_p sb_p wsort_p wv_p p2a.1 fun p2b => cont p1b p2b)

private theorem commit_passes_step {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m0 : Mem 64}
    {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {bump : Nat} {R : Mem 64 → Prop} {hp : BitVec 64} {best_k ro_val qn_val : Val i32}
    {wat0 : Val i64} (hm0 : FactorBvaMatrixInv F_cur h0 vs0 (best_k.toNat + 1) bump)
    (hc0 : CommitState F0 F_cur h0 vs0 h0 vs0)
    (hmn32_toNat : (best_k + 1#32).toNat = best_k.toNat + 1)
    (hro_eq : ro_val =
      vs0.scratch_buf[factorStepsCap h0.scratch_cap.toNat + best_k.toNat]?.getD 0#32)
    (hqn_eq : qn_val =
      vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + best_k.toNat]?.getD 0#32)
    (hm0_mem : CommitMem hp h0 h0 vs0 vs0 R m0)
    (cont : Tup Val [i64, i32] → Tup Val [i64, i32] → Expr Val Cont [Ty.bool])
    (hcont : ∀ (aw wat2 : Val i64) (wsort4 : List (BitVec 32)) (m4 : Mem 64),
      CommitState F0 F_cur h0 vs0 h0 (vs0.set .wsort wsort4) →
      CommitMem hp h0 h0 (vs0.set .wsort wsort4) (vs0.set .wsort wsort4) R m4 →
      wp Γ Q X (cont (aw, qn_val, ()) (wat2, qn_val, ())) m4) :
    wp Γ Q X (commitPassesExpr best_k (best_k + 1#32) ro_val qn_val h0.arena h0.scratch_buf
      h0.wsort h0.watch_vec wat0 cont) m0 := by
  unfold commitPassesExpr pass1AExpr pass1BExpr pass2AExpr pass2BExpr
  obtain ⟨hsb_lt32, hbk1_sb, hsb_p1, hroqn_sb, hbin_b, hlg_b⟩ :=
    commit_pass_bounds hc0.bounds hc0.lens hc0.wit hm0
  have hbk_sb : best_k.toNat < vs0.scratch_buf.length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hbk1_sb
  dsimp only [CommitMem] at hm0_mem
  refine commitPass1A (m := m0) h0.scratch_buf h0.wsort (best_k + 1#32) vs0.scratch_buf
    vs0.wsort _ _ (fc_cm_p1a_eq ▸ hm0_mem) (hmn32_toNat.symm ▸ hbk1_sb)
    (fun i hi => (hsb_p1 i (hmn32_toNat ▸ hi)).1) fun wsort1 m1 hw1_len hm1 =>
    commitPass1B (m := m1) best_k ro_val qn_val h0.arena h0.scratch_buf h0.wsort
      vs0.arena vs0.scratch_buf wsort1 _ _ (fc_cm_p1b_eq ▸ fc_cm_p1a_eq.symm ▸ hm1) hbk_sb hsb_lt32
      (hro_eq.symm ▸ hqn_eq.symm ▸ hroqn_sb)
      (fun q hq hbin => by
        rw [hro_eq] at hbin ⊢; rw [hqn_eq] at hq; rw [hw1_len]; exact (hbin_b q hq hbin).1)
      (fun q hq hlg => by
        rw [hro_eq] at hlg ⊢; rw [hqn_eq] at hq; rcases hlg_b q hq hlg with ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun k hk => hw1_len.symm ▸ (h3 k hk).1⟩)
      fun aw wsort2 m2 hw2_len hm2 =>
    commitPass2A (m := m2) h0.scratch_buf h0.wsort h0.watch_vec (best_k + 1#32) wat0
      vs0.scratch_buf wsort2 vs0.watch_vec _ _ (fc_cm_p2a_eq ▸ fc_cm_p1b_eq.symm ▸ hm2)
      (hmn32_toNat.symm ▸ hbk1_sb)
      (fun i hi => by rw [hmn32_toNat] at hi; rw [hw2_len, hw1_len]; exact (hsb_p1 i hi).1)
      (fun i hi => (hsb_p1 i (hmn32_toNat ▸ hi)).2) fun wat1 wsort3 m3 hw3_len hm3 =>
    commitPass2B (m := m3) best_k ro_val qn_val h0.arena h0.scratch_buf h0.wsort h0.watch_vec wat1
      vs0.arena vs0.scratch_buf wsort3 vs0.watch_vec _ _ (fc_cm_p2b_eq ▸ fc_cm_p2a_eq.symm ▸ hm3)
      hbk_sb hsb_lt32 (hro_eq.symm ▸ hqn_eq.symm ▸ hroqn_sb)
      (fun q hq hbin => by
        rw [hro_eq] at hbin ⊢; rw [hqn_eq] at hq
        rw [hw3_len, hw2_len, hw1_len]; exact hbin_b q hq hbin)
      (fun q hq hlg => by
        rw [hro_eq] at hlg ⊢; rw [hqn_eq] at hq; rcases hlg_b q hq hlg with ⟨h1, h2, h3⟩
        exact ⟨h1, h2, fun k hk => by rw [hw3_len, hw2_len, hw1_len]; exact h3 k hk⟩)
      fun wat2 wsort4 m4 hw4_len hm4 =>
    hcont aw wat2 wsort4 m4
      (commitState_set_wsort hc0 (hw4_len.trans (hw3_len.trans (hw2_len.trans hw1_len)))) (by
        dsimp only [CommitMem]
        rw [ArrSet.set_of_not_mem (as := commitRestArrs) (vs := vs0) (a := .wsort)
          (by decide) wsort4]
        exact fc_cm_p2b_eq.symm ▸ hm4)

private noncomputable def mkCommitHdr (h : FullHdr)
    (ar_p sb_p ws_p fl_p wv_p rep_p tmp_p val_p wstk_p : Val i64) : FullHdr :=
  { h with
    arena := ar_p, scratch_buf := sb_p, wsort := ws_p, flags := fl_p,
    watch_vec := wv_p, repr := rep_p, tmp_lits := tmp_p, values := val_p, watch_stk := wstk_p }

private noncomputable def commitPreambleExpr (hp : Val i64) (best_k : Val i32)
    (cont : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Tup Val [i32] → Tup Val [i32] → Val i32 → Val i32 → Tup Val [i64] →
      Expr Val Cont [Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  cwFld hp 760#64 fun oom => cwB (.cmp .ne i64) (.var oom) (.imm 0#64) fun coom =>
  .jnz (.var coom) (.ret (.imm false, ()))
    (cwFld hp 928#64 fun scap =>
     .call (as := [i64]) (bs := [i32]) "kissat_factor_steps_cap" (.var scap, ()) fun sc =>
     cwB (.cmp .eq i32) (.var sc.1) (.imm 0#32) fun c0 =>
     .jnz (.var c0) (.ret (.imm false, ()))
       (cwB (.cmp .uge i32) (.var best_k) (.var sc.1) fun c1 =>
        .jnz (.var c1) (.ret (.imm false, ()))
          (cwFld hp 112#64 fun ar_p => cwFld hp 920#64 fun sb_p =>
           cwFld hp 408#64 fun ws_p => cwFld hp 800#64 fun fl_p =>
           cwFld hp 104#64 fun wv_p =>
           .let_ { sig := [i32, i32], code := .add i32,
                   args := (.var best_k, .imm 1#32, ()) } fun bk1 =>
           cwB (.add i32) (.var sc.1) (.var best_k) fun roi =>
           cwZIdx32 sb_p roi fun ro =>
           cwB (.mul i32) (.imm 2#32) (.var sc.1) fun sc2 =>
           cwB (.add i32) (.var sc2) (.var best_k) fun qni =>
           cwZIdx32 sb_p qni fun qn =>
           cwU (.zext 32 64) (.var bk1.1) fun z1 =>
           cwU (.zext 32 64) (.var qn) fun z2 =>
           cwB (.add i64) (.var z1) (.var z2) fun s1 =>
           cwB (.add i64) (.var s1) (.imm 8#64) fun s2 =>
           cwU (.sext 32 64) (.imm 3#32) fun sh =>
           .let_ { sig := [i64, i64], code := .shl i64, args := (.var s2, .var sh, ()) }
             fun wat0 =>
           cont ar_p sb_p ws_p fl_p wv_p sc bk1 ro qn wat0)))

private noncomputable def commitPreExpr (h_base : FullHdr) (hp : Val i64) (best_k : Val i32)
    (cont : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Tup Val [i32] → Tup Val [i32] → Val i32 → Val i32 →
      Val i64 → Tup Val [i32] → Val i64 → Val i64 → Val i64 → Tup Val [Ty.bool] →
      Expr Val Cont [Ty.bool]) :
    Expr Val Cont [Ty.bool] :=
  commitPreambleExpr hp best_k (fun ar_p sb_p ws_p fl_p wv_p sc bk1 ro qn wat0 =>
    commitPassesExpr best_k bk1.1 ro qn ar_p sb_p ws_p wv_p wat0.1 (fun p1b p2b =>
      commitPhase1CheckExpr hp
        (mkCommitHdr h_base ar_p sb_p ws_p fl_p wv_p h_base.repr h_base.tmp_lits
          h_base.values h_base.watch_stk)
        p1b.1 p2b.1 (fun defr =>
        commitInitAndStoresExpr hp ws_p (fun rep_p fvLit tmp_p val_p wstk_p =>
          cont ar_p sb_p ws_p fl_p wv_p sc bk1 ro qn rep_p fvLit tmp_p val_p wstk_p defr))))

private theorem commit_preamble_carve {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {hp : Val i64} {best_k : Val i32} {h0 : FullHdr} {sb : List (BitVec 32)}
    {R_pre : Mem 64 → Prop}
    {cont : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Tup Val [i32] → Tup Val [i32] → Val i32 → Val i32 → Tup Val [i64] →
      Expr Val Cont [Ty.bool]}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hsc_le : factorStepsCap h0.scratch_cap.toNat ≤ 4096)
    (hbk_lt : best_k.toNat < factorStepsCap h0.scratch_cap.toNat)
    (hsb_ro : factorStepsCap h0.scratch_cap.toNat + best_k.toNat < sb.length)
    (hsb_qn : 2 * factorStepsCap h0.scratch_cap.toNat + best_k.toNat < sb.length)
    (hm_pre : (Eq (h0.At hp) ⋆ array (t := i32) h0.scratch_buf sb ⋆ R_pre) m)
    (hFail : Q (false, ()) m)
    (hOk : ∀ (ro_val qn_val : Val i32) (wat0 : Tup Val [i64]),
      ro_val = sb[factorStepsCap h0.scratch_cap.toNat + best_k.toNat]?.getD 0#32 →
      qn_val = sb[2 * factorStepsCap h0.scratch_cap.toNat + best_k.toNat]?.getD 0#32 →
      wp Γ Q X (cont h0.arena h0.scratch_buf h0.wsort h0.flags h0.watch_vec
        (BitVec.ofNat 32 (factorStepsCap h0.scratch_cap.toNat), ())
        (best_k + 1#32, ()) ro_val qn_val wat0) m) :
    wp Γ Q X (commitPreambleExpr hp best_k cont) m := by
  have hsc_bv : (BitVec.ofNat 32 (factorStepsCap h0.scratch_cap.toNat)).toNat =
      factorStepsCap h0.scratch_cap.toNat :=
    Common.bv32_ofNat_toNat (fc_sc_lt32 h0.scratch_cap.toNat)
  have hm_h : ∃ R', (Eq (h0.At hp) ⋆ R') m := ⟨_, sep_assoc (Eq (h0.At hp)) _ R_pre ▸ hm_pre⟩
  have hm_s : ∃ R', (array (t := i32) h0.scratch_buf sb ⋆ R') m :=
    ⟨_, sep_assoc (array (t := i32) h0.scratch_buf sb) _ R_pre ▸ fc_s2 ▸ hm_pre⟩
  have hRetF : wp Γ Q X (.ret (.imm false, ())) m := head_wp_ret rfl hFail
  unfold commitPreambleExpr
  refine fc_ld_hdr (off := 760) (by decide) h0.slice_oom hm_h <|
    fc_cmp_ne_jnz (fun _ => hRetF) fun _ =>
    fc_ld_hdr (off := 928) (by decide) h0.slice_scratch_cap hm_h <|
    head_wp_call (vs := (h0.scratch_cap, ())) rfl (hCap _ _ _ _ ?_)
  dsimp only [factorStepsCapSpec]
  let sc := BitVec.ofNat 32 (factorStepsCap h0.scratch_cap.toNat)
  have hro_add : (sc + best_k).toNat = factorStepsCap h0.scratch_cap.toNat + best_k.toNat := by
    rw [Common.bv32_add_toNat (hsc_bv.symm ▸ Nat.lt_of_le_of_lt
      (Nat.add_le_add hsc_le (Nat.le_trans (Nat.le_of_lt hbk_lt) hsc_le)) (by decide)), hsc_bv]
  have h2sc : (2#32 * sc).toNat = 2 * factorStepsCap h0.scratch_cap.toNat := by
    rw [BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl, hsc_bv,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hsc_le) (by decide))]
  have hqn_add : (2#32 * sc + best_k).toNat =
      2 * factorStepsCap h0.scratch_cap.toNat + best_k.toNat := by
    rw [Common.bv32_add_toNat (h2sc.symm ▸ Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.mul_le_mul_left 2 hsc_le) (Nat.le_trans (Nat.le_of_lt hbk_lt) hsc_le))
      (by decide)), h2sc]
  refine fc_cmp_eq_jnz (fun _ => hRetF) fun _ => fc_cmp_uge_jnz (fun _ => hRetF) fun _ =>
    fc_ld_hdr (off := 112) (by decide) h0.slice_arena hm_h <|
    fc_ld_hdr (off := 920) (by decide) h0.slice_scratch_buf hm_h <|
    fc_ld_hdr (off := 408) (by decide) h0.slice_wsort hm_h <|
    fc_ld_hdr (off := 800) (by decide) h0.slice_flags hm_h <|
    fc_ld_hdr (off := 104) (by decide) h0.slice_watch_vec hm_h <|
    head_wp_add (va := best_k) (vb := 1#32) rfl rfl <|
    head_wp_add (va := sc) (vb := best_k) rfl rfl <| fc_zidx32 (hro_add.symm ▸ hsb_ro) hm_s <|
    head_wp_mul (va := 2#32) (vb := sc) rfl rfl <|
    head_wp_add (va := 2#32 * sc) (vb := best_k) rfl rfl <|
    fc_zidx32 (hqn_add.symm ▸ hsb_qn) hm_s <|
    head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_sext rfl (by decide) <|
    head_wp_shl rfl rfl <| hOk _ _ _
      (by rw [List.getElem?_eq_getElem hsb_ro, Option.getD_some]; congr 1)
      (by rw [List.getElem?_eq_getElem hsb_qn, Option.getD_some]; congr 1)

private theorem commit_pre_step {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {F0 : Std.Internal.Sat.CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {vs0 : ArrVals}
    {bump : Nat} {R : Mem 64 → Prop} {hp : Val i64} {best_k : Val i32}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hFill : Γ.Has "kissat_fill_u64" Limits.fillU64Spec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hInitFresh : Γ.Has "kissat_init_fresh_variable" Internal.kissatInitFreshVariableSpec)
    (hbd0 : FactorHdrBounds h0) (hlen0 : ArrLensOk h0 factorCommitArrs vs0)
    (hwit0 : FactorWitnessInv F0 F_cur h0 vs0) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vs0.arena)
    (hmrk0 : MrkZero h0 vs0) (hdm0 : h0.dense_mode ≠ 0#64)
    (hm0 : FactorBvaMatrixInv F_cur h0 vs0 (best_k.toNat + 1) bump)
    (hbk_lt : best_k.toNat < factorStepsCap h0.scratch_cap.toNat)
    (hm : (Eq (h0.toBytes.At hp) ⋆ ArrSet h0 factorCommitArrs vs0 ⋆ R) m)
    (hQ : ∀ (ok : Bool) (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorCommitHdr h0 cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql'
        inc' oom' bva' rsz';
      FactorHdrBounds h' → ArrLensOk h' factorCommitArrs vs' →
      (∃ F_cur', FactorWitnessInv F0 F_cur' h' vs') →
      ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → h'.dense_mode ≠ 0#64 →
      h0.cur_vars.toNat ≤ h'.cur_vars.toNat → h0.arena_len.toNat ≤ h'.arena_len.toNat →
      (∀ r ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat,
        r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      h0.trail_end.toNat ≤ h'.trail_end.toNat →
      vs'.glue_used[23]? = vs0.glue_used[23]? →
      (ok = true → h'.cur_vars.toNat = h0.cur_vars.toNat + 1 ∧
        FactorBvaCommittedOk h' vs' best_k.toNat) →
      (Eq (h'.toBytes.At hp) ⋆ ArrSet h' factorCommitArrs vs' ⋆ R) m' → Q (ok, ()) m')
    (cont : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Tup Val [i32] → Tup Val [i32] → Val i32 → Val i32 →
      Val i64 → Tup Val [i32] → Val i64 → Val i64 → Val i64 → Tup Val [Ty.bool] →
      Expr Val Cont [Ty.bool])
    (hcont : ∀ (defr : Val Ty.bool) (fvLit ro_val qn_val : Val i32) (h2 : FullHdr)
        (vs2 : ArrVals) (m3 : Mem 64),
      ro_val = vs0.scratch_buf[factorStepsCap h0.scratch_cap.toNat + best_k.toNat]?.getD 0#32 →
      qn_val = vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat + best_k.toNat]?.getD 0#32 →
      CommitState F0 (bvaExtendFormula F_cur (2 * h0.cur_vars.toNat + 1)
        (bvaFactors vs0.scratch_buf best_k.toNat) (bvaQuotients hm0)) h0 vs0 h2 vs2 →
      fvLit.toNat = 2 * h0.cur_vars.toNat → h2.cur_vars.toNat = h0.cur_vars.toNat + 1 →
      h2.arena_len = h0.arena_len → h2.res_sz = h0.res_sz →
      vs2.arena = vs0.arena → vs2.scratch_buf = vs0.scratch_buf →
      CommitMem hp h2 h2 vs2 vs2 R m3 →
      (∀ t ≤ best_k.toNat,
        (Ref.cnfOfClauses (bvaExtendFormula F_cur (2 * h0.cur_vars.toNat + 1)
          (bvaFactors vs0.scratch_buf best_k.toNat) (bvaQuotients hm0))).EntailsClause
          (Ref.cnfClause [2 * h0.cur_vars.toNat, (vs0.scratch_buf[t]?.getD 0#32).toNat])) →
      (∀ q (hq : q < (vs0.scratch_buf[2 * factorStepsCap h0.scratch_cap.toNat +
          best_k.toNat]?.getD 0#32).toNat),
        (Ref.cnfOfClauses (bvaExtendFormula F_cur (2 * h0.cur_vars.toNat + 1)
          (bvaFactors vs0.scratch_buf best_k.toNat) (bvaQuotients hm0))).EntailsClause
          (Ref.cnfClause ((2 * h0.cur_vars.toNat + 1) ::
            (bvaQuotients hm0)[q]'(by rw [bvaQuotients_length]; exact hq)))) →
      wp Γ Q X
        (cont h0.arena h0.scratch_buf h0.wsort h0.flags h0.watch_vec
          (BitVec.ofNat 32 (factorStepsCap h0.scratch_cap.toNat), ()) (best_k + 1#32, ())
          ro_val qn_val h0.repr (fvLit, ()) h0.tmp_lits h0.values h0.watch_stk (defr, ()))
        m3) :
    wp Γ Q X (commitPreExpr h0 hp best_k cont) m := by
  have hc0 : CommitState F0 F_cur h0 vs0 h0 vs0 :=
    ⟨commitHdrRel_refl h0, hbd0, hlen0, hwit0, hnd0, hmrk0, hdm0,
     Nat.le_refl _, Nat.le_refl _, fun _ hr => hr, Nat.le_refl _, rfl⟩
  have hmn32_toNat : (best_k + 1#32).toNat = best_k.toNat + 1 :=
    Common.bv32_add_toNat (fc_add1_lt32 hm0.2.2.1 (fc_sc_lt32 h0.scratch_cap.toNat))
  have hsb_len : vs0.scratch_buf.length = h0.scratch_cap.toNat := hlen0 .scratch_buf (by decide)
  have h3sc : 2 * factorStepsCap h0.scratch_cap.toNat + factorStepsCap h0.scratch_cap.toNat ≤
      vs0.scratch_buf.length := hsb_len.symm ▸ Nat.le_trans
    (Nat.succ_mul 2 (factorStepsCap h0.scratch_cap.toNat) ▸
      Nat.mul_le_mul_right _ (by decide : 3 ≤ 4)) (Nat.le_trans hm0.2.2.2.1 hm0.2.2.2.2.1)
  have hsb_qn : 2 * factorStepsCap h0.scratch_cap.toNat + best_k.toNat < vs0.scratch_buf.length :=
    fc_add_lt_le hbk_lt h3sc
  have hsb_ro : factorStepsCap h0.scratch_cap.toNat + best_k.toNat < vs0.scratch_buf.length :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide)) _) hsb_qn
  have hcm0 := commitMem_of_arrSet hm
  have hcm0_u := hcm0; dsimp only [CommitMem] at hcm0_u
  unfold commitPreExpr
  refine commit_preamble_carve hCap (factorStepsCap_le _) hbk_lt hsb_ro hsb_qn
    (fc_cm_hdr_sb_eq ▸ hcm0_u)
    (commitState_to_Q hc0 false (fun h => absurd h Bool.false_ne_true) hm hQ)
    fun ro_val qn_val wat0 hro_eq hqn_eq => ?_
  dsimp only [mkCommitHdr]
  refine commit_passes_step hm0 hc0 hmn32_toNat hro_eq hqn_eq hcm0 _
    fun aw wat2 _ m4 hc_w4 hm_w4 =>
    commit_phase1_check_step (aw := aw) (wat := wat2) hFill hDefrag hc_w4 hm_w4
      (fun h' vs' m' hc' hm' => commitState_to_Q hc' false
        (fun h => absurd h Bool.false_ne_true) hm' hQ) _
      fun defr h1 vs1 m5 hc1 hcv1 hal1 hrsz1 har1 hsb1 hm5 hcv_lt0 => ?_
  obtain ⟨hext_bva, hent_bva, hent_2a, hent_2b⟩ := commit_bvaExtend_ok hc0.wit hm0
  exact commit_init_and_stores_step hInitFresh hc1 hcv1 hcv_lt0 rfl hext_bva hent_bva hm5 _
    fun fvLit h2 vs2 m3 hc2 hfv_lit hcv2 hal2 hrsz2 har2 hsb2 hm3 =>
      hcont defr fvLit ro_val qn_val h2 vs2 m3 hro_eq hqn_eq hc2 hfv_lit hcv2
        (hal2.trans hal1) (hrsz2.trans hrsz1) (har2.trans har1) (hsb2.trans hsb1)
        hm3 hent_2a hent_2b

/-- FrameCalc WP soundness proof for `kissat_factor_commit`. -/
public theorem kissat_factor_commit_wp (Γ : Env)
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hFill : Γ.Has "kissat_fill_u64" Limits.fillU64Spec)
    (hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec)
    (hInitFresh : Γ.Has "kissat_init_fresh_variable" Internal.kissatInitFreshVariableSpec)
    (hMark : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hAlloc : Γ.Has "kissat_allocate_clause" Arena.allocClauseSpec)
    (hUnwatch : Γ.Has "kissat_factor_unwatch_large" factorUnwatchLargeSpec) :
    ∀ a m Q X, factorCommitSpec a m Q X →
      Func.wp Γ Src.Factor.kissat_factor_commit_body a m Q X := by
  rintro ⟨hp, best_k, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, vs0, bump, R, hbd0, hlen0, hwit0, hnd0, hmrk0, hdm0, _h1bk, hbk_lt, hm0,
     hlay0, hrsz0, hm, hQ⟩
  have hmn32_toNat : (best_k + 1#32).toNat = best_k.toNat + 1 :=
    Common.bv32_add_toNat (fc_add1_lt32 hm0.2.2.1 (fc_sc_lt32 h0.scratch_cap.toNat))
  have har_len : h0.arena_len.toNat ≤ vs0.arena.length :=
    (hlen0 .arena (by decide)).symm ▸ hbd0.arena_len_le
  unfold Func.wp Src.Factor.kissat_factor_commit_body; dsimp only
  refine commit_pre_step hCap hFill hDefrag hInitFresh hbd0 hlen0 hwit0 hnd0 hmrk0 hdm0
    hm0 hbk_lt hm hQ _
    fun defr fvLit ro_val qn_val h2 vs2 m3 hro_eq hqn_eq hc2 hfv_lit hcv2 hal2 hrsz2 har2 hsb2
      hm3 hent_2a hent_2b => ?_
  have h2r := hdr_rel_ptrs hc2.rel
  refine phase2a_tup (rs := [Ty.bool]) (Q := Q) (X := X) (R := R)
    (hp := hp) (h_p := h0) (bk1 := best_k + 1#32) (fvLit0 := fvLit) (defr0 := defr)
    hMark hPush hm0 hmn32_toNat hfv_lit hcv2 hsb2 hc2 hm3 hent_2a
    h2r.2.1.symm h2r.2.2.2.2.2.2.1.symm h2r.2.2.2.2.2.2.2.2.symm _
    fun _ defr' ok' h3 vs3 m3' st3 hcv3 hal3 hrsz3 har3 hsb3 hm3' => ?_
  dsimp only; have h3r := hdr_rel_ptrs st3.rel
  refine phase2b_tup (rs := [Ty.bool]) (Q := Q) (X := X) (R := R)
    (hp := hp) (h_p := h0) (mn := best_k) (qoff := ro_val) (bk2 := qn_val) (fvLit0 := fvLit)
    hMark hPush hAlloc hUnwatch hm0 rfl hwit0.arena hnd0 har_len rfl
    (congrArg BitVec.toNat hro_eq) (congrArg BitVec.toNat hqn_eq) hfv_lit
    ((congrArg BitVec.toNat hcv3).trans hcv2) (hal3.trans hal2)
    (hrsz3.trans (hrsz2.trans hrsz0)) (har3.trans har2)
    hsb3 st3 hm3' hent_2b h3r.2.1.symm h3r.2.2.1.symm h3r.2.2.2.2.1.symm h3r.2.2.2.2.2.2.1.symm
    h3r.2.2.2.2.2.2.2.2.symm _ fun idx defr'' ok'' gd' id' h4 vs4 m4 pkg => ?_
  dsimp only
  exact phase34 hFill hUnwatch hm0 hlay0 hwit0.arena hnd0 har_len rfl rfl rfl rfl rfl rfl
    (by rw [BitVec.ofNat_toNat]; rfl) hqn_eq rfl hfv_lit pkg.st
    ((congrArg BitVec.toNat pkg.hcv).trans ((congrArg BitVec.toNat hcv3).trans hcv2)) pkg.hrsz
    pkg.hpfx pkg.hsb pkg.mem hQ

end LeanQbe.T.Examples.Kissat.Proofs.Factor
