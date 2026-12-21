/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Src.Aig
public import LeanQbe.T.Examples.Bitblast.Spec.Aig
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Segment Certificate & WP Soundness Proofs for `Bitblast.Src.Aig` (`Proofs.Aig`)

Coalesced upward-only module establishing all `11` AIG/literal-arena C0 WP proofs,
`specs_sigs`, and `cert : SegCert [] Src.Aig.fns Spec.Aig.specs` (`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.Aig

open LeanQbe.T

public theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact fun _ _ _ _ _ h => h

public theorem own_has {Γ : Env} (hOwn : Γ.Sat specs) (i : Nat)
    {e : SpecEntry} (he : specs[i]? = some e) : Γ.Has e.name e.spec :=
  Env.Sat.has hOwn (List.mem_of_getElem? he) (specs_xfree e (List.mem_of_getElem? he))

end LeanQbe.T.Examples.Bitblast.Spec.Aig

namespace LeanQbe.T.Examples.Bitblast.Proofs.Aig

open Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Aig LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Aig LeanQbe.T.Examples.Bitblast.Proofs.Lib

/-! ### Pure `Nat`, `BitVec`, `Sep` & `BVHdrState` Micro-Kit -/

private theorem bv32_beq_eq {a b : BitVec 32} : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]
private theorem bv32_bne_eq {a b : BitVec 32} : (a != b) = decide (a ≠ b) := by
  by_cases h : a = b <;> simp [h]
private theorem bv32_ult_eq {a b : BitVec 32} : a.ult b = decide (a.toNat < b.toNat) := rfl
private theorem bv32_ule_eq {a b : BitVec 32} : a.ule b = decide (a.toNat ≤ b.toNat) := rfl
private theorem bv64_ult_eq {a b : BitVec 64} : a.ult b = decide (a.toNat < b.toNat) := rfl
private theorem bv64_ule_eq {a b : BitVec 64} : a.ule b = decide (a.toNat ≤ b.toNat) := rfl
private theorem zext64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem zext64_trunc32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, zext64_toNat, Nat.mod_eq_of_lt x.isLt]
private theorem zext64_add_trunc32 (x y : BitVec 32) :
    (x.setWidth 64 + y.setWidth 64).setWidth 32 = x + y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, zext64_toNat, zext64_toNat,
    Nat.mod_mod_of_dvd _ (by decide), BitVec.toNat_add]
private theorem sext_32_64_mod64 (k : Nat) (hk : k < 64) :
    ((BitVec.ofNat 32 k).signExtend 64).toNat % 64 = k := by
  have hk31 : k < 2 ^ 31 := Nat.lt_trans hk (by decide)
  have hk32 : k < 2 ^ 32 := Nat.lt_trans hk31 (by decide)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32,
        decide_eq_false (Nat.not_le_of_gt hk31)]),
    zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32, Nat.mod_eq_of_lt hk]
private theorem bv32_and1_toNat (x : BitVec 32) : (x &&& 1#32).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
private theorem evalLit_ofBv_xor1 (g : Aig) (ρ : Nat → Bool) (l : BitVec 32) :
    g.evalLit ρ (UInt32.ofBitVec (l ^^^ 1#32)) = !(g.evalLit ρ (UInt32.ofBitVec l)) := by
  rw [show UInt32.ofBitVec (l ^^^ 1#32) = UInt32.ofBitVec l ^^^ 1 from UInt32.eq_of_toBitVec_eq rfl]
  exact Aig.evalLit_xor_one g ρ (UInt32.ofBitVec l)
private theorem bv32_xor1_shr1_toNat (l : BitVec 32) :
    ((l ^^^ 1#32) >>> 1).toNat = (l >>> 1).toNat :=
  congrArg BitVec.toNat <| BitVec.eq_of_getLsbD_eq fun i _ => by
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
    rw [show (1#32 : BitVec 32).getLsbD (1 + i) = false by
      rw [BitVec.getLsbD_ofNat, Nat.add_comm, Nat.testBit_succ]; simp, Bool.xor_false]
private theorem bv32_shl1_shr1_toNat {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    ((x <<< 1) >>> 1).toNat = x.toNat := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.pow_one,
    Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hx (by decide : 0 < 2)),
    Nat.mul_div_cancel _ (by decide)]
private theorem u32_ofBv_shl1 (x : BitVec 32) :
    UInt32.ofBitVec (x <<< 1) = UInt32.ofNat (2 * x.toNat) := by
  apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  change (x <<< 1).toNat = (BitVec.ofNat 32 (2 * x.toNat)).toNat
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
private theorem bv32_add1_toNat {x : BitVec 32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]
private theorem bv64_mul4_eq (i : BitVec 64) : i * 4#64 = BitVec.ofNat 64 (4 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]
private theorem bv32_zext_mul4_eq (i : BitVec 32) :
    i.setWidth 64 * 4#64 = BitVec.ofNat 64 (4 * i.toNat) := by rw [bv64_mul4_eq, zext64_toNat]
private theorem bv32_zext_mul8_eq (i : BitVec 32) :
    i.setWidth 64 * 8#64 = BitVec.ofNat 64 (8 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, zext64_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mul_comm]
private theorem sep3_r {H B R : Mem 64 → Prop} {m : Mem 64} (h : (H ⋆ B ⋆ R) m) :
    (H ⋆ (B ⋆ R)) m := sep_assoc H B R ▸ h
private theorem sep3_l {H B R : Mem 64 → Prop} {m : Mem 64} (h : (H ⋆ (B ⋆ R)) m) :
    (H ⋆ B ⋆ R) m := (sep_assoc H B R).symm ▸ h
private theorem sep3_b_front {H B R : Mem 64 → Prop} {m : Mem 64} (h : (H ⋆ B ⋆ R) m) :
    (B ⋆ (H ⋆ R)) m := by rw [sep_comm H B, sep_assoc] at h; exact h
private theorem sep3_b_back {H B R : Mem 64 → Prop} {m : Mem 64} (h : (B ⋆ (H ⋆ R)) m) :
    (H ⋆ B ⋆ R) m := by rw [← sep_assoc, sep_comm B H] at h; exact h
private theorem sep4_hdr_front {H A B R : Mem 64 → Prop} {m : Mem 64} (h : (H ⋆ A ⋆ B ⋆ R) m) :
    (H ⋆ (A ⋆ B ⋆ R)) m := by rw [sep_assoc H A B, sep_assoc H (A ⋆ B) R] at h; exact h
private theorem sep4_hdr_back {H A B R : Mem 64 → Prop} {m : Mem 64} (h : (H ⋆ (A ⋆ B ⋆ R)) m) :
    (H ⋆ A ⋆ B ⋆ R) m := by rw [← sep_assoc H (A ⋆ B) R, ← sep_assoc H A B] at h; exact h
private theorem sep4_a_front {H A B R : Mem 64 → Prop} {m : Mem 64} (h : (H ⋆ A ⋆ B ⋆ R) m) :
    (A ⋆ (H ⋆ B ⋆ R)) m := by
  rw [sep_comm H A, sep_assoc A H B, sep_assoc A (H ⋆ B) R] at h; exact h
private theorem sep4_a_back {H A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (H ⋆ B ⋆ R)) m) :
    (H ⋆ A ⋆ B ⋆ R) m := by
  rw [← sep_assoc A (H ⋆ B) R, ← sep_assoc A H B, sep_comm A H] at h; exact h
private theorem sep4_b_front {H A B R : Mem 64 → Prop} {m : Mem 64} (h : (H ⋆ A ⋆ B ⋆ R) m) :
    (B ⋆ (H ⋆ A ⋆ R)) m := by rw [sep_comm (H ⋆ A) B, sep_assoc B (H ⋆ A) R] at h; exact h
private theorem sep4_b_back {H A B R : Mem 64 → Prop} {m : Mem 64} (h : (B ⋆ (H ⋆ A ⋆ R)) m) :
    (H ⋆ A ⋆ B ⋆ R) m := by rw [← sep_assoc B (H ⋆ A) R, sep_comm B (H ⋆ A)] at h; exact h
private theorem hdr_load_u64 {h : BitVec 64} {s : BVHdrState} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < 10) (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i64 (h + BitVec.ofNat 64 (8 * i)) = some (s.u64s[i]'hi) := by
  unfold bvHdrMem at hm; rw [sep_assoc] at hm; exact loadVal_array64 hi hm
private theorem hdr_load_u32 {h : BitVec 64} {s : BVHdrState} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < 12) (hm : (bvHdrMem h s ⋆ R) m) :
    loadVal m i32 (h + BitVec.ofNat 64 (80 + 4 * i)) = some (s.u32s[i]'hi) := by
  unfold bvHdrMem at hm; rw [sep_comm (array64 h s.u64s), sep_assoc] at hm
  have hl := loadVal_array (t := i32) (xs := s.u32s) (i := i) (by decide) hi hm
  rw [show i32.bytes = 4 from rfl, BitVec.add_assoc, show (80 : BitVec 64) +
    BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (80 + 4 * i) from
    (BitVec.ofNat_add 80 (4 * i)).symm] at hl; exact hl
private theorem hdr_store_u64 {h : BitVec 64} {s : BVHdrState} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < 10) (v : BitVec 64) (hm : (bvHdrMem h s ⋆ R) m) (s' : BVHdrState)
    (hs64 : s'.u64s = s.u64s.set i v) (hs32 : s'.u32s = s.u32s) :
    storeOk m i64 (h + BitVec.ofNat 64 (8 * i)) ∧
      (bvHdrMem h s' ⋆ R) (storeMem m i64 (h + BitVec.ofNat 64 (8 * i)) v) := by
  unfold bvHdrMem at hm ⊢; rw [sep_assoc] at hm ⊢
  have hs := store_array64 (xs := s.u64s) (i := i) v hi hm; rw [hs64, hs32]; exact hs
private theorem hdr_store_u32 {h : BitVec 64} {s : BVHdrState} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < 12) (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) (s' : BVHdrState)
    (hs64 : s'.u64s = s.u64s) (hs32 : s'.u32s = s.u32s.set i v) :
    storeOk m i32 (h + BitVec.ofNat 64 (80 + 4 * i)) ∧
      (bvHdrMem h s' ⋆ R) (storeMem m i32 (h + BitVec.ofNat 64 (80 + 4 * i)) v) := by
  unfold bvHdrMem at hm ⊢; rw [sep_comm (array64 h s.u64s), sep_assoc] at hm
  have hs := store_array (t := i32) (xs := s.u32s) (i := i) v (by decide) hi hm
  rw [show i32.bytes = 4 from rfl, BitVec.add_assoc, show (80 : BitVec 64) +
    BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (80 + 4 * i) from
    (BitVec.ofNat_add 80 (4 * i)).symm] at hs
  exact ⟨hs.1, by rw [hs64, hs32, sep_comm (array64 h _), sep_assoc]; exact hs.2⟩

/-! ### Shared AIG Step & 3-Gate Composition Helpers -/

private theorem oom_zero_of_imp {o1 o2 : BitVec 32}
    (h : o1 ≠ 0#32 → o2 ≠ 0#32) (h2 : o2 = 0#32) : o1 = 0#32 :=
  Classical.byContradiction (h · h2)
private theorem aig_len_le_of_ext {h1 h2 : BVHdrState} {g1 g2 : Aig}
    {aw1 aw2 : List (BitVec 64)} {ht1 ht2 : List (BitVec 32)}
    (hi1 : AigInv h1 g1 aw1 ht1) (hi2 : AigInv h2 g2 aw2 ht2) (he : g1 ≤ g2) :
    h1.aig_len.toNat ≤ h2.aig_len.toNat := by
  rw [hi1.aig_len_eq, hi2.aig_len_eq, he.1]; exact Nat.add_le_add_left he.2.1 _
private theorem aig3_size_le {n0 n1 n2 n3 : Nat}
    (h1 : n1 ≤ n0 + 1) (h2 : n2 ≤ n1 + 1) (h3 : n3 ≤ n2 + 1) : n3 ≤ n0 + 3 :=
  Nat.le_trans h3 (Nat.le_trans (Nat.add_le_add_right h2 1) (Nat.add_le_add_right h1 2))
private theorem aig3_oom0 {hdr hdr1 hdr2 hdr3 : BVHdrState} {g g1 g2 : Aig}
    (hfr1 : hdr.AigFrame hdr1) (hfr2 : hdr1.AigFrame hdr2) (hext1 : g ≤ g1) (hext2 : g1 ≤ g2)
    (hsz1 : g1.nodes.size ≤ g.nodes.size + 1) (hsz2 : g2.nodes.size ≤ g1.nodes.size + 1)
    (hoom0_1 : hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 1 ≤ hdr.aig_cap.toNat →
      g.nodes.size + 1 ≤ bvMaxGates → hdr1.oom = 0#32)
    (hoom0_2 : hdr1.oom = 0#32 → g1.A + 1 + g1.nodes.size + 1 ≤ hdr1.aig_cap.toNat →
      g1.nodes.size + 1 ≤ bvMaxGates → hdr2.oom = 0#32)
    (hoom0_3 : hdr2.oom = 0#32 → g2.A + 1 + g2.nodes.size + 1 ≤ hdr2.aig_cap.toNat →
      g2.nodes.size + 1 ≤ bvMaxGates → hdr3.oom = 0#32)
    (h0 : hdr.oom = 0#32) (hcap : g.A + 1 + g.nodes.size + 3 ≤ hdr.aig_cap.toNat)
    (hmax : g.nodes.size + 3 ≤ bvMaxGates) : hdr3.oom = 0#32 := by
  have h1 := hoom0_1 h0 (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 3) _) hcap)
    (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 3) _) hmax)
  have hs12 : g1.nodes.size + 1 ≤ g.nodes.size + 2 := Nat.add_le_add_right hsz1 1
  have h2 := hoom0_2 h1 (by
      rw [hfr1.aig_cap, ← hext1.1, Nat.add_assoc (g.A + 1)]
      have hle2 : g.A + 1 + (g.nodes.size + 2) ≤ hdr.aig_cap.toNat := by
        rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) _) hcap
      exact Nat.le_trans (Nat.add_le_add_left hs12 (g.A + 1)) hle2)
    (Nat.le_trans hs12 (Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) _) hmax))
  have hs23 : g2.nodes.size + 1 ≤ g.nodes.size + 3 :=
    Nat.le_trans (Nat.add_le_add_right hsz2 1) (Nat.add_le_add_right hs12 1)
  exact hoom0_3 h2 (by
      rw [hfr2.aig_cap, hfr1.aig_cap, ← hext2.1, ← hext1.1, Nat.add_assoc (g.A + 1)]
      exact Nat.le_trans (Nat.add_le_add_left hs23 (g.A + 1)) (by rw [← Nat.add_assoc]; exact hcap))
    (Nat.le_trans hs23 hmax)
private def mkAndPost (Q : Post [i32]) (h : Val i64) (lhs rhs : BitVec 32)
    (hdr : BVHdrState) (g : Aig) (R : Mem 64 → Prop) : Prop :=
  ∀ (ret : BitVec 32) (hdr' : BVHdrState) (g' : Aig)
    (aigWords' : List (BitVec 64)) (htSlots' : List (BitVec 32)) (m' : Mem 64),
    hdr.AigFrame hdr' → g ≤ g' → g'.nodes.size ≤ g.nodes.size + 1 →
    AigInv hdr' g' aigWords' htSlots' → (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
    (hdr.oom = 0#32 → g.A + 1 + g.nodes.size + 1 ≤ hdr.aig_cap.toNat →
      g.nodes.size + 1 ≤ bvMaxGates → hdr'.oom = 0#32) →
    (hdr'.oom = 0#32 → (ret >>> 1).toNat < hdr'.aig_len.toNat ∧ ∀ ρ : Nat → Bool,
      g'.evalLit ρ (UInt32.ofBitVec ret) =
        (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs))) →
    (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
      array (t := i32) hdr'.ht_ptr htSlots' ⋆ R) m' →
    Q (ret, ()) m'
private theorem bv_mk_and_step {Γ : Env} (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {h : Val i64} (lhs rhs : Val i32)
    {hdr : BVHdrState} {g : Aig} {aw : List (BitVec 64)} {ht : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hinv : AigInv hdr g aw ht)
    (hbd : hdr.oom = 0#32 → (lhs >>> 1).toNat < hdr.aig_len.toNat ∧
      (rhs >>> 1).toNat < hdr.aig_len.toNat)
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆ R) m)
    (hk : mkAndPost (fun r m' => wp Γ Q X (k r) m') h lhs rhs hdr g R) :
    wp Γ Q X (.call "bv_mk_and" (as := [i64, i32, i32]) (bs := [i32])
      (Arg.var h, Arg.var lhs, Arg.var rhs, ()) k) m :=
  wp_call_of_spec _ _ (hMkAnd _ _ _ _ ⟨hdr, g, aw, ht, R, hinv, hbd, hm, hk⟩)

/-! ### `bv_hash_pair` & `bv_aig_init` -/

private theorem bv_hash_pair_wp (Γ : Env) :
    ∀ xs m Q X, bvHashPairSpec xs m Q X → Func.wp Γ bv_hash_pair_body xs m Q X := by
  rintro ⟨lhs, rhs, ⟨⟩⟩ m Q X hQ; dsimp only [Func.wp, bv_hash_pair_body]
  exact head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_xor rfl rfl <|
    head_wp_sext rfl (by decide) <| head_wp_lshr rfl rfl <| head_wp_xor rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_sext rfl (by decide) <| head_wp_lshr rfl rfl <|
    head_wp_xor rfl rfl <| head_wp_trunc rfl (by decide) <| head_wp_ret rfl (hQ _)

private theorem list_eq_replicate_of_getD {xs : List (BitVec 32)} {n : Nat}
    (hlen : xs.length = n) (hz : ∀ k < n, xs.getD k 1#32 = 0#32) :
    xs = List.replicate n 0#32 := by
  apply List.ext_getElem
  · simpa using hlen
  · intro i hi1 _
    have hget := hz i (hlen ▸ hi1)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] at hget
    simpa [List.getElem_replicate] using hget

private theorem bv_aig_init_wp (Γ : Env) :
    ∀ xs m Q X, bvAigInitSpec xs m Q X → Func.wp Γ bv_aig_init_body xs m Q X := by
  rintro ⟨h, aigPtr, aigCap, htPtr, htMask, numAtoms, ⟨⟩⟩ m Q X
    ⟨hdr, htSlots, R, hlen, hbd, _hna, hm, hQ⟩
  let h1 := { hdr with aig_ptr := aigPtr }; let h2 := { h1 with aig_cap := aigCap }
  let h3 := { h2 with ht_ptr := htPtr }; let h4 := { h3 with ht_mask := htMask }
  let h5 := { h4 with num_atoms := numAtoms }; let h6 := { h5 with aig_len := numAtoms + 1#32 }
  let hdr' := { h6 with oom := 0#32 }
  have hns : (htMask.setWidth 64 + 1#64).toNat = htSlots.length := by
    rw [BitVec.toNat_add, zext64_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl, ← hlen,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hbd (by decide))]
  dsimp only [Func.wp, bv_aig_init_body]
  refine head_wp_add rfl rfl <| head_wp_store rfl rfl
    (hdr_store_u64 3 (by decide) aigPtr (sep3_r hm) h1 rfl rfl) fun _ hm1 =>
    head_wp_add rfl rfl <| head_wp_store rfl rfl
    (hdr_store_u32 6 (by decide) aigCap hm1 h2 rfl rfl) fun _ hm2 =>
    head_wp_add rfl rfl <| head_wp_store rfl rfl
    (hdr_store_u64 4 (by decide) htPtr hm2 h3 rfl rfl) fun _ hm3 =>
    head_wp_add rfl rfl <| head_wp_store rfl rfl
    (hdr_store_u32 7 (by decide) htMask hm3 h4 rfl rfl) fun _ hm4 =>
    head_wp_add rfl rfl <| head_wp_store rfl rfl
    (hdr_store_u32 4 (by decide) numAtoms hm4 h5 rfl rfl) fun _ hm5 =>
    head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_store rfl rfl
    (hdr_store_u32 5 (by decide) (numAtoms + 1#32) hm5 h6 rfl rfl) fun _ hm6 =>
    head_wp_add rfl rfl <| head_wp_store rfl rfl
    (hdr_store_u32 10 (by decide) 0#32 hm6 hdr' rfl rfl) fun m7 hm7 =>
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl ?_
  refine wp_while_record
    (proj := fun st : BitVec 64 × List (BitVec 32) => (st.1, ()))
    (μ := fun st => htSlots.length - st.1.toNat)
    (Inv := fun st => st.1.toNat ≤ htSlots.length ∧
      st.2.length = htSlots.length ∧ ∀ k < st.1.toNat, st.2.getD k 1#32 = 0#32)
    (MemPred := fun st => bvHdrMem h hdr' ⋆ array (t := i32) htPtr st.2) (R := R) ?_ ?_
  · intro _ hJw
    exact head_wp_jump rfl rfl <| hJw (0#64, htSlots) m7
      ⟨Nat.zero_le _, rfl, fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩ (sep3_l hm7)
  · rintro _ ⟨i, cur⟩ ml ⟨hi_le, hcur_len, hzero⟩ hml ih
    dsimp only [Blocks.get] at hi_le hcur_len hzero hml ⊢
    refine head_wp_cmp_ult rfl rfl <| wp_jnz_decide (i.toNat < (htMask.setWidth 64 + 1#64).toNat)
      bv64_ult_eq (fun hi_raw => ?_) (fun hi_ge => ?_)
    · have hi_lt_s : i.toNat < htSlots.length := hns ▸ hi_raw
      have hi_lt : i.toNat < cur.length := hcur_len.symm ▸ hi_lt_s
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi_lt_s (Nat.lt_of_le_of_lt hbd (by decide)))]
      have hst := store_array (t := i32) (a := htPtr) (xs := cur) (i := i.toNat) 0#32
        (by decide) hi_lt (sep3_b_front hml)
      rw [show i32.bytes = 4 from rfl, ← bv64_mul4_eq i] at hst
      refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        head_wp_store rfl rfl hst fun m' hm' => head_wp_add rfl rfl <|
        head_wp_jump rfl rfl <| ih (i + 1#64, cur.set i.toNat 0#32) m'
          (by dsimp only; rw [hi1]; exact Nat.sub_lt_sub_left hi_lt_s (Nat.lt_succ_self _))
          ⟨by dsimp only; rw [hi1]; exact hi_lt_s, by simpa using hcur_len, fun k hk => ?_⟩
          (sep3_b_back hm')
      dsimp only at hk ⊢; rw [hi1] at hk
      by_cases hki : k = i.toNat
      · subst hki; simp [List.getD_eq_getElem?_getD, hi_lt]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hki)]
        exact hzero k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hki)
    · have hi_eq : i.toNat = htSlots.length :=
        Nat.le_antisymm hi_le (Nat.le_of_not_lt (hns ▸ hi_ge))
      have hrep := list_eq_replicate_of_getD hcur_len (by simpa [hi_eq] using hzero)
      rw [hrep, hlen] at hml; exact head_wp_ret rfl (hQ ml hml)

/-! ### `bv_mk_and` -/

private theorem packAigGate_zext_shl32 (l r : BitVec 32) :
    l.setWidth 64 ||| (r.setWidth 64 <<< 32) =
      packAigGate (UInt32.ofBitVec l) (UInt32.ofBitVec r) := rfl
private theorem evalLit_two_mul_node (g : Aig) (ρ : Nat → Bool) {idx : BitVec 32}
    (hidx : idx.toNat < 2 ^ 31) :
    g.evalLit ρ (UInt32.ofBitVec (idx <<< 1)) = g.evalNode ρ idx.toNat := by
  unfold Aig.evalLit
  have hand : (UInt32.ofBitVec (idx <<< 1) &&& 1) = 0 := by
    apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    change ((idx <<< 1) &&& 1#32).toNat = 0
    rw [bv32_and1_toNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mod_mod_of_dvd _ (by decide), Nat.mul_mod_left]
  rw [show ((UInt32.ofBitVec (idx <<< 1)) >>> 1).toNat = idx.toNat from bv32_shl1_shr1_toNat hidx,
    hand]; simp
private theorem evalLit_hit_gate {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {idx l r : BitVec 32}
    {i : Nat} (hi : i < g.nodes.size) (hidx : idx.toNat = g.A + 1 + i) (hbd : idx.toNat < 2 ^ 31)
    (hl : g.nodes[i].1 = UInt32.ofBitVec l) (hr : g.nodes[i].2 = UInt32.ofBitVec r) :
    g.evalLit ρ (UInt32.ofBitVec (idx <<< 1)) =
      (g.evalLit ρ (UInt32.ofBitVec l) && g.evalLit ρ (UInt32.ofBitVec r)) := by
  rw [evalLit_two_mul_node g ρ hbd, hidx, Aig.evalNode_gate hwf ρ hi, hl, hr]
private theorem aigInv_pushNode {hdr : BVHdrState} {g : Aig} {aigWords : List (BitVec 64)}
    {htSlots : List (BitVec 32)} (hinv : AigInv hdr g aigWords htSlots)
    {l r : BitVec 32} (wslot : BitVec 32)
    (hl : (l >>> 1).toNat < hdr.aig_len.toNat) (hr : (r >>> 1).toNat < hdr.aig_len.toNat)
    (hcap : hdr.aig_len.toNat < hdr.aig_cap.toNat) (hmax : g.nodes.size < bvMaxGates) :
    let len := hdr.aig_len; let key := packAigGate (UInt32.ofBitVec l) (UInt32.ofBitVec r)
    let res := g.pushNode (UInt32.ofBitVec l) (UInt32.ofBitVec r)
    AigInv { hdr with aig_len := len + 1#32 } res.1 (aigWords.set len.toNat key)
      (htSlots.set wslot.toNat len) := by
  intro len key res
  have hlen_eq : len.toNat = g.A + 1 + g.nodes.size := hinv.aig_len_eq
  have hlen_lt_cap : len.toNat < aigWords.length := hinv.aig_cap_eq ▸ hcap
  have hlen_plus1_le : len.toNat + 1 ≤ aigWords.length := hlen_lt_cap
  have hlen1 : (len + 1#32).toNat = len.toNat + 1 :=
    bv32_add1_toNat (Nat.lt_of_le_of_lt hlen_plus1_le (Nat.lt_trans hinv.aig_cap_lt (by decide)))
  have hsz_le : res.1.A + 1 + res.1.nodes.size ≤ (aigWords.set len.toNat key).length := by
    dsimp only [res, Aig.pushNode]
    rw [Array.size_push, List.length_set, ← Nat.add_assoc, ← hlen_eq]; exact hlen_plus1_le
  refine ⟨Aig.pushNode_wf hinv.wf (hlen_eq ▸ hl) (hlen_eq ▸ hr), hinv.num_atoms_eq,
    by dsimp only [res, Aig.pushNode]; rw [Array.size_push, hlen1, hlen_eq, Nat.add_assoc], hsz_le,
    by simpa [List.length_set] using hinv.aig_cap_eq,
    by simpa [List.length_set] using hinv.aig_cap_lt,
    by dsimp only [res, Aig.pushNode]; rw [Array.size_push]; exact hmax,
    ⟨hsz_le, fun i hi => ?_⟩, by simpa [List.length_set] using hinv.ht_len,
    by simpa [List.length_set] using hinv.ht_mask_lt,
    by simpa [List.length_set] using hinv.ht_pos, by simpa [List.length_set] using hinv.ht_bound⟩
  simp only [res, Aig.pushNode, Array.size_push] at hi
  simp only [res, Aig.pushNode, Array.getElem_push]
  by_cases hlt : i < g.nodes.size
  · have hne : len.toNat ≠ g.A + 1 + i := by
      rw [hlen_eq]; exact Nat.ne_of_gt (Nat.add_lt_add_left hlt _)
    simp only [hlt, ↓reduceDIte]; rw [List.getElem_set_ne hne]; exact hinv.words_match.gate_eq i hlt
  · have heq : i = g.nodes.size := Nat.le_antisymm (Nat.lt_succ_iff.mp hi) (Nat.le_of_not_lt hlt)
    subst heq; simp only [Nat.lt_irrefl, ↓reduceDIte, ← hlen_eq]
    rw [List.getElem_set_self (by simpa [List.length_set] using hlen_lt_cap)]
private theorem bv_mk_and_const_post {Q : Post [i32]} {h : Val i64} {lhs rhs ret : BitVec 32}
    {hdr : BVHdrState} {g : Aig} {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : AigInv hdr g aigWords htSlots) (hoom0 : hdr.oom = 0#32)
    (hret : (ret >>> 1).toNat < hdr.aig_len.toNat)
    (hev : ∀ ρ, g.evalLit ρ (UInt32.ofBitVec ret) =
      (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs)))
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆ R) m)
    (hQ : mkAndPost Q h lhs rhs hdr g R) : Q (ret, ()) m :=
  hQ ret hdr g aigWords htSlots m (Modifies.refl _ hdr) (Aig.extends_rfl g) (Nat.le_succ _)
    hinv (fun h => absurd hoom0 h) (fun _ _ _ => hoom0) (fun _ => ⟨hret, hev⟩) hm
private theorem bv_mk_and_push_post {Q : Post [i32]} {h : Val i64} {lhs rhs l r wslot : BitVec 32}
    {hdr : BVHdrState} {g : Aig} {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hinv : AigInv hdr g aigWords htSlots)
    (hl_lt : (l >>> 1).toNat < hdr.aig_len.toNat) (hr_lt : (r >>> 1).toNat < hdr.aig_len.toNat)
    (heval_lr : ∀ ρ : Nat → Bool,
      (g.evalLit ρ (UInt32.ofBitVec l) && g.evalLit ρ (UInt32.ofBitVec r)) =
        (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs)))
    (hoom0 : hdr.oom = 0#32) (hcap_ok : hdr.aig_len.toNat < hdr.aig_cap.toNat)
    (hlen_dim : hdr.aig_len.toNat < bvDimacsBound) (hng_max : g.nodes.size < bvMaxGates)
    (hm : (bvHdrMem h { hdr with aig_len := hdr.aig_len + 1#32 } ⋆
      array64 hdr.aig_ptr (aigWords.set hdr.aig_len.toNat
        (packAigGate (UInt32.ofBitVec l) (UInt32.ofBitVec r))) ⋆
      array (t := i32) hdr.ht_ptr (htSlots.set wslot.toNat hdr.aig_len) ⋆ R) m)
    (hQ : mkAndPost Q h lhs rhs hdr g R) : Q (hdr.aig_len <<< 1, ()) m := by
  have hlen_lt_31 : hdr.aig_len.toNat < 2 ^ 31 := Nat.lt_trans hlen_dim (by decide)
  let res := g.pushNode (UInt32.ofBitVec l) (UInt32.ofBitVec r)
  refine hQ (hdr.aig_len <<< 1) { hdr with aig_len := hdr.aig_len + 1#32 } res.1
    (aigWords.set hdr.aig_len.toNat (packAigGate (UInt32.ofBitVec l) (UInt32.ofBitVec r)))
    (htSlots.set wslot.toNat hdr.aig_len) m (Modifies.set_aig_len _ hdr _)
    (Aig.pushNode_extends g (UInt32.ofBitVec l) (UInt32.ofBitVec r))
    (by simp [res, Aig.pushNode]) (aigInv_pushNode hinv wslot hl_lt hr_lt hcap_ok hng_max)
    (fun h => absurd hoom0 h) (fun _ _ _ => hoom0) (fun _ => ⟨?_, fun ρ => ?_⟩) hm
  · rw [bv32_shl1_shr1_toNat hlen_lt_31]; dsimp only
    rw [bv32_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ hlen_dim) (by decide))]
    exact Nat.lt_succ_self _
  · have hres_eq : UInt32.ofBitVec (hdr.aig_len <<< 1) = res.2 := by
      rw [u32_ofBv_shl1, hinv.aig_len_eq]; rfl
    have hbound : 2 * (g.A + 1 + g.nodes.size) < 4294967296 := by
      rw [← hinv.aig_len_eq]; exact Nat.mul_lt_mul_of_pos_left hlen_lt_31 (by decide)
    rw [hres_eq, Aig.pushNode_evalLit hinv.wf ρ (hinv.aig_len_eq ▸ hl_lt)
      (hinv.aig_len_eq ▸ hr_lt) hbound, heval_lr]
private theorem bv_mk_and_oom_post {Q : Post [i32]} {h : Val i64} {lhs rhs : BitVec 32}
    {hdr : BVHdrState} {g : Aig} {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hinv : AigInv hdr g aigWords htSlots) (hoom0 : hdr.oom = 0#32)
    (hfail : ¬(hdr.aig_len.toNat < hdr.aig_cap.toNat ∧ g.nodes.size < bvMaxGates))
    (hm : (bvHdrMem h { hdr with oom := 1#32 } ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆ R) m)
    (hQ : mkAndPost Q h lhs rhs hdr g R) : Q (0#32, ()) m :=
  hQ 0#32 { hdr with oom := 1#32 } g aigWords htSlots m (Modifies.set_oom _ hdr 1#32)
    (Aig.extends_rfl g) (Nat.le_succ _) { hinv with } (fun h => absurd hoom0 h)
    (fun _ hcap_ok hmax_ok => False.elim (hfail ⟨hinv.aig_len_eq ▸ hcap_ok, hmax_ok⟩))
    (fun h => by cases h) hm
private theorem bv_mk_and_hit_post {Q : Post [i32]} {h : Val i64} {lhs rhs l r idx : BitVec 32}
    {hdr : BVHdrState} {g : Aig} {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hinv : AigInv hdr g aigWords htSlots)
    (heval_lr : ∀ ρ : Nat → Bool,
      (g.evalLit ρ (UInt32.ofBitVec l) && g.evalLit ρ (UInt32.ofBitVec r)) =
        (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs)))
    (hoom0 : hdr.oom = 0#32)
    (hidx_gt : hdr.num_atoms.toNat < idx.toNat) (hidx_lt : idx.toNat < hdr.aig_len.toNat)
    (hidx_lt_aw : idx.toNat < aigWords.length)
    (hkey_eq : aigWords[idx.toNat]'hidx_lt_aw =
      packAigGate (UInt32.ofBitVec l) (UInt32.ofBitVec r))
    (hm : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigWords ⋆
      array (t := i32) hdr.ht_ptr htSlots ⋆ R) m)
    (hQ : mkAndPost Q h lhs rhs hdr g R) : Q (idx <<< 1, ()) m := by
  have hge : g.A + 1 ≤ idx.toNat := hinv.num_atoms_eq ▸ hidx_gt
  have hi_lt : idx.toNat - (g.A + 1) < g.nodes.size :=
    Nat.sub_lt_left_of_lt_add hge (hinv.aig_len_eq ▸ hidx_lt)
  have hidx_eq : idx.toNat = g.A + 1 + (idx.toNat - (g.A + 1)) := (Nat.add_sub_of_le hge).symm
  have hgate := hinv.words_match.gate_eq _ hi_lt
  simp only [← hidx_eq] at hgate; rw [hgate] at hkey_eq
  have ⟨hl_eq, hr_eq⟩ := packAigGate_inj hkey_eq
  have hidx_31 : idx.toNat < 2 ^ 31 :=
    Nat.lt_trans hidx_lt_aw (Nat.lt_trans hinv.aig_cap_lt (by decide))
  refine bv_mk_and_const_post hinv hoom0 ?_ (fun ρ => ?_) hm hQ
  · rw [bv32_shl1_shr1_toNat hidx_31]; exact hidx_lt
  · rw [evalLit_hit_gate hinv.wf ρ hi_lt hidx_eq hidx_31 hl_eq hr_eq, heval_lr]
private theorem bv_mk_and_ngates_toNat {hdr : BVHdrState} {g : Aig}
    {aigWords : List (BitVec 64)} {htSlots : List (BitVec 32)}
    (hinv : AigInv hdr g aigWords htSlots) :
    (hdr.aig_len - (hdr.num_atoms + 1#32)).toNat = g.nodes.size := by
  have h1 := hinv.num_atoms_eq; have h2 := hinv.aig_len_eq
  have hlt : g.A + 1 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ g.nodes.size) (h2 ▸ hdr.aig_len.isLt)
  have ha1 : (hdr.num_atoms + 1#32).toNat = g.A + 1 := by rw [bv32_add1_toNat (h1 ▸ hlt), h1]
  have hle : (hdr.num_atoms + 1#32).toNat ≤ hdr.aig_len.toNat := by
    rw [ha1, h2]; exact Nat.le_add_right _ _
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), h2, ha1, Nat.add_sub_cancel_left]

private theorem bv_mk_and_wp (Γ : Env) (hHash : Γ.Has "bv_hash_pair" bvHashPairSpec) :
    ∀ xs m Q X, bvMkAndSpec xs m Q X → Func.wp Γ bv_mk_and_body xs m Q X := by
  rintro ⟨h, lhs, rhs, ⟨⟩⟩ m Q X ⟨hdr, g, aigWords, htSlots, R, hinv, hbd_in, hm, hQ⟩
  have hm_h := sep4_hdr_front hm
  have hlen_pos : (0#32 >>> 1).toNat < hdr.aig_len.toNat := by
    rw [show (0#32 >>> 1 : BitVec 32).toNat = 0 from rfl, hinv.aig_len_eq]
    exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ g.A) (Nat.le_add_right _ _)
  dsimp only [Func.wp, bv_mk_and_body]
  refine head_wp_add rfl rfl <| head_wp_load rfl (hdr_load_u32 10 (by decide) hm_h) <|
    head_wp_cmp_ne rfl rfl <| wp_jnz_decide (hdr.oom ≠ 0#32) bv32_bne_eq (fun hoom_ne =>
      head_wp_ret rfl <| hQ 0#32 hdr g aigWords htSlots m (Modifies.refl _ hdr)
        (Aig.extends_rfl g) (Nat.le_succ _) hinv (fun _ => hoom_ne)
        (fun h0 => absurd h0 hoom_ne) (fun h0 => absurd h0 hoom_ne) hm) fun hnot_ne => ?_
  have hoom0 : hdr.oom = 0#32 := Classical.not_not.mp hnot_ne
  refine head_wp_cmp_eq rfl rfl <| wp_jnz_decide (lhs = 0#32) bv32_beq_eq
    (fun hl0 => head_wp_ret rfl <| bv_mk_and_const_post (lhs := 0#32) hinv hoom0 hlen_pos
      (fun _ => by simp) hm (hl0 ▸ hQ)) fun _ =>
    head_wp_cmp_eq rfl rfl <| wp_jnz_decide (rhs = 0#32) bv32_beq_eq
    (fun hr0 => head_wp_ret rfl <| bv_mk_and_const_post (rhs := 0#32) hinv hoom0 hlen_pos
      (fun _ => by simp) hm (hr0 ▸ hQ)) fun _ =>
    head_wp_cmp_eq rfl rfl <| wp_jnz_decide (lhs = 1#32) bv32_beq_eq
    (fun hl1 => head_wp_ret rfl <| bv_mk_and_const_post (lhs := 1#32) hinv hoom0 (hbd_in hoom0).2
      (fun _ => by simp) hm (hl1 ▸ hQ)) fun _ =>
    head_wp_cmp_eq rfl rfl <| wp_jnz_decide (rhs = 1#32) bv32_beq_eq
    (fun hr1 => head_wp_ret rfl <| bv_mk_and_const_post (rhs := 1#32) hinv hoom0 (hbd_in hoom0).1
      (fun _ => by simp) hm (hr1 ▸ hQ)) fun _ =>
    head_wp_cmp_eq rfl rfl <| wp_jnz_decide (lhs = rhs) bv32_beq_eq
    (fun hlr => head_wp_ret rfl <| bv_mk_and_const_post (lhs := rhs) hinv hoom0
      (hlr ▸ (hbd_in hoom0).1)
      (fun ρ => by rw [show (Arg.var lhs).val = rhs from hlr]
                   cases g.evalLit ρ (UInt32.ofBitVec rhs) <;> rfl) hm (hlr ▸ hQ)) fun _ =>
    head_wp_xor rfl rfl <| head_wp_cmp_eq rfl rfl <|
    wp_jnz_decide (lhs = rhs ^^^ 1#32) bv32_beq_eq
    (fun hcomp => head_wp_ret rfl <| bv_mk_and_const_post (lhs := rhs ^^^ 1#32) hinv hoom0 hlen_pos
      (fun ρ => by rw [evalLit_ofBv_xor1]; simp) hm (hcomp ▸ hQ)) fun _ => ?_
  have ⟨hl_bd, hr_bd⟩ := hbd_in hoom0
  refine wp_join_state_pure (α := BitVec 32 × BitVec 32) (fun lr => (lr.1, lr.2, ()))
    (fun lr => (lr.1 >>> 1).toNat < hdr.aig_len.toNat ∧ (lr.2 >>> 1).toNat < hdr.aig_len.toNat ∧
      ∀ ρ, (g.evalLit ρ (UInt32.ofBitVec lr.1) && g.evalLit ρ (UInt32.ofBitVec lr.2)) =
        (g.evalLit ρ (UInt32.ofBitVec lhs) && g.evalLit ρ (UInt32.ofBitVec rhs))) ?_ ?_
  · intro _ ⟨l, r⟩ ⟨hl_lt, hr_lt, heval_lr⟩
    dsimp only [Blocks.get]
    have hnot_le_A : ¬ hdr.aig_len.toNat ≤ hdr.num_atoms.toNat := by
      rw [hinv.num_atoms_eq, hinv.aig_len_eq]
      exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self g.A) (Nat.le_add_right _ _))
    refine head_wp_add rfl rfl <| head_wp_load rfl (hdr_load_u32 4 (by decide) hm_h) <|
      head_wp_add rfl rfl <| head_wp_load rfl (hdr_load_u32 5 (by decide) hm_h) <|
      wp_join0 (fun _ => False) (fun _ _ hf => hf.elim) fun _ _ =>
      head_wp_cmp_ule rfl rfl <|
      wp_jnz_false (by rw [bv32_ule_eq]; exact decide_eq_false hnot_le_A) <|
      head_wp_lshr_imm rfl (by decide : (1#32 : BitVec 32).toNat % 32 = 1) <|
      head_wp_cmp_uge rfl rfl <|
      wp_jnz_false (by rw [bv32_ule_eq]; exact decide_eq_false (Nat.not_le_of_gt hl_lt)) <|
      head_wp_lshr_imm rfl (by decide : (1#32 : BitVec 32).toNat % 32 = 1) <|
      head_wp_cmp_uge rfl rfl <|
      wp_jnz_false (by rw [bv32_ule_eq]; exact decide_eq_false (Nat.not_le_of_gt hr_lt)) <|
      head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
      head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl (sext_32_64_mod64 32 (by decide)) <|
      head_wp_or rfl rfl <|
      head_wp_add rfl rfl <| head_wp_load rfl (hdr_load_u64 4 (by decide) hm_h) <|
      head_wp_add rfl rfl <| head_wp_load rfl (hdr_load_u64 3 (by decide) hm_h) <|
      head_wp_add rfl rfl <| head_wp_load rfl (hdr_load_u32 7 (by decide) hm_h) <|
      head_wp_call (vs := (l, r, ())) rfl <| hHash _ _ _ _ fun h0_hash => head_wp_and rfl rfl ?_
    have hmask_h0 : (h0_hash &&& hdr.ht_mask).toNat < htSlots.length := hinv.ht_mask_lt h0_hash
    refine wp_while_break_state
      (β := BitVec 32 × BitVec 32 × BitVec 32) (α := BitVec 32 × BitVec 32)
      (fun b => (b.1, b.2.1, b.2.2, ())) (fun b ml => ml = m ∧ b.2.1.toNat < htSlots.length)
      (fun s => (s.1, s.2, ())) (fun s => 64 - s.2.toNat)
      (fun s ml => ml = m ∧ s.1.toNat < htSlots.length ∧ s.2.toNat ≤ 64) ?_ ?_ ?_
    · intro _ ⟨slot, wslot, probe⟩ m_after ⟨hm_after, hwslot⟩
      dsimp only [Blocks.get] at hwslot ⊢; subst m_after
      have hcap_lt_dim : hdr.aig_cap.toNat < bvDimacsBound := hinv.aig_cap_eq ▸ hinv.aig_cap_lt
      have hng_eq := bv_mk_and_ngates_toNat hinv
      refine head_wp_add rfl rfl <| head_wp_sub rfl rfl <|
        wp_join0 (fun m_oom => m_oom = m ∧
          ¬(hdr.aig_len.toNat < hdr.aig_cap.toNat ∧ g.nodes.size < bvMaxGates))
          (fun _ m_oom ⟨hm_oom, hfail⟩ => by
            subst hm_oom
            exact head_wp_add rfl rfl <| head_wp_store rfl rfl
              (hdr_store_u32 10 (by decide) 1#32 hm_h { hdr with oom := 1#32 } rfl rfl)
              fun _ hm' => head_wp_ret rfl (bv_mk_and_oom_post hinv hoom0 hfail
                (sep4_hdr_back hm') hQ)) fun Joom hJoom =>
        head_wp_add rfl rfl <| head_wp_load rfl (hdr_load_u32 6 (by decide) hm_h) <|
        head_wp_cmp_uge rfl rfl <|
        wp_jnz_decide (hdr.aig_cap.toNat ≤ hdr.aig_len.toNat) bv32_ule_eq
          (fun hge => head_wp_jump rfl rfl
            (hJoom m ⟨rfl, fun ⟨h1, _⟩ => Nat.not_lt_of_ge hge h1⟩)) fun hnot_ge => ?_
      have hcap_ok : hdr.aig_len.toNat < hdr.aig_cap.toNat := Nat.lt_of_not_ge hnot_ge
      have hlen_dim : hdr.aig_len.toNat < bvDimacsBound := Nat.lt_trans hcap_ok hcap_lt_dim
      have hlen_lt_aw : hdr.aig_len.toNat < aigWords.length := hinv.aig_cap_eq ▸ hcap_ok
      refine head_wp_zext rfl (by decide) <| head_wp_cmp_uge rfl rfl <|
        wp_jnz_false (by change BitVec.ule 268435456 (BitVec.setWidth 64 hdr.aig_len) = false
                         rw [BitVec.ule, zext64_toNat]
                         exact decide_eq_false (Nat.not_le_of_gt hlen_dim)) <|
        head_wp_cmp_uge rfl rfl <|
        wp_jnz_decide (bvMaxGates ≤ (hdr.aig_len - (hdr.num_atoms + 1#32)).toNat) bv32_ule_eq
          (fun hng => head_wp_jump rfl rfl
            (hJoom m ⟨rfl, fun ⟨_, h2⟩ => Nat.not_lt_of_ge (hng_eq ▸ hng) h2⟩)) fun hnot_ng => ?_
      have hng_max : g.nodes.size < bvMaxGates := Nat.lt_of_not_ge (hng_eq ▸ hnot_ng)
      have hst_aig := store_array64 (a := hdr.aig_ptr) (xs := aigWords) (i := hdr.aig_len.toNat)
        (l.setWidth 64 ||| (r.setWidth 64 <<< 32)) hlen_lt_aw (sep4_a_front hm)
      rw [← bv32_zext_mul8_eq hdr.aig_len] at hst_aig
      refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        head_wp_store rfl rfl hst_aig fun _ hm1 => ?_
      have hm1_h := sep4_hdr_front (sep4_a_back hm1)
      refine head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_store rfl rfl
          (hdr_store_u32 5 (by decide) (hdr.aig_len + 1#32) hm1_h
            { hdr with aig_len := hdr.aig_len + 1#32 } rfl rfl) fun _ hm2 => ?_
      have hst_ht := store_array (t := i32) (a := hdr.ht_ptr) (xs := htSlots) (i := wslot.toNat)
        hdr.aig_len (by decide) hwslot (sep4_b_front (sep4_hdr_back hm2))
      rw [show i32.bytes = 4 from rfl, ← bv32_zext_mul4_eq wslot] at hst_ht
      refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        head_wp_store rfl rfl hst_ht fun _ hm3 =>
        head_wp_shl_imm rfl (by decide : (1#32 : BitVec 32).toNat % 32 = 1) <|
        head_wp_ret rfl <| bv_mk_and_push_post (wslot := wslot) hinv hl_lt hr_lt
          heval_lr hoom0 hcap_ok hlen_dim hng_max
          (by rw [packAigGate_zext_shl32] at hm3; exact sep4_b_back hm3) hQ
    · intro B L ⟨slot, probe⟩ ml hB hL ⟨hm_eq, hslot_lt, hprobe_le⟩
      dsimp only [Blocks.get] at hslot_lt hprobe_le ⊢; subst ml
      refine head_wp_cmp_ult rfl rfl <| wp_jnz_decide (probe.toNat < 64) bv32_ult_eq
        (fun hprobe_lt => ?_) (fun _ => head_wp_jump rfl rfl
          (hB (slot, h0_hash &&& hdr.ht_mask, probe) m ⟨rfl, hmask_h0⟩))
      have hld_ht := loadVal_array (t := i32) (a := hdr.ht_ptr) (xs := htSlots) (i := slot.toNat)
        (by decide) hslot_lt (sep4_b_front hm)
      rw [show i32.bytes = 4 from rfl, ← bv32_zext_mul4_eq slot] at hld_ht
      let idx := htSlots[slot.toNat]'hslot_lt
      refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        head_wp_load rfl hld_ht <| head_wp_cmp_eq rfl rfl <|
        wp_jnz_decide (idx = 0#32) bv32_beq_eq
          (fun _ => head_wp_jump rfl rfl (hB (slot, slot, probe) m ⟨rfl, hslot_lt⟩)) fun _ =>
        wp_join0 (fun ml' => ml' = m)
          (fun _ ml' hml' => by
            subst ml'; dsimp only [Blocks.get]
            have hp1 : (probe + 1#32).toNat = probe.toNat + 1 :=
              bv32_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ hprobe_lt) (by decide))
            exact head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_and rfl rfl <|
              head_wp_jump rfl rfl <| hL ((slot + (probe + 1#32)) &&& hdr.ht_mask, probe + 1#32) m
                (by dsimp only; rw [hp1]; exact Nat.sub_lt_sub_left hprobe_lt (Nat.lt_succ_self _))
                ⟨rfl, hinv.ht_mask_lt _, by dsimp only; rw [hp1]; exact hprobe_lt⟩)
          fun _ hJmiss =>
        head_wp_cmp_ugt rfl rfl <|
        wp_jnz_decide (hdr.num_atoms.toNat < idx.toNat) bv32_ult_eq (fun hidx_gt =>
          head_wp_cmp_ult rfl rfl <|
          wp_jnz_decide (idx.toNat < hdr.aig_len.toNat) bv32_ult_eq (fun hidx_lt => by
            have hidx_lt_aw : idx.toNat < aigWords.length :=
              Nat.lt_of_lt_of_le hidx_lt (hinv.aig_len_eq ▸ hinv.aig_len_le_cap)
            have hld_aig := loadVal_array64 (a := hdr.aig_ptr) (xs := aigWords) (i := idx.toNat)
              hidx_lt_aw (sep4_a_front hm)
            rw [← bv32_zext_mul8_eq idx] at hld_aig
            exact head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
              head_wp_load rfl hld_aig <| head_wp_cmp_eq rfl rfl <|
              wp_jnz_decide (aigWords[idx.toNat]'hidx_lt_aw =
                  l.setWidth 64 ||| (r.setWidth 64 <<< 32))
                (by by_cases h : aigWords[idx.toNat]'hidx_lt_aw =
                      l.setWidth 64 ||| (r.setWidth 64 <<< 32) <;> simp [h])
                (fun hkey_raw =>
                  head_wp_shl_imm rfl (by decide : (1#32 : BitVec 32).toNat % 32 = 1) <|
                  head_wp_ret rfl <| bv_mk_and_hit_post hinv heval_lr hoom0 hidx_gt hidx_lt
                    hidx_lt_aw (hkey_raw.trans (packAigGate_zext_shl32 l r)) hm hQ)
                (fun _ => head_wp_jump rfl rfl (hJmiss m rfl)))
            (fun _ => head_wp_jump rfl rfl (hJmiss m rfl)))
          (fun _ => head_wp_jump rfl rfl (hJmiss m rfl))
    · intro _ _ _ hL
      exact head_wp_jump rfl rfl <| hL (h0_hash &&& hdr.ht_mask, 0#32) m
        ⟨rfl, hmask_h0, Nat.zero_le 64⟩
  · intro _ hJ
    refine head_wp_cmp_ugt rfl rfl <| wp_jnz_decide (rhs.toNat < lhs.toNat) bv32_ult_eq
      (fun _ => head_wp_jump rfl rfl (hJ (rhs, lhs) ⟨hr_bd, hl_bd, fun _ => Bool.and_comm _ _⟩))
      (fun _ => head_wp_jump rfl rfl (hJ (lhs, rhs) ⟨hl_bd, hr_bd, fun _ => rfl⟩))

/-! ### `bv_aig_not`, `bv_aig_or`, `bv_aig_xor`, `bv_aig_beq`, `bv_aig_ite` -/

private theorem bv_aig_not_wp (Γ : Env) :
    ∀ xs m Q X, bvAigNotSpec xs m Q X → Func.wp Γ bv_aig_not_body xs m Q X := by
  rintro ⟨l, ⟨⟩⟩ m Q X hQ; dsimp only [Func.wp, bv_aig_not_body]
  exact head_wp_xor rfl rfl <| head_wp_ret rfl hQ

private theorem bv_aig_or_wp (Γ : Env) (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec) :
    ∀ xs m Q X, bvAigOrSpec xs m Q X → Func.wp Γ bv_aig_or_body xs m Q X := by
  rintro ⟨h, a, b, ⟨⟩⟩ m Q X ⟨hdr, g, aw, ht, R, hinv, hbd, hm, hQ⟩
  dsimp only [Func.wp, bv_aig_or_body]
  refine head_wp_xor rfl rfl <| head_wp_xor rfl rfl <|
    bv_mk_and_step hMkAnd (a ^^^ 1#32) (b ^^^ 1#32) hinv (fun h0 => by
      have ⟨ha, hb⟩ := hbd h0
      rw [bv32_xor1_shr1_toNat, bv32_xor1_shr1_toNat]; exact ⟨ha, hb⟩) hm
    fun ret hdr' g' aw' ht' m' hfr hext hsz hinv' hoom1 hoom0 heval hm' =>
    head_wp_xor rfl rfl <| head_wp_ret rfl <|
      hQ (ret ^^^ 1#32) hdr' g' aw' ht' m' hfr hext hsz hinv' hoom1 hoom0 (fun h0' => ?_) hm'
  have ⟨hret, hev⟩ := heval h0'; rw [bv32_xor1_shr1_toNat]
  refine ⟨hret, fun ρ => ?_⟩
  rw [evalLit_ofBv_xor1, hev ρ, evalLit_ofBv_xor1, evalLit_ofBv_xor1]
  cases g.evalLit ρ (UInt32.ofBitVec a) <;> cases g.evalLit ρ (UInt32.ofBitVec b) <;> rfl

private theorem bv_aig_xor_wp (Γ : Env) (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec) :
    ∀ xs m Q X, bvAigXorSpec xs m Q X → Func.wp Γ bv_aig_xor_body xs m Q X := by
  rintro ⟨h, a, b, ⟨⟩⟩ m Q X ⟨hdr, g, aw, ht, R, hinv, hbd, hm, hQ⟩
  dsimp only [Func.wp, bv_aig_xor_body]
  refine bv_mk_and_step hMkAnd a b hinv hbd hm
    fun r1 hdr1 g1 aw1 ht1 m1 hfr1 hext1 hsz1 hinv1 hoom1_1 hoom0_1 heval1 hm1 =>
    head_wp_xor rfl rfl <| head_wp_xor rfl rfl <| head_wp_xor rfl rfl <|
    bv_mk_and_step hMkAnd (a ^^^ 1#32) (b ^^^ 1#32) hinv1 (fun h1 => by
      have ⟨ha, hb⟩ := hbd (oom_zero_of_imp hoom1_1 h1)
      have hle := aig_len_le_of_ext hinv hinv1 hext1
      rw [bv32_xor1_shr1_toNat, bv32_xor1_shr1_toNat]
      exact ⟨Nat.lt_of_lt_of_le ha hle, Nat.lt_of_lt_of_le hb hle⟩) hm1
    fun r2 hdr2 g2 aw2 ht2 m2 hfr2 hext2 hsz2 hinv2 hoom1_2 hoom0_2 heval2 hm2 =>
    head_wp_xor rfl rfl <|
    bv_mk_and_step hMkAnd (r1 ^^^ 1#32) (r2 ^^^ 1#32) hinv2 (fun h2 => by
      have h1 := oom_zero_of_imp hoom1_2 h2
      have hle := aig_len_le_of_ext hinv1 hinv2 hext2
      rw [bv32_xor1_shr1_toNat, bv32_xor1_shr1_toNat]
      exact ⟨Nat.lt_of_lt_of_le (heval1 h1).1 hle, (heval2 h2).1⟩) hm2
    fun r3 hdr3 g3 aw3 ht3 m3 hfr3 hext3 hsz3 hinv3 hoom1_3 hoom0_3 heval3 hm3 =>
    head_wp_ret rfl <| hQ r3 hdr3 g3 aw3 ht3 m3 ((hfr1.trans hfr2).trans hfr3)
      (Aig.extends_trans (Aig.extends_trans hext1 hext2) hext3)
      (aig3_size_le hsz1 hsz2 hsz3) hinv3 (fun hne => hoom1_3 (hoom1_2 (hoom1_1 hne)))
      (aig3_oom0 hfr1 hfr2 hext1 hext2 hsz1 hsz2 hoom0_1 hoom0_2 hoom0_3) (fun h3 => ?_) hm3
  have h2 := oom_zero_of_imp hoom1_3 h3; have h1 := oom_zero_of_imp hoom1_2 h2
  have ⟨ha, hb⟩ := hbd (oom_zero_of_imp hoom1_1 h1)
  refine ⟨(heval3 h3).1, fun ρ => ?_⟩
  rw [(heval3 h3).2 ρ, evalLit_ofBv_xor1, evalLit_ofBv_xor1,
    Aig.evalLit_extend_node hext2 (hinv1.aig_len_eq ▸ (heval1 h1).1), (heval1 h1).2 ρ,
    (heval2 h2).2 ρ, evalLit_ofBv_xor1, evalLit_ofBv_xor1,
    Aig.evalLit_extend_node hext1 (hinv.aig_len_eq ▸ ha),
    Aig.evalLit_extend_node hext1 (hinv.aig_len_eq ▸ hb)]
  cases g.evalLit ρ (UInt32.ofBitVec a) <;> cases g.evalLit ρ (UInt32.ofBitVec b) <;> rfl

private theorem bv_aig_beq_wp (Γ : Env) (hXor : Γ.Has "bv_aig_xor" bvAigXorSpec) :
    ∀ xs m Q X, bvAigBeqSpec xs m Q X → Func.wp Γ bv_aig_beq_body xs m Q X := by
  rintro ⟨h, a, b, ⟨⟩⟩ m Q X ⟨hdr, g, aw, ht, R, hinv, hbd, hm, hQ⟩
  dsimp only [Func.wp, bv_aig_beq_body]
  refine head_wp_call (vs := (h, a, b, ())) rfl <| hXor _ _ _ _
    ⟨hdr, g, aw, ht, R, hinv, hbd, hm,
      fun ret hdr' g' aw' ht' m' hfr hext hsz hinv' hoom1 hoom0 heval hm' =>
        head_wp_xor rfl rfl <| head_wp_ret rfl <|
          hQ (ret ^^^ 1#32) hdr' g' aw' ht' m' hfr hext hsz hinv' hoom1 hoom0 (fun h0' => ?_) hm'⟩
  have ⟨hret, hev⟩ := heval h0'; rw [bv32_xor1_shr1_toNat]
  refine ⟨hret, fun ρ => ?_⟩
  rw [evalLit_ofBv_xor1, hev ρ]
  cases g.evalLit ρ (UInt32.ofBitVec a) <;> cases g.evalLit ρ (UInt32.ofBitVec b) <;> rfl

private theorem bv_aig_ite_wp (Γ : Env) (hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec) :
    ∀ xs m Q X, bvAigIteSpec xs m Q X → Func.wp Γ bv_aig_ite_body xs m Q X := by
  rintro ⟨h, c, t, f, ⟨⟩⟩ m Q X ⟨hdr, g, aw, ht, R, hinv, hbd, hm, hQ⟩
  have hret0 : ∀ r : BitVec 32, (hdr.oom = 0#32 → (r >>> 1).toNat < hdr.aig_len.toNat ∧ ∀ ρ,
      g.evalLit ρ (UInt32.ofBitVec r) = cond (g.evalLit ρ (UInt32.ofBitVec c))
        (g.evalLit ρ (UInt32.ofBitVec t)) (g.evalLit ρ (UInt32.ofBitVec f))) → Q (r, ()) m :=
    fun r hr => hQ r hdr g aw ht m (Modifies.refl _ hdr) (Aig.extends_rfl g) (Nat.le_add_right _ _)
      hinv id (fun h0 _ _ => h0) hr hm
  dsimp only [Func.wp, bv_aig_ite_body]
  refine head_wp_cmp_eq rfl rfl <| wp_jnz_decide (c = 1#32) bv32_beq_eq
    (fun hc1 => head_wp_ret rfl <| hret0 t fun h0 => ⟨(hbd h0).2.1, fun _ => by simp [hc1]⟩)
    fun _ => head_wp_cmp_eq rfl rfl <| wp_jnz_decide (c = 0#32) bv32_beq_eq
    (fun hc0 => head_wp_ret rfl <| hret0 f fun h0 => ⟨(hbd h0).2.2, fun _ => by simp [hc0]⟩)
    fun _ => head_wp_cmp_eq rfl rfl <| wp_jnz_decide (t = f) bv32_beq_eq
    (fun htf => head_wp_ret rfl <| hret0 t fun h0 => ⟨(hbd h0).2.1, fun ρ => by
      subst htf; cases g.evalLit ρ (UInt32.ofBitVec c) <;> rfl⟩) fun _ =>
    bv_mk_and_step hMkAnd c t hinv (fun h0 => ⟨(hbd h0).1, (hbd h0).2.1⟩) hm
    fun r1 hdr1 g1 aw1 ht1 m1 hfr1 hext1 hsz1 hinv1 hoom1_1 hoom0_1 heval1 hm1 =>
    head_wp_xor rfl rfl <| head_wp_xor rfl rfl <|
    bv_mk_and_step hMkAnd (c ^^^ 1#32) f hinv1 (fun h1 => by
      have ⟨hc_bd, _, hf_bd⟩ := hbd (oom_zero_of_imp hoom1_1 h1)
      have hle := aig_len_le_of_ext hinv hinv1 hext1
      rw [bv32_xor1_shr1_toNat]; exact ⟨Nat.lt_of_lt_of_le hc_bd hle, Nat.lt_of_lt_of_le hf_bd hle⟩)
      hm1
    fun r2 hdr2 g2 aw2 ht2 m2 hfr2 hext2 hsz2 hinv2 hoom1_2 hoom0_2 heval2 hm2 =>
    head_wp_xor rfl rfl <|
    bv_mk_and_step hMkAnd (r1 ^^^ 1#32) (r2 ^^^ 1#32) hinv2 (fun h2 => by
      have h1 := oom_zero_of_imp hoom1_2 h2; have hle := aig_len_le_of_ext hinv1 hinv2 hext2
      rw [bv32_xor1_shr1_toNat, bv32_xor1_shr1_toNat]
      exact ⟨Nat.lt_of_lt_of_le (heval1 h1).1 hle, (heval2 h2).1⟩) hm2
    fun r3 hdr3 g3 aw3 ht3 m3 hfr3 hext3 hsz3 hinv3 hoom1_3 hoom0_3 heval3 hm3 =>
    head_wp_xor rfl rfl <| head_wp_ret rfl <|
      hQ (r3 ^^^ 1#32) hdr3 g3 aw3 ht3 m3 ((hfr1.trans hfr2).trans hfr3)
      (Aig.extends_trans (Aig.extends_trans hext1 hext2) hext3)
      (aig3_size_le hsz1 hsz2 hsz3) hinv3 (fun hne => hoom1_3 (hoom1_2 (hoom1_1 hne)))
      (aig3_oom0 hfr1 hfr2 hext1 hext2 hsz1 hsz2 hoom0_1 hoom0_2 hoom0_3) (fun h3 => ?_) hm3
  have h2 := oom_zero_of_imp hoom1_3 h3; have h1 := oom_zero_of_imp hoom1_2 h2
  have ⟨hc_bd, _, hf_bd⟩ := hbd (oom_zero_of_imp hoom1_1 h1)
  rw [bv32_xor1_shr1_toNat]; refine ⟨(heval3 h3).1, fun ρ => ?_⟩
  rw [evalLit_ofBv_xor1, (heval3 h3).2 ρ, evalLit_ofBv_xor1, evalLit_ofBv_xor1,
    Aig.evalLit_extend_node hext2 (hinv1.aig_len_eq ▸ (heval1 h1).1), (heval1 h1).2 ρ,
    (heval2 h2).2 ρ, evalLit_ofBv_xor1, Aig.evalLit_extend_node hext1 (hinv.aig_len_eq ▸ hc_bd),
    Aig.evalLit_extend_node hext1 (hinv.aig_len_eq ▸ hf_bd)]
  cases g.evalLit ρ (UInt32.ofBitVec c) <;>
    cases g.evalLit ρ (UInt32.ofBitVec t) <;> cases g.evalLit ρ (UInt32.ofBitVec f) <;> rfl

/-! ### `bv_lits_mark`, `bv_lits_release`, `bv_lits_alloc` -/

private theorem bv_lits_mark_wp (Γ : Env) :
    ∀ xs m Q X, bvLitsMarkSpec xs m Q X → Func.wp Γ bv_lits_mark_body xs m Q X := by
  rintro ⟨h, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩; dsimp only [Func.wp, bv_lits_mark_body]
  exact head_wp_add rfl rfl <| head_wp_load rfl (hdr_load_u32 8 (by decide) hm) <|
    head_wp_ret rfl hQ

private theorem bv_lits_release_wp (Γ : Env) :
    ∀ xs m Q X, bvLitsReleaseSpec xs m Q X → Func.wp Γ bv_lits_release_body xs m Q X := by
  rintro ⟨h, mark, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩; dsimp only [Func.wp, bv_lits_release_body]
  refine wp_join0 (fun m' => Q () m') (fun _ _ h => head_wp_ret rfl h) fun J hJ =>
    head_wp_add rfl rfl <| head_wp_load rfl (hdr_load_u32 8 (by decide) hm) <|
    head_wp_cmp_ule rfl rfl <| wp_jnz_decide (mark.toNat ≤ hdr.lits_len.toNat) bv32_ule_eq
      (fun hle => by
        dsimp only at hQ; rw [ite_eq_left_of_eq_true _ _ (eq_true hle)] at hQ
        exact head_wp_add rfl rfl <| head_wp_store rfl rfl
          (hdr_store_u32 8 (by decide) mark hm { hdr with lits_len := mark } rfl rfl)
          fun m' hm' => head_wp_jump rfl rfl (hJ m' (hQ m' hm')))
      (fun hgt => by
        dsimp only at hQ; rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)] at hQ; cases hdr
        exact head_wp_jump rfl rfl (hJ m (hQ m hm)))

private theorem bv_lits_alloc_wp (Γ : Env) :
    ∀ xs m Q X, bvLitsAllocSpec xs m Q X → Func.wp Γ bv_lits_alloc_body xs m Q X := by
  rintro ⟨h, count, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩; dsimp only [Func.wp, bv_lits_alloc_body]
  refine head_wp_add rfl rfl <| head_wp_load rfl (hdr_load_u32 10 (by decide) hm) <|
    head_wp_cmp_ne rfl rfl <| wp_jnz_decide (hdr.oom ≠ 0#32) bv32_bne_eq
      (fun hne => by
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hne h.1)] at hQ
        dsimp only at hQ; rw [ite_eq_left_of_eq_true _ _ (eq_true hne)] at hQ
        cases hdr; exact head_wp_ret rfl (hQ m hm)) fun hnot_ne => ?_
  have hoom0 : hdr.oom = 0#32 := Classical.not_not.mp hnot_ne
  refine head_wp_add rfl rfl <| head_wp_load rfl (hdr_load_u32 8 (by decide) hm) <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_load rfl (hdr_load_u32 9 (by decide) hm) <| head_wp_zext rfl (by decide) <|
    wp_join0 (fun m' => m' = m ∧ ¬(hdr.lits_len.toNat ≤ hdr.lits_cap.toNat ∧
        count.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat))
      (fun _ m' ⟨hm', hfail⟩ => by
        subst hm'
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hfail ⟨h.2.1, h.2.2⟩)] at hQ
        dsimp only at hQ; rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_ne)] at hQ
        exact head_wp_add rfl rfl <| head_wp_store rfl rfl
          (hdr_store_u32 10 (by decide) 1#32 hm { hdr with oom := 1#32 } rfl rfl)
          fun m1 hm1 => head_wp_ret rfl (hQ m1 hm1)) fun _ hJoom =>
    head_wp_cmp_ugt rfl rfl <|
    wp_jnz_decide ((hdr.lits_cap.setWidth 64).toNat < (hdr.lits_len.setWidth 64).toNat) bv64_ult_eq
      (fun hgt => head_wp_jump rfl rfl (hJoom m ⟨rfl, fun ⟨hle, _⟩ => by
        rw [zext64_toNat, zext64_toNat] at hgt; exact Nat.not_lt_of_ge hle hgt⟩)) fun hnot_gt => ?_
  have hle : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat := by
    rw [zext64_toNat, zext64_toNat] at hnot_gt; exact Nat.le_of_not_lt hnot_gt
  have hsub : (hdr.lits_cap.setWidth 64 - hdr.lits_len.setWidth 64).toNat =
      hdr.lits_cap.toNat - hdr.lits_len.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [zext64_toNat, zext64_toNat]; exact hle)),
      zext64_toNat, zext64_toNat]
  refine head_wp_zext rfl (by decide) <| head_wp_sub rfl rfl <| head_wp_cmp_ugt rfl rfl <|
    wp_jnz_decide ((hdr.lits_cap.setWidth 64 - hdr.lits_len.setWidth 64).toNat <
        (count.setWidth 64).toNat) bv64_ult_eq
      (fun hgt2 => head_wp_jump rfl rfl (hJoom m ⟨rfl, fun ⟨_, hle2⟩ => by
        rw [hsub, zext64_toNat] at hgt2; exact Nat.not_lt_of_ge hle2 hgt2⟩)) fun hnot_gt2 => ?_
  have hle2 : count.toNat ≤ hdr.lits_cap.toNat - hdr.lits_len.toNat := by
    rw [hsub, zext64_toNat] at hnot_gt2; exact Nat.le_of_not_lt hnot_gt2
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hoom0, hle, hle2⟩)] at hQ
  refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_store rfl rfl
      (hdr_store_u32 8 (by decide) ((hdr.lits_len.setWidth 64 + count.setWidth 64).setWidth 32)
        hm { hdr with lits_len := (hdr.lits_len.setWidth 64 + count.setWidth 64).setWidth 32 }
        rfl rfl) fun m1 hm1 =>
    head_wp_trunc rfl (by decide) <| head_wp_ret rfl ?_
  dsimp only [Arg.val, vals]; rw [zext64_add_trunc32] at hm1; rw [zext64_trunc32]; exact hQ m1 hm1

/-! ### Segment Certificate -/

/-- Signature list of `Spec.Aig.specs` matches `Src.Aig.fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.Aig.specs.map SpecEntry.sig = Src.Aig.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `Bitblast.Src.Aig` (`11` functions, `deps = []`). -/
public theorem cert :
    SegCert ([] : List SpecEntry) Src.Aig.fns Spec.Aig.specs := fun Γ _ hSat => by
  have hHash := own_has hSat 0 rfl
  have hMkAnd := own_has hSat 2 rfl
  have hXor := own_has hSat 5 rfl
  simp only [Src.Aig.fns, Src.Aig.aig_fns, Spec.Aig.specs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, bv_hash_pair_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_mk_and_wp Γ hHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_not_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_or_wp Γ hMkAnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_xor_wp Γ hMkAnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_beq_wp Γ hXor⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_aig_ite_wp Γ hMkAnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_lits_mark_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_lits_release_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_lits_alloc_wp Γ⟩, trivial⟩

end LeanQbe.T.Examples.Bitblast.Proofs.Aig
