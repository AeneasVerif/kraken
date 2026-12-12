/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Program
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsDecode
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsStepCall
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Single-Step Interpreter WP Proof (`CoreVM.ProofsStep`)

Architecture-free (`0` ISA imports, `framecalc.check true`, `<= std3`):
1. Direct `wp` stepping helpers for 3-region `(progBs, arenaBs, vmWords)` memory state.
2. Pure `VmStateOk`, `evalBinOp`, `memOpWidth`, `inBounds`, and `opKind` bridge lemmas.
3. FrameCalc / `c0_hfast` WP proof `lqb0_step_wp` covering all 30 `LQB0` opcodes (`0..29`),
   out-of-range opcodes (`>= 30`), and out-of-range `pc >= code_len`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.CoreVM

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open scoped LeanQbe.T.FC

public section

/-! ## 1. Direct `wp` Stepping Rules for 3-Region Step State -/

theorem hm_sep3_rw {A B R : Mem 64 → Prop} {p : BitVec 64} {xs ys : List (BitVec 64)} {m : Mem 64}
    (h : xs = ys) (hm : (A ⋆ B ⋆ array64 p xs ⋆ R) m) : (A ⋆ B ⋆ array64 p ys ⋆ R) m := h ▸ hm

theorem wp_load_vm_sep3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {A B : Mem 64 → Prop} {base : BitVec 64} {xs : List (BitVec 64)} {a : Arg Val i64}
    {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont rs} (i : Nat)
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (A ⋆ B ⋆ array64 base xs ⋆ R) m)
    (hk : ∀ v : BitVec 64, v = xs[i]?.getD 0#64 → wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m := by
  have hm' : (array64 base xs ⋆ (A ⋆ B ⋆ R)) m := by framecalc using hm
  exact wp_load_vm i heq hi hm' hk

theorem wp_store_vm_sep3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {A B : Mem 64 → Prop} {base : BitVec 64} {xs : List (BitVec 64)} {v a : Arg Val i64}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs} (i : Nat)
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (A ⋆ B ⋆ array64 base xs ⋆ R) m)
    (hk : ∀ m', (A ⋆ B ⋆ array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m := by
  have hm' : (array64 base xs ⋆ (A ⋆ B ⋆ R)) m := by framecalc using hm
  refine wp_store_array64 heq hi hm' fun m' hm'' => hk m' ?_
  framecalc using hm''

theorem wp_call_eval_binop {Γ : Env} (hBin : Γ.Has "lqb0_eval_binop" lqb0EvalBinopSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aOp aA aB : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (op a b : Nat) (hop : aOp.val.toNat = op) (ha : aA.val.toNat = a) (hb : aB.val.toNat = b)
    (hk : ∀ v : BitVec 64, v = BitVec.ofNat 64 (evalBinOp op a b) → wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call "lqb0_eval_binop" (as := [i64, i64, i64]) (bs := [i64])
      (aOp, aA, aB, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hBin (aOp.val, aA.val, aB.val, ()) m _ X ?_
  change wp Γ Q X (k (BitVec.ofNat 64 (evalBinOp aOp.val.toNat aA.val.toNat aB.val.toNat), ())) m
  rw [hop, ha, hb]; exact hk _ rfl

theorem wp_call_mem_width {Γ : Env} (hMw : Γ.Has "lqb0_mem_width" lqb0MemWidthSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aOp : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (op : Nat) (hop : aOp.val.toNat = op)
    (hk : ∀ v : BitVec 64, v = BitVec.ofNat 64 (memOpWidth op) → wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call "lqb0_mem_width" (as := [i64]) (bs := [i64]) (aOp, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hMw (aOp.val, ()) m _ X ?_
  change wp Γ Q X (k (BitVec.ofNat 64 (memOpWidth aOp.val.toNat), ())) m
  rw [hop]; exact hk _ rfl

theorem wp_call_load_le_gen {Γ : Env} (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (bs : List UInt8) (R : Mem 64 → Prop) (bufPtr : BitVec 64) (off w : Nat)
    (hbuf : a1.val = bufPtr) (hoff : a2.val.toNat = off) (hw : a3.val.toNat = w)
    (hfit : bs.length ≤ 2 ^ 64) (hwLe8 : w ≤ 8) (hbd : off + w ≤ bs.length)
    (hm : (Eq (bs.At bufPtr) ⋆ R) m)
    (hk : ∀ v : BitVec 64, v = BitVec.ofNat 64 (loadLE (bytesToNats bs) off w) →
      wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call "lqb0_load_le" (as := [i64, i64, i64]) (bs := [i64]) (a1, a2, a3, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hLoad (a1.val, a2.val, a3.val, ()) m _ X ⟨bs, R, hfit, ?_, ?_, ?_, ?_⟩
  · change a3.val.toNat ≤ 8; rw [hw]; exact hwLe8
  · change a2.val.toNat + a3.val.toNat ≤ bs.length; rw [hoff, hw]; exact hbd
  · change (Eq (bs.At a1.val) ⋆ R) m; rw [hbuf]; exact hm
  · change wp Γ Q X
      (k (BitVec.ofNat 64 (loadLE (bytesToNats bs) a2.val.toNat a3.val.toNat), ())) m
    rw [hoff, hw]; exact hk _ rfl

theorem wp_call_store_le_arena {Γ : Env} (hStore : Γ.Has "lqb0_store_le" lqb0StoreLeSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    (progBs arenaBs : List UInt8) (vmWords : List (BitVec 64)) (R : Mem 64 → Prop)
    (modPtr arenaPtr vmPtr : BitVec 64) (addr val w : Nat)
    (hbuf : a1.val = arenaPtr) (haddr : a2.val.toNat = addr)
    (hval : a3.val.toNat = val) (hw : a4.val.toNat = w)
    (hfit : arenaBs.length ≤ 2 ^ 64) (hwLe8 : w ≤ 8) (hbd : addr + w ≤ arenaBs.length)
    (hm : (Eq (progBs.At modPtr) ⋆ Eq (arenaBs.At arenaPtr) ⋆ array64 vmPtr vmWords ⋆ R) m)
    (hk : ∀ (arenaBs' : List UInt8) (m' : Mem 64),
      arenaBs'.length = arenaBs.length →
      bytesToNats arenaBs' = storeLE (bytesToNats arenaBs) addr val w →
      (Eq (progBs.At modPtr) ⋆ Eq (arenaBs'.At arenaPtr) ⋆ array64 vmPtr vmWords ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "lqb0_store_le" (as := [i64, i64, i64, i64]) (bs := [])
      (a1, a2, a3, a4, ()) k) m := by
  have hm' : (Eq (arenaBs.At arenaPtr) ⋆
      (Eq (progBs.At modPtr) ⋆ array64 vmPtr vmWords ⋆ R)) m := by framecalc using hm
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hStore (a1.val, a2.val, a3.val, a4.val, ()) m _ X
    ⟨arenaBs, Eq (progBs.At modPtr) ⋆ array64 vmPtr vmWords ⋆ R, hfit, ?_, ?_, ?_, ?_⟩
  · change a4.val.toNat ≤ 8; rw [hw]; exact hwLe8
  · change a2.val.toNat + a4.val.toNat ≤ arenaBs.length; rw [haddr, hw]; exact hbd
  · change (Eq (arenaBs.At a1.val) ⋆ _) m; rw [hbuf]; exact hm'
  · intro arenaBs' m' hlen hstEq hm1
    rw [haddr, hval, hw] at hstEq
    change (Eq (arenaBs'.At a1.val) ⋆ _) m' at hm1
    rw [hbuf] at hm1
    exact hk arenaBs' m' hlen hstEq (by framecalc using hm1)

/-! ## 2. Pure Bridge Lemmas (`evalBinOp`, `memOpWidth`, `inBounds`, `opKind`, `VmStateOk`) -/

theorem nat_ble_false_of_le {a b : Nat} (h : b ≤ a) : Nat.ble (a + 1) b = false := by
  cases hc : Nat.ble (a + 1) b with
  | false => rfl
  | true => have := Nat.ble_eq.mp hc; omega

theorem bv64_ne_const {x : BitVec 64} {n : Nat} (k : Nat) (hx : x.toNat = n) (hk : k < 2 ^ 64)
    (hne : ¬ x = BitVec.ofNat 64 k) : n ≠ k := fun h =>
  hne (BitVec.eq_of_toNat_eq (by rw [hx, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]))

theorem bv64_eq_const {x : BitVec 64} {n : Nat} (k : Nat) (hx : x.toNat = n) (hk : k < 2 ^ 64)
    (heq : x = BitVec.ofNat 64 k) : n = k := by
  have h := congrArg BitVec.toNat heq
  rwa [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at h

theorem bv64_le_const {x : BitVec 64} {n : Nat} (k : Nat) (hx : x.toNat = n) (hk : k < 2 ^ 64)
    (hle : x.toNat ≤ (BitVec.ofNat 64 k).toNat) : n ≤ k := by
  rwa [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at hle

theorem bv64_gt_const {x : BitVec 64} {n : Nat} (k : Nat) (hx : x.toNat = n) (hk : k < 2 ^ 64)
    (hgt : ¬ x.toNat ≤ (BitVec.ofNat 64 k).toNat) : k + 1 ≤ n := by
  rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at hgt; omega

theorem bv64_ge_of_toNat {a b : BitVec 64} {an bn : Nat} (ha : a.toNat = an) (hb : b.toNat = bn)
    (h : a.toNat ≤ b.toNat) : an ≤ bn := by rwa [ha, hb] at h

theorem bv64_lt_of_not_toNat {a b : BitVec 64} {an bn : Nat} (ha : a.toNat = an)
    (hb : b.toNat = bn) (h : ¬ a.toNat ≤ b.toNat) : bn < an := by rw [ha, hb] at h; omega

theorem bv64_sub_toNat_of_le {a b : BitVec 64} {an bn : Nat}
    (ha : a.toNat = an) (hb : b.toNat = bn) (hle : bn ≤ an) :
    (a - b).toNat = an - bn := by
  rw [BitVec.toNat_sub, ha, hb]; have := a.isLt; omega

theorem evalBinOp_lt_u64Mod (op a b : Nat) (ha : a < u64Mod) : evalBinOp op a b < u64Mod := by
  have hmod : u64Mod = 2 ^ 64 := rfl
  unfold evalBinOp
  split
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · split
    · decide
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
  · split
    · exact Nat.mod_lt _ (by decide)
    · exact Nat.lt_of_le_of_lt (Nat.mod_le a b) ha
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)
  · rw [show Nat.shiftRight (a % u64Mod) (b % 64) = (a % u64Mod) >>> (b % 64) from rfl,
      Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
  · unfold ashr64; dsimp only
    split
    · rw [show Nat.shiftRight (a % u64Mod) (b % 64) = (a % u64Mod) >>> (b % 64) from rfl,
        Nat.shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
    · rw [hmod]
      refine Nat.or_lt_two_pow ?_ ?_
      · rw [show Nat.shiftRight (a % 2 ^ 64) (b % 64) = (a % 2 ^ 64) >>> (b % 64) from rfl,
          Nat.shiftRight_eq_div_pow]
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
      · have hpos : 0 < Nat.shiftLeft 1 (64 - b % 64) := by
          rw [show Nat.shiftLeft 1 (64 - b % 64) = 1 <<< (64 - b % 64) from rfl, Nat.shiftLeft_eq]
          exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
        omega
  · split <;> decide
  · split <;> decide
  · unfold cslt64; dsimp only; split <;> decide
  · decide

theorem memOpWidth_le8 (op : Nat) : memOpWidth op ≤ 8 := by
  unfold memOpWidth; split <;> decide

theorem loadLE_lt_u64Mod {mem : List Nat} {addr w : Nat} (hw : w ≤ 8) :
    loadLE mem addr w < u64Mod := by
  have h1 := loadLE_lt mem addr w
  have h2 : 2 ^ (8 * w) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.lt_of_lt_of_le h1 h2

theorem bv64_constHi_eq {v imm : Nat} (hv : v < u64Mod) (himm : imm < u32Mod) :
    ((BitVec.ofNat 64 v &&& 0xFFFFFFFF) ||| (BitVec.ofNat 64 imm <<< 32)) =
      BitVec.ofNat 64 (v % u32Mod + (imm % u32Mod) * u32Mod) := by
  apply BitVec.eq_of_toNat_eq
  have hv64 : v % 2 ^ 64 = v := Nat.mod_eq_of_lt hv
  have hi32 : imm % u32Mod = imm := Nat.mod_eq_of_lt himm
  have hi64 : imm % 2 ^ 64 = imm := Nat.mod_eq_of_lt (by dsimp only [u32Mod] at himm; omega)
  have hlo : (BitVec.ofNat 64 v &&& 0xFFFFFFFF).toNat = v % u32Mod := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, hv64,
      show (0xFFFFFFFF : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hhi : (BitVec.ofNat 64 imm <<< 32).toNat = imm * u32Mod := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hi64, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by dsimp only [u32Mod] at himm; omega)
  have hlt : v % u32Mod + imm * u32Mod < 2 ^ 64 := by
    have := Nat.mod_lt v (show 0 < u32Mod by decide); dsimp only [u32Mod] at *; omega
  rw [BitVec.toNat_or]
  change (BitVec.ofNat 64 v &&& 0xFFFFFFFF).toNat ||| (BitVec.ofNat 64 imm <<< 32).toNat = _
  rw [hlo, hhi, hi32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.or_comm,
    show u32Mod = 2 ^ 32 from rfl, nat_shl_or_lt (Nat.mod_lt v (by decide))]
  omega

theorem bv64_constHi_lt (v imm : Nat) :
    v % u32Mod + (imm % u32Mod) * u32Mod < u64Mod := by
  have hlo : v % u32Mod < u32Mod := Nat.mod_lt v (by decide)
  have hhi : imm % u32Mod < u32Mod := Nat.mod_lt imm (by decide)
  dsimp only [u32Mod, u64Mod] at *; omega

theorem inBounds_false_of_gt_len {len addr w : Nat} (h : len < w) :
    inBounds len addr w = false := by
  unfold inBounds
  have hb : Nat.ble w len = false := by
    cases hc : Nat.ble w len with | false => rfl | true => have := Nat.ble_eq.mp hc; omega
  rw [hb]; rfl

theorem inBounds_false_of_gt_sub {len addr w : Nat} (h : len - w < addr) :
    inBounds len addr w = false := by
  unfold inBounds
  have hb : Nat.ble addr (len - w) = false := by
    cases hc : Nat.ble addr (len - w) with | false => rfl | true => have := Nat.ble_eq.mp hc; omega
  rw [hb, Bool.and_false]

theorem inBounds_true_of_le {len addr w : Nat} (hw : w ≤ len) (ha : addr ≤ len - w) :
    inBounds len addr w = true := by
  unfold inBounds; simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨hw, ha⟩

private theorem inBounds_c0_gt_len {lenBv wBv : BitVec 64} {len addr w : Nat}
    (hlen : len = lenBv.toNat) (hw : wBv.toNat = w) (hc : lenBv.toNat < wBv.toNat) :
    inBounds len addr w = false :=
  inBounds_false_of_gt_len (by rw [hlen, ← hw]; exact hc)

private theorem inBounds_c0_gt_sub {lenBv wBv addrBv : BitVec 64} {len addr w : Nat}
    (hlen : len = lenBv.toNat) (hw : wBv.toNat = w) (ha : addrBv.toNat = addr)
    (h1 : ¬ lenBv.toNat < wBv.toNat) (h2 : (lenBv - wBv).toNat < addrBv.toNat) :
    inBounds len addr w = false := by
  have hwLe : w ≤ len := by rw [hlen, ← hw]; omega
  rw [bv64_sub_toNat_of_le hlen.symm hw hwLe, ha] at h2
  exact inBounds_false_of_gt_sub h2

private theorem inBounds_c0_ok {lenBv wBv addrBv : BitVec 64} {len addr w : Nat}
    (hlen : len = lenBv.toNat) (hw : wBv.toNat = w) (ha : addrBv.toNat = addr)
    (h1 : ¬ lenBv.toNat < wBv.toNat) (h2 : ¬ (lenBv - wBv).toNat < addrBv.toNat) :
    inBounds len addr w = true ∧ addr + w ≤ len := by
  have hwLe : w ≤ len := by rw [hlen, ← hw]; omega
  rw [bv64_sub_toNat_of_le hlen.symm hw hwLe, ha] at h2
  exact ⟨inBounds_true_of_le hwLe (by omega), by omega⟩

theorem opKind_eq_constLo {op : Nat} (h : op = 0) : opKind op = .constLo := by subst h; rfl
theorem opKind_eq_constHi {op : Nat} (h : op = 1) : opKind op = .constHi := by subst h; rfl
theorem opKind_eq_mov {op : Nat} (h : op = 2) : opKind op = .mov := by subst h; rfl
theorem opKind_eq_binOp {op : Nat} (hlo : 3 ≤ op) (hhi : op ≤ 16) : opKind op = .binOp := by
  unfold opKind
  have h1 : Nat.ble op 2 = false := by
    cases hc : Nat.ble op 2 with | false => rfl | true => have := Nat.ble_eq.mp hc; omega
  have h2 : Nat.ble op 16 = true := Nat.ble_eq.mpr hhi
  simp only [h1, h2]; rfl

theorem opKind_eq_load {op : Nat} (hlo : 17 ≤ op) (hhi : op ≤ 19) : opKind op = .load := by
  unfold opKind
  have h1 : Nat.ble op 2 = false := by
    cases hc : Nat.ble op 2 with | false => rfl | true => have := Nat.ble_eq.mp hc; omega
  have h2 : Nat.ble op 16 = false := by
    cases hc : Nat.ble op 16 with | false => rfl | true => have := Nat.ble_eq.mp hc; omega
  have h3 : Nat.ble op 19 = true := Nat.ble_eq.mpr hhi
  simp only [h1, h2, h3]; rfl

theorem opKind_eq_store {op : Nat} (hlo : 20 ≤ op) (hhi : op ≤ 22) : opKind op = .store := by
  unfold opKind
  have h1 : Nat.ble op 2 = false := by
    cases hc : Nat.ble op 2 with | false => rfl | true => have := Nat.ble_eq.mp hc; omega
  have h2 : Nat.ble op 16 = false := by
    cases hc : Nat.ble op 16 with | false => rfl | true => have := Nat.ble_eq.mp hc; omega
  have h3 : Nat.ble op 19 = false := by
    cases hc : Nat.ble op 19 with | false => rfl | true => have := Nat.ble_eq.mp hc; omega
  have h4 : Nat.ble op 22 = true := Nat.ble_eq.mpr hhi
  simp only [h1, h2, h3, h4]; rfl

theorem opKind_eq_jmp {op : Nat} (h : op = 23) : opKind op = .jmp := by subst h; rfl
theorem opKind_eq_jnz {op : Nat} (h : op = 24) : opKind op = .jnz := by subst h; rfl
theorem opKind_eq_call {op : Nat} (h : op = 25) : opKind op = .call := by subst h; rfl
theorem opKind_eq_ret {op : Nat} (h : op = 26) : opKind op = .ret := by subst h; rfl
theorem opKind_eq_checkMem {op : Nat} (h : op = 27) : opKind op = .checkMem := by subst h; rfl
theorem opKind_eq_checkDepth {op : Nat} (h : op = 28) : opKind op = .checkDepth := by subst h; rfl

theorem stepInstr_stuck_ge29 {m0 : FlatMod0} {fn : FlatFn0} {st : ExecState} {ins : Instr0}
    (h : 29 ≤ ins.op) : stepInstr m0 fn st ins = .stuck := by
  unfold stepInstr opKind
  have h1 : Nat.ble ins.op 2 = false := by
    cases hc : Nat.ble ins.op 2 with | false => rfl | true => have := Nat.ble_eq.mp hc; omega
  have h2 : Nat.ble ins.op 16 = false := by
    cases hc : Nat.ble ins.op 16 with | false => rfl | true => have := Nat.ble_eq.mp hc; omega
  have h3 : Nat.ble ins.op 19 = false := by
    cases hc : Nat.ble ins.op 19 with | false => rfl | true => have := Nat.ble_eq.mp hc; omega
  have h4 : Nat.ble ins.op 22 = false := by
    cases hc : Nat.ble ins.op 22 with | false => rfl | true => have := Nat.ble_eq.mp hc; omega
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ite_false]
  rcases Nat.exists_eq_add_of_le (show 6 ≤ ins.op - 23 by omega) with ⟨k, hk⟩
  cases k with
  | zero => rw [show ins.op - 23 = 6 by omega]; rfl
  | succ n => rw [show ins.op - 23 = n + 7 by omega]; rfl

theorem vmStateOk_set_pc {m0 : FlatMod0} {vmWords : List (BitVec 64)} {arenaBs : List UInt8}
    {st : ExecState} {pc' : Nat} (hst : VmStateOk m0 vmWords arenaBs st) (hpc' : pc' < u64Mod) :
    VmStateOk m0 (vmWords.set 3 (BitVec.ofNat 64 pc')) arenaBs { st with pc := pc' } := by
  have ⟨hge8, _⟩ := vmStateOk_header_lt hst
  obtain ⟨hvmLen, hdepSum, hmemEq, fn, hfn, hvm0, hvm1, hvm2, _, hvm4, _, hrb, hfrs⟩ := hst
  refine ⟨by simp [hvmLen], hdepSum, hmemEq, fn, hfn,
    by rw [vm_set_getElem?_ne (by omega)]; exact hvm0,
    by rw [vm_set_getElem?_ne (by omega)]; exact hvm1,
    by rw [vm_set_getElem?_ne (by omega)]; exact hvm2,
    vm_set_getElem?_self (by omega),
    by rw [vm_set_getElem?_ne (by omega)]; exact hvm4,
    hpc',
    regBankOk_of_eq hrb fun r _ => vm_set_getElem?_ne (by dsimp only [vmHeaderWords]; omega),
    savedFramesOk_of_eq hfrs fun idx hlo _ =>
      vm_set_getElem?_ne (by dsimp only [vmHeaderWords] at hlo; omega)⟩

theorem vmStateOk_set_reg_pc {m0 : FlatMod0} {vmWords : List (BitVec 64)} {arenaBs : List UInt8}
    {st : ExecState} {fn : FlatFn0} {r val pc' : Nat}
    (hst : VmStateOk m0 vmWords arenaBs st) (hfn : getFn? m0.fns st.fnIdx = some fn)
    (hr : r < fn.numRegs) (hval : val < u64Mod) (hpc' : pc' < u64Mod) :
    let rbase := vmHeaderWords + st.frames.length * vmFrameWords
    VmStateOk m0 ((vmWords.set (rbase + r) (BitVec.ofNat 64 val)).set 3 (BitVec.ofNat 64 pc'))
      arenaBs { st with pc := pc', regs := setNat st.regs r val } := by
  intro rbase
  have ⟨hge8, hcurLe⟩ := vmStateOk_header_lt hst
  obtain ⟨hvmLen, hdepSum, hmemEq, fn', hfn', hvm0, hvm1, hvm2, _, hvm4, _, hrb, hfrs⟩ := hst
  have hfnEq : fn' = fn := by rw [hfn] at hfn'; exact (Option.some.inj hfn').symm
  subst fn'
  have hnrMax : fn.numRegs ≤ 255 := hrb.2.1
  have hrIdx : rbase + r < vmWords.length := by
    dsimp only [rbase, vmHeaderWords, vmFrameWords] at hcurLe ⊢; omega
  have hws1 : regBankOk (vmWords.set (rbase + r) (BitVec.ofNat 64 val))
      st.frames.length fn.numRegs (setNat st.regs r val) :=
    regBankOk_set_reg hrb hr hval hrIdx
  refine ⟨by simp [hvmLen], hdepSum, hmemEq, fn, hfn,
    by rw [vm_set_getElem?_ne (by omega),
           vm_set_getElem?_ne (by dsimp only [rbase, vmHeaderWords]; omega)]; exact hvm0,
    by rw [vm_set_getElem?_ne (by omega),
           vm_set_getElem?_ne (by dsimp only [rbase, vmHeaderWords]; omega)]; exact hvm1,
    by rw [vm_set_getElem?_ne (by omega),
           vm_set_getElem?_ne (by dsimp only [rbase, vmHeaderWords]; omega)]; exact hvm2,
    vm_set_getElem?_self (by simp; omega),
    by rw [vm_set_getElem?_ne (by omega),
           vm_set_getElem?_ne (by dsimp only [rbase, vmHeaderWords]; omega)]; exact hvm4,
    hpc',
    regBankOk_of_eq hws1 fun r' _ => vm_set_getElem?_ne (by dsimp only [vmHeaderWords]; omega),
    savedFramesOk_of_eq hfrs fun idx hlo hhi => by
      rw [vm_set_getElem?_ne (by dsimp only [vmHeaderWords] at hlo; omega),
          vm_set_getElem?_ne (by dsimp only [rbase, vmHeaderWords, vmFrameWords] at hhi ⊢; omega)]⟩

theorem vmStateOk_set_arena_pc {m0 : FlatMod0} {vmWords : List (BitVec 64)}
    {arenaBs arenaBs' : List UInt8} {st : ExecState} {mem' : List Nat} {pc' : Nat}
    (hst : VmStateOk m0 vmWords arenaBs st) (hmem' : bytesToNats arenaBs' = mem')
    (hpc' : pc' < u64Mod) :
    VmStateOk m0 (vmWords.set 3 (BitVec.ofNat 64 pc')) arenaBs'
      { st with pc := pc', mem := mem' } := by
  have h1 := vmStateOk_set_pc hst hpc'
  obtain ⟨hvmLen, hdepSum, _, fn, hfn, hvm0, hvm1, hvm2, hvm3, hvm4, hpc, hrb, hfrs⟩ := h1
  exact ⟨hvmLen, hdepSum, hmem', fn, hfn, hvm0, hvm1, hvm2, hvm3, hvm4, hpc, hrb, hfrs⟩

private theorem step_op_ge3 {w : BitVec 64} {op : Nat} (hop : (w &&& 0xFF).toNat = op)
    (h0 : ¬ (w &&& 0xFF) = 0) (h1 : ¬ (w &&& 0xFF) = 1) (h2 : ¬ (w &&& 0xFF) = 2) : 3 ≤ op := by
  have := bv64_ne_const 0 hop (by decide) h0
  have := bv64_ne_const 1 hop (by decide) h1
  have := bv64_ne_const 2 hop (by decide) h2
  omega

private theorem step_op_ge29 {w : BitVec 64} {op : Nat} (hop : (w &&& 0xFF).toNat = op)
    (h22 : ¬ (w &&& 0xFF).toNat ≤ (22 : BitVec 64).toNat)
    (h23 : ¬ (w &&& 0xFF) = 23) (h24 : ¬ (w &&& 0xFF) = 24) (h25 : ¬ (w &&& 0xFF) = 25)
    (h26 : ¬ (w &&& 0xFF) = 26) (h27 : ¬ (w &&& 0xFF) = 27) (h28 : ¬ (w &&& 0xFF) = 28) :
    29 ≤ op := by
  have := bv64_gt_const 22 hop (by decide) h22
  have := bv64_ne_const 23 hop (by decide) h23
  have := bv64_ne_const 24 hop (by decide) h24
  have := bv64_ne_const 25 hop (by decide) h25
  have := bv64_ne_const 26 hop (by decide) h26
  have := bv64_ne_const 27 hop (by decide) h27
  have := bv64_ne_const 28 hop (by decide) h28
  omega

private theorem step_decode_fields {w : BitVec 64} {ins : Instr0}
    (hdec : decodeInstr0 w.toNat = ins) (vmPtr : BitVec 64) {d : Nat} (hd : d ≤ 256) :
    let rbase := vmHeaderWords + d * vmFrameWords
    (w &&& 0xFF).toNat = ins.op ∧
    ((w >>> 8) &&& 0xFF).toNat = ins.dst ∧
    ((w >>> 16) &&& 0xFF).toNat = ins.src1 ∧
    ((w >>> 24) &&& 0xFF).toNat = ins.src2 ∧
    (w >>> 32).toNat = ins.imm ∧
    ins.dst < 256 ∧ ins.src1 < 256 ∧ ins.src2 < 256 ∧ ins.imm < u32Mod ∧
    (w >>> 8) &&& 0xFF = BitVec.ofNat 64 ins.dst ∧
    (w >>> 16) &&& 0xFF = BitVec.ofNat 64 ins.src1 ∧
    (w >>> 24) &&& 0xFF = BitVec.ofNat 64 ins.src2 ∧
    w >>> 32 = BitVec.ofNat 64 ins.imm ∧
    vmPtr + ((8 : BitVec 64) + BitVec.ofNat 64 d * 260 + ((w >>> 8) &&& 0xFF)) * 8 =
      vmPtr + BitVec.ofNat 64 (8 * (rbase + ins.dst)) ∧
    vmPtr + ((8 : BitVec 64) + BitVec.ofNat 64 d * 260 + ((w >>> 16) &&& 0xFF)) * 8 =
      vmPtr + BitVec.ofNat 64 (8 * (rbase + ins.src1)) ∧
    vmPtr + ((8 : BitVec 64) + BitVec.ofNat 64 d * 260 + ((w >>> 24) &&& 0xFF)) * 8 =
      vmPtr + BitVec.ofNat 64 (8 * (rbase + ins.src2)) := by
  intro rbase
  have hop : (w &&& 0xFF).toNat = ins.op := by rw [bv64_and_u8_ofNat, ← hdec]; rfl
  have hdst : ((w >>> 8) &&& 0xFF).toNat = ins.dst := by rw [bv64_shr8_u8_ofNat, ← hdec]; rfl
  have hs1 : ((w >>> 16) &&& 0xFF).toNat = ins.src1 := by rw [bv64_shr16_u8_ofNat, ← hdec]; rfl
  have hs2 : ((w >>> 24) &&& 0xFF).toNat = ins.src2 := by rw [bv64_shr24_u8_ofNat, ← hdec]; rfl
  have himm : (w >>> 32).toNat = ins.imm := by rw [bv64_shr32_u32_ofNat, ← hdec]; rfl
  have hdstLt : ins.dst < 256 := by rw [← hdst, bv64_shr8_u8_ofNat]; exact Nat.mod_lt _ (by omega)
  have hs1Lt : ins.src1 < 256 := by rw [← hs1, bv64_shr16_u8_ofNat]; exact Nat.mod_lt _ (by omega)
  have hs2Lt : ins.src2 < 256 := by rw [← hs2, bv64_shr24_u8_ofNat]; exact Nat.mod_lt _ (by omega)
  have himmLt : ins.imm < u32Mod := by
    rw [← himm, bv64_shr32_u32_ofNat]; exact Nat.mod_lt _ (by decide)
  have hdstBv : (w >>> 8) &&& 0xFF = BitVec.ofNat 64 ins.dst := by
    apply BitVec.eq_of_toNat_eq; rw [hdst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs1Bv : (w >>> 16) &&& 0xFF = BitVec.ofNat 64 ins.src1 := by
    apply BitVec.eq_of_toNat_eq; rw [hs1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs2Bv : (w >>> 24) &&& 0xFF = BitVec.ofNat 64 ins.src2 := by
    apply BitVec.eq_of_toNat_eq; rw [hs2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have himmBv : w >>> 32 = BitVec.ofNat 64 ins.imm := by
    apply BitVec.eq_of_toNat_eq
    rw [himm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [u32Mod] at himmLt; omega)]
  refine ⟨hop, hdst, hs1, hs2, himm, hdstLt, hs1Lt, hs2Lt, himmLt, hdstBv, hs1Bv, hs2Bv, himmBv,
    ?_, ?_, ?_⟩
  · exact (congrArg (fun t => vmPtr + ((8 : BitVec 64) + BitVec.ofNat 64 d * 260 + t) * 8)
      hdstBv).trans (bv64_frame_slot_ptr vmPtr d ins.dst hd (by omega))
  · exact (congrArg (fun t => vmPtr + ((8 : BitVec 64) + BitVec.ofNat 64 d * 260 + t) * 8)
      hs1Bv).trans (bv64_frame_slot_ptr vmPtr d ins.src1 hd (by omega))
  · exact (congrArg (fun t => vmPtr + ((8 : BitVec 64) + BitVec.ofNat 64 d * 260 + t) * 8)
      hs2Bv).trans (bv64_frame_slot_ptr vmPtr d ins.src2 hd (by omega))

private theorem step_call_dispatch {Γ : Env} (hCall : Γ.Has "lqb0_step_call" lqb0StepCallSpec)
    {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {modPtr numFns maxDepth arenaPtr vmPtr w : Val i64}
    {progBs arenaBs : List UInt8} {m0 : FlatMod0} {vmWords : List (BitVec 64)}
    {st : ExecState} {fn : FlatFn0} {ins : Instr0} {R : Mem 64 → Prop}
    (hv : ValidModBytes progBs m0) (hnf : numFns = BitVec.ofNat 64 m0.fns.length)
    (hmd : maxDepth = BitVec.ofNat 64 m0.maxDepth) (hst : VmStateOk m0 vmWords arenaBs st)
    (hfn : getFn? m0.fns st.fnIdx = some fn) (hins : getInstr? fn.code st.pc = some ins)
    (hkind : opKind ins.op = .call) (hdec : decodeInstr0 w.toNat = ins)
    (hm : (Eq (progBs.At modPtr) ⋆ Eq (arenaBs.At arenaPtr) ⋆ array64 vmPtr vmWords ⋆ R) m)
    (hPost : match stepInstr m0 fn st ins with
      | .cont st' => ∀ arenaBs' vmWords' m', arenaBs'.length = arenaBs.length →
          VmStateOk m0 vmWords' arenaBs' st' →
          (Eq (progBs.At modPtr) ⋆ Eq (arenaBs'.At arenaPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m' →
          Q (lqb0StepCont, ()) m'
      | .halt rc mem' => ∀ arenaBs' vmWords' m', arenaBs'.length = arenaBs.length →
          bytesToNats arenaBs' = mem' → vmWords'.length = vmWords.length →
          vmWords'[5]?.getD 0#64 = BitVec.ofNat 64 rc →
          (Eq (progBs.At modPtr) ⋆ Eq (arenaBs'.At arenaPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m' →
          Q (lqb0StepHalt, ()) m'
      | .stuck => ∀ (arenaBs' : List UInt8) (vmWords' : List (BitVec 64)) (m' : Mem 64),
          arenaBs'.length = arenaBs.length → vmWords'.length = vmWords.length →
          (Eq (progBs.At modPtr) ⋆ Eq (arenaBs'.At arenaPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m' →
          Q (lqb0StepStuck, ()) m') :
    wp Γ Q X (.call "lqb0_step_call" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      (Arg.var modPtr, Arg.var numFns, Arg.var maxDepth, Arg.var vmPtr, Arg.var w, ())
      fun r => .ret (Arg.var r.1, ())) m := by
  refine ⟨fun r m' => Q r m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hCall (modPtr, numFns, maxDepth, vmPtr, w, ()) m _ X
    ⟨progBs, m0, vmWords, arenaBs, st, fn, ins, Eq (arenaBs.At arenaPtr) ⋆ R,
      hv, hnf, hmd, hst, hfn, hins, hkind, hdec, by framecalc using hm, ?_⟩
  cases hres : stepInstr m0 fn st ins with
  | cont st' => rw [hres] at hPost; intro ws' m' hs' hm'
                exact hPost arenaBs ws' m' rfl hs' (by framecalc using hm')
  | stuck => rw [hres] at hPost; intro ws' m' hl' hm'
             exact hPost arenaBs ws' m' rfl hl' (by framecalc using hm')
  | halt _ _ => trivial

private theorem step_ret_dispatch {Γ : Env} (hRet : Γ.Has "lqb0_step_ret" lqb0StepRetSpec)
    {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {modPtr arenaPtr vmPtr src1 : Val i64}
    {progBs arenaBs : List UInt8} {m0 : FlatMod0} {vmWords : List (BitVec 64)}
    {st : ExecState} {fn : FlatFn0} {ins : Instr0} {R : Mem 64 → Prop}
    (hhok : headerOk m0 = true) (hst : VmStateOk m0 vmWords arenaBs st)
    (hfn : getFn? m0.fns st.fnIdx = some fn) (hins : getInstr? fn.code st.pc = some ins)
    (hkind : opKind ins.op = .ret) (hs1Bv : src1 = BitVec.ofNat 64 ins.src1)
    (hs1Lt : ins.src1 < 256)
    (hm : (Eq (progBs.At modPtr) ⋆ Eq (arenaBs.At arenaPtr) ⋆ array64 vmPtr vmWords ⋆ R) m)
    (hPost : match stepInstr m0 fn st ins with
      | .cont st' => ∀ arenaBs' vmWords' m', arenaBs'.length = arenaBs.length →
          VmStateOk m0 vmWords' arenaBs' st' →
          (Eq (progBs.At modPtr) ⋆ Eq (arenaBs'.At arenaPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m' →
          Q (lqb0StepCont, ()) m'
      | .halt rc mem' => ∀ arenaBs' vmWords' m', arenaBs'.length = arenaBs.length →
          bytesToNats arenaBs' = mem' → vmWords'.length = vmWords.length →
          vmWords'[5]?.getD 0#64 = BitVec.ofNat 64 rc →
          (Eq (progBs.At modPtr) ⋆ Eq (arenaBs'.At arenaPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m' →
          Q (lqb0StepHalt, ()) m'
      | .stuck => ∀ (arenaBs' : List UInt8) (vmWords' : List (BitVec 64)) (m' : Mem 64),
          arenaBs'.length = arenaBs.length → vmWords'.length = vmWords.length →
          (Eq (progBs.At modPtr) ⋆ Eq (arenaBs'.At arenaPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m' →
          Q (lqb0StepStuck, ()) m') :
    wp Γ Q X (.call "lqb0_step_ret" (as := [i64, i64]) (bs := [i64])
      (Arg.var vmPtr, Arg.var src1, ()) fun r => .ret (Arg.var r.1, ())) m := by
  refine ⟨fun r m' => Q r m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hRet (vmPtr, src1, ()) m _ X
    ⟨m0, vmWords, arenaBs, st, fn, ins, Eq (progBs.At modPtr) ⋆ Eq (arenaBs.At arenaPtr) ⋆ R,
      hhok, hst, hfn, hins, hkind, hs1Bv, hs1Lt, by framecalc using hm, ?_⟩
  cases hres : stepInstr m0 fn st ins with
  | cont st' => rw [hres] at hPost; intro ws' m' hs' hm'
                exact hPost arenaBs ws' m' rfl hs' (by framecalc using hm')
  | halt rc mem' => rw [hres] at hPost; intro ws' m' hl' hrc hme hm'
                    exact hPost arenaBs ws' m' rfl hme hl' hrc (by framecalc using hm')
  | stuck => rw [hres] at hPost; intro ws' m' hl' hm'
             exact hPost arenaBs ws' m' rfl hl' (by framecalc using hm')

/-! ## 3. Single-Step WP Proof: `lqb0_step_wp` -/

theorem lqb0_step_wp (Γ : Env)
    (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hStore : Γ.Has "lqb0_store_le" lqb0StoreLeSpec)
    (hBin : Γ.Has "lqb0_eval_binop" lqb0EvalBinopSpec)
    (hMw : Γ.Has "lqb0_mem_width" lqb0MemWidthSpec)
    (hCall : Γ.Has "lqb0_step_call" lqb0StepCallSpec)
    (hRet : Γ.Has "lqb0_step_ret" lqb0StepRetSpec) :
    ∀ xs m Q X, lqb0StepSpec xs m Q X → Func.wp Γ lqb0_step_body xs m Q X := by
  rintro ⟨modPtr, numFns, maxDepth, arenaPtr, arenaLen, vmPtr, ⟨⟩⟩ m Q X
    ⟨progBs, m0, vmWords, arenaBs, st, R, hv, hnfBv, hmdBv, harenaLen, harenaMax, hst, hm, hPost⟩
  unfold Func.wp lqb0_step_body
  have hstOrig := hst
  have ⟨hvmGe8, hvmCurLe⟩ := vmStateOk_header_lt hst
  obtain ⟨hlenLt, hmod8, hge2, _, _, _, _, hnfPos, hnfLt, _, hmdLe⟩ := validModBytes_props hv
  obtain ⟨hvmLen, hdepSum, hmemEq, fn, hfn, hvm0, hvm1, hvm2, hvm3, hvm4, hpcLt, hrb, hfrs⟩ := hst
  obtain ⟨_, hnrMax, hcurOffLe, _, _, _, hcurIns⟩ := validModBytes_fn_props hv hfn
  have hnr255 : fn.numRegs ≤ 255 := hrb.2.1
  have hmd256 : m0.maxDepth ≤ 256 := hmdLe
  have hdep256 : st.frames.length ≤ 256 := by omega
  have hvmCurLe' : 8 + (st.frames.length + 1) * 260 ≤ vmWords.length := hvmCurLe
  have hfitProg : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  have hfitArena : arenaBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at harenaMax; omega
  have hnrNat : (BitVec.ofNat 64 fn.numRegs).toNat = fn.numRegs := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hclNat : (BitVec.ofNat 64 fn.code.length).toNat = fn.code.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega)]
  have hpcNat : (BitVec.ofNat 64 st.pc).toNat = st.pc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpcLt]
  have hdepNat : (BitVec.ofNat 64 st.frames.length).toNat = st.frames.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmdNat : maxDepth.toNat = m0.maxDepth := by
    rw [hmdBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hstMemLen : st.mem.length = arenaBs.length := by rw [← hmemEq, bytesToNats_length]
  c0_hfast_nogrp_nobound
  refine wp_load_vm_sep3 0 rfl (by omega) hm fun v0 hv0 => ?_
  rw [hvm0] at hv0; subst hv0; c0_hfast_nogrp_nobound
  refine wp_load_vm_sep3 1 rfl (by omega) hm fun v1 hv1 => ?_
  rw [hvm1] at hv1; subst hv1; c0_hfast_nogrp_nobound
  refine wp_load_vm_sep3 2 rfl (by omega) hm fun v2 hv2 => ?_
  rw [hvm2] at hv2; subst hv2; c0_hfast_nogrp_nobound
  refine wp_load_vm_sep3 3 rfl (by omega) hm fun v3 hv3 => ?_
  rw [hvm3] at hv3; subst hv3; c0_hfast_nogrp_nobound
  refine wp_load_vm_sep3 4 rfl (by omega) hm fun v4 hv4 => ?_
  rw [hvm4] at hv4; subst hv4; c0_hfast_nogrp_nobound
  · have hge := bv64_ge_of_toNat hclNat hpcNat ‹_›
    have hstep : stepMod0 m0 st = .stuck := by
      unfold stepMod0; rw [hfn]; dsimp only; rw [getInstr?_none_of_ge hge]
    rw [hstep] at hPost; exact hPost arenaBs vmWords m rfl rfl hm
  · have hpcCode := bv64_lt_of_not_toNat hclNat hpcNat ‹_›
    obtain ⟨ins, hins⟩ := getInstr?_exists_of_lt hpcCode
    obtain ⟨_, hdecIns⟩ := hcurIns st.pc ins hins
    have hstepEq : stepMod0 m0 st = stepInstr m0 fn st ins := by
      unfold stepMod0; rw [hfn]; dsimp only; rw [hins]
    rw [hstepEq] at hPost
    have hpc1Lt : st.pc + 1 < u64Mod := by dsimp only [maxArenaLen, u64Mod] at *; omega
    have hpc1Eq : BitVec.ofNat 64 st.pc + (1 : BitVec 64) = BitVec.ofNat 64 (st.pc + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hpcLt]
    have hfetchOff : ((BitVec.ofNat 64 (fnWordOff m0.fns st.fnIdx + 1) +
        BitVec.ofNat 64 st.pc) * 8).toNat = 8 * (fnWordOff m0.fns st.fnIdx + 1 + st.pc) := by
      rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (8 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega),
        Nat.mod_eq_of_lt hpcLt,
        Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega),
        Nat.mul_comm, Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega)]
    refine wp_call_load_le8 hLoad progBs (Eq (arenaBs.At arenaPtr) ⋆ array64 vmPtr vmWords ⋆ R)
      modPtr (8 * (fnWordOff m0.fns st.fnIdx + 1 + st.pc)) rfl hfetchOff hfitProg
      (by omega) (by framecalc using hm) fun w hw => ?_
    have hdecW : decodeInstr0 w.toNat = ins := by rw [hw]; exact hdecIns
    let rbase := vmHeaderWords + st.frames.length * vmFrameWords
    obtain ⟨hopEq, hdstEq, hsrc1Eq, hsrc2Eq, himmEq, hdstLt256, hsrc1Lt256, hsrc2Lt256, himmLt32,
      hdstBv, hsrc1Bv, hsrc2Bv, himmBv, hrPtrDst, hrPtrS1, hrPtrS2⟩ :=
      step_decode_fields hdecW vmPtr hdep256
    c0_hfast_nogrp_nobound
    · -- op == 0 (`constLo`), stuck
      unfold stepInstr at hPost
      simp only [opKind_eq_constLo (bv64_eq_const 0 hopEq (by decide) ‹_›),
        nat_ble_false_of_le (bv64_ge_of_toNat hnrNat hdstEq ‹_›)] at hPost
      exact hPost arenaBs vmWords m rfl rfl hm
    · -- op == 0 (`constLo`), valid
      have hdstOk := bv64_lt_of_not_toNat hnrNat hdstEq ‹_›
      unfold stepInstr at hPost
      simp only [opKind_eq_constLo (bv64_eq_const 0 hopEq (by decide) ‹_›),
        Nat.ble_eq.mpr (show ins.dst + 1 ≤ fn.numRegs by omega),
        ↓reduceIte, Nat.mod_eq_of_lt himmLt32] at hPost
      refine wp_store_vm_sep3 (rbase + ins.dst) hrPtrDst
        (by dsimp only [rbase, vmHeaderWords, vmFrameWords]; omega) hm fun m1 hm1 => ?_
      c0_hfast_nogrp_nobound
      refine wp_store_vm_sep3 3 rfl (by simp; omega) hm1 fun m2 hm2 => ?_
      c0_hfast_nogrp_nobound
      exact hPost arenaBs _ m2 rfl
        (vmStateOk_set_reg_pc hstOrig hfn hdstOk
          (by dsimp only [u32Mod, u64Mod] at *; omega) hpc1Lt)
        (hm_sep3_rw (by change ((vmWords.set _ (w >>> 32)).set _ (BitVec.ofNat 64 st.pc + 1)) = _
                        rw [himmBv, hpc1Eq]) hm2)
    · -- op == 1 (`constHi`), stuck
      unfold stepInstr at hPost
      simp only [opKind_eq_constHi (bv64_eq_const 1 hopEq (by decide) ‹_›),
        nat_ble_false_of_le (bv64_ge_of_toNat hnrNat hdstEq ‹_›)] at hPost
      exact hPost arenaBs vmWords m rfl rfl hm
    · -- op == 1 (`constHi`), valid
      have hdstOk := bv64_lt_of_not_toNat hnrNat hdstEq ‹_›
      unfold stepInstr at hPost
      simp only [opKind_eq_constHi (bv64_eq_const 1 hopEq (by decide) ‹_›),
        Nat.ble_eq.mpr (show ins.dst + 1 ≤ fn.numRegs by omega), ↓reduceIte] at hPost
      obtain ⟨hcurLt, hcurMem⟩ := hrb.2.2 ins.dst hdstOk
      refine wp_load_vm_sep3 (rbase + ins.dst) hrPtrDst
        (by dsimp only [rbase, vmHeaderWords, vmFrameWords]; omega) hm fun curV hcurV => ?_
      rw [hcurMem] at hcurV; subst hcurV; c0_hfast_nogrp_nobound
      refine wp_store_vm_sep3 (rbase + ins.dst) hrPtrDst
        (by dsimp only [rbase, vmHeaderWords, vmFrameWords]; omega) hm fun m1 hm1 => ?_
      c0_hfast_nogrp_nobound
      refine wp_store_vm_sep3 3 rfl (by simp; omega) hm1 fun m2 hm2 => ?_
      c0_hfast_nogrp_nobound
      have hhiEq : ((BitVec.ofNat 64 (nthNat st.regs ins.dst) &&& 0xFFFFFFFF) |||
          ((w >>> 32) <<< 32)) =
          BitVec.ofNat 64 (nthNat st.regs ins.dst % u32Mod + (ins.imm % u32Mod) * u32Mod) := by
        rw [himmBv]; exact bv64_constHi_eq hcurLt himmLt32
      exact hPost arenaBs _ m2 rfl
        (vmStateOk_set_reg_pc hstOrig hfn hdstOk (bv64_constHi_lt _ _) hpc1Lt)
        (hm_sep3_rw (by change ((vmWords.set _ ((BitVec.ofNat 64 (nthNat st.regs ins.dst) &&&
                            0xFFFFFFFF) ||| ((w >>> 32) <<< 32))).set
                          _ (BitVec.ofNat 64 st.pc + 1)) = _
                        rw [hhiEq, hpc1Eq]) hm2)
    · -- op == 2 (`mov`), `dst >= cur_nr`
      unfold stepInstr at hPost
      simp only [opKind_eq_mov (bv64_eq_const 2 hopEq (by decide) ‹_›),
        nat_ble_false_of_le (bv64_ge_of_toNat hnrNat hdstEq ‹_›), Bool.false_and] at hPost
      exact hPost arenaBs vmWords m rfl rfl hm
    · -- op == 2 (`mov`), `src1 >= cur_nr`
      unfold stepInstr at hPost
      simp only [opKind_eq_mov (bv64_eq_const 2 hopEq (by decide) ‹_›),
        nat_ble_false_of_le (bv64_ge_of_toNat hnrNat hsrc1Eq ‹_›), Bool.and_false] at hPost
      exact hPost arenaBs vmWords m rfl rfl hm
    · -- op == 2 (`mov`), valid
      have hdstOk := bv64_lt_of_not_toNat hnrNat hdstEq ‹_›
      have hs1Ok := bv64_lt_of_not_toNat hnrNat hsrc1Eq ‹_›
      obtain ⟨hs1Lt, hs1Mem⟩ := hrb.2.2 ins.src1 hs1Ok
      unfold stepInstr at hPost
      simp only [opKind_eq_mov (bv64_eq_const 2 hopEq (by decide) ‹_›),
        Nat.ble_eq.mpr (show ins.dst + 1 ≤ fn.numRegs by omega),
        Nat.ble_eq.mpr (show ins.src1 + 1 ≤ fn.numRegs by omega), Bool.and_self, ↓reduceIte,
        Nat.mod_eq_of_lt hs1Lt] at hPost
      refine wp_load_vm_sep3 (rbase + ins.src1) hrPtrS1
        (by dsimp only [rbase, vmHeaderWords, vmFrameWords]; omega) hm fun sv hsv => ?_
      rw [hs1Mem] at hsv; subst hsv
      refine wp_store_vm_sep3 (rbase + ins.dst) hrPtrDst
        (by dsimp only [rbase, vmHeaderWords, vmFrameWords]; omega) hm fun m1 hm1 => ?_
      c0_hfast_nogrp_nobound
      refine wp_store_vm_sep3 3 rfl (by simp; omega) hm1 fun m2 hm2 => ?_
      c0_hfast_nogrp_nobound
      exact hPost arenaBs _ m2 rfl (vmStateOk_set_reg_pc hstOrig hfn hdstOk hs1Lt hpc1Lt)
        (hm_sep3_rw (by change ((vmWords.set _ _).set _ (BitVec.ofNat 64 st.pc + 1)) = _
                        rw [hpc1Eq]; rfl) hm2)
    · -- op ∈ 3..16 (`binOp`), `dst >= cur_nr`
      unfold stepInstr at hPost
      simp only [opKind_eq_binOp (step_op_ge3 hopEq ‹_› ‹_› ‹_›)
          (bv64_le_const 16 hopEq (by decide) ‹_›),
        nat_ble_false_of_le (bv64_ge_of_toNat hnrNat hdstEq ‹_›), Bool.false_and] at hPost
      exact hPost arenaBs vmWords m rfl rfl hm
    · -- op ∈ 3..16 (`binOp`), `src1 >= cur_nr`
      unfold stepInstr at hPost
      simp only [opKind_eq_binOp (step_op_ge3 hopEq ‹_› ‹_› ‹_›)
          (bv64_le_const 16 hopEq (by decide) ‹_›),
        nat_ble_false_of_le (bv64_ge_of_toNat hnrNat hsrc1Eq ‹_›),
        Bool.and_false, Bool.false_and] at hPost
      exact hPost arenaBs vmWords m rfl rfl hm
    · -- op ∈ 3..16 (`binOp`), `src2 >= cur_nr`
      unfold stepInstr at hPost
      simp only [opKind_eq_binOp (step_op_ge3 hopEq ‹_› ‹_› ‹_›)
          (bv64_le_const 16 hopEq (by decide) ‹_›),
        nat_ble_false_of_le (bv64_ge_of_toNat hnrNat hsrc2Eq ‹_›), Bool.and_false] at hPost
      exact hPost arenaBs vmWords m rfl rfl hm
    · -- op ∈ 3..16 (`binOp`), valid
      have hdstOk := bv64_lt_of_not_toNat hnrNat hdstEq ‹_›
      have hs1Ok := bv64_lt_of_not_toNat hnrNat hsrc1Eq ‹_›
      have hs2Ok := bv64_lt_of_not_toNat hnrNat hsrc2Eq ‹_›
      obtain ⟨haLt, haMem⟩ := hrb.2.2 ins.src1 hs1Ok
      obtain ⟨hbLt, hbMem⟩ := hrb.2.2 ins.src2 hs2Ok
      unfold stepInstr at hPost
      simp only [opKind_eq_binOp (step_op_ge3 hopEq ‹_› ‹_› ‹_›)
          (bv64_le_const 16 hopEq (by decide) ‹_›),
        Nat.ble_eq.mpr (show ins.dst + 1 ≤ fn.numRegs by omega),
        Nat.ble_eq.mpr (show ins.src1 + 1 ≤ fn.numRegs by omega),
        Nat.ble_eq.mpr (show ins.src2 + 1 ≤ fn.numRegs by omega),
        Bool.and_self, ↓reduceIte, Nat.mod_eq_of_lt haLt, Nat.mod_eq_of_lt hbLt] at hPost
      refine wp_load_vm_sep3 (rbase + ins.src1) hrPtrS1
        (by dsimp only [rbase, vmHeaderWords, vmFrameWords]; omega) hm fun av hav => ?_
      rw [haMem] at hav; subst hav; c0_hfast_nogrp_nobound
      refine wp_load_vm_sep3 (rbase + ins.src2) hrPtrS2
        (by dsimp only [rbase, vmHeaderWords, vmFrameWords]; omega) hm fun bv hbv => ?_
      rw [hbMem] at hbv; subst hbv; c0_hfast_nogrp_nobound
      refine wp_call_eval_binop hBin ins.op (nthNat st.regs ins.src1) (nthNat st.regs ins.src2)
        hopEq (by change (BitVec.ofNat 64 _).toNat = _
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haLt])
        (by change (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbLt])
        fun res hres => ?_
      subst hres
      refine wp_store_vm_sep3 (rbase + ins.dst) hrPtrDst
        (by dsimp only [rbase, vmHeaderWords, vmFrameWords]; omega) hm fun m1 hm1 => ?_
      c0_hfast_nogrp_nobound
      refine wp_store_vm_sep3 3 rfl (by simp; omega) hm1 fun m2 hm2 => ?_
      c0_hfast_nogrp_nobound
      exact hPost arenaBs _ m2 rfl
        (vmStateOk_set_reg_pc hstOrig hfn hdstOk (evalBinOp_lt_u64Mod ins.op _ _ haLt) hpc1Lt)
        (hm_sep3_rw (by change ((vmWords.set _ _).set _ (BitVec.ofNat 64 st.pc + 1)) = _
                        rw [hpc1Eq]; rfl) hm2)
    · -- op ∈ 17..19 (`load`), `dst >= cur_nr`
      unfold stepInstr at hPost
      simp only [opKind_eq_load (bv64_gt_const 16 hopEq (by decide) ‹_›)
          (bv64_le_const 19 hopEq (by decide) ‹_›),
        nat_ble_false_of_le (bv64_ge_of_toNat hnrNat hdstEq ‹_›), Bool.false_and] at hPost
      exact hPost arenaBs vmWords m rfl rfl hm
    · -- op ∈ 17..19 (`load`), `src1 >= cur_nr`
      unfold stepInstr at hPost
      simp only [opKind_eq_load (bv64_gt_const 16 hopEq (by decide) ‹_›)
          (bv64_le_const 19 hopEq (by decide) ‹_›),
        nat_ble_false_of_le (bv64_ge_of_toNat hnrNat hsrc1Eq ‹_›), Bool.and_false] at hPost
      exact hPost arenaBs vmWords m rfl rfl hm
    · -- op ∈ 17..19 (`load`), valid regs
      have hdstOk := bv64_lt_of_not_toNat hnrNat hdstEq ‹_›
      have hs1Ok := bv64_lt_of_not_toNat hnrNat hsrc1Eq ‹_›
      obtain ⟨haddrLt, haddrMem⟩ := hrb.2.2 ins.src1 hs1Ok
      have hmwLe8 := memOpWidth_le8 ins.op
      have hmwNat : (BitVec.ofNat 64 (memOpWidth ins.op)).toNat = memOpWidth ins.op := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have haddrNat : (BitVec.ofNat 64 (nthNat st.regs ins.src1)).toNat =
          nthNat st.regs ins.src1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddrLt]
      unfold stepInstr at hPost
      simp only [opKind_eq_load (bv64_gt_const 16 hopEq (by decide) ‹_›)
          (bv64_le_const 19 hopEq (by decide) ‹_›),
        Nat.ble_eq.mpr (show ins.dst + 1 ≤ fn.numRegs by omega),
        Nat.ble_eq.mpr (show ins.src1 + 1 ≤ fn.numRegs by omega),
        Bool.and_self, ↓reduceIte, Nat.mod_eq_of_lt haddrLt, hstMemLen] at hPost
      refine wp_call_mem_width hMw ins.op hopEq fun width hwidth => ?_
      subst hwidth; c0_hfast_nogrp_nobound
      refine wp_load_vm_sep3 (rbase + ins.src1) hrPtrS1
        (by dsimp only [rbase, vmHeaderWords, vmFrameWords]; omega) hm fun addrV haddrV => ?_
      rw [haddrMem] at haddrV; subst haddrV; c0_hfast_nogrp_nobound
      · rw [inBounds_c0_gt_len harenaLen hmwNat ‹_›] at hPost
        exact hPost arenaBs vmWords m rfl rfl hm
      · rw [inBounds_c0_gt_sub harenaLen hmwNat haddrNat ‹_› ‹_›] at hPost
        exact hPost arenaBs vmWords m rfl rfl hm
      · obtain ⟨hib, hbd⟩ := inBounds_c0_ok harenaLen hmwNat haddrNat ‹_› ‹_›
        simp only [hib, ↓reduceIte] at hPost
        refine wp_call_load_le_gen hLoad arenaBs
          (Eq (progBs.At modPtr) ⋆ array64 vmPtr vmWords ⋆ R) arenaPtr (nthNat st.regs ins.src1)
          (memOpWidth ins.op) rfl haddrNat hmwNat hfitArena hmwLe8 hbd
          (by framecalc using hm) fun lv hlv => ?_
        rw [hmemEq] at hlv; subst hlv
        refine wp_store_vm_sep3 (rbase + ins.dst) hrPtrDst
          (by dsimp only [rbase, vmHeaderWords, vmFrameWords]; omega) hm fun m1 hm1 => ?_
        c0_hfast_nogrp_nobound
        refine wp_store_vm_sep3 3 rfl (by simp; omega) hm1 fun m2 hm2 => ?_
        c0_hfast_nogrp_nobound
        exact hPost arenaBs _ m2 rfl
          (vmStateOk_set_reg_pc hstOrig hfn hdstOk
            (loadLE_lt_u64Mod (mem := st.mem) (addr := nthNat st.regs ins.src1) hmwLe8) hpc1Lt)
          (hm_sep3_rw (by change ((vmWords.set _ _).set _ (BitVec.ofNat 64 st.pc + 1)) = _
                          rw [hpc1Eq]; rfl) hm2)
    · -- op ∈ 20..22 (`store`), `src1 >= cur_nr`
      unfold stepInstr at hPost
      simp only [opKind_eq_store (bv64_gt_const 19 hopEq (by decide) ‹_›)
          (bv64_le_const 22 hopEq (by decide) ‹_›),
        nat_ble_false_of_le (bv64_ge_of_toNat hnrNat hsrc1Eq ‹_›), Bool.false_and] at hPost
      exact hPost arenaBs vmWords m rfl rfl hm
    · -- op ∈ 20..22 (`store`), `src2 >= cur_nr`
      unfold stepInstr at hPost
      simp only [opKind_eq_store (bv64_gt_const 19 hopEq (by decide) ‹_›)
          (bv64_le_const 22 hopEq (by decide) ‹_›),
        nat_ble_false_of_le (bv64_ge_of_toNat hnrNat hsrc2Eq ‹_›), Bool.and_false] at hPost
      exact hPost arenaBs vmWords m rfl rfl hm
    · -- op ∈ 20..22 (`store`), valid regs
      have hs1Ok := bv64_lt_of_not_toNat hnrNat hsrc1Eq ‹_›
      have hs2Ok := bv64_lt_of_not_toNat hnrNat hsrc2Eq ‹_›
      obtain ⟨haddrLt, haddrMem⟩ := hrb.2.2 ins.src1 hs1Ok
      obtain ⟨hvalLt, hvalMem⟩ := hrb.2.2 ins.src2 hs2Ok
      have hmwLe8 := memOpWidth_le8 ins.op
      have hmwNat : (BitVec.ofNat 64 (memOpWidth ins.op)).toNat = memOpWidth ins.op := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have haddrNat : (BitVec.ofNat 64 (nthNat st.regs ins.src1)).toNat =
          nthNat st.regs ins.src1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddrLt]
      have hvalNat : (BitVec.ofNat 64 (nthNat st.regs ins.src2)).toNat =
          nthNat st.regs ins.src2 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvalLt]
      unfold stepInstr at hPost
      simp only [opKind_eq_store (bv64_gt_const 19 hopEq (by decide) ‹_›)
          (bv64_le_const 22 hopEq (by decide) ‹_›),
        Nat.ble_eq.mpr (show ins.src1 + 1 ≤ fn.numRegs by omega),
        Nat.ble_eq.mpr (show ins.src2 + 1 ≤ fn.numRegs by omega), Bool.and_self, ↓reduceIte,
        Nat.mod_eq_of_lt haddrLt, Nat.mod_eq_of_lt hvalLt, hstMemLen] at hPost
      refine wp_call_mem_width hMw ins.op hopEq fun width hwidth => ?_
      subst hwidth; c0_hfast_nogrp_nobound
      refine wp_load_vm_sep3 (rbase + ins.src1) hrPtrS1
        (by dsimp only [rbase, vmHeaderWords, vmFrameWords]; omega) hm fun addrV haddrV => ?_
      rw [haddrMem] at haddrV; subst haddrV; c0_hfast_nogrp_nobound
      refine wp_load_vm_sep3 (rbase + ins.src2) hrPtrS2
        (by dsimp only [rbase, vmHeaderWords, vmFrameWords]; omega) hm fun valV hvalV => ?_
      rw [hvalMem] at hvalV; subst hvalV; c0_hfast_nogrp_nobound
      · rw [inBounds_c0_gt_len harenaLen hmwNat ‹_›] at hPost
        exact hPost arenaBs vmWords m rfl rfl hm
      · rw [inBounds_c0_gt_sub harenaLen hmwNat haddrNat ‹_› ‹_›] at hPost
        exact hPost arenaBs vmWords m rfl rfl hm
      · obtain ⟨hib, hbd⟩ := inBounds_c0_ok harenaLen hmwNat haddrNat ‹_› ‹_›
        simp only [hib, ↓reduceIte] at hPost
        refine wp_call_store_le_arena hStore progBs arenaBs vmWords R modPtr arenaPtr vmPtr
          (nthNat st.regs ins.src1) (nthNat st.regs ins.src2) (memOpWidth ins.op)
          rfl haddrNat hvalNat hmwNat hfitArena hmwLe8 hbd hm
          fun arenaBs' m1 hlen' hstEq hm1 => ?_
        rw [hmemEq] at hstEq; c0_hfast_nogrp_nobound
        refine wp_store_vm_sep3 3 rfl (by omega) hm1 fun m2 hm2 => ?_
        c0_hfast_nogrp_nobound
        exact hPost arenaBs' _ m2 hlen' (vmStateOk_set_arena_pc hstOrig hstEq hpc1Lt)
          (hm_sep3_rw (by change vmWords.set _ (BitVec.ofNat 64 st.pc + 1) = _
                          rw [hpc1Eq]) hm2)
    · -- op == 23 (`jmp`), stuck
      unfold stepInstr at hPost
      simp only [opKind_eq_jmp (bv64_eq_const 23 hopEq (by decide) ‹_›),
        nat_ble_false_of_le (bv64_ge_of_toNat hclNat himmEq ‹_›)] at hPost
      exact hPost arenaBs vmWords m rfl rfl hm
    · -- op == 23 (`jmp`), valid
      have himmOk := bv64_lt_of_not_toNat hclNat himmEq ‹_›
      unfold stepInstr at hPost
      simp only [opKind_eq_jmp (bv64_eq_const 23 hopEq (by decide) ‹_›),
        Nat.ble_eq.mpr (show ins.imm + 1 ≤ fn.code.length by omega), ↓reduceIte] at hPost
      refine wp_store_vm_sep3 3 rfl (by omega) hm fun m1 hm1 => ?_
      c0_hfast_nogrp_nobound
      exact hPost arenaBs _ m1 rfl
        (vmStateOk_set_pc hstOrig (by dsimp only [u32Mod, u64Mod] at *; omega))
        (hm_sep3_rw (by change vmWords.set _ (w >>> 32) = _; rw [himmBv]) hm1)
    · -- op == 24 (`jnz`), `src1 >= cur_nr`
      unfold stepInstr at hPost
      simp only [opKind_eq_jnz (bv64_eq_const 24 hopEq (by decide) ‹_›),
        nat_ble_false_of_le (bv64_ge_of_toNat hnrNat hsrc1Eq ‹_›), Bool.false_and] at hPost
      exact hPost arenaBs vmWords m rfl rfl hm
    · -- op == 24 (`jnz`), `imm >= code_len`
      unfold stepInstr at hPost
      simp only [opKind_eq_jnz (bv64_eq_const 24 hopEq (by decide) ‹_›),
        nat_ble_false_of_le (bv64_ge_of_toNat hclNat himmEq ‹_›), Bool.and_false] at hPost
      exact hPost arenaBs vmWords m rfl rfl hm
    · -- op == 24 (`jnz`), valid
      have hs1Ok := bv64_lt_of_not_toNat hnrNat hsrc1Eq ‹_›
      have himmOk := bv64_lt_of_not_toNat hclNat himmEq ‹_›
      obtain ⟨hcLt, hcMem⟩ := hrb.2.2 ins.src1 hs1Ok
      unfold stepInstr at hPost
      simp only [opKind_eq_jnz (bv64_eq_const 24 hopEq (by decide) ‹_›),
        Nat.ble_eq.mpr (show ins.src1 + 1 ≤ fn.numRegs by omega),
        Nat.ble_eq.mpr (show ins.imm + 1 ≤ fn.code.length by omega),
        Bool.and_self, ↓reduceIte, Nat.mod_eq_of_lt hcLt] at hPost
      let nextPc := if Nat.beq (nthNat st.regs ins.src1) 0 then st.pc + 1 else ins.imm
      let PJoin : Tup Val [] → Mem 64 → Prop := fun () m' =>
        ∃ vmWords', VmStateOk m0 vmWords' arenaBs { st with pc := nextPc } ∧
          (Eq (progBs.At modPtr) ⋆ Eq (arenaBs.At arenaPtr) ⋆ array64 vmPtr vmWords' ⋆ R) m'
      refine wp_join_group PJoin (fun _ () m' hJ => ?_) (fun _ hJ => ?_)
      · rcases hJ with ⟨vmWords', hst', hm'⟩
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        exact hPost arenaBs vmWords' m' rfl hst' hm'
      · c0_hfast_nogrp_nobound
        refine wp_load_vm_sep3 (rbase + ins.src1) hrPtrS1
          (by dsimp only [rbase, vmHeaderWords, vmFrameWords]; omega) hm fun cv hcv => ?_
        rw [hcMem] at hcv; subst hcv; c0_hfast_nogrp_nobound
        · have hc0 := bv64_eq_const 0
            (show (BitVec.ofNat 64 (nthNat st.regs ins.src1)).toNat = nthNat st.regs ins.src1 by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcLt]) (by decide) ‹_›
          refine wp_store_vm_sep3 3 rfl (by omega) hm fun m1 hm1 => ?_
          c0_hfast_nogrp_nobound; apply hJ; dsimp only [PJoin]
          rw [show nextPc = st.pc + 1 by simp [nextPc, hc0]]
          exact ⟨_, vmStateOk_set_pc hstOrig hpc1Lt,
            hm_sep3_rw (by change vmWords.set _ (BitVec.ofNat 64 st.pc + 1) = _; rw [hpc1Eq]) hm1⟩
        · have hcNe0 := bv64_ne_const 0
            (show (BitVec.ofNat 64 (nthNat st.regs ins.src1)).toNat = nthNat st.regs ins.src1 by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcLt]) (by decide) ‹_›
          refine wp_store_vm_sep3 3 rfl (by omega) hm fun m1 hm1 => ?_
          c0_hfast_nogrp_nobound; apply hJ; dsimp only [PJoin]
          have hbeq : Nat.beq (nthNat st.regs ins.src1) 0 = false := by
            cases hc : Nat.beq (nthNat st.regs ins.src1) 0 with
            | false => rfl | true => exact absurd (Nat.beq_eq.mp hc) hcNe0
          rw [show nextPc = ins.imm by simp [nextPc, hbeq]]
          exact ⟨_, vmStateOk_set_pc hstOrig (by dsimp only [u32Mod, u64Mod] at *; omega),
            hm_sep3_rw (by change vmWords.set _ (w >>> 32) = _; rw [himmBv]) hm1⟩
    · -- op == 25 (`call`)
      exact step_call_dispatch hCall hv hnfBv hmdBv hstOrig hfn hins
        (opKind_eq_call (bv64_eq_const 25 hopEq (by decide) ‹_›)) hdecW hm hPost
    · -- op == 26 (`ret`)
      exact step_ret_dispatch hRet hv.2.2 hstOrig hfn hins
        (opKind_eq_ret (bv64_eq_const 26 hopEq (by decide) ‹_›)) hsrc1Bv hsrc1Lt256 hm hPost
    · -- op == 27 (`checkMem`), `src1 >= cur_nr`
      unfold stepInstr at hPost
      simp only [opKind_eq_checkMem (bv64_eq_const 27 hopEq (by decide) ‹_›),
        nat_ble_false_of_le (bv64_ge_of_toNat hnrNat hsrc1Eq ‹_›), Bool.false_and] at hPost
      exact hPost arenaBs vmWords m rfl rfl hm
    · -- op == 27 (`checkMem`), valid reg
      have hs1Ok := bv64_lt_of_not_toNat hnrNat hsrc1Eq ‹_›
      obtain ⟨haddrLt, haddrMem⟩ := hrb.2.2 ins.src1 hs1Ok
      have haddrNat : (BitVec.ofNat 64 (nthNat st.regs ins.src1)).toNat =
          nthNat st.regs ins.src1 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddrLt]
      unfold stepInstr at hPost
      simp only [opKind_eq_checkMem (bv64_eq_const 27 hopEq (by decide) ‹_›),
        Nat.ble_eq.mpr (show ins.src1 + 1 ≤ fn.numRegs by omega),
        Bool.true_and, Nat.mod_eq_of_lt haddrLt, hstMemLen] at hPost
      refine wp_load_vm_sep3 (rbase + ins.src1) hrPtrS1
        (by dsimp only [rbase, vmHeaderWords, vmFrameWords]; omega) hm fun addrV haddrV => ?_
      rw [haddrMem] at haddrV; subst haddrV; c0_hfast_nogrp_nobound
      · rw [inBounds_c0_gt_len harenaLen himmEq ‹_›] at hPost
        exact hPost arenaBs vmWords m rfl rfl hm
      · rw [inBounds_c0_gt_sub harenaLen himmEq haddrNat ‹_› ‹_›] at hPost
        exact hPost arenaBs vmWords m rfl rfl hm
      · obtain ⟨hib, _⟩ := inBounds_c0_ok harenaLen himmEq haddrNat ‹_› ‹_›
        simp only [hib, ↓reduceIte] at hPost
        refine wp_store_vm_sep3 3 rfl (by omega) hm fun m1 hm1 => ?_
        c0_hfast_nogrp_nobound
        exact hPost arenaBs _ m1 rfl (vmStateOk_set_pc hstOrig hpc1Lt)
          (hm_sep3_rw (by change vmWords.set _ (BitVec.ofNat 64 st.pc + 1) = _
                          rw [hpc1Eq]) hm1)
    · -- op == 28 (`checkDepth`), stuck
      have hge := bv64_ge_of_toNat hmdNat hdepNat ‹_›
      have hrem0 : st.remDepth = 0 := by omega
      unfold stepInstr at hPost
      rw [opKind_eq_checkDepth (bv64_eq_const 28 hopEq (by decide) ‹_›), hrem0] at hPost
      exact hPost arenaBs vmWords m rfl rfl hm
    · -- op == 28 (`checkDepth`), valid
      have hdepLt := bv64_lt_of_not_toNat hmdNat hdepNat ‹_›
      unfold stepInstr at hPost
      simp only [opKind_eq_checkDepth (bv64_eq_const 28 hopEq (by decide) ‹_›),
        Nat.ble_eq.mpr (show 1 ≤ st.remDepth by omega), ↓reduceIte] at hPost
      refine wp_store_vm_sep3 3 rfl (by omega) hm fun m1 hm1 => ?_
      c0_hfast_nogrp_nobound
      exact hPost arenaBs _ m1 rfl (vmStateOk_set_pc hstOrig hpc1Lt)
        (hm_sep3_rw (by change vmWords.set _ (BitVec.ofNat 64 st.pc + 1) = _; rw [hpc1Eq]) hm1)
    · -- op >= 29 (`trap` / `bad`) -> stuck
      rw [stepInstr_stuck_ge29 (step_op_ge29 hopEq ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)] at hPost
      exact hPost arenaBs vmWords m rfl rfl hm

end

end LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
