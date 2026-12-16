/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.WPGen
public import LeanQbe.T.Rodata
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.WPGenLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared FrameCalc V2.9 Helpers for `Proofs.Crypto.Mem` (`Proofs.Crypto.Mem.Basic`)

Shared loop induction, byte/BitVec arithmetic, slice-update, and `ObsSem.ct` leakage definitions
for the `6` functions in `Src.Crypto.Mem` (`<= std3`, zero `public section`, `framecalc.check`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Loop Combinators & `ObsSem.ct` Head Equalities -/

public theorem wpRoInd_loop_group {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Nat → Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ (J : Cont ts) n xs ml,
      (∀ n' ys ml', n' < n → Inv n' ys ml' → J ys ml') →
      Inv n xs ml → wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml)
    (hentry : ∀ J : Cont ts, (∀ n xs ml, Inv n xs ml → J xs ml) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  have hc1 : ∀ xs ml, wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml → J xs ml := by
    generalize hb : bodies (J, ()) = bs at hc ⊢; cases bs with | cons _ _ => exact hc.1
  refine hentry J (fun n => ?_)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs ml hi; exact hc1 xs ml (hbody J n xs ml (fun n' ys ml' h => ih n' h ys ml') hi)

public theorem wpRoInd_loop_inv {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop) (μ : Tup Val ts → Mem 64 → Nat)
    (hentry : ∀ J : Cont ts, (∀ xs ml, Inv xs ml → J xs ml) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs ml, Inv xs ml →
      (∀ ys ml', μ ys ml' < μ xs ml → Inv ys ml' → J ys ml') →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m :=
  wpRoInd_loop_group (fun n xs ml => μ xs ml = n ∧ Inv xs ml)
    (fun J _ xs ml ih ⟨hμ, hi⟩ => hbody J xs ml hi fun ys ml' hlt hi' =>
      ih (μ ys ml') ys ml' (hμ ▸ hlt) ⟨rfl, hi'⟩)
    (fun J hJ => hentry J fun xs ml hi => hJ (μ xs ml) xs ml ⟨rfl, hi⟩)

public theorem wpGenRo_ct_let_eq {ro : RoState} {Γ : WpEnvG LeakTrace}
    {Ψ : CodeSpecEnvG LeakTrace} {rs : List Ty} {t : Ty} {ts : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (op : Op Val (t :: ts)) (k : Tup Val (t :: ts) → Expr Val (ContG LeakTrace) rs)
    (m : Mem 64) (tr : LeakTrace) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.let_ op k) m tr =
      op.wp (fun vs => OpCode.isDoitSafe op.code = true ∧
        wpGenRo ro ObsSem.ct Γ Ψ Q X (k vs) m tr) := rfl

/-! ## 2. Pure BitVec & Byte-Slice Helpers -/

public theorem bv_byte_shr_and {w : Nat} (v : BitVec w) (s : Nat) (hw : 8 ≤ w) :
    (((v >>> s) &&& BitVec.ofNat w 0xff).setWidth 8).toNat = (v.toNat / 2 ^ s) % 256 := by
  have hlt : 255 < 2 ^ w :=
    Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) hw)
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]; omega

public theorem bv_low_byte {w : Nat} (v : BitVec w) (hw : 8 ≤ w) :
    ((v &&& BitVec.ofNat w 0xff).setWidth 8).toNat = v.toNat % 256 := by
  simpa [BitVec.ushiftRight_zero, Nat.pow_zero, Nat.div_one] using bv_byte_shr_and v 0 hw

public theorem bv16_shr8_and_ff (v : BitVec 16) :
    (((v.setWidth 32).sshiftRight 8 &&& 255#32).setWidth 8).toNat = (v.toNat / 256) % 256 := by
  have hsh : (v.setWidth 32).sshiftRight 8 = v.setWidth 32 >>> 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_sshiftRight, show ¬ 32 ≤ i by omega, decide_false,
      Bool.not_false, Bool.true_and, BitVec.getLsbD_ushiftRight]
    by_cases hlt : 8 + i < 32
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, BitVec.getLsbD_of_ge (v.setWidth 32) (8 + i) (by omega),
        BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
      rw [BitVec.getLsbD_of_ge v (32 - 1) (by decide)]; rfl
  rw [hsh]
  have h := bv_byte_shr_and (v.setWidth 32) 8 (by decide)
  have hv : (v.setWidth 32).toNat = v.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]
  simpa [hv] using h

public theorem bv_step_lt {i lim : BitVec 64} (hlt : i < lim) :
    i.toNat < lim.toNat ∧ (i + 1#64).toNat = i.toNat + 1 ∧ (i + 1#64).toNat ≤ lim.toNat ∧
    lim.toNat - (i + 1#64).toNat < lim.toNat - i.toNat := by
  have hlim := lim.isLt; rw [BitVec.lt_def] at hlt
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hlt, hi1, by rw [hi1]; omega, by rw [hi1]; omega⟩

public theorem bv_eq_of_le_not_lt {i lim : BitVec 64} (hle : i.toNat ≤ lim.toNat)
    (hnlt : ¬ (i < lim)) : i.toNat = lim.toNat := by
  rw [BitVec.lt_def] at hnlt; omega

public theorem bv64_add_sext1_toNat {i n : BitVec 64} (hlt : i.toNat < n.toNat) :
    (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
  have hn := n.isLt
  have h1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
  rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem drop_take_1_getElem {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    (xs.drop i).take 1 = [xs[i]] := by
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]

public theorem sep_eq_target {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (bs₁.At p) ⋆ R) m) (heq : bs₁ = bs₂) :
    (Eq (bs₂.At p) ⋆ R) m := heq ▸ hm

public theorem splice_1_prefix (pfx rest : List UInt8) (b : UInt8) :
    let cur := pfx ++ rest
    cur.take pfx.length ++ [b] ++ cur.drop (pfx.length + 1) = (pfx ++ [b]) ++ rest.drop 1 := by
  intro cur; rw [List.take_left' rfl]
  have hdp : cur.drop (pfx.length + 1) = rest.drop 1 := by
    dsimp only [cur]; rw [← List.drop_drop, List.drop_left' rfl]
  rw [hdp, List.append_assoc]

public theorem list_take_succ_splice (dst src : List UInt8) (i : Nat)
    (hi : i < src.length) (hfit : src.length = dst.length) :
    let cur := src.take i ++ dst.drop i
    cur.take i ++ [src[i]] ++ cur.drop (i + 1) = src.take (i + 1) ++ dst.drop (i + 1) := by
  intro cur; have hsp := splice_1_prefix (src.take i) (dst.drop i) (src[i]'hi)
  rw [List.length_take_of_le (by omega), List.drop_drop] at hsp
  rw [List.take_succ_eq_append_getElem hi]; exact hsp

public theorem list_rep_zero_splice (dst : List UInt8) (i : Nat) :
    let cur := List.replicate i (0 : UInt8) ++ dst.drop i
    cur.take i ++ [0] ++ cur.drop (i + 1) = List.replicate (i + 1) 0 ++ dst.drop (i + 1) := by
  intro cur; have hsp := splice_1_prefix (List.replicate i (0 : UInt8)) (dst.drop i) 0
  rw [List.length_replicate, List.drop_drop, ← List.replicate_succ'] at hsp; exact hsp

public theorem list_map_splice (f : UInt8 → UInt8) (bs : List UInt8) (i : Nat)
    (hi : i < bs.length) :
    let cur := (bs.take i).map f ++ bs.drop i
    cur.take i ++ [f (bs[i]'hi)] ++ cur.drop (i + 1) =
      (bs.take (i + 1)).map f ++ bs.drop (i + 1) := by
  intro cur; have hsp := splice_1_prefix ((bs.take i).map f) (bs.drop i) (f (bs[i]'hi))
  rw [List.length_map, List.length_take_of_le (by omega), List.drop_drop] at hsp
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton]; exact hsp

public theorem write_step_append (buf pfx : List UInt8) (pos : Nat) (b : BitVec 8)
    (h : pos + pfx.length + 1 ≤ buf.length) :
    let cur := buf.take pos ++ pfx ++ buf.drop (pos + pfx.length)
    cur.take (pos + pfx.length) ++ Int.toBytes 1 b.toInt ++ cur.drop (pos + pfx.length + 1) =
      buf.take pos ++ (pfx ++ [UInt8.ofNat b.toNat]) ++ buf.drop (pos + pfx.length + 1) := by
  intro cur
  have hlen : (buf.take pos ++ pfx).length = pos + pfx.length := by
    rw [List.length_append, List.length_take_of_le (by omega)]
  have hdp : cur.drop (pos + pfx.length + 1) = buf.drop (pos + pfx.length + 1) := by
    dsimp only [cur]; rw [← List.drop_drop, List.drop_left' hlen, List.drop_drop]
  rw [List.take_left' hlen, toBytes_1_bv8, hdp]; simp only [List.append_assoc]

public theorem write_next {buf cur pfx : List UInt8} {pos k : Nat} (b : BitVec 8)
    (hcur : cur = buf.take pos ++ pfx ++ buf.drop (pos + k))
    (hp : pfx.length = k) (hfit : pos + k + 1 ≤ buf.length) :
    cur.take (pos + k) ++ Int.toBytes 1 b.toInt ++ cur.drop (pos + (k + 1)) =
      buf.take pos ++ (pfx ++ [UInt8.ofNat b.toNat]) ++ buf.drop (pos + (k + 1)) := by
  subst hcur hp; exact write_step_append buf pfx pos b hfit

public theorem write_2_eq (buf : List UInt8) (pos : Nat) (b0 b1 : BitVec 8)
    (h : pos + 2 ≤ buf.length) :
    let pk1 := buf.take pos ++ Int.toBytes 1 b0.toInt ++ buf.drop (pos + 1)
    pk1.take (pos + 1) ++ Int.toBytes 1 b1.toInt ++ pk1.drop (pos + 2) =
      buf.take pos ++ [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat] ++ buf.drop (pos + 2) := by
  intro pk1; exact write_next (pfx := [UInt8.ofNat b0.toNat]) b1
    (by change _ ++ Int.toBytes 1 b0.toInt ++ _ = _; rw [toBytes_1_bv8]) rfl h

public theorem write_8_eq (buf : List UInt8) (pos : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (h : pos + 8 ≤ buf.length) :
    let pk1 := buf.take pos ++ Int.toBytes 1 b0.toInt ++ buf.drop (pos + 1)
    let pk2 := pk1.take (pos + 1) ++ Int.toBytes 1 b1.toInt ++ pk1.drop (pos + 2)
    let pk3 := pk2.take (pos + 2) ++ Int.toBytes 1 b2.toInt ++ pk2.drop (pos + 3)
    let pk4 := pk3.take (pos + 3) ++ Int.toBytes 1 b3.toInt ++ pk3.drop (pos + 4)
    let pk5 := pk4.take (pos + 4) ++ Int.toBytes 1 b4.toInt ++ pk4.drop (pos + 5)
    let pk6 := pk5.take (pos + 5) ++ Int.toBytes 1 b5.toInt ++ pk5.drop (pos + 6)
    let pk7 := pk6.take (pos + 6) ++ Int.toBytes 1 b6.toInt ++ pk6.drop (pos + 7)
    pk7.take (pos + 7) ++ Int.toBytes 1 b7.toInt ++ pk7.drop (pos + 8) =
      buf.take pos ++ [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat, UInt8.ofNat b2.toNat,
        UInt8.ofNat b3.toNat, UInt8.ofNat b4.toNat, UInt8.ofNat b5.toNat,
        UInt8.ofNat b6.toNat, UInt8.ofNat b7.toNat] ++ buf.drop (pos + 8) := by
  intro pk1 pk2 pk3 pk4 pk5 pk6 pk7
  exact write_next b7 (write_next b6 (write_next b5 (write_next b4
    (write_next b3 (write_next b2 (write_2_eq buf pos b0 b1 (by omega)) rfl (by omega))
      rfl (by omega)) rfl (by omega)) rfl (by omega)) rfl (by omega)) rfl h

public theorem list_set_split : ∀ (bs : List UInt8) (i : Nat) (b' : UInt8),
    i < bs.length → bs.set i b' = bs.take i ++ ([b'] ++ bs.drop (i + 1))
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | x :: xs, i + 1, b', hi => by
    simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (list_set_split xs i b' (Nat.lt_of_succ_lt_succ hi))

public theorem list_prefix_map_step (f : UInt8 → UInt8) (bs : List UInt8) {i : Nat}
    (hi : i < bs.length) :
    ((bs.take i).map f ++ bs.drop i).set i (f (bs[i]'hi)) =
      (bs.take (i + 1)).map f ++ bs.drop (i + 1) := by
  have hml : ((bs.take i).map f).length = i := by
    rw [List.length_map, List.length_take_of_le (by omega)]
  have hcur : ((bs.take i).map f ++ bs.drop i).length = bs.length := by
    rw [List.length_append, hml, List.length_drop]; omega
  rw [list_set_split _ i _ (hcur ▸ hi), List.take_left' hml,
    show ((bs.take i).map f ++ bs.drop i).drop (i + 1) = bs.drop (i + 1) by
      rw [← List.drop_drop, List.drop_left' hml, List.drop_drop],
    List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton,
    List.append_assoc, List.singleton_append]

public theorem load_byte_bytesReadable (ro : RoState) (m : Mem 64) (p : BitVec 64)
    (bs : List UInt8) (i : Nat) (hi : i < bs.length) (hmax : bs.length < 2 ^ 64)
    (hr : BytesReadable ro m p bs) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec := by
  rcases hr with ⟨R, hm⟩ | ⟨hdisj, R_ro, hro⟩
  · exact load_byte_off_ro ro p bs bs.length i R m rfl hi hmax hm
  · exact load_byte_off_ro_mem ro p bs bs.length i R_ro m hdisj rfl hi hmax hro

/-! ## 3. Constant-Time Arithmetic Lemmas & Leakage Traces -/

public theorem ct_nz_mask_spec (keep : BitVec 64) :
    BitVec.setWidth 8 ((0#64 - ((keep ||| (0#64 - keep)) >>> 63)) &&& 255#64) =
      if keep = 0#64 then 0#8 else 0xff#8 := by
  rw [bv64_ct_nz_indicator keep]; by_cases hk : keep = 0#64 <;> simp [hk] <;> decide

public theorem ct_isZero64_spec (diff : BitVec 64) :
    (1#64 ^^^ ((diff ||| (0#64 - diff)) >>> 63)) = if diff = 0#64 then 1#64 else 0#64 := by
  rw [bv64_ct_nz_indicator diff]; by_cases hd : diff = 0#64 <;> simp [hd] <;> decide

public theorem bv_or_zero_iff (x y : BitVec 64) : (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  constructor
  · intro h; constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      have h0 := congrArg (·.getLsbD i) h <;> simp at h0 ⊢
    · exact h0.1
    · exact h0.2
  · rintro ⟨rfl, rfl⟩; rfl

public theorem diff_byte_zero_iff (a b : UInt8) :
    BitVec.signExtend 64 (BitVec.setWidth 32 a.toBitVec ^^^ BitVec.setWidth 32 b.toBitVec) =
      0#64 ↔ a = b := by
  constructor
  · intro h; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi8
    have h0 := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_signExtend, show i < 64 by omega, BitVec.getLsbD_xor,
      BitVec.getLsbD_setWidth, show i < 32 by omega, show (0#64).getLsbD i = false by simp] at h0
    cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;> simp_all
  · rintro rfl; simp

public theorem bv8_and_ff_eq :
    ∀ b8 : BitVec 8, (BitVec.setWidth 32 b8 &&& BitVec.setWidth 32 0xff#8).setWidth 8 = b8 := by
  decide

public theorem map_if_keep_eq (keep : BitVec 64) (buf : List UInt8) :
    buf.map (fun b => if keep = 0#64 then (0 : UInt8) else b) =
      if keep = 0#64 then List.replicate buf.length 0 else buf := by
  by_cases hk : keep = 0#64
  · simp only [hk, ↓reduceIte]
    induction buf with | nil => rfl | cons _ _ ih => simp [List.replicate_succ, ih]
  · simp [hk]

/-- Exact DOIT leakage delta of `bssl_memzero_u8(dst, n)` (`n` byte stores). -/
@[expose] public def memzeroLeak (dstPtr : BitVec 64) (n : Nat) : LeakTrace :=
  (List.range n).flatMap (fun k => [.branch true, .store i8 (dstPtr + BitVec.ofNat 64 k)]) ++
    [.branch false]

/-- Exact DOIT leakage delta of `bssl_memcpy_u8(dst, src, n)` (`n` byte load/store pairs). -/
@[expose] public def memcpyLeak (dstPtr srcPtr : BitVec 64) (n : Nat) : LeakTrace :=
  (List.range n).flatMap (fun k =>
    [.branch true, .load i8 (srcPtr + BitVec.ofNat 64 k),
     .store i8 (dstPtr + BitVec.ofNat 64 k)]) ++ [.branch false]

/-- Exact DOIT leakage delta of `bssl_store_u64_be(p, v)` (`8` byte stores). -/
@[expose] public def storeU64BeLeak (p : BitVec 64) : LeakTrace :=
  [.store i8 (p + 0#64), .store i8 (p + 1#64), .store i8 (p + 2#64), .store i8 (p + 3#64),
   .store i8 (p + 4#64), .store i8 (p + 5#64), .store i8 (p + 6#64), .store i8 (p + 7#64)]

#assert_std3 wpRoInd_loop_group
#assert_std3 wpRoInd_loop_inv
#assert_std3 wpGenRo_ct_let_eq
#assert_std3 bv_byte_shr_and
#assert_std3 bv_low_byte
#assert_std3 bv16_shr8_and_ff
#assert_std3 bv_step_lt
#assert_std3 bv_eq_of_le_not_lt
#assert_std3 bv64_add_sext1_toNat
#assert_std3 drop_take_1_getElem
#assert_std3 sep_eq_target
#assert_std3 splice_1_prefix
#assert_std3 list_take_succ_splice
#assert_std3 list_rep_zero_splice
#assert_std3 list_map_splice
#assert_std3 write_step_append
#assert_std3 write_next
#assert_std3 write_2_eq
#assert_std3 write_8_eq
#assert_std3 list_set_split
#assert_std3 list_prefix_map_step
#assert_std3 load_byte_bytesReadable
#assert_std3 ct_nz_mask_spec
#assert_std3 ct_isZero64_spec
#assert_std3 bv_or_zero_iff
#assert_std3 diff_byte_zero_iff
#assert_std3 bv8_and_ff_eq
#assert_std3 map_if_keep_eq

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
