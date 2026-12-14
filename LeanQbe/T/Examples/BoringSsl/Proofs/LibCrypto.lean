/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.WP
public import LeanQbe.T.WPGen
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.WPGenLemmas
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Crypto.CbsCbb.Spec
public import LeanQbe.T.Examples.BoringSsl.Spec
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.LibCrypto
import LeanQbe.T.Examples.BoringSsl.Proofs.Base
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.C0StepRules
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
# FrameCalc V2.9 Functional & DOIT CT Proofs for `BoringSsl.LibCrypto` (`bssl_lc_core`)

Architecture-free (`0` ISA imports, `<= std3`, `framecalc.check true`, zero legacy sep-AC tactics)
`Func.wpRoInd` and `Func.IsCTRo` specifications for `bssl_lc_core`:
1. Byte & constant-time primitives (`bssl_memcpy_u8`, `bssl_memzero_u8` + CT,
   `bssl_ct_memeq` + CT, `bssl_ct_zero_mask` + CT, `bssl_store_u16_be`, `bssl_store_u64_be`).
2. `CBS` parsers (`init`, `get_u8`, `get_u16`, `get_u24`, `get_bytes`) tied to `BoringSsl.Spec`.
3. `CBB` builders with real child length-prefix framing (`init_fixed`, `flush`, `discard_child`,
   `add_u{8,16,24}_length_prefixed`, `add_bytes`, `add_u{8,16,24}`, `finish`) tied to
   `BoringSsl.Spec`.
4. Concrete non-vacuous witnesses (`*_nonvacuous`) and `#assert_std3` guards.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.LibCrypto

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.LibCrypto
open scoped LeanQbe.T.FC

/-! ## 0. Private FrameCalc V2.9 `wpRoInd` / `wpGenRo` & Byte Helpers -/

private theorem wpRoInd_loop_group {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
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

private theorem wpRoInd_loop_inv {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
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

private theorem wpGenRo_ct_let_eq {ro : RoState} {Γ : WpEnvG LeakTrace}
    {Ψ : CodeSpecEnvG LeakTrace} {rs : List Ty} {t : Ty} {ts : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (op : Op Val (t :: ts)) (k : Tup Val (t :: ts) → Expr Val (ContG LeakTrace) rs)
    (m : Mem 64) (tr : LeakTrace) :
    wpGenRo ro ObsSem.ct Γ Ψ Q X (.let_ op k) m tr =
      op.wp (fun vs => OpCode.isDoitSafe op.code = true ∧
        wpGenRo ro ObsSem.ct Γ Ψ Q X (k vs) m tr) := rfl

private theorem toBytes_1_bv8 (v : BitVec 8) :
    Int.toBytes 1 v.toInt = [UInt8.ofNat v.toNat] := by
  have hv : (UInt8.ofNat v.toNat).toBitVec = v := by
    apply BitVec.eq_of_toNat_eq
    rw [UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.mod_eq_of_lt v.isLt]
  have h := FC.toBytes_ofInt_ofBytes_eq 1 [UInt8.ofNat v.toNat] rfl
  rwa [show (8 * 1 : Nat) = 8 from rfl, FC.ofInt_ofBytes_singleton, hv] at h

private theorem bv_byte_shr_and {w : Nat} (v : BitVec w) (s : Nat) (hw : 8 ≤ w) :
    (((v >>> s) &&& BitVec.ofNat w 0xff).setWidth 8).toNat = (v.toNat / 2 ^ s) % 256 := by
  have hlt : 255 < 2 ^ w :=
    Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) hw)
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]; omega

private theorem bv_low_byte {w : Nat} (v : BitVec w) (hw : 8 ≤ w) :
    ((v &&& BitVec.ofNat w 0xff).setWidth 8).toNat = v.toNat % 256 := by
  simpa [BitVec.ushiftRight_zero, Nat.pow_zero, Nat.div_one] using bv_byte_shr_and v 0 hw

private theorem bv16_shr8_and_ff (v : BitVec 16) :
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

private theorem bv_step_lt {i lim : BitVec 64} (hlt : i < lim) :
    i.toNat < lim.toNat ∧ (i + 1#64).toNat = i.toNat + 1 ∧ (i + 1#64).toNat ≤ lim.toNat ∧
    lim.toNat - (i + 1#64).toNat < lim.toNat - i.toNat := by
  have hlim := lim.isLt; rw [BitVec.lt_def] at hlt
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hlt, hi1, by rw [hi1]; omega, by rw [hi1]; omega⟩

private theorem bv_eq_of_le_not_lt {i lim : BitVec 64} (hle : i.toNat ≤ lim.toNat)
    (hnlt : ¬ (i < lim)) : i.toNat = lim.toNat := by rw [BitVec.lt_def] at hnlt; omega

private theorem drop_take_1_getElem {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    (xs.drop i).take 1 = [xs[i]] := by
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]

private theorem sep_eq_target {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (bs₁.At p) ⋆ R) m) (heq : bs₁ = bs₂) :
    (Eq (bs₂.At p) ⋆ R) m := heq ▸ hm
private theorem sep_eq_target_r {A : Mem 64 → Prop} {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {m : Mem 64} (hm : (A ⋆ Eq (bs₁.At p)) m) (heq : bs₁ = bs₂) :
    (A ⋆ Eq (bs₂.At p)) m := heq ▸ hm
private theorem sep_eq_target1 {A : Mem 64 → Prop} {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (A ⋆ Eq (bs₁.At p) ⋆ R) m) (heq : bs₁ = bs₂) :
    (A ⋆ Eq (bs₂.At p) ⋆ R) m := heq ▸ hm
private theorem sep_eq_targetL2 {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {B R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (bs₁.At p) ⋆ B ⋆ R) m) (heq : bs₁ = bs₂) :
    (Eq (bs₂.At p) ⋆ B ⋆ R) m := heq ▸ hm

private theorem splice_1_prefix (pfx rest : List UInt8) (b : UInt8) :
    let cur := pfx ++ rest
    cur.take pfx.length ++ [b] ++ cur.drop (pfx.length + 1) = (pfx ++ [b]) ++ rest.drop 1 := by
  intro cur; rw [List.take_left' rfl]
  have hdp : cur.drop (pfx.length + 1) = rest.drop 1 := by
    dsimp only [cur]; rw [← List.drop_drop, List.drop_left' rfl]
  rw [hdp, List.append_assoc]

private theorem list_take_succ_splice (dst src : List UInt8) (i : Nat)
    (hi : i < src.length) (hfit : src.length = dst.length) :
    let cur := src.take i ++ dst.drop i
    cur.take i ++ [src[i]] ++ cur.drop (i + 1) = src.take (i + 1) ++ dst.drop (i + 1) := by
  intro cur; have hsp := splice_1_prefix (src.take i) (dst.drop i) (src[i]'hi)
  rw [List.length_take_of_le (by omega), List.drop_drop] at hsp
  rw [List.take_succ_eq_append_getElem hi]; exact hsp

private theorem list_rep_zero_splice (dst : List UInt8) (i : Nat) :
    let cur := List.replicate i (0 : UInt8) ++ dst.drop i
    cur.take i ++ [0] ++ cur.drop (i + 1) = List.replicate (i + 1) 0 ++ dst.drop (i + 1) := by
  intro cur; have hsp := splice_1_prefix (List.replicate i (0 : UInt8)) (dst.drop i) 0
  rw [List.length_replicate, List.drop_drop, ← List.replicate_succ'] at hsp; exact hsp

private theorem list_map_splice (f : UInt8 → UInt8) (bs : List UInt8) (i : Nat)
    (hi : i < bs.length) :
    let cur := (bs.take i).map f ++ bs.drop i
    cur.take i ++ [f (bs[i]'hi)] ++ cur.drop (i + 1) =
      (bs.take (i + 1)).map f ++ bs.drop (i + 1) := by
  intro cur; have hsp := splice_1_prefix ((bs.take i).map f) (bs.drop i) (f (bs[i]'hi))
  rw [List.length_map, List.length_take_of_le (by omega), List.drop_drop] at hsp
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton]; exact hsp

private theorem write_step_append (buf pfx : List UInt8) (pos : Nat) (b : BitVec 8)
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

private theorem write_next {buf cur pfx : List UInt8} {pos k : Nat} (b : BitVec 8)
    (hcur : cur = buf.take pos ++ pfx ++ buf.drop (pos + k))
    (hp : pfx.length = k) (hfit : pos + k + 1 ≤ buf.length) :
    cur.take (pos + k) ++ Int.toBytes 1 b.toInt ++ cur.drop (pos + (k + 1)) =
      buf.take pos ++ (pfx ++ [UInt8.ofNat b.toNat]) ++ buf.drop (pos + (k + 1)) := by
  subst hcur hp; exact write_step_append buf pfx pos b hfit

private theorem write_2_eq (buf : List UInt8) (pos : Nat) (b0 b1 : BitVec 8)
    (h : pos + 2 ≤ buf.length) :
    let pk1 := buf.take pos ++ Int.toBytes 1 b0.toInt ++ buf.drop (pos + 1)
    pk1.take (pos + 1) ++ Int.toBytes 1 b1.toInt ++ pk1.drop (pos + 2) =
      buf.take pos ++ [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat] ++ buf.drop (pos + 2) := by
  intro pk1; exact write_next (pfx := [UInt8.ofNat b0.toNat]) b1
    (by change _ ++ Int.toBytes 1 b0.toInt ++ _ = _; rw [toBytes_1_bv8]) rfl h

private theorem write_8_eq (buf : List UInt8) (pos : Nat)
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

private theorem byte_At_eq_cell_i8 (p : BitVec 64) (b : UInt8) :
    Eq ([b].At p) = cell (t := i8) p b.toBitVec := by
  rw [FC.cell_i8_eq_bytes, toBytes_1_bv8]; simp [bytes]

private theorem mem_At_split_byte (base : BitVec 64) (bs : List UInt8) {i : Nat}
    (hi : i < bs.length) (hl : bs.length ≤ 2 ^ 64) :
    Eq (bs.At base) =
      (cell (t := i8) (base + BitVec.ofNat 64 i) (bs[i]'hi).toBitVec ⋆
       (Eq ((bs.take i).At base) ⋆
        Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1#64)))) := by
  have hlen1 : [bs[i]'hi].length + (bs.drop (i + 1)).length ≤ 2 ^ 64 := by
    simp [List.length_drop]; omega
  have hlen0 : (bs.take i).length + ([bs[i]'hi] ++ bs.drop (i + 1)).length ≤ 2 ^ 64 := by
    simp [List.length_take, List.length_drop]; omega
  have hsp : bs = bs.take i ++ ([bs[i]'hi] ++ bs.drop (i + 1)) := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  funext m; apply propext; conv => lhs; rw [hsp]
  rw [Mem.At_append_sep _ _ base hlen0, Mem.At_append_sep _ _ _ hlen1,
    List.length_take_of_le (by omega), byte_At_eq_cell_i8]
  have h1 : (base + BitVec.ofNat 64 i) + BitVec.ofNat 64 ([bs[i]'hi].length) =
      base + BitVec.ofNat 64 i + 1#64 := rfl
  rw [h1]; exact ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem load_byte_off_ro (ro : RoState) {base : BitVec 64} {bs : List UInt8} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < bs.length) (hl : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i8 (base + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec := by
  refine loadVal_roLoadMem_of_mem ?_
  rw [mem_At_split_byte base bs hi hl, sep_assoc] at hm; exact loadVal_cell (by decide) hm

private theorem store_byte_off {base : BitVec 64} {bs : List UInt8} {i : Nat} (b' : UInt8)
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < bs.length) (hl : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At base) ⋆ R) m) :
    storeOk m i8 (base + BitVec.ofNat 64 i) ∧
      (Eq ((bs.set i b').At base) ⋆ R)
        (storeMem m i8 (base + BitVec.ofNat 64 i) b'.toBitVec) := by
  rw [mem_At_split_byte base bs hi hl] at hm
  obtain ⟨hs, hm1⟩ := store_cell (t := i8) b'.toBitVec (by decide)
    (by fperm hm : (cell (t := i8) (base + BitVec.ofNat 64 i) (bs[i]'hi).toBitVec ⋆
      ((Eq ((bs.take i).At base) ⋆
        Eq ((bs.drop (i + 1)).At (base + BitVec.ofNat 64 i + 1#64))) ⋆ R)) m)
  refine ⟨hs, ?_⟩
  have hsetL : (bs.set i b').length = bs.length := List.length_set
  rw [mem_At_split_byte base (bs.set i b') (hsetL ▸ hi) (hsetL ▸ hl),
    show (bs.set i b')[i]'(hsetL ▸ hi) = b' by simp,
    List.take_set_of_le (Nat.le_refl i), List.drop_set_of_lt (Nat.lt_succ_self i)]
  fperm hm1

private theorem list_set_split : ∀ (bs : List UInt8) (i : Nat) (b' : UInt8),
    i < bs.length → bs.set i b' = bs.take i ++ ([b'] ++ bs.drop (i + 1))
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | x :: xs, i + 1, b', hi => by
    simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (list_set_split xs i b' (Nat.lt_of_succ_lt_succ hi))

private theorem list_prefix_map_step (f : UInt8 → UInt8) (bs : List UInt8) {i : Nat}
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

private theorem ct_nz_bit63 (x : BitVec 64) :
    ((x ||| (0#64 - x)) >>> 63) = if x = 0#64 then 0#64 else 1#64 := by
  by_cases hx : x = 0#64
  · subst hx; decide
  · simp only [hx, ↓reduceIte]; apply BitVec.eq_of_getLsbD_eq; intro i hi64
    by_cases hi0 : i = 0
    · subst hi0
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, show 63 + 0 = 63 from rfl,
        show (1#64).getLsbD 0 = true by decide]
      have hx_lt := x.isLt
      have hx_pos : 0 < x.toNat :=
        Nat.pos_of_ne_zero (fun h0 => hx (BitVec.eq_of_toNat_eq (by simpa using h0)))
      have hsub : (0#64 - x).toNat = 2 ^ 64 - x.toNat := by
        rw [BitVec.zero_sub, BitVec.toNat_neg, Nat.mod_eq_of_lt (by omega)]
      by_cases hmsb : 2 ^ 63 ≤ x.toNat
      · have ht : x.getLsbD 63 = true := by
          change x.toNat.testBit 63 = true; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hd : x.toNat / 2 ^ 63 = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
          rw [hd]; decide
        rw [ht]; rfl
      · have ht : (0#64 - x).getLsbD 63 = true := by
          change (0#64 - x).toNat.testBit 63 = true
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have := (0#64 - x).isLt
          have hd : (0#64 - x).toNat / 2 ^ 63 = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
          rw [hd]; decide
        rw [ht, Bool.or_true]
    · have hgt : (x ||| (0#64 - x)).getLsbD (63 + i) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (x ||| (0#64 - x)).isLt
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [BitVec.getLsbD_ushiftRight, hgt]
      exact (show (1#64).getLsbD i = false by
        change Nat.testBit 1 i = false
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]; decide).symm

private theorem ct_nz_mask_spec (keep : BitVec 64) :
    BitVec.setWidth 8 ((0#64 - ((keep ||| (0#64 - keep)) >>> 63)) &&& 255#64) =
      if keep = 0#64 then 0#8 else 0xff#8 := by
  rw [ct_nz_bit63 keep]; by_cases hk : keep = 0#64 <;> simp [hk] <;> decide
private theorem ct_isZero64_spec (diff : BitVec 64) :
    (1#64 ^^^ ((diff ||| (0#64 - diff)) >>> 63)) = if diff = 0#64 then 1#64 else 0#64 := by
  rw [ct_nz_bit63 diff]; by_cases hd : diff = 0#64 <;> simp [hd] <;> decide
private theorem bv_or_zero_iff (x y : BitVec 64) : (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  constructor
  · intro h; constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      have h0 := congrArg (·.getLsbD i) h <;> simp at h0 ⊢
    · exact h0.1
    · exact h0.2
  · rintro ⟨rfl, rfl⟩; rfl
private theorem diff_byte_zero_iff (a b : UInt8) :
    BitVec.signExtend 64 (BitVec.setWidth 32 a.toBitVec ^^^ BitVec.setWidth 32 b.toBitVec) =
      0#64 ↔ a = b := by
  constructor
  · intro h; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi8
    have h0 := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_signExtend, show i < 64 by omega, BitVec.getLsbD_xor,
      BitVec.getLsbD_setWidth, show i < 32 by omega, show (0#64).getLsbD i = false by simp] at h0
    cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;> simp_all
  · rintro rfl; simp
private theorem bv8_and_ff_eq :
    ∀ b8 : BitVec 8, (BitVec.setWidth 32 b8 &&& BitVec.setWidth 32 0xff#8).setWidth 8 = b8 := by
  decide

public section

/-! ## 1. Byte & Constant-Time Primitives (`WP` + `ObsSem.ct`) -/

@[expose] public def bsslMemcpyU8Spec : Spec [i64, i64, i64] [] :=
  fun (dstPtr, srcPtr, n, ()) m Q _ =>
    ∃ (srcBs : List UInt8) (R : Mem 64 → Prop), srcBs.length = n.toNat ∧
      (region dstPtr n.toNat ⋆ Eq (srcBs.At srcPtr) ⋆ R) m ∧
      ∀ m', (Eq (srcBs.At dstPtr) ⋆ Eq (srcBs.At srcPtr) ⋆ R) m' → Q () m'

/-- `bssl_memcpy_u8(dst, src, n)` copies `n` bytes from `src` to `dst`, preserving frame `R`. -/
public theorem bssl_memcpy_u8_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslMemcpyU8Spec a m Q X → Func.wpRoInd ro Γ Ψ bssl_memcpy_u8_body a m Q X := by
  rintro ⟨dstPtr, srcPtr, n, ⟨⟩⟩ m Q X ⟨srcBs, R, hsrcL, hm, hQ⟩
  obtain ⟨dstBs, hdstL, hm0⟩ := region_sep_elim
    (by fperm hm : (region dstPtr n.toNat ⋆ (Eq (srcBs.At srcPtr) ⋆ R)) m); clear hm
  have hfitS : srcBs.length ≤ 2 ^ 64 := hsrcL ▸ Nat.le_of_lt n.isLt
  have hfitD : dstBs.length ≤ 2 ^ 64 := hdstL ▸ Nat.le_of_lt n.isLt
  unfold Func.wpRoInd bssl_memcpy_u8_body
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
    i.toNat ≤ n.toNat ∧ (srcBs.take i.toNat ++ dstBs.drop i.toNat).length = n.toNat ∧
    (Eq ((srcBs.take i.toNat ++ dstBs.drop i.toNat).At dstPtr) ⋆ Eq (srcBs.At srcPtr) ⋆ R) m'
  sym =>
    fsteps_nogrp; ftactic =>
      refine wpRoInd_loop_inv Inv (fun (i, ()) _ => n.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
    · fsteps; tactic =>
        simp only [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero]
        refine ⟨Nat.zero_le _, by simp [hdstL], ?_⟩
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.drop_zero,
          List.nil_append]; framecalc
    · ftactic => rename_i hile hcurL hm'
      fsteps
      · tactic =>
          simp only [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
          exact (bv_step_lt ‹i < n›).2.2.2
      · tactic =>
          obtain ⟨hiLt, hi1Eq, hi1Le, _⟩ := bv_step_lt ‹i < n›
          simp only [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
          refine ⟨hi1Le, by
            rw [List.length_append, List.length_take_of_le (by omega), List.length_drop,
              hdstL, hi1Eq]; omega, ?_⟩
          refine sep_eq_targetL2 (by framecalc) ?_; fold_pk
          have hiS : i.toNat < srcBs.length := by omega
          have hd1 := drop_take_1_getElem srcBs i.toNat hiS
          have h0 := FC.ofInt_ofBytes_singleton (srcBs[i.toNat]'hiS)
          simp (config := { zetaDelta := true }) only [hd1, h0, toBytes_1_bv8]
          simp only [UInt8.ofNat_toNat, UInt8.toNat_toBitVec, hi1Eq]
          exact list_take_succ_splice dstBs srcBs i.toNat hiS (by omega)
      · tactic =>
          have hiEq := bv_eq_of_le_not_lt hile ‹¬ (i < n)›
          rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega),
            List.append_nil] at hm'; exact hm'

@[expose] public def bsslMemzeroU8Spec : Spec [i64, i64] [] :=
  fun (dstPtr, n, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop), (region dstPtr n.toNat ⋆ R) m ∧
      ∀ m', (Eq ((List.replicate n.toNat 0).At dstPtr) ⋆ R) m' → Q () m'

/-- `bssl_memzero_u8(dst, n)` writes `List.replicate n 0` to `dst`, preserving frame `R`. -/
public theorem bssl_memzero_u8_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslMemzeroU8Spec a m Q X → Func.wpRoInd ro Γ Ψ bssl_memzero_u8_body a m Q X := by
  rintro ⟨dstPtr, n, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨dstBs, hdstL, hm0⟩ := region_sep_elim hm; clear hm
  have hfit : dstBs.length ≤ 2 ^ 64 := hdstL ▸ Nat.le_of_lt n.isLt
  unfold Func.wpRoInd bssl_memzero_u8_body
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
    i.toNat ≤ n.toNat ∧ (List.replicate i.toNat 0 ++ dstBs.drop i.toNat).length = n.toNat ∧
    (Eq ((List.replicate i.toNat 0 ++ dstBs.drop i.toNat).At dstPtr) ⋆ R) m'
  sym =>
    fsteps_nogrp; ftactic =>
      refine wpRoInd_loop_inv Inv (fun (i, ()) _ => n.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
    · fsteps; tactic =>
        simp only [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero]
        refine ⟨Nat.zero_le _, by simp [hdstL], ?_⟩
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.replicate_zero, List.drop_zero,
          List.nil_append]; framecalc
    · ftactic => rename_i hile hcurL hm'
      fsteps
      · tactic =>
          simp only [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
          exact (bv_step_lt ‹i < n›).2.2.2
      · tactic =>
          obtain ⟨hiLt, hi1Eq, hi1Le, _⟩ := bv_step_lt ‹i < n›
          simp only [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
          refine ⟨hi1Le, by
            rw [List.length_append, List.length_replicate, List.length_drop, hdstL, hi1Eq]; omega,
            ?_⟩
          refine sep_eq_target (by framecalc) ?_; fold_pk
          rw [toBytes_1_bv8, hi1Eq]; exact list_rep_zero_splice dstBs i.toNat
      · tactic =>
          have hiEq := bv_eq_of_le_not_lt hile ‹¬ (i < n)›
          rw [List.drop_eq_nil_of_le (by omega), hiEq, List.append_nil] at hm'; exact hm'

/-- `bssl_memzero_u8(dst, n)` is DOIT constant-time (`Func.IsCTRo`): trace depends ONLY on
`(dst, n)`. -/
public theorem bssl_memzero_u8_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ bssl_memzero_u8_body
      (Pub := BitVec 64 × BitVec 64) (Sec := List UInt8 × Mem 64)
      (fun pub _ => (pub.1, pub.2, ())) (fun _ sec => sec.2)
      (fun pub sec => sec.1.length = pub.2.toNat ∧ pub.2.toNat < 2 ^ 64 ∧
        (Eq (sec.1.At pub.1) ⋆ fun _ => True) sec.2)
      (fun pub => (List.range pub.2.toNat).flatMap
        (fun k => [.branch true, .store i8 (pub.1 + BitVec.ofNat 64 k)]) ++ [.branch false]) := by
  intro ⟨dstPtr, n⟩ ⟨buf, m⟩ tr₀ ⟨hlen_eq, hn_lt, hm⟩; dsimp only at hlen_eq hn_lt hm
  dsimp only [Func.wpGenRo, bssl_memzero_u8_body]; rw [wpGenRo_ct_let_eq]
  dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1]; refine ⟨by decide, ?_⟩
  let zeroF : UInt8 → UInt8 := fun _ => 0
  let stepEv : Nat → LeakTrace := fun k => [.branch true, .store i8 (dstPtr + BitVec.ofNat 64 k)]
  let Inv : Nat → Tup Val [i64] → Mem 64 → LeakTrace → Prop := fun rem (i, ()) m' tr =>
    i.toNat ≤ buf.length ∧ rem = buf.length - i.toNat ∧
      tr = tr₀ ++ (List.range i.toNat).flatMap stepEv ∧
      (Eq (((buf.take i.toNat).map zeroF ++ buf.drop i.toNat).At dstPtr) ⋆ fun _ => True) m'
  dsimp only [wpGenRo]; intro ⟨J, ⟨⟩⟩ hc
  have hJ : ∀ k xs m' tr', Inv k xs m' tr' → J xs m' tr' := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      rintro ⟨i, ⟨⟩⟩ m' tr ⟨hile, hrem, rfl, hm'⟩; refine hc.1 (i, ()) m' _ ?_
      dsimp only [wpGenRo, ObsSem.ct, Op.wp, op1, op2, OpCode.wp, OpCode.isDoitSafe,
        vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64, Ty.hasFloat]
      simp only [Bool.not_false, true_and]; constructor
      · intro hlt
        have hi_lt : i.toNat < buf.length := by have := Base.bv_ult_true_lt hlt; omega
        have hcurL : ((buf.take i.toNat).map zeroF ++ buf.drop i.toNat).length = buf.length := by
          simp [List.length_map, List.length_drop]; omega
        obtain ⟨hs, hm_st⟩ := store_byte_off 0
          (bs := (buf.take i.toNat).map zeroF ++ buf.drop i.toNat) (i := i.toNat)
          (hcurL ▸ hi_lt) (by omega) hm'
        have hof : BitVec.ofNat 64 i.toNat = i := by simp
        have htrunc : BitVec.setWidth 8 (0 : BitVec 32) = (0 : UInt8).toBitVec := by decide
        rw [hof] at hs hm_st; refine ⟨hs, ?_⟩
        rw [list_prefix_map_step zeroF buf hi_lt] at hm_st
        have hi1 : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
          rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one, BitVec.toNat_add,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine ih (buf.length - (i.toNat + 1)) (by omega) _ _ _ ⟨by omega, by rw [hi1], ?_, ?_⟩
        · rw [hi1, List.range_succ, List.flatMap_append, List.flatMap_singleton]
          simp only [stepEv, hof, hlt, i8, List.append_assoc, List.cons_append, List.nil_append]
        · rw [hi1]; simpa [htrunc] using hm_st
      · intro hge
        have hieq : i.toNat = n.toNat := by have := Base.bv_ult_false_le hge; omega
        rw [hge]; simp [hieq, List.append_assoc, stepEv]
  dsimp only [vals, Arg.val]
  exact hJ buf.length (BitVec.signExtend 64 (0 : BitVec 32), ()) m tr₀
    ⟨Nat.zero_le _, rfl, by simp, by simpa using hm⟩

@[expose] public def bsslCtMemeqSpec : Spec [i64, i64, i64] [i64] :=
  fun (aPtr, bPtr, n, ()) m Q _ =>
    ∃ (xs ys : List UInt8) (R1 R2 : Mem 64 → Prop), xs.length = n.toNat ∧ ys.length = n.toNat ∧
      (Eq (xs.At aPtr) ⋆ R1) m ∧ (Eq (ys.At bPtr) ⋆ R2) m ∧
      Q (if xs = ys then 1#64 else 0#64, ()) m

/-- `bssl_ct_memeq(a, b, n)` returns `1#64` iff `xs = ys` without mutating memory. -/
public theorem bssl_ct_memeq_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslCtMemeqSpec a m Q X → Func.wpRoInd ro Γ Ψ bssl_ct_memeq_body a m Q X := by
  rintro ⟨aPtr, bPtr, n, ⟨⟩⟩ m Q X ⟨xs, ys, R1, R2, hxL, hyL, hm1, hm2, hQ⟩
  have hfitX : xs.length ≤ 2 ^ 64 := hxL ▸ Nat.le_of_lt n.isLt
  have hfitY : ys.length ≤ 2 ^ 64 := hyL ▸ Nat.le_of_lt n.isLt
  unfold Func.wpRoInd bssl_ct_memeq_body
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (diff, i, ()) m' =>
    m' = m ∧ i.toNat ≤ n.toNat ∧ (diff = 0#64 ↔ xs.take i.toNat = ys.take i.toNat)
  sym =>
    fsteps_nogrp; ftactic =>
      refine wpRoInd_loop_inv Inv (fun (_, i, ()) _ => n.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (diff, i, ()) m' hInv ih => ?_)
    · fsteps; tactic =>
        simp only [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero]
        exact ⟨rfl, Nat.zero_le _, by simp⟩
    · ftactic => rename_i hmEq hile hiff; subst hmEq
      fsteps
      · tactic =>
          simp only [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
          exact (bv_step_lt ‹i < n›).2.2.2
      · tactic =>
          obtain ⟨hiLt, hi1Eq, hi1Le, _⟩ := bv_step_lt ‹i < n›
          simp only [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
          have hiX : i.toNat < xs.length := by omega
          have hiY : i.toNat < ys.length := by omega
          have hdX := drop_take_1_getElem xs i.toNat hiX
          have hdY := drop_take_1_getElem ys i.toNat hiY
          have h0X := FC.ofInt_ofBytes_singleton (xs[i.toNat]'hiX)
          have h0Y := FC.ofInt_ofBytes_singleton (ys[i.toNat]'hiY)
          refine ⟨rfl, hi1Le, ?_⟩
          simp (config := { zetaDelta := true }) only [hdX, hdY, h0X, h0Y]
          rw [hi1Eq, bv_or_zero_iff, diff_byte_zero_iff, hiff,
            List.take_succ_eq_append_getElem hiX, List.take_succ_eq_append_getElem hiY]
          constructor
          · rintro ⟨hp, hb⟩; rw [hp, hb]
          · intro heq
            have hl1 : (xs.take i.toNat).length = (ys.take i.toNat).length := by
              simp [List.length_take, Nat.min_eq_left (by omega : i.toNat ≤ xs.length),
                Nat.min_eq_left (by omega : i.toNat ≤ ys.length)]
            have ha := List.append_inj heq hl1; exact ⟨ha.1, List.singleton_inj.mp ha.2⟩
      · tactic =>
          have hiEq := bv_eq_of_le_not_lt hile ‹¬ (i < n)›
          rw [hiEq, ← hxL, List.take_length, hxL, ← hyL, List.take_length] at hiff
          have hres : (if xs = ys then 1#64 else 0#64) = 1#64 ^^^ (diff ||| -diff) >>> 63 := by
            rw [← BitVec.zero_sub, ct_isZero64_spec diff]
            by_cases h : xs = ys
            · have : diff = 0#64 := hiff.mpr h; simp [h, this]
            · have : diff ≠ 0#64 := fun hd => h (hiff.mp hd); simp [h, this]
          simpa [← hres] using hQ

/-- `bssl_ct_memeq(a, b, n)` is DOIT constant-time (`Func.IsCTRo`): trace depends ONLY on
`(aPtr, bPtr, n)`, independent of secret contents `(xs, ys)`. -/
public theorem bssl_ct_memeq_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ bssl_ct_memeq_body
      (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := List UInt8 × List UInt8 × Mem 64)
      (fun pub _ => (pub.1, pub.2.1, pub.2.2, ())) (fun _ sec => sec.2.2)
      (fun pub sec => sec.1.length = pub.2.2.toNat ∧ sec.2.1.length = pub.2.2.toNat ∧
        pub.2.2.toNat < 2 ^ 64 ∧ (Eq (sec.1.At pub.1) ⋆ fun _ => True) sec.2.2 ∧
        (Eq (sec.2.1.At pub.2.1) ⋆ fun _ => True) sec.2.2)
      (fun pub => (List.range pub.2.2.toNat).flatMap (fun k =>
        [.branch true, .load i8 (pub.1 + BitVec.ofNat 64 k),
         .load i8 (pub.2.1 + BitVec.ofNat 64 k)]) ++ [.branch false]) := by
  intro ⟨aPtr, bPtr, n⟩ ⟨xs, ys, m⟩ tr₀ ⟨hl1, hl2, hn_lt, hm1, hm2⟩
  dsimp only at hl1 hl2 hn_lt hm1 hm2
  dsimp only [Func.wpGenRo, bssl_ct_memeq_body]; rw [wpGenRo_ct_let_eq]
  dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1]; refine ⟨by decide, ?_⟩
  let stepEv : Nat → LeakTrace := fun k =>
    [.branch true, .load i8 (aPtr + BitVec.ofNat 64 k), .load i8 (bPtr + BitVec.ofNat 64 k)]
  let Inv : Nat → Tup Val [i64, i64] → Mem 64 → LeakTrace → Prop := fun rem (_, i, ()) m' tr =>
    m' = m ∧ i.toNat ≤ n.toNat ∧ rem = n.toNat - i.toNat ∧
      tr = tr₀ ++ (List.range i.toNat).flatMap stepEv
  dsimp only [wpGenRo]; intro ⟨J, ⟨⟩⟩ hc
  have hJ : ∀ k xs m' tr', Inv k xs m' tr' → J xs m' tr' := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      rintro ⟨diff, i, ⟨⟩⟩ m' tr ⟨rfl, hile, hrem, rfl⟩; refine hc.1 (diff, i, ()) m' _ ?_
      dsimp only [wpGenRo, ObsSem.ct, Op.wp, op1, op2, OpCode.wp, OpCode.isDoitSafe,
        vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64, Ty.hasFloat]
      simp only [Bool.not_false, true_and]; constructor
      · intro hlt
        have hi_lt : i.toNat < n.toNat := Base.bv_ult_true_lt hlt
        have hld1 := load_byte_off_ro ro (by omega : i.toNat < xs.length) (by omega) hm1
        have hld2 := load_byte_off_ro ro (by omega : i.toNat < ys.length) (by omega) hm2
        have hof : BitVec.ofNat 64 i.toNat = i := by simp
        rw [hof] at hld1 hld2
        refine ⟨(xs[i.toNat]'(by omega)).toBitVec, hld1,
          (ys[i.toNat]'(by omega)).toBitVec, hld2, ?_⟩
        have hi1 : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
          rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one, BitVec.toNat_add,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine ih (n.toNat - (i.toNat + 1)) (by omega) _ _ _ ⟨rfl, by omega, by rw [hi1], ?_⟩
        rw [hi1, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        simp only [stepEv, hof, hlt, i8, List.append_assoc, List.cons_append, List.nil_append]
      · intro hge
        have hieq : i.toNat = n.toNat := by have := Base.bv_ult_false_le hge; omega
        rw [hge]; simp [hieq, List.append_assoc, stepEv]
  dsimp only [vals, Arg.val]
  exact hJ n.toNat (0#64, BitVec.signExtend 64 (0 : BitVec 32), ()) m tr₀
    ⟨rfl, Nat.zero_le _, rfl, by simp⟩

@[expose] public def bsslCtZeroMaskSpec : Spec [i64, i64, i64] [] :=
  fun (bufPtr, n, keep, ()) m Q _ =>
    ∃ (buf : List UInt8) (R : Mem 64 → Prop), buf.length = n.toNat ∧ (Eq (buf.At bufPtr) ⋆ R) m ∧
      ∀ m', (Eq ((if keep = 0#64 then List.replicate n.toNat 0 else buf).At bufPtr) ⋆ R) m' →
        Q () m'

private theorem map_if_keep_eq (keep : BitVec 64) (buf : List UInt8) :
    buf.map (fun b => if keep = 0#64 then (0 : UInt8) else b) =
      if keep = 0#64 then List.replicate buf.length 0 else buf := by
  by_cases hk : keep = 0#64
  · simp only [hk, ↓reduceIte]
    induction buf with | nil => rfl | cons _ _ ih => simp [List.replicate_succ, ih]
  · simp [hk]

/-- `bssl_ct_zero_mask(buf, n, keep)` zeroes `buf` iff `keep = 0`, preserving `buf` iff `keep ≠ 0`,
branchlessly. -/
public theorem bssl_ct_zero_mask_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslCtZeroMaskSpec a m Q X → Func.wpRoInd ro Γ Ψ bssl_ct_zero_mask_body a m Q X := by
  rintro ⟨bufPtr, n, keep, ⟨⟩⟩ m Q X ⟨buf, R, hlen, hm, hQ⟩
  have hfit : buf.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt n.isLt
  unfold Func.wpRoInd bssl_ct_zero_mask_body
  let maskF : UInt8 → UInt8 := fun b => if keep = 0#64 then 0 else b
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
    i.toNat ≤ n.toNat ∧ ((buf.take i.toNat).map maskF ++ buf.drop i.toNat).length = n.toNat ∧
    (Eq (((buf.take i.toNat).map maskF ++ buf.drop i.toNat).At bufPtr) ⋆ R) m'
  sym =>
    fsteps_nogrp; ftactic =>
      refine wpRoInd_loop_inv Inv (fun (i, ()) _ => n.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
    · fsteps; tactic =>
        simp only [show (0 : BitVec 32) = 0#32 from rfl, Base.bv64_signExtend_zero]
        refine ⟨Nat.zero_le _, by simp [hlen], ?_⟩
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.map_nil,
          List.drop_zero, List.nil_append]; framecalc
    · ftactic => rename_i hile hcurL hm'
      fsteps
      · tactic =>
          simp only [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
          exact (bv_step_lt ‹i < n›).2.2.2
      · tactic =>
          obtain ⟨hiLt, hi1Eq, hi1Le, _⟩ := bv_step_lt ‹i < n›
          simp only [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one]
          have hiB : i.toNat < buf.length := by omega
          refine ⟨hi1Le, by
            rw [List.length_append, List.length_map, List.length_take_of_le (by omega),
              List.length_drop, hlen, hi1Eq]; omega, ?_⟩
          refine sep_eq_target (by framecalc) ?_; fold_pk
          have hcurTake : (((buf.take i.toNat).map maskF ++ buf.drop i.toNat).drop i.toNat).take 1 =
              [buf[i.toNat]'hiB] := by
            rw [List.drop_left' (by rw [List.length_map, List.length_take_of_le (by omega)]),
              drop_take_1_getElem buf i.toNat hiB]
          have h0 := FC.ofInt_ofBytes_singleton (buf[i.toNat]'hiB)
          simp (config := { zetaDelta := true }) only [hcurTake, h0, toBytes_1_bv8]
          have hbyte : UInt8.ofNat
              ((BitVec.setWidth 32 (buf[i.toNat]'hiB).toBitVec &&&
                BitVec.setWidth 32 (BitVec.setWidth 8
                  ((0#64 - ((keep ||| 0#64 - keep) >>> 63)) &&& 255#64))).setWidth 8).toNat =
              maskF (buf[i.toNat]'hiB) := by
            rw [ct_nz_mask_spec keep]
            by_cases hk : keep = 0#64
            · simp [maskF, hk]
            · simp only [maskF, hk, ↓reduceIte, bv8_and_ff_eq]; simp [UInt8.toNat_toBitVec]
          rw [hbyte, hi1Eq]; exact list_map_splice maskF buf i.toNat hiB
      · tactic =>
          have hiEq := bv_eq_of_le_not_lt hile ‹¬ (i < n)›
          rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega),
            List.append_nil] at hm'
          have hmEq := map_if_keep_eq keep buf; rw [hlen] at hmEq; exact hmEq ▸ hm'

/-- `bssl_ct_zero_mask(buf, n, keep)` is DOIT constant-time (`Func.IsCTRo`) with trace independent
of BOTH secret buffer contents AND secret condition `keep`. -/
public theorem bssl_ct_zero_mask_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ bssl_ct_zero_mask_body
      (Pub := BitVec 64 × BitVec 64) (Sec := BitVec 64 × List UInt8 × Mem 64)
      (fun pub sec => (pub.1, pub.2, sec.1, ())) (fun _ sec => sec.2.2)
      (fun pub sec => sec.2.1.length = pub.2.toNat ∧ pub.2.toNat < 2 ^ 64 ∧
        (Eq (sec.2.1.At pub.1) ⋆ fun _ => True) sec.2.2)
      (fun pub => (List.range pub.2.toNat).flatMap (fun k =>
        [.branch true, .load i8 (pub.1 + BitVec.ofNat 64 k),
         .store i8 (pub.1 + BitVec.ofNat 64 k)]) ++ [.branch false]) := by
  intro ⟨bufPtr, n⟩ ⟨keep, buf, m⟩ tr₀ ⟨hlen_eq, hn_lt, hm⟩; dsimp only at hlen_eq hn_lt hm
  dsimp only [Func.wpGenRo, bssl_ct_zero_mask_body]
  repeat
    rw [wpGenRo_ct_let_eq]
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64, Ty.hasFloat]
    refine ⟨rfl, ?_⟩
  let mask8 : BitVec 8 := BitVec.setWidth 8 ((0#64 - ((keep ||| (0#64 - keep)) >>> 63)) &&& 255#64)
  let maskF : UInt8 → UInt8 := fun b =>
    UInt8.ofNat ((BitVec.setWidth 32 b.toBitVec &&& BitVec.setWidth 32 mask8).setWidth 8).toNat
  let stepEv : Nat → LeakTrace := fun k =>
    [.branch true, .load i8 (bufPtr + BitVec.ofNat 64 k), .store i8 (bufPtr + BitVec.ofNat 64 k)]
  let Inv : Nat → Tup Val [i64] → Mem 64 → LeakTrace → Prop := fun rem (i, ()) m' tr =>
    i.toNat ≤ buf.length ∧ rem = buf.length - i.toNat ∧
      tr = tr₀ ++ (List.range i.toNat).flatMap stepEv ∧
      (Eq (((buf.take i.toNat).map maskF ++ buf.drop i.toNat).At bufPtr) ⋆ fun _ => True) m'
  dsimp only [wpGenRo]; intro ⟨J, ⟨⟩⟩ hc
  have hJ : ∀ k xs m' tr', Inv k xs m' tr' → J xs m' tr' := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      rintro ⟨i, ⟨⟩⟩ m' tr ⟨hile, hrem, rfl, hm'⟩; refine hc.1 (i, ()) m' _ ?_
      dsimp only [wpGenRo, ObsSem.ct, Op.wp, op1, op2, OpCode.wp, OpCode.isDoitSafe,
        vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64, Ty.hasFloat]
      simp only [Bool.not_false, true_and]; constructor
      · intro hlt
        have hi_lt : i.toNat < buf.length := by have := Base.bv_ult_true_lt hlt; omega
        have hcurL : ((buf.take i.toNat).map maskF ++ buf.drop i.toNat).length = buf.length := by
          simp [List.length_map, List.length_drop]; omega
        have hcurG : ((buf.take i.toNat).map maskF ++ buf.drop i.toNat)[i.toNat]'(hcurL ▸ hi_lt) =
            buf[i.toNat]'hi_lt := by
          rw [List.getElem_append_right (by simp [List.length_map, Nat.min_le_left])]
          simp [List.length_map, Nat.min_eq_left (Nat.le_of_lt hi_lt)]
        have hld := load_byte_off_ro ro (bs := (buf.take i.toNat).map maskF ++ buf.drop i.toNat)
          (hcurL ▸ hi_lt) (by omega) hm'
        have hof : BitVec.ofNat 64 i.toNat = i := by simp
        rw [hof, hcurG] at hld; refine ⟨(buf[i.toNat]'hi_lt).toBitVec, hld, ?_⟩
        obtain ⟨hs, hm_st⟩ := store_byte_off (maskF (buf[i.toNat]'hi_lt))
          (bs := (buf.take i.toNat).map maskF ++ buf.drop i.toNat) (i := i.toNat)
          (hcurL ▸ hi_lt) (by omega) hm'
        rw [hof] at hs hm_st; refine ⟨hs, ?_⟩
        rw [list_prefix_map_step maskF buf hi_lt] at hm_st
        have hvalEq : (maskF (buf[i.toNat]'hi_lt)).toBitVec =
            BitVec.setWidth 8 (BitVec.setWidth 32 (buf[i.toNat]'hi_lt).toBitVec &&&
              BitVec.setWidth 32 mask8) := by simp [maskF]
        have hi1 : (i + BitVec.signExtend 64 (1 : BitVec 32)).toNat = i.toNat + 1 := by
          rw [show (1 : BitVec 32) = 1#32 from rfl, Base.bv64_signExtend_one, BitVec.toNat_add,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine ih (buf.length - (i.toNat + 1)) (by omega) _ _ _ ⟨by omega, by rw [hi1], ?_, ?_⟩
        · rw [hi1, List.range_succ, List.flatMap_append, List.flatMap_singleton]
          simp only [stepEv, hof, hlt, i8, List.append_assoc, List.cons_append, List.nil_append]
        · rw [hi1]; exact Eq.mp (congrArg _ (congrArg (storeMem m' i8 (bufPtr + i)) hvalEq)) hm_st
      · intro hge
        have hieq : i.toNat = n.toNat := by have := Base.bv_ult_false_le hge; omega
        rw [hge]; simp [hieq, List.append_assoc, stepEv]
  dsimp only [vals, Arg.val]
  exact hJ buf.length (BitVec.signExtend 64 (0 : BitVec 32), ()) m tr₀
    ⟨Nat.zero_le _, rfl, by simp, by simpa using hm⟩

@[expose] public def bsslStoreU16BeSpec : Spec [i64, i16] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop), (region p 2 ⋆ R) m ∧
      ∀ m', (Eq ((Spec.encodeU16BE v.toNat).At p) ⋆ R) m' → Q () m'

/-- `bssl_store_u16_be(p, v)` writes `Spec.encodeU16BE v.toNat` at `p`. -/
public theorem bssl_store_u16_be_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslStoreU16BeSpec a m Q X → Func.wpRoInd ro Γ Ψ bssl_store_u16_be_body a m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨bs, hbsL, hm0⟩ := region_sep_elim hm; clear hm
  unfold Func.wpRoInd bssl_store_u16_be_body
  sym => fsteps; tactic =>
    refine sep_eq_target (by framecalc) ?_; fold_pk
    have h2 := write_2_eq bs 0 (((v.setWidth 32).sshiftRight 8 &&& 255#32).setWidth 8)
      ((v.setWidth 32 &&& 255#32).setWidth 8) (by omega)
    simp only [List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_eq_nil_of_le (by omega : bs.length ≤ 2), List.append_nil] at h2
    have hlo : ((v.setWidth 32 &&& 255#32).setWidth 8).toNat = v.toNat % 256 := by
      have h := bv_low_byte (v.setWidth 32) (by decide)
      have hv : (v.setWidth 32).toNat = v.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]
      simpa [hv] using h
    rw [h2, bv16_shr8_and_ff, hlo]; rfl

@[expose] public def bsslStoreU64BeSpec : Spec [i64, i64] [] :=
  fun (p, v, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop), (region p 8 ⋆ R) m ∧
      ∀ m', (Eq ((CbsCbb.encodeU64BE v.toNat).At p) ⋆ R) m' → Q () m'

/-- `bssl_store_u64_be(p, v)` writes `CbsCbb.encodeU64BE v.toNat` at `p`. -/
public theorem bssl_store_u64_be_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslStoreU64BeSpec a m Q X → Func.wpRoInd ro Γ Ψ bssl_store_u64_be_body a m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨bs, hbsL, hm0⟩ := region_sep_elim hm; clear hm
  unfold Func.wpRoInd bssl_store_u64_be_body
  sym => fsteps; tactic =>
    refine sep_eq_target (by framecalc) ?_; fold_pk
    have h8 := write_8_eq bs 0
      (((v >>> 56) &&& 255#64).setWidth 8) (((v >>> 48) &&& 255#64).setWidth 8)
      (((v >>> 40) &&& 255#64).setWidth 8) (((v >>> 32) &&& 255#64).setWidth 8)
      (((v >>> 24) &&& 255#64).setWidth 8) (((v >>> 16) &&& 255#64).setWidth 8)
      (((v >>> 8) &&& 255#64).setWidth 8) ((v &&& 255#64).setWidth 8) (by omega)
    simp only [List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_eq_nil_of_le (by omega : bs.length ≤ 8), List.append_nil] at h8
    rw [h8, bv_byte_shr_and v 56 (by decide), bv_byte_shr_and v 48 (by decide),
      bv_byte_shr_and v 40 (by decide), bv_byte_shr_and v 32 (by decide),
      bv_byte_shr_and v 24 (by decide), bv_byte_shr_and v 16 (by decide),
      bv_byte_shr_and v 8 (by decide), bv_low_byte v (by decide)]; rfl

/-! ## 2. `CBS` Parsers Tied to `BoringSsl.Spec` -/

private theorem bv_u8_shl_toNat (w : Nat) (b : UInt8) (k : Nat) (hk : 256 * 2 ^ k ≤ 2 ^ w) :
    (b.toBitVec.setWidth w <<< k).toNat = b.toNat * 2 ^ k := by
  have hb := b.toNat_lt; have hpos := Nat.two_pow_pos k
  have hmul : b.toNat * 2 ^ k < 2 ^ w :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb hpos) hk
  have hbw : b.toNat < 2 ^ w := by
    have := Nat.mul_le_mul_left b.toNat (show 1 ≤ 2 ^ k from hpos); omega
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt hbw, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmul]

private theorem bv_or_u8_shl {w : Nat} {a : BitVec w} (b : UInt8) (k na : Nat)
    (ha : a.toNat = na * 2 ^ (k + 8)) (hk : 256 * 2 ^ k ≤ 2 ^ w) :
    (a ||| (b.toBitVec.setWidth w <<< k)).toNat = (na * 256 + b.toNat) * 2 ^ k := by
  have hlt : b.toNat * 2 ^ k < 2 ^ (k + 8) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ k)]
    exact Nat.mul_lt_mul_of_pos_right b.toNat_lt (Nat.two_pow_pos k)
  have hor : (na * 2 ^ (k + 8)) ||| (b.toNat * 2 ^ k) = na * 2 ^ (k + 8) + b.toNat * 2 ^ k := by
    rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq]
  rw [BitVec.toNat_or, ha, bv_u8_shl_toNat w b k hk, hor, Nat.pow_add,
    Nat.mul_comm (2 ^ k) (2 ^ 8), ← Nat.mul_assoc, ← Nat.add_mul]

private theorem decodeU16BE_bv16 (b0 b1 : UInt8) :
    ((b0.toBitVec.setWidth 32 <<< 8) ||| b1.toBitVec.setWidth 32).setWidth 16 =
      BitVec.ofNat 16 ((Spec.decodeU16BE [b0, b1]).getD 0) := by
  apply BitVec.eq_of_toNat_eq
  have h := bv_or_u8_shl b1 0 b0.toNat (bv_u8_shl_toNat 32 b0 8 (by decide)) (by decide)
  simp only [BitVec.shiftLeft_zero, Nat.pow_zero, Nat.mul_one] at h
  rw [BitVec.toNat_setWidth, h, BitVec.toNat_ofNat]; rfl

private theorem decodeU24BE_bv32 (b0 b1 b2 : UInt8) :
    ((b0.toBitVec.setWidth 32 <<< 16) ||| (b1.toBitVec.setWidth 32 <<< 8)) |||
        b2.toBitVec.setWidth 32 =
      BitVec.ofNat 32 ((Spec.decodeU24BE [b0, b1, b2]).getD 0) := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt
  apply BitVec.eq_of_toNat_eq
  have s1 := bv_or_u8_shl b1 8 b0.toNat (bv_u8_shl_toNat 32 b0 16 (by decide)) (by decide)
  have s2 := bv_or_u8_shl b2 0 _ s1 (by decide)
  simp only [BitVec.shiftLeft_zero, Nat.pow_zero, Nat.mul_one] at s2
  rw [s2, BitVec.toNat_ofNat]; dsimp only [Spec.decodeU24BE, Option.getD]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

@[expose] public def bsslCbsInitSpec : Spec [i64, i64, i64] [] :=
  fun (cbsPtr, dataPtr, len, ()) m Q _ =>
    ∃ (cbs0 : CBS) (R : Mem 64 → Prop), (Eq (cbs0.At cbsPtr) ⋆ R) m ∧
      ∀ m', (Eq (({ data := dataPtr, len := len } : CBS).At cbsPtr) ⋆ R) m' → Q () m'

/-- `bssl_cbs_init` initializes `CBS` (`data`, `len`). -/
public theorem bssl_cbs_init_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslCbsInitSpec a m Q X → Func.wpRoInd ro Γ Ψ bssl_cbs_init_body a m Q X := by
  rintro ⟨cbsPtr, dataPtr, len, ⟨⟩⟩ m Q X ⟨cbs0, R, hm, hQ⟩
  unfold Func.wpRoInd bssl_cbs_init_body; sym => fsteps; framecalc

@[expose] public def bsslCbsGetU8Spec : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
    ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 8) (R : Mem 64 → Prop),
      bs.length = cbs.len.toNat ∧
      (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i8) outPtr out0 ⋆ R) m ∧
      if h : 1 ≤ bs.length then
        ∀ m', (Eq (({ data := cbs.data + 1#64, len := cbs.len - 1#64 } : CBS).At cbsPtr) ⋆
          Eq (bs.At cbs.data) ⋆ cell (t := i8) outPtr (bs[0]'(by omega)).toBitVec ⋆ R) m' →
          Q (1#32, ()) m'
      else Q (0#32, ()) m

/-- `bssl_cbs_get_u8` decodes 1 byte and advances `CBS`, or fails closed with `0`. -/
public theorem bssl_cbs_get_u8_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslCbsGetU8Spec a m Q X → Func.wpRoInd ro Γ Ψ bssl_cbs_get_u8_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, hm, hpost⟩
  unfold Func.wpRoInd bssl_cbs_get_u8_body
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
  cases bs with
  | nil =>
    simp only [List.length_nil, show ¬ (1 ≤ 0) by decide, ↓reduceDIte] at hlen hpost
    have hlt : cbs.len < 1#64 := by simp [BitVec.lt_def]; omega
    sym => fsteps
  | cons b0 rest =>
    simp only [List.length_cons, Nat.le_add_left, ↓reduceDIte, List.getElem_cons_zero] at hlen hpost
    have hge : ¬ (cbs.len < 1#64) := by simp [BitVec.lt_def]; omega
    sym => fsteps; tactic =>
      simp (config := { zetaDelta := true }) only
        [List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
      framecalc

@[expose] public def bsslCbsGetU16Spec : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
    ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 16) (R : Mem 64 → Prop),
      bs.length = cbs.len.toNat ∧
      (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i16) outPtr out0 ⋆ R) m ∧
      if h : 2 ≤ bs.length then
        let v := (Spec.decodeU16BE [bs[0]'(by omega), bs[1]'(by omega)]).getD 0
        ∀ m', (Eq (({ data := cbs.data + 2#64, len := cbs.len - 2#64 } : CBS).At cbsPtr) ⋆
          Eq (bs.At cbs.data) ⋆ cell (t := i16) outPtr (BitVec.ofNat 16 v) ⋆ R) m' →
          Q (1#32, ()) m'
      else Q (0#32, ()) m

/-- `bssl_cbs_get_u16` decodes `Spec.decodeU16BE` and advances `CBS`, or fails closed with `0`. -/
public theorem bssl_cbs_get_u16_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslCbsGetU16Spec a m Q X → Func.wpRoInd ro Γ Ψ bssl_cbs_get_u16_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, hm, hpost⟩
  unfold Func.wpRoInd bssl_cbs_get_u16_body
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
  by_cases hlt : bs.length < 2
  · simp only [show ¬ (2 ≤ bs.length) by omega, ↓reduceDIte] at hpost
    have hbv : cbs.len < 2#64 := by simp [BitVec.lt_def]; omega
    sym => fsteps
  · rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
    · simp at hlt
    · simp at hlt
    · simp only [List.length_cons] at hlen
      simp only [List.length_cons, Nat.le_add_left, ↓reduceDIte,
        List.getElem_cons_zero, List.getElem_cons_succ] at hpost
      have hbv : ¬ (cbs.len < 2#64) := by simp [BitVec.lt_def]; omega
      sym => fsteps; tactic =>
        simp (config := { zetaDelta := true }) only [List.drop_zero, List.drop_succ_cons,
          List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
        rw [← decodeU16BE_bv16]; framecalc

@[expose] public def bsslCbsGetU24Spec : Spec [i64, i64] [i32] :=
  fun (cbsPtr, outPtr, ()) m Q _ =>
    ∃ (cbs : CBS) (bs : List UInt8) (out0 : BitVec 32) (R : Mem 64 → Prop),
      bs.length = cbs.len.toNat ∧
      (Eq (cbs.At cbsPtr) ⋆ Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr out0 ⋆ R) m ∧
      if h : 3 ≤ bs.length then
        let v := (Spec.decodeU24BE [bs[0]'(by omega), bs[1]'(by omega), bs[2]'(by omega)]).getD 0
        ∀ m', (Eq (({ data := cbs.data + 3#64, len := cbs.len - 3#64 } : CBS).At cbsPtr) ⋆
          Eq (bs.At cbs.data) ⋆ cell (t := i32) outPtr (BitVec.ofNat 32 v) ⋆ R) m' →
          Q (1#32, ()) m'
      else Q (0#32, ()) m

/-- `bssl_cbs_get_u24` decodes `Spec.decodeU24BE` and advances `CBS`, or fails closed with `0`. -/
public theorem bssl_cbs_get_u24_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslCbsGetU24Spec a m Q X → Func.wpRoInd ro Γ Ψ bssl_cbs_get_u24_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, out0, R, hlen, hm, hpost⟩
  unfold Func.wpRoInd bssl_cbs_get_u24_body
  have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
  by_cases hlt : bs.length < 3
  · simp only [show ¬ (3 ≤ bs.length) by omega, ↓reduceDIte] at hpost
    have hbv : cbs.len < 3#64 := by simp [BitVec.lt_def]; omega
    sym => fsteps
  · rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
    · simp at hlt
    · simp at hlt
    · simp at hlt
    · simp only [List.length_cons] at hlen
      simp only [List.length_cons, Nat.le_add_left, ↓reduceDIte,
        List.getElem_cons_zero, List.getElem_cons_succ] at hpost
      have hbv : ¬ (cbs.len < 3#64) := by simp [BitVec.lt_def]; omega
      sym => fsteps; tactic =>
        simp (config := { zetaDelta := true }) only [List.drop_zero, List.drop_succ_cons,
          List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
        rw [← decodeU24BE_bv32]; framecalc

@[expose] public def bsslCbsGetBytesSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbsPtr, outPtr, len, ()) m Q _ =>
    ∃ (cbs out0 : CBS) (bs : List UInt8) (R : Mem 64 → Prop),
      bs.length = cbs.len.toNat ∧
      (Eq (cbs.At cbsPtr) ⋆ Eq (out0.At outPtr) ⋆ Eq (bs.At cbs.data) ⋆ R) m ∧
      if len.toNat ≤ bs.length then
        ∀ m', (Eq (({ data := cbs.data + len, len := cbs.len - len } : CBS).At cbsPtr) ⋆
          Eq (({ data := cbs.data, len := len } : CBS).At outPtr) ⋆ Eq (bs.At cbs.data) ⋆ R) m' →
          Q (1#32, ()) m'
      else Q (0#32, ()) m

/-- `bssl_cbs_get_bytes` splits `n` bytes into `out` and advances `cbs`, or fails closed (`0`). -/
public theorem bssl_cbs_get_bytes_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslCbsGetBytesSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbs_get_bytes_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, len, ⟨⟩⟩ m Q X ⟨cbs, out0, bs, R, hlen, hm, hpost⟩
  unfold Func.wpRoInd bssl_cbs_get_bytes_body
  by_cases hle : len.toNat ≤ bs.length
  · rw [ite_eq_left hle] at hpost
    have hbv : ¬ (cbs.len < len) := by rw [BitVec.lt_def]; omega
    by_cases hz : len = 0#64
    · subst hz; sym => fsteps; tactic => simp only [BitVec.add_zero]; framecalc
    · sym => fsteps; framecalc
  · rw [ite_eq_right hle] at hpost
    have hbv : cbs.len < len := by rw [BitVec.lt_def]; omega
    sym => fsteps

/-! ## 3. `CBB` Child-Framing Builders Tied to `BoringSsl.Spec` -/

/-- 16-byte root `CBB` header (`is_child = 0`); its 32B `cbb_buffer_st` lives at `p + 16`. -/
@[expose] public def bsslCbbRootHdr (p childPtr : BitVec 64) : Mem 64 → Prop :=
  cell64 p childPtr ⋆ cell (t := i8) (p + 8#64) 0#8 ⋆ region (p + 9#64) 7

/-- 48-byte child `CBB` (`is_child = 1`, `pending_is_asn1 = 0`). -/
@[expose] public def bsslCbbChildSlot (p nextChild basePtr offset : BitVec 64)
    (pendLen : BitVec 8) : Mem 64 → Prop :=
  cell64 p nextChild ⋆ cell (t := i8) (p + 8#64) 1#8 ⋆ region (p + 9#64) 7 ⋆
  Eq (({ base := basePtr, offset := offset, pending_len_len := pendLen,
         _bf_17 := 0#8, _pad0 := 0#48 } : cbb_child_st).At (p + 16#64)) ⋆
  region (p + 40#64) 8

public structure BsslCbbChildLink where
  ptr : BitVec 64
  offset : BitVec 64
  pendLen : BitVec 8

@[expose] public def bsslCbbOptNext : Option BsslCbbChildLink → BitVec 64
  | none => 0#64 | some c => c.ptr

@[expose] public def bsslCbbOptMem (basePtr : BitVec 64) :
    Option BsslCbbChildLink → Mem 64 → Prop
  | none => emp
  | some c => fun m => c.ptr ≠ 0#64 ∧ bsslCbbChildSlot c.ptr 0#64 basePtr c.offset c.pendLen m

@[expose] public def bsslCbbOptPost : Option BsslCbbChildLink → Mem 64 → Prop
  | none => emp | some c => bsslCbbChildSlot c.ptr 0#64 0#64 c.offset c.pendLen

/-- Pure single-child BE length-prefix backpatch (`encodeBE 2 = Spec.encodeU16BE`,
`encodeBE 3 = Spec.encodeU24BE`). -/
@[expose] public def bsslCbbFlushOptPure (bufBs : List UInt8) (baseLen baseCap : BitVec 64) :
    Option BsslCbbChildLink → Option (List UInt8)
  | none => some bufBs
  | some c =>
    let off := c.offset.toNat; let pend := c.pendLen.toNat
    if off + pend < 2 ^ 64 ∧ off + pend ≤ baseLen.toNat ∧ baseLen.toNat ≤ baseCap.toNat then
      let payloadLen := baseLen.toNat - (off + pend)
      if payloadLen < 256 ^ pend then
        some (bufBs.take off ++ CbsCbb.encodeBE pend payloadLen ++ bufBs.drop (off + pend))
      else none
    else none

private theorem cbb_error_zero_iff (b : cbb_buffer_st) :
    ((b._bf_24 >>> 1#32) &&& 1#32 = 0#32) ↔ b.error = 0#1 := by
  have h := c0Bf_extract_shr (uBits := 32) (bitOff := 1) (w := 1) (by decide) (by decide) b._bf_24
  change ((b._bf_24 >>> BitVec.ofNat 32 1) &&& BitVec.ofNat 32 ((1 <<< 1) - 1) = 0#32) ↔ _
  rw [h]; change ((b.error).setWidth 32 = 0#32) ↔ b.error = 0#1
  constructor
  · intro hz; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat hz; have hlt := b.error.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
  · intro h0; rw [h0]; rfl

private theorem bv32_set_bit1_one (u : BitVec 32) :
    (u &&& 4294967293#32) ||| 2#32 = c0BfSet 1 1 u 1#1 := by
  have h1 : (4294967293#32 : BitVec 32) = ~~~((BitVec.allOnes 1).setWidth 32 <<< 1) := by decide
  have h2 : (2#32 : BitVec 32) = (1#1).setWidth 32 <<< 1 := by decide
  rw [h1, h2]; rfl

private theorem zero48_to_root (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Eq ((List.replicate 48 (0 : UInt8)).At p) ⋆ R) m) :
    (bsslCbbRootHdr p 0#64 ⋆
      Eq (({ buf := 0#64, len := 0#64, cap := 0#64, _bf_24 := 0#32, _pad0 := 0#32 } :
        cbb_buffer_st).At (p + 16#64)) ⋆ R) m := by
  have hz : List.replicate 48 (0 : UInt8) =
      Int.toBytes 8 (0#64).toInt ++ (Int.toBytes 1 (0#8).toInt ++ (List.replicate 7 (0 : UInt8) ++
      ({ buf := 0#64, len := 0#64, cap := 0#64, _bf_24 := 0#32, _pad0 := 0#32 } :
        cbb_buffer_st).toBytes)) := by decide
  rw [hz, eq_append_At p _ _ (by decide), Int.toBytes_length,
    eq_append_At (p + 8#64) _ _ (by decide), Int.toBytes_length,
    eq_append_At (p + 8#64 + 1#64) _ _ (by decide), List.length_replicate] at h
  simp only [ptr_add_ofNat_assoc] at h
  have hreg : ∀ m0, Eq ((List.replicate 7 0).At (p + 9#64)) m0 → region (p + 9#64) 7 m0 :=
    fun _ h0 => h0 ▸ ⟨_, rfl, rfl⟩
  have h' := sep_mono hreg (by framecalc using h : (Eq ((List.replicate 7 0).At (p + 9#64)) ⋆
    (cell64 p 0#64 ⋆ cell (t := i8) (p + 8#64) 0#8 ⋆
      Eq (({ buf := 0#64, len := 0#64, cap := 0#64, _bf_24 := 0#32, _pad0 := 0#32 } :
        cbb_buffer_st).At (p + 16#64)) ⋆ R)) m)
  unfold bsslCbbRootHdr; framecalc using h'

private theorem zero48_to_child_init (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Eq ((List.replicate 48 (0 : UInt8)).At p) ⋆ R) m) :
    (cell64 p 0#64 ⋆ cell (t := i8) (p + 8#64) 0#8 ⋆ region (p + 9#64) 7 ⋆
      Eq (({ base := 0#64, offset := 0#64, pending_len_len := 0#8, _bf_17 := 0#8, _pad0 := 0#48 } :
        cbb_child_st).At (p + 16#64)) ⋆ region (p + 40#64) 8 ⋆ R) m := by
  have hz : List.replicate 48 (0 : UInt8) =
      Int.toBytes 8 (0#64).toInt ++ (Int.toBytes 1 (0#8).toInt ++ (List.replicate 7 (0 : UInt8) ++
      (({ base := 0#64, offset := 0#64, pending_len_len := 0#8, _bf_17 := 0#8, _pad0 := 0#48 } :
        cbb_child_st).toBytes ++ List.replicate 8 (0 : UInt8)))) := by decide
  rw [hz, eq_append_At p _ _ (by decide), Int.toBytes_length,
    eq_append_At (p + 8#64) _ _ (by decide), Int.toBytes_length,
    eq_append_At (p + 8#64 + 1#64) _ _ (by decide), List.length_replicate,
    eq_append_At (p + 8#64 + 1#64 + 7#64) _ _ (by decide), cbb_child_st.toBytes_length] at h
  simp only [ptr_add_ofNat_assoc] at h
  have hr7 : ∀ m0, Eq ((List.replicate 7 0).At (p + 9#64)) m0 → region (p + 9#64) 7 m0 :=
    fun _ h0 => h0 ▸ ⟨_, rfl, rfl⟩
  have hr8 : ∀ m0, Eq ((List.replicate 8 0).At (p + 40#64)) m0 → region (p + 40#64) 8 m0 :=
    fun _ h0 => h0 ▸ ⟨_, rfl, rfl⟩
  have h1 : (Eq ((List.replicate 7 0).At (p + 9#64)) ⋆ (Eq ((List.replicate 8 0).At (p + 40#64)) ⋆
      (cell64 p 0#64 ⋆ cell (t := i8) (p + 8#64) 0#8 ⋆
      Eq (({ base := 0#64, offset := 0#64, pending_len_len := 0#8, _bf_17 := 0#8, _pad0 := 0#48 } :
        cbb_child_st).At (p + 16#64)) ⋆ R))) m := by framecalc using h
  have h2 : (region (p + 9#64) 7 ⋆ (region (p + 40#64) 8 ⋆
      (cell64 p 0#64 ⋆ cell (t := i8) (p + 8#64) 0#8 ⋆
      Eq (({ base := 0#64, offset := 0#64, pending_len_len := 0#8, _bf_17 := 0#8, _pad0 := 0#48 } :
        cbb_child_st).At (p + 16#64)) ⋆ R))) m :=
    sep_mono hr7 (sep_mono_r (fun _ x => sep_mono hr8 x) h1)
  fperm h2

private theorem cbbChild_slice16_eq (b o : BitVec 64) (p : BitVec 8) :
    let s : cbb_child_st := cbb_child_st.mk b o p 0#8 0#48
    (s.toBytes.drop 16).take 4 = Int.toBytes 1 p.toInt ++ [0, 0, 0] := by
  intro s; dsimp only [s, cbb_child_st.toBytes]
  have h16 : (Int.toBytes 8 b.toInt ++ Int.toBytes 8 o.toInt).length = 16 := by
    simp [Int.toBytes_length]
  rw [List.drop_left' h16, show Int.toBytes 1 (0#8).toInt = [0] by decide,
    show Int.toBytes 6 (0#48).toInt = [0, 0, 0, 0, 0, 0] by decide, toBytes_1_bv8]
  rfl

private theorem cbbChild_word16_eq (b o : BitVec 64) (p : BitVec 8) :
    let s : cbb_child_st := cbb_child_st.mk b o p 0#8 0#48
    BitVec.ofInt 32 (Int.ofBytes ((s.toBytes.drop 16).take 4)) = p.setWidth 32 := by
  intro s; rw [cbbChild_slice16_eq b o p, toBytes_1_bv8]
  simp only [Int.ofBytes, List.cons_append, List.nil_append, List.foldr,
    UInt8.toNat_ofNat', Nat.mod_eq_of_lt p.isLt, UInt8.toNat_zero,
    Int.ofNat_zero, Int.zero_mul, Int.zero_add]
  apply BitVec.eq_of_toNat_eq; have hlt := p.isLt
  simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : p.toNat < 2 ^ 32)]
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast]

private theorem cbbChild_asn1_zero (b o : BitVec 64) (p : BitVec 8) :
    let s : cbb_child_st := cbb_child_st.mk b o p 0#8 0#48
    (BitVec.ofInt 32 (Int.ofBytes ((s.toBytes.drop 16).take 4)) >>> 8) &&& 1#32 = 0#32 := by
  intro s; rw [cbbChild_word16_eq b o p]
  apply BitVec.eq_of_toNat_eq; have hlt := p.isLt
  simp [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : p.toNat < 2 ^ 32), Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (by omega : p.toNat < 2 ^ 8)]

private theorem cbbChild_clear_asn1 (b o : BitVec 64) (p : BitVec 8) :
    let s : cbb_child_st := cbb_child_st.mk b o p 0#8 0#48
    let ld : BitVec 32 := BitVec.ofInt 32 (Int.ofBytes ((s.toBytes.drop 16).take 4))
    s.toBytes.take 16 ++ Int.toBytes 4 ((ld &&& 4294967039#32) ||| 0#32).toInt ++
      s.toBytes.drop (16 + 4) = s.toBytes := by
  intro s ld
  have hmask : (p.setWidth 32 &&& 4294967039#32) ||| 0#32 = p.setWidth 32 := by
    rw [BitVec.or_zero]; apply BitVec.eq_of_getLsbD_eq; intro k hk
    by_cases hk8 : k < 8
    · have hb : (4294967039#32 : BitVec 32).getLsbD k = true := by revert k; decide
      simp [hk8, hb]
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
        BitVec.getLsbD_of_ge p k (by omega), Bool.false_and]
  have hld : ld = p.setWidth 32 := cbbChild_word16_eq b o p
  have htb : Int.toBytes 4 ((ld &&& 4294967039#32) ||| 0#32).toInt =
      (s.toBytes.drop 16).take 4 := by
    rw [hld, hmask, ← hld]
    exact FC.toBytes_ofInt_ofBytes_eq 4 _ (by
      rw [List.length_take_of_le (by rw [List.length_drop, cbb_child_st.toBytes_length]; decide)])
  rw [htb, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

private theorem zero48_to_child_init_r (p : BitVec 64) {A1 A2 A3 A4 A5 A6 R : Mem 64 → Prop}
    {m : Mem 64}
    (h : (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆
      (bytes p (List.replicate (48#64 : BitVec 64).toNat 0) ⋆ R))))))) m) :
    (cell64 p 0#64 ⋆ cell (t := i8) (p + 8#64) 0#8 ⋆ region (p + 9#64) 7 ⋆
      Eq (({ base := 0#64, offset := 0#64, pending_len_len := 0#8, _bf_17 := 0#8, _pad0 := 0#48 } :
        cbb_child_st).At (p + 16#64)) ⋆
      region (p + 40#64) 8 ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ R) m := by
  dsimp only [bytes] at h; rw [show (48#64 : BitVec 64).toNat = 48 from rfl] at h
  have h' := zero48_to_child_init p
    (by fperm h : (Eq ((List.replicate 48 0).At p) ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ R)) m)
  fperm h'

private theorem buf_split_3 (base : BitVec 64) (bs : List UInt8) (off len : BitVec 64)
    (hle : off.toNat + len.toNat ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    Eq (bs.At base) =
      (Eq ((bs.take off.toNat).At base) ⋆
       Eq (((bs.drop off.toNat).take len.toNat).At (base + off)) ⋆
       Eq ((bs.drop (off.toNat + len.toNat)).At (base + off + len))) := by
  have h1 : bs = bs.take off.toNat ++
      ((bs.drop off.toNat).take len.toNat ++ bs.drop (off.toNat + len.toNat)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hl1 : (bs.take off.toNat).length = off.toNat := List.length_take_of_le (by omega)
  have hl2 : ((bs.drop off.toNat).take len.toNat).length = len.toNat :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hf1 : (bs.take off.toNat).length +
      ((bs.drop off.toNat).take len.toNat ++ bs.drop (off.toNat + len.toNat)).length ≤ 2 ^ 64 := by
    simp [hl1, hl2, List.length_drop]; omega
  have hf2 : ((bs.drop off.toNat).take len.toNat).length +
      (bs.drop (off.toNat + len.toNat)).length ≤ 2 ^ 64 := by
    simp [hl2, List.length_drop]; omega
  funext mx; apply propext; conv => lhs; rw [h1]
  rw [Mem.At_append_sep _ _ base hf1, hl1, BitVec.ofNat_toNat,
    Mem.At_append_sep _ _ _ hf2, hl2, BitVec.ofNat_toNat]
  exact ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem buf_merge_3 (base : BitVec 64) (bs mid : List UInt8) (off len : BitVec 64)
    (hmid : mid.length = len.toNat) (hle : off.toNat + len.toNat ≤ bs.length)
    (hfit : bs.length ≤ 2 ^ 64) :
    (Eq ((bs.take off.toNat).At base) ⋆ Eq (mid.At (base + off)) ⋆
      Eq ((bs.drop (off.toNat + len.toNat)).At (base + off + len))) =
    Eq ((bs.take off.toNat ++ mid ++ bs.drop (off.toNat + len.toNat)).At base) := by
  have hl1 : (bs.take off.toNat).length = off.toNat := List.length_take_of_le (by omega)
  have hf2 : mid.length + (bs.drop (off.toNat + len.toNat)).length ≤ 2 ^ 64 := by
    simp [hmid, List.length_drop]; omega
  have hf1 : (bs.take off.toNat).length +
      (mid ++ bs.drop (off.toNat + len.toNat)).length ≤ 2 ^ 64 := by
    simp [hl1, hmid, List.length_drop]; omega
  funext mx; apply propext
  rw [List.append_assoc, Mem.At_append_sep _ _ base hf1, hl1, BitVec.ofNat_toNat,
    Mem.At_append_sep _ _ _ hf2, hmid, BitVec.ofNat_toNat]
  exact ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem cbb_add_bv_ok {len cap d : BitVec 64} (hok : len.toNat + d.toNat ≤ cap.toNat) :
    ¬ (len + d < len) ∧ ¬ (cap < len + d) ∧ (len + d).toNat = len.toNat + d.toNat := by
  have hcap := cap.isLt
  have hadd : (len + d).toNat = len.toNat + d.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by rw [BitVec.lt_def, hadd]; omega, by rw [BitVec.lt_def, hadd]; omega, hadd⟩

private theorem cbb_add_bv_err {len cap d : BitVec 64}
    (hnok : ¬ (len.toNat + d.toNat ≤ cap.toNat)) (hnw : ¬ (len + d < len)) :
    cap < len + d := by
  have hcap := cap.isLt; have hlen := len.isLt; have hd := d.isLt
  rw [BitVec.lt_def] at hnw ⊢
  by_cases hov : len.toNat + d.toNat < 2 ^ 64
  · rw [BitVec.toNat_add, Nat.mod_eq_of_lt hov]; omega
  · exfalso; apply hnw
    rw [BitVec.toNat_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_dec_pos {rem : BitVec 64} (h : 0#64 < rem) :
    0 < rem.toNat ∧ (rem - 1).toNat = rem.toNat - 1 ∧ (rem - 1#64).toNat = rem.toNat - 1 := by
  rw [BitVec.lt_def, show (0#64 : BitVec 64).toNat = 0 from rfl] at h
  have hle1 : (1#64 : BitVec 64) ≤ rem := by
    rw [BitVec.le_def, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  have h1 : (rem - 1#64).toNat = rem.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le hle1, show (1#64 : BitVec 64).toNat = 1 from rfl]
  exact ⟨h, h1, h1⟩

private theorem pack_optMem_err {cbbPtr : BitVec 64} {c : BsslCbbChildLink}
    {base : cbb_buffer_st} {curB : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hcNz : c.ptr ≠ 0#64)
    (h : (bsslCbbRootHdr cbbPtr 0#64 ⋆ Eq ((base.set_error 1#1).At (cbbPtr + 16#64)) ⋆
      (bsslCbbChildSlot c.ptr 0#64 (cbbPtr + 16#64) c.offset c.pendLen ⋆
        Eq (curB.At base.buf) ⋆ R)) m) :
    (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptMem (cbbPtr + 16#64) (some c) ⋆
      Eq ((base.set_error 1#1).At (cbbPtr + 16#64)) ⋆ Eq (curB.At base.buf) ⋆ R) m := by
  have h1 : (bsslCbbOptMem (cbbPtr + 16#64) (some c) ⋆
      (bsslCbbRootHdr cbbPtr 0#64 ⋆ Eq ((base.set_error 1#1).At (cbbPtr + 16#64)) ⋆
        Eq (curB.At base.buf) ⋆ R)) m := sep_pure_l.mpr ⟨hcNz, by fperm h⟩
  fperm h1

private theorem region0_isSome {F : Mem 64 → Prop} {m : Mem 64} (h : (region 0#64 1 ⋆ F) m) :
    m[0#64]?.isSome = true := by
  obtain ⟨m1, m2, rfl, _, ⟨bs, hbs, rfl⟩, _⟩ := sep_iff.mp h
  have h0 : (bs.At 0#64)[0#64]? = bs[0]? := by
    have hg := get?_At_idx bs 0#64 0 (by decide) (by omega)
    simpa [ExtHashMap.get?_eq_getElem?] using hg
  rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, h0, List.getElem?_eq_getElem (by omega)]
  cases m2[0#64]? <;> rfl

private theorem stackalloc_ne_null {p : BitVec 64} {bs : List UInt8} {m m_all : Mem 64}
    (h0 : m[0#64]?.isSome = true) (hpos : 0 < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (Eq m ⋆ bytes p bs) m_all) : p ≠ 0#64 := by
  intro hp; subst hp
  obtain ⟨m1, m2, _, hdisj, rfl, rfl⟩ := sep_iff.mp hm
  have hb2 : (bs.At 0#64)[0#64]? = some (bs[0]'hpos) := by
    have hg := get?_At_idx bs 0#64 0 (by omega) hfit
    rw [List.getElem?_eq_getElem hpos] at hg; simpa [ExtHashMap.get?_eq_getElem?] using hg
  have hinter := eq_empty_iff_forall_not_mem.mp hdisj 0#64
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hinter
  exact hinter ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr h0,
    ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hb2])⟩

private theorem cbbFlushOptPure_length {bufBs bufBs' : List UInt8} {baseLen baseCap : BitVec 64}
    {ch : Option BsslCbbChildLink} (hlen : bufBs.length = baseCap.toNat)
    (hf : bsslCbbFlushOptPure bufBs baseLen baseCap ch = some bufBs') :
    bufBs'.length = baseCap.toNat := by
  cases ch with
  | none => cases hf; exact hlen
  | some c =>
    unfold bsslCbbFlushOptPure at hf; dsimp only at hf
    split at hf
    · rename_i hc; split at hf
      · cases hf
        rw [List.length_append, List.length_append, List.length_take_of_le (by omega),
          CbsCbb.encodeBE_length, List.length_drop]; omega
      · cases hf
    · cases hf

@[expose] public def bsslCbbGetBaseSpec : Spec [i64] [i64] := fun (cbbPtr, ()) m Q _ =>
  ∃ (nextChild : BitVec 64) (R : Mem 64 → Prop),
    (bsslCbbRootHdr cbbPtr nextChild ⋆ R) m ∧ Q (cbbPtr + 16#64, ()) m

@[expose] public def bsslCbbOnErrorSpec : Spec [i64] [] := fun (cbbPtr, ()) m Q _ =>
  ∃ (nextChild : BitVec 64) (base : cbb_buffer_st) (R : Mem 64 → Prop),
    cbbPtr + 16#64 ≠ 0#64 ∧
    (bsslCbbRootHdr cbbPtr nextChild ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆ R) m ∧
    ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ Eq ((base.set_error 1#1).At (cbbPtr + 16#64)) ⋆ R) m' →
      Q () m'

@[expose] public def bsslCbbInitFixedSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, bufPtr, cap, ()) m Q _ =>
    if cbbPtr = 0#64 then Q (0#32, ()) m
    else ∃ (R : Mem 64 → Prop), (region cbbPtr 48 ⋆ R) m ∧
      ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆
        Eq (({ buf := bufPtr, len := 0#64, cap := cap, _bf_24 := 0#32, _pad0 := 0#32 } :
          cbb_buffer_st).At (cbbPtr + 16#64)) ⋆ R) m' → Q (1#32, ()) m'

@[expose] public def bsslCbbFlushSpec : Spec [i64] [i32] := fun (cbbPtr, ()) m Q _ =>
  if cbbPtr = 0#64 then Q (0#32, ()) m
  else ∃ (ch : Option BsslCbbChildLink) (base : cbb_buffer_st) (R : Mem 64 → Prop),
    cbbPtr + 16#64 ≠ 0#64 ∧
    if base.error ≠ 0#1 then
      (bsslCbbRootHdr cbbPtr (bsslCbbOptNext ch) ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆ R) m ∧
      Q (0#32, ()) m
    else ∃ (bufBs : List UInt8), bufBs.length = base.cap.toNat ∧
      (bsslCbbRootHdr cbbPtr (bsslCbbOptNext ch) ⋆ bsslCbbOptMem (cbbPtr + 16#64) ch ⋆
        Eq (base.At (cbbPtr + 16#64)) ⋆ Eq (bufBs.At base.buf) ⋆ R) m ∧
      match bsslCbbFlushOptPure bufBs base.len base.cap ch with
      | some bufBs' =>
        ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch ⋆
          Eq (base.At (cbbPtr + 16#64)) ⋆ Eq (bufBs'.At base.buf) ⋆ R) m' → Q (1#32, ()) m'
      | none =>
        ∀ (bufBs' : List UInt8) m', bufBs'.length = base.cap.toNat →
          (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptMem (cbbPtr + 16#64) ch ⋆
            Eq ((base.set_error 1#1).At (cbbPtr + 16#64)) ⋆ Eq (bufBs'.At base.buf) ⋆ R) m' →
          Q (0#32, ()) m'

@[expose] public def bsslCbbWithFlush (cbbPtr : BitVec 64) (m : Mem 64) (Q : Post [i32])
    (extraPre : Mem 64 → Prop)
    (cont : Option BsslCbbChildLink → cbb_buffer_st → List UInt8 → (Mem 64 → Prop) → Prop) : Prop :=
  if cbbPtr = 0#64 then Q (0#32, ()) m
  else ∃ (ch : Option BsslCbbChildLink) (base : cbb_buffer_st) (R : Mem 64 → Prop),
    cbbPtr + 16#64 ≠ 0#64 ∧
    if base.error ≠ 0#1 then
      (bsslCbbRootHdr cbbPtr (bsslCbbOptNext ch) ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆
        extraPre ⋆ R) m ∧ Q (0#32, ()) m
    else ∃ (bufBs : List UInt8), bufBs.length = base.cap.toNat ∧
      (bsslCbbRootHdr cbbPtr (bsslCbbOptNext ch) ⋆ bsslCbbOptMem (cbbPtr + 16#64) ch ⋆
        Eq (base.At (cbbPtr + 16#64)) ⋆ Eq (bufBs.At base.buf) ⋆ extraPre ⋆ R) m ∧
      match bsslCbbFlushOptPure bufBs base.len base.cap ch with
      | some bufBs1 => cont ch base bufBs1 R
      | none =>
        ∀ (bufBs' : List UInt8) m', bufBs'.length = base.cap.toNat →
          (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptMem (cbbPtr + 16#64) ch ⋆
            Eq ((base.set_error 1#1).At (cbbPtr + 16#64)) ⋆ Eq (bufBs'.At base.buf) ⋆
            extraPre ⋆ R) m' → Q (0#32, ()) m'

@[expose] public def bsslCbbDiscardChildSpec : Spec [i64] [] := fun (cbbPtr, ()) m Q _ =>
  if cbbPtr = 0#64 then Q () m
  else ∃ (ch : Option BsslCbbChildLink) (base : cbb_buffer_st) (R : Mem 64 → Prop),
    cbbPtr + 16#64 ≠ 0#64 ∧
    if base.error ≠ 0#1 then
      (bsslCbbRootHdr cbbPtr (bsslCbbOptNext ch) ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆ R) m ∧ Q () m
    else match ch with
    | none =>
      (bsslCbbRootHdr cbbPtr 0#64 ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆ R) m ∧ Q () m
    | some c =>
      (bsslCbbRootHdr cbbPtr c.ptr ⋆ bsslCbbOptMem (cbbPtr + 16#64) (some c) ⋆
        Eq (base.At (cbbPtr + 16#64)) ⋆ R) m ∧
      ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost (some c) ⋆
        Eq (({ base with len := c.offset } : cbb_buffer_st).At (cbbPtr + 16#64)) ⋆ R) m' → Q () m'

@[expose] public def bsslCbbAddLenPrefixedSpec : Spec [i64, i64, i8] [i32] :=
  fun (cbbPtr, outPtr, lenLen, ()) m Q _ =>
    if cbbPtr = 0#64 ∨ outPtr = 0#64 then Q (0#32, ()) m
    else bsslCbbWithFlush cbbPtr m Q (region outPtr 48) fun ch base bufBs1 R =>
      if base.buf = 0#64 then
        ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch ⋆
          Eq (base.At (cbbPtr + 16#64)) ⋆ Eq (bufBs1.At base.buf) ⋆ region outPtr 48 ⋆ R) m' →
          Q (0#32, ()) m'
      else if base.len.toNat + lenLen.toNat ≤ base.cap.toNat then
        let bufBs2 := bufBs1.take base.len.toNat ++ List.replicate lenLen.toNat 0 ++
          bufBs1.drop (base.len.toNat + lenLen.toNat)
        ∀ m', (bsslCbbRootHdr cbbPtr outPtr ⋆
          bsslCbbChildSlot outPtr 0#64 (cbbPtr + 16#64) base.len lenLen ⋆ bsslCbbOptPost ch ⋆
          Eq (({ base with len := base.len + lenLen.setWidth 64 } : cbb_buffer_st).At
            (cbbPtr + 16#64)) ⋆ Eq (bufBs2.At base.buf) ⋆ R) m' → Q (1#32, ()) m'
      else
        ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch ⋆
          Eq ((base.set_error 1#1).At (cbbPtr + 16#64)) ⋆ Eq (bufBs1.At base.buf) ⋆
          region outPtr 48 ⋆ R) m' → Q (0#32, ()) m'

@[expose] public def bsslCbbAddBytesSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, dataPtr, len, ()) m Q _ =>
    ∃ (dataBs : List UInt8), dataBs.length = len.toNat ∧
      bsslCbbWithFlush cbbPtr m Q (Eq (dataBs.At dataPtr)) fun ch base bufBs1 R =>
        if 0 < len.toNat ∧ (dataPtr = 0#64 ∨ base.buf = 0#64) then
          ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch ⋆
            Eq ((base.set_error 1#1).At (cbbPtr + 16#64)) ⋆ Eq (bufBs1.At base.buf) ⋆
            Eq (dataBs.At dataPtr) ⋆ R) m' → Q (0#32, ()) m'
        else if base.len.toNat + len.toNat ≤ base.cap.toNat then
          let bufBs2 := bufBs1.take base.len.toNat ++ dataBs ++
            bufBs1.drop (base.len.toNat + len.toNat)
          ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch ⋆
            Eq (({ base with len := base.len + len } : cbb_buffer_st).At (cbbPtr + 16#64)) ⋆
            Eq (bufBs2.At base.buf) ⋆ Eq (dataBs.At dataPtr) ⋆ R) m' → Q (1#32, ()) m'
        else
          ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch ⋆
            Eq ((base.set_error 1#1).At (cbbPtr + 16#64)) ⋆ Eq (bufBs1.At base.buf) ⋆
            Eq (dataBs.At dataPtr) ⋆ R) m' → Q (0#32, ()) m'

@[expose] public def bsslCbbAddU8Spec : Spec [i64, i8] [i32] := fun (cbbPtr, v, ()) m Q _ =>
  bsslCbbWithFlush cbbPtr m Q (region 0#64 1) fun ch base bufBs1 R =>
    if base.buf ≠ 0#64 ∧ base.len.toNat + 1 ≤ base.cap.toNat then
      let bufBs2 := bufBs1.take base.len.toNat ++ [UInt8.ofNat v.toNat] ++
        bufBs1.drop (base.len.toNat + 1)
      ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch ⋆
        Eq (({ base with len := base.len + 1#64 } : cbb_buffer_st).At (cbbPtr + 16#64)) ⋆
        Eq (bufBs2.At base.buf) ⋆ region 0#64 1 ⋆ R) m' → Q (1#32, ()) m'
    else
      ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch ⋆
        Eq ((base.set_error 1#1).At (cbbPtr + 16#64)) ⋆ Eq (bufBs1.At base.buf) ⋆
        region 0#64 1 ⋆ R) m' → Q (0#32, ()) m'

@[expose] public def bsslCbbAddU16Spec : Spec [i64, i16] [i32] := fun (cbbPtr, v, ()) m Q _ =>
  bsslCbbWithFlush cbbPtr m Q (region 0#64 1) fun ch base bufBs1 R =>
    if base.buf ≠ 0#64 ∧ base.len.toNat + 2 ≤ base.cap.toNat then
      let bufBs2 := bufBs1.take base.len.toNat ++ Spec.encodeU16BE v.toNat ++
        bufBs1.drop (base.len.toNat + 2)
      ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch ⋆
        Eq (({ base with len := base.len + 2#64 } : cbb_buffer_st).At (cbbPtr + 16#64)) ⋆
        Eq (bufBs2.At base.buf) ⋆ region 0#64 1 ⋆ R) m' → Q (1#32, ()) m'
    else
      ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch ⋆
        Eq ((base.set_error 1#1).At (cbbPtr + 16#64)) ⋆ Eq (bufBs1.At base.buf) ⋆
        region 0#64 1 ⋆ R) m' → Q (0#32, ()) m'

@[expose] public def bsslCbbAddU24Spec : Spec [i64, i32] [i32] := fun (cbbPtr, v, ()) m Q _ =>
  bsslCbbWithFlush cbbPtr m Q (region 0#64 1) fun ch base bufBs1 R =>
    if v.toNat < 2 ^ 24 ∧ base.buf ≠ 0#64 ∧ base.len.toNat + 3 ≤ base.cap.toNat then
      let bufBs2 := bufBs1.take base.len.toNat ++ Spec.encodeU24BE v.toNat ++
        bufBs1.drop (base.len.toNat + 3)
      ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch ⋆
        Eq (({ base with len := base.len + 3#64 } : cbb_buffer_st).At (cbbPtr + 16#64)) ⋆
        Eq (bufBs2.At base.buf) ⋆ region 0#64 1 ⋆ R) m' → Q (1#32, ()) m'
    else
      ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch ⋆
        Eq ((base.set_error 1#1).At (cbbPtr + 16#64)) ⋆ Eq (bufBs1.At base.buf) ⋆
        region 0#64 1 ⋆ R) m' → Q (0#32, ()) m'

@[expose] public def bsslCbbFinishSpec : Spec [i64, i64, i64] [i32] :=
  fun (cbbPtr, outDataPtr, outLenPtr, ()) m Q _ =>
    if cbbPtr = 0#64 then Q (0#32, ()) m
    else ∃ (ch : Option BsslCbbChildLink) (base : cbb_buffer_st) (bufBs : List UInt8)
      (d0 l0 : BitVec 64) (R : Mem 64 → Prop),
      cbbPtr + 16#64 ≠ 0#64 ∧ base.error = 0#1 ∧ bufBs.length = base.cap.toNat ∧
      let outDataMem := if outDataPtr = 0#64 then emp else cell64 outDataPtr d0
      let outLenMem := if outLenPtr = 0#64 then emp else cell64 outLenPtr l0
      (bsslCbbRootHdr cbbPtr (bsslCbbOptNext ch) ⋆ bsslCbbOptMem (cbbPtr + 16#64) ch ⋆
        Eq (base.At (cbbPtr + 16#64)) ⋆ Eq (bufBs.At base.buf) ⋆ outDataMem ⋆ outLenMem ⋆ R) m ∧
      match bsslCbbFlushOptPure bufBs base.len base.cap ch with
      | some bufBs' =>
        let outDataPost := if outDataPtr = 0#64 then emp else cell64 outDataPtr base.buf
        let outLenPost := if outLenPtr = 0#64 then emp else cell64 outLenPtr base.len
        ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch ⋆
          Eq (({ base with buf := 0#64 } : cbb_buffer_st).At (cbbPtr + 16#64)) ⋆
          Eq (bufBs'.At base.buf) ⋆ outDataPost ⋆ outLenPost ⋆ R) m' → Q (1#32, ()) m'
      | none =>
        ∀ (bufBs' : List UInt8) m', bufBs'.length = base.cap.toNat →
          (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptMem (cbbPtr + 16#64) ch ⋆
            Eq ((base.set_error 1#1).At (cbbPtr + 16#64)) ⋆ Eq (bufBs'.At base.buf) ⋆
            outDataMem ⋆ outLenMem ⋆ R) m' → Q (0#32, ()) m'

private theorem cbb_get_base_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslCbbGetBaseSpec a m Q X → Func.wpRoInd ro Γ Ψ cbb_get_base_body a m Q X := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X ⟨nextChild, R, hm, hQ⟩
  unfold Func.wpRoInd cbb_get_base_body bsslCbbRootHdr at *; sym => fsteps

private theorem cbb_on_error_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGetBase : Γ.Has "cbb_get_base" bsslCbbGetBaseSpec) :
    ∀ a m Q X, bsslCbbOnErrorSpec a m Q X → Func.wpRoInd ro Γ Ψ cbb_on_error_body a m Q X := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X ⟨nextChild, base, R, hne, hm, hQ⟩
  unfold Func.wpRoInd cbb_on_error_body
  sym =>
    fsteps; fcall hGetBase
    ftactic => unfold bsslCbbRootHdr at hm hQ
    fsteps; tactic =>
      dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one base._bf_24]; framecalc

/-- `bssl_cbb_init_fixed(cbb, buf, cap)` rejects null `cbb` or zeroes & initializes root `CBB`. -/
public theorem bssl_cbb_init_fixed_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslCbbInitFixedSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbb_init_fixed_body a m Q X := by
  rintro ⟨cbbPtr, bufPtr, cap, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_cbb_init_fixed_body
  by_cases hnull : cbbPtr = 0#64
  · rw [bsslCbbInitFixedSpec, ite_eq_left hnull] at hspec; subst hnull; sym => fsteps
  · rw [bsslCbbInitFixedSpec, ite_eq_right hnull] at hspec; rcases hspec with ⟨R, hm, hQ⟩
    sym =>
      fsteps; fcall! hZero
      ftactic =>
        have hmRoot := zero48_to_root cbbPtr hm; clear hm; unfold bsslCbbRootHdr at hmRoot hQ
      fsteps; tactic =>
        have hz1 : ((0#32 : BitVec 32) &&& 4294967294#32) ||| 0#32 = 0#32 := by decide
        have hz2 : ((0#32 : BitVec 32) &&& 4294967293#32) ||| 0#32 = 0#32 := by decide
        simp only [hz1, hz2] at *; framecalc

set_option maxHeartbeats 400000 in
/-- `bssl_cbb_flush(cbb)` backpatches an active child's big-endian length prefix (`pendLen` B)
or latches `base.error = 1` on bounds/length overflow. -/
public theorem bssl_cbb_flush_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGetBase : Γ.Has "cbb_get_base" bsslCbbGetBaseSpec)
    (hOnErr : Γ.Has "cbb_on_error" bsslCbbOnErrorSpec) :
    ∀ a m Q X, bsslCbbFlushSpec a m Q X → Func.wpRoInd ro Γ Ψ bssl_cbb_flush_body a m Q X := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_cbb_flush_body
  by_cases hcNull : cbbPtr = 0#64
  · rw [bsslCbbFlushSpec, ite_eq_left hcNull] at hspec; subst hcNull; sym => fsteps
  rw [bsslCbbFlushSpec, ite_eq_right hcNull] at hspec
  rcases hspec with ⟨ch, base, R, hne16, hbody⟩
  by_cases herr : base.error ≠ 0#1
  · rw [ite_eq_left herr] at hbody; rcases hbody with ⟨hm, hQ⟩
    have hbfNe : (base._bf_24 >>> 1#32) &&& 1#32 ≠ 0#32 :=
      fun h => herr ((cbb_error_zero_iff base).mp h)
    sym => fsteps; fcall hGetBase; fsteps
  · have herr0 : base.error = 0#1 := by
      cases h : base.error == 0#1
      · exfalso; exact herr (by intro h0; simp [h0] at h)
      · exact eq_of_beq h
    have hbfEq : (base._bf_24 >>> 1#32) &&& 1#32 = 0#32 := (cbb_error_zero_iff base).mpr herr0
    rw [ite_eq_right herr] at hbody; rcases hbody with ⟨bufBs, hbufL, hm0, hpost⟩
    have hfitBuf : bufBs.length ≤ 2 ^ 64 := hbufL ▸ Nat.le_of_lt base.cap.isLt
    cases ch with
    | none =>
      simp only [bsslCbbOptNext, bsslCbbOptMem, bsslCbbOptPost, bsslCbbFlushOptPure,
        sep_emp] at hm0 hpost
      sym =>
        fsteps_nogrp; fcall hGetBase; fsteps_nogrp; ftactic =>
          refine wpRoInd_loop_group (ts := []) (fun n _ m' => n = 0 ∧ m' = m)
            (fun J _ _ _ _ ⟨_, rfl⟩ => by
              unfold bsslCbbRootHdr at hm0 hpost; sym => fsteps; tactic => exact hm0)
            (fun J hJ => by sym => fsteps; tactic => exact hJ 0 () m ⟨rfl, rfl⟩)
    | some c =>
      have hm1 : (bsslCbbOptMem (cbbPtr + 16#64) (some c) ⋆
          (bsslCbbRootHdr cbbPtr c.ptr ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆
            Eq (bufBs.At base.buf) ⋆ R)) m := by simp only [bsslCbbOptNext] at hm0; fperm hm0
      unfold bsslCbbOptMem at hm1; obtain ⟨hcNz, hmC⟩ := sep_pure_l.mp hm1
      clear hm0 hm1
      have hpendNat : (c.pendLen.setWidth 64).toNat = c.pendLen.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans c.pendLen.isLt (by decide))]
      let InvOut : Nat → Tup Val [] → Mem 64 → Prop := fun n _ m' =>
        (n = 1 ∧ m' = m) ∨
        (n = 0 ∧ ∃ bufBs', bsslCbbFlushOptPure bufBs base.len base.cap (some c) = some bufBs' ∧
          (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbChildSlot c.ptr 0#64 0#64 c.offset c.pendLen ⋆
            Eq (base.At (cbbPtr + 16#64)) ⋆ Eq (bufBs'.At base.buf) ⋆ R) m')
      sym =>
        fsteps_nogrp; fcall hGetBase using hmC; fsteps_nogrp; ftactic =>
          refine wpRoInd_loop_group (ts := []) InvOut (fun J n _ m' ih hInv => ?_)
            (fun J hJ => by sym => fsteps; tactic => exact hJ 1 () m (Or.inl ⟨rfl, rfl⟩))
        · tactic =>
            rcases hInv with ⟨rfl, hmEq⟩ | ⟨rfl, bufBs', hfl, hmDone⟩
            · subst hmEq
              have hUnp : (cell64 cbbPtr c.ptr ⋆ cell (t := i8) (cbbPtr + 8#64) 0#8 ⋆
                  region (cbbPtr + 9#64) 7 ⋆ cell64 c.ptr 0#64 ⋆
                  cell (t := i8) (c.ptr + 8#64) 1#8 ⋆ region (c.ptr + 9#64) 7 ⋆
                  Eq (({ base := cbbPtr + 16#64, offset := c.offset, pending_len_len := c.pendLen,
                         _bf_17 := 0#8, _pad0 := 0#48 } : cbb_child_st).At (c.ptr + 16#64)) ⋆
                  region (c.ptr + 40#64) 8 ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆
                  Eq (bufBs.At base.buf) ⋆ R) m' := by
                unfold bsslCbbRootHdr bsslCbbChildSlot at hmC; framecalc using hmC
              clear hmC
              exact (by
                sym =>
                  fsteps_nogrp; ftactic =>
                    refine wpRoInd_loop_group (ts := [i64, i64])
                      (fun n (par, cur, ()) mw => n = 0 ∧ par = cbbPtr ∧ cur = c.ptr ∧ mw = m')
                      (fun JW _ (par, cur, ()) mw _ hW => ?_)
                      (fun JW hJW => by
                        sym => fsteps; tactic =>
                          exact hJW 0 (cbbPtr, c.ptr, ()) m' ⟨rfl, rfl, rfl, rfl⟩)
                  · tactic =>
                      rename_i hn0 hpar hcur hmw; rw [hpar, hcur, hmw]
                      have hAsn1 := cbbChild_asn1_zero (cbbPtr + 16#64) c.offset c.pendLen
                      have mkErr : ∀ (curB : List UInt8) mE, curB.length = base.cap.toNat →
                          bsslCbbFlushOptPure bufBs base.len base.cap (some c) = none →
                          (bsslCbbRootHdr cbbPtr c.ptr ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆
                            (bsslCbbChildSlot c.ptr 0#64 (cbbPtr + 16#64) c.offset c.pendLen ⋆
                              Eq (curB.At base.buf) ⋆ R)) mE →
                          wpRoInd ro Γ Ψ Q X (Expr.call "cbb_on_error" (as := [i64]) (bs := [])
                            (Arg.var cbbPtr, ()) fun _ =>
                              Expr.ret (rs := [i32]) (Arg.imm 0#32, PUnit.unit)) mE := by
                        intro curB mE hL hNone hmE; rw [hNone] at hpost
                        sym => fcall hOnErr using hmE; fsteps; tactic =>
                          exact hpost curB _ hL (pack_optMem_err hcNz (by framecalc using hm))
                      by_cases hcond : c.offset.toNat + c.pendLen.toNat < 2 ^ 64 ∧
                          c.offset.toNat + c.pendLen.toNat ≤ base.len.toNat ∧
                          base.len.toNat ≤ base.cap.toNat
                      · obtain ⟨hnot1, hnot2, hcsNat⟩ := cbb_add_bv_ok (len := c.offset)
                          (cap := base.len) (d := c.pendLen.setWidth 64)
                          (by rw [hpendNat]; exact hcond.2.1)
                        rw [hpendNat] at hcsNat
                        have hnot3 : ¬ (base.cap < base.len) := by
                          rw [BitVec.lt_def]; exact Nat.not_lt.mpr hcond.2.2
                        let origLen := base.len.toNat - (c.offset.toNat + c.pendLen.toNat)
                        let InvB : Tup Val [i64, i64] → Mem 64 → Prop := fun (vLen, rem, ()) mB =>
                          rem.toNat ≤ c.pendLen.toNat ∧
                          vLen.toNat = origLen / 256 ^ (c.pendLen.toNat - rem.toNat) ∧
                          let bNow := bufBs.take (c.offset.toNat + rem.toNat) ++
                            CbsCbb.encodeBE (c.pendLen.toNat - rem.toNat) origLen ++
                            bufBs.drop (c.offset.toNat + c.pendLen.toNat)
                          bNow.length = base.cap.toNat ∧
                          (cell64 cbbPtr c.ptr ⋆ cell (t := i8) (cbbPtr + 8#64) 0#8 ⋆
                            region (cbbPtr + 9#64) 7 ⋆ cell64 c.ptr 0#64 ⋆
                            cell (t := i8) (c.ptr + 8#64) 1#8 ⋆ region (c.ptr + 9#64) 7 ⋆
                            Eq (({ base := cbbPtr + 16#64, offset := c.offset,
                                   pending_len_len := c.pendLen,
                                   _bf_17 := 0#8, _pad0 := 0#48 } : cbb_child_st).At
                              (c.ptr + 16#64)) ⋆
                            region (c.ptr + 40#64) 8 ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆
                            Eq (bNow.At base.buf) ⋆ R) mB
                        exact (by
                          sym =>
                            fsteps; ftactic =>
                              refine wpRoInd_loop_inv (ts := [i64, i64]) InvB
                                (fun (_, rem, ()) _ => rem.toNat)
                                (fun JB hJB => ?_) (fun JB (vLen, rem, ()) mB hInvB ihB => ?_)
                            · fsteps; tactic =>
                                refine ⟨Nat.le_of_eq hpendNat, ?_, ?_, ?_⟩
                                · simp only [hpendNat, Nat.sub_self, Nat.pow_zero, Nat.div_one,
                                    origLen]
                                  rw [BitVec.toNat_sub_of_le
                                    (by rw [BitVec.le_def, hcsNat]; exact hcond.2.1), hcsNat]
                                · simp only [hpendNat, Nat.sub_self, CbsCbb.encodeBE,
                                    List.append_nil, List.take_append_drop, hbufL]
                                · simp only [hpendNat, Nat.sub_self, CbsCbb.encodeBE,
                                    List.append_nil, List.take_append_drop]; framecalc
                            · ftactic => rename_i hremLe hvLenEq hbNowL hmB
                              fsteps
                              · tactic => obtain ⟨hpos, hrm1, _⟩ := bv64_dec_pos ‹0#64 < rem›; omega
                              · tactic =>
                                  obtain ⟨hremPos, hrm1, hrm1'⟩ := bv64_dec_pos ‹0#64 < rem›
                                  have hoffRm : (c.offset + (rem - 1#64)).toNat =
                                      c.offset.toNat + (rem.toNat - 1) := by
                                    rw [(cbb_add_bv_ok (len := c.offset) (cap := base.len)
                                      (d := rem - 1#64) (by rw [hrm1']; omega)).2.2, hrm1']
                                  have hkSucc : c.pendLen.toNat - (rem - 1).toNat =
                                      (c.pendLen.toNat - rem.toNat) + 1 := by omega
                                  have hbyte : ((vLen &&& 0xff#64).setWidth 8).toNat =
                                      (origLen / 256 ^ (c.pendLen.toNat - rem.toNat)) % 256 := by
                                    have hb := bv_low_byte vLen (by decide); rwa [hvLenEq] at hb
                                  refine ⟨by rw [hrm1]; omega, ?_, ?_, ?_⟩
                                  · rw [hkSucc, BitVec.toNat_ushiftRight,
                                      Nat.shiftRight_eq_div_pow,
                                      show 2 ^ ((BitVec.signExtend 64 (8 : BitVec 32)).toNat % 64) =
                                        256 by decide,
                                      hvLenEq, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
                                  · rw [List.length_append, List.length_append,
                                      List.length_take_of_le (by omega),
                                      CbsCbb.encodeBE_length, List.length_drop]; omega
                                  · refine sep_eq_target1 (by framecalc) ?_
                                    fold_pk; rw [hoffRm, toBytes_1_bv8, hbyte, hkSucc, hrm1]
                                    have hPre :
                                        (bufBs.take (c.offset.toNat + rem.toNat)).length =
                                        c.offset.toNat + rem.toNat :=
                                      List.length_take_of_le (by omega)
                                    have htk : List.take (c.offset.toNat + (rem.toNat - 1))
                                        (bufBs.take (c.offset.toNat + rem.toNat) ++
                                        CbsCbb.encodeBE (c.pendLen.toNat - rem.toNat) origLen ++
                                        bufBs.drop (c.offset.toNat + c.pendLen.toNat)) =
                                        bufBs.take (c.offset.toNat + (rem.toNat - 1)) := by
                                      rw [List.append_assoc,
                                        List.take_append_of_le_length (by omega),
                                        List.take_take, Nat.min_eq_left (by omega)]
                                    have hdp : List.drop (c.offset.toNat + (rem.toNat - 1) + 1)
                                        (bufBs.take (c.offset.toNat + rem.toNat) ++
                                        CbsCbb.encodeBE (c.pendLen.toNat - rem.toNat) origLen ++
                                        bufBs.drop (c.offset.toNat + c.pendLen.toNat)) =
                                        CbsCbb.encodeBE (c.pendLen.toNat - rem.toNat) origLen ++
                                        bufBs.drop (c.offset.toNat + c.pendLen.toNat) := by
                                      rw [show c.offset.toNat + (rem.toNat - 1) + 1 =
                                        c.offset.toNat + rem.toNat by omega,
                                        List.append_assoc, List.drop_left' hPre]
                                    rw [htk, hdp, ← CbsCbb.encodeBE_cons_step]
                                    simp only [List.append_assoc, List.cons_append, List.nil_append]
                              · tactic =>
                                  have hrem0 : rem.toNat = 0 := by
                                    have hnp : ¬ (0 < rem.toNat) := ‹¬ (0#64 < rem)›; omega
                                  simp only [hrem0, Nat.add_zero, Nat.sub_zero]
                                    at hvLenEq hbNowL hmB
                                  have hgePow : ¬ (origLen < 256 ^ c.pendLen.toNat) := by
                                    intro hlt; apply hc; apply BitVec.eq_of_toNat_eq
                                    rw [hvLenEq, Nat.div_eq_of_lt hlt]; rfl
                                  have hfl : bsslCbbFlushOptPure bufBs base.len base.cap (some c) =
                                      none := by
                                    unfold bsslCbbFlushOptPure; dsimp only
                                    rw [ite_eq_left hcond, ite_eq_right hgePow]
                                  exact mkErr _ mB hbNowL hfl (by
                                    unfold bsslCbbRootHdr bsslCbbChildSlot; fperm hmB)
                              · tactic =>
                                  rename_i mFin hmFin
                                  have hrem0 : rem.toNat = 0 := by
                                    have hnp : ¬ (0 < rem.toNat) := ‹¬ (0#64 < rem)›; omega
                                  simp only [hrem0, Nat.add_zero, Nat.sub_zero]
                                    at hvLenEq hbNowL hmFin
                                  have hltPow : origLen < 256 ^ c.pendLen.toNat := by
                                    have hv0 : vLen = 0#64 := Classical.not_not.mp hc
                                    have h0 : origLen / 256 ^ c.pendLen.toNat = 0 := by
                                      rw [← hvLenEq, hv0]; rfl
                                    exact (Nat.div_eq_zero_iff.mp h0).resolve_left
                                      (Nat.ne_of_gt (Nat.pow_pos (by decide)))
                                  have hfl : bsslCbbFlushOptPure bufBs base.len base.cap (some c) =
                                      some (bufBs.take c.offset.toNat ++
                                        CbsCbb.encodeBE c.pendLen.toNat origLen ++
                                        bufBs.drop (c.offset.toNat + c.pendLen.toNat)) := by
                                    unfold bsslCbbFlushOptPure; dsimp only
                                    rw [ite_eq_left hcond, ite_eq_left hltPow]
                                  refine ih 0 () mFin (by decide) (Or.inr ⟨rfl, _, hfl, ?_⟩)
                                  unfold bsslCbbRootHdr bsslCbbChildSlot; framecalc using hmFin)
                      · have hfl : bsslCbbFlushOptPure bufBs base.len base.cap (some c) = none := by
                          unfold bsslCbbFlushOptPure; dsimp only; rw [ite_eq_right hcond]
                        have hdoErr := mkErr bufBs m' hbufL hfl (by
                          unfold bsslCbbRootHdr bsslCbbChildSlot; fperm hUnp)
                        by_cases h1 : c.offset + c.pendLen.setWidth 64 < c.offset
                        · exact (by sym => fsteps; ftactic => exact hdoErr)
                        · by_cases h2 : base.len < c.offset + c.pendLen.setWidth 64
                          · exact (by sym => fsteps; ftactic => exact hdoErr)
                          · have h3 : base.cap < base.len := by
                              by_cases hle : c.offset.toNat + c.pendLen.toNat ≤ base.len.toNat
                              · have := base.len.isLt; rw [BitVec.lt_def]; omega
                              · exact False.elim (h2 (cbb_add_bv_err (by rwa [hpendNat]) h1))
                            exact (by sym => fsteps; ftactic => exact hdoErr))
            · rw [hfl] at hpost
              exact (by
                unfold bsslCbbRootHdr at hmDone hpost; unfold bsslCbbOptPost at hpost
                sym => fsteps; tactic => exact hmDone)

/-- `bssl_cbb_discard_child(cbb)` rewinds `base->len` to the active child's `offset` and detaches
the child (`child = 0`, `child.base = 0`). -/
public theorem bssl_cbb_discard_child_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGetBase : Γ.Has "cbb_get_base" bsslCbbGetBaseSpec) :
    ∀ a m Q X, bsslCbbDiscardChildSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbb_discard_child_body a m Q X := by
  rintro ⟨cbbPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_cbb_discard_child_body
  by_cases hcNull : cbbPtr = 0#64
  · rw [bsslCbbDiscardChildSpec, ite_eq_left hcNull] at hspec; subst hcNull; sym => fsteps
  rw [bsslCbbDiscardChildSpec, ite_eq_right hcNull] at hspec
  rcases hspec with ⟨ch, base, R, hne16, hbody⟩
  by_cases herr : base.error ≠ 0#1
  · rw [ite_eq_left herr] at hbody; rcases hbody with ⟨hm, hQ⟩
    have hbfNe : (base._bf_24 >>> 1#32) &&& 1#32 ≠ 0#32 :=
      fun h => herr ((cbb_error_zero_iff base).mp h)
    sym => fsteps; fcall hGetBase; fsteps
  · have herr0 : base.error = 0#1 := by
      cases h : base.error == 0#1
      · exfalso; exact herr (by intro h0; simp [h0] at h)
      · exact eq_of_beq h
    have hbfEq : (base._bf_24 >>> 1#32) &&& 1#32 = 0#32 := (cbb_error_zero_iff base).mpr herr0
    rw [ite_eq_right herr] at hbody
    cases ch with
    | none =>
      rcases hbody with ⟨hm, hQ⟩
      sym =>
        fsteps; fcall hGetBase
        ftactic => unfold bsslCbbRootHdr at hm
        fsteps
    | some c =>
      rcases hbody with ⟨hm, hQ⟩
      have hm1 : (bsslCbbOptMem (cbbPtr + 16#64) (some c) ⋆
          (bsslCbbRootHdr cbbPtr c.ptr ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆ R)) m := by fperm hm
      unfold bsslCbbOptMem at hm1; obtain ⟨hcNz, hmC⟩ := sep_pure_l.mp hm1
      clear hm hm1
      let base' : cbb_buffer_st := { base with len := c.offset }
      let InvOut : Nat → Tup Val [] → Mem 64 → Prop := fun n _ m' =>
        (n = 1 ∧ (bsslCbbRootHdr cbbPtr c.ptr ⋆
          bsslCbbChildSlot c.ptr 0#64 (cbbPtr + 16#64) c.offset c.pendLen ⋆
          Eq (base'.At (cbbPtr + 16#64)) ⋆ R) m') ∨
        (n = 0 ∧ (bsslCbbRootHdr cbbPtr 0#64 ⋆
          bsslCbbChildSlot c.ptr 0#64 0#64 c.offset c.pendLen ⋆
          Eq (base'.At (cbbPtr + 16#64)) ⋆ R) m')
      sym =>
        fsteps_nogrp; fcall hGetBase using hmC
        ftactic => unfold bsslCbbRootHdr bsslCbbChildSlot at hmC
        fsteps_nogrp; ftactic =>
          refine wpRoInd_loop_group (ts := []) InvOut (fun J n _ m' ih hInv => ?_)
            (fun J hJ => by
              sym => fsteps; tactic =>
                refine hJ 1 () _ (Or.inl ⟨rfl, ?_⟩)
                unfold bsslCbbRootHdr bsslCbbChildSlot; dsimp only [base']; framecalc)
        · tactic =>
            rcases hInv with ⟨rfl, hm1'⟩ | ⟨rfl, hmDone⟩
            · unfold bsslCbbRootHdr bsslCbbChildSlot at hm1'
              exact (by
                sym =>
                  fsteps_nogrp; ftactic =>
                    refine wpRoInd_loop_group
                      (fun n (par, cur, ()) mw => n = 0 ∧ par = cbbPtr ∧ cur = c.ptr ∧ mw = m')
                      (fun JW _ (par, cur, ()) mw _ ⟨_, rfl, rfl, rfl⟩ => by
                        sym => fsteps; tactic =>
                          rename_i mPop hmPop; refine ih 0 () mPop (by decide) (Or.inr ⟨rfl, ?_⟩)
                          unfold bsslCbbRootHdr bsslCbbChildSlot; framecalc using hmPop)
                      (fun JW hJW => by
                        sym => fsteps; tactic =>
                          exact hJW 0 (cbbPtr, c.ptr, ()) m' ⟨rfl, rfl, rfl, rfl⟩))
            · unfold bsslCbbRootHdr at hmDone hQ; unfold bsslCbbOptPost at hQ
              exact (by sym => fsteps; tactic => exact hmDone)

private theorem wpRoInd_cbb_flush_guard {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hFlush : Γ.Has "bssl_cbb_flush" bsslCbbFlushSpec)
    {cbbPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    {extraPre : Mem 64 → Prop} {k : Expr Val Cont [i32]}
    {cont : Option BsslCbbChildLink → cbb_buffer_st → List UInt8 → (Mem 64 → Prop) → Prop}
    (hcNz : cbbPtr ≠ 0#64) (hpre : bsslCbbWithFlush cbbPtr m Q extraPre cont)
    (hk : ∀ ch base bufBs1 R m1,
      cbbPtr + 16#64 ≠ 0#64 → base.error = 0#1 → bufBs1.length = base.cap.toNat →
      (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch ⋆
        Eq (base.At (cbbPtr + 16#64)) ⋆ Eq (bufBs1.At base.buf) ⋆ extraPre ⋆ R) m1 →
      cont ch base bufBs1 R → wpRoInd ro Γ Ψ Q X k m1) :
    wpRoInd ro Γ Ψ Q X
      (Expr.call "bssl_cbb_flush" (as := [i64]) (bs := [i32]) (Arg.var cbbPtr, ()) fun p =>
        Expr.let_ (op2 (.ne i32) (Arg.var p.fst) (Arg.imm 0#32)) fun p1 =>
        Expr.jnz (Arg.var p1.fst) k (Expr.ret (Arg.imm 0#32, ()))) m := by
  rw [bsslCbbWithFlush, ite_eq_right hcNz] at hpre
  rcases hpre with ⟨ch, base, R, hne16, hbody⟩
  refine FC.Head.head_wpRoInd_call rfl (hFlush _ m _ X ?_)
  dsimp only [bsslCbbFlushSpec, vals, Arg.val]; rw [ite_eq_right hcNz]
  refine ⟨ch, base, extraPre ⋆ R, hne16, ?_⟩
  by_cases herr : base.error ≠ 0#1
  · rw [ite_eq_left herr] at hbody ⊢; rcases hbody with ⟨hm, hQ⟩
    exact ⟨by framecalc using hm, by sym => fsteps⟩
  · have herr0 : base.error = 0#1 := by
      cases h : base.error == 0#1
      · exfalso; exact herr (by intro h0; simp [h0] at h)
      · exact eq_of_beq h
    rw [ite_eq_right herr] at hbody ⊢; rcases hbody with ⟨bufBs, hbufL, hm, hmatch⟩
    refine ⟨bufBs, hbufL, by framecalc using hm, ?_⟩
    cases hfl : bsslCbbFlushOptPure bufBs base.len base.cap ch with
    | none =>
      rw [hfl] at hmatch; intro bufBs' m' hbufL' hm'
      have hq := hmatch bufBs' m' hbufL' (by framecalc using hm')
      sym => fsteps; tactic => exact hq
    | some bufBs1 =>
      rw [hfl] at hmatch; intro m1 hm1
      have hbuf1L := cbbFlushOptPure_length hbufL hfl
      have hk1 := hk ch base bufBs1 R m1 hne16 herr0 hbuf1L (by framecalc using hm1) hmatch
      sym => fsteps; ftactic => exact hk1

private theorem cbb_add_length_prefixed_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFlush : Γ.Has "bssl_cbb_flush" bsslCbbFlushSpec)
    (hGetBase : Γ.Has "cbb_get_base" bsslCbbGetBaseSpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslCbbAddLenPrefixedSpec a m Q X →
      Func.wpRoInd ro Γ Ψ cbb_add_length_prefixed_body a m Q X := by
  rintro ⟨cbbPtr, outPtr, lenLen, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd cbb_add_length_prefixed_body
  by_cases hbad : cbbPtr = 0#64 ∨ outPtr = 0#64
  · rw [bsslCbbAddLenPrefixedSpec, ite_eq_left hbad] at hspec
    rcases hbad with rfl | rfl
    · sym => fsteps
    · by_cases hc : cbbPtr = 0#64 <;> (try subst hc) <;> exact (by sym => fsteps)
  rw [bsslCbbAddLenPrefixedSpec, ite_eq_right hbad] at hspec
  have hcNz : cbbPtr ≠ 0#64 := fun h => hbad (Or.inl h)
  have hoNz : outPtr ≠ 0#64 := fun h => hbad (Or.inr h)
  sym =>
    fsteps; ftactic =>
      refine wpRoInd_cbb_flush_guard hFlush hcNz hspec fun ch base bufBs1 R m1
          hne16 herr0 hbufL hm1 hpost => ?_
      have hfitBuf : bufBs1.length ≤ 2 ^ 64 := hbufL ▸ Nat.le_of_lt base.cap.isLt
      have hnNat : (lenLen.setWidth 64).toNat = lenLen.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans lenLen.isLt (by decide))]
      by_cases hbufZ : base.buf = 0#64
      · rw [ite_eq_left hbufZ] at hpost; sym => fcall hGetBase; fsteps; tactic => exact hm1
      · rw [ite_eq_right hbufZ] at hpost
        by_cases hok : base.len.toNat + lenLen.toNat ≤ base.cap.toNat
        · rw [ite_eq_left hok] at hpost
          obtain ⟨hbv1, hbv2, _⟩ := cbb_add_bv_ok (len := base.len) (cap := base.cap)
            (d := lenLen.setWidth 64) (by rw [hnNat]; exact hok)
          rw [buf_split_3 base.buf bufBs1 base.len (lenLen.setWidth 64)
            (by rw [hnNat]; omega) hfitBuf] at hm1
          have hmidL : ((bufBs1.drop base.len.toNat).take (lenLen.setWidth 64).toNat).length =
              (lenLen.setWidth 64).toNat :=
            List.length_take_of_le (by rw [List.length_drop, hnNat]; omega)
          have hregMid : ∀ m0, Eq (((bufBs1.drop base.len.toNat).take
              (lenLen.setWidth 64).toNat).At (base.buf + base.len)) m0 →
              region (base.buf + base.len) (lenLen.setWidth 64).toNat m0 :=
            fun _ h0 => h0 ▸ ⟨_, hmidL, rfl⟩
          have hm1R := sep_mono hregMid (by fperm hm1 : (Eq _ ⋆ (bsslCbbRootHdr cbbPtr 0#64 ⋆
            bsslCbbOptPost ch ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆
            Eq ((bufBs1.take base.len.toNat).At base.buf) ⋆
            Eq ((bufBs1.drop (base.len.toNat + (lenLen.setWidth 64).toNat)).At
              (base.buf + base.len + lenLen.setWidth 64)) ⋆ region outPtr 48 ⋆ R)) m1)
          clear hm1
          sym =>
            fcall hGetBase; fsteps; fcall! hZero; fsteps; fcall! hZero
            ftactic =>
              have hmCh := zero48_to_child_init_r outPtr hm
              clear hm; unfold bsslCbbRootHdr at hmCh
            fsteps; tactic =>
              rw [← hnNat, ← buf_merge_3 base.buf bufBs1
                (List.replicate (lenLen.setWidth 64).toNat 0) base.len (lenLen.setWidth 64)
                List.length_replicate (by rw [hnNat]; omega) hfitBuf]
              unfold bsslCbbRootHdr bsslCbbChildSlot
              let sCh : cbb_child_st := cbb_child_st.mk (cbbPtr + 16#64) base.len lenLen 0#8 0#48
              let bNew : cbb_buffer_st := { base with len := base.len + lenLen.setWidth 64 }
              let R0 := cell64 cbbPtr outPtr ⋆ cell (t := i8) (cbbPtr + 8#64) 0#8 ⋆
                region (cbbPtr + 9#64) 7
              let R1 := cell64 outPtr 0#64 ⋆ cell (t := i8) (outPtr + 8#64) 1#8 ⋆
                region (outPtr + 9#64) 7
              let Rbuf := Eq ((bufBs1.take base.len.toNat).At base.buf) ⋆
                Eq ((List.replicate (lenLen.setWidth 64).toNat 0).At (base.buf + base.len)) ⋆
                Eq ((bufBs1.drop (base.len.toNat + (lenLen.setWidth 64).toNat)).At
                  (base.buf + base.len + lenLen.setWidth 64))
              have hre : ∀ m0, (Eq (sCh.At (outPtr + 16#64)) ⋆
                  (R0 ⋆ R1 ⋆ region (outPtr + 40#64) 8 ⋆ bsslCbbOptPost ch ⋆
                    Eq (bNew.At (cbbPtr + 16#64)) ⋆ Rbuf ⋆ R)) m0 →
                  (R0 ⋆ (R1 ⋆ Eq (sCh.At (outPtr + 16#64)) ⋆ region (outPtr + 40#64) 8) ⋆
                    bsslCbbOptPost ch ⋆ Eq (bNew.At (cbbPtr + 16#64)) ⋆ Rbuf ⋆ R) m0 :=
                fun _ h => by fperm h
              refine hre _ ?_
              refine sep_eq_target (by dsimp only [R0, R1, Rbuf, bNew]; framecalc) ?_
              fold_pk; exact cbbChild_clear_asn1 (cbbPtr + 16#64) base.len lenLen
        · rw [ite_eq_right hok] at hpost
          by_cases h1 : base.len + lenLen.setWidth 64 < base.len
          · sym => fcall hGetBase; fsteps; tactic =>
              dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc
          · have h2 : base.cap < base.len + lenLen.setWidth 64 :=
              cbb_add_bv_err (by rw [hnNat]; exact hok) h1
            sym => fcall hGetBase; fsteps; tactic =>
              dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc

/-- `bssl_cbb_add_u8_length_prefixed(cbb, out)` opens a 1-byte length-prefixed child `CBB`. -/
public theorem bssl_cbb_add_u8_length_prefixed_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hAddLp : Γ.Has "cbb_add_length_prefixed" bsslCbbAddLenPrefixedSpec) :
    ∀ (cbbPtr outPtr : BitVec 64) m Q X,
      bsslCbbAddLenPrefixedSpec (cbbPtr, outPtr, 1#8, ()) m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbb_add_u8_length_prefixed_body (cbbPtr, outPtr, ()) m Q X := by
  intro cbbPtr outPtr m Q X hspec
  unfold Func.wpRoInd bssl_cbb_add_u8_length_prefixed_body
  sym => fsteps; ftactic => exact FC.Head.head_wpRoInd_call_ret rfl rfl (hAddLp _ m Q X hspec)

/-- `bssl_cbb_add_u16_length_prefixed(cbb, out)` opens a 2-byte length-prefixed child `CBB`. -/
public theorem bssl_cbb_add_u16_length_prefixed_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hAddLp : Γ.Has "cbb_add_length_prefixed" bsslCbbAddLenPrefixedSpec) :
    ∀ (cbbPtr outPtr : BitVec 64) m Q X,
      bsslCbbAddLenPrefixedSpec (cbbPtr, outPtr, 2#8, ()) m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbb_add_u16_length_prefixed_body (cbbPtr, outPtr, ()) m Q X := by
  intro cbbPtr outPtr m Q X hspec
  unfold Func.wpRoInd bssl_cbb_add_u16_length_prefixed_body
  sym => fsteps; ftactic => exact FC.Head.head_wpRoInd_call_ret rfl rfl (hAddLp _ m Q X hspec)

/-- `bssl_cbb_add_u24_length_prefixed(cbb, out)` opens a 3-byte length-prefixed child `CBB`. -/
public theorem bssl_cbb_add_u24_length_prefixed_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hAddLp : Γ.Has "cbb_add_length_prefixed" bsslCbbAddLenPrefixedSpec) :
    ∀ (cbbPtr outPtr : BitVec 64) m Q X,
      bsslCbbAddLenPrefixedSpec (cbbPtr, outPtr, 3#8, ()) m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbb_add_u24_length_prefixed_body (cbbPtr, outPtr, ()) m Q X := by
  intro cbbPtr outPtr m Q X hspec
  unfold Func.wpRoInd bssl_cbb_add_u24_length_prefixed_body
  sym => fsteps; ftactic => exact FC.Head.head_wpRoInd_call_ret rfl rfl (hAddLp _ m Q X hspec)

/-- `bssl_cbb_add_bytes(cbb, data, len)` flushes pending child, checks null/overflow (latching
`error = 1`), and appends `data[0..len)` into `base->buf`. -/
public theorem bssl_cbb_add_bytes_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFlush : Γ.Has "bssl_cbb_flush" bsslCbbFlushSpec)
    (hGetBase : Γ.Has "cbb_get_base" bsslCbbGetBaseSpec)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpyU8Spec) :
    ∀ a m Q X, bsslCbbAddBytesSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbb_add_bytes_body a m Q X := by
  rintro ⟨cbbPtr, dataPtr, len, ⟨⟩⟩ m Q X ⟨dataBs, hdataL, hpre⟩
  unfold Func.wpRoInd bssl_cbb_add_bytes_body
  by_cases hcNull : cbbPtr = 0#64
  · rw [bsslCbbWithFlush, ite_eq_left hcNull] at hpre; subst hcNull; sym => fsteps
  sym =>
    fsteps; ftactic =>
      refine wpRoInd_cbb_flush_guard hFlush hcNull hpre fun ch base bufBs1 R m1
          hne16 herr0 hbufL hm1 hpost => ?_
      have hfitBuf : bufBs1.length ≤ 2 ^ 64 := hbufL ▸ Nat.le_of_lt base.cap.isLt
      by_cases hnullArg : 0 < len.toNat ∧ (dataPtr = 0#64 ∨ base.buf = 0#64)
      · rw [ite_eq_left hnullArg] at hpost
        have hlenPos : 0#64 < len := by rw [BitVec.lt_def]; exact hnullArg.1
        rcases hnullArg.2 with rfl | hbZ
        · sym => fcall hGetBase; fsteps; tactic =>
            dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc
        · by_cases hdZ : dataPtr = 0#64 <;> (try subst hdZ) <;>
            exact (by sym => fcall hGetBase; fsteps; tactic =>
              dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc)
      · rw [ite_eq_right hnullArg] at hpost
        by_cases hok : base.len.toNat + len.toNat ≤ base.cap.toNat
        · rw [ite_eq_left hok] at hpost
          have hnot1 : ¬ (base.cap < base.len) := by rw [BitVec.lt_def]; omega
          have hsub : (base.cap - base.len).toNat = base.cap.toNat - base.len.toNat :=
            BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
          have hnot2 : ¬ (base.cap - base.len < len) := by rw [BitVec.lt_def, hsub]; omega
          by_cases hlenZ : len = 0#64
          · subst hlenZ
            have hnil : dataBs = [] := List.eq_nil_of_length_eq_zero hdataL
            sym =>
              fcall hGetBase; fsteps
              tactic =>
                rw [hnil, show (0#64 : BitVec 64).toNat = 0 from rfl, BitVec.add_zero,
                  Nat.add_zero, List.append_nil, List.take_append_drop]
                framecalc using hm1
          · have hpos : 0 < len.toNat :=
              Nat.pos_of_ne_zero fun h0 => hlenZ (BitVec.eq_of_toNat_eq (by simpa using h0))
            have hlenPos : 0#64 < len := by rw [BitVec.lt_def]; exact hpos
            have hdNz : dataPtr ≠ 0#64 := fun h => hnullArg ⟨hpos, Or.inl h⟩
            have hbNz : base.buf ≠ 0#64 := fun h => hnullArg ⟨hpos, Or.inr h⟩
            rw [buf_split_3 base.buf bufBs1 base.len len (by omega) hfitBuf] at hm1
            have hmidL : ((bufBs1.drop base.len.toNat).take len.toNat).length = len.toNat :=
              List.length_take_of_le (by rw [List.length_drop]; omega)
            have hregMid : ∀ m0, Eq (((bufBs1.drop base.len.toNat).take len.toNat).At
                (base.buf + base.len)) m0 → region (base.buf + base.len) len.toNat m0 :=
              fun _ h0 => h0 ▸ ⟨_, hmidL, rfl⟩
            have hm1R := sep_mono hregMid (by fperm hm1 : (Eq _ ⋆ (bsslCbbRootHdr cbbPtr 0#64 ⋆
              bsslCbbOptPost ch ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆
              Eq ((bufBs1.take base.len.toNat).At base.buf) ⋆
              Eq ((bufBs1.drop (base.len.toNat + len.toNat)).At (base.buf + base.len + len)) ⋆
              Eq (dataBs.At dataPtr) ⋆ R)) m1)
            clear hm1
            sym =>
              fcall hGetBase; fsteps; fcall! hMemcpy; fsteps
              tactic =>
                rw [← buf_merge_3 base.buf bufBs1 dataBs base.len len hdataL (by omega) hfitBuf]
                framecalc
        · rw [ite_eq_right hok] at hpost
          have hcase : base.cap < base.len ∨
              (¬ (base.cap < base.len) ∧ base.cap - base.len < len) := by
            by_cases h1 : base.cap < base.len
            · exact Or.inl h1
            · refine Or.inr ⟨h1, ?_⟩; rw [BitVec.lt_def] at h1 ⊢
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega
          by_cases hlenZ : len = 0#64
          · subst hlenZ
            have h1 : base.cap < base.len := by
              rw [BitVec.lt_def]
              simp only [show (0#64 : BitVec 64).toNat = 0 from rfl] at hok; omega
            sym => fcall hGetBase; fsteps; tactic =>
              dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc
          · have hpos : 0 < len.toNat :=
              Nat.pos_of_ne_zero fun h0 => hlenZ (BitVec.eq_of_toNat_eq (by simpa using h0))
            have hlenPos : 0#64 < len := by rw [BitVec.lt_def]; exact hpos
            have hdNz : dataPtr ≠ 0#64 := fun h => hnullArg ⟨hpos, Or.inl h⟩
            have hbNz : base.buf ≠ 0#64 := fun h => hnullArg ⟨hpos, Or.inr h⟩
            rcases hcase with h1 | ⟨h1, h2⟩ <;>
              exact (by sym => fcall hGetBase; fsteps; tactic =>
                dsimp only [cbb_buffer_st.set_error]; rw [← bv32_set_bit1_one]; framecalc)

private theorem bsslCbbWithFlush_add_bytes_stack {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hAdd : Γ.Has "bssl_cbb_add_bytes" bsslCbbAddBytesSpec)
    {cbbPtr p : BitVec 64} {dataBs : List UInt8} {m m_all : Mem 64}
    {Q : Post [i32]} {X : XPost} {done : Cont [i32]}
    (hpNz : p ≠ 0#64) (hpos : 0 < dataBs.length) (hdataL : dataBs.length < 2 ^ 64)
    (hmAll : (Eq m ⋆ Eq (dataBs.At p)) m_all)
    (hdone : ∀ res m_out, (∃ m', (Eq m' ⋆ region p dataBs.length) m_out ∧ Q res m') →
      done res m_out)
    (hpre : bsslCbbWithFlush cbbPtr m Q (region 0#64 1) fun ch base bufBs1 R =>
      if base.buf ≠ 0#64 ∧ base.len.toNat + dataBs.length ≤ base.cap.toNat then
        let bufBs2 := bufBs1.take base.len.toNat ++ dataBs ++
          bufBs1.drop (base.len.toNat + dataBs.length)
        ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch ⋆
          Eq (({ base with len := base.len + BitVec.ofNat 64 dataBs.length } : cbb_buffer_st).At
            (cbbPtr + 16#64)) ⋆ Eq (bufBs2.At base.buf) ⋆ region 0#64 1 ⋆ R) m' → Q (1#32, ()) m'
      else
        ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch ⋆
          Eq ((base.set_error 1#1).At (cbbPtr + 16#64)) ⋆ Eq (bufBs1.At base.buf) ⋆
          region 0#64 1 ⋆ R) m' → Q (0#32, ()) m') :
    wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p dataBs.length) m_out ∧ Q r m')
      (fun g cs xs => X g cs xs ⋆ region p dataBs.length)
      (Expr.call "bssl_cbb_add_bytes" (as := [i64, i64, i64]) (bs := [i32])
        (Arg.var cbbPtr, Arg.var p, Arg.imm (BitVec.ofNat 64 dataBs.length), ())
        fun r => Expr.jump done (Arg.var r.1, ())) m_all := by
  have hlenEq : (BitVec.ofNat 64 dataBs.length).toNat = dataBs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdataL]
  have hpop : ∀ (P : Mem 64 → Prop) m_out, (P ⋆ Eq (dataBs.At p)) m_out →
      ∃ m', (Eq m' ⋆ region p dataBs.length) m_out ∧ P m' := by
    intro P m_out hm; obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
    exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, h2 ▸ ⟨dataBs, rfl, rfl⟩⟩, h1⟩
  refine FC.Head.head_wpRoInd_call rfl (hAdd _ m_all _ _ ?_)
  dsimp only [bsslCbbAddBytesSpec, vals, Arg.val]; refine ⟨dataBs, hlenEq.symm, ?_⟩
  by_cases hcZ : cbbPtr = 0#64
  · rw [bsslCbbWithFlush, ite_eq_left hcZ] at hpre ⊢
    obtain ⟨m1, hm1, hEq⟩ := hpop (Eq m) m_all (by fperm hmAll)
    exact hdone (0#32, ()) m_all ⟨m1, hm1, hEq ▸ hpre⟩
  · rw [bsslCbbWithFlush, ite_eq_right hcZ] at hpre ⊢
    rcases hpre with ⟨ch, base, R, hne16, hbody⟩
    refine ⟨ch, base, region 0#64 1 ⋆ R, hne16, ?_⟩
    by_cases herr : base.error ≠ 0#1
    · rw [ite_eq_left herr] at hbody ⊢; rcases hbody with ⟨hm, hQ⟩
      refine ⟨?_, ?_⟩
      · have h1 := sep_mono (fun _ h => h ▸ hm) hmAll; framecalc using h1
      · obtain ⟨m1, hm1, hEq⟩ := hpop (Eq m) m_all (by fperm hmAll)
        exact hdone (0#32, ()) m_all ⟨m1, hm1, hEq ▸ hQ⟩
    · rw [ite_eq_right herr] at hbody ⊢; rcases hbody with ⟨bufBs, hbufL, hm, hmatch⟩
      refine ⟨bufBs, hbufL, ?_, ?_⟩
      · have h1 := sep_mono (fun _ h => h ▸ hm) hmAll; framecalc using h1
      · cases hfl : bsslCbbFlushOptPure bufBs base.len base.cap ch with
        | none =>
          rw [hfl] at hmatch; intro bufBs' m_out hbufL' hmOut
          obtain ⟨m', hm', hP⟩ := hpop _ m_out (by fperm hmOut)
          exact hdone (0#32, ()) m_out ⟨m', hm', hmatch bufBs' m' hbufL' (by framecalc using hP)⟩
        | some bufBs1 =>
          rw [hfl] at hmatch; dsimp only at hmatch; simp only [hlenEq]
          by_cases hbad : 0 < dataBs.length ∧ (p = 0#64 ∨ base.buf = 0#64)
          · rw [ite_eq_left hbad]
            have hnotOk : ¬ (base.buf ≠ 0#64 ∧
                base.len.toNat + dataBs.length ≤ base.cap.toNat) := by
              rintro ⟨h1, _⟩
              cases hbad.2 with
              | inl hp => exact hpNz hp
              | inr hb => exact h1 hb
            rw [ite_eq_right hnotOk] at hmatch; intro m_out hmOut
            obtain ⟨m', hm', hP⟩ := hpop _ m_out (by fperm hmOut)
            exact hdone (0#32, ()) m_out ⟨m', hm', hmatch m' (by framecalc using hP)⟩
          · rw [ite_eq_right hbad]
            have hbNz : base.buf ≠ 0#64 := fun hb => hbad ⟨hpos, Or.inr hb⟩
            by_cases hfit : base.len.toNat + dataBs.length ≤ base.cap.toNat
            · rw [ite_eq_left hfit]; rw [ite_eq_left ⟨hbNz, hfit⟩] at hmatch
              intro m_out hmOut; obtain ⟨m', hm', hP⟩ := hpop _ m_out (by fperm hmOut)
              exact hdone (1#32, ()) m_out ⟨m', hm', hmatch m' (by framecalc using hP)⟩
            · rw [ite_eq_right hfit]
              rw [ite_eq_right (fun h : base.buf ≠ 0#64 ∧ _ => hfit h.2)] at hmatch
              intro m_out hmOut; obtain ⟨m', hm', hP⟩ := hpop _ m_out (by fperm hmOut)
              exact hdone (0#32, ()) m_out ⟨m', hm', hmatch m' (by framecalc using hP)⟩

private theorem bsslCbbWithFlush_region0 {cbbPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    {cont : Option BsslCbbChildLink → cbb_buffer_st → List UInt8 → (Mem 64 → Prop) → Prop}
    (hcNz : cbbPtr ≠ 0#64) (h : bsslCbbWithFlush cbbPtr m Q (region 0#64 1) cont) :
    m[0#64]?.isSome = true := by
  rw [bsslCbbWithFlush, ite_eq_right hcNz] at h
  rcases h with ⟨_, base, R, _, hbody⟩
  by_cases herr : base.error ≠ 0#1
  · rw [ite_eq_left herr] at hbody; exact region0_isSome (by fperm hbody.1)
  · rw [ite_eq_right herr] at hbody; rcases hbody with ⟨_, _, hm, _⟩
    exact region0_isSome (by fperm hm)

/-- `bssl_cbb_add_u8(cbb, v)` appends 1 byte `v` via `bssl_cbb_add_bytes`. -/
public theorem bssl_cbb_add_u8_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hAdd : Γ.Has "bssl_cbb_add_bytes" bsslCbbAddBytesSpec) :
    ∀ a m Q X, bsslCbbAddU8Spec a m Q X → Func.wpRoInd ro Γ Ψ bssl_cbb_add_u8_body a m Q X := by
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X hpre
  unfold Func.wpRoInd bssl_cbb_add_u8_body
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
    fun p bs _ hbsL _ m_all hmAll done hdone => ?_
  by_cases hcZ : cbbPtr = 0#64
  · rw [bsslCbbAddU8Spec, bsslCbbWithFlush, ite_eq_left hcZ] at hpre; subst hcZ
    sym => fsteps; ftactic =>
      refine FC.Head.head_wpRoInd_call rfl (hAdd _ _ _ _ ⟨[UInt8.ofNat v.toNat], rfl, ?_⟩)
      dsimp only [bsslCbbWithFlush, vals, Arg.val]; simp only [↓reduceIte]
      exact hdone (0#32, ()) _ ⟨m, by framecalc, by sym => fsteps⟩
  · have hpNz := stackalloc_ne_null (bsslCbbWithFlush_region0 hcZ hpre) (by omega) (by omega) hmAll
    sym => fsteps; ftactic =>
      refine bsslCbbWithFlush_add_bytes_stack (dataBs := [UInt8.ofNat v.toNat]) (m := m) hAdd hpNz
        (by simp) (by simp) ?_
        (fun res m_out h => hdone res m_out (by
          rcases h with ⟨m', hm', hq⟩; exact ⟨m', hm', by sym => fsteps⟩))
        hpre
      refine sep_eq_target_r (by framecalc) ?_; fold_pk
      rw [toBytes_1_bv8]

/-- `bssl_cbb_add_u16(cbb, v)` appends big-endian `Spec.encodeU16BE v.toNat`. -/
public theorem bssl_cbb_add_u16_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hAdd : Γ.Has "bssl_cbb_add_bytes" bsslCbbAddBytesSpec) :
    ∀ a m Q X, bsslCbbAddU16Spec a m Q X → Func.wpRoInd ro Γ Ψ bssl_cbb_add_u16_body a m Q X := by
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X hpre
  unfold Func.wpRoInd bssl_cbb_add_u16_body
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
    fun p bs _ hbsL _ m_all hmAll done hdone => ?_
  by_cases hcZ : cbbPtr = 0#64
  · rw [bsslCbbAddU16Spec, bsslCbbWithFlush, ite_eq_left hcZ] at hpre; subst hcZ
    sym => fsteps; ftactic =>
      refine FC.Head.head_wpRoInd_call rfl (hAdd _ _ _ _ ⟨Spec.encodeU16BE v.toNat, rfl, ?_⟩)
      dsimp only [bsslCbbWithFlush, vals, Arg.val]; simp only [↓reduceIte]
      exact hdone (0#32, ()) _ ⟨m, by framecalc, by sym => fsteps⟩
  · have hpNz := stackalloc_ne_null (bsslCbbWithFlush_region0 hcZ hpre) (by omega) (by omega) hmAll
    sym => fsteps; ftactic =>
      have hlo : ((v.setWidth 32 &&& 255#32).setWidth 8).toNat = v.toNat % 256 := by
        have h := bv_low_byte (v.setWidth 32) (by decide)
        have hv : (v.setWidth 32).toNat = v.toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]
        simpa [hv] using h
      refine bsslCbbWithFlush_add_bytes_stack (dataBs := Spec.encodeU16BE v.toNat) (m := m) hAdd
        hpNz (by simp [Spec.encodeU16BE]) (by simp [Spec.encodeU16BE]) ?_
        (fun res m_out h => hdone res m_out (by
          rcases h with ⟨m', hm', hq⟩; exact ⟨m', hm', by sym => fsteps⟩))
        hpre
      refine sep_eq_target_r (by framecalc) ?_; fold_pk
      have h2 := write_2_eq (Int.toBytes 2 (0#16).toInt) 0
        (((v.setWidth 32).sshiftRight 8 &&& 255#32).setWidth 8)
        ((v.setWidth 32 &&& 255#32).setWidth 8) (by decide)
      simp only [List.take_zero, List.nil_append, Nat.zero_add,
        List.drop_eq_nil_of_le (by decide : (Int.toBytes 2 (0#16).toInt).length ≤ 2),
        List.append_nil] at h2
      rw [h2, bv16_shr8_and_ff, hlo]; rfl

/-- `bssl_cbb_add_u24(cbb, v)` rejects `v > 0xffffff` via `cbb_on_error` (`error = 1`), and
otherwise appends `Spec.encodeU24BE v.toNat`. -/
public theorem bssl_cbb_add_u24_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFlush : Γ.Has "bssl_cbb_flush" bsslCbbFlushSpec)
    (hOnErr : Γ.Has "cbb_on_error" bsslCbbOnErrorSpec)
    (hAdd : Γ.Has "bssl_cbb_add_bytes" bsslCbbAddBytesSpec) :
    ∀ a m Q X, bsslCbbAddU24Spec a m Q X → Func.wpRoInd ro Γ Ψ bssl_cbb_add_u24_body a m Q X := by
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X hpre
  unfold Func.wpRoInd bssl_cbb_add_u24_body
  by_cases hcNull : cbbPtr = 0#64
  · rw [bsslCbbAddU24Spec, bsslCbbWithFlush, ite_eq_left hcNull] at hpre; subst hcNull
    sym => fsteps
  sym =>
    fsteps; ftactic =>
      refine wpRoInd_cbb_flush_guard hFlush hcNull hpre fun ch base bufBs1 R m1
          hne16 herr0 hbufL hm1 hpost => ?_
      by_cases hv : v.toNat < 2 ^ 24
      · have hnotGt : ¬ (0xffffff#32 < v) := by
          rw [BitVec.lt_def, show (0xffffff#32 : BitVec 32).toNat = 16777215 from rfl]; omega
        have hnull1 := region0_isSome (by fperm hm1)
        sym =>
          fstep; fstep; ftactic =>
            refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
              fun p bs _ hbsL _ m_all hmAll done hdone => ?_
            have hpNz := stackalloc_ne_null hnull1 (by omega) (by omega) hmAll
            sym => fsteps; ftactic =>
              have hpre1 : bsslCbbWithFlush cbbPtr m1 Q (region 0#64 1)
                  (fun ch' b bs1 R' =>
                    if b.buf ≠ 0#64 ∧ b.len.toNat + 3 ≤ b.cap.toNat then
                      let bs2 := bs1.take b.len.toNat ++ Spec.encodeU24BE v.toNat ++
                        bs1.drop (b.len.toNat + 3)
                      ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch' ⋆
                        Eq (({ b with len := b.len + 3#64 } : cbb_buffer_st).At (cbbPtr + 16#64)) ⋆
                        Eq (bs2.At b.buf) ⋆ region 0#64 1 ⋆ R') m' → Q (1#32, ()) m'
                    else
                      ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch' ⋆
                        Eq ((b.set_error 1#1).At (cbbPtr + 16#64)) ⋆ Eq (bs1.At b.buf) ⋆
                        region 0#64 1 ⋆ R') m' → Q (0#32, ()) m') := by
                rw [bsslCbbWithFlush, ite_eq_right hcNull]
                refine ⟨none, base, bsslCbbOptPost ch ⋆ R, hne16, ?_⟩
                rw [ite_eq_right (by simp [herr0])]
                refine ⟨bufBs1, hbufL, by
                  simp only [bsslCbbOptNext, bsslCbbOptMem, sep_emp]; framecalc using hm1, ?_⟩
                simp only [bsslCbbFlushOptPure, show bsslCbbOptPost none = emp from rfl, sep_emp]
                by_cases hfit : base.buf ≠ 0#64 ∧ base.len.toNat + 3 ≤ base.cap.toNat
                · rw [ite_eq_left hfit]; rw [ite_eq_left ⟨hv, hfit⟩] at hpost
                  intro m' hm'; exact hpost m' (by framecalc using hm')
                · rw [ite_eq_right hfit]; rw [ite_eq_right (fun h => hfit h.2)] at hpost
                  intro m' hm'; exact hpost m' (by framecalc using hm')
              refine bsslCbbWithFlush_add_bytes_stack (dataBs := Spec.encodeU24BE v.toNat)
                (m := m1) hAdd hpNz (by simp [Spec.encodeU24BE]) (by simp [Spec.encodeU24BE]) ?_
                (fun res m_out h => hdone res m_out (by
                  rcases h with ⟨m', hm', hq⟩; exact ⟨m', hm', by sym => fsteps⟩))
                hpre1
              refine sep_eq_target_r (by framecalc) ?_; fold_pk
              let b0 : List UInt8 :=
                List.take 2 (Int.toBytes 2 (0#16).toInt ++ List.drop 2 bs) ++
                  Int.toBytes 1 (0#8).toInt ++
                  List.drop (2 + 1) (Int.toBytes 2 (0#16).toInt ++ List.drop 2 bs)
              have hb0L : b0.length = 3 := by
                dsimp only [b0]; simp only [List.length_append, List.length_take,
                  List.length_drop, Int.toBytes_length]; omega
              have h2 := write_2_eq b0 0
                (((v >>> 16) &&& 255#32).setWidth 8) (((v >>> 8) &&& 255#32).setWidth 8)
                (by omega)
              have h3 := write_next ((v &&& 255#32).setWidth 8) h2 rfl (by omega)
              simp only [List.take_zero, List.nil_append, Nat.zero_add,
                List.drop_eq_nil_of_le (by omega : b0.length ≤ 3), List.append_nil] at h3
              rw [show _ = [UInt8.ofNat (((v >>> 16) &&& 255#32).setWidth 8).toNat,
                  UInt8.ofNat (((v >>> 8) &&& 255#32).setWidth 8).toNat,
                  UInt8.ofNat ((v &&& 255#32).setWidth 8).toNat] from h3,
                bv_byte_shr_and v 16 (by decide), bv_byte_shr_and v 8 (by decide),
                bv_low_byte v (by decide)]; rfl
      · have hGt : 0xffffff#32 < v := by
          rw [BitVec.lt_def, show (0xffffff#32 : BitVec 32).toNat = 16777215 from rfl]; omega
        rw [ite_eq_right (fun h => hv h.1)] at hpost
        sym => fsteps; fcall hOnErr; fsteps; framecalc

/-- `bssl_cbb_finish(cbb, out_data, out_len)` rejects null `cbb`, flushes pending child, exports
`(*out_data, *out_len)`, and clears `base.buf := 0`. -/
public theorem bssl_cbb_finish_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFlush : Γ.Has "bssl_cbb_flush" bsslCbbFlushSpec) :
    ∀ a m Q X, bsslCbbFinishSpec a m Q X → Func.wpRoInd ro Γ Ψ bssl_cbb_finish_body a m Q X := by
  rintro ⟨cbbPtr, outDataPtr, outLenPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_cbb_finish_body
  by_cases hcNull : cbbPtr = 0#64
  · rw [bsslCbbFinishSpec, ite_eq_left hcNull] at hspec; subst hcNull; sym => fsteps
  rw [bsslCbbFinishSpec, ite_eq_right hcNull] at hspec
  rcases hspec with ⟨ch, base, bufBs, d0, l0, R, hne16, herr0, hbufL, hm, hmatch⟩
  let outDataMem := if outDataPtr = 0#64 then emp else cell64 outDataPtr d0
  let outLenMem := if outLenPtr = 0#64 then emp else cell64 outLenPtr l0
  change (bsslCbbRootHdr cbbPtr (bsslCbbOptNext ch) ⋆ bsslCbbOptMem (cbbPtr + 16#64) ch ⋆
    Eq (base.At (cbbPtr + 16#64)) ⋆ Eq (bufBs.At base.buf) ⋆ outDataMem ⋆ outLenMem ⋆ R) m at hm
  have hmFlush : bsslCbbWithFlush cbbPtr m Q (outDataMem ⋆ outLenMem)
      (fun ch' b bufBs1 R' =>
        ch' = ch ∧ b = base ∧ R' = R ∧
        match bsslCbbFlushOptPure bufBs base.len base.cap ch with
        | some bufBs' => bufBs1 = bufBs' ∧
          let outDataPost := if outDataPtr = 0#64 then emp else cell64 outDataPtr base.buf
          let outLenPost := if outLenPtr = 0#64 then emp else cell64 outLenPtr base.len
          ∀ m', (bsslCbbRootHdr cbbPtr 0#64 ⋆ bsslCbbOptPost ch ⋆
            Eq (({ base with buf := 0#64 } : cbb_buffer_st).At (cbbPtr + 16#64)) ⋆
            Eq (bufBs'.At base.buf) ⋆ outDataPost ⋆ outLenPost ⋆ R) m' → Q (1#32, ()) m'
        | none => False) := by
    rw [bsslCbbWithFlush, ite_eq_right hcNull]
    refine ⟨ch, base, R, hne16, ?_⟩; rw [ite_eq_right (by simp [herr0])]
    refine ⟨bufBs, hbufL, by framecalc using hm, ?_⟩
    cases hfl : bsslCbbFlushOptPure bufBs base.len base.cap ch with
    | none =>
      rw [hfl] at hmatch; intro bufBs' m' hbufL' hm'
      dsimp only [outDataMem, outLenMem] at hm'
      exact hmatch bufBs' m' hbufL' (by framecalc using hm')
    | some bufBs' => rw [hfl] at hmatch; exact ⟨rfl, rfl, rfl, rfl, hmatch⟩
  have hmHdr : (cell64 cbbPtr (bsslCbbOptNext ch) ⋆ cell (t := i8) (cbbPtr + 8#64) 0#8 ⋆
      region (cbbPtr + 9#64) 7 ⋆ bsslCbbOptMem (cbbPtr + 16#64) ch ⋆
      Eq (base.At (cbbPtr + 16#64)) ⋆ Eq (bufBs.At base.buf) ⋆
      outDataMem ⋆ outLenMem ⋆ R) m := by unfold bsslCbbRootHdr at hm; framecalc using hm
  sym =>
    fsteps; ftactic =>
      refine wpRoInd_cbb_flush_guard hFlush hcNull hmFlush fun ch' b bufBs1 R' m1 _ _ _
          hm1 hok => ?_
      rcases hok with ⟨rfl, rfl, rfl, hok⟩
      cases hfl : bsslCbbFlushOptPure bufBs b.len b.cap ch' with
      | none => rw [hfl] at hok; exact False.elim hok
      | some bufBs' =>
        rw [hfl] at hok; rcases hok with ⟨rfl, hQ⟩
        by_cases hdNull : outDataPtr = 0#64 <;> by_cases hlNull : outLenPtr = 0#64 <;> (
          simp only [outDataMem, outLenMem, hdNull, hlNull, ↓reduceIte, sep_emp] at hm1 hQ
          exact (by sym => fsteps; framecalc))

/-! ## 4. Concrete Non-Vacuous Witnesses & `#assert_std3` Guards -/

/-- Non-vacuous witness: `bssl_memzero_u8` zeroes `[0xde, 0xad, 0xbe, 0xef]` to `[0, 0, 0, 0]`. -/
public theorem bssl_memzero_u8_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    let secret : List UInt8 := [0xde, 0xad, 0xbe, 0xef]
    Func.wpRoInd ro Γ Ψ bssl_memzero_u8_body (0x20000#64, 4#64, ()) (secret.At 0x20000#64)
      (fun () m' => m' = ([0, 0, 0, 0] : List UInt8).At 0x20000#64) (fun _ _ _ _ => False) := by
  refine bssl_memzero_u8_wp ro Γ Ψ _ _ _ _
    ⟨emp, by rw [sep_emp]; exact ⟨[0xde, 0xad, 0xbe, 0xef], rfl, rfl⟩,
      fun m' hm' => by rw [sep_emp] at hm'; exact hm'.symm⟩

/-- Non-vacuous witness: `bssl_ct_memeq` returns `1#64` on matching `[0x13, 0x01]` buffers. -/
public theorem bssl_ct_memeq_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    let tag : List UInt8 := [0x13, 0x01]
    Func.wpRoInd ro Γ Ψ bssl_ct_memeq_body (0x20000#64, 0x20000#64, 2#64, ()) (tag.At 0x20000#64)
      (fun r m' => r.1 = 1#64 ∧ m' = tag.At 0x20000#64) (fun _ _ _ _ => False) := by
  refine bssl_ct_memeq_wp ro Γ Ψ _ _ _ _ ⟨[0x13, 0x01], [0x13, 0x01], emp, emp, rfl, rfl,
    by rw [sep_emp], by rw [sep_emp], ⟨rfl, rfl⟩⟩

/-- Non-vacuous witness: `bssl_ct_zero_mask` wipes `[0xaa, 0xbb]` on `keep = 0`. -/
public theorem bssl_ct_zero_mask_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    let sec : List UInt8 := [0xaa, 0xbb]
    Func.wpRoInd ro Γ Ψ bssl_ct_zero_mask_body (0x20000#64, 2#64, 0#64, ()) (sec.At 0x20000#64)
      (fun () m' => m' = ([0, 0] : List UInt8).At 0x20000#64) (fun _ _ _ _ => False) := by
  refine bssl_ct_zero_mask_wp ro Γ Ψ _ _ _ _
    ⟨[0xaa, 0xbb], emp, rfl, by rw [sep_emp],
      fun m' hm' => by simp only [↓reduceIte, sep_emp] at hm'; exact hm'.symm⟩

/-- Non-vacuous witness: `bssl_store_u16_be` encodes `0x1301#16` as `[0x13, 0x01]`. -/
public theorem bssl_store_u16_be_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    Func.wpRoInd ro Γ Ψ bssl_store_u16_be_body (0x20000#64, 0x1301#16, ())
      (([0, 0] : List UInt8).At 0x20000#64)
      (fun () m' => m' = ([0x13, 0x01] : List UInt8).At 0x20000#64) (fun _ _ _ _ => False) := by
  refine bssl_store_u16_be_wp ro Γ Ψ _ _ _ _ ⟨emp, by rw [sep_emp]; exact ⟨[0, 0], rfl, rfl⟩,
    fun m' hm' => by simp only [sep_emp, Spec.encodeU16BE] at hm'; exact hm'.symm⟩

/-- Non-vacuous witness: `bssl_cbs_get_u16` decodes `0x1301` from `[0x13, 0x01, 0xff]` and
advances `CBS` by 2 bytes. -/
public theorem bssl_cbs_get_u16_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) (m : Mem 64)
    (hm : (Eq (({ data := 0x20000#64, len := 3#64 } : CBS).At 0x10000#64) ⋆
      Eq (([0x13, 0x01, 0xff] : List UInt8).At 0x20000#64) ⋆ cell (t := i16) 0x30000#64 0#16) m) :
    Func.wpRoInd ro Γ Ψ bssl_cbs_get_u16_body (0x10000#64, 0x30000#64, ()) m
      (fun r m' => r.1 = 1#32 ∧
        (Eq (({ data := 0x20002#64, len := 1#64 } : CBS).At 0x10000#64) ⋆
          Eq (([0x13, 0x01, 0xff] : List UInt8).At 0x20000#64) ⋆
          cell (t := i16) 0x30000#64 0x1301#16) m')
      (fun _ _ _ _ => False) := by
  refine bssl_cbs_get_u16_wp ro Γ Ψ _ _ _ _ ⟨{ data := 0x20000#64, len := 3#64 },
    [0x13, 0x01, 0xff], 0#16, emp, rfl, by rw [sep_emp]; exact hm, ?_⟩
  intro m' hm'; exact ⟨rfl, by simpa [sep_emp, Spec.decodeU16BE] using hm'⟩

/-- Non-vacuous witness: `bssl_cbb_flush` backpatches a 2-byte big-endian child length prefix
`0x0003` over `[0, 0, 0xca, 0xfe, 0xba]` -> `[0x00, 0x03, 0xca, 0xfe, 0xba]`. -/
public theorem bssl_cbb_flush_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGetBase : Γ.Has "cbb_get_base" bsslCbbGetBaseSpec)
    (hOnErr : Γ.Has "cbb_on_error" bsslCbbOnErrorSpec) (m : Mem 64)
    (hm : (bsslCbbRootHdr 0x10000#64 0x20000#64 ⋆
      bsslCbbChildSlot 0x20000#64 0#64 0x10010#64 0#64 2#8 ⋆
      Eq (({ buf := 0x30000#64, len := 5#64, cap := 5#64, _bf_24 := 0#32, _pad0 := 0#32 } :
        cbb_buffer_st).At 0x10010#64) ⋆
      Eq (([0x00, 0x00, 0xca, 0xfe, 0xba] : List UInt8).At 0x30000#64)) m) :
    Func.wpRoInd ro Γ Ψ bssl_cbb_flush_body (0x10000#64, ()) m
      (fun r m' => r.1 = 1#32 ∧
        (bsslCbbRootHdr 0x10000#64 0#64 ⋆
          bsslCbbChildSlot 0x20000#64 0#64 0#64 0#64 2#8 ⋆
          Eq (({ buf := 0x30000#64, len := 5#64, cap := 5#64, _bf_24 := 0#32, _pad0 := 0#32 } :
            cbb_buffer_st).At 0x10010#64) ⋆
          Eq (([0x00, 0x03, 0xca, 0xfe, 0xba] : List UInt8).At 0x30000#64)) m')
      (fun _ _ _ _ => False) := by
  refine bssl_cbb_flush_wp ro Γ Ψ hGetBase hOnErr _ _ _ _ ?_
  rw [bsslCbbFlushSpec, ite_eq_right (by decide)]
  refine ⟨some ⟨0x20000#64, 0#64, 2#8⟩,
    { buf := 0x30000#64, len := 5#64, cap := 5#64, _bf_24 := 0#32, _pad0 := 0#32 }, emp,
    by decide, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨[0x00, 0x00, 0xca, 0xfe, 0xba], rfl, ?_, ?_⟩
  · have h1 : (bsslCbbOptMem (0x10000#64 + 16#64) (some ⟨0x20000#64, 0#64, 2#8⟩) ⋆
        (bsslCbbRootHdr 0x10000#64 0x20000#64 ⋆
          Eq (({ buf := 0x30000#64, len := 5#64, cap := 5#64, _bf_24 := 0#32, _pad0 := 0#32 } :
            cbb_buffer_st).At (0x10000#64 + 16#64)) ⋆
          Eq (([0x00, 0x00, 0xca, 0xfe, 0xba] : List UInt8).At 0x30000#64))) m := by
      unfold bsslCbbOptMem; exact sep_pure_l.mpr ⟨by decide, by fperm hm⟩
    simp only [bsslCbbOptNext, sep_emp]; fperm h1
  · have hfl : bsslCbbFlushOptPure [0x00, 0x00, 0xca, 0xfe, 0xba] 5#64 5#64
        (some ⟨0x20000#64, 0#64, 2#8⟩) = some [0x00, 0x03, 0xca, 0xfe, 0xba] := by decide
    rw [hfl]; intro m' hm'; exact ⟨rfl, by simpa [bsslCbbOptPost, sep_emp] using hm'⟩

#assert_std3 bssl_memcpy_u8_wp
#assert_std3 bssl_memzero_u8_wp
#assert_std3 bssl_memzero_u8_ct
#assert_std3 bssl_ct_memeq_wp
#assert_std3 bssl_ct_memeq_ct
#assert_std3 bssl_ct_zero_mask_wp
#assert_std3 bssl_ct_zero_mask_ct
#assert_std3 bssl_store_u16_be_wp
#assert_std3 bssl_store_u64_be_wp
#assert_std3 bssl_cbs_init_wp
#assert_std3 bssl_cbs_get_u8_wp
#assert_std3 bssl_cbs_get_u16_wp
#assert_std3 bssl_cbs_get_u24_wp
#assert_std3 bssl_cbs_get_bytes_wp
#assert_std3 bssl_cbb_init_fixed_wp
#assert_std3 bssl_cbb_flush_wp
#assert_std3 bssl_cbb_discard_child_wp
#assert_std3 bssl_cbb_add_u8_length_prefixed_wp
#assert_std3 bssl_cbb_add_u16_length_prefixed_wp
#assert_std3 bssl_cbb_add_u24_length_prefixed_wp
#assert_std3 bssl_cbb_add_bytes_wp
#assert_std3 bssl_cbb_add_u8_wp
#assert_std3 bssl_cbb_add_u16_wp
#assert_std3 bssl_cbb_add_u24_wp
#assert_std3 bssl_cbb_finish_wp
#assert_std3 bssl_memzero_u8_nonvacuous
#assert_std3 bssl_ct_memeq_nonvacuous
#assert_std3 bssl_ct_zero_mask_nonvacuous
#assert_std3 bssl_store_u16_be_nonvacuous
#assert_std3 bssl_cbs_get_u16_nonvacuous
#assert_std3 bssl_cbb_flush_nonvacuous

end

end LeanQbe.T.Examples.BoringSsl.Proofs.LibCrypto
