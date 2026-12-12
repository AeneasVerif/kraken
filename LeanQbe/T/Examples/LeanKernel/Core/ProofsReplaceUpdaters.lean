/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.Replace
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# WP Proofs for String Hashing, `Name.str`/`Literal`/`Expr.lit`, & `Replace` Updaters

Exit-insensitive (`XPost := False`, `<= std3`) WP soundness proofs for `11` C0 functions:
1. String & literal hashing + final constructors (`5` functions):
   - `lk_hash_str_bytes`, `lk_string_hash`, `lk_name_mk_str` (`3/3` `Name` ctors)
   - `lk_lit_hash`, `lk_expr_mk_lit` (`12/12` `Expr` ctors)
2. All `6/6` `Replace` pointer-sharing rebuilders (`Core/Replace.lean`):
   - `lk_expr_update_app`, `lk_expr_update_lam`, `lk_expr_update_forall`,
     `lk_expr_update_let`, `lk_expr_update_mdata`, `lk_expr_update_proj`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors

private theorem bv64_add_off0 (p : BitVec 64) :
    p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
  change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]

private theorem bv64_add_off1 (p : BitVec 64) :
    p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_add_off2 (p : BitVec 64) :
    p + 8#64 + ((2 : BitVec 32).setWidth 64 <<< 3) = p + 24#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_add_off3 (p : BitVec 64) :
    p + 8#64 + ((3 : BitVec 32).setWidth 64 <<< 3) = p + 32#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_add_sc (p : BitVec 64) (off : BitVec 32) :
    p + 8#64 + off.setWidth 64 = p + (8#64 + off.setWidth 64) :=
  BitVec.add_assoc p 8#64 (off.setWidth 64)

private theorem bv64_ofNat_sub1 {n : Nat} (hn : n + 1 < 2 ^ 64) :
    (0#64 : BitVec 64).ult (BitVec.ofNat 64 (n + 1)) = true ∧
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  have h1 : (BitVec.ofNat 64 (n + 1)).toNat = n + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  refine ⟨by
    unfold BitVec.ult; rw [h1]; change decide (0 < n + 1) = true
    exact decide_eq_true (by omega), BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; change 1 ≤ n + 1; omega),
    h1, show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_shr3_toNat (len : BitVec 64) :
    (len >>> (3 : Nat)).toNat = len.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_and7_toNat (len : BitVec 64) :
    (len &&& 7#64).toNat = len.toNat % 8 := by
  rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 7 from rfl,
    Nat.and_two_pow_sub_one_eq_mod _ 3]

private theorem bv64_shl3_eq_mul8 (x : BitVec 64) :
    x <<< (3 : Nat) = BitVec.ofNat 64 (x.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]

private theorem loadVal_i8_bytes_at {base : BitVec 64} {bs : List UInt8} {off : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hk : off < bs.length) (hfit : bs.length < 2 ^ 64) (hm : (bytes base bs ⋆ F) m) :
    loadVal m i8 (base + BitVec.ofNat 64 off) = some (bs.getD (off + 0) 0).toBitVec := by
  obtain ⟨R, hc⟩ := bytes_get_cell (bs := bs) (i := off) hk (by omega) hm
  have hget : bs.getD (off + 0) 0 = bs[off] := by
    rw [Nat.add_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  rw [← hget] at hc
  exact loadVal_cell (by decide) hc

private theorem loadVal_i8_bytes_off {base : BitVec 64} {bs : List UInt8} {off k : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hk : off + k < bs.length) (hfit : bs.length < 2 ^ 64) (hm : (bytes base bs ⋆ F) m) :
    loadVal m i8 (base + (BitVec.ofNat 64 off + BitVec.ofNat 64 k)) =
      some (bs.getD (off + k) 0).toBitVec := by
  obtain ⟨R, hc⟩ := bytes_get_cell (bs := bs) (i := off + k) hk (by omega) hm
  have haddr : BitVec.ofNat 64 (off + k) = BitVec.ofNat 64 off + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hget : bs.getD (off + k) 0 = bs[off + k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  rw [haddr, ← hget] at hc
  exact loadVal_cell (by decide) hc

public section

/-! ## 1. `lk_hash_str_bytes`, `lk_string_hash`, `lk_name_mk_str`, `lk_lit_hash`, `lk_expr_mk_lit`-/

@[expose] def lkHashStrBytesSpec : Spec [i64, i64, i64] [i64] :=
  fun (data, len, seed, ()) m Q _ =>
    ∃ (bs : List UInt8) (F : Mem 64 → Prop),
      bs.length < 2 ^ 64 ∧ len = BitVec.ofNat 64 bs.length ∧
      (bytes data bs ⋆ F) m ∧
      Q (lkHashStrBytes bs seed, ()) m

private theorem head_wp_shl_imm_bind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {va : BitVec n} {c : Nat} {k : FC.Head.K1 rs (.bits n)}
    (ha : a.val = va) (hc : b.val.toNat % n = c)
    (h : ∀ r : BitVec n, r = va <<< c → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl (.bits n)) (a, b, ())) k) m :=
  FC.Head.head_wp_shl_imm ha hc (h (va <<< c) rfl)

private theorem head_wp_load_bind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {a : Arg Val i64} {addr : BitVec 64} {k : Val t → Expr Val Cont rs} {v : Val t}
    (ha : a.val = addr) (hl : loadVal m t addr = some v)
    (h : ∀ r : Val t, r = v → wp Γ Q X (k r) m) :
    wp Γ Q X (.load t a k) m :=
  FC.Head.head_wp_load ha hl (h v rfl)

private theorem head_wp_zext_bind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n w : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : FC.Head.K1 rs (.bits w)}
    (ha : a.val = va) (hle : n ≤ w)
    (h : ∀ r : BitVec w, r = va.setWidth w → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext n w) (a, ())) k) m :=
  FC.Head.head_wp_zext ha hle (h (va.setWidth w) rfl)

private theorem head_wp_or_bind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : FC.Head.K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb)
    (h : ∀ r : BitVec n, r = (va ||| vb) → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or (.bits n)) (a, b, ())) k) m :=
  FC.Head.head_wp_or ha hb (h (va ||| vb) rfl)

private theorem head_wp_mul_bind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : FC.Head.K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb)
    (h : ∀ r : BitVec n, r = va * vb → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul (.bits n)) (a, b, ())) k) m :=
  FC.Head.head_wp_mul ha hb (h (va * vb) rfl)

private theorem head_wp_xor_bind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : FC.Head.K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb)
    (h : ∀ r : BitVec n, r = (va ^^^ vb) → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.xor (.bits n)) (a, b, ())) k) m :=
  FC.Head.head_wp_xor ha hb (h (va ^^^ vb) rfl)

private theorem head_wp_sub_bind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : FC.Head.K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb)
    (h : ∀ r : BitVec n, r = va - vb → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub (.bits n)) (a, b, ())) k) m :=
  FC.Head.head_wp_sub ha hb (h (va - vb) rfl)

private theorem lkHashStrBlocks_zero (bs : List UInt8) (i : Nat) (h : BitVec 64) :
    lkHashStrBlocks bs i 0 h = h := by
  conv => lhs; rw [lkHashStrBlocks.eq_def]

private theorem lkHashStrBlocks_succ (bs : List UInt8) (i n : Nat) (h : BitVec 64) :
    lkHashStrBlocks bs i (n + 1) h =
      lkHashStrBlocks bs (i + 1) n
        ((h ^^^ (((lkHashStrBlock bs (i * 8) * 0xc6a4a7935bd1e995#64) ^^^
          ((lkHashStrBlock bs (i * 8) * 0xc6a4a7935bd1e995#64) >>> 47)) *
          0xc6a4a7935bd1e995#64)) * 0xc6a4a7935bd1e995#64) := by
  conv => lhs; rw [lkHashStrBlocks.eq_def]

private theorem le_8_64 : 8 ≤ 64 := by decide

theorem lk_hash_str_bytes_wp (Γ : Env) :
    ∀ xs m Q X, lkHashStrBytesSpec xs m Q X → Func.wp Γ lk_hash_str_bytes.body xs m Q X := by
  dsimp [lk_hash_str_bytes]; rintro ⟨data, len, seed, ⟨⟩⟩ m Q X ⟨bs, F, hlenLt, rfl, hm, hQ⟩
  unfold Func.wp lk_hash_str_bytes_body
  let mC : BitVec 64 := 0xc6a4a7935bd1e995#64
  let lenBv : BitVec 64 := BitVec.ofNat 64 bs.length
  let h0 : BitVec 64 := seed ^^^ (lenBv * mC)
  let nbBv : BitVec 64 := lenBv >>> (3 : Nat)
  let tailOffBv : BitVec 64 := nbBv <<< (3 : Nat)
  let remBv : BitVec 64 := lenBv &&& 7#64
  have hlen_tn : lenBv.toNat = bs.length := by
    dsimp only [lenBv]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]
  have hnb_tn : nbBv.toNat = bs.length / 8 := by
    dsimp only [nbBv]; rw [bv64_shr3_toNat, hlen_tn]
  have hrem_tn : remBv.toNat = bs.length % 8 := by
    dsimp only [remBv]; rw [bv64_and7_toNat, hlen_tn]
  have htail_eq : tailOffBv = BitVec.ofNat 64 ((bs.length / 8) * 8) := by
    dsimp only [tailOffBv]
    rw [bv64_shl3_eq_mul8 nbBv, hnb_tn]
  let h1 : BitVec 64 := lkHashStrBlocks bs 0 (bs.length / 8) h0
  let h2 : BitVec 64 :=
    if bs.length % 8 = 0 then h1
    else (lkHashStrTail bs ((bs.length / 8) * 8) (bs.length % 8) h1) * mC
  have hfinal_eq :
      (((h2 ^^^ (h2 >>> 47)) * mC) ^^^ (((h2 ^^^ (h2 >>> 47)) * mC) >>> 47)) =
      lkHashStrBytes bs seed := by
    dsimp only [h2, h1, h0, lenBv, mC]; unfold lkHashStrBytes; rfl
  apply FC.Head.head_wp_mul rfl rfl
  apply FC.Head.head_wp_xor rfl rfl
  apply FC.Head.head_wp_lshr_imm (c := 3) rfl rfl
  dsimp only [Arg.val, Prod.fst, Prod.snd]
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun s => (s.1, s.2, ())) (fun s => bs.length / 8 - s.2.toNat)
    (fun s => s.2.toNat ≤ bs.length / 8 ∧
      lkHashStrBlocks bs s.2.toNat (bs.length / 8 - s.2.toNat) s.1 = h1)
    (fun _ => Eq m) emp
    (fun _L hL => hL (h0, 0#64) m ⟨Nat.zero_le _, by simp [h1]⟩ (by rw [sep_emp]))
    fun _L ⟨hCur, i⟩ m1 ⟨hi_le, hblk⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1
  dsimp only at hi_le hblk
  by_cases hilt : i.toNat < bs.length / 8
  · have hult : i.ult nbBv = true := by
      unfold BitVec.ult; rw [hnb_tn]; change decide (i.toNat < bs.length / 8) = true
      exact decide_eq_true hilt
    have hoff : i <<< (3 : Nat) = BitVec.ofNat 64 (i.toNat * 8) :=
      bv64_shl3_eq_mul8 i
    have hl0 := loadVal_i8_bytes_at (bs := bs) (off := i.toNat * 8) (by omega) hlenLt hm
    have hl1 := loadVal_i8_bytes_off (bs := bs) (off := i.toNat * 8) (k := 1) (by omega) hlenLt hm
    have hl2 := loadVal_i8_bytes_off (bs := bs) (off := i.toNat * 8) (k := 2) (by omega) hlenLt hm
    have hl3 := loadVal_i8_bytes_off (bs := bs) (off := i.toNat * 8) (k := 3) (by omega) hlenLt hm
    have hl4 := loadVal_i8_bytes_off (bs := bs) (off := i.toNat * 8) (k := 4) (by omega) hlenLt hm
    have hl5 := loadVal_i8_bytes_off (bs := bs) (off := i.toNat * 8) (k := 5) (by omega) hlenLt hm
    have hl6 := loadVal_i8_bytes_off (bs := bs) (off := i.toNat * 8) (k := 6) (by omega) hlenLt hm
    have hl7 := loadVal_i8_bytes_off (bs := bs) (off := i.toNat * 8) (k := 7) (by omega) hlenLt hm
    rw [← hoff] at hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7
    let k0 : BitVec 64 := lkHashStrBlock bs (i.toNat * 8)
    let k1 : BitVec 64 := k0 * mC
    let k2 : BitVec 64 := k1 ^^^ (k1 >>> 47)
    let k3 : BitVec 64 := k2 * mC
    let hNext : BitVec 64 := (hCur ^^^ k3) * mC
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hblk' : lkHashStrBlocks bs (i + 1#64).toNat
        (bs.length / 8 - (i + 1#64).toNat) hNext = h1 := by
      rw [hi1]
      have hsub : bs.length / 8 - i.toNat = (bs.length / 8 - (i.toNat + 1)) + 1 := by omega
      rw [hsub, lkHashStrBlocks_succ] at hblk
      exact hblk
    have hih : _L (hNext, i + 1#64, ()) m :=
      ih (hNext, i + 1#64) m (by dsimp only; rw [hi1]; omega)
        ⟨by dsimp only; rw [hi1]; omega, hblk'⟩ (by rw [sep_emp])
    clear ih
    dsimp only [Blocks.get]
    apply FC.Head.head_wp_cmp_ult rfl rfl
    refine ⟨fun _ => ?_, fun hf => absurd (hult.symm.trans hf) (by decide)⟩
    apply head_wp_shl_imm_bind (c := 3) rfl rfl; intro offV hoffV
    dsimp only [Arg.val, Prod.fst, Prod.snd] at hoffV
    rw [← hoffV] at hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7
    apply FC.Head.head_wp_add rfl rfl
    apply head_wp_load_bind rfl hl0; intro b0 hb0
    apply head_wp_zext_bind rfl le_8_64; intro a0 ha0
    apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_add rfl rfl
    apply head_wp_load_bind rfl hl1; intro b1 hb1
    apply FC.Head.head_wp_zext rfl le_8_64; apply FC.Head.head_wp_shl_imm (c := 8) rfl rfl
    apply head_wp_or_bind rfl rfl; intro a1 ha1
    apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_add rfl rfl
    apply head_wp_load_bind rfl hl2; intro b2 hb2
    apply FC.Head.head_wp_zext rfl le_8_64; apply FC.Head.head_wp_shl_imm (c := 16) rfl rfl
    apply head_wp_or_bind rfl rfl; intro a2 ha2
    apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_add rfl rfl
    apply head_wp_load_bind rfl hl3; intro b3 hb3
    apply FC.Head.head_wp_zext rfl le_8_64; apply FC.Head.head_wp_shl_imm (c := 24) rfl rfl
    apply head_wp_or_bind rfl rfl; intro a3 ha3
    apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_add rfl rfl
    apply head_wp_load_bind rfl hl4; intro b4 hb4
    apply FC.Head.head_wp_zext rfl le_8_64; apply FC.Head.head_wp_shl_imm (c := 32) rfl rfl
    apply head_wp_or_bind rfl rfl; intro a4 ha4
    apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_add rfl rfl
    apply head_wp_load_bind rfl hl5; intro b5 hb5
    apply FC.Head.head_wp_zext rfl le_8_64; apply FC.Head.head_wp_shl_imm (c := 40) rfl rfl
    apply head_wp_or_bind rfl rfl; intro a5 ha5
    apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_add rfl rfl
    apply head_wp_load_bind rfl hl6; intro b6 hb6
    apply FC.Head.head_wp_zext rfl le_8_64; apply FC.Head.head_wp_shl_imm (c := 48) rfl rfl
    apply head_wp_or_bind rfl rfl; intro a6 ha6
    apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_add rfl rfl
    apply head_wp_load_bind rfl hl7; intro b7 hb7
    apply FC.Head.head_wp_zext rfl le_8_64; apply FC.Head.head_wp_shl_imm (c := 56) rfl rfl
    apply head_wp_or_bind rfl rfl; intro a7 ha7
    apply head_wp_mul_bind rfl rfl; intro k1v hk1v
    apply FC.Head.head_wp_lshr_imm (c := 47) rfl rfl
    apply head_wp_xor_bind rfl rfl; intro k2v hk2v
    apply head_wp_mul_bind rfl rfl; intro k3v hk3v
    apply head_wp_xor_bind rfl rfl; intro hxv hhxv
    apply head_wp_mul_bind rfl rfl; intro hnv hhnv
    apply FC.Head.head_wp_add rfl rfl
    apply FC.Head.head_wp_jump rfl rfl
    dsimp only [Arg.val, Prod.fst, Prod.snd] at ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
    dsimp only [Arg.val, Prod.fst, Prod.snd] at hk1v hk2v hk3v hhxv hhnv ⊢
    have ha7_eq : a7 = k0 := by
      rw [ha7, ha6, ha5, ha4, ha3, ha2, ha1, ha0, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
      rfl
    have hnv_eq : hnv = hNext := by
      rw [hhnv, hhxv, hk3v, hk2v, hk1v, ha7_eq]; rfl
    rw [hnv_eq]
    exact hih
  · have hult : i.ult nbBv = false := by
      unfold BitVec.ult; rw [hnb_tn]; change decide (i.toNat < bs.length / 8) = false
      exact decide_eq_false hilt
    have hsub0 : bs.length / 8 - i.toNat = 0 := by omega
    rw [hsub0, lkHashStrBlocks_zero] at hblk
    clear ih
    dsimp only [Blocks.get]
    apply FC.Head.head_wp_cmp_ult rfl rfl
    refine ⟨fun ht => absurd (ht.symm.trans hult) (by decide), fun _ => ?_⟩
    apply FC.Head.head_wp_shl_imm (c := 3) rfl rfl; dsimp only [Arg.val, Prod.fst, Prod.snd]
    apply FC.Head.head_wp_and rfl rfl; dsimp only [Arg.val, Prod.fst, Prod.snd]
    refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
      (fun v m2 => v = h2 ∧ m = m2) ?_ ?_
    · rintro _J1 vh2 _ ⟨hvh2, rfl⟩
      apply FC.Head.head_wp_lshr_imm (c := 47) rfl rfl
      apply head_wp_xor_bind rfl rfl; intro x1 hx1
      apply head_wp_mul_bind rfl rfl; intro x2 hx2
      apply FC.Head.head_wp_lshr_imm (c := 47) rfl rfl
      apply FC.Head.head_wp_xor rfl rfl
      apply FC.Head.head_wp_ret rfl
      dsimp only [Arg.val, Prod.fst, Prod.snd] at hx1 hx2 ⊢
      rw [hx2, hx1, hvh2]
      change Q (((h2 ^^^ (h2 >>> 47)) * mC) ^^^ (((h2 ^^^ (h2 >>> 47)) * mC) >>> 47), ()) m
      rw [hfinal_eq]; exact hQ
    · intro J1 hJ1
      apply FC.Head.head_wp_cmp_ne rfl rfl
      by_cases hrem0 : bs.length % 8 = 0
      · have hremZ : remBv = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrem_tn, hrem0]; rfl)
        have hne : (remBv != 0#64) = false := by rw [hremZ]; rfl
        have hvh : hCur = h2 := by dsimp only [h2]; rw [ite_eq_left hrem0, hblk]
        refine ⟨fun ht => absurd (ht.symm.trans hne) (by decide), fun _ => hJ1 _ m ⟨hvh, rfl⟩⟩
      · have hremNe : remBv ≠ 0#64 := fun hz => hrem0 (by rw [← hrem_tn, hz]; rfl)
        have hne : (remBv != 0#64) = true := bne_iff_ne.mpr hremNe
        refine ⟨fun _ => ?_, fun hf => absurd (hne.symm.trans hf) (by decide)⟩
        refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
          (fun s => (s.1, s.2, ())) (fun s => s.2.toNat)
          (fun s => s.2.toNat ≤ bs.length % 8 ∧
            lkHashStrTail bs ((bs.length / 8) * 8) s.2.toNat s.1 =
              lkHashStrTail bs ((bs.length / 8) * 8) (bs.length % 8) h1)
          (fun _ => Eq m) emp
          (fun _L2 hL2 => hL2 (hCur, remBv) m
            ⟨by dsimp only; rw [hrem_tn]; exact Nat.le_refl _, by dsimp only; rw [hrem_tn, hblk]⟩
            (by rw [sep_emp]))
          fun _L2 ⟨htCur, j⟩ m2 ⟨hj_le, htail⟩ hm2 ih2 => ?_
        rw [sep_emp] at hm2; subst hm2
        dsimp only at hj_le htail
        by_cases hjpos : 0 < j.toNat
        · have hultJ : (0#64 : BitVec 64).ult j = true := by
            unfold BitVec.ult; change decide (0 < j.toNat) = true; exact decide_eq_true hjpos
          have hj1_tn : (j - 1#64).toNat = j.toNat - 1 := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ j.toNat; omega)]; rfl
          have hj1_bv : BitVec.ofNat 64 (j.toNat - 1) = j - 1#64 :=
            BitVec.eq_of_toNat_eq (by
              rw [BitVec.toNat_ofNat, hj1_tn, Nat.mod_eq_of_lt (by omega)])
          have hlj := loadVal_i8_bytes_off (bs := bs)
            (off := (bs.length / 8) * 8) (k := j.toNat - 1) (by omega) hlenLt hm
          rw [← htail_eq, hj1_bv] at hlj
          have hsh : ((j - 1#64) <<< (3 : Nat)).toNat % 64 = (j.toNat - 1) * 8 := by
            have h1 := bv64_shl3_eq_mul8 (j - 1#64)
            rw [hj1_tn] at h1
            rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          let b64 : BitVec 64 :=
            (bs.getD ((bs.length / 8) * 8 + (j.toNat - 1)) 0).toBitVec.setWidth 64
          let htNext : BitVec 64 := htCur ^^^ (b64 <<< (((j - 1#64) <<< (3 : Nat)).toNat % 64))
          have htail' : lkHashStrTail bs ((bs.length / 8) * 8) (j - 1#64).toNat htNext =
              lkHashStrTail bs ((bs.length / 8) * 8) (bs.length % 8) h1 := by
            rw [hj1_tn]
            have hjs : j.toNat = (j.toNat - 1) + 1 := by omega
            rw [hjs, lkHashStrTail.eq_2] at htail
            dsimp only [htNext]; rw [hsh]; exact htail
          have hih2 : _L2 (htNext, j - 1#64, ()) m :=
            ih2 (htNext, j - 1#64) m (by dsimp only; rw [hj1_tn]; omega)
              ⟨by dsimp only; rw [hj1_tn]; omega, htail'⟩ (by rw [sep_emp])
          clear ih2
          dsimp only [Blocks.get]
          apply FC.Head.head_wp_cmp_ugt rfl rfl
          refine ⟨fun _ => ?_, fun hf => absurd (hultJ.symm.trans hf) (by decide)⟩
          apply head_wp_sub_bind rfl rfl; intro jm1 hjm1
          dsimp only [Arg.val, Prod.fst, Prod.snd] at hjm1
          change jm1 = j - 1#64 at hjm1
          rw [← hjm1] at hlj
          apply FC.Head.head_wp_add rfl rfl
          apply FC.Head.head_wp_add rfl rfl
          apply FC.Head.head_wp_load rfl hlj
          apply FC.Head.head_wp_zext rfl le_8_64
          apply FC.Head.head_wp_shl_imm (c := 3) rfl rfl
          apply FC.Head.head_wp_shl rfl rfl
          apply FC.Head.head_wp_xor rfl rfl
          apply FC.Head.head_wp_jump rfl rfl
          dsimp only [Arg.val, Prod.fst, Prod.snd]
          rw [hjm1]
          exact hih2
        · have hultJ : (0#64 : BitVec 64).ult j = false := by
            unfold BitVec.ult; change decide (0 < j.toNat) = false; exact decide_eq_false hjpos
          have hj0 : j.toNat = 0 := by omega
          rw [hj0, lkHashStrTail.eq_1] at htail
          have hvh : htCur * mC = h2 := by
            dsimp only [h2]; rw [ite_eq_right hrem0, htail]
          clear ih2
          dsimp only [Blocks.get]
          apply FC.Head.head_wp_cmp_ugt rfl rfl
          refine ⟨fun ht => absurd (ht.symm.trans hultJ) (by decide), fun _ => ?_⟩
          apply FC.Head.head_wp_mul rfl rfl
          apply FC.Head.head_wp_jump rfl rfl
          exact hJ1 _ m ⟨hvh, rfl⟩

@[expose] def lkStringHashSpec : Spec [i64] [i64] :=
  fun (s, ()) m Q _ =>
    ∃ bs : List UInt8,
      lkStringMemAt s bs m ∧ Q (lkHashStrBytes bs 11#64, ()) m

theorem lk_string_hash_wp (Γ : Env)
    (hSz : Γ.Has "lk_string_size" lkStringSizeSpec)
    (hHsb : Γ.Has "lk_hash_str_bytes" lkHashStrBytesSpec) :
    ∀ xs m Q X, lkStringHashSpec xs m Q X → Func.wp Γ lk_string_hash.body xs m Q X := by
  dsimp [lk_string_hash]; rintro ⟨s, ⟨⟩⟩ m Q X ⟨bs, ⟨hl, F, hm⟩, hQ⟩
  unfold Func.wp lk_string_hash_body
  obtain ⟨hszPos, hblen⟩ := bv64_ofNat_sub1 hl
  apply wp_call_of_spec; apply hSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
  refine ⟨BitVec.ofNat 64 (bs.length + 1), bytes (s + 32#64) bs ⋆ F,
    sep_cast hm (by ac_rfl), ?_⟩
  refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
    (fun v m1 => v = BitVec.ofNat 64 bs.length ∧ m = m1) ?_ ?_
  · rintro _J v _ ⟨hv, rfl⟩; subst hv
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hHsb; dsimp only [vals, Arg.val, lkHashStrBytesSpec]
        exact ⟨bs, cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ F,
          by omega, rfl, sep_cast hm (by ac_rfl), hQ⟩
  · intro J hJ
    exact FC.Head.head_wp_cmp_ugt rfl rfl
      ⟨fun _ => FC.Head.head_wp_sub rfl rfl (hJ _ m ⟨hblen, rfl⟩),
       fun hf => absurd (hszPos.symm.trans hf) (by decide)⟩

@[expose] def lkNameMkStrSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, pre, s, ()) m Q _ =>
    ∃ (preH : BitVec 64) (bs : List UInt8)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkNameHashAt pre preH m ∧
      lkStringMemAt s bs m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 32 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecNonFreeSpec (rt, pre, ()) m1
          (fun _ m2 =>
            lkDecNonFreeSpec (rt, s, ()) m2
              (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          32 ≤ cap ∧ cap = allocCap 32 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
           cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s ⋆
           cell64 (p + 24#64) (lkMixHash preH (lkHashStrBytes bs 11#64)) ⋆
           region (p + 32#64) (cap - 32) ⋆ R) m') →
        Q (p, ()) m')

theorem lk_name_mk_str_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecNonFreeSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hSH : Γ.Has "lk_string_hash" lkStringHashSpec) :
    ∀ xs m Q X, lkNameMkStrSpec xs m Q X → Func.wp Γ lk_name_mk_str.body xs m Q X := by
  dsimp [lk_name_mk_str]
  rintro ⟨rt, pre, s, ⟨⟩⟩ m Q X ⟨preH, bs, regs, live, rm, R, hNAt, hSAt, hm, hOom, hQ⟩
  unfold Func.wp lk_name_mk_str_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine lkNameHashSpec_of_at hNAt ?_
  apply wp_call_of_spec; apply hSH; dsimp only [vals, Arg.val, lkStringHashSpec]
  refine ⟨bs, hSAt, ?_⟩
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hcap16, hcap_al,
       hp_fit, hnone, hm1⟩
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecNonFreeSpec_mono (hOom m1 hoom hm1) (fun _ m2 hdec2 => ?_)
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecNonFreeSpec_mono hdec2 (fun _ m3 hQ3 => ?_)
        clear hQ; sym => fsteps
  · have hcap_ge : 32 ≤ cap := hal_le
    let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
      region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
    obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24)
      (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
        array64 (p + 8#64) [1#64, 1#64] ⋆ R)
      (by omega) (by omega) (sep_cast hm1 (by ac_rfl))
    simp only [array64, sep_emp] at hm2
    have h16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [h16] at hm2
    let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆ region (p + 32#64) (cap - 32) ⋆ R
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) wd ⋆ FKeep,
          by rw [bv64_add_off0]; dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
        rw [bv64_add_off0] at hm3
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, cell64 (p + 8#64) pre ⋆ cell64 (p + 24#64) wd ⋆ FKeep,
          by rw [bv64_add_off1]; framecalc using hm3, fun m3 hm4 => ?_⟩
        rw [bv64_add_off1] at hm4
        apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
        refine ⟨wd, cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s ⋆ FKeep,
          by rw [bv64_add_sc]; change (cell64 (p + 24#64) wd ⋆ _) m3; framecalc using hm4,
          fun m4 hm5 => ?_⟩
        rw [bv64_add_sc] at hm5
        change (cell64 (p + 24#64) _ ⋆ _) m4 at hm5
        sym =>
          fsteps
          tactic =>
            refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
            dsimp only [FKeep] at hm5; framecalc using hm5

/-- Non-separating read-only view of a `Literal` (`natVal` or `strVal`) with hash `h` in `m`. -/
@[expose] def lkLitHashAt (l h : BitVec 64) (m : Mem 64) : Prop :=
  isTaggedScalar l = false ∧
  ∃ (hdr : LeanObjHdr) (v : BitVec 64) (F : Mem 64 → Prop),
    (LeanObjHdr.bytesRep.atPtr l hdr ⋆ cell64 (l + 8#64) v ⋆ F) m ∧
    if hdr.tag = 0#8 then lkNatHashAt v h m
    else ∃ bs : List UInt8, lkStringMemAt v bs m ∧ h = lkHashStrBytes bs 11#64

@[expose] def lkLitHashSpec : Spec [i64] [i64] :=
  fun (l, ()) m Q _ =>
    ∃ h : BitVec 64, lkLitHashAt l h m ∧ Q (h, ()) m

private theorem bv8_sw32_eq_zero (t : BitVec 8) : t.setWidth 32 = 0#32 ↔ t = 0#8 :=
  ⟨fun h => BitVec.eq_of_toNat_eq (by
    have ht := congrArg BitVec.toNat h; have hlt := t.isLt
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : t.toNat < 2 ^ 32)] at ht
    exact ht),
   fun h => by subst h; rfl⟩

theorem lk_lit_hash_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNatH : Γ.Has "lk_nat_hash" lkNatHashSpec)
    (hSH : Γ.Has "lk_string_hash" lkStringHashSpec) :
    ∀ xs m Q X, lkLitHashSpec xs m Q X → Func.wp Γ lk_lit_hash.body xs m Q X := by
  dsimp [lk_lit_hash]; rintro ⟨l, ⟨⟩⟩ m Q X ⟨h, ⟨hns, hdr, v, F, hm, hbr⟩, hQ⟩
  unfold Func.wp lk_lit_hash_body
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  rw [ite_eq_right (by rw [hns]; decide)]
  refine ⟨hdr, cell64 (l + 8#64) v ⋆ F, sep_cast hm (by ac_rfl), ?_⟩
  have hcell : (cell64 (l + 8#64) v ⋆ (LeanObjHdr.bytesRep.atPtr l hdr ⋆ F)) m := by
    framecalc using hm
  by_cases h0 : hdr.tag = 0#8
  · rw [ite_eq_left h0] at hbr
    have ht0 : hdr.tag.setWidth 32 = 0#32 := (bv8_sw32_eq_zero hdr.tag).mpr h0
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨v, LeanObjHdr.bytesRep.atPtr l hdr ⋆ F, by rw [bv64_add_off0]; exact hcell, ?_⟩
        apply wp_call_of_spec; apply hNatH; dsimp only [vals, Arg.val]
        exact lkNatHashSpec_of_at hbr hQ
  · rw [ite_eq_right h0] at hbr; rcases hbr with ⟨bs, hSAt, rfl⟩
    have htne : hdr.tag.setWidth 32 ≠ 0#32 := fun hz => h0 ((bv8_sw32_eq_zero hdr.tag).mp hz)
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨v, LeanObjHdr.bytesRep.atPtr l hdr ⋆ F, by rw [bv64_add_off0]; exact hcell, ?_⟩
        apply wp_call_of_spec; apply hSH; dsimp only [vals, Arg.val, lkStringHashSpec]
        exact ⟨bs, hSAt, hQ⟩

@[expose] def lkExprLitData (lh : BitVec 64) : BitVec 64 :=
  lkExprMkDataFlags ((lkMixHash 3#64 lh).setWidth 32) 0 0 0#32

@[expose] def lkExprMkLitSpec : Spec [i64, i64] [i64] :=
  fun (rt, lit, ()) m Q _ =>
    ∃ (lh : BitVec 64) (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (R : Mem 64 → Prop),
      lkLitHashAt lit lh m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 24 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecNonFreeSpec (rt, lit, ()) m1
          (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          24 ≤ cap ∧ cap = allocCap 24 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 9 1 8) ⋆
           cell64 (p + 8#64) lit ⋆ cell64 (p + 16#64) (lkExprLitData lh) ⋆
           region (p + 24#64) (cap - 24) ⋆ R) m') →
        Q (p, ()) m')

theorem lk_expr_mk_lit_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecNonFreeSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hLitH : Γ.Has "lk_lit_hash" lkLitHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkLitSpec xs m Q X → Func.wp Γ lk_expr_mk_lit.body xs m Q X := by
  dsimp [lk_expr_mk_lit]; rintro ⟨rt, lit, ⟨⟩⟩ m Q X ⟨lh, regs, live, rm, R, hLAt, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_lit_body
  apply wp_call_of_spec; apply hLitH; dsimp only [vals, Arg.val, lkLitHashSpec]
  refine ⟨lh, hLAt, ?_⟩
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorSpec]
      rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
      refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
      rcases hres with ⟨rfl, hoom, hm1⟩ |
          ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hcap16, hcap_al,
           hp_fit, hnone, hm1⟩
      · sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecNonFreeSpec_mono (hOom m1 hoom hm1) (fun _ m2 hQ2 => ?_)
            clear hQ; sym => fsteps
      · have hcap_ge : 24 ≤ cap := hal_le
        let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
        change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 9 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆
          region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
        obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16)
          (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
            LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 9 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆ R)
          (by omega) (by omega) (sep_cast hm1 (by ac_rfl))
        simp only [array64, sep_emp] at hm2
        let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 9 1 8) ⋆ region (p + 24#64) (cap - 24) ⋆ R
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, cell64 (p + 16#64) wd ⋆ FKeep,
              by rw [bv64_add_off0]; dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
            rw [bv64_add_off0] at hm3
            apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
            refine ⟨wd, cell64 (p + 8#64) lit ⋆ FKeep,
              by rw [bv64_add_sc]; change (cell64 (p + 16#64) wd ⋆ _) m2; framecalc using hm3,
              fun m3 hm4 => ?_⟩
            rw [bv64_add_sc] at hm4
            change (cell64 (p + 16#64) _ ⋆ _) m3 at hm4
            sym =>
              fsteps
              tactic =>
                refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                dsimp only [FKeep] at hm4; unfold lkExprLitData; framecalc using hm4

/-! ## 2. All `6/6` `Replace` Pointer-Sharing Updaters -/

@[expose] def lkExprUpdateAppSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, orig, nfn, narg, ()) m Q X =>
    ∃ (ofn oarg : BitVec 64) (F : Mem 64 → Prop),
      (cell64 (orig + 8#64) ofn ⋆ cell64 (orig + 16#64) oarg ⋆ F) m ∧
      if nfn = ofn ∧ narg = oarg then
        lkDecNonFreeSpec (rt, nfn, ()) m
          (fun _ m1 =>
            lkDecNonFreeSpec (rt, narg, ()) m1
              (fun _ m2 =>
                lkIncSpec (orig, ()) m2 (fun _ m3 => Q (orig, ()) m3) (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)
      else
        lkExprMkAppSpec (rt, nfn, narg, ()) m Q X

theorem lk_expr_update_app_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecNonFreeSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec) :
    ∀ xs m Q X, lkExprUpdateAppSpec xs m Q X → Func.wp Γ lk_expr_update_app.body xs m Q X := by
  dsimp [lk_expr_update_app]; rintro ⟨rt, orig, nfn, narg, ⟨⟩⟩ m Q X ⟨ofn, oarg, F, hm, hbr⟩
  unfold Func.wp lk_expr_update_app_body
  have hc0 : (cell64 (orig + 8#64) ofn ⋆ (cell64 (orig + 16#64) oarg ⋆ F)) m := by
    framecalc using hm
  have hc1 : (cell64 (orig + 16#64) oarg ⋆ (cell64 (orig + 8#64) ofn ⋆ F)) m := by
    framecalc using hm
  refine wp_join_state0 (α := Unit) (fun _ m1 => m = m1 ∧ ¬(nfn = ofn ∧ narg = oarg)) ?_ ?_
  · rintro _J _ _ ⟨rfl, hne⟩
    dsimp only [Blocks.get]
    rw [ite_eq_right hne] at hbr
    apply wp_call_of_spec; apply hMkApp; dsimp only [vals, Arg.val]; exact hbr
  · intro J hJ
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    refine ⟨ofn, cell64 (orig + 16#64) oarg ⋆ F, by rw [bv64_add_off0]; exact hc0, ?_⟩
    apply FC.Head.head_wp_cmp_eq rfl rfl
    by_cases hf : nfn = ofn
    · have hft : (nfn == ofn) = true := beq_iff_eq.mpr hf
      refine ⟨fun _ => ?_, fun hff => absurd (hft.symm.trans hff) (by decide)⟩
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨oarg, cell64 (orig + 8#64) ofn ⋆ F, by rw [bv64_add_off1]; exact hc1, ?_⟩
      apply FC.Head.head_wp_cmp_eq rfl rfl
      by_cases ha : narg = oarg
      · have hat : (narg == oarg) = true := beq_iff_eq.mpr ha
        refine ⟨fun _ => ?_, fun haf => absurd (hat.symm.trans haf) (by decide)⟩
        rw [ite_eq_left ⟨hf, ha⟩] at hbr
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecNonFreeSpec_mono hbr (fun _ m1 h1 => ?_)
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecNonFreeSpec_mono h1 (fun _ m2 h2 => ?_)
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono h2 (fun _ m3 h3 => ?_)
        exact h3
      · have haf : (narg == oarg) = false := beq_false_of_ne ha
        refine ⟨fun hat => absurd (hat.symm.trans haf) (by decide), fun _ => ?_⟩
        exact hJ () m ⟨rfl, fun h => ha h.2⟩
    · have hff : (nfn == ofn) = false := beq_false_of_ne hf
      refine ⟨fun hft => absurd (hft.symm.trans hff) (by decide), fun _ => ?_⟩
      exact hJ () m ⟨rfl, fun h => hf h.1⟩

@[expose] def lkExprUpdateBinderSpec (tag : Nat) (seed : BitVec 32) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, orig, nty, nbody, ()) m Q X =>
    ∃ (nm oty obody : BitVec 64) (F : Mem 64 → Prop),
      (cell64 (orig + 8#64) nm ⋆ cell64 (orig + 16#64) oty ⋆ cell64 (orig + 24#64) obody ⋆ F) m ∧
      if nty = oty ∧ nbody = obody then
        lkDecNonFreeSpec (rt, nty, ()) m
          (fun _ m1 =>
            lkDecNonFreeSpec (rt, nbody, ()) m1
              (fun _ m2 =>
                lkIncSpec (orig, ()) m2 (fun _ m3 => Q (orig, ()) m3) (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)
      else
        lkIncSpec (nm, ()) m
          (fun _ m1 =>
            lkExprBinderInfoSpec (orig, ()) m1
              (fun (bi, ()) m2 =>
                lkExprMkBinderSpec tag seed (rt, nm, nty, nbody, bi, ()) m2 Q X)
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)

theorem lk_expr_update_lam_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecNonFreeSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hMkLam : Γ.Has "lk_expr_mk_lam" (lkExprMkBinderSpec 6 29#32)) :
    ∀ xs m Q X, lkExprUpdateBinderSpec 6 29#32 xs m Q X →
      Func.wp Γ lk_expr_update_lam.body xs m Q X := by
  dsimp [lk_expr_update_lam]
  rintro ⟨rt, orig, nty, nbody, ⟨⟩⟩ m Q X ⟨nm, oty, obody, F, hm, hbr⟩
  unfold Func.wp lk_expr_update_lam_body
  have hc0 : (cell64 (orig + 8#64) nm ⋆
      (cell64 (orig + 16#64) oty ⋆ cell64 (orig + 24#64) obody ⋆ F)) m := by framecalc using hm
  have hc1 : (cell64 (orig + 16#64) oty ⋆
      (cell64 (orig + 8#64) nm ⋆ cell64 (orig + 24#64) obody ⋆ F)) m := by framecalc using hm
  have hc2 : (cell64 (orig + 24#64) obody ⋆
      (cell64 (orig + 8#64) nm ⋆ cell64 (orig + 16#64) oty ⋆ F)) m := by framecalc using hm
  refine wp_join_state0 (α := Unit) (fun _ m1 => m = m1 ∧ ¬(nty = oty ∧ nbody = obody)) ?_ ?_
  · rintro _J _ _ ⟨rfl, hne⟩
    dsimp only [Blocks.get]
    rw [ite_eq_right hne] at hbr
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    refine ⟨nm, cell64 (orig + 16#64) oty ⋆ cell64 (orig + 24#64) obody ⋆ F,
      by rw [bv64_add_off0]; exact hc0, ?_⟩
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine lkIncSpec_mono hbr (fun _ m1 h1 => ?_)
    apply wp_call_of_spec; apply hBI; dsimp only [vals, Arg.val]
    refine lkExprBinderInfoSpec_mono h1 (fun (bi, ()) m2 h2 => ?_)
    apply wp_call_of_spec; apply hMkLam; dsimp only [vals, Arg.val]; exact h2
  · intro J hJ
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    refine ⟨oty, cell64 (orig + 8#64) nm ⋆ cell64 (orig + 24#64) obody ⋆ F,
      by rw [bv64_add_off1]; exact hc1, ?_⟩
    apply FC.Head.head_wp_cmp_eq rfl rfl
    by_cases ht : nty = oty
    · have htt : (nty == oty) = true := beq_iff_eq.mpr ht
      refine ⟨fun _ => ?_, fun hff => absurd (htt.symm.trans hff) (by decide)⟩
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨obody, cell64 (orig + 8#64) nm ⋆ cell64 (orig + 16#64) oty ⋆ F,
        by rw [bv64_add_off2]; exact hc2, ?_⟩
      apply FC.Head.head_wp_cmp_eq rfl rfl
      by_cases hb : nbody = obody
      · have hbt : (nbody == obody) = true := beq_iff_eq.mpr hb
        refine ⟨fun _ => ?_, fun hbf => absurd (hbt.symm.trans hbf) (by decide)⟩
        rw [ite_eq_left ⟨ht, hb⟩] at hbr
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecNonFreeSpec_mono hbr (fun _ m1 h1 => ?_)
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecNonFreeSpec_mono h1 (fun _ m2 h2 => ?_)
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono h2 (fun _ m3 h3 => ?_)
        exact h3
      · have hbf : (nbody == obody) = false := beq_false_of_ne hb
        refine ⟨fun hbt => absurd (hbt.symm.trans hbf) (by decide), fun _ => ?_⟩
        exact hJ () m ⟨rfl, fun h => hb h.2⟩
    · have htf : (nty == oty) = false := beq_false_of_ne ht
      refine ⟨fun htt => absurd (htt.symm.trans htf) (by decide), fun _ => ?_⟩
      exact hJ () m ⟨rfl, fun h => ht h.1⟩
where
  lkExprBinderInfoSpec_mono {e : BitVec 64} {m : Mem 64}
      {Q1 Q2 : Tup Val [i32] → Mem 64 → Prop} {X1 X2}
      (h : lkExprBinderInfoSpec (e, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
      lkExprBinderInfoSpec (e, ()) m Q2 X2 := by
    rcases h with ⟨hns, hdr, R, hbr⟩
    refine ⟨hns, hdr, R, ?_⟩
    by_cases hbi : hdr.tag = 6#8 ∨ hdr.tag = 7#8
    · rw [ite_eq_left hbi] at hbr ⊢; rcases hbr with ⟨bi, hm, hQ⟩; exact ⟨bi, hm, himp _ _ hQ⟩
    · rw [ite_eq_right hbi] at hbr ⊢; exact ⟨hbr.1, himp _ _ hbr.2⟩

theorem lk_expr_update_forall_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecNonFreeSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hMkForall : Γ.Has "lk_expr_mk_forall" (lkExprMkBinderSpec 7 31#32)) :
    ∀ xs m Q X, lkExprUpdateBinderSpec 7 31#32 xs m Q X →
      Func.wp Γ lk_expr_update_forall.body xs m Q X := by
  dsimp [lk_expr_update_forall]
  rintro ⟨rt, orig, nty, nbody, ⟨⟩⟩ m Q X ⟨nm, oty, obody, F, hm, hbr⟩
  unfold Func.wp lk_expr_update_forall_body
  have hc0 : (cell64 (orig + 8#64) nm ⋆
      (cell64 (orig + 16#64) oty ⋆ cell64 (orig + 24#64) obody ⋆ F)) m := by framecalc using hm
  have hc1 : (cell64 (orig + 16#64) oty ⋆
      (cell64 (orig + 8#64) nm ⋆ cell64 (orig + 24#64) obody ⋆ F)) m := by framecalc using hm
  have hc2 : (cell64 (orig + 24#64) obody ⋆
      (cell64 (orig + 8#64) nm ⋆ cell64 (orig + 16#64) oty ⋆ F)) m := by framecalc using hm
  refine wp_join_state0 (α := Unit) (fun _ m1 => m = m1 ∧ ¬(nty = oty ∧ nbody = obody)) ?_ ?_
  · rintro _J _ _ ⟨rfl, hne⟩
    dsimp only [Blocks.get]
    rw [ite_eq_right hne] at hbr
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    refine ⟨nm, cell64 (orig + 16#64) oty ⋆ cell64 (orig + 24#64) obody ⋆ F,
      by rw [bv64_add_off0]; exact hc0, ?_⟩
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine lkIncSpec_mono hbr (fun _ m1 h1 => ?_)
    apply wp_call_of_spec; apply hBI; dsimp only [vals, Arg.val]
    refine lk_expr_update_lam_wp.lkExprBinderInfoSpec_mono h1 (fun (bi, ()) m2 h2 => ?_)
    apply wp_call_of_spec; apply hMkForall; dsimp only [vals, Arg.val]; exact h2
  · intro J hJ
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    refine ⟨oty, cell64 (orig + 8#64) nm ⋆ cell64 (orig + 24#64) obody ⋆ F,
      by rw [bv64_add_off1]; exact hc1, ?_⟩
    apply FC.Head.head_wp_cmp_eq rfl rfl
    by_cases ht : nty = oty
    · have htt : (nty == oty) = true := beq_iff_eq.mpr ht
      refine ⟨fun _ => ?_, fun hff => absurd (htt.symm.trans hff) (by decide)⟩
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨obody, cell64 (orig + 8#64) nm ⋆ cell64 (orig + 16#64) oty ⋆ F,
        by rw [bv64_add_off2]; exact hc2, ?_⟩
      apply FC.Head.head_wp_cmp_eq rfl rfl
      by_cases hb : nbody = obody
      · have hbt : (nbody == obody) = true := beq_iff_eq.mpr hb
        refine ⟨fun _ => ?_, fun hbf => absurd (hbt.symm.trans hbf) (by decide)⟩
        rw [ite_eq_left ⟨ht, hb⟩] at hbr
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecNonFreeSpec_mono hbr (fun _ m1 h1 => ?_)
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecNonFreeSpec_mono h1 (fun _ m2 h2 => ?_)
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono h2 (fun _ m3 h3 => ?_)
        exact h3
      · have hbf : (nbody == obody) = false := beq_false_of_ne hb
        refine ⟨fun hbt => absurd (hbt.symm.trans hbf) (by decide), fun _ => ?_⟩
        exact hJ () m ⟨rfl, fun h => hb h.2⟩
    · have htf : (nty == oty) = false := beq_false_of_ne ht
      refine ⟨fun htt => absurd (htt.symm.trans htf) (by decide), fun _ => ?_⟩
      exact hJ () m ⟨rfl, fun h => ht h.1⟩

@[expose] def lkExprUpdateLetSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, orig, nty, nval, nbody, ()) m Q X =>
    ∃ (nm oty oval obody : BitVec 64) (F : Mem 64 → Prop),
      (cell64 (orig + 8#64) nm ⋆ cell64 (orig + 16#64) oty ⋆
       cell64 (orig + 24#64) oval ⋆ cell64 (orig + 32#64) obody ⋆ F) m ∧
      if nty = oty ∧ nval = oval ∧ nbody = obody then
        lkDecNonFreeSpec (rt, nty, ()) m
          (fun _ m1 =>
            lkDecNonFreeSpec (rt, nval, ()) m1
              (fun _ m2 =>
                lkDecNonFreeSpec (rt, nbody, ()) m2
                  (fun _ m3 =>
                    lkIncSpec (orig, ()) m3 (fun _ m4 => Q (orig, ()) m4) (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)
      else
        lkIncSpec (nm, ()) m
          (fun _ m1 =>
            lkExprLetNondepSpec (orig, ()) m1
              (fun (nd, ()) m2 =>
                lkExprMkLetSpec (rt, nm, nty, nval, nbody, nd, ()) m2 Q X)
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)

theorem lk_expr_update_let_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecNonFreeSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hND : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec)
    (hMkLet : Γ.Has "lk_expr_mk_let" lkExprMkLetSpec) :
    ∀ xs m Q X, lkExprUpdateLetSpec xs m Q X → Func.wp Γ lk_expr_update_let.body xs m Q X := by
  dsimp [lk_expr_update_let]
  rintro ⟨rt, orig, nty, nval, nbody, ⟨⟩⟩ m Q X ⟨nm, oty, oval, obody, F, hm, hbr⟩
  unfold Func.wp lk_expr_update_let_body
  have hc0 : (cell64 (orig + 8#64) nm ⋆ (cell64 (orig + 16#64) oty ⋆
      cell64 (orig + 24#64) oval ⋆ cell64 (orig + 32#64) obody ⋆ F)) m := by framecalc using hm
  have hc1 : (cell64 (orig + 16#64) oty ⋆ (cell64 (orig + 8#64) nm ⋆
      cell64 (orig + 24#64) oval ⋆ cell64 (orig + 32#64) obody ⋆ F)) m := by framecalc using hm
  have hc2 : (cell64 (orig + 24#64) oval ⋆ (cell64 (orig + 8#64) nm ⋆
      cell64 (orig + 16#64) oty ⋆ cell64 (orig + 32#64) obody ⋆ F)) m := by framecalc using hm
  have hc3 : (cell64 (orig + 32#64) obody ⋆ (cell64 (orig + 8#64) nm ⋆
      cell64 (orig + 16#64) oty ⋆ cell64 (orig + 24#64) oval ⋆ F)) m := by framecalc using hm
  refine wp_join_state0 (α := Unit)
    (fun _ m1 => m = m1 ∧ ¬(nty = oty ∧ nval = oval ∧ nbody = obody)) ?_ ?_
  · rintro _J _ _ ⟨rfl, hne⟩
    dsimp only [Blocks.get]
    rw [ite_eq_right hne] at hbr
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    refine ⟨nm, cell64 (orig + 16#64) oty ⋆ cell64 (orig + 24#64) oval ⋆
      cell64 (orig + 32#64) obody ⋆ F, by rw [bv64_add_off0]; exact hc0, ?_⟩
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine lkIncSpec_mono hbr (fun _ m1 h1 => ?_)
    apply wp_call_of_spec; apply hND; dsimp only [vals, Arg.val]
    refine lkExprLetNondepSpec_mono h1 (fun (nd, ()) m2 h2 => ?_)
    apply wp_call_of_spec; apply hMkLet; dsimp only [vals, Arg.val]; exact h2
  · intro J hJ
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
    refine ⟨oty, cell64 (orig + 8#64) nm ⋆ cell64 (orig + 24#64) oval ⋆
      cell64 (orig + 32#64) obody ⋆ F, by rw [bv64_add_off1]; exact hc1, ?_⟩
    apply FC.Head.head_wp_cmp_eq rfl rfl
    by_cases ht : nty = oty
    · have htt : (nty == oty) = true := beq_iff_eq.mpr ht
      refine ⟨fun _ => ?_, fun hff => absurd (htt.symm.trans hff) (by decide)⟩
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
      refine ⟨oval, cell64 (orig + 8#64) nm ⋆ cell64 (orig + 16#64) oty ⋆
        cell64 (orig + 32#64) obody ⋆ F, by rw [bv64_add_off2]; exact hc2, ?_⟩
      apply FC.Head.head_wp_cmp_eq rfl rfl
      by_cases hv : nval = oval
      · have hvt : (nval == oval) = true := beq_iff_eq.mpr hv
        refine ⟨fun _ => ?_, fun hvf => absurd (hvt.symm.trans hvf) (by decide)⟩
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨obody, cell64 (orig + 8#64) nm ⋆ cell64 (orig + 16#64) oty ⋆
          cell64 (orig + 24#64) oval ⋆ F, by rw [bv64_add_off3]; exact hc3, ?_⟩
        apply FC.Head.head_wp_cmp_eq rfl rfl
        by_cases hb : nbody = obody
        · have hbt : (nbody == obody) = true := beq_iff_eq.mpr hb
          refine ⟨fun _ => ?_, fun hbf => absurd (hbt.symm.trans hbf) (by decide)⟩
          rw [ite_eq_left ⟨ht, hv, hb⟩] at hbr
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecNonFreeSpec_mono hbr (fun _ m1 h1 => ?_)
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecNonFreeSpec_mono h1 (fun _ m2 h2 => ?_)
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecNonFreeSpec_mono h2 (fun _ m3 h3 => ?_)
          apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
          refine lkIncSpec_mono h3 (fun _ m4 h4 => ?_)
          exact h4
        · have hbf : (nbody == obody) = false := beq_false_of_ne hb
          refine ⟨fun hbt => absurd (hbt.symm.trans hbf) (by decide), fun _ => ?_⟩
          exact hJ () m ⟨rfl, fun h => hb h.2.2⟩
      · have hvf : (nval == oval) = false := beq_false_of_ne hv
        refine ⟨fun hvt => absurd (hvt.symm.trans hvf) (by decide), fun _ => ?_⟩
        exact hJ () m ⟨rfl, fun h => hv h.2.1⟩
    · have htf : (nty == oty) = false := beq_false_of_ne ht
      refine ⟨fun htt => absurd (htt.symm.trans htf) (by decide), fun _ => ?_⟩
      exact hJ () m ⟨rfl, fun h => ht h.1⟩
where
  lkExprLetNondepSpec_mono {e : BitVec 64} {m : Mem 64}
      {Q1 Q2 : Tup Val [i32] → Mem 64 → Prop} {X1 X2}
      (h : lkExprLetNondepSpec (e, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
      lkExprLetNondepSpec (e, ()) m Q2 X2 := by
    rcases h with ⟨hns, hdr, R, hbr⟩
    refine ⟨hns, hdr, R, ?_⟩
    by_cases h8 : hdr.tag = 8#8
    · rw [ite_eq_left h8] at hbr ⊢; rcases hbr with ⟨nd, hm, hQ⟩; exact ⟨nd, hm, himp _ _ hQ⟩
    · rw [ite_eq_right h8] at hbr ⊢; exact ⟨hbr.1, himp _ _ hbr.2⟩

@[expose] def lkExprUpdateMDataSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, orig, ne, ()) m Q X =>
    ∃ (md oe : BitVec 64) (F : Mem 64 → Prop),
      (cell64 (orig + 8#64) md ⋆ cell64 (orig + 16#64) oe ⋆ F) m ∧
      if ne = oe then
        lkDecNonFreeSpec (rt, ne, ()) m
          (fun _ m1 =>
            lkIncSpec (orig, ()) m1 (fun _ m2 => Q (orig, ()) m2) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)
      else
        lkIncSpec (md, ()) m
          (fun _ m1 => lkExprMkMDataSpec (rt, md, ne, ()) m1 Q X)
          (fun _ _ _ _ => False)

theorem lk_expr_update_mdata_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecNonFreeSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hMkMData : Γ.Has "lk_expr_mk_mdata" lkExprMkMDataSpec) :
    ∀ xs m Q X, lkExprUpdateMDataSpec xs m Q X →
      Func.wp Γ lk_expr_update_mdata.body xs m Q X := by
  dsimp [lk_expr_update_mdata]; rintro ⟨rt, orig, ne, ⟨⟩⟩ m Q X ⟨md, oe, F, hm, hbr⟩
  unfold Func.wp lk_expr_update_mdata_body
  have hc0 : (cell64 (orig + 8#64) md ⋆ (cell64 (orig + 16#64) oe ⋆ F)) m := by
    framecalc using hm
  have hc1 : (cell64 (orig + 16#64) oe ⋆ (cell64 (orig + 8#64) md ⋆ F)) m := by
    framecalc using hm
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
  refine ⟨oe, cell64 (orig + 8#64) md ⋆ F, by rw [bv64_add_off1]; exact hc1, ?_⟩
  by_cases he : ne = oe
  · rw [ite_eq_left he] at hbr
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecNonFreeSpec_mono hbr (fun _ m1 h1 => ?_)
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono h1 (fun _ m2 h2 => ?_)
        sym => fsteps
  · rw [ite_eq_right he] at hbr
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨md, cell64 (orig + 16#64) oe ⋆ F, by rw [bv64_add_off0]; exact hc0, ?_⟩
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono hbr (fun _ m1 h1 => ?_)
        apply wp_call_of_spec; apply hMkMData; dsimp only [vals, Arg.val]; exact h1

@[expose] def lkExprUpdateProjSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, orig, ne, ()) m Q X =>
    ∃ (sn ix oe : BitVec 64) (F : Mem 64 → Prop),
      (cell64 (orig + 8#64) sn ⋆ cell64 (orig + 16#64) ix ⋆ cell64 (orig + 24#64) oe ⋆ F) m ∧
      if ne = oe then
        lkDecNonFreeSpec (rt, ne, ()) m
          (fun _ m1 =>
            lkIncSpec (orig, ()) m1 (fun _ m2 => Q (orig, ()) m2) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)
      else
        lkIncSpec (sn, ()) m
          (fun _ m1 =>
            lkIncSpec (ix, ()) m1
              (fun _ m2 => lkExprMkProjSpec (rt, sn, ix, ne, ()) m2 Q X)
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)

theorem lk_expr_update_proj_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecNonFreeSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hMkProj : Γ.Has "lk_expr_mk_proj" lkExprMkProjSpec) :
    ∀ xs m Q X, lkExprUpdateProjSpec xs m Q X →
      Func.wp Γ lk_expr_update_proj.body xs m Q X := by
  dsimp [lk_expr_update_proj]; rintro ⟨rt, orig, ne, ⟨⟩⟩ m Q X ⟨sn, ix, oe, F, hm, hbr⟩
  unfold Func.wp lk_expr_update_proj_body
  have hc0 : (cell64 (orig + 8#64) sn ⋆
      (cell64 (orig + 16#64) ix ⋆ cell64 (orig + 24#64) oe ⋆ F)) m := by framecalc using hm
  have hc1 : (cell64 (orig + 16#64) ix ⋆
      (cell64 (orig + 8#64) sn ⋆ cell64 (orig + 24#64) oe ⋆ F)) m := by framecalc using hm
  have hc2 : (cell64 (orig + 24#64) oe ⋆
      (cell64 (orig + 8#64) sn ⋆ cell64 (orig + 16#64) ix ⋆ F)) m := by framecalc using hm
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
  refine ⟨oe, cell64 (orig + 8#64) sn ⋆ cell64 (orig + 16#64) ix ⋆ F,
    by rw [bv64_add_off2]; exact hc2, ?_⟩
  by_cases he : ne = oe
  · rw [ite_eq_left he] at hbr
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecNonFreeSpec_mono hbr (fun _ m1 h1 => ?_)
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono h1 (fun _ m2 h2 => ?_)
        sym => fsteps
  · rw [ite_eq_right he] at hbr
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨sn, cell64 (orig + 16#64) ix ⋆ cell64 (orig + 24#64) oe ⋆ F,
          by rw [bv64_add_off0]; exact hc0, ?_⟩
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨ix, cell64 (orig + 8#64) sn ⋆ cell64 (orig + 24#64) oe ⋆ F,
          by rw [bv64_add_off1]; exact hc1, ?_⟩
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono hbr (fun _ m1 h1 => ?_)
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono h1 (fun _ m2 h2 => ?_)
        apply wp_call_of_spec; apply hMkProj; dsimp only [vals, Arg.val]; exact h2

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
