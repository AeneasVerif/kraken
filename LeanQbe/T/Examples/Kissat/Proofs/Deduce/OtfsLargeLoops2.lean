/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.OtfsLargeLoops1
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Watch & Header Loops for `kissat_large_on_the_fly_strengthen`
(`Proofs.Deduce.OtfsLargeLoops2`)
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce
open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Deduce LeanQbe.T.Examples.Kissat.Src.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Pure `Nat`/`BitVec`, Separation & `FC.Head` Micro-Kit -/

private theorem ol_lt_add {a k b c : Nat} (hk : k < 3) (h : a + 3 + b ≤ c) : a + k < c :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk a) (Nat.le_add_right _ _)) h
private theorem ol_add3_k_lt {a k s n : Nat} (hk : k < s) (h : a + 3 + s ≤ n) : a + 3 + k < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h
private theorem ol_add_ne {a b c : Nat} (h : b ≠ c) : a + b ≠ a + c :=
  fun e => h (Nat.add_left_cancel e)
private theorem ol_ne_add_pos {a k : Nat} (hk : 0 < k) : a + k ≠ a :=
  Nat.ne_of_gt (Nat.lt_add_of_pos_right hk)
private theorem ol_out_ne {c s k q : Nat} (hk : k < 3 + s) (hq : q < c ∨ c + 3 + s ≤ q) :
    c + k ≠ q := hq.elim (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_right c k)))
  (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk c) (Nat.add_assoc c 3 s ▸ h)))
private theorem ol_sub2_add1 {n : Nat} (h : 2 ≤ n) : n - 2 + 1 = n - 1 :=
  Nat.sub_sub n 1 1 ▸ Nat.sub_add_cancel (Nat.le_sub_of_add_le h)
private theorem ol_sub_sub_lt {a b k : Nat} (hk : 0 < k) (h : a + k ≤ b) : b - k - a < b - a :=
  Nat.sub_lt_sub_right (Nat.le_sub_of_add_le h)
    (Nat.sub_lt (Nat.lt_of_lt_of_le hk (Nat.le_trans (Nat.le_add_left k a) h)) hk)
private theorem ol_sub_sub_add {a b k : Nat} (h1 : k ≤ b) (h2 : b ≤ a) :
    a - (b - k) = a - b + k :=
  Nat.add_right_cancel (m := b - k) (by rw [Nat.sub_add_cancel (Nat.le_trans (Nat.sub_le b k) h2),
    Nat.add_right_comm, Nat.add_assoc, Nat.sub_add_cancel h1, Nat.sub_add_cancel h2])
private theorem ol_ofNat_sub {n k : Nat} (h : k ≤ n) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n - k) := by
  rw [← BitVec.add_sub_cancel (BitVec.ofNat 64 (n - k)) (BitVec.ofNat 64 k),
    ← BitVec.ofNat_add, Nat.sub_add_cancel h]
private theorem ol_addr_ofNat (b : BitVec 64) (i : Nat) :
    b + BitVec.ofNat 64 i * 4#64 = b + BitVec.ofNat 64 (i32.bytes * i) := by
  congr 1; change BitVec.ofNat 64 i * 4#64 = BitVec.ofNat 64 (4 * i)
  rw [BitVec.ofNat_mul, BitVec.mul_comm]
private theorem ol_addr_u32 (b : BitVec 64) (x : BitVec 32) :
    b + x.setWidth 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * x.toNat) := by
  rw [otfs_zext64_ofNat rfl, ol_addr_ofNat]
private theorem ol_addr_u32_add (b : BitVec 64) (x : BitVec 32) (k : Nat) :
    b + (x.setWidth 64 + BitVec.ofNat 64 k) * 4#64 =
      b + BitVec.ofNat 64 (i32.bytes * (x.toNat + k)) := by
  rw [otfs_zext64_ofNat rfl, ← BitVec.ofNat_add, ol_addr_ofNat]
private theorem ol_addr_cr3 (b : BitVec 64) (c j : BitVec 32) :
    b + (c.setWidth 64 + 3#64 + j.setWidth 64) * 4#64 =
      b + BitVec.ofNat 64 (i32.bytes * (c.toNat + 3 + j.toNat)) := by
  rw [otfs_zext64_ofNat (w := c) rfl, otfs_zext64_ofNat (w := j) rfl,
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    ol_addr_ofNat]
private theorem ol_addr_cr3_old1 (b : BitVec 64) (c : BitVec 32) {s : Nat} (hs : s < 2 ^ 32)
    (h1 : 1 ≤ s) : b + (c.setWidth 64 + 3#64 + (BitVec.ofNat 32 s).setWidth 64 - 1#64) * 4#64 =
      b + BitVec.ofNat 64 (i32.bytes * (c.toNat + 3 + s - 1)) := by
  rw [otfs_zext64_ofNat (w := c) rfl, otfs_zext64_ofNat (bv32_ofNat_toNat hs),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    ol_ofNat_sub (Nat.le_trans h1 (Nat.le_add_left _ _)), ol_addr_ofNat]
private theorem ol_shl1_eq (l : BitVec 32) :
    l.setWidth 64 <<< (1 : Nat) = BitVec.ofNat 64 (2 * l.toNat) := BitVec.eq_of_toNat_eq (by
  have hlt : 2 * l.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left l.isLt (by decide : 0 < 2)) (by decide)
  rw [show l.setWidth 64 <<< (1 : Nat) = l.setWidth 64 <<< (1 : BitVec 64) from rfl,
    otfs_bv64_zext_shl1 hlt, bv64_ofNat_toNat hlt])
private theorem ol_sr {A B C : Mem 64 → Prop} {m} (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m :=
  congrFun (sep_assoc (p := A) (q := B) (r := C)) m ▸ h
private theorem ol_sl {A B C : Mem 64 → Prop} {m} (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m :=
  (congrFun (sep_assoc (p := A) (q := B) (r := C)) m).symm ▸ h
private theorem ol_sw {A B : Mem 64 → Prop} {m} (h : (A ⋆ B) m) : (B ⋆ A) m :=
  congrFun (sep_comm A B) m ▸ h
private theorem ol_f2 {A B C : Mem 64 → Prop} {m} (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m :=
  ol_sr (sep_mono (fun _ => ol_sw) h)
private theorem ol_u2 {A B C : Mem 64 → Prop} {m} (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m :=
  sep_mono (fun _ => ol_sw) (ol_sl h)
private theorem ol_s5_2 {H A F G R : Mem 64 → Prop} {m} (h : (H ⋆ A ⋆ F ⋆ G ⋆ R) m) :
    (A ⋆ (H ⋆ F ⋆ G ⋆ R)) m :=
  ol_sr (sep_mono (fun _ => ol_sr) (sep_mono (fun _ => sep_mono (fun _ => ol_f2)) h))
private theorem ol_s5_2' {H A F G R : Mem 64 → Prop} {m} (h : (A ⋆ (H ⋆ F ⋆ G ⋆ R)) m) :
    (H ⋆ A ⋆ F ⋆ G ⋆ R) m :=
  sep_mono (fun _ => sep_mono (fun _ => ol_u2)) (sep_mono (fun _ => ol_sl) (ol_sl h))

section HeadComb
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
private theorem ol_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (eFld hp (BitVec.ofNat 64 off) k) m := head_wp_add rfl rfl (by
  have hsp := bytes_slice hp h.toBytes off 8 ((FullHdr.toBytes_length h).symm ▸ hoff)
    ((FullHdr.toBytes_length h).symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)
private theorem ol_inc_hdr64 {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {k : Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 (v0 + 1#64).toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (eFld hp (BitVec.ofNat 64 off) fun ld =>
      e64 (OpCode.add i64) (Arg.var ld) (Arg.imm 1) fun p1 =>
      e64 (OpCode.add i64) (Arg.var hp) (Arg.imm (BitVec.ofNat 64 off)) fun pc =>
      Expr.store (t := i64) (Arg.var p1) (Arg.var pc) k) m := by
  refine ol_ld_hdr hoff hslice hm <| head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 (v0 + 1#64).toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'
private theorem ol_st_ar_u32_add {base : BitVec 64} {xs : List (BitVec 32)} {idx : BitVec 32}
    {off : Nat} {v : Arg Val i32} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hlt : idx.toNat + off < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set (idx.toNat + off) v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (eZext (Arg.var idx) fun p0 => e64 (OpCode.add i64) (Arg.var p0)
      (Arg.imm (BitVec.ofNat 64 off)) fun p1 => eArr4 base p1 fun p2 =>
      Expr.store (t := i32) v (Arg.var p2) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| wp_store_array (t := i32) (by decide) (ol_addr_u32_add base idx off) hlt
      hm hk
private theorem ol_ld_ar_cr3 {base : BitVec 64} {xs : List (BitVec 32)} {cref j : BitVec 32}
    {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hlt : cref.toNat + 3 + j.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[cref.toNat + 3 + j.toNat]'hlt)) m) :
    wp Γ Q X (eIdxBase base (cref.setWidth 64 + 3#64) j fun p => Expr.load i32 (Arg.var p) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide) (ol_addr_cr3 base cref j) hlt hm hk
private theorem ol_ld_ar_cr3_1 {base : BitVec 64} {xs : List (BitVec 32)} {cref : BitVec 32}
    {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs} (hlt : cref.toNat + 4 < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[cref.toNat + 4]'hlt)) m) :
    wp Γ Q X (e64 (OpCode.add i64) (Arg.var (cref.setWidth 64 + 3#64)) (Arg.imm 1) fun p0 =>
      eArr4 base p0 fun p2 => Expr.load i32 (Arg.var p2) k) m :=
  head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ol_addr_cr3 base cref 1#32) hlt hm hk
private theorem ol_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat < b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m := head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
  (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))
private theorem ol_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m := head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
  (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem ol_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m := head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
  (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
end HeadComb

/-! ## 4. Header, Glue Tightening, Flags Marking & Shrink Sentinel -/

@[expose] public noncomputable def otfsFlagsLoopAst {V : Ty → Type} {L : List Ty → Type} {rs
    : List Ty}
    (hdr pArena cr3 : V i64) (nsz hdr0 : V i32) (J_out : L [i32]) : Expr V L rs :=
  Expr.group (sig := [[i32]]) (fun Js_1 => Blocks.cons (fun p =>
    eCmp32 .ult (Arg.var p.fst) (Arg.var nsz) fun p_48 => Expr.jnz (Arg.var p_48)
      (eIdxBase pArena cr3 p.fst fun p_52 => Expr.load i32 (Arg.var p_52) fun ld_a =>
       Expr.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
         (Arg.var hdr, Arg.var ld_a, ()) fun _ =>
       e32 (OpCode.add i32) (Arg.var p.fst) (Arg.imm 1) fun p_n =>
       Expr.jump Js_1.fst (Arg.var p_n, ()))
      (Expr.jump J_out (Arg.var hdr0, ()))) Blocks.nil)
  fun Js_1 => Expr.jump Js_1.fst (Arg.imm 1, ())
@[expose] public noncomputable def otfsFlagsAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (hdr pArena cr3 : V i64) (uip nsz hdr0 : V i32) (J_out : L [i32]) : Expr V L rs :=
  eFld hdr 800 fun ld_6 => eLitArr ld_6 uip fun p_47 => eLitArr ld_6 uip fun p3 =>
  Expr.load i32 (Arg.var p3) fun ld_7 => e32 (OpCode.or i32) (Arg.var ld_7) (Arg.imm 16) fun p_or =>
  Expr.store (Arg.var p_or) (Arg.var p_47) (otfsFlagsLoopAst hdr pArena cr3 nsz hdr0 J_out)
@[expose] public noncomputable def otfsHdrShrinkAst {V : Ty → Type} {L : List Ty → Type} {rs
    : List Ty}
    (hdr pArena cr3 : V i64) (cref old_sz nsz uip : V i32) (cont : Expr V L rs) : Expr V L rs :=
  eZext (Arg.var cref) fun p_30 => eArr4 pArena p_30 fun p_32 => Expr.load i32 (Arg.var p_32)
    fun ld_5 => eZext (Arg.var cref) fun p_33 => e64 (OpCode.add i64) (Arg.var p_33) (Arg.imm 2)
    fun p_34 => eArr4 pArena p_34 fun p_36 => Expr.store (Arg.var nsz) (Arg.var p_36)
    (eZext (Arg.var cref) fun p_37 => e64 (OpCode.add i64) (Arg.var p_37) (Arg.imm 1) fun p_38 =>
     eArr4 pArena p_38 fun p_40 => Expr.store (t := i32) (Arg.imm 2) (Arg.var p_40)
       (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p_41 =>
         Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cont) Blocks.nil)
         fun Js_s => e32 (OpCode.and i32) (Arg.var p_41.fst) (Arg.imm 8388608) fun p_42 =>
           eCmp32 .eq (Arg.var p_42) (Arg.imm 0) fun p_43 => Expr.jnz (Arg.var p_43)
             (eZext (Arg.var cref) fun pa0 => eArr4 pArena pa0 fun pa2 =>
              e32 (OpCode.or i32) (Arg.var p_41.fst) (Arg.imm 8388608) fun p_44 =>
              Expr.store (Arg.var p_44) (Arg.var pa2) (eZext (Arg.var old_sz) fun pb0 =>
                e64 (OpCode.add i64) (Arg.var cr3) (Arg.var pb0) fun pb1 =>
                e64 (OpCode.sub i64) (Arg.var pb1) (Arg.imm 1) fun pb2 => eArr4 pArena pb2
                  fun pb4 => Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var pb4)
                    (Expr.jump Js_s.fst ()))) (Expr.jump Js_s.fst ())) Blocks.nil)
        fun Js => e32 (OpCode.and i32) (Arg.var ld_5) (Arg.imm 4194304) fun p_41 =>
          eCmp32 .ne (Arg.var p_41) (Arg.imm 0) fun p_42 => Expr.jnz (Arg.var p_42)
            (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p =>
               Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
             fun Js_g => e32 (OpCode.and i32) (Arg.var ld_5) (Arg.imm 524287) fun p_43 =>
               eCmp32 .uge (Arg.var p_43) (Arg.var nsz) fun p_44 => Expr.jnz (Arg.var p_44)
                 (Expr.let_ { sig := [i32], code := OpCode.not i32, args := (Arg.imm 524287, ()) }
                    fun p_45 => e32 (OpCode.and i32) (Arg.var ld_5) (Arg.var p_45.fst) fun p_46 =>
                  e32 (OpCode.sub i32) (Arg.var nsz) (Arg.imm 1) fun p_47 =>
                  e32 (OpCode.or i32) (Arg.var p_46) (Arg.var p_47) fun p_48 =>
                  eZext (Arg.var cref) fun pc0 => eArr4 pArena pc0 fun pc2 =>
                  Expr.store (Arg.var p_48) (Arg.var pc2) (Expr.jump Js_g.fst (Arg.var p_48, ())))
                 (Expr.jump Js_g.fst (Arg.var ld_5, ())))
            (otfsFlagsAst hdr pArena cr3 uip nsz ld_5 Js.fst)))
private def OtfsHdrTail (hp : BitVec 64) (h2_real : FullHdr) (fl gu : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h2_real.At hp) ⋆ array (t := i32) h2_real.flags fl ⋆ array (t := i32) h2_real.glue_used gu ⋆ R
private def OtfsGluePost (h2 : FullHdr) (cref hdr0 : BitVec 32) (ar_a : List (BitVec 32))
    (R : Mem 64 → Prop) (hdr_g : BitVec 32) (ar_g : List (BitVec 32)) (m_g : Mem 64) : Prop :=
  ar_g.length = h2.arena_cap.toNat ∧ (hdr_g &&& phGarb) = (hdr0 &&& phGarb) ∧
  (hdr_g &&& phShrk) = (hdr0 &&& phShrk) ∧ ar_g[cref.toNat]? = some hdr_g ∧
  (∀ q, q ≠ cref.toNat → ar_g[q]? = ar_a[q]?) ∧ (array (t := i32) h2.arena ar_g ⋆ R) m_g
public theorem otfs_hdr_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut idx_u nsz old_sz : Nat}
    {hp pArena : BitVec 64} {h h2 h2_real : FullHdr} {vs vs2 : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} {cref l0 uip : BitVec 32} {ar_cur : List (BitVec 32)} {origMap : List Nat}
    (hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    (ctx : OtfsTailCtx F0 F_cur cut idx_u old_sz h h2 vs vs2 cref l0 uip)
    (hoom2_eq : h2 = h2_real.set_oom 1#64)
    (hnsz3 : 3 ≤ nsz) (hnsz_lt : nsz < old_sz)
    (hinv : OtfsShrinkInv h vs vs2.arena cref l0 uip old_sz 0 old_sz nsz ar_cur origMap)
    (hm : (Eq (h2_real.At hp) ⋆ array (t := i32) h2_real.arena ar_cur ⋆
      array (t := i32) h2_real.flags vs2.flags ⋆
      array (t := i32) h2_real.glue_used vs2.glue_used ⋆ R) m)
    (har_p : pArena = h2_real.arena) (cont : Expr Val Cont [.bool])
    (hcont : ∀ (fl3 ar3 gu3 : List (BitVec 32)) (m3 : Mem 64),
      let vs3 := { vs2 with flags := fl3, arena := ar3, glue_used := gu3 }
      OtfsLargeOk h2 vs3 → DeduceCutCoreInvW F0 F_cur idx_u h2 vs3 →
      arenaClauseRefs h2 ar3 = arenaClauseRefs h2 vs2.arena → gu3[23]? = vs2.glue_used[23]? →
      cref.toNat ∈ arenaClauseRefs h2 ar3 →
      arenaClauseSize ar3 cref.toNat = nsz → arenaClauseGarb ar3 cref.toNat = false →
      ar3[cref.toNat + 3]? = some l0 →
      (∀ l ∈ arenaClauseLits ar3 cref.toNat,
        l ≠ uip.toNat ∧ l ∈ arenaClauseLits vs.arena cref.toNat) →
      (ar3[cref.toNat + 4]?.getD 0#32).toNat < 2 * h2.cur_vars.toNat →
      (∀ q, q < cref.toNat ∨ cref.toNat + 3 + old_sz ≤ q → ar3[q]? = vs2.arena[q]?) →
      (∀ k < nsz, ar3[cref.toNat + 3 + k]? = vs.arena[cref.toNat + 3 + origMap[k]?.getD 0]?) →
      (Eq (h2_real.At hp) ⋆ array (t := i32) h2_real.arena ar3 ⋆
        array (t := i32) h2_real.flags fl3 ⋆
        array (t := i32) h2_real.glue_used gu3 ⋆ R) m3 →
      wp Γ Q X cont m3) :
    wp Γ Q X (otfsHdrShrinkAst hp pArena (cref.setWidth 64 + 3#64) cref
      (BitVec.ofNat 32 old_sz) (BitVec.ofNat 32 nsz) uip cont) m := by
  have h2r_ac : h2_real.arena_cap = h2.arena_cap := by rw [hoom2_eq]; rfl
  have h2r_mv : h2_real.max_vars = h2.max_vars := by rw [hoom2_eq]; rfl
  have h2r_cv : h2_real.cur_vars = h2.cur_vars := by rw [hoom2_eq]; rfl
  subst har_p; have hmv2 := otfs_hmv ctx.hpr2; have hac2 := otfs_hac ctx.hpr2
  have h2ac : h2_real.arena_cap.toNat = h.arena_cap.toNat := h2r_ac ▸ congrArg BitVec.toNat hac2
  have h2mv : h2_real.max_vars.toNat = h.max_vars.toNat := h2r_mv ▸ congrArg BitVec.toNat hmv2
  have hcv2 := otfs_hcv ctx.hpr2; have hac := ctx.hok.arena_cap_lt; have hmv := ctx.hok.max_vars_lt
  unfold dimacsBound at hac hmv; have h3o := ctx.h3o; have h4_old := ctx.h4_old
  have h1_old : 1 ≤ old_sz := Nat.le_trans (by decide : 1 ≤ 4) h4_old
  have hold_lt32 : old_sz < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) h3o) (Nat.lt_trans hac (by decide))
  have hnsz_lt32 : nsz < 2 ^ 32 := Nat.lt_trans hnsz_lt hold_lt32
  have hns_32 : (BitVec.ofNat 32 nsz).toNat = nsz := bv32_ofNat_toNat hnsz_lt32
  have huip_idx : uip.toNat / 2 < vs2.flags.length := by
    rw [ctx.hok2.flags_len, congrArg BitVec.toNat hmv2]
    exact Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul ctx.huip_bd) ctx.hok.cur_vars_le
  have hcr0_lt : cref.toNat < ar_cur.length := hinv.ar_len.symm ▸ ol_lt_add (by decide : 0 < 3) h3o
  have hcr2_lt : cref.toNat + 2 < ar_cur.length := hinv.ar_len.symm ▸ ol_lt_add (by decide) h3o
  have hcr1_lt : cref.toNat + 1 < (ar_cur.set (cref.toNat + 2) (BitVec.ofNat 32 nsz)).length := by
    rw [List.length_set, hinv.ar_len]; exact ol_lt_add (by decide : 1 < 3) h3o
  have hcr0_ar2 : cref.toNat < vs2.arena.length :=
    (ctx.hok2.arena_len_arr.trans (congrArg BitVec.toNat hac2)).symm ▸
      ol_lt_add (by decide : 0 < 3) h3o
  have hhdr_eq0 : ar_cur[cref.toNat]'hcr0_lt = arenaHdr vs2.arena cref.toNat := by
    unfold arenaHdr; rw [← Option.some_inj, ← List.getElem?_eq_getElem hcr0_lt,
      hinv.hout _ (Or.inl (Nat.lt_add_of_pos_right (by decide : 0 < 4))),
      List.getElem?_eq_getElem hcr0_ar2, Option.getD_some]
  let hdr0 := arenaHdr vs2.arena cref.toNat
  let ar_a := (ar_cur.set (cref.toNat + 2) (BitVec.ofNat 32 nsz)).set (cref.toNat + 1) 2#32
  have har_a_len : ar_a.length = h.arena_cap.toNat :=
    List.length_set.trans (List.length_set.trans hinv.ar_len)
  have har_a_ge3 : ∀ k, ar_a[cref.toNat + 3 + k]? = ar_cur[cref.toNat + 3 + k]? := fun k => by
    dsimp only [ar_a]
    rw [List.getElem?_set_ne (Nat.add_assoc .. ▸ ol_add_ne (Nat.ne_of_lt
          (Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_add_right 3 k)))),
      List.getElem?_set_ne (Nat.add_assoc .. ▸ ol_add_ne (Nat.ne_of_lt
          (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_right 3 k))))]
  have hmap_a : ∀ k < nsz,
      ar_a[cref.toNat + 3 + k]? = vs.arena[cref.toNat + 3 + origMap[k]?.getD 0]? :=
    fun k hk => (har_a_ge3 k).trans (hinv.hmap_eq k hk)
  have hlits_a : ∀ k < nsz,
      (ar_a[cref.toNat + 3 + k]?.getD 0#32).toNat < 2 * h2_real.cur_vars.toNat := by
    intro k hk; rw [hmap_a k hk, h2r_cv, hcv2]
    have hkl : k < origMap.length := hinv.hlen_map.symm ▸ hk
    rw [List.getElem?_eq_getElem hkl, Option.getD_some]
    exact ctx.hlits _ (hinv.hlt_map _ (List.getElem_mem hkl))
  have har_a_hdr : ar_a[cref.toNat]? = some hdr0 := by
    dsimp only [ar_a, hdr0]; unfold arenaHdr
    rw [List.getElem?_set_ne (ol_ne_add_pos (by decide : 0 < 1)),
      List.getElem?_set_ne (ol_ne_add_pos (by decide : 0 < 2)),
      hinv.hout _ (Or.inl (Nat.lt_add_of_pos_right (by decide : 0 < 4))),
      List.getElem?_eq_getElem hcr0_ar2, Option.getD_some]
  have har_a_srch : ar_a[cref.toNat + 1]? = some 2#32 := List.getElem?_set_self hcr1_lt
  have har_a_sz : ar_a[cref.toNat + 2]? = some (BitVec.ofNat 32 nsz) :=
    (List.getElem?_set_ne (ol_add_ne (by decide : 1 ≠ 2))).trans (List.getElem?_set_self hcr2_lt)
  have har_a_pad : ∀ j, nsz ≤ j → j < old_sz - 1 →
      ar_a[cref.toNat + 3 + j]? = vs2.arena[cref.toNat + 3 + j]? :=
    fun j hj _ => (har_a_ge3 j).trans (hinv.hout _ (Or.inr (Nat.add_le_add_left hj _)))
  have hout_ar_a : ∀ q, q < cref.toNat ∨ cref.toNat + 3 + old_sz ≤ q → ar_a[q]? = vs2.arena[q]? :=
    fun q hq => by
      dsimp only [ar_a]
      rw [List.getElem?_set_ne (ol_out_ne (Nat.lt_of_lt_of_le (by decide : 1 < 3)
          (Nat.le_add_right _ _)) hq), List.getElem?_set_ne (ol_out_ne (Nat.lt_of_lt_of_le
          (by decide : 2 < 3) (Nat.le_add_right _ _)) hq)]
      exact hinv.hout q (hq.elim
        (fun h => Or.inl (Nat.lt_trans h (Nat.lt_add_of_pos_right (by decide : 0 < 4))))
        (fun h => Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hnsz_lt) _) h)))
  have hlast_old : ar_a[cref.toNat + 3 + old_sz - 1]? = vs2.arena[cref.toNat + 3 + old_sz - 1]? :=
    Nat.add_sub_assoc h1_old _ ▸
      (har_a_ge3 _).trans (hinv.hout _ (Or.inr (Nat.add_le_add_left (Nat.le_sub_one_of_lt hnsz_lt)
        _)))
  let JSt := BitVec 32 × List (BitVec 32) × List (BitVec 32) × List (BitVec 32)
  unfold otfsHdrShrinkAst
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ol_addr_u32 _ _) hcr0_lt (ol_s5_2 hm) <| hhdr_eq0 ▸
    ol_st_ar_u32_add (off := 2) hcr2_lt (ol_s5_2 hm) fun _ hm1 =>
    ol_st_ar_u32_add (off := 1) hcr1_lt hm1 fun m2 hm2 => ?_
  refine wp_join_state (ts := [i32]) (fun p : JSt => (p.1, ()))
    (fun p m_g => p.2.1.length = h2_real.max_vars.toNat ∧ p.2.2.2.length = 64 ∧
      p.2.2.2[23]? = vs2.glue_used[23]? ∧
      OtfsGluePost h2_real cref hdr0 ar_a (OtfsHdrTail hp h2_real p.2.1 p.2.2.2 R) p.1 p.2.2.1 m_g)
    ?_ ?_
  · intro _ p m_g hJ; dsimp only [Blocks.get_here]
    let hdr_g := p.1; let fl_g := p.2.1; let ar_g := p.2.2.1; let gu_g := p.2.2.2
    have hfl_l := hJ.1; have hgu_l := hJ.2.1; have hgu_23 := hJ.2.2.1; have hgp := hJ.2.2.2
    have har_g_l := hgp.1; have hgb_eq := hgp.2.1; have hsh_eq := hgp.2.2.1
    have har0_eq := hgp.2.2.2.1; have har_oth := hgp.2.2.2.2.1; have hm_g := hgp.2.2.2.2.2
    have hlast_eq : cref.toNat + 3 + old_sz - 1 = cref.toNat + 3 + (old_sz - 1) :=
      Nat.add_sub_assoc h1_old _
    have hlast_lt : cref.toNat + 3 + old_sz - 1 < cref.toNat + 3 + old_sz :=
      Nat.sub_lt (Nat.le_trans h1_old (Nat.le_add_left _ _)) (by decide)
    have hlast_gt3 : cref.toNat + 3 < cref.toNat + 3 + old_sz - 1 := hlast_eq ▸
      Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 4) h4_old))
    have hout_ne0 : ∀ q, q < cref.toNat ∨ cref.toNat + 3 + old_sz ≤ q → q ≠ cref.toNat :=
      fun q hq => (ol_out_ne (k := 0) (Nat.add_pos_left (by decide) _) hq).symm
    have hout_g : ∀ q, q < cref.toNat ∨ cref.toNat + 3 + old_sz ≤ q → ar_g[q]? = vs2.arena[q]? :=
      fun q hq => (har_oth q (hout_ne0 q hq)).trans (hout_ar_a q hq)
    have hsh_iff : (hdr_g &&& phShrk) = 0#32 ↔ (hdr0 &&& phShrk) = 0#32 := by rw [hsh_eq]
    have hne_c1 : cref.toNat + 1 ≠ cref.toNat := ol_ne_add_pos (by decide)
    have hne_c2 : cref.toNat + 2 ≠ cref.toNat := ol_ne_add_pos (by decide)
    have hne_c3 : ∀ k, cref.toNat + 3 + k ≠ cref.toNat := fun k =>
      Nat.add_assoc .. ▸ ol_ne_add_pos (Nat.add_pos_left (by decide) k)
    have hne_l0 : cref.toNat + 3 + old_sz - 1 ≠ cref.toNat :=
      Nat.ne_of_gt (Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hlast_gt3)
    refine wp_join_state0 (fun ar3 m3 => ar3.length = h2_real.arena_cap.toNat ∧
      OtfsShrkArrPost vs2 vs cref hdr0 old_sz nsz origMap ar3 ∧
      (array (t := i32) h2_real.arena ar3 ⋆ OtfsHdrTail hp h2_real fl_g gu_g R) m3) ?_ ?_
    · intro _ ar3 m3 hS; dsimp only [Blocks.get_here]
      have ⟨_, hsh⟩ := hS.2.1
      have P := otfs_hdr_post ctx hnsz3 hnsz_lt hinv (h2r_mv ▸ hfl_l) (h2ac ▸ hS.1) hsh.1 hsh.2.1
        hsh.2.2.1 hsh.2.2.2.1 hsh.2.2.2.2.1 hsh.2.2.2.2.2.1 hsh.2.2.2.2.2.2.1 hsh.2.2.2.2.2.2.2.1
        hsh.2.2.2.2.2.2.2.2.1 hsh.2.2.2.2.2.2.2.2.2
      have hok3 : OtfsLargeOk h2 { vs2 with flags := fl_g, arena := ar3, glue_used := gu_g } :=
        otfsLargeOk_with P.1 (otfsLargeHdrPres_refl h2) P.1.wlen_le P.1.arena_len_arr
          P.1.level_len P.1.flags_len P.1.watch_vec_len P.1.watch_stk_len P.1.wsort_len hgu_l
      exact hcont fl_g ar3 gu_g m3 hok3 (otfs_cutCore_with_gu gu_g P.2.1) P.2.2.1 hgu_23 P.2.2.2.1
        P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2.1 P.2.2.2.2.2.2.2.1 P.2.2.2.2.2.2.2.2
        hsh.2.2.2.2.2.2.2.2.1 hsh.2.2.2.2.2.2.2.2.2 (ol_s5_2' hS.2.2)
    · intro Js_s hJs_s
      refine head_wp_and rfl rfl <| ol_jnz_eq (fun hsh0 => ?_) (fun hsh0 => ?_)
      · have hsh0' : (hdr0 &&& phShrk) = 0#32 := hsh_iff.mp hsh0
        have hcr0_g : cref.toNat < ar_g.length :=
          har_g_l.symm ▸ h2ac.symm ▸ ol_lt_add (by decide : 0 < 3) h3o
        have hlast_g : cref.toNat + 3 + old_sz - 1 <
            (ar_g.set cref.toNat (hdr_g ||| 8388608#32)).length := by
          rw [List.length_set, har_g_l, h2ac]; exact Nat.lt_of_lt_of_le hlast_lt h3o
        refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          head_wp_or rfl rfl <|
          wp_store_array (t := i32) (by decide) (ol_addr_u32 h2_real.arena cref) hcr0_g hm_g
            fun _ hm1' =>
          head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_sub rfl rfl <|
          head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          wp_store_array (t := i32) (by decide) (ol_addr_cr3_old1 h2_real.arena cref hold_lt32
            h1_old) hlast_g hm1' fun m2' hm2' => head_wp_jump rfl rfl ?_
        let ar3 := (ar_g.set cref.toNat (hdr_g ||| phShrk)).set (cref.toNat + 3 + old_sz - 1)
          0xFFFFFFFF#32
        have hget3 : ∀ q, cref.toNat + 3 + old_sz - 1 ≠ q → q ≠ cref.toNat → ar3[q]? = ar_a[q]? :=
          fun q h1 h2 => by dsimp only [ar3]; rw [List.getElem?_set_ne h1,
            List.getElem?_set_ne h2.symm, har_oth q h2]
        have hne_lj : ∀ j, j < old_sz - 1 → cref.toNat + 3 + old_sz - 1 ≠ cref.toNat + 3 + j :=
          fun j hj => hlast_eq ▸ Nat.ne_of_gt (Nat.add_lt_add_left hj _)
        refine hJs_s ar3 m2' ⟨by dsimp only [ar3]; rw [List.length_set, List.length_set, har_g_l],
          ⟨hdr_g ||| phShrk, by rw [(bv32_or_shrk_bits hdr_g).1, hgb_eq],
            by rw [ite_eq_left hsh0', bv32_or_shrk_eq, bv32_or_shrk_eq],
            by dsimp only [ar3]; rw [List.getElem?_set_ne hne_l0, List.getElem?_set_self hcr0_g],
            (hget3 _ (Nat.ne_of_gt (Nat.lt_trans (Nat.add_lt_add_left (by decide : 1 < 3) _)
              hlast_gt3)) hne_c1).trans har_a_srch,
            (hget3 _ (Nat.ne_of_gt (Nat.lt_trans (Nat.add_lt_add_left (by decide : 2 < 3) _)
              hlast_gt3)) hne_c2).trans har_a_sz,
            fun j hj1 hj2 => (hget3 _ (hne_lj j hj2) (hne_c3 j)).trans (har_a_pad j hj1 hj2),
            fun _ => List.getElem?_set_self hlast_g, fun hk => absurd hsh0' hk,
            fun q hq => (hget3 q (by
              rw [hlast_eq, Nat.add_assoc]
              exact ol_out_ne (Nat.add_lt_add_left (Nat.sub_lt h1_old (by decide)) 3) hq)
              (hout_ne0 q hq)).trans (hout_ar_a q hq),
            fun k hk => (hget3 _ (hne_lj k (Nat.lt_of_lt_of_le hk (Nat.le_sub_one_of_lt hnsz_lt)))
              (hne_c3 k)).trans (hmap_a k hk)⟩, hm2'⟩
      · have hsh0' : (hdr0 &&& phShrk) ≠ 0#32 := fun hc => hsh0 (hsh_iff.mpr hc)
        exact head_wp_jump rfl rfl (hJs_s ar_g m_g ⟨har_g_l, ⟨hdr_g, hgb_eq,
          by rw [ite_eq_right hsh0', hsh_eq], har0_eq,
          (har_oth _ hne_c1).trans har_a_srch, (har_oth _ hne_c2).trans har_a_sz,
          fun j hj1 hj2 => (har_oth _ (hne_c3 j)).trans (har_a_pad j hj1 hj2),
          fun hs => absurd hs hsh0', fun _ => (har_oth _ hne_l0).trans hlast_old, hout_g,
          fun k hk => (har_oth _ (hne_c3 k)).trans (hmap_a k hk)⟩, hm_g⟩)
  · intro Js hJs; refine head_wp_and rfl rfl <| ol_jnz_ne (fun _ => ?_) (fun _ => ?_)
    · have hcr0_a : cref.toNat < ar_a.length := har_a_len.symm ▸ ol_lt_add (by decide : 0 < 3) h3o
      refine wp_join_state1 (t := i32) (fun p : BitVec 32 × List (BitVec 32) => p.1)
        (fun p m_g => OtfsGluePost h2_real cref hdr0 ar_a
          (OtfsHdrTail hp h2_real vs2.flags vs2.glue_used R) p.1 p.2 m_g) ?_ ?_
      · intro _ p m_g hg; dsimp only [Blocks.get_here]
        exact hJs (p.1, vs2.flags, p.2, vs2.glue_used) m_g
          ⟨h2r_mv ▸ ctx.hok2.flags_len, ctx.hok2.glue_used_len, rfl, hg⟩
      · intro J_g hJ_g; refine head_wp_and rfl rfl <| ol_jnz_uge (fun hgl_32 => ?_) (fun _ =>
          head_wp_jump rfl rfl (hJ_g (hdr0, ar_a) m2
            ⟨h2ac.symm ▸ har_a_len, rfl, rfl, har_a_hdr, fun _ _ => rfl, hm2⟩))
        have htb := otfs_glue_tighten_bits hdr0 nsz hnsz3 (hns_32 ▸ hgl_32)
        exact head_wp_not_bits rfl <| head_wp_and rfl rfl <| head_wp_sub rfl rfl <|
          head_wp_or rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
          head_wp_add rfl rfl <|
          wp_store_array (t := i32) (by decide) (ol_addr_u32 h2_real.arena cref) hcr0_a hm2
            fun m_s hm_s => head_wp_jump rfl rfl (hJ_g (_, _) m_s
              ⟨List.length_set.trans (h2ac.symm ▸ har_a_len), htb.1, htb.2,
                List.getElem?_set_self hcr0_a, fun q hq => List.getElem?_set_ne (Ne.symm hq),
                hm_s⟩)
    · unfold otfsFlagsAst otfsFlagsLoopAst
      have hm2_5 := ol_s5_2' hm2; have hm2_f := ol_f2 (ol_sr hm2_5)
      have ha_fl : h2_real.flags + (uip >>> (1 : Nat)).setWidth 64 * 4#64 =
          h2_real.flags + BitVec.ofNat 64 (i32.bytes * (uip.toNat / 2)) := by
        rw [ol_addr_u32, bv32_shr1_toNat]
      have hcv_le2r : h2_real.cur_vars.toNat ≤ h2_real.max_vars.toNat := by
        rw [h2r_cv, h2r_mv]; exact ctx.hok2.cur_vars_le
      have hcv_32 : h2_real.cur_vars.toNat < 2 ^ 32 :=
        Nat.lt_of_le_of_lt hcv_le2r (Nat.lt_trans (h2mv.symm ▸ hmv) (by decide))
      refine ol_ld_hdr (by decide) (FullHdr.slice_flags h2_real) (ol_sr (ol_sr (ol_sr hm2_5))) <|
        head_wp_lshr_imm (c := 1) rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
        head_wp_add rfl rfl <| head_wp_lshr_imm (c := 1) rfl rfl <| head_wp_zext rfl (by decide) <|
        head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        wp_load_array (t := i32) (by decide) ha_fl huip_idx hm2_f <| head_wp_or rfl rfl <|
        wp_store_array (t := i32) (by decide) ha_fl huip_idx hm2_f fun m_f hm_f => ?_
      refine wp_while_state1 (t := i32)
        (fun p : Nat × List (BitVec 32) × List (BitVec 32) => BitVec.ofNat 32 p.1)
        (fun p => nsz - p.1) (fun p m1 => 1 ≤ p.1 ∧ p.1 ≤ nsz ∧
          p.2.1.length = h2_real.max_vars.toNat ∧ p.2.2.length = 64 ∧
          p.2.2[23]? = vs2.glue_used[23]? ∧
          (Eq (h2_real.At hp) ⋆ array (t := i32) h2_real.arena ar_a ⋆
            array (t := i32) h2_real.flags p.2.1 ⋆
            array (t := i32) h2_real.glue_used p.2.2 ⋆ R) m1) ?_ ?_
      · intro J hJ; exact head_wp_jump rfl rfl (hJ (1, _, vs2.glue_used) m_f
          ⟨Nat.le_refl _, Nat.le_trans (by decide : 1 ≤ 3) hnsz3,
            List.length_set.trans (h2r_mv ▸ ctx.hok2.flags_len), ctx.hok2.glue_used_len, rfl,
            ol_sl (ol_u2 hm_f)⟩)
      · intro J p ml hI ih; dsimp only [Blocks.get_here]
        let k_nat := p.1; let fl := p.2.1; let gu := p.2.2
        have hfl_l := hI.2.2.1; have hgu_l := hI.2.2.2.1; have hgu_23 := hI.2.2.2.2.1
        have hm_l := hI.2.2.2.2.2
        have hk_32 : (BitVec.ofNat 32 k_nat).toNat = k_nat :=
          bv32_ofNat_toNat (Nat.lt_of_le_of_lt hI.2.1 hnsz_lt32)
        refine head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun ht => ?_) (fun _ =>
          head_wp_jump rfl rfl (hJs (hdr0, fl, ar_a, gu) ml ⟨hfl_l, hgu_l, hgu_23,
            h2ac.symm ▸ har_a_len, rfl, rfl, har_a_hdr, fun _ _ => rfl, ol_s5_2 hm_l⟩))
        have hk_lt : k_nat < nsz := by
          have ht' := of_decide_eq_true ht; dsimp only [Arg.val] at ht'; rwa [hk_32, hns_32] at ht'
        have har_k : cref.toNat + 3 + (BitVec.ofNat 32 k_nat).toNat < ar_a.length := by
          rw [hk_32, har_a_len]; exact ol_add3_k_lt (Nat.lt_trans hk_lt hnsz_lt) h3o
        refine ol_ld_ar_cr3 har_k (ol_s5_2 hm_l) ?_
        let lit := ar_a[cref.toNat + 3 + (BitVec.ofNat 32 k_nat).toNat]'har_k
        have hlit_lt : lit.toNat < 2 * h2_real.cur_vars.toNat := by
          have h1 := hlits_a k_nat hk_lt
          rw [← hk_32, List.getElem?_eq_getElem har_k, Option.getD_some] at h1; exact h1
        have hlit_not : ¬ h2_real.cur_vars.toNat ≤ lit.toNat / 2 :=
          Nat.not_le.mpr (Nat.div_lt_of_lt_mul hlit_lt)
        refine wp_call_of_spec _ _ (hMark _ _ _ _ ⟨h2_real, fl, gu,
          (R ⋆ array (t := i32) h2_real.arena ar_a), hcv_32, hfl_l.symm ▸ hcv_le2r,
          hgu_l, ol_sr (ol_sw (ol_s5_2 hm_l)), ?_⟩)
        refine (ite_eq_right hlit_not).mpr fun m_n hm_n => ?_
        let fv := fl[lit.toNat / 2]?.getD 0#32
        let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
        let gu' := if (fv &&& fbit) = 0#32 then
          extSet64List gu 24 (extGet64Val gu 24 + 1#64) else gu
        have hgu_b : gu'.length = 64 ∧ gu'[23]? = vs2.glue_used[23]? := by
          dsimp only [gu']; by_cases hfb : (fv &&& fbit) = 0#32
          · rw [ite_eq_left hfb]; unfold extSet64List; exact ⟨by rw [List.length_set,
              List.length_set, hgu_l], by rw [List.getElem?_set_ne (by decide),
              List.getElem?_set_ne (by decide), hgu_23]⟩
          · rw [ite_eq_right hfb]; exact ⟨hgu_l, hgu_23⟩
        exact head_wp_add rfl rfl <|
          head_wp_jump rfl (congrArg (·, ()) (otfs_bv32_ofNat_add1 k_nat))
            (ih (k_nat + 1, _, gu') m_n (Nat.sub_succ_lt_self nsz k_nat hk_lt)
              ⟨Nat.le_succ_of_le hI.1, hk_lt, List.length_set.trans hfl_l, hgu_b.1, hgu_b.2,
                ol_s5_2' (ol_sw (ol_sl hm_n))⟩)

/-! ## 5. Swap `best_pos`, Watch-Stack Loop 4 & `otfs_cnt++` -/

@[expose] public noncomputable def otfsSwapBpAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (pArena cr3 : V i64) (best_pos : V i32) (cont : Expr V L rs) : Expr V L rs :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cont) Blocks.nil) fun Js =>
  eCmp32 .ne (Arg.var best_pos) (Arg.imm 1) fun p => Expr.jnz (Arg.var p)
    (e64 (OpCode.add i64) (Arg.var cr3) (Arg.imm 1) fun p0 => eArr4 pArena p0 fun p2 =>
     Expr.load i32 (Arg.var p2) fun ld_6 => e64 (OpCode.add i64) (Arg.var cr3) (Arg.imm 1) fun q0 =>
     eArr4 pArena q0 fun q2 => eIdxBase pArena cr3 best_pos fun p_46 =>
     Expr.load i32 (Arg.var p_46) fun ld_7 => Expr.store (Arg.var ld_7) (Arg.var q2)
       (eIdxBase pArena cr3 best_pos fun r3 => Expr.store (Arg.var ld_6) (Arg.var r3)
         (Expr.jump Js.fst ())))
    (Expr.jump Js.fst ())
public theorem otfs_swap_bp_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {h : FullHdr} {pArena : BitVec 64}
    {vs3 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {cref : BitVec 32} {bp : Nat}
    (hok3 : OtfsLargeOk h vs3) (hw3 : DeduceCutCoreInvW F0 F_cur cut h vs3) (hoom : h.oom ≠ 0#64)
    (hcref3 : cref.toNat ∈ arenaClauseRefs h vs3.arena)
    (hng3 : arenaClauseGarb vs3.arena cref.toNat = false) (hbp_ge1 : 1 ≤ bp)
    (hbp_lt : bp < arenaClauseSize vs3.arena cref.toNat)
    (hm : (array (t := i32) h.arena vs3.arena ⋆ R) m) (har_p : pArena = h.arena)
    (cont : Expr Val Cont [.bool])
    (hcont : ∀ (ar4 : List (BitVec 32)) (m' : Mem 64), let vs4 := { vs3 with arena := ar4 }
      OtfsLargeOk h vs4 → DeduceCutCoreInvW F0 F_cur cut h vs4 →
      arenaClauseRefs h ar4 = arenaClauseRefs h vs3.arena →
      arenaClauseGarb ar4 cref.toNat = false →
      (arenaClauseLits ar4 cref.toNat).Perm (arenaClauseLits vs3.arena cref.toNat) →
      ar4[cref.toNat + 3]? = vs3.arena[cref.toNat + 3]? →
      ar4[cref.toNat + 4]? = vs3.arena[cref.toNat + 3 + bp]? →
      (∀ q, q < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ q →
        ar4[q]? = vs3.arena[q]?) →
      (array (t := i32) h.arena ar4 ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (otfsSwapBpAst pArena (cref.setWidth 64 + 3#64) (BitVec.ofNat 32 bp) cont) m := by
  subst har_p; have hac := hok3.arena_cap_lt; have har_len := hok3.arena_len_arr
  have hal := hok3.arena_len_le; unfold dimacsBound at hac
  have hwf := hw3.arena.refs_wf cref.toNat hcref3
  have h3_cap : cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ h.arena_cap.toNat :=
    Nat.le_trans (Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hal
  have hbp_32 : (BitVec.ofNat 32 bp).toNat = bp := bv32_ofNat_toNat
    (Nat.lt_trans hbp_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) h3_cap)
      (Nat.lt_trans hac (by decide))))
  unfold otfsSwapBpAst
  refine wp_join_state0 (fun ar4 m' => let vs4 := { vs3 with arena := ar4 }
      OtfsLargeOk h vs4 ∧ DeduceCutCoreInvW F0 F_cur cut h vs4 ∧
      arenaClauseRefs h ar4 = arenaClauseRefs h vs3.arena ∧ arenaClauseGarb ar4 cref.toNat = false ∧
      (arenaClauseLits ar4 cref.toNat).Perm (arenaClauseLits vs3.arena cref.toNat) ∧
      ar4[cref.toNat + 3]? = vs3.arena[cref.toNat + 3]? ∧
      ar4[cref.toNat + 4]? = vs3.arena[cref.toNat + 3 + bp]? ∧
      (∀ q, q < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs3.arena cref.toNat ≤ q →
        ar4[q]? = vs3.arena[q]?) ∧ (array (t := i32) h.arena ar4 ⋆ R) m') ?_ ?_
  · intro _ ar4 m' hS; dsimp only [Blocks.get_here]
    exact hcont ar4 m' hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 hS.2.2.2.2.2.1
      hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2
  · intro J hJ; refine ol_jnz_ne (fun hbp_ne1_bv => ?_) (fun hbp_eq1_bv => ?_)
    · have hbp_gt : 1 < bp := Nat.lt_of_le_of_ne hbp_ge1 (fun he => hbp_ne1_bv (he ▸ rfl))
      have hcr4_bd : cref.toNat + 4 < vs3.arena.length :=
        har_len.symm ▸ ol_add3_k_lt (Nat.lt_trans hbp_gt hbp_lt) h3_cap
      have hbp_bd : cref.toNat + 3 + bp < vs3.arena.length :=
        har_len.symm ▸ ol_add3_k_lt hbp_lt h3_cap
      have hbp_bd' : cref.toNat + 3 + (BitVec.ofNat 32 bp).toNat < vs3.arena.length :=
        hbp_32.symm ▸ hbp_bd
      have hsw := otfs_cut_swap1 hok3 hw3 hoom hcref3 hng3 hbp_gt hbp_lt
      let ar4 := (vs3.arena.set (cref.toNat + 4) (vs3.arena[cref.toNat + 3 + bp]?.getD 0#32)).set
        (cref.toNat + 3 + bp) (vs3.arena[cref.toNat + 4]?.getD 0#32)
      have hbp_val : vs3.arena[cref.toNat + 3 + (BitVec.ofNat 32 bp).toNat]'hbp_bd' =
          vs3.arena[cref.toNat + 3 + bp]?.getD 0#32 := by
        rw [List.getElem?_eq_getElem hbp_bd, Option.getD_some]
        exact getElem_eq_of_idx (congrArg (cref.toNat + 3 + ·) hbp_32)
      have h1_val : vs3.arena[cref.toNat + 4]'hcr4_bd = vs3.arena[cref.toNat + 4]?.getD 0#32 := by
        rw [List.getElem?_eq_getElem hcr4_bd, Option.getD_some]
      refine ol_ld_ar_cr3_1 hcr4_bd hm <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
        head_wp_add rfl rfl <| ol_ld_ar_cr3 hbp_bd' hm <|
        wp_store_array (t := i32) (by decide) (ol_addr_cr3 h.arena cref 1#32) hcr4_bd hm
          fun _ hm1 => head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        wp_store_array (t := i32) (by decide) (ol_addr_cr3 h.arena cref (BitVec.ofNat 32 bp))
          (List.length_set.symm ▸ hbp_bd') hm1 fun m2 hm2 => head_wp_jump rfl rfl ?_
      rw [hbp_val, h1_val, hbp_32] at hm2
      exact hJ ar4 m2 ⟨hsw.2.1, hsw.1, hsw.2.2.1, hsw.2.2.2.2.1, hsw.2.2.2.2.2.1,
        by dsimp only [ar4]
           rw [List.getElem?_set_ne (ol_ne_add_pos (Nat.lt_trans (by decide : 0 < 1) hbp_gt)),
             List.getElem?_set_ne (ol_add_ne (by decide : 4 ≠ 3))],
        by dsimp only [ar4]
           rw [List.getElem?_set_ne (by
               rw [Nat.add_assoc]; exact ol_add_ne (Nat.ne_of_gt (Nat.add_lt_add_left hbp_gt 3))),
             List.getElem?_set_self hcr4_bd, List.getElem?_eq_getElem hbp_bd, Option.getD_some],
        fun q hq => by
          dsimp only [ar4]
          rw [List.getElem?_set_ne (by
              rw [Nat.add_assoc]; exact ol_out_ne (Nat.add_lt_add_left hbp_lt 3) hq),
            List.getElem?_set_ne (ol_out_ne (Nat.add_lt_add_left (Nat.lt_trans hbp_gt hbp_lt) 3)
              hq)],
        hm2⟩
    · have hbp_eq1 : bp = 1 := hbp_32.symm.trans (congrArg BitVec.toNat hbp_eq1_bv)
      subst hbp_eq1; exact head_wp_jump rfl rfl
        (hJ vs3.arena m ⟨hok3, hw3, rfl, hng3, List.Perm.refl _, rfl, rfl, fun _ _ => rfl, hm⟩)
@[expose] public noncomputable def otfsLoop4Ast {V : Ty → Type} {L : List Ty → Type}
    (hdr pArena cr3 : V i64) (l0 cref : V i32) : Expr V L [.bool] :=
  e64 (OpCode.add i64) (Arg.var cr3) (Arg.imm 1) fun p_44 => eArr4 pArena p_44 fun p_46 =>
  Expr.load i32 (Arg.var p_46) fun ld_l1 => eFld hdr 104 fun ld_6 => eFld hdr 120 fun ld_7 =>
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => eFld hdr 960 fun ld_cnt =>
    e64 (OpCode.add i64) (Arg.var ld_cnt) (Arg.imm 1) fun p_51 => e64 (OpCode.add i64)
      (Arg.var hdr) (Arg.imm 960) fun p_c => Expr.store (Arg.var p_51) (Arg.var p_c)
        (Expr.ret (Arg.imm true, ()))) Blocks.nil) fun Js_cnt =>
  e32 (OpCode.and i32) (Arg.var cref) (Arg.imm 2147483648) fun p_49 => eCmp32 .eq (Arg.var p_49)
    (Arg.imm 0) fun p_50 => Expr.jnz (Arg.var p_50)
      (eZext (Arg.var l0) fun p_51 =>
       Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_52 =>
       e64 (OpCode.shl i64) (Arg.var p_51) (Arg.var p_52.fst) fun p_53 => eArr4 ld_6 p_53
       fun p_55 => Expr.load i32 (Arg.var p_55) fun ld_8 => eZext (Arg.var ld_8) fun p_56 =>
       eZext (Arg.var l0) fun p_57 =>
       Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_58 =>
       e64 (OpCode.shl i64) (Arg.var p_57) (Arg.var p_58.fst) fun p_59 => e64 (OpCode.add i64)
         (Arg.var p_59) (Arg.imm 1) fun p_60 => eArr4 ld_6 p_60 fun p_62 => Expr.load i32
         (Arg.var p_62) fun ld_9 => eZext (Arg.var ld_9) fun p_63 => Expr.group (sig := [[]])
         (fun _ => Blocks.cons (fun _ => Expr.jump Js_cnt.fst ()) Blocks.nil) fun Js_out =>
       eCmp64 .uge (Arg.var p_63) (Arg.imm 2) fun p_64 => Expr.jnz (Arg.var p_64)
         (e64 (OpCode.add i64) (Arg.var p_56) (Arg.var p_63) fun p_65 => e64 (OpCode.add i64)
            (Arg.var p_56) (Arg.imm 2) fun p_66 => Expr.group (sig := [[i64]])
            (fun _ => Blocks.cons (fun _ => Expr.jump Js_out.fst ()) Blocks.nil) fun Js_done =>
          Expr.group (sig := [[i64]]) (fun Js_1 => Blocks.cons (fun p_67 =>
            eCmp64 .uge (Arg.var p_67.fst) (Arg.var p_66) fun p_68 => Expr.jnz (Arg.var p_68)
              (e64 (OpCode.sub i64) (Arg.var p_67.fst) (Arg.imm 1) fun p_69 => eArr4 ld_7 p_69
               fun p_71 => Expr.load i32 (Arg.var p_71) fun ld_10 => eCmp32 .eq (Arg.var ld_10)
                 (Arg.var cref) fun p_eq => Expr.jnz (Arg.var p_eq)
                 (e64 (OpCode.sub i64) (Arg.var p_67.fst) (Arg.imm 2) fun px => eArr4 ld_7 px
                    fun pz => e32 (OpCode.and i32) (Arg.var ld_l1) (Arg.imm 2147483647) fun p_72 =>
                  Expr.store (Arg.var p_72) (Arg.var pz) (Expr.jump Js_done.fst (Arg.var p_67.fst,
                    ()))) (e64 (OpCode.sub i64) (Arg.var p_67.fst) (Arg.imm 2) fun pn =>
                    e32 (OpCode.lshr i32) (Arg.var ld_10) (Arg.imm 31) fun p_72 =>
                    eZext (Arg.var p_72) fun p_73 => e64 (OpCode.add i64) (Arg.var pn)
                      (Arg.var p_73) fun p_nxt => Expr.jump Js_1.fst (Arg.var p_nxt, ())))
              (Expr.jump Js_done.fst (Arg.var p_67.fst, ()))) Blocks.nil)
          fun Js_1 => Expr.jump Js_1.fst (Arg.var p_65, ())) (Expr.jump Js_out.fst ()))
      (Expr.jump Js_cnt.fst ())
private def OtfsLoop4Post (F_cur : List (List Nat)) (hp : BitVec 64) (h4 : FullHdr) (vs4 : ArrVals)
    (R : Mem 64 → Prop) (wstk' : List (BitVec 32)) (m' : Mem 64) : Prop :=
  wstk'.length = h4.wcap.toNat ∧ SparseWatchesInv F_cur h4 vs4.arena vs4.watch_vec wstk' ∧
  SparseWatchLargePairs0 h4 { vs4 with watch_stk := wstk' } ∧
  (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs { vs4 with watch_stk := wstk' } ⋆ R) m'
public theorem otfs_loop4_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat} {hp pArena : BitVec 64} {h4 : FullHdr}
    {vs4 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {cref l0 : BitVec 32}
    (hok4 : OtfsLargeOk h4 vs4) (hw4 : DeduceCutCoreInvW F0 F_cur cut h4 vs4)
    (hlp4 : SparseWatchLargePairs0 h4 vs4)
    (hcref4 : cref.toNat ∈ arenaClauseRefs h4 vs4.arena)
    (_hng4 : arenaClauseGarb vs4.arena cref.toNat = false) (hl0 : l0.toNat < 2 * h4.cur_vars.toNat)
    (hl1_bd : (vs4.arena[cref.toNat + 4]?.getD 0#32).toNat < 2 * h4.cur_vars.toNat)
    (hslot : ((vs4.arena[cref.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      (vs4.arena[cref.toNat + 3]?.getD 0#32).toNat = l0.toNat ∨
      (vs4.arena[cref.toNat + 4]?.getD 0#32).toNat = l0.toNat)
    (hm : (Eq (h4.At hp) ⋆ ArrSet h4 otfsLargeArrs vs4 ⋆ R) m) (har_p : pArena = h4.arena)
    (hPost : ∀ (h5 : FullHdr) (wstk' : List (BitVec 32)) (m' : Mem 64),
      let vs5 := { vs4 with watch_stk := wstk' }
      OtfsLargeHdrPres h4 h5 → OtfsLargeOk h5 vs5 → DeduceCutCoreInvW F0 F_cur cut h5 vs5 →
      SparseWatchLargePairs0 h5 vs5 →
      (Eq (h5.At hp) ⋆ ArrSet h5 otfsLargeArrs vs5 ⋆ R) m' → Q (true, ()) m') :
    wp Γ Q X (otfsLoop4Ast hp pArena (cref.setWidth 64 + 3#64) l0 cref) m := by
  subst har_p; have hac := hok4.arena_cap_lt; have har_len := hok4.arena_len_arr
  have hal := hok4.arena_len_le; have hwv_len := hok4.watch_vec_len
  have hws_len := hok4.watch_stk_len; have hcv_le := hok4.cur_vars_le; have hwc := hok4.wcap_lt
  unfold dimacsBound at hac hwc; have hwf := hw4.arena.refs_wf cref.toNat hcref4
  have hcr4_bd : cref.toNat + 4 < vs4.arena.length := har_len.symm ▸
    ol_add3_k_lt (Nat.lt_of_lt_of_le (by decide : 1 < 3) hwf.2.1)
      (Nat.le_trans (Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hal)
  have hld_lt : (vs4.arena[cref.toNat + 4]'hcr4_bd &&& 2147483647#32).toNat <
      2 * h4.cur_vars.toNat := by
    rw [List.getElem?_eq_getElem hcr4_bd, Option.getD_some] at hl1_bd
    refine Nat.lt_of_le_of_lt ?_ hl1_bd
    rw [BitVec.toNat_and, show (2147483647#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_le _ _
  have hm_u := arrSet_unpack_otfsLarge h4 vs4 ▸ hm
  unfold otfsLoop4Ast
  refine ol_ld_ar_cr3_1 hcr4_bd (ol_sr (ol_sr (ol_sr (ol_sr (ol_sr (ol_sr (ol_f2 hm_u))))))) <|
    ol_ld_hdr (by decide) (FullHdr.slice_watch_vec h4) (ol_sr hm) <|
    ol_ld_hdr (by decide) (FullHdr.slice_watch_stk h4) (ol_sr hm) ?_
  refine wp_join_state0 (OtfsLoop4Post F_cur hp h4 vs4 R) ?_ ?_
  · intro _ wstk' m' hP; dsimp only [Blocks.get_here]
    let h5 := h4.set_otfs_cnt (h4.otfs_cnt + 1#64)
    have hpr5 := otfsLargeHdr_set_otfs_cnt h4 (h4.otfs_cnt + 1#64)
    have hok5 := otfsLargeOk_with (vs' := { vs4 with watch_stk := wstk' }) hok4 hpr5 hok4.wlen_le
      hok4.arena_len_arr hok4.level_len hok4.flags_len hok4.watch_vec_len
      (otfs_hwc hpr5 ▸ hP.1) hok4.wsort_len hok4.glue_used_len
    have hcv5 := otfs_hcv hpr5; have hal5 := otfs_hal hpr5
    have hdm5 : h5.dense_mode = h4.dense_mode := congrArg DeduceStaticHdr.dense_mode hpr5.static
    have href5 : arenaClauseRefs h5 vs4.arena = arenaClauseRefs h4 vs4.arena := by
      unfold arenaClauseRefs; rw [hal5]
    have hmw5 : SparseWatchesInv F_cur h5 vs4.arena vs4.watch_vec wstk' :=
      ⟨fun l hl => hP.2.1.bounds l (hcv5 ▸ hl), fun l hl => hP.2.1.pos_off l (hcv5 ▸ hl),
       fun l1 l2 h1 h2 => hP.2.1.disjoint l1 l2 (hcv5 ▸ h1) (hcv5 ▸ h2),
       fun l hl => hP.2.1.no_sentinel l (hcv5 ▸ hl), fun l hl => sparseWatchSliceOk_mono
         (hcv5 ▸ Nat.le_refl _) (fun _ => href5.symm ▸ id) (fun _ _ _ => rfl)
         (hP.2.1.slices l (hcv5 ▸ hl)), href5.symm ▸ hP.2.1.srch_ok,
       fun l hl => let hp := hP.2.1.large_pairs_ok l (hcv5 ▸ hl)
         ⟨hp.1, fun pr hm =>
           ⟨hcv5 ▸ (hp.2 pr hm).1, href5.symm ▸ (hp.2 pr hm).2.1, (hp.2 pr hm).2.2⟩⟩⟩
    have hlp5 : SparseWatchLargePairs0 h5 { vs4 with watch_stk := wstk' } := fun hdm0 l hl =>
      let hp := hP.2.2.1 (hdm5 ▸ hdm0) l (hcv5.symm ▸ hl)
      ⟨hp.1, fun pr hm =>
        ⟨hcv5 ▸ (hp.2 pr hm).1, href5.symm ▸ (hp.2 pr hm).2.1, (hp.2 pr hm).2.2⟩⟩
    exact ol_inc_hdr64 (by decide) (FullHdr.slice_otfs_cnt h4) (FullHdr.set_otfs_cnt_toBytes h4 _)
      (ol_sr hP.2.2.2) fun m_fin hm_fin =>
      head_wp_ret rfl (hPost h5 wstk' m_fin hpr5 hok5
        (otfs_cutCore_watches (wso' := vs4.wsort) hw4 hpr5 hmw5) hlp5
        (by rw [← ArrSet.congr_hdr hpr5.cfg (as := otfsLargeArrs)
              (vs := { vs4 with watch_stk := wstk' })]; exact ol_sl hm_fin))
  · intro J_cnt hJ_cnt
    refine head_wp_and rfl rfl <| ol_jnz_eq (fun _ => ?_) (fun _ =>
      head_wp_jump rfl rfl (hJ_cnt vs4.watch_stk m ⟨hws_len, hw4.watches, hlp4, hm⟩))
    have h2l1_bd : 2 * l0.toNat + 1 < vs4.watch_vec.length := hwv_len.symm ▸
      Nat.lt_of_lt_of_le (m := 2 * (2 * h4.cur_vars.toNat))
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (by change 2 * l0.toNat + 2 ≤ _; rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 2 hl0))
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hcv_le)
    have h2l_bd : 2 * l0.toNat < vs4.watch_vec.length := Nat.lt_of_succ_lt h2l1_bd
    let off0 := watchOff vs4.watch_vec l0.toNat; let sz0 := watchSize vs4.watch_vec l0.toNat
    have hbd_end := hw4.watches.bounds l0.toNat hl0; have hwl_le := hok4.wlen_le
    have hoff64 : (vs4.watch_vec[2 * l0.toNat]'h2l_bd).setWidth 64 = BitVec.ofNat 64 off0 :=
      otfs_zext64_ofNat (by unfold off0 watchOff; rw [List.getElem?_eq_getElem h2l_bd]; rfl)
    have hsz64 : (vs4.watch_vec[2 * l0.toNat + 1]'h2l1_bd).setWidth 64 = BitVec.ofNat 64 sz0 :=
      otfs_zext64_ofNat (by unfold sz0 watchSize; rw [List.getElem?_eq_getElem h2l1_bd]; rfl)
    have hm_wv := ol_f2 (ol_sr (ol_sr (ol_sr (ol_f2 hm_u))))
    have ha_wv0 : h4.watch_vec + (l0.setWidth 64 <<< (1 : Nat)) * 4#64 =
        h4.watch_vec + BitVec.ofNat 64 (i32.bytes * (2 * l0.toNat)) :=
      ol_shl1_eq l0 ▸ ol_addr_ofNat _ _
    have ha_wv1 : h4.watch_vec + (l0.setWidth 64 <<< (1 : Nat) + 1#64) * 4#64 =
        h4.watch_vec + BitVec.ofNat 64 (i32.bytes * (2 * l0.toNat + 1)) := by
      rw [ol_shl1_eq, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
        ol_addr_ofNat]
    refine head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
      head_wp_shl_imm (c := 1) rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      wp_load_array (t := i32) (by decide) ha_wv0 h2l_bd hm_wv <|
      head_wp_zext_lit (by decide) hoff64 <|
      head_wp_zext rfl (by decide) <| head_wp_sext rfl (by decide) <|
      head_wp_shl_imm (c := 1) rfl rfl <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
      head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide) ha_wv1 h2l1_bd hm_wv <|
      head_wp_zext_lit (by decide) hsz64 ?_
    refine wp_join_state0 (OtfsLoop4Post F_cur hp h4 vs4 R) ?_ ?_
    · intro _ wstk' m' h; dsimp only [Blocks.get_here]
      exact head_wp_jump rfl rfl (hJ_cnt wstk' m' h)
    · intro J_out hJ_out
      refine ol_jnz_uge (fun hsz2_bv => ?_) (fun _ =>
        head_wp_jump rfl rfl (hJ_out vs4.watch_stk m ⟨hws_len, hw4.watches, hlp4, hm⟩))
      have hend_lt64 : off0 + sz0 < 2 ^ 64 :=
        Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hbd_end hwl_le) hwc) (by decide)
      have hsz2 : 2 ≤ sz0 := by
        dsimp only [Arg.val] at hsz2_bv
        rwa [bv64_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hend_lt64)] at hsz2_bv
      have hoff2_lt64 : off0 + 2 < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_left hsz2 off0) hend_lt64
      have hoff2_64 : (BitVec.ofNat 64 (off0 + 2)).toNat = off0 + 2 := bv64_ofNat_toNat hoff2_lt64
      have hcref_lt31 : cref.toNat < 0x80000000 := Nat.lt_trans
        (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 3) hwf.1) hal) hac)
        (by decide)
      refine head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
      let Inv4 : Nat → Mem 64 → Prop := fun p_nat ml => ml = m ∧ off0 ≤ p_nat ∧ p_nat ≤ off0 + sz0 ∧
        SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat off0 (p_nat - off0) ∧
        SparseWatchSliceOk F_cur h4 vs4.arena vs4.watch_stk l0.toNat p_nat (off0 + sz0 - p_nat)
      refine wp_while_break_state (fun p : BitVec 64 => (p, ()))
        (fun (_ : BitVec 64) m' => ∃ wstk', OtfsLoop4Post F_cur hp h4 vs4 R wstk' m')
        (fun p_nat => (BitVec.ofNat 64 p_nat, ())) (fun p_nat => p_nat - off0) Inv4 ?_ ?_ ?_
      · intro _ _ m' hB; dsimp only [Blocks.get_here]
        rcases hB with ⟨wstk', hP⟩; exact head_wp_jump rfl rfl (hJ_out wstk' m' hP)
      · intro B L p_nat ml hB ihL hI; dsimp only [Blocks.get_here]
        have hm1 := hI.1; have hp_lo := hI.2.1; have hp_hi := hI.2.2.1
        have hpre := hI.2.2.2.1; have hsuf := hI.2.2.2.2; subst ml
        have hp_64 : (BitVec.ofNat 64 p_nat).toNat = p_nat :=
          bv64_ofNat_toNat (Nat.lt_of_le_of_lt hp_hi hend_lt64)
        refine ol_jnz_uge (fun hp_ge2_bv => ?_) (fun _ =>
          head_wp_jump rfl rfl (hB (BitVec.ofNat 64 p_nat) m
            ⟨vs4.watch_stk, hws_len, hw4.watches, hlp4, hm⟩))
        have hp_ge2 : off0 + 2 ≤ p_nat := by
          dsimp only [Arg.val] at hp_ge2_bv
          rw [show BitVec.ofNat 64 off0 + (2 : BitVec 64) = BitVec.ofNat 64 (off0 + 2) from
            otfs_bv64_add_nat off0 2 hoff2_lt64, hoff2_64, hp_64] at hp_ge2_bv; exact hp_ge2_bv
        have hp2_le : 2 ≤ p_nat := Nat.le_trans (Nat.le_add_left 2 off0) hp_ge2
        have hp1_le : 1 ≤ p_nat := Nat.le_trans (by decide : 1 ≤ 2) hp2_le
        have hp_le_ws : p_nat ≤ vs4.watch_stk.length :=
          hws_len.symm ▸ Nat.le_trans hp_hi (Nat.le_trans hbd_end hwl_le)
        have hp1_lt : p_nat - 1 < vs4.watch_stk.length :=
          Nat.lt_of_lt_of_le (Nat.sub_lt hp1_le (by decide)) hp_le_ws
        have hp2_lt : p_nat - 2 < vs4.watch_stk.length := Nat.lt_of_lt_of_le
          (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp2_le) (by decide)) hp_le_ws
        have hm_stk := ol_f2 (ol_sr (ol_sr (ol_f2 hm_u)))
        have hpo := Nat.add_sub_cancel' hp_lo
        have hpre_pos : 0 < p_nat - off0 := Nat.sub_pos_of_lt
          (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp_ge2)
        have hsub_c : ∀ k, p_nat - off0 - k = p_nat - k - off0 := fun k => by
          rw [Nat.sub_sub, Nat.add_comm off0 k, ← Nat.sub_sub]
        have hp2_bv : BitVec.ofNat 64 p_nat - (2 : BitVec 64) = BitVec.ofNat 64 (p_nat - 2) :=
          ol_ofNat_sub hp2_le
        have ha_ws1 : h4.watch_stk + (BitVec.ofNat 64 p_nat - (1 : BitVec 64)) * 4#64 =
            h4.watch_stk + BitVec.ofNat 64 (i32.bytes * (p_nat - 1)) :=
          (ol_ofNat_sub hp1_le : BitVec.ofNat 64 p_nat - 1#64 = _).symm ▸ ol_addr_ofNat _ _
        refine head_wp_sub rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          wp_load_array (t := i32) (by decide) ha_ws1 hp1_lt hm_stk <|
          ol_jnz_eq (fun hw_hit => ?_) (fun _ => ?_)
        · have hcr_ws : vs4.watch_stk[p_nat - 1]? = some cref := by
            dsimp only [Arg.val] at hw_hit; rw [List.getElem?_eq_getElem hp1_lt, hw_hit]
          refine (otfs_watchSlice_split_last hpre hpre_pos).elim (fun ⟨_, hb⟩ => ?_)
            (fun h => ?_)
          · exact absurd ((bv32_lt_highbit_iff cref).mp hcref_lt31)
              (Option.some.inj ((hpo ▸ hb.1).symm.trans hcr_ws) ▸ hb.2.1)
          · obtain ⟨w0, _, hl⟩ := h.2
            have hw0 : vs4.watch_stk[p_nat - 2]? = some w0 := hpo ▸ hl.1
            have hw0'_bin : ((vs4.arena[cref.toNat + 4]'hcr4_bd &&& 2147483647#32) &&& pwBinFlag) =
                0#32 := bv32_and_litmask_pwBin _
            have hhit := otfs_loop4_hit_watches hwl_le hws_len hw4.watches hl0 hp_ge2 hp_hi
              (hsub_c 2 ▸ hl.2.2.2.2.2) hsuf hw0 hl.2.2.1 hcr_ws hw0'_bin hld_lt hcref_lt31 hcref4
              (fun _ => hslot)
            have hlp' := otfs_loop4_hit_lp hw4.watches hlp4 hl0 hp_ge2 hp_hi
              (hsub_c 2 ▸ hl.2.2.2.2.2) hsuf hw0 hl.2.2.1 hcr_ws hw0'_bin hld_lt hcref4 hslot
            exact head_wp_sub rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
              head_wp_and rfl rfl <|
              wp_store_array (t := i32) (by decide) (hp2_bv.symm ▸ ol_addr_ofNat h4.watch_stk _)
                hp2_lt hm_stk fun m_s hm_s => head_wp_jump rfl rfl (hB (BitVec.ofNat 64 p_nat) m_s
                  ⟨_, hhit.1, hhit.2, hlp', by
                    rw [arrSet_unpack_otfsLarge]; exact ol_u2 (ol_sl (ol_sl (ol_u2 hm_s)))⟩)
        · refine head_wp_sub rfl rfl <| head_wp_lshr_imm (c := 31) rfl rfl <|
            head_wp_zext rfl (by decide) <| head_wp_add rfl rfl ?_
          let w' := vs4.watch_stk[p_nat - 1]'hp1_lt
          have hw'_some : vs4.watch_stk[p_nat - 1]? = some w' := List.getElem?_eq_getElem hp1_lt
          refine (otfs_watchSlice_split_last hpre hpre_pos).elim (fun ⟨w0, hb⟩ => ?_)
            (fun h => ?_)
          · have hwe : w0 = w' := Option.some.inj ((hpo ▸ hb.1).symm.trans hw'_some)
            have hflag : (w' &&& pwBinFlag) ≠ 0#32 := hwe ▸ hb.2.1
            have hpn_bv : BitVec.ofNat 64 p_nat - (2 : BitVec 64) +
                (w' >>> (31 : Nat)).setWidth 64 = BitVec.ofNat 64 (p_nat - 1) := by
              rw [hp2_bv, show w' >>> (31 : Nat) = 1#32 from BitVec.eq_of_toNat_eq
                  ((otfs_bv32_lshr31_nat_cases w').2 hflag),
                show (1#32 : BitVec 32).setWidth 64 = BitVec.ofNat 64 1 from rfl,
                ← BitVec.ofNat_add, ol_sub2_add1 hp2_le]
            have hge1 : off0 + 1 ≤ p_nat :=
              Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) _) hp_ge2
            exact head_wp_jump rfl (congrArg (·, ()) hpn_bv)
              (ihL (p_nat - 1) m (ol_sub_sub_lt (by decide) hge1)
                ⟨rfl, Nat.le_sub_of_add_le hge1, Nat.le_trans (Nat.sub_le p_nat 1) hp_hi,
                  hsub_c 1 ▸ hb.2.2.2.2.2, ol_sub_sub_add hp1_le hp_hi ▸
                    .bin hw'_some hflag (hwe ▸ hb.2.2.1) (hwe ▸ hb.2.2.2.1) (hwe ▸ hb.2.2.2.2.1)
                      (Nat.sub_add_cancel hp1_le ▸ hsuf)⟩)
          · obtain ⟨w0, cr', hl⟩ := h.2
            have hce : cr' = w' := Option.some.inj ((hpo ▸ hl.2.1).symm.trans hw'_some)
            have hcr'_lt : w'.toNat < 0x80000000 := hce ▸ hl.2.2.2.1
            have hpn_bv : BitVec.ofNat 64 p_nat - (2 : BitVec 64) +
                (w' >>> (31 : Nat)).setWidth 64 = BitVec.ofNat 64 (p_nat - 2) := by
              rw [hp2_bv, show w' >>> (31 : Nat) = 0#32 from BitVec.eq_of_toNat_eq
                  ((otfs_bv32_lshr31_nat_cases w').1 ((bv32_lt_highbit_iff w').mp hcr'_lt)),
                show (0#32 : BitVec 32).setWidth 64 = 0#64 from rfl, BitVec.add_zero]
            exact head_wp_jump rfl (congrArg (·, ()) hpn_bv)
              (ihL (p_nat - 2) m (ol_sub_sub_lt (by decide) hp_ge2)
                ⟨rfl, Nat.le_sub_of_add_le hp_ge2, Nat.le_trans (Nat.sub_le p_nat 2) hp_hi,
                  hsub_c 2 ▸ hl.2.2.2.2.2, ol_sub_sub_add hp2_le hp_hi ▸
                    .large (hpo ▸ hl.1) (ol_sub2_add1 hp2_le ▸ hw'_some) hl.2.2.1 hcr'_lt
                      (hce ▸ hl.2.2.2.2.1) (Nat.sub_add_cancel hp2_le ▸ hsuf)⟩)
      · intro B L _ hL; exact head_wp_jump rfl
          (congrArg (·, ()) (otfs_bv64_add_nat off0 sz0 hend_lt64))
          (hL (off0 + sz0) m ⟨rfl, Nat.le_add_right off0 sz0, Nat.le_refl _,
            Nat.add_sub_cancel_left _ _ ▸ hw4.watches.slices l0.toNat hl0,
            by rw [Nat.sub_self]; exact .empty⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
