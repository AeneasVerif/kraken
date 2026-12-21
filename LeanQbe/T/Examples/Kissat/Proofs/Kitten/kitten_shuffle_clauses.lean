/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1FlipHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Init
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K3Shrink
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K3Shuffle
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Proof of `kitten_shuffle_clauses` (`Proofs.Kitten.kitten_shuffle_clauses`)

Proves `Func.wp Γ kitten_shuffle_clauses_body` against `kittenShuffleClausesSpec`
(`0` `Proof.*` imports, `0` `public section`, `<= 100` cols).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten LeanQbe.T.Examples.Kissat.Src.Kitten

/-! ## 1. Pure `Nat`/`BitVec`, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem ks_func_wp {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h
private theorem ks_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem ks_ofNat32 {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
private theorem ks_ofNat32_add1 {n : Nat} (h : n + 1 < 2 ^ 32) :
    BitVec.ofNat 32 n + 1 = BitVec.ofNat 32 (n + 1) :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_add, ks_ofNat32 (Nat.lt_of_succ_lt h), ks_ofNat32 h,
      show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem ks_shl1_32 {x : BitVec 32} (h : 2 * x.toNat < 2 ^ 32) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem ks_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]
private theorem ks_acap32 {E : KittenSub} (hE : E.Valid) : E.acap < 2 ^ 32 := by
  have hb := (kittenSub_acap_bounds hE).2; unfold dimacsBound at hb
  exact Nat.lt_trans hb (by decide)
private theorem ks_maxCl_4_lt {E : KittenSub} (hE : E.Valid) : 4 * E.maxCl < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (kittenSub_maxCl_bounds hE).2) (by decide)
private theorem ks_effV_2_lt {E : KittenSub} (hE : E.Valid) : 2 * E.effV < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (kittenSub_effV_bounds hE).2.1) (by decide)

private theorem ks_foc1 (A B R : Mem 64 → Prop) : (A ⋆ (B ⋆ R)) = (B ⋆ (A ⋆ R)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]
private theorem ks_foc2 (A B C R : Mem 64 → Prop) : (A ⋆ (B ⋆ (C ⋆ R))) = (C ⋆ (A ⋆ (B ⋆ R))) := by
  rw [ks_foc1 B C, ks_foc1 A C]
private theorem ks_foc3 (A B C D R : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) = (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) := by
  rw [ks_foc1 C D, ks_foc2 A B D]
private theorem ks_foc4 (A B C D E R : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R))))) = (E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ R))))) := by
  rw [ks_foc1 D E, ks_foc3 A B C E]
private theorem ks_foc5 (A B C D E F R : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ R)))))) = (F ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R)))))) := by
  rw [ks_foc1 E F, ks_foc4 A B C D F]
private theorem ks_foc8 (A B C D E F G H I R : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ (I ⋆ R))))))))) =
    (I ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ (F ⋆ (G ⋆ (H ⋆ R))))))))) := by
  rw [ks_foc1 H I, ks_foc1 G I, ks_foc1 F I, ks_foc5 A B C D E I]

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem ks_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem ks_hdr64_base {hp val : BitVec 64} {h : FullHdr} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h.At hp = m1) : loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h.toBytes m1 := hh; rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem ks_ld_fhdr {hp val : BitVec 64} {h : FullHdr} {S : Mem 64 → Prop}
    {off : Nat} {k : Val i64 → Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ S) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun q =>
      .load i64 (.var q.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (ks_ld_l hm (ks_hdr64_base hoff hs)) hk
private theorem ks_ld32_a {base : BitVec 64} {idx : Arg Val i32} {vidx : BitVec 32}
    {xs : List (BitVec 32)} {S : Mem 64 → Prop} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hi : idx.val = vidx) (hn : vidx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ S) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (idx, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun q => .load i32 (.var q.1) k) m :=
  head_wp_zext hi (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ks_addr4 ((ks_z64 vidx).trans hn)) hlt hm hk
private theorem ks_st32_a {base : BitVec 64} {idx : Arg Val i32} {vidx : BitVec 32}
    {xs : List (BitVec 32)} {S : Mem 64 → Prop} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont rs}
    (hi : idx.val = vidx) (hn : vidx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ S) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ S) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (idx, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun q =>
      .store (t := i32) v (.var q.1) k) m :=
  head_wp_zext hi (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (ks_addr4 ((ks_z64 vidx).trans hn)) hlt hm hk

private theorem ks_ld_hdr {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {c : BitVec 32} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : c.toNat = n) (hlt : n < (kittenHdrWords ks).length)
    (hm : K3ShuffleMem E kPtr ks R m) (hk : wp Γ Q X (k ((kittenHdrWords ks)[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.imm c, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var kPtr, .var o.1, ())) fun q => .load i32 (.var q.1) k) m :=
  ks_ld32_a rfl hn hlt hm hk
private theorem ks_st_hdr {E : KittenSub} {kPtr : BitVec 64} {ks ks' : KittenState}
    {R : Mem 64 → Prop} {c : BitVec 32} {n : Nat} {v : BitVec 32} {k : Expr Val Cont rs}
    (hn : c.toNat = n) (hlt : n < (kittenHdrWords ks).length)
    (hupd : (kittenHdrWords ks).set n v = kittenHdrWords ks') (hm : K3ShuffleMem E kPtr ks R m)
    (hRest : ∀ m', (array (t := i32) kPtr (kittenHdrWords ks') ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
        (kittenInterleave ks.wnext ks.wblit) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
      (k3ShuffleRest E kPtr ks ⋆ R)))))))))) m' → K3ShuffleMem E kPtr ks' R m')
    (hk : ∀ m', K3ShuffleMem E kPtr ks' R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.imm c, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var kPtr, .var o.1, ())) fun q =>
      .store (t := i32) (.var v) (.var q.1) k) m :=
  ks_st32_a rfl hn hlt hm fun m' hm' => hk m' (hRest m' (hupd ▸ hm'))
private theorem ks_ld_qprev {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {idx : BitVec 32} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < ks.qprev.length)
    (hm : K3ShuffleMem E kPtr ks R m) (hk : wp Γ Q X (k (ks.qprev[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)), .var o.1, ())) fun q =>
      .load i32 (.var q.1) k) m := by
  dsimp only [K3ShuffleMem] at hm; exact ks_ld32_a rfl hn hlt (ks_foc1 _ _ _ ▸ hm) hk
private theorem ks_st_qprev {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {idx : BitVec 32} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < ks.qprev.length) (hm : K3ShuffleMem E kPtr ks R m)
    (hk : ∀ m', K3ShuffleMem E kPtr { ks with qprev := ks.qprev.set n v.val } R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)), .var o.1, ())) fun q =>
      .store (t := i32) v (.var q.1) k) m := by
  dsimp only [K3ShuffleMem] at hm
  exact ks_st32_a rfl hn hlt (ks_foc1 _ _ _ ▸ hm) fun m' hm' =>
    hk m' (by dsimp only [K3ShuffleMem]; exact (ks_foc1 _ _ _).symm ▸ hm')
private theorem ks_ld_qnext {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {idx : BitVec 32} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < ks.qnext.length)
    (hm : K3ShuffleMem E kPtr ks R m) (hk : wp Γ Q X (k (ks.qnext[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (kPtr + BitVec.ofNat 64 (4 * E.oQNext)), .var o.1, ())) fun q =>
      .load i32 (.var q.1) k) m := by
  dsimp only [K3ShuffleMem] at hm; exact ks_ld32_a rfl hn hlt (ks_foc2 _ _ _ _ ▸ hm) hk
private theorem ks_st_qnext {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {idx : BitVec 32} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < ks.qnext.length) (hm : K3ShuffleMem E kPtr ks R m)
    (hk : ∀ m', K3ShuffleMem E kPtr { ks with qnext := ks.qnext.set n v.val } R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (kPtr + BitVec.ofNat 64 (4 * E.oQNext)), .var o.1, ())) fun q =>
      .store (t := i32) v (.var q.1) k) m := by
  dsimp only [K3ShuffleMem] at hm
  exact ks_st32_a rfl hn hlt (ks_foc2 _ _ _ _ ▸ hm) fun m' hm' =>
    hk m' (by dsimp only [K3ShuffleMem]; exact (ks_foc2 _ _ _ _).symm ▸ hm')
private theorem ks_st_qstamp {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {idx : BitVec 32} {n : Nat} {v : BitVec 32} {k : Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < ks.qstampArr.length) (hm : K3ShuffleMem E kPtr ks R m)
    (hk : ∀ m', K3ShuffleMem E kPtr { ks with qstampArr := ks.qstampArr.set n v } R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)), .var o.1, ()))
        fun q => .store (t := i32) (.var v) (.var q.1) k) m := by
  dsimp only [K3ShuffleMem] at hm
  exact ks_st32_a rfl hn hlt (ks_foc3 _ _ _ _ _ ▸ hm) fun m' hm' =>
    hk m' (by dsimp only [K3ShuffleMem]; exact (ks_foc3 _ _ _ _ _).symm ▸ hm')
private theorem ks_ld_whead {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {idx : BitVec 32} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < ks.whead.length)
    (hm : K3ShuffleMem E kPtr ks R m) (hk : wp Γ Q X (k (ks.whead[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (kPtr + BitVec.ofNat 64 (4 * E.oWHead)), .var o.1, ())) fun q =>
      .load i32 (.var q.1) k) m := by
  dsimp only [K3ShuffleMem] at hm; exact ks_ld32_a rfl hn hlt (ks_foc4 _ _ _ _ _ _ ▸ hm) hk
private theorem ks_ld_wlink {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {idx : BitVec 32} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < (kittenInterleave ks.wnext ks.wblit).length)
    (hm : K3ShuffleMem E kPtr ks R m)
    (hk : wp Γ Q X (k ((kittenInterleave ks.wnext ks.wblit)[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (kPtr + BitVec.ofNat 64 (4 * E.oWLink)), .var o.1, ())) fun q =>
      .load i32 (.var q.1) k) m := by
  dsimp only [K3ShuffleMem] at hm; exact ks_ld32_a rfl hn hlt (ks_foc5 _ _ _ _ _ _ _ ▸ hm) hk
private theorem ks_st_arena {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {idx : BitVec 32} {n : Nat} {v : BitVec 32} {k : Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < ks.arena.length) (hm : K3ShuffleMem E kPtr ks R m)
    (hk : ∀ m', K3ShuffleMem E kPtr { ks with arena := ks.arena.set n v } R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), .var o.1, ())) fun q =>
      .store (t := i32) (.var v) (.var q.1) k) m := by
  dsimp only [K3ShuffleMem] at hm
  exact ks_st32_a rfl hn hlt (ks_foc8 _ _ _ _ _ _ _ _ _ _ ▸ hm) fun m' hm' =>
    hk m' (by dsimp only [K3ShuffleMem]; exact (ks_foc8 _ _ _ _ _ _ _ _ _ _).symm ▸ hm')
private theorem ks_t32 {x : BitVec 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x.setWidth 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 64 32) (.var x, ())) k) m := head_wp_trunc rfl (by decide) hk
private theorem ks_ptr_step {base : BitVec 64} {off : BitVec 32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (base + BitVec.setWidth 64 off * 4, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var off, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl hk
private theorem ks_add32L {c x : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (c + x, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i32) (.imm c, .var x, ())) k) m := head_wp_add rfl rfl hk
private theorem ks_mul32L {c x : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (c * x, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i32) (.imm c, .var x, ())) k) m := head_wp_mul rfl rfl hk
private theorem ks_shr32I {x c : BitVec 32} {n : Nat} {k : Tup Val [i32] → Expr Val Cont rs}
    (hc : c.toNat % 32 = n) (hk : wp Γ Q X (k (x >>> n, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i32) (.var x, .imm c, ())) k) m := head_wp_lshr_imm rfl hc hk

private theorem ks_add32I {x c : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x + c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i32) (.var x, .imm c, ())) k) m := head_wp_add rfl rfl hk
private theorem ks_add32V {x y : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x + y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i32) (.var x, .var y, ())) k) m := head_wp_add rfl rfl hk
private theorem ks_sub32V {x y : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x - y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i32) (.var x, .var y, ())) k) m := head_wp_sub rfl rfl hk
private theorem ks_shl32I {x c : BitVec 32} {n : Nat} {k : Tup Val [i32] → Expr Val Cont rs}
    (hc : c.toNat % 32 = n) (hk : wp Γ Q X (k (x <<< n, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i32) (.var x, .imm c, ())) k) m := head_wp_shl_imm rfl hc hk
private theorem ks_ult32 {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ks_ugt32I {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ks_eq32I {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (of_decide_eq_false hf))
private theorem ks_ne32I {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Classical.byContradiction (of_decide_eq_false hf)))
end HeadKit

/-! ## 2. Watch-List Collection, Watch Loop, Queue Loop & Entry Point -/

private theorem k3sh_wchain_head {wn : List (BitVec 32)} {w0 : BitVec 32} {ws : List Nat}
    (hc : KittenWChain wn w0 ws) :
    w0 = (if h : 0 < ws.length then BitVec.ofNat 32 (ws[0]'h) else 0xFFFFFFFF#32) := by
  cases hc <;> simp

private theorem k3sh_wchain_next {wn : List (BitVec 32)} :
    ∀ {w0 : BitVec 32} {ws : List Nat}, KittenWChain wn w0 ws →
      ∀ t (ht : t < ws.length),
        wn[ws[t]'ht]? =
          some (if h : t + 1 < ws.length then BitVec.ofNat 32 (ws[t + 1]'h) else 0xFFFFFFFF#32)
  | _, _, .cons hw hc', 0, _ => by
    rw [List.getElem_cons_zero, List.getElem?_eq_getElem hw, k3sh_wchain_head hc']
    cases ‹List Nat› <;> simp
  | _, _, .cons _ hc', t + 1, ht => by
    simpa only [List.getElem_cons_succ, List.length_cons, Nat.add_lt_add_iff_right] using
      k3sh_wchain_next hc' t (Nat.lt_of_succ_lt_succ ht)

private theorem k3sh_collect_if_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks0 : KittenState} {alen room w0 lit : BitVec 32} {rng0 : BitVec 64}
    {J : Cont [i64, i32]} {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (halen : alen = ks0.alen) (hroom : room = ks0.acap - ks0.alen)
    (hlit : lit.toNat < 2 * ks0.nv.toNat)
    (hw0 : w0 = ks0.whead[lit.toNat]?.getD 0xFFFFFFFF#32)
    (hm0 : K3ShuffleMem E kPtr ks0 Rtail m0)
    (hJ : ∀ (rng' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → ks'.nassump = ks0.nassump →
      ks'.nv = ks0.nv → ks'.nc = ks0.nc → ks'.acap = ks0.acap → ks'.alen = ks0.alen →
      ks'.hdrTail = ks0.hdrTail →
      K3ShuffleMem E kPtr ks' Rtail m' → J (rng', lit + 1, ()) m') :
    wp Γ Q X
      (k3shCollectIfExpr (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
        (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
        (kPtr + BitVec.ofNat 64 (4 * E.oArena)) alen room w0 lit rng0 J) m0 := by
  have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  have hac32 : E.acap < 2 ^ 32 := ks_acap32 hE
  have hmc4 : 4 * E.maxCl < 2 ^ 32 := ks_maxCl_4_lt hE
  obtain ⟨chains, _, _, _, _, hwc, _⟩ := hinv0.watches
  let ws := chains[lit.toNat]?.getD []
  have hchain : KittenWChain ks0.wnext (ks0.whead[lit.toNat]?.getD 0xFFFFFFFF#32) ws :=
    (hwc lit.toNat hlit).1
  have hw_bnd : ∀ w ∈ ws, w < 2 * E.maxCl := fun w hw =>
    hsh0.wnext_len ▸ k1_wchain_lt_length hchain w hw
  have hroom_toNat : room.toNat = E.acap - ks0.alen.toNat := by
    rw [hroom, hcl0.acap_eq,
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [ks_ofNat32 hac32]; exact hcl0.alen_le)),
      ks_ofNat32 hac32]
  let wOf : Nat → BitVec 32 := fun cnt =>
    if h : cnt < ws.length then BitVec.ofNat 32 (ws[cnt]'h) else 0xFFFFFFFF#32
  refine wp_while_state (ts := [i32, i32]) (α := Nat × List (BitVec 32))
    (fun p => (wOf p.1, BitVec.ofNat 32 p.1, ()))
    (fun p => ws.length - p.1)
    (fun p mp => p.1 ≤ ws.length ∧ p.1 ≤ room.toNat ∧ p.2.length = E.acap ∧
      (∀ j < ks0.alen.toNat, p.2[j]? = ks0.arena[j]?) ∧
      (∀ t, t < p.1 → p.2[alen.toNat + t]? = some (BitVec.ofNat 32 (ws[t]?.getD 0))) ∧
      K3ShuffleMem E kPtr { ks0 with arena := p.2 } Rtail mp) ?_ ?_
  · intro Jc hJc
    exact wp_jump_state
      (proj := fun p : Nat × List (BitVec 32) => (wOf p.1, BitVec.ofNat 32 p.1, ()))
      (0, ks0.arena) (by dsimp only; rw [hw0, k3sh_wchain_head hchain]; rfl)
      (hJc (0, ks0.arena) m0 ⟨Nat.zero_le _, Nat.zero_le _, hsh0.arena_len,
        fun _ _ => rfl, fun _ ht => absurd ht (Nat.not_lt_zero _), hm0⟩)
  · rintro Jc ⟨cnt, ar⟩ mc ⟨hcnt_ws, hcnt_rm, har_len, har_old, har_ws, hmc⟩ ihc
    dsimp only at hcnt_ws hcnt_rm har_len har_old har_ws hmc ihc ⊢
    rw [Blocks.get_here]
    have hcnt_b : cnt < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hcnt_rm (hroom_toNat ▸ Nat.sub_le _ _)) hac32
    have hbcnt : (BitVec.ofNat 32 cnt).toNat = cnt := ks_ofNat32 hcnt_b
    refine wp_join0 (fun ms => ms = mc)
      (fun _ m2 hm2_eq => by
        rw [Blocks.get_here]
        refine wp_join_state (ts := [i64]) (α := BitVec 64 × KittenState) (fun s => (s.1, ()))
          (fun s ms => KittenInv E.cap P s.2 ∧ s.2.max_v = E.mv32 ∧
            s.2.nassump = ks0.nassump ∧ s.2.nv = ks0.nv ∧ s.2.nc = ks0.nc ∧
            s.2.acap = ks0.acap ∧ s.2.alen = ks0.alen ∧ s.2.hdrTail = ks0.hdrTail ∧
            K3ShuffleMem E kPtr s.2 Rtail ms)
          (fun _ ⟨rng', ks'⟩ m3 ⟨hinv', hmv', hna', hnv', hnc', hac', hal', hht', hm3⟩ => by
            rw [Blocks.get_here]
            exact ks_add32I <| head_wp_jump rfl rfl <|
              hJ rng' ks' m3 hinv' hmv' hna' hnv' hnc' hac' hal' hht' hm3)
          (fun J3 hJ3 =>
            have hskip : wp Γ Q X (.jump J3 (.var rng0, ())) m2 :=
              head_wp_jump rfl rfl <| hJ3 (rng0, { ks0 with arena := ar }) m2
                ⟨kittenInv_arena_above hinv0 (har_len.trans hsh0.arena_len.symm) har_old,
                  hmv0, rfl, rfl, rfl, rfl, rfl, rfl, hm2_eq ▸ hmc⟩
            ks_eq32I (fun hw_eq => ks_ugt32I (fun hgt => by
              have hcnt_gt1 : 1 < cnt := hbcnt ▸ hgt
              have hcnt_eq : ws.length = cnt := by
                by_cases hceq : ws.length = cnt
                · exact hceq
                · have hlt : cnt < ws.length := Nat.lt_of_le_of_ne hcnt_ws (Ne.symm hceq)
                  have hw_lt : ws[cnt]'hlt < 2 * E.maxCl := hw_bnd _ (List.getElem_mem hlt)
                  have hw_32 : ws[cnt]'hlt < 2 ^ 32 :=
                    Nat.lt_trans hw_lt (Nat.lt_of_le_of_lt
                      (Nat.mul_le_mul_right E.maxCl (by decide : 2 ≤ 4)) hmc4)
                  have hne_neg : BitVec.ofNat 32 (ws[cnt]'hlt) ≠ 0xFFFFFFFF#32 := fun h =>
                    Nat.not_lt.mpr (by decide : 4 * 32768 ≤ (0xFFFFFFFF#32).toNat) <|
                      (ks_ofNat32 hw_32 ▸ congrArg BitVec.toNat h) ▸
                        Nat.lt_of_lt_of_le hw_lt (Nat.le_trans
                          (Nat.mul_le_mul_right E.maxCl (by decide : 2 ≤ 4))
                          (Nat.mul_le_mul_left 4 (kittenSub_maxCl_bounds hE).2))
                  simp only [wOf, hlt, ↓reduceDIte] at hw_eq
                  exact absurd hw_eq hne_neg
              have hfit : alen.toNat + (BitVec.ofNat 32 cnt).toNat ≤ E.acap := by
                rw [hbcnt, halen]
                have hle := Nat.add_le_add_left (hroom_toNat ▸ hcnt_rm) ks0.alen.toNat
                rwa [Nat.add_sub_of_le hcl0.alen_le] at hle
              exact k3sh_fy_loop_wp hE hinv0 hmv0 halen hlit (hbcnt.symm ▸ hcnt_gt1)
                (hbcnt.symm ▸ hcnt_eq) hfit har_len har_old
                (fun t ht => by
                  have ht' : t < cnt := hbcnt ▸ ht
                  have hw := har_ws t ht'
                  rw [List.getElem?_eq_getElem (l := ws) (hcnt_eq.symm ▸ ht'), Option.getD_some]
                    at hw
                  exact hw)
                hchain (hm2_eq ▸ hmc)
                (fun rng' ks' m' a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
                  hJ3 (rng', ks') m' ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩))
              (fun _ => hskip)) (fun _ => hskip)))
      (fun J2 hJ2 => ks_ne32I (fun hne_bv => ks_ult32 (fun hult => by
        have hcnt_lt_rm : cnt < room.toNat := hbcnt ▸ hult
        have hcnt_lt : cnt < ws.length := by
          by_cases hlt : cnt < ws.length
          · exact hlt
          · have hneg : wOf cnt = 0xFFFFFFFF#32 := by simp only [wOf, hlt, ↓reduceDIte]
            exact absurd hneg hne_bv
        have hwn_lt : ws[cnt]'hcnt_lt < 2 * E.maxCl := hw_bnd _ (List.getElem_mem hcnt_lt)
        have h2wn_lt : 2 * ws[cnt]'hcnt_lt < 4 * E.maxCl := by
          have := Nat.mul_lt_mul_of_pos_left hwn_lt (by decide : 0 < 2)
          rwa [← Nat.mul_assoc] at this
        have hw_nat : (wOf cnt).toNat = ws[cnt]'hcnt_lt := by
          simp only [wOf, hcnt_lt, ↓reduceDIte]
          exact ks_ofNat32 (Nat.lt_trans hwn_lt (Nat.lt_of_le_of_lt
            (Nat.mul_le_mul_right E.maxCl (by decide : 2 ≤ 4)) hmc4))
        have hw_shl : (wOf cnt <<< (1 : Nat)).toNat = 2 * ws[cnt]'hcnt_lt := by
          rw [ks_shl1_32, hw_nat]; rw [hw_nat]; exact Nat.lt_trans h2wn_lt hmc4
        have har_lt : alen.toNat + cnt < E.acap := by
          rw [halen]
          have := Nat.add_lt_add_left (hroom_toNat ▸ hcnt_lt_rm) ks0.alen.toNat
          rwa [Nat.add_sub_of_le hcl0.alen_le] at this
        have har_add : (alen + BitVec.ofNat 32 cnt).toNat = alen.toNat + cnt := by
          rw [BitVec.toNat_add, hbcnt, Nat.mod_eq_of_lt (Nat.lt_trans har_lt hac32)]
        have hwl_len : (kittenInterleave ks0.wnext ks0.wblit).length = 4 * E.maxCl := by
          rw [kittenInterleave_length (hsh0.wnext_len.trans hsh0.wblit_len.symm), hsh0.wnext_len,
            ← Nat.mul_assoc]
        have hwn_ex : (kittenInterleave ks0.wnext ks0.wblit)[2 * ws[cnt]'hcnt_lt]'(hwl_len.symm ▸
            h2wn_lt) = wOf (cnt + 1) := by
          rw [kittenInterleave_getElem_even (hsh0.wnext_len.trans hsh0.wblit_len.symm)
            (hsh0.wnext_len.symm ▸ hwn_lt)]
          have hn := k3sh_wchain_next hchain cnt hcnt_lt
          rw [List.getElem?_eq_getElem (hsh0.wnext_len.symm ▸ hwn_lt), Option.some.injEq] at hn
          exact hn
        have hcnt1_lt : cnt + 1 < 2 ^ 32 :=
          Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (hroom_toNat ▸ hcnt_lt_rm))
            (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hac32)
        refine ks_add32V <| ks_st_arena har_add (har_len.symm ▸ har_lt) hmc fun m1 hm1 =>
          ks_add32I <| ks_shl32I (n := 1) (by decide) <|
          ks_ld_wlink hw_shl (hwl_len.symm ▸ h2wn_lt) hm1 <| head_wp_jump rfl rfl <| by
            dsimp only [vals, Arg.val]
            rw [hwn_ex, ks_ofNat32_add1 hcnt1_lt]
            refine ihc (cnt + 1, ar.set (alen.toNat + cnt) (wOf cnt)) m1
              (Nat.sub_lt_sub_left hcnt_lt (Nat.lt_succ_self cnt))
              ⟨Nat.succ_le_of_lt hcnt_lt, Nat.succ_le_of_lt hcnt_lt_rm,
                by rw [List.length_set, har_len], fun j hj => ?_, fun t ht => ?_, hm1⟩
            · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (halen ▸ hj)
                (Nat.le_add_right _ _)))]
              exact har_old j hj
            · by_cases htc : t = cnt
              · subst htc
                rw [List.getElem?_set_self (har_len.symm ▸ har_lt),
                  List.getElem?_eq_getElem hcnt_lt, Option.getD_some]
                simp only [wOf, hcnt_lt, ↓reduceDIte]
              · rw [List.getElem?_set_ne (fun h => htc (Nat.add_left_cancel h).symm)]
                exact har_ws t (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ht) htc))
        (fun _ => head_wp_jump rfl rfl (hJ2 mc rfl)))
        (fun _ => head_wp_jump rfl rfl (hJ2 mc rfl)))

private theorem k3sh_watches_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks0 : KittenState} {alen room nl : BitVec 32} {rng0 : BitVec 64}
    {rest : Val i64 → Expr Val Cont []} {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (halen : alen = ks0.alen) (hroom : room = ks0.acap - ks0.alen) (hnl : nl = 2#32 * ks0.nv)
    (hm0 : K3ShuffleMem E kPtr ks0 Rtail m0)
    (hRest : ∀ (rng : BitVec 64) (ks : KittenState) (m : Mem 64),
      KittenInv E.cap P ks → ks.max_v = E.mv32 → ks.nassump = ks0.nassump →
      ks.nv = ks0.nv → ks.nc = ks0.nc → ks.acap = ks0.acap → ks.alen = ks0.alen →
      ks.hdrTail = ks0.hdrTail →
      K3ShuffleMem E kPtr ks Rtail m → wp Γ Q X (rest rng) m) :
    wp Γ Q X
      (k3shWatchesLoopExpr (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
        (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
        (kPtr + BitVec.ofNat 64 (4 * E.oArena)) alen room nl rng0 rest) m0 := by
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  have hnl_toNat : nl.toNat = 2 * ks0.nv.toNat := by
    rw [hnl, BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcl0.nv_le) (ks_effV_2_lt hE))]
  refine wp_while_state (ts := [i64, i32]) (α := BitVec 64 × Nat × KittenState)
    (fun p => (p.1, BitVec.ofNat 32 p.2.1, ()))
    (fun p => nl.toNat - p.2.1)
    (fun p mp => p.2.1 ≤ nl.toNat ∧ KittenInv E.cap P p.2.2 ∧ p.2.2.max_v = E.mv32 ∧
      p.2.2.nassump = ks0.nassump ∧ p.2.2.nv = ks0.nv ∧ p.2.2.nc = ks0.nc ∧
      p.2.2.acap = ks0.acap ∧ p.2.2.alen = ks0.alen ∧ p.2.2.hdrTail = ks0.hdrTail ∧
      K3ShuffleMem E kPtr p.2.2 Rtail mp) ?_ ?_
  · intro Jc hJc
    exact wp_jump_state
      (proj := fun p : BitVec 64 × Nat × KittenState => (p.1, BitVec.ofNat 32 p.2.1, ()))
      (rng0, 0, ks0) rfl
      (hJc (rng0, 0, ks0) m0 ⟨Nat.zero_le _, hinv0, hmv0, rfl, rfl, rfl, rfl, rfl, rfl, hm0⟩)
  · rintro Jc ⟨rng, lit, ks⟩ mc ⟨hlit_le, hinv, hmv, hna, hnv, hnc, hac, hal, hht, hmc⟩ ihc
    dsimp only at hlit_le hinv hmv hna hnv hnc hac hal hht hmc ihc ⊢
    rw [Blocks.get_here]
    have hblit : (BitVec.ofNat 32 lit).toNat = lit :=
      ks_ofNat32 (Nat.lt_of_le_of_lt hlit_le nl.isLt)
    refine ks_ult32 (fun hlt0 => ?_)
      (fun _ => hRest rng ks mc hinv hmv hna hnv hnc hac hal hht hmc)
    have hlt : lit < nl.toNat := hblit ▸ hlt0
    have hsh := kittenInv_shapes_at hE hinv hmv
    have hcl := kittenInv_clauses_at hE hinv hmv
    have hwh_lt : lit < ks.whead.length :=
      hsh.whead_len.symm ▸ Nat.lt_of_lt_of_le (hnl_toNat ▸ hlt)
        (Nat.mul_le_mul_left 2 (hnv ▸ hcl.nv_le))
    refine ks_ld_whead hblit hwh_lt hmc <|
      k3sh_collect_if_wp hE hinv hmv (halen.trans hal.symm) (by rw [hac, hal]; exact hroom)
        (by rw [hblit, hnv, ← hnl_toNat]; exact hlt)
        (by rw [hblit, List.getElem?_eq_getElem hwh_lt, Option.getD_some]) hmc
        fun rng' ks' m' a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
          dsimp only
          rw [ks_ofNat32_add1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) nl.isLt)]
          exact ihc (rng', lit + 1, ks') m' (Nat.sub_lt_sub_left hlt (Nat.lt_succ_self lit))
            ⟨Nat.succ_le_of_lt hlt, a1, a2, a3.trans hna, a4.trans hnv, a5.trans hnc,
              a6.trans hac, a7.trans hal, a8.trans hht, a9⟩

private theorem k3sh_qlink_next_wp {Γ : Env} {Q : Post []} {X : XPost} {E : KittenSub}
    {kPtr : BitVec 64} {ks : KittenState} {c val nv : BitVec 32} {J : Cont []}
    {Rtail : Mem 64 → Prop} {m0 : Mem 64} (hm0 : K3ShuffleMem E kPtr ks Rtail m0)
    (hht : ks.hdrTail.length = 7) (hqn : ks.qnext.length = E.effV) (hnv_eff : nv.toNat ≤ E.effV)
    (hJ : ∀ qf' qn' m', qn'.length = E.effV →
      K3ShuffleMem E kPtr { ks with qfirst := qf', qnext := qn' } Rtail m' → J () m') :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var c, .var nv, ())) fun p =>
      .jnz (.var p.1)
        (.let_ (Op.mk (.zext 32 64) (.var c, ())) fun p =>
        .let_ (Op.mk (.mul i64) (.var p.1, .imm 4#64, ())) fun p =>
        .let_ (Op.mk (.add i64) (.var (kPtr + BitVec.ofNat 64 (4 * E.oQNext)), .var p.1, ()))
          fun p => .store (t := i32) (.var val) (.var p.1) (.jump J ()))
        (.let_ (Op.mk (.zext 32 64) (.imm 7#32, ())) fun p =>
        .let_ (Op.mk (.mul i64) (.var p.1, .imm 4#64, ())) fun p =>
        .let_ (Op.mk (.add i64) (.var kPtr, .var p.1, ())) fun p =>
        .store (t := i32) (.var val) (.var p.1) (.jump J ()))) m0 :=
  ks_ult32
    (fun hlt => ks_st_qnext rfl (hqn.symm ▸ Nat.lt_of_lt_of_le hlt hnv_eff) hm0 fun m' hm' =>
      head_wp_jump rfl rfl <| hJ ks.qfirst (ks.qnext.set c.toNat val) m'
        (by rw [List.length_set, hqn]) hm')
    (fun _ => ks_st_hdr rfl ((kittenHdrWords_length hht).symm ▸ (by decide : 7 < 32))
      (k3sh_hdr_set_qfirst ks val) hm0 (fun _ hm' => hm') fun m' hm' =>
      head_wp_jump rfl rfl <| hJ val ks.qnext m' hqn hm')

private theorem k3sh_qlink_prev_wp {Γ : Env} {Q : Post []} {X : XPost} {E : KittenSub}
    {kPtr : BitVec 64} {ks : KittenState} {c val nv : BitVec 32} {J : Cont []}
    {Rtail : Mem 64 → Prop} {m0 : Mem 64} (hm0 : K3ShuffleMem E kPtr ks Rtail m0)
    (hht : ks.hdrTail.length = 7) (hqp : ks.qprev.length = E.effV) (hnv_eff : nv.toNat ≤ E.effV)
    (hJ : ∀ ql' qp' m', qp'.length = E.effV →
      K3ShuffleMem E kPtr { ks with qlast := ql', qprev := qp' } Rtail m' → J () m') :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var c, .var nv, ())) fun p =>
      .jnz (.var p.1)
        (.let_ (Op.mk (.zext 32 64) (.var c, ())) fun p =>
        .let_ (Op.mk (.mul i64) (.var p.1, .imm 4#64, ())) fun p =>
        .let_ (Op.mk (.add i64) (.var (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)), .var p.1, ()))
          fun p => .store (t := i32) (.var val) (.var p.1) (.jump J ()))
        (.let_ (Op.mk (.zext 32 64) (.imm 8#32, ())) fun p =>
        .let_ (Op.mk (.mul i64) (.var p.1, .imm 4#64, ())) fun p =>
        .let_ (Op.mk (.add i64) (.var kPtr, .var p.1, ())) fun p =>
        .store (t := i32) (.var val) (.var p.1) (.jump J ()))) m0 :=
  ks_ult32
    (fun hlt => ks_st_qprev rfl (hqp.symm ▸ Nat.lt_of_lt_of_le hlt hnv_eff) hm0 fun m' hm' =>
      head_wp_jump rfl rfl <| hJ ks.qlast (ks.qprev.set c.toNat val) m'
        (by rw [List.length_set, hqp]) hm')
    (fun _ => ks_st_hdr rfl ((kittenHdrWords_length hht).symm ▸ (by decide : 8 < 32))
      (k3sh_hdr_set_qlast ks val) hm0 (fun _ hm' => hm') fun m' hm' =>
      head_wp_jump rfl rfl <| hJ val ks.qprev m' hqp hm')

private theorem k3sh_qtail_step_wp {Γ : Env} {Q : Post []} {X : XPost} {E : KittenSub}
    {kPtr : BitVec 64} {ks : KittenState} {idx qs : BitVec 32} {rng1 : BitVec 64}
    {J : Cont [i64, i32]} {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hm0 : K3ShuffleMem E kPtr ks Rtail m0) (hht : ks.hdrTail.length = 7)
    (hidx_qst : idx.toNat < ks.qstampArr.length)
    (hJ : ∀ m', K3ShuffleMem E kPtr
        { ks with
          qlast := idx, qstamp := ks.qstamp + 1,
          qstampArr := ks.qstampArr.set idx.toNat (ks.qstamp + 1) } Rtail m' →
      J (rng1, qs + 1, ()) m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.imm 8#32, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4#64, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var kPtr, .var p2.1, ())) fun p3 =>
      .store (t := i32) (.var idx) (.var p3.1) (
      .let_ (Op.mk (.zext 32 64) (.imm 10#32, ())) fun p4 =>
      .let_ (Op.mk (.mul i64) (.var p4.1, .imm 4#64, ())) fun p5 =>
      .let_ (Op.mk (.add i64) (.var kPtr, .var p5.1, ())) fun p6 =>
      .load i32 (.var p6.1) fun ld =>
      .let_ (Op.mk (.add i32) (.var ld, .imm 1#32, ())) fun p7 =>
      .let_ (Op.mk (.zext 32 64) (.imm 10#32, ())) fun p8 =>
      .let_ (Op.mk (.mul i64) (.var p8.1, .imm 4#64, ())) fun p9 =>
      .let_ (Op.mk (.add i64) (.var kPtr, .var p9.1, ())) fun p10 =>
      .store (.var p7.1) (.var p10.1) (
      .let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p11 =>
      .let_ (Op.mk (.mul i64) (.var p11.1, .imm 4#64, ())) fun p12 =>
      .let_ (Op.mk (.add i64) (.var (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)), .var p12.1, ()))
        fun p13 =>
      .store (.var p7.1) (.var p13.1) (
      .let_ (Op.mk (.add i32) (.var qs, .imm 1#32, ())) fun p =>
      .jump J (.var rng1, .var p.1, ()))))) m0 := by
  have hkh := kittenHdrWords_length hht
  refine ks_st_hdr (n := 8) rfl (hkh.symm ▸ (of_decide_eq_true rfl : 8 < 32))
    (k3sh_hdr_set_qlast ks idx) hm0 (fun _ h => h) fun m1 hm1 =>
    ks_ld_hdr (n := 10) rfl (hkh.symm ▸ (of_decide_eq_true rfl : 10 < 32)) hm1 <| ks_add32I ?_
  dsimp only
  rw [show (kittenHdrWords { ks with qlast := idx })[10]'(hkh.symm ▸
    (of_decide_eq_true rfl : 10 < 32)) = ks.qstamp from rfl]
  exact ks_st_hdr (n := 10) (ks' := { ks with qlast := idx, qstamp := ks.qstamp + 1 }) rfl
    (hkh.symm ▸ (of_decide_eq_true rfl : 10 < 32))
    (k3sh_hdr_set_qstamp { ks with qlast := idx } (ks.qstamp + 1)) hm1 (fun _ h => h) fun m2 hm2 =>
    ks_st_qstamp (ks := { ks with qlast := idx, qstamp := ks.qstamp + 1 }) rfl hidx_qst hm2
      fun m3 hm3 => ks_add32I <| head_wp_jump rfl rfl <| hJ m3 hm3

private theorem k3sh_queue_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks0 : KittenState} {nv : BitVec 32} {seed : BitVec 64}
    {rest : Val i64 → Expr Val Cont []} {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32) (hnv0 : nv = ks0.nv)
    (hm0 : K3ShuffleMem E kPtr ks0 Rtail m0)
    (hRest : ∀ (rng : BitVec 64) (ks : KittenState) (m : Mem 64),
      KittenInv E.cap P ks → ks.max_v = E.mv32 → ks.nassump = ks0.nassump →
      ks.nv = ks0.nv → ks.nc = ks0.nc → ks.acap = ks0.acap → ks.alen = ks0.alen →
      ks.hdrTail = ks0.hdrTail →
      K3ShuffleMem E kPtr ks Rtail m → wp Γ Q X (rest rng) m) :
    wp Γ Q X
      (k3shQueueLoopExpr kPtr (kPtr + BitVec.ofNat 64 (4 * E.oQPrev))
        (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp))
        nv seed rest) m0 := by
  refine wp_while_state (ts := [i64, i32]) (α := BitVec 64 × Nat × KittenState)
    (fun p => (p.1, BitVec.ofNat 32 p.2.1, ()))
    (fun p => ks0.nv.toNat - p.2.1)
    (fun p mp => p.2.1 ≤ ks0.nv.toNat ∧ KittenInv E.cap P p.2.2 ∧ p.2.2.max_v = E.mv32 ∧
      p.2.2.nassump = ks0.nassump ∧ p.2.2.nv = ks0.nv ∧ p.2.2.nc = ks0.nc ∧
      p.2.2.acap = ks0.acap ∧ p.2.2.alen = ks0.alen ∧ p.2.2.hdrTail = ks0.hdrTail ∧
      K3ShuffleMem E kPtr p.2.2 Rtail mp) ?_ ?_
  · intro Jc hJc
    exact wp_jump_state
      (proj := fun p : BitVec 64 × Nat × KittenState => (p.1, BitVec.ofNat 32 p.2.1, ()))
      (seed, 0, ks0) rfl
      (hJc (seed, 0, ks0) m0 ⟨Nat.zero_le _, hinv0, hmv0, rfl, rfl, rfl, rfl, rfl, rfl, hm0⟩)
  · rintro Jc ⟨rng, qs, ks⟩ mc ⟨hqs_le, hinv, hmv, hna, hnv, hnc, hac, hal, hht, hmc⟩ ihc
    dsimp only at hqs_le hinv hmv hna hnv hnc hac hal hht hmc ihc ⊢
    rw [Blocks.get_here]
    have hbqs : (BitVec.ofNat 32 qs).toNat = qs :=
      ks_ofNat32 (Nat.lt_of_le_of_lt hqs_le ks0.nv.isLt)
    refine ks_ult32 (fun hlt0 => ?_)
      (fun _ => hRest rng ks mc hinv hmv hna hnv hnc hac hal hht hmc)
    have hqs_lt : qs < ks0.nv.toNat := hnv0 ▸ hbqs ▸ hlt0
    have hsh := kittenInv_shapes_at hE hinv hmv
    have hcl := kittenInv_clauses_at hE hinv hmv
    have hnv_pos : 0 < nv.toNat := hnv0.symm ▸ Nat.lt_of_le_of_lt (Nat.zero_le qs) hqs_lt
    have hnv_eff : nv.toNat ≤ E.effV := hnv0.symm ▸ hnv ▸ hcl.nv_le
    refine k3sh_wp_rng_step rng nv
      (k3shQueueBodyExpr kPtr (kPtr + BitVec.ofNat 64 (4 * E.oQPrev))
        (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp))
        nv (BitVec.ofNat 32 qs) Jc) ?_
    dsimp only [k3shQueueBodyExpr]
    let rng1 := rng * 6364136223846793005#64 + 1442695040888963407#64
    let idx := ((BitVec.setWidth 64 nv * (rng1 >>> (32 : Nat))) >>> (32 : Nat)).setWidth 32
    have hidx_eff : idx.toNat < E.effV := Nat.lt_of_lt_of_le (k3_rng_idx_lt hnv_pos rng1) hnv_eff
    refine ks_ld_qprev rfl (hsh.qprev_len.symm ▸ hidx_eff) hmc <|
      ks_ld_qnext rfl (hsh.qnext_len.symm ▸ hidx_eff) hmc <|
      wp_join_state (ts := []) (α := BitVec 32 × List (BitVec 32)) (fun _ => ())
        (fun p ms => p.2.length = E.effV ∧
          K3ShuffleMem E kPtr { ks with qfirst := p.1, qnext := p.2 } Rtail ms)
        (fun _ ⟨qf1, qn1⟩ m1 ⟨hqn1, hm1⟩ => by
          dsimp only at hqn1 hm1; rw [Blocks.get_here]
          refine wp_join_state (ts := []) (α := BitVec 32 × List (BitVec 32)) (fun _ => ())
            (fun p ms => p.2.length = E.effV ∧
              K3ShuffleMem E kPtr
                { ks with qfirst := qf1, qlast := p.1, qprev := p.2, qnext := qn1 } Rtail ms)
            (fun _ ⟨ql2, qp2⟩ m2 ⟨hqp2, hm2⟩ => by
              dsimp only at hqp2 hm2; rw [Blocks.get_here]
              have hkh2 : (kittenHdrWords
                  { ks with qfirst := qf1, qlast := ql2, qprev := qp2, qnext := qn1 }).length =
                  32 := kittenHdrWords_length hsh.hdrTail_len
              refine ks_ld_hdr rfl (hkh2.symm ▸ (by decide : 8 < 32)) hm2 <|
                ks_st_qprev rfl (hqp2.symm ▸ hidx_eff) hm2 fun ma hma =>
                ks_st_qnext rfl (hqn1.symm ▸ hidx_eff) hma fun mb hmb => ?_
              let qp3 := qp2.set idx.toNat ql2
              let qn3 := qn1.set idx.toNat 0xFFFFFFFF#32
              have hqp3 : qp3.length = E.effV := by rw [List.length_set, hqp2]
              have hqn3 : qn3.length = E.effV := by rw [List.length_set, hqn1]
              refine wp_join_state (ts := []) (α := BitVec 32 × List (BitVec 32)) (fun _ => ())
                (fun p ms => p.2.length = E.effV ∧
                  K3ShuffleMem E kPtr
                    { ks with qfirst := p.1, qlast := ql2, qprev := qp3, qnext := p.2 } Rtail ms)
                (fun _ ⟨qf4, qn4⟩ m4 ⟨hqn4, hm4⟩ => by
                  dsimp only at hqn4 hm4; rw [Blocks.get_here]
                  refine k3sh_qtail_step_wp hm4 hsh.hdrTail_len
                    (hsh.qstampArr_len.symm ▸ hidx_eff) fun m5 hm5 => ?_
                  dsimp only
                  rw [ks_ofNat32_add1
                    (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hqs_lt) ks0.nv.isLt)]
                  exact ihc (rng1, qs + 1, _) m5
                    (Nat.sub_lt_sub_left hqs_lt (Nat.lt_succ_self qs))
                    ⟨Nat.succ_le_of_lt hqs_lt,
                      k3_queue_preserves_inv hE hinv hmv hqp3 hqn4
                        (by rw [List.length_set, hsh.qstampArr_len]),
                      hmv, hna, hnv, hnc, hac, hal, hht, hm5⟩)
                (fun J3 hJ3 => k3sh_qlink_next_wp
                  (ks := { ks with qfirst := qf1, qlast := ql2, qprev := qp3, qnext := qn3 })
                  hmb hsh.hdrTail_len hqn3 hnv_eff
                  fun qf4 qn4 m4 hqn4 hm4 => hJ3 (qf4, qn4) m4 ⟨hqn4, hm4⟩))
            (fun J2 hJ2 => k3sh_qlink_prev_wp hm1 hsh.hdrTail_len hsh.qprev_len hnv_eff
              fun ql2 qp2 m2 hqp2 hm2 => hJ2 (ql2, qp2) m2 ⟨hqp2, hm2⟩))
        (fun J1 hJ1 => k3sh_qlink_next_wp hmc hsh.hdrTail_len hsh.qnext_len hnv_eff
          fun qf1 qn1 m1 hqn1 hm1 => hJ1 (qf1, qn1) m1 ⟨hqn1, hm1⟩)

public theorem kitten_shuffle_clauses_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec) :
    ∀ args m Q X, kittenShuffleClausesSpec args m Q X →
      Func.wp Γ kitten_shuffle_clauses_body args m Q X := by
  rintro ⟨hp, seed, ⟨⟩⟩ m0 Q X ⟨P, h, scr, R, hpre, hm0, hQ⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  let ks0 := kittenStateOfScratch L scr
  let E := kittenSubOf L ks0.max_v.toNat
  let kPtr := L.kPtr h.scratch_buf
  have hL : L.Valid := kittenLayoutOfCap_valid hpre.scr_ge hpre.scratch_cap_lt
  have hE : E.Valid := kittenSubOf_valid hL ks0.max_v.toNat
  have hinv : KittenInv E.cap P ks0 := (kittenSubOf_cap L ks0.max_v.toNat).symm ▸ hpre.inv
  have hmv : ks0.max_v = E.mv32 := BitVec.eq_of_toNat_eq <| by
    rw [kittenSub_mv32_toNat hE]; exact (kittenSubOf_effV hpre.inv.heff).symm
  have hmv_eq : BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)) = L.mv32 :=
    kittenHdr_mv32_eq hpre.scr_ge
  let Rtail := Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)
  have hm1 : K3ShuffleMem E kPtr ks0 Rtail m0 := k3sh_mem_in hpre hm0
  have hm0_hdr : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf scr ⋆ R)) m0 :=
    sep_assoc (Eq (h.At hp)) _ R ▸ hm0
  have hsh0 := kittenInv_shapes_at hE hinv hmv
  have hcl0 := kittenInv_clauses_at hE hinv hmv
  have hkh0 : (kittenHdrWords ks0).length = 32 := kittenHdrWords_length hsh0.hdrTail_len
  refine ks_func_wp rfl <| ks_ld_fhdr (by decide) h.slice_scratch_cap hm0_hdr <|
    head_wp_call (vs := (h.scratch_cap, ())) rfl <| hMaxV _ _ _ _ <| ks_t32 <| ks_eq32I
      (fun hz => by
        rw [hmv_eq] at hz
        have h0 := congrArg BitVec.toNat hz
        rw [kittenLayout_mv32_toNat hL] at h0
        exact absurd h0 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 512) hL.1)))
      (fun _ => by
        dsimp only; rw [hmv_eq]
        refine ks_ld_fhdr (by decide) h.slice_scratch_buf hm0_hdr <|
          ks_shl32I (n := 1) (by decide) <| ks_add32L <| ks_ptr_step ?_
        have hkPtr_eq : h.scratch_buf +
            BitVec.setWidth 64 (1280 + L.mv32 <<< (1 : Nat)) * 4 = kPtr :=
          k1_flip_kPtr_eq_c0 L hL h.scratch_buf
        dsimp only; rw [hkPtr_eq]
        refine ks_ld_hdr (n := 21) rfl (hkh0.symm ▸ (of_decide_eq_true rfl : 21 < 32)) hm1 <|
          ks_ld_hdr (n := 23) rfl (hkh0.symm ▸ (of_decide_eq_true rfl : 23 < 32)) hm1 <|
          ks_ld_hdr (n := 0) rfl (hkh0.symm ▸ (of_decide_eq_true rfl : 0 < 32)) hm1 <| ks_eq32I
            (fun _ => head_wp_ret rfl <|
              k3sh_post_finish hpre hQ ks0 m0 hinv hmv hpre.nassump_zero rfl rfl rfl hm1)
            (fun _ => by
              have h21 : (kittenHdrWords ks0)[21]'(hkh0.symm ▸ (of_decide_eq_true rfl : 21 < 32)) =
                  E.mv32 := by rw [← hmv]; rfl
              have h23 : (kittenHdrWords ks0)[23]'(hkh0.symm ▸ (of_decide_eq_true rfl : 23 < 32)) =
                  E.mc32 := hcl0.max_cl_eq
              have h0 : (kittenHdrWords ks0)[0]'(hkh0.symm ▸ (of_decide_eq_true rfl : 0 < 32)) =
                  ks0.nv := rfl
              rw [h21, h23, h0]
              refine ks_mul32L <| ks_add32L <| ks_ptr_step <|
                ks_mul32L <| ks_add32L <| ks_ptr_step <|
                ks_mul32L <| ks_add32L <| ks_ptr_step <|
                ks_mul32L <| ks_add32L <| ks_shr32I (n := 1) (by decide) <| ks_add32V <|
                ks_ptr_step <| ks_shl32I (n := 1) (by decide) <| ks_ptr_step <|
                ks_shl32I (n := 2) (by decide) <| ks_ptr_step <|
                ks_ptr_step <| ks_ptr_step <| ks_ptr_step <|
                ks_shl32I (n := 1) (by decide) <| ks_ptr_step <|
                ks_ptr_step <| ks_mul32L <| ks_ptr_step ?_
              dsimp only
              simp only [k1_ptr_qprev kPtr hE, k1_ptr_qnext kPtr hE, k1_ptr_qstamp kPtr hE,
                k1_ptr_whead kPtr hE, k1_ptr_wlink_step kPtr hE, k1_ptr_cloff_step kPtr hE,
                k1_ptr_clsz_step kPtr hE, k1_ptr_units_step kPtr hE, k1_ptr_arena_step kPtr hE]
              simp only [k1_ptr_wtail_step kPtr hE]
              let restW : Val i64 → Expr Val Cont [] := fun rngW =>
                .let_ (Op.mk (.zext 32 64) (.imm 29, ())) fun p1 =>
                .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
                .let_ (Op.mk (.add i64) (.var kPtr, .var p2.1, ())) fun p3 =>
                .load i32 (.var p3.1) fun ld =>
                k3shUnitsLoopExpr (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ld rngW
              let restQ : Val i64 → Expr Val Cont [] := fun rngQ =>
                .let_ (Op.mk (.zext 32 64) (.imm 9, ())) fun p1 =>
                .let_ (Op.mk (.mul i64) (.var p1.1, .imm 4, ())) fun p2 =>
                .let_ (Op.mk (.add i64) (.var kPtr, .var p2.1, ())) fun p3 =>
                .let_ (Op.mk (.zext 32 64) (.imm 8, ())) fun p4 =>
                .let_ (Op.mk (.mul i64) (.var p4.1, .imm 4, ())) fun p5 =>
                .let_ (Op.mk (.add i64) (.var kPtr, .var p5.1, ())) fun p6 =>
                .load i32 (.var p6.1) fun ld => .store (.var ld) (.var p3.1) (
                .let_ (Op.mk (.zext 32 64) (.imm 13, ())) fun p7 =>
                .let_ (Op.mk (.mul i64) (.var p7.1, .imm 4, ())) fun p8 =>
                .let_ (Op.mk (.add i64) (.var kPtr, .var p8.1, ())) fun p9 =>
                .load i32 (.var p9.1) fun ld =>
                .let_ (Op.mk (.zext 32 64) (.imm 14, ())) fun p10 =>
                .let_ (Op.mk (.mul i64) (.var p10.1, .imm 4, ())) fun p11 =>
                .let_ (Op.mk (.add i64) (.var kPtr, .var p11.1, ())) fun p12 =>
                .load i32 (.var p12.1) fun ld1 =>
                .let_ (Op.mk (.sub i32) (.var ld1, .var ld, ())) fun p13 =>
                .let_ (Op.mk (.shl i32) (.var ks0.nv, .imm 1, ())) fun p14 =>
                k3shWatchesLoopExpr (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
                  (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
                  (kPtr + BitVec.ofNat 64 (4 * E.oWTail))
                  (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ld p13.1 p14.1 rngQ restW)
              change wp Γ Q X (k3shQueueLoopExpr kPtr
                (kPtr + BitVec.ofNat 64 (4 * E.oQPrev))
                (kPtr + BitVec.ofNat 64 (4 * E.oQNext))
                (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks0.nv seed restQ) m0
              refine k3sh_queue_loop_wp hE hinv hmv rfl hm1
                fun rng1 ks1 m1 hinv1 hmv1 hna1 hnv1 hnc1 hac1 _ _ hm_q => ?_
              dsimp only [restQ]
              have hsh1 := kittenInv_shapes_at hE hinv1 hmv1
              have hkh1 := kittenHdrWords_length hsh1.hdrTail_len
              have hinv1' : KittenInv E.cap P { ks1 with qsearch := ks1.qlast } :=
                k3_queue_preserves_inv hE hinv1 hmv1 hsh1.qprev_len hsh1.qnext_len
                  hsh1.qstampArr_len
              refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
                ks_ld_hdr (n := 8) rfl (hkh1.symm ▸ (by decide : 8 < 32)) hm_q <|
                wp_store_array (t := i32) (by decide) (ks_addr4 (n := 9) rfl)
                  (hkh1.symm ▸ (by decide : 9 < 32)) hm_q fun m2 hm2 => ?_
              have hq9 : (kittenHdrWords ks1).set 9
                  ((kittenHdrWords ks1)[8]'(hkh1.symm ▸ (by decide : 8 < 32))) =
                  kittenHdrWords { ks1 with qsearch := ks1.qlast } :=
                k3sh_hdr_set_qsearch ks1 ks1.qlast
              have hm2' : K3ShuffleMem E kPtr { ks1 with qsearch := ks1.qlast } Rtail m2 := by
                dsimp only [K3ShuffleMem, Arg.val] at hm2 ⊢; rw [hq9] at hm2; exact hm2
              have hkh2 := kittenHdrWords_length hsh1.hdrTail_len
              refine ks_ld_hdr (n := 13) rfl (hkh2.symm ▸ (by decide : 13 < 32)) hm2' <|
                ks_ld_hdr (n := 14) rfl (hkh2.symm ▸ (by decide : 14 < 32)) hm2' <|
                ks_sub32V <| ks_shl32I (n := 1) (by decide) ?_
              have hcl1 := kittenInv_clauses_at hE hinv1 hmv1
              have hnv_le0 : ks0.nv.toNat ≤ E.effV := hnv1 ▸ hcl1.nv_le
              have hshl1 : (ks0.nv <<< (1 : Nat)) = 2#32 * ks0.nv := BitVec.eq_of_toNat_eq <| by
                have h2lt := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnv_le0) (ks_effV_2_lt hE)
                rw [ks_shl1_32 h2lt, BitVec.toNat_mul, show (2#32 : BitVec 32).toNat = 2 from rfl,
                  Nat.mod_eq_of_lt h2lt]
              dsimp only; rw [hshl1]
              refine k3sh_watches_loop_wp hE hinv1' hmv1 rfl rfl
                (congrArg (2#32 * ·) hnv1.symm) hm2'
                fun rng2 ks3 m3 hinv3 hmv3 hna3 hnv3 hnc3 hac3 _ _ hm_w => ?_
              have hsh3 := kittenInv_shapes_at hE hinv3 hmv3
              have hkh3 := kittenHdrWords_length hsh3.hdrTail_len
              have h3_29 : (kittenHdrWords ks3)[29]'(hkh3.symm ▸ (by decide : 29 < 32)) =
                  ks3.hdrTail[4]?.getD 0#32 :=
                Option.some.inj ((List.getElem?_eq_getElem (hkh3.symm ▸ (by decide))).symm.trans
                  (k3sh_hdr_29 ks3 hsh3.hdrTail_len))
              dsimp only [restW]
              refine ks_ld_hdr (n := 29) rfl (hkh3.symm ▸ (by decide : 29 < 32)) hm_w ?_
              rw [h3_29]
              exact k3sh_units_loop_wp hE hinv3 hmv3 hm_w
                fun ks4 m4 hinv4 hmv4 hna4 hnv4 hnc4 hac4 _ hm_u =>
                  k3sh_post_finish hpre hQ ks4 m4 hinv4 hmv4
                    (by rw [hna4, hna3, hna1]; exact hpre.nassump_zero)
                    (hnv4.trans (hnv3.trans hnv1)) (hnc4.trans (hnc3.trans hnc1))
                    (hac4.trans (hac3.trans hac1)) hm_u))

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
