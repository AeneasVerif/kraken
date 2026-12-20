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
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Proof of `kitten_shrink_to_clausal_core` (`Proofs.Kitten.kitten_shrink_to_clausal_core`)

Proves `Func.wp Γ kitten_shrink_to_clausal_core_body` against `kittenShrinkToClausalCoreSpec`
via direct `O(1)` `FC.Head` steps (`0` `Proof.*` imports, `0` `public section`, `<= 100` cols).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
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
private theorem ks_add32 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem ks_add32_1 {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 := ks_add32 (b := 1#32) h
private theorem ks_ofNat32_add1 {n : Nat} (h : n + 1 < 2 ^ 32) :
    BitVec.ofNat 32 n + 1 = BitVec.ofNat 32 (n + 1) :=
  BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_add, ks_ofNat32 (Nat.lt_of_succ_lt h), ks_ofNat32 h,
      show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem ks_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]
private theorem ks_addr1 {b : BitVec 64} {idx : BitVec 32} {n : Nat} (hn : idx.toNat = n) :
    b + idx.setWidth 64 = b + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [ks_z64, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul, hn,
      Nat.mod_eq_of_lt (hn ▸ Nat.lt_trans idx.isLt (by decide))]
private theorem ks_acap32 {E : KittenSub} (hE : E.Valid) : E.acap < 2 ^ 32 := by
  have hb := (kittenSub_acap_bounds hE).2
  unfold dimacsBound at hb; exact Nat.lt_trans hb (by decide)
private theorem ks_effV_2_lt {E : KittenSub} (hE : E.Valid) : 2 * E.effV < 2 ^ 31 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (kittenSub_effV_bounds hE).2.1) (by decide)
private theorem ks_bv32_zero_of_lt2_ne1 {x : BitVec 32} (h1 : x ≠ 1#32) (h2 : x.toNat < 2) :
    x = 0#32 :=
  BitVec.eq_of_toNat_eq <| (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2)).elim Nat.lt_one_iff.mp
    fun he => absurd (BitVec.eq_of_toNat_eq he) h1

private theorem k3s_ptr_cloff (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64
        ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 + (E.mv32 >>> (1 : Nat)) +
          (E.mc32 <<< (2 : Nat))) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) := by
  have hv := (kittenSub_effV_bounds hE).2.1; have hm := (kittenSub_maxCl_bounds hE).2
  have hmv := kittenSub_mv32_toNat hE; have hmc := kittenSub_mc32_toNat hE
  have h12 : ((12 : BitVec 32) * E.mv32).toNat = 12 * E.effV := by
    rw [BitVec.toNat_mul, hmv, show (12 : BitVec 32).toNat = 12 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 12 hv) (by decide))]
  have h12' : ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32).toNat = 32 + 12 * E.effV := by
    have hlt : 32 + 12 * E.effV < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 12 hv) 32) (by decide)
    rw [ks_add32 (by rw [h12]; exact hlt), h12]; rfl
  have hshr : (E.mv32 >>> (1 : Nat)).toNat = E.effV / 2 := by
    rw [BitVec.toNat_ushiftRight, hmv, Nat.shiftRight_eq_div_pow]
  have hshl : (E.mc32 <<< (2 : Nat)).toNat = 4 * E.maxCl := by
    rw [BitVec.toNat_shiftLeft, hmc, Nat.shiftLeft_eq, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hm) (by decide))]
  have hd2 : E.effV / 2 ≤ 4096 := Nat.div_le_div_right hv
  have hwl : ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 + (E.mv32 >>> (1 : Nat))).toNat =
      E.oWLink := by
    have hlt : (32 + 12 * E.effV) + E.effV / 2 < 2 ^ 32 :=
      Nat.lt_of_le_of_lt
        (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 12 hv) 32) hd2) (by decide)
    rw [ks_add32 (by rw [h12', hshr]; exact hlt), h12', hshr]; rfl
  have hco : ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 + (E.mv32 >>> (1 : Nat)) +
      (E.mc32 <<< (2 : Nat))).toNat = E.oClOff := by
    rw [ks_add32 (by
      rw [hwl, hshl]; unfold KittenSub.oWLink
      exact Nat.lt_of_le_of_lt (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 12 hv) 32) hd2)
        (Nat.mul_le_mul_left 4 hm)) (by decide)), hwl, hshl]; rfl
  exact ks_addr4 ((ks_z64 _).trans hco)

private def k3ShrinkRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) : Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink)) (kittenInterleave ks.wnext ks.wblit)

private def K3ShrinkMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
        (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                      (k3ShrinkRest E kPtr ks ⋆ R))))))))))

private theorem kittenMem_eq_k3ShrinkMem (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (R : Mem 64 → Prop) : (kittenMem E kPtr ks ⋆ R) = K3ShrinkMem E kPtr ks R := by
  dsimp only [kittenMem, K3ShrinkMem, k3ShrinkRest]; simp only [sep_assoc]
  rw [k2i_pull8 (A8 := array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals),
    k2i_pull8 (A8 := array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead),
    k2i_pull9 (A9 := array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff),
    k2i_pull9 (A9 := array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz),
    k2i_pull9 (A9 := array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail),
    k2i_pull9 (A9 := array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units),
    k2i_pull9 (A9 := array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena)]

private theorem k3s_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem k3s_hdr64_base {hp val : BitVec 64} {h : FullHdr} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h.At hp = m1) : loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; exact loadVal_cell64 (hsp ▸ (show bytes hp h.toBytes m1 from hh))

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem ks_ld_fhdr {hp val : BitVec 64} {h : FullHdr} {S : Mem 64 → Prop} {off : Nat}
    {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : (Eq (h.At hp) ⋆ S) m)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, .imm (BitVec.ofNat 64 off), ())⟩ fun q =>
      .load i64 (.var q.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (k3s_ld_l hm (k3s_hdr64_base hoff hs)) hk
private theorem ks_ld32_a {base : BitVec 64} {idx : Arg Val i32} {vidx : BitVec 32}
    {xs : List (BitVec 32)} {S : Mem 64 → Prop} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hi : idx.val = vidx) (hn : vidx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ S) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun z =>
      .let_ ⟨.mul i64, (.var z.1, .imm 4#64, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var base, .var o.1, ())⟩ fun q => .load i32 (.var q.1) k) m :=
  head_wp_zext hi (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ks_addr4 ((ks_z64 vidx).trans hn)) hlt hm hk
private theorem ks_st32_a {base : BitVec 64} {idx : Arg Val i32} {vidx : BitVec 32}
    {xs : List (BitVec 32)} {S : Mem 64 → Prop} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont rs}
    (hi : idx.val = vidx) (hn : vidx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ S) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ S) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (idx, ())⟩ fun z =>
      .let_ ⟨.mul i64, (.var z.1, .imm 4#64, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var base, .var o.1, ())⟩ fun q => .store (t := i32) v (.var q.1) k) m :=
  head_wp_zext hi (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (ks_addr4 ((ks_z64 vidx).trans hn)) hlt hm hk
private theorem ks_st8_0 {base : BitVec 64} {idx : BitVec 32} {xs : List (BitVec 8)}
    {S : Mem 64 → Prop} {n : Nat} {k : Expr Val Cont rs} (hn : idx.toNat = n)
    (hlt : n < xs.length) (hm : (array (t := i8) base xs ⋆ S) m)
    (hk : ∀ m', (array (t := i8) base (xs.set n 0#8) ⋆ S) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.zext 32 64, (.var idx, ())⟩ fun e =>
      .let_ ⟨.add i64, (.var base, .var e.1, ())⟩ fun a =>
      .let_ ⟨.trunc 32 8, (.imm 0#32, ())⟩ fun v => .store (t := i8) (.var v.1) (.var a.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_trunc_lit (v := 0#8) (by decide) rfl
    <| wp_store_array (t := i8) (by decide) (ks_addr1 hn) hlt hm hk
private theorem ks_ptr_step {base : BitVec 64} {off : Arg Val i32} {voff : BitVec 32}
    {k : Tup Val [i64] → Expr Val Cont rs} (ho : off.val = voff)
    (hk : wp Γ Q X (k (base + BitVec.setWidth 64 voff * 4, ())) m) :
    wp Γ Q X (.let_ ⟨.zext 32 64, (off, ())⟩ fun z =>
      .let_ ⟨.mul i64, (.var z.1, .imm 4, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var base, .var o.1, ())⟩ k) m :=
  head_wp_zext ho (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl hk
private theorem ks_jnz_ult32 {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m)
    (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult i32 .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ks_jnz_ugt32 {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m)
    (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt i32 .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ks_jnz_uge32 {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m)
    (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .uge i32 .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem ks_jnz_eq32 {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (hT : va = vb → wp Γ Q X e₁ m)
    (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq i32 .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem ks_jnz_ne32 {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (hT : va ≠ vb → wp Γ Q X e₁ m)
    (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne i32 .bool rfl, (a, b, ())⟩ fun c => .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
end HeadKit

/-! ## 2. Memory Packing & Postcondition Helpers -/

private theorem k3s_mem_in {P : (Nat → Bool) → Prop} {h : FullHdr} {hp : BitVec 64}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {top_off core_cnt : BitVec 32}
    (hpre : KittenShrinkPre P h scr top_off core_cnt)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks0 := kittenStateOfScratch L scr
    let E := kittenSubOf L ks0.max_v.toNat
    K3ShrinkMem E (L.kPtr h.scratch_buf) ks0
      (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)) m := by
  intro L ks0 E
  have hL : L.Valid := kittenLayoutOfCap_valid hpre.scr_ge hpre.scratch_cap_lt
  have hscr_len' : scr.length = L.scrLen :=
    hpre.scr_len.trans (kittenLayoutOfCap_scrLen hpre.scr_ge).symm
  rw [array_scratch_eq_kitten hL hscr_len', k1_flip_post_sep_in,
    show (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R)) =
      (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)) from k1f_pull1,
    kittenMem_eq_k3ShrinkMem] at hm
  exact hm

private theorem k3s_post_finish {P : (Nat → Bool) → Prop} {h : FullHdr} {hp : BitVec 64}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i32]} {top_off core_cnt : BitVec 32}
    (hpre : KittenShrinkPre P h scr top_off core_cnt)
    (hQ : ∀ (new_nc : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
      KittenShrinkPost P h scr scr' new_nc →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q (new_nc, ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks0 := kittenStateOfScratch L scr
    let E := kittenSubOf L ks0.max_v.toNat
    ∀ (new_nc : BitVec 32) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → ks'.nassump = 0#32 →
      ks'.nc = new_nc → ks'.nv = ks0.nv → ks'.acap = ks0.acap →
      K3ShrinkMem E (L.kPtr h.scratch_buf) ks'
        (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)) m' →
      Q (new_nc, ()) m' := by
  intro L ks0 E new_nc ks' m' hinv' hmv' hnass' hnc' hnv' hacap' hm'
  have hL : L.Valid := kittenLayoutOfCap_valid hpre.scr_ge hpre.scratch_cap_lt
  have hE : E.Valid := kittenSubOf_valid hL ks0.max_v.toNat
  have hEcap : E.cap = L := kittenSubOf_cap L ks0.max_v.toNat
  have hsh' : ks'.ShapesOk E := kittenInv_shapes_at hE hinv' hmv'
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hpre.scr_ge
  have hkb_le : L.k6Base ≤ scr.length := by
    rw [hpre.scr_len, ← hL_scr]; unfold KittenLayout.scrLen
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have htk_len : (scr.take L.k6Base).length = L.k6Base := List.length_take_of_le hkb_le
  let scr' := scr.take L.k6Base ++ kittenToSlab ks'
  have hscr'_len : scr'.length = h.scratch_cap.toNat := by
    dsimp only [scr']; rw [List.length_append, htk_len, kittenToSlab_length hE hsh', hEcap]
    unfold KittenLayout.slabLen; rw [← Nat.add_assoc]; exact hL_scr
  have hpre_eq : ∀ i < L.k6Base, scr'[i]? = scr[i]? := fun i hi => by
    rw [List.getElem?_append_left (htk_len.symm ▸ hi), List.getElem?_take_of_lt hi]
  have hof : kittenStateOfScratch L scr' = ks' := by
    unfold kittenStateOfScratch scr'
    rw [List.drop_append_of_le_length (htk_len.symm ▸ Nat.le_refl _),
      List.drop_eq_nil_of_le (htk_len.symm ▸ Nat.le_refl _), List.nil_append, ← hEcap]
    exact kittenOfSlab_toSlab hE hsh' hmv'
  rw [← kittenMem_eq_k3ShrinkMem] at hm'
  have hm1 : (kittenMem E (L.kPtr h.scratch_buf) ks' ⋆
      (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R))) m' := by
    rwa [show (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)) =
      (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R)) from k1f_pull1]
      at hm'
  rw [k1_flip_post_sep_out] at hm1
  have happ := kitten_append_eq_array_scratch (p := h.scratch_buf) hE
    (hEcap.symm ▸ htk_len) hsh'
  rw [hEcap] at happ; rw [happ] at hm1
  have hmv0 : ks0.max_v = E.mv32 := BitVec.eq_of_toNat_eq <| by
    rw [kittenSub_mv32_toNat hE]; exact (kittenSubOf_effV hpre.inv.heff).symm
  exact hQ new_nc scr' m'
    ⟨hscr'_len, hpre_eq,
     by change KittenInv L P (kittenStateOfScratch L scr'); rw [hof, ← hEcap]; exact hinv',
     by rw [hof]; exact hnass', by rw [hof]; exact hnc', by rw [hof]; exact hnv',
     by rw [hof]; exact hacap', by rw [hof, hmv', ← hmv0]⟩ hm1

/-! ## 3. Reset & Marking Loop Lemmas -/

private theorem k3s_mark_core_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {n_orig top_off core_cnt : BitVec 32}
    {clSz0 arena : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont [i32]}
    (hE : E.Valid) (hn_mc : n_orig.toNat ≤ E.maxCl)
    (hcs_len : clSz0.length = E.maxCl) (har_len : arena.length = E.acap)
    (hfit : top_off.toNat + core_cnt.toNat ≤ E.acap)
    (hm : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) clSz0 ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) arena ⋆ R)) m)
    (hcont : ∀ (clSzM : List (BitVec 32)) (m' : Mem 64),
      clSzM.length = E.maxCl →
      (∀ c < E.maxCl, (clSzM[c]?.getD 0#32 &&& 0x3FFF#32) = (clSz0[c]?.getD 0#32 &&& 0x3FFF#32)) →
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) clSzM ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) arena ⋆ R)) m' →
      wp Γ Q X cont m') :
    let pAr := kPtr + BitVec.ofNat 64 (4 * E.oArena)
    let pCs := kPtr + BitVec.ofNat 64 (4 * E.oClSz)
    wp Γ Q X
      (.group (sig := [[i32]]) (fun Js => .cons (fun p1 =>
        .let_ ⟨.cmp .ult i32 .bool rfl, (.var p1.1, .var core_cnt, ())⟩ fun c =>
        .jnz (.var c.1)
          (.let_ ⟨.add i32, (.var top_off, .var p1.1, ())⟩ fun i0 =>
           .let_ ⟨.zext 32 64, (.var i0.1, ())⟩ fun z0 =>
           .let_ ⟨.mul i64, (.var z0.1, .imm 4, ())⟩ fun o0 =>
           .let_ ⟨.add i64, (.var pAr, .var o0.1, ())⟩ fun a0 =>
           .load i32 (.var a0.1) fun dc =>
           .group (sig := [[]]) (fun _ => .cons (fun _ =>
             .let_ ⟨.add i32, (.var p1.1, .imm 1, ())⟩ fun nx => .jump Js.1 (.var nx.1, ())) .nil)
             fun J1 =>
             .let_ ⟨.cmp .ult i32 .bool rfl, (.var dc, .var n_orig, ())⟩ fun cd =>
             .jnz (.var cd.1)
               (.let_ ⟨.zext 32 64, (.var dc, ())⟩ fun z1 =>
                .let_ ⟨.mul i64, (.var z1.1, .imm 4, ())⟩ fun o1 =>
                .let_ ⟨.add i64, (.var pCs, .var o1.1, ())⟩ fun a1 =>
                .let_ ⟨.zext 32 64, (.var dc, ())⟩ fun z2 =>
                .let_ ⟨.mul i64, (.var z2.1, .imm 4, ())⟩ fun o2 =>
                .let_ ⟨.add i64, (.var pCs, .var o2.1, ())⟩ fun a2 =>
                .load i32 (.var a2.1) fun ld =>
                .let_ ⟨.or i32, (.var ld, .imm 32768, ())⟩ fun v =>
                .store (t := i32) (.var v.1) (.var a1.1) (.jump J1.1 ()))
               (.jump J1.1 ())) cont) .nil) fun Js => .jump Js.1 (.imm 0, ())) m := by
  have hac32 : E.acap < 2 ^ 32 := ks_acap32 hE
  refine wp_while_state (ts := [i32]) (α := Nat × List (BitVec 32))
    (fun st => (BitVec.ofNat 32 st.1, ())) (fun st => core_cnt.toNat - st.1)
    (fun st m' => st.1 ≤ core_cnt.toNat ∧ st.2.length = E.maxCl ∧
      (∀ c < E.maxCl, (st.2[c]?.getD 0#32 &&& 0x3FFF#32) = (clSz0[c]?.getD 0#32 &&& 0x3FFF#32)) ∧
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) st.2 ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) arena ⋆ R)) m')
    (fun _ hJ => head_wp_jump rfl rfl
      (hJ (0, clSz0) m ⟨Nat.zero_le _, hcs_len, fun _ _ => rfl, hm⟩))
    ?_
  rintro _ ⟨ci, cs⟩ m' ⟨hci_le, hlen, hmask, hm'⟩ ih; rw [Blocks.get_here]
  have hbi : (BitVec.ofNat 32 ci).toNat = ci := ks_ofNat32 (Nat.lt_of_le_of_lt hci_le core_cnt.isLt)
  refine ks_jnz_ult32 rfl rfl (fun hci_lt0 => ?_) fun _ => hcont cs m' hlen hmask hm'
  have hci_lt : ci < core_cnt.toNat := hbi ▸ hci_lt0
  have hidx_lt : top_off.toNat + ci < arena.length :=
    har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hci_lt top_off.toNat) hfit
  have hidx_bv : (top_off + BitVec.ofNat 32 ci).toNat = top_off.toNat + ci := by
    rw [ks_add32 (hbi.symm ▸ Nat.lt_trans (har_len ▸ hidx_lt) hac32), hbi]
  refine head_wp_add rfl rfl <| ks_ld32_a rfl hidx_bv hidx_lt (k2i_pull1 ▸ hm') <|
    wp_join0 (fun m1 => ∃ cs1 : List (BitVec 32), cs1.length = E.maxCl ∧
      (∀ c < E.maxCl, (cs1[c]?.getD 0#32 &&& 0x3FFF#32) = (clSz0[c]?.getD 0#32 &&& 0x3FFF#32)) ∧
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) cs1 ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) arena ⋆ R)) m1)
      (fun _ m1 ⟨cs1, hlen1, hmask1, hm1⟩ => by
        rw [Blocks.get_here]
        refine head_wp_add rfl rfl <| head_wp_jump rfl ?_
          (ih (ci + 1, cs1) m1 (Nat.sub_lt_sub_left hci_lt (Nat.lt_succ_self ci))
            ⟨hci_lt, hlen1, hmask1, hm1⟩)
        dsimp only [vals, Arg.val]
        rw [ks_ofNat32_add1 (Nat.lt_of_le_of_lt hci_lt core_cnt.isLt)])
      fun _ hJ1 => ks_jnz_ult32 rfl rfl (fun hlt_n => ?_)
        fun _ => head_wp_jump rfl rfl (hJ1 m' ⟨cs, hlen, hmask, hm'⟩)
  let dc := arena[top_off.toNat + ci]'hidx_lt
  have hdc_lt : dc.toNat < E.maxCl := Nat.lt_of_lt_of_le hlt_n hn_mc
  have hdc_len : dc.toNat < cs.length := hlen.symm ▸ hdc_lt
  refine ks_ptr_step rfl <| ks_ld32_a rfl rfl hdc_len hm' <| head_wp_or rfl rfl <|
    wp_store_array (t := i32) (by decide) (ks_addr4 (ks_z64 dc)) hdc_len hm' fun m_st hm_st =>
    head_wp_jump rfl rfl <| hJ1 m_st ⟨cs.set dc.toNat (cs[dc.toNat]'hdc_len ||| 32768#32),
      by simp [hlen], fun c hc => ?_, hm_st⟩
  by_cases hcd : c = dc.toNat
  · subst hcd
    rw [List.getElem?_set_self hdc_len, Option.getD_some, k3_or_core_and_mask,
      ← hmask dc.toNat hdc_lt,
      List.getElem?_eq_getElem hdc_len, Option.getD_some]
  · rw [List.getElem?_set_ne (Ne.symm hcd)]; exact hmask c hc

private theorem k3s_reset_lvl_rsn_loop {Γ : Env} {Q : Post [i32]} {X : XPost}
    {ptrA ptrB : BitVec 64} {xsA xsB : List (BitVec 32)} {lim : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont [i32]}
    (hlimA : lim.toNat ≤ xsA.length) (hlimB : lim.toNat ≤ xsB.length)
    (hm : (array (t := i32) ptrA xsA ⋆ (array (t := i32) ptrB xsB ⋆ R)) m)
    (hcont : ∀ (xsA' xsB' : List (BitVec 32)) (m' : Mem 64),
      xsA'.length = xsA.length → xsB'.length = xsB.length →
      (∀ j < lim.toNat, xsA'[j]? = some 0#32) →
      (∀ j < lim.toNat, xsB'[j]? = some 0xFFFFFFFF#32) →
      (array (t := i32) ptrA xsA' ⋆ (array (t := i32) ptrB xsB' ⋆ R)) m' →
      wp Γ Q X cont m') :
    wp Γ Q X
      (.group (sig := [[i32]]) (fun Js => .cons (fun p =>
        .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.1, .var lim, ())⟩ fun c =>
        .jnz (.var c.1)
          (.let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun e =>
           .let_ ⟨.mul i64, (.var e.1, .imm 4, ())⟩ fun o =>
           .let_ ⟨.add i64, (.var ptrA, .var o.1, ())⟩ fun a =>
           .store (t := i32) (.imm 0) (.var a.1)
             (.let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun e2 =>
              .let_ ⟨.mul i64, (.var e2.1, .imm 4, ())⟩ fun o2 =>
              .let_ ⟨.add i64, (.var ptrB, .var o2.1, ())⟩ fun b =>
              .store (t := i32) (.imm 4294967295) (.var b.1)
                (.let_ ⟨.add i32, (.var p.1, .imm 1, ())⟩ fun n => .jump Js.1 (.var n.1, ()))))
          cont) .nil) fun Js => .jump Js.1 (.imm 0, ())) m := by
  refine wp_while_state (ts := [i32]) (α := Nat × List (BitVec 32) × List (BitVec 32))
    (fun st => (BitVec.ofNat 32 st.1, ())) (fun st => lim.toNat - st.1)
    (fun st m' => st.1 ≤ lim.toNat ∧ st.2.1.length = xsA.length ∧ st.2.2.length = xsB.length ∧
      (∀ j < st.1, st.2.1[j]? = some 0#32) ∧ (∀ j < st.1, st.2.2[j]? = some 0xFFFFFFFF#32) ∧
      (array (t := i32) ptrA st.2.1 ⋆ (array (t := i32) ptrB st.2.2 ⋆ R)) m')
    (fun _ hJ => head_wp_jump rfl rfl (hJ (0, xsA, xsB) m ⟨Nat.zero_le _, rfl, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), hm⟩)) ?_
  rintro _ ⟨i, a, b⟩ m' ⟨hi_le, hlenA, hlenB, hprefA, hprefB, hm'⟩ ih; rw [Blocks.get_here]
  have hbi : (BitVec.ofNat 32 i).toNat = i := ks_ofNat32 (Nat.lt_of_le_of_lt hi_le lim.isLt)
  refine ks_jnz_ult32 rfl rfl (fun hi_lt0 => ?_) fun hi_ge0 => ?_
  · have hi_lt : i < lim.toNat := hbi ▸ hi_lt0
    have hiA : i < a.length := hlenA.symm ▸ Nat.lt_of_lt_of_le hi_lt hlimA
    have hiB : i < b.length := hlenB.symm ▸ Nat.lt_of_lt_of_le hi_lt hlimB
    refine ks_st32_a rfl hbi hiA hm' fun m1 hm1 =>
      ks_st32_a rfl hbi hiB (k2i_pull1 ▸ hm1) fun m2 hm2 => head_wp_add rfl rfl <|
      head_wp_jump rfl ?_ (ih (i + 1, a.set i 0#32, b.set i 0xFFFFFFFF#32) m2
        (Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self i))
        ⟨hi_lt, by rw [List.length_set, hlenA], by rw [List.length_set, hlenB],
          k2i_arr_step a hlenA i (Nat.lt_of_lt_of_le hi_lt hlimA) 0#32 hprefA,
          k2i_arr_step b hlenB i (Nat.lt_of_lt_of_le hi_lt hlimB) 0xFFFFFFFF#32 hprefB,
          k2i_pull1 ▸ hm2⟩)
    dsimp only [vals, Arg.val]; rw [ks_ofNat32_add1 (Nat.lt_of_le_of_lt hi_lt lim.isLt)]
  · have hi_eq : i = lim.toNat := Nat.le_antisymm hi_le (hbi ▸ hi_ge0)
    subst hi_eq; exact hcont a b m' hlenA hlenB hprefA hprefB hm'

private theorem k3s_fill_i8_zero_loop {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptr : BitVec 64} {xs : List (BitVec 8)} {lim : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont rs} (hlim : lim.toNat ≤ xs.length) (hm : (array (t := i8) ptr xs ⋆ R) m)
    (hcont : ∀ (xs' : List (BitVec 8)) (m' : Mem 64), xs'.length = xs.length →
      (∀ j < lim.toNat, xs'[j]? = some 0#8) → (array (t := i8) ptr xs' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X
      (.group (sig := [[i32]]) (fun Js => .cons (fun p =>
        .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.1, .var lim, ())⟩ fun c =>
        .jnz (.var c.1)
          (.let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun e =>
           .let_ ⟨.add i64, (.var ptr, .var e.1, ())⟩ fun a =>
           .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun v =>
           .store (t := i8) (.var v.1) (.var a.1)
             (.let_ ⟨.add i32, (.var p.1, .imm 1, ())⟩ fun n => .jump Js.1 (.var n.1, ())))
          cont) .nil) fun Js => .jump Js.1 (.imm 0, ())) m := by
  refine wp_while_state (ts := [i32]) (α := Nat × List (BitVec 8))
    (fun st => (BitVec.ofNat 32 st.1, ())) (fun st => lim.toNat - st.1)
    (fun st m' => st.1 ≤ lim.toNat ∧ st.2.length = xs.length ∧
      (∀ j < st.1, st.2[j]? = some 0#8) ∧ (array (t := i8) ptr st.2 ⋆ R) m')
    (fun _ hJ => head_wp_jump rfl rfl (hJ (0, xs) m
      ⟨Nat.zero_le _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), hm⟩)) ?_
  rintro _ ⟨i, arr⟩ m' ⟨hi_le, hlen, hpref, hm'⟩ ih; rw [Blocks.get_here]
  have hbi : (BitVec.ofNat 32 i).toNat = i := ks_ofNat32 (Nat.lt_of_le_of_lt hi_le lim.isLt)
  refine ks_jnz_ult32 rfl rfl (fun hi_lt0 => ?_) fun hi_ge0 => ?_
  · have hi_lt : i < lim.toNat := hbi ▸ hi_lt0
    refine ks_st8_0 hbi (hlen.symm ▸ Nat.lt_of_lt_of_le hi_lt hlim) hm' fun m1 hm1 =>
      head_wp_add rfl rfl <| head_wp_jump rfl ?_ (ih (i + 1, arr.set i 0#8) m1
        (Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self i))
        ⟨hi_lt, by rw [List.length_set, hlen],
          k2i_arr_step arr hlen i (Nat.lt_of_lt_of_le hi_lt hlim) 0#8 hpref, hm1⟩)
    dsimp only [vals, Arg.val]; rw [ks_ofNat32_add1 (Nat.lt_of_le_of_lt hi_lt lim.isLt)]
  · have hi_eq : i = lim.toNat := Nat.le_antisymm hi_le (hbi ▸ hi_ge0)
    subst hi_eq; exact hcont arr m' hlen hpref hm'

private theorem k3s_fill_i32_ff_loop {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptr : BitVec 64} {xs : List (BitVec 32)} {lim : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Expr Val Cont rs} (hlim : lim.toNat ≤ xs.length) (hm : (array (t := i32) ptr xs ⋆ R) m)
    (hcont : ∀ (xs' : List (BitVec 32)) (m' : Mem 64), xs'.length = xs.length →
      (∀ j < lim.toNat, xs'[j]? = some 4294967295#32) → (array (t := i32) ptr xs' ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X
      (.group (sig := [[i32]]) (fun Js => .cons (fun p =>
        .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.1, .var lim, ())⟩ fun c =>
        .jnz (.var c.1)
          (.let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun e =>
           .let_ ⟨.mul i64, (.var e.1, .imm 4, ())⟩ fun o =>
           .let_ ⟨.add i64, (.var ptr, .var o.1, ())⟩ fun a =>
           .store (t := i32) (.imm 4294967295) (.var a.1)
             (.let_ ⟨.add i32, (.var p.1, .imm 1, ())⟩ fun n => .jump Js.1 (.var n.1, ())))
          cont) .nil) fun Js => .jump Js.1 (.imm 0, ())) m := by
  refine wp_while_state (ts := [i32]) (α := Nat × List (BitVec 32))
    (fun st => (BitVec.ofNat 32 st.1, ())) (fun st => lim.toNat - st.1)
    (fun st m' => st.1 ≤ lim.toNat ∧ st.2.length = xs.length ∧
      (∀ j < st.1, st.2[j]? = some 4294967295#32) ∧ (array (t := i32) ptr st.2 ⋆ R) m')
    (fun _ hJ => head_wp_jump rfl rfl (hJ (0, xs) m
      ⟨Nat.zero_le _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), hm⟩)) ?_
  rintro _ ⟨i, arr⟩ m' ⟨hi_le, hlen, hpref, hm'⟩ ih; rw [Blocks.get_here]
  have hbi : (BitVec.ofNat 32 i).toNat = i := ks_ofNat32 (Nat.lt_of_le_of_lt hi_le lim.isLt)
  refine ks_jnz_ult32 rfl rfl (fun hi_lt0 => ?_) fun hi_ge0 => ?_
  · have hi_lt : i < lim.toNat := hbi ▸ hi_lt0
    refine ks_st32_a rfl hbi (hlen.symm ▸ Nat.lt_of_lt_of_le hi_lt hlim) hm' fun m1 hm1 =>
      head_wp_add rfl rfl <| head_wp_jump rfl ?_ (ih (i + 1, arr.set i 4294967295#32) m1
        (Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self i))
        ⟨hi_lt, by rw [List.length_set, hlen],
          k2i_arr_step arr hlen i (Nat.lt_of_lt_of_le hi_lt hlim) 4294967295#32 hpref, hm1⟩)
    dsimp only [vals, Arg.val]; rw [ks_ofNat32_add1 (Nat.lt_of_le_of_lt hi_lt lim.isLt)]
  · have hi_eq : i = lim.toNat := Nat.le_antisymm hi_le (hbi ▸ hi_ge0)
    subst hi_eq; exact hcont arr m' hlen hpref hm'

/-! ## 4. Header Reset & Compaction Loop Lemmas -/

private theorem k3s_hdr_reset_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ks0 : KittenState}
    {clSzM lvl' rsn' : List (BitVec 32)} {vals' : List (BitVec 8)} {wh' wt' : List (BitVec 32)}
    {Rtail : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont [i32]}
    (hkh0 : (kittenHdrWords ks0).length = 32)
    (hm_hdr : K3ShrinkMem E kPtr
      { ks0 with
        clSz := clSzM, lvlArr := lvl', rsn := rsn',
        vals := vals', whead := wh', wtail := wt' } Rtail m)
    (hCont :
      let st0 : KittenState :=
        { ks0 with
          clSz := clSzM, lvlArr := lvl', rsn := rsn', vals := vals', whead := wh', wtail := wt',
          lvl := 0#32, prop := 0#32, trl_end := 0#32, unass := ks0.nv, qsearch := ks0.qlast,
          incons := 0#32, status := 0#32, nkl := 0#32, nana := 0#32, nc := 0#32, alen := 0#32,
          hdrTail := (ks0.hdrTail.set 1 4294967295#32).set 4 0#32 }
      ∀ m', K3ShrinkMem E kPtr st0 Rtail m' → wp Γ Q X cont m') :
    let stH (i : BitVec 32) (v : Arg Val i32) (k : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
      .let_ ⟨.zext 32 64, (.imm i, ())⟩ fun z => .let_ ⟨.mul i64, (.var z.1, .imm 4, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var kPtr, .var o.1, ())⟩ fun a => .store (t := i32) v (.var a.1) k
    wp Γ Q X (stH 2 (.imm 0) (stH 3 (.imm 0) (stH 4 (.imm 0) (stH 5 (.var ks0.nv)
      (.let_ ⟨.zext 32 64, (.imm 9, ())⟩ fun z9 =>
       .let_ ⟨.mul i64, (.var z9.1, .imm 4, ())⟩ fun o9 =>
       .let_ ⟨.add i64, (.var kPtr, .var o9.1, ())⟩ fun a9 =>
       .let_ ⟨.zext 32 64, (.imm 8, ())⟩ fun z8 =>
       .let_ ⟨.mul i64, (.var z8.1, .imm 4, ())⟩ fun o8 =>
       .let_ ⟨.add i64, (.var kPtr, .var o8.1, ())⟩ fun a8 => .load i32 (.var a8.1) fun ld8 =>
       .store (t := i32) (.var ld8) (.var a9.1)
         (stH 6 (.imm 0) (stH 26 (.imm 4294967295) (stH 18 (.imm 0) (stH 16 (.imm 0)
           (stH 17 (.imm 0) (stH 29 (.imm 0)
             (stH 1 (.imm 0) (stH 13 (.imm 0) cont))))))))))))) m := by
  dsimp only [K3ShrinkMem] at hm_hdr ⊢
  have hkh : (kittenHdrWords { ks0 with
      clSz := clSzM, lvlArr := lvl', rsn := rsn',
      vals := vals', whead := wh', wtail := wt' }).length = 32 := hkh0
  refine ks_st32_a (n := 2) rfl rfl (hkh.symm ▸ (by decide : 2 < 32)) hm_hdr fun m hm =>
    ks_st32_a (n := 3) rfl rfl (by simp [hkh]) hm fun m hm =>
    ks_st32_a (n := 4) rfl rfl (by simp [hkh]) hm fun m hm =>
    ks_st32_a (n := 5) rfl rfl (by simp [hkh]) hm fun m hm =>
    ks_ptr_step rfl <| ks_ld32_a (n := 8) rfl rfl (by simp [hkh]) hm <|
    wp_store_array (t := i32) (by decide) (ks_addr4 (n := 9) rfl) (by simp [hkh]) hm fun m hm =>
    ks_st32_a (n := 6) rfl rfl (by simp [hkh]) hm fun m hm =>
    ks_st32_a (n := 26) rfl rfl (by simp [hkh]) hm fun m hm =>
    ks_st32_a (n := 18) rfl rfl (by simp [hkh]) hm fun m hm =>
    ks_st32_a (n := 16) rfl rfl (by simp [hkh]) hm fun m hm =>
    ks_st32_a (n := 17) rfl rfl (by simp [hkh]) hm fun m hm =>
    ks_st32_a (n := 29) rfl rfl (by simp [hkh]) hm fun m hm =>
    ks_st32_a (n := 1) rfl rfl (by simp [hkh]) hm fun m hm =>
    ks_st32_a (n := 13) rfl rfl (by simp [hkh]) hm fun m hm_rst => hCont m hm_rst

private theorem k3s_hdr_reset_post {P : (Nat → Bool) → Prop} {E : KittenSub}
    {ks0 : KittenState} {clSzM lvl' rsn' : List (BitVec 32)}
    {vals' : List (BitVec 8)} {wh' wt' : List (BitVec 32)}
    (hE : E.Valid) (hsh : ks0.ShapesOk E) (hcl : KittenClausesOk E P ks0) (hmv : ks0.max_v = E.mv32)
    (hnass : ks0.nassump = 0#32)
    (hcsM_len : clSzM.length = E.maxCl) (hll : lvl'.length = ks0.lvlArr.length)
    (hrl : rsn'.length = ks0.rsn.length) (hvl : vals'.length = ks0.vals.length)
    (hwl : wh'.length = ks0.whead.length) (hwtl : wt'.length = ks0.wtail.length)
    (hl_p : ∀ j < ks0.nv.toNat, lvl'[j]? = some 0#32)
    (hr_p : ∀ j < ks0.nv.toNat, rsn'[j]? = some 0xFFFFFFFF#32)
    (hvp : ∀ j < 2 * ks0.nv.toNat, vals'[j]? = some 0#8)
    (hwhp : ∀ j < 2 * ks0.nv.toNat, wh'[j]? = some 0xFFFFFFFF#32)
    (hwtp : ∀ j < 2 * ks0.nv.toNat, wt'[j]? = some 0xFFFFFFFF#32) :
    let st0 : KittenState :=
      { ks0 with
        clSz := clSzM, lvlArr := lvl', rsn := rsn', vals := vals', whead := wh', wtail := wt',
        lvl := 0#32, prop := 0#32, trl_end := 0#32, unass := ks0.nv, qsearch := ks0.qlast,
        incons := 0#32, status := 0#32, nkl := 0#32, nana := 0#32, nc := 0#32, alen := 0#32,
        hdrTail := (ks0.hdrTail.set 1 4294967295#32).set 4 0#32 }
    (∀ P', KittenInv E.cap P' st0) ∧ KittenTrailSynced st0 := by
  intro st0
  have hst0_sh : st0.ShapesOk E :=
    { hsh with
      hdrTail_len := by simp [st0, hsh.hdrTail_len]
      lvlArr_len := hll.trans hsh.lvlArr_len
      rsn_len := hrl.trans hsh.rsn_len
      vals_len := hvl.trans hsh.vals_len
      whead_len := hwl.trans hsh.whead_len
      wtail_len := hwtl.trans hsh.wtail_len
      clSz_len := hcsM_len }
  exact kittenShrinkReset_inv hE hst0_sh hcl.nv_le rfl rfl rfl rfl rfl rfl hcl.acap_eq hmv
    hcl.max_orig_eq hcl.max_cl_eq rfl rfl hnass rfl rfl
    (by dsimp only [st0]; rw [List.getElem?_set_ne (by decide),
      List.getElem?_set_self (hsh.hdrTail_len.symm ▸ (by decide))]; decide)
    (by dsimp only [st0]
        rw [List.getElem?_set_self (by rw [List.length_set, hsh.hdrTail_len]; decide)]
        decide)
    (fun v hv => ⟨hl_p v hv, hr_p v hv, hcl.flags_clean v hv⟩)
    (fun l hl => ⟨hvp l hl, hwhp l hl, hwtp l hl⟩)

private theorem k3s_curOff_step {P : (Nat → Bool) → Prop} {ks0 : KittenState} {E : KittenSub}
    (hcl : KittenClausesOk E P ks0) {cid : Nat} (hcid : cid < ks0.nc.toNat) :
    kittenClauseOff ks0 cid + kittenClauseSize ks0 cid ≤
      if cid + 1 < ks0.nc.toNat then kittenClauseOff ks0 (cid + 1) else ks0.alen.toNat := by
  by_cases hlt : cid + 1 < ks0.nc.toNat
  · rw [ite_eq_left hlt]; exact hcl.cl_mono cid (cid + 1) (Nat.lt_succ_self cid) hlt
  · rw [ite_eq_right hlt]; exact (hcl.cl_wf cid hcid).1

private theorem k3s_compact_copy_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {arenaPtr : BitVec 64} {dst src sz : BitVec 32} {ar arSrc : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont [i32]}
    (hlt : dst.toNat < src.toNat) (har_ub : ar.length < 2 ^ 32)
    (hsrc_fit : src.toNat + sz.toNat ≤ ar.length)
    (hagree : ∀ j, src.toNat ≤ j → j < src.toNat + sz.toNat → ar[j]? = arSrc[j]?)
    (hm : (array (t := i32) arenaPtr ar ⋆ R) m)
    (hcont : ∀ (ar' : List (BitVec 32)) (m' : Mem 64), ar'.length = ar.length →
      (∀ j < dst.toNat, ar'[j]? = ar[j]?) →
      (∀ j < sz.toNat, ar'[dst.toNat + j]? = arSrc[src.toNat + j]?) →
      (∀ j, dst.toNat + sz.toNat ≤ j → j < ar.length → ar'[j]? = ar[j]?) →
      (array (t := i32) arenaPtr ar' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X
      (.group (sig := [[i32]]) (fun Js => .cons (fun p =>
        .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.1, .var sz, ())⟩ fun c =>
        .jnz (.var c.1)
          (.let_ ⟨.add i32, (.var dst, .var p.1, ())⟩ fun d1 =>
           .let_ ⟨.zext 32 64, (.var d1.1, ())⟩ fun d2 =>
           .let_ ⟨.mul i64, (.var d2.1, .imm 4, ())⟩ fun d3 =>
           .let_ ⟨.add i64, (.var arenaPtr, .var d3.1, ())⟩ fun da =>
           .let_ ⟨.add i32, (.var src, .var p.1, ())⟩ fun s1 =>
           .let_ ⟨.zext 32 64, (.var s1.1, ())⟩ fun s2 =>
           .let_ ⟨.mul i64, (.var s2.1, .imm 4, ())⟩ fun s3 =>
           .let_ ⟨.add i64, (.var arenaPtr, .var s3.1, ())⟩ fun sa =>
           .load i32 (.var sa.1) fun ld =>
           .store (t := i32) (.var ld) (.var da.1)
             (.let_ ⟨.add i32, (.var p.1, .imm 1, ())⟩ fun n => .jump Js.1 (.var n.1, ())))
          cont) .nil) fun Js => .jump Js.1 (.imm 0, ())) m := by
  refine wp_while_state (ts := [i32]) (α := Nat × List (BitVec 32))
    (fun st => (BitVec.ofNat 32 st.1, ())) (fun st => sz.toNat - st.1)
    (fun st m' => st.1 ≤ sz.toNat ∧ st.2.length = ar.length ∧
      (∀ j < dst.toNat, st.2[j]? = ar[j]?) ∧
      (∀ j < st.1, st.2[dst.toNat + j]? = arSrc[src.toNat + j]?) ∧
      (∀ j, dst.toNat + st.1 ≤ j → j < ar.length → st.2[j]? = ar[j]?) ∧
      (array (t := i32) arenaPtr st.2 ⋆ R) m')
    (fun _ hJ => head_wp_jump rfl rfl (hJ (0, ar) m ⟨Nat.zero_le _, rfl, fun _ _ => rfl,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, hm⟩)) ?_
  rintro _ ⟨k, arCur⟩ m' ⟨hk_le, hlen, hlow, hmid, hhigh, hm'⟩ ih; rw [Blocks.get_here]
  have hbk : (BitVec.ofNat 32 k).toNat = k := ks_ofNat32 (Nat.lt_of_le_of_lt hk_le sz.isLt)
  refine ks_jnz_ult32 rfl rfl (fun hk_lt0 => ?_) fun hk_ge0 => ?_
  · have hk_lt : k < sz.toNat := hbk ▸ hk_lt0
    have hsrc_lt_ar : src.toNat + k < ar.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt src.toNat) hsrc_fit
    have hdst_lt_ar : dst.toNat + k < ar.length :=
      Nat.lt_trans (Nat.add_lt_add_right hlt k) hsrc_lt_ar
    have hdst_bv : (dst + BitVec.ofNat 32 k).toNat = dst.toNat + k := by
      rw [ks_add32 (hbk.symm ▸ Nat.lt_trans hdst_lt_ar har_ub), hbk]
    have hsrc_bv : (src + BitVec.ofNat 32 k).toNat = src.toNat + k := by
      rw [ks_add32 (hbk.symm ▸ Nat.lt_trans hsrc_lt_ar har_ub), hbk]
    have hdst_lt : dst.toNat + k < arCur.length := hlen.symm ▸ hdst_lt_ar
    have hsrc_lt : src.toNat + k < arCur.length := hlen.symm ▸ hsrc_lt_ar
    have hdst_k_le_src_k : dst.toNat + k ≤ src.toNat + k :=
      Nat.add_le_add_right (Nat.le_of_lt hlt) k
    have hs_eq : some (arCur[src.toNat + k]'hsrc_lt) = arSrc[src.toNat + k]? := by
      rw [← List.getElem?_eq_getElem hsrc_lt, hhigh _ hdst_k_le_src_k hsrc_lt_ar]
      exact hagree _ (Nat.le_add_right src.toNat k) (Nat.add_lt_add_left hk_lt src.toNat)
    refine head_wp_add rfl rfl <| ks_ptr_step rfl <| head_wp_add rfl rfl <|
      ks_ld32_a rfl hsrc_bv hsrc_lt hm' <|
      wp_store_array (t := i32) (by decide) (ks_addr4 ((ks_z64 _).trans hdst_bv)) hdst_lt hm'
        fun m1 hm1 => head_wp_add rfl rfl <| head_wp_jump rfl ?_
          (ih (k + 1, arCur.set (dst.toNat + k) (arCur[src.toNat + k]'hsrc_lt)) m1
            (Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self k))
            ⟨hk_lt, by simp [hlen], fun j hj => by
              rw [List.getElem?_set_ne
                (Nat.ne_of_gt (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)))]
              exact hlow j hj,
              fun j hj => by
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjk | rfl
                · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hjk dst.toNat))]
                  exact hmid j hjk
                · rw [List.getElem?_set_self hdst_lt]; exact hs_eq,
              fun j hj1 hj2 => by
                have hgt : dst.toNat + k < j :=
                  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_self k) dst.toNat) hj1
                rw [List.getElem?_set_ne (Nat.ne_of_lt hgt)]
                exact hhigh j (Nat.le_of_lt hgt) hj2, hm1⟩)
    dsimp only [vals, Arg.val]; rw [ks_ofNat32_add1 (Nat.lt_of_le_of_lt hk_lt sz.isLt)]
  · have hk_eq : k = sz.toNat := Nat.le_antisymm hk_le (hbk ▸ hk_ge0)
    subst hk_eq; exact hcont arCur m' hlen hlow hmid hhigh hm'

private theorem k3s_compact_kept_tail_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    {P : (Nat → Bool) → Prop} {E : KittenSub} {kPtr : BitVec 64}
    {st : KittenState} {ar' lits : List (BitVec 32)} {sz : BitVec 32}
    {Rtail : Mem 64 → Prop} {m : Mem 64} {Jmid : Cont [i32, i32, i32]}
    (hE : E.Valid) (hst_inv : KittenInv E.cap P st) (hst_sync : KittenTrailSynced st)
    (hmv : st.max_v = E.mv32) (hna : st.nassump = 0#32) (hnc_lt : st.nc.toNat < E.maxCl)
    (hsz_max : sz.toNat ≤ 16383) (hfit : st.alen.toNat + sz.toNat ≤ E.acap)
    (hlen_lits : lits.length = sz.toNat) (har_len : ar'.length = E.acap)
    (har_old : ∀ j < st.alen.toNat, ar'[j]? = st.arena[j]?)
    (har_new : ∀ j < sz.toNat, ar'[st.alen.toNat + j]? = lits[j]?)
    (hsz0_ar : sz = 0#32 → ar' = st.arena)
    (hlits : ∀ j < sz.toNat, (lits[j]?.getD 0#32).toNat < 2 * st.nv.toNat)
    (hent : kittenSemEntails P (lits.map BitVec.toNat))
    (hm : K3ShrinkMem E kPtr { st with arena := ar' } Rtail m)
    (hJmid : ∀ (stF : KittenState) (mF : Mem 64),
      (KittenInv E.cap P stF ∧ KittenTrailSynced stF ∧ stF.nc = st.nc + 1#32 ∧
       stF.alen = st.alen + sz ∧ stF.max_v = E.mv32 ∧ stF.nv = st.nv ∧
       stF.nassump = 0#32 ∧ stF.acap = st.acap ∧
       (∀ c, st.nc.toNat < c → c < E.maxCl →
         stF.clOff[c]? = st.clOff[c]? ∧ stF.clSz[c]? = st.clSz[c]?) ∧
       stF.arena = ar' ∧ K3ShrinkMem E kPtr stF Rtail mF) →
      Jmid (st.nc + 1#32, st.alen + sz, stF.hdrTail[4]?.getD 0#32, ()) mF) :
    let nu := st.hdrTail[4]?.getD 0#32
    let stIdx (base : BitVec 64) (i v : Arg Val i32) (k : Expr Val Cont [i32]) :=
      Expr.let_ ⟨.zext 32 64, (i, ())⟩ fun z => .let_ ⟨.mul i64, (.var z.1, .imm 4, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var base, .var o.1, ())⟩ fun a => .store (t := i32) v (.var a.1) k
    wp Γ Q X
      (stIdx (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) (.var st.nc) (.var st.alen)
      (stIdx (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) (.var st.nc) (.var sz)
      (.let_ ⟨.zext 32 64, (.imm 13, ())⟩ fun z13 =>
       .let_ ⟨.mul i64, (.var z13.1, .imm 4, ())⟩ fun o13 =>
       .let_ ⟨.add i64, (.var kPtr, .var o13.1, ())⟩ fun a13 =>
       .let_ ⟨.add i32, (.var st.alen, .var sz, ())⟩ fun asz =>
       .store (t := i32) (.var asz.1) (.var a13.1)
       (.let_ ⟨.zext 32 64, (.imm 1, ())⟩ fun z1 =>
        .let_ ⟨.mul i64, (.var z1.1, .imm 4, ())⟩ fun o1 =>
        .let_ ⟨.add i64, (.var kPtr, .var o1.1, ())⟩ fun a1 =>
        .let_ ⟨.add i32, (.var st.nc, .imm 1, ())⟩ fun nc1 =>
        .store (t := i32) (.var nc1.1) (.var a1.1)
        (.group (sig := [[i32]]) (fun _ => .cons (fun p =>
          .let_ ⟨.add i32, (.var st.nc, .imm 1, ())⟩ fun p1 =>
          .let_ ⟨.add i32, (.var st.alen, .var sz, ())⟩ fun p2 =>
          .jump Jmid (.var p1.1, .var p2.1, .var p.1, ())) .nil) fun Js =>
          .let_ ⟨.cmp .eq i32 .bool rfl, (.var sz, .imm 1, ())⟩ fun c1 =>
          .jnz (.var c1.1)
            (.group (sig := [[i32]]) (fun _ => .cons (fun p => .jump Js.1 (.var p.1, ())) .nil)
              fun Js2 =>
              .let_ ⟨.cmp .ult i32 .bool rfl, (.var nu, .var E.mv32, ())⟩ fun cu =>
              .jnz (.var cu.1)
                (stIdx (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) (.var nu) (.var st.nc)
                  (.let_ ⟨.add i32, (.var nu, .imm 1, ())⟩ fun nu1 =>
                   stIdx kPtr (.imm 29) (.var nu1.1) (.jump Js2.1 (.var nu1.1, ()))))
                (.jump Js2.1 (.var nu, ())))
            (.group (sig := [[]]) (fun _ => .cons (fun _ => .jump Js.1 (.var nu, ())) .nil)
              fun Js2 =>
              .let_ ⟨.cmp .uge i32 .bool rfl, (.var sz, .imm 2, ())⟩ fun c2 =>
              .jnz (.var c2.1)
                (.let_ ⟨.zext 32 64, (.var st.alen, ())⟩ fun zd =>
                 .let_ ⟨.mul i64, (.var zd.1, .imm 4, ())⟩ fun od =>
                 .let_ ⟨.add i64, (.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), .var od.1, ())⟩
                   fun ad => .load i32 (.var ad.1) fun ld0 =>
                 .let_ ⟨.add i32, (.var st.alen, .imm 1, ())⟩ fun d1 =>
                 .let_ ⟨.zext 32 64, (.var d1.1, ())⟩ fun zd1 =>
                 .let_ ⟨.mul i64, (.var zd1.1, .imm 4, ())⟩ fun od1 =>
                 .let_ ⟨.add i64, (.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), .var od1.1, ())⟩
                   fun ad1 => .load i32 (.var ad1.1) fun ld1 =>
                 .call (as := [i64, i32, i32, i32]) (bs := []) "kitten_watch_clause"
                   (.var kPtr, .var st.nc, .var ld0, .var ld1, ()) fun _ => .jump Js2.1 ())
                (.jump Js2.1 ()))))))) m := by
  have hsh := kittenInv_shapes_at hE hst_inv hmv; have hcl := kittenInv_clauses_at hE hst_inv hmv
  have hac32 := ks_acap32 hE; have hmv_nat := kittenSub_mv32_toNat hE
  have hkh : (kittenHdrWords { st with arena := ar' }).length = 32 :=
    kittenHdrWords_length hsh.hdrTail_len
  have hco_lt : st.nc.toNat < st.clOff.length := hsh.clOff_len.symm ▸ hnc_lt
  have hcs_lt : st.nc.toNat < st.clSz.length := hsh.clSz_len.symm ▸ hnc_lt
  let stM : KittenState :=
    { st with
      arena := ar', alen := st.alen + sz,
      clOff := st.clOff.set st.nc.toNat st.alen, clSz := st.clSz.set st.nc.toNat sz,
      nc := st.nc + 1#32 }
  have hstM_sh : stM.ShapesOk E :=
    { hsh with
      clOff_len := by simp [stM, hsh.clOff_len]
      clSz_len := by simp [stM, hsh.clSz_len]
      arena_len := har_len }
  have hstM_kh : (kittenHdrWords stM).length = 32 := kittenHdrWords_length hstM_sh.hdrTail_len
  dsimp only [K3ShrinkMem] at hm
  refine ks_st32_a rfl rfl hco_lt (k2i_pull5 ▸ hm) fun m1 hm1 =>
    ks_st32_a rfl rfl hcs_lt (k2i_pull6 ▸ k2i_pull5.symm ▸ hm1) fun m2 hm2 =>
    ks_ptr_step rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (ks_addr4 (n := 13) rfl)
      (hkh.symm ▸ (by decide : 13 < 32))
      (k2i_pull6.symm ▸ hm2) fun m3 hm3 =>
    ks_ptr_step rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (ks_addr4 (n := 1) rfl)
      (by simp [hkh]) hm3 fun m4 hmM => ?_
  have hmM' : K3ShrinkMem E kPtr stM Rtail m4 := hmM
  clear hm hm1 hm2 hm3 hmM
  let PostK (s : KittenState) (ms : Mem 64) : Prop :=
    KittenInv E.cap P s ∧ KittenTrailSynced s ∧ s.nc = st.nc + 1#32 ∧ s.alen = st.alen + sz ∧
    s.max_v = E.mv32 ∧ s.nv = st.nv ∧ s.nassump = 0#32 ∧ s.acap = st.acap ∧
    (∀ c, st.nc.toNat < c → c < E.maxCl → s.clOff[c]? = st.clOff[c]? ∧ s.clSz[c]? = st.clSz[c]?) ∧
    s.arena = ar' ∧ K3ShrinkMem E kPtr s Rtail ms
  refine wp_join_state (ts := [i32]) (α := KittenState) (fun s => (s.hdrTail[4]?.getD 0#32, ()))
    PostK (fun _ s ms h => by
      rw [Blocks.get_here]; exact head_wp_add rfl rfl <| head_wp_add rfl rfl <|
        head_wp_jump rfl rfl (hJmid s ms h)) fun _ hJs_k =>
      ks_jnz_eq32 (va := sz) (vb := 1#32) rfl rfl (fun hsz1 => ?_) fun hsz_ne1 => ?_
  · refine wp_join_state (ts := [i32]) (α := KittenState) (fun s => (s.hdrTail[4]?.getD 0#32, ()))
      PostK (fun _ s ms h => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs_k s ms h))
      fun _ hJ1 => ?_
    have hsz1_lt : 0 < sz.toNat := hsz1.symm ▸ (by decide)
    have hlit0_nv : (lits[0]?.getD 0#32).toNat < 2 * st.nv.toNat := hlits 0 hsz1_lt
    have har_lit0 : ar'[st.alen.toNat]? = lits[0]? := Nat.add_zero st.alen.toNat ▸ har_new 0 hsz1_lt
    have hl0_len : 0 < lits.length := hlen_lits.symm ▸ hsz1_lt
    rw [List.getElem?_eq_getElem hl0_len, Option.getD_some] at hlit0_nv
    have hent1 : kittenSemEntails P [(lits[0]'hl0_len).toNat] := by
      have hle1 : lits = [lits[0]'hl0_len] := List.ext_getElem (by rw [hlen_lits, hsz1]; rfl)
        fun i hi1 hi2 => by
          have hi0 : i = 0 := Nat.lt_one_iff.mp hi2; subst hi0; rfl
      rw [hle1, List.map_singleton] at hent; exact hent
    have hstep1 := kittenShrinkStep_sz1 hE hst_inv hmv hst_sync hnc_lt
      (by rw [hsz1] at hfit; exact hfit) har_len har_old
      (har_lit0.trans (List.getElem?_eq_getElem hl0_len)) hlit0_nv hent1
    refine ks_jnz_ult32 rfl rfl (fun hnu_lt => ?_) fun hnu_ge => ?_
    · have hnu_lt' : (st.hdrTail[4]?.getD 0#32).toNat < E.effV := hmv_nat ▸ hnu_lt
      have hnu_ul : (st.hdrTail[4]?.getD 0#32).toNat < stM.units.length :=
        hstM_sh.units_len.symm ▸ hnu_lt'
      let stF : KittenState := { stM with
        units := stM.units.set (st.hdrTail[4]?.getD 0#32).toNat st.nc,
        hdrTail := stM.hdrTail.set 4 ((st.hdrTail[4]?.getD 0#32) + 1#32) }
      have hstF_inv : KittenInv E.cap P stF ∧ KittenTrailSynced stF := by
        dsimp only [stF, stM]; subst hsz1; dsimp only at hstep1; rwa [ite_eq_left hnu_lt'] at hstep1
      have hnuF : stF.hdrTail[4]?.getD 0#32 = (st.hdrTail[4]?.getD 0#32) + 1#32 := by
        dsimp only [stF, stM]
        rw [List.getElem?_set_self (hstM_sh.hdrTail_len.symm ▸ (by decide)), Option.getD_some]
      dsimp only [K3ShrinkMem] at hmM'
      refine ks_st32_a (vidx := st.hdrTail[4]?.getD 0#32) rfl rfl hnu_ul (k2i_pull8 ▸ hmM')
        fun m5 hm5 => head_wp_add (va := st.hdrTail[4]?.getD 0#32) (vb := 1#32) rfl rfl <|
        ks_st32_a (vidx := 29#32) (n := 29) rfl rfl (hstM_kh.symm ▸ (by decide : 29 < 32))
          (k2i_pull8.symm ▸ hm5) fun m6 hm6 =>
          head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [hnuF]) <|
            hJ1 stF m6 ⟨hstF_inv.1, hstF_inv.2, rfl, rfl, hmv, rfl, hna, rfl, (fun c hc1 _ =>
              ⟨by dsimp only [stF, stM]; rw [List.getElem?_set_ne (Nat.ne_of_lt hc1)],
               by dsimp only [stF, stM]; rw [List.getElem?_set_ne (Nat.ne_of_lt hc1)]⟩), rfl,
              by dsimp only [K3ShrinkMem, Arg.val] at hm6 ⊢; exact hm6⟩
    · have hstM_inv : KittenInv E.cap P stM ∧ KittenTrailSynced stM := by
        dsimp only [stM]; subst hsz1; dsimp only at hstep1
        rwa [ite_eq_right (Nat.not_lt.mpr (hmv_nat ▸ hnu_ge))] at hstep1
      exact head_wp_jump rfl rfl <| hJ1 stM m4 ⟨hstM_inv.1, hstM_inv.2, rfl, rfl, hmv, rfl, hna,
        rfl, fun c hc1 _ => ⟨by dsimp only [stM]; rw [List.getElem?_set_ne (Nat.ne_of_lt hc1)],
          by dsimp only [stM]; rw [List.getElem?_set_ne (Nat.ne_of_lt hc1)]⟩, rfl, hmM'⟩
  · refine wp_join0 (fun ms => ∃ stF : KittenState, PostK stF ms ∧
      stF.hdrTail[4]?.getD 0#32 = st.hdrTail[4]?.getD 0#32)
      (fun _ ms ⟨stF, hpost, hnu_eq⟩ => by
        rw [Blocks.get_here]; exact head_wp_jump rfl (by dsimp only [vals, Arg.val]; rw [hnu_eq])
          (hJs_k stF ms hpost)) fun _ hJ2 => ks_jnz_uge32 rfl rfl (fun hsz2 => ?_) fun hsz_lt2 => ?_
    · have h0sz : 0 < sz.toNat := Nat.lt_of_lt_of_le (by decide) hsz2
      have h1sz : 1 < sz.toNat := hsz2
      have hal0 : st.alen.toNat < ar'.length :=
        har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left h0sz st.alen.toNat) hfit
      have hal1_ar : st.alen.toNat + 1 < ar'.length :=
        har_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1sz st.alen.toNat) hfit
      have hal1_bv : (st.alen + 1#32).toNat = st.alen.toNat + 1 :=
        ks_add32_1 (Nat.lt_trans (har_len ▸ hal1_ar) hac32)
      have hstep2 := kittenShrinkStep_ge2 hE hst_inv hmv hst_sync hnc_lt hsz2 hsz_max hlen_lits
        hfit har_len har_old har_new hlits hent
      have h0l : 0 < lits.length := hlen_lits.symm ▸ h0sz
      have h1l : 1 < lits.length := hlen_lits.symm ▸ h1sz
      have hl0_eq : ar'[st.alen.toNat]'hal0 = lits[0]'h0l := Option.some.inj <| by
        rw [← List.getElem?_eq_getElem hal0, ← List.getElem?_eq_getElem h0l,
          ← Nat.add_zero st.alen.toNat]
        exact har_new 0 h0sz
      have hl1_eq : ar'[st.alen.toNat + 1]'hal1_ar = lits[1]'h1l := Option.some.inj <| by
        rw [← List.getElem?_eq_getElem hal1_ar, ← List.getElem?_eq_getElem h1l]
        exact har_new 1 h1sz
      have hl0_nv : (lits[0]'h0l).toNat < 2 * st.nv.toNat := by
        have h := hlits 0 h0sz; rwa [List.getElem?_eq_getElem h0l, Option.getD_some] at h
      have hl1_nv : (lits[1]'h1l).toNat < 2 * st.nv.toNat := by
        have h := hlits 1 h1sz; rwa [List.getElem?_eq_getElem h1l, Option.getD_some] at h
      have hwt := kittenWatches_wtail_pre hE hst_inv hnc_lt hl0_nv
      have hwt1 := (kittenWatches_wtail_pre hE hst_inv hnc_lt hl1_nv).2
      dsimp only [K3ShrinkMem] at hmM'
      refine ks_ld32_a (vidx := st.alen) rfl rfl hal0 (k2i_pull9 ▸ hmM') <|
        head_wp_add (va := st.alen) (vb := 1#32) rfl rfl <|
        ks_ld32_a (vidx := st.alen + 1#32) rfl hal1_bv hal1_ar (k2i_pull9 ▸ hmM') <|
        head_wp_call rfl ?_
      rw [hl0_eq, hl1_eq]
      refine hWatch _ _ _ _ ⟨E, stM, Rtail, hE, hstM_sh, hmv, hcl.max_cl_eq, hnc_lt,
        Nat.lt_of_lt_of_le hl0_nv (Nat.mul_le_mul_left 2 hcl.nv_le),
        Nat.lt_of_lt_of_le hl1_nv (Nat.mul_le_mul_left 2 hcl.nv_le), hwt.1, hwt1,
        kittenMem_eq_k3ShrinkMem E kPtr stM Rtail ▸ hmM', fun m5 hm5 => ?_⟩
      let stF := kittenWatchStep stM st.nc (lits[0]'h0l) (lits[1]'h1l)
      exact head_wp_jump rfl rfl <| hJ2 m5 ⟨stF, ⟨hstep2.1, hstep2.2.1, rfl, rfl, hmv,
        hstep2.2.2.2.1, hstep2.2.2.2.2.trans hna, rfl, fun c hc1 _ =>
          ⟨by rw [show stF.clOff = st.clOff.set st.nc.toNat st.alen from rfl,
                List.getElem?_set_ne (Nat.ne_of_lt hc1)],
           by rw [show stF.clSz = st.clSz.set st.nc.toNat sz from rfl,
                List.getElem?_set_ne (Nat.ne_of_lt hc1)]⟩,
        rfl, kittenMem_eq_k3ShrinkMem E kPtr stF Rtail ▸ hm5⟩, rfl⟩
    · have hsz0 : sz = 0#32 := ks_bv32_zero_of_lt2_ne1 hsz_ne1 hsz_lt2
      have har_eq0 : ar' = st.arena := hsz0_ar hsz0
      have hlits_nil : lits = [] := List.eq_nil_of_length_eq_zero (by rw [hlen_lits, hsz0]; rfl)
      rw [hlits_nil, List.map_nil] at hent
      have hstep0 := kittenShrinkStep_sz0 hE hst_inv hmv hst_sync hnc_lt hent
      let stF : KittenState :=
        { st with
          clOff := st.clOff.set st.nc.toNat st.alen
          clSz := st.clSz.set st.nc.toNat 0#32
          nc := st.nc + 1#32 }
      have hstF_eq : stF = stM := by dsimp only [stF, stM]; rw [har_eq0, hsz0, BitVec.add_zero]
      exact head_wp_jump rfl rfl <| hJ2 m4 ⟨stF, ⟨hstep0.1, hstep0.2, rfl, by simp [stF, hsz0],
        hmv, rfl, hna, rfl, fun c hc1 _ =>
          ⟨by simp [stF]; rw [List.getElem?_set_ne (Nat.ne_of_lt hc1)],
           by simp [stF]; rw [List.getElem?_set_ne (Nat.ne_of_lt hc1)]⟩,
        har_eq0.symm, hstF_eq.symm ▸ hmM'⟩, rfl⟩

private theorem k3s_compact_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec)
    {P : (Nat → Bool) → Prop} {E : KittenSub} {kPtr : BitVec 64}
    {ks0 st0 : KittenState} {n_orig' : BitVec 32} {Rtail : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (hn_le : n_orig'.toNat ≤ ks0.nc.toNat)
    (hst0_inv : KittenInv E.cap P st0) (hst0_sync : KittenTrailSynced st0)
    (hst0_mv : st0.max_v = E.mv32) (hst0_nv : st0.nv = ks0.nv)
    (hst0_na : st0.nassump = 0#32) (hst0_ac : st0.acap = ks0.acap)
    (hst0_nc : st0.nc = 0#32) (hst0_al : st0.alen = 0#32)
    (hst0_nu : st0.hdrTail[4]?.getD 0#32 = 0#32)
    (hco0 : st0.clOff = ks0.clOff) (har0 : st0.arena = ks0.arena)
    (hmask0 : ∀ c < E.maxCl,
      (st0.clSz[c]?.getD 0#32 &&& 0x3FFF#32) = (ks0.clSz[c]?.getD 0#32 &&& 0x3FFF#32))
    (hm_st0 : K3ShrinkMem E kPtr st0 Rtail m0)
    (hcont : ∀ (new_nc : BitVec 32) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → ks'.nassump = 0#32 →
      ks'.nc = new_nc → ks'.nv = ks0.nv → ks'.acap = ks0.acap →
      K3ShrinkMem E kPtr ks' Rtail m' → Q (new_nc, ()) m') :
    let pAr := kPtr + BitVec.ofNat 64 (4 * E.oArena)
    let pCo := kPtr + BitVec.ofNat 64 (4 * E.oClOff)
    let pCs := kPtr + BitVec.ofNat 64 (4 * E.oClSz)
    let pUn := kPtr + BitVec.ofNat 64 (4 * E.oUnits)
    let stIdx (base : BitVec 64) (i v : Arg Val i32) (k : Expr Val Cont [i32]) :=
      Expr.let_ ⟨.zext 32 64, (i, ())⟩ fun z => .let_ ⟨.mul i64, (.var z.1, .imm 4, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var base, .var o.1, ())⟩ fun a => .store (t := i32) v (.var a.1) k
    wp Γ Q X
      (.group (sig := [[i32, i32, i32, i32]]) (fun Js => .cons (fun p =>
        .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.2.2.2.1, .var n_orig', ())⟩ fun c0 =>
        .jnz (.var c0.1)
          (.let_ ⟨.zext 32 64, (.var p.2.2.2.1, ())⟩ fun z0 =>
           .let_ ⟨.mul i64, (.var z0.1, .imm 4, ())⟩ fun o0 =>
           .let_ ⟨.add i64, (.var pCs, .var o0.1, ())⟩ fun a0 => .load i32 (.var a0.1) fun ld4 =>
           .group (sig := [[i32, i32, i32]]) (fun _ => .cons (fun q =>
             .let_ ⟨.add i32, (.var p.2.2.2.1, .imm 1, ())⟩ fun n1 =>
             .jump Js.1 (.var q.1, .var q.2.1, .var q.2.2.1, .var n1.1, ())) .nil) fun Js1 =>
             .let_ ⟨.and i32, (.var ld4, .imm 32768, ())⟩ fun m1 =>
             .let_ ⟨.cmp .ne i32 .bool rfl, (.var m1.1, .imm 0, ())⟩ fun b1 =>
             .jnz (.var b1.1)
               (.let_ ⟨.and i32, (.var ld4, .imm 16383, ())⟩ fun sz =>
                .let_ ⟨.zext 32 64, (.var p.2.2.2.1, ())⟩ fun z1 =>
                .let_ ⟨.mul i64, (.var z1.1, .imm 4, ())⟩ fun o1 =>
                .let_ ⟨.add i64, (.var pCo, .var o1.1, ())⟩ fun a1 =>
                .load i32 (.var a1.1) fun src =>
                .group (sig := [[]]) (fun _ => .cons (fun _ =>
                  stIdx pCo (.var p.1) (.var p.2.1) (stIdx pCs (.var p.1) (.var sz.1)
                  (.let_ ⟨.zext 32 64, (.imm 13, ())⟩ fun z13 =>
                   .let_ ⟨.mul i64, (.var z13.1, .imm 4, ())⟩ fun o13 =>
                   .let_ ⟨.add i64, (.var kPtr, .var o13.1, ())⟩ fun a13 =>
                   .let_ ⟨.add i32, (.var p.2.1, .var sz.1, ())⟩ fun asz =>
                   .store (t := i32) (.var asz.1) (.var a13.1)
                   (.let_ ⟨.zext 32 64, (.imm 1, ())⟩ fun z1' =>
                    .let_ ⟨.mul i64, (.var z1'.1, .imm 4, ())⟩ fun o1' =>
                    .let_ ⟨.add i64, (.var kPtr, .var o1'.1, ())⟩ fun a1' =>
                    .let_ ⟨.add i32, (.var p.1, .imm 1, ())⟩ fun nc1 =>
                    .store (t := i32) (.var nc1.1) (.var a1'.1)
                    (.group (sig := [[i32]]) (fun _ => .cons (fun pu =>
                      .let_ ⟨.add i32, (.var p.1, .imm 1, ())⟩ fun u1 =>
                      .let_ ⟨.add i32, (.var p.2.1, .var sz.1, ())⟩ fun u2 =>
                      .jump Js1.1 (.var u1.1, .var u2.1, .var pu.1, ())) .nil) fun Jt =>
                      .let_ ⟨.cmp .eq i32 .bool rfl, (.var sz.1, .imm 1, ())⟩ fun ce1 =>
                      .jnz (.var ce1.1)
                        (.group (sig := [[i32]])
                          (fun _ => .cons (fun pu => .jump Jt.1 (.var pu.1, ())) .nil)
                          fun Jt2 =>
                          .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.2.2.1, .var E.mv32, ())⟩ fun cu =>
                          .jnz (.var cu.1)
                            (stIdx pUn (.var p.2.2.1) (.var p.1)
                              (.let_ ⟨.add i32, (.var p.2.2.1, .imm 1, ())⟩ fun nu1 =>
                               stIdx kPtr (.imm 29) (.var nu1.1) (.jump Jt2.1 (.var nu1.1, ()))))
                            (.jump Jt2.1 (.var p.2.2.1, ())))
                        (.group (sig := [[]])
                          (fun _ => .cons (fun _ => .jump Jt.1 (.var p.2.2.1, ())) .nil)
                          fun Jt2 =>
                          .let_ ⟨.cmp .uge i32 .bool rfl, (.var sz.1, .imm 2, ())⟩ fun cg2 =>
                          .jnz (.var cg2.1)
                            (.let_ ⟨.zext 32 64, (.var p.2.1, ())⟩ fun zd =>
                             .let_ ⟨.mul i64, (.var zd.1, .imm 4, ())⟩ fun od =>
                             .let_ ⟨.add i64, (.var pAr, .var od.1, ())⟩ fun ad =>
                             .load i32 (.var ad.1) fun ld0 =>
                             .let_ ⟨.add i32, (.var p.2.1, .imm 1, ())⟩ fun d1 =>
                             .let_ ⟨.zext 32 64, (.var d1.1, ())⟩ fun zd1 =>
                             .let_ ⟨.mul i64, (.var zd1.1, .imm 4, ())⟩ fun od1 =>
                             .let_ ⟨.add i64, (.var pAr, .var od1.1, ())⟩ fun ad1 =>
                             .load i32 (.var ad1.1) fun ld1 =>
                             .call (as := [i64, i32, i32, i32]) (bs := []) "kitten_watch_clause"
                               (.var kPtr, .var p.1, .var ld0, .var ld1, ())
                               fun _ => .jump Jt2.1 ())
                            (.jump Jt2.1 ()))))))) .nil) fun Js2 =>
                  .let_ ⟨.cmp .ne i32 .bool rfl, (.var p.2.1, .var src, ())⟩ fun cne =>
                  .jnz (.var cne.1)
                    (.group (sig := [[i32]]) (fun Jcp => .cons (fun pm =>
                      .let_ ⟨.cmp .ult i32 .bool rfl, (.var pm.1, .var sz.1, ())⟩ fun cm =>
                      .jnz (.var cm.1)
                        (.let_ ⟨.add i32, (.var p.2.1, .var pm.1, ())⟩ fun d1 =>
                         .let_ ⟨.zext 32 64, (.var d1.1, ())⟩ fun d2 =>
                         .let_ ⟨.mul i64, (.var d2.1, .imm 4, ())⟩ fun d3 =>
                         .let_ ⟨.add i64, (.var pAr, .var d3.1, ())⟩ fun da =>
                         .let_ ⟨.add i32, (.var src, .var pm.1, ())⟩ fun s1 =>
                         .let_ ⟨.zext 32 64, (.var s1.1, ())⟩ fun s2 =>
                         .let_ ⟨.mul i64, (.var s2.1, .imm 4, ())⟩ fun s3 =>
                         .let_ ⟨.add i64, (.var pAr, .var s3.1, ())⟩ fun sa =>
                         .load i32 (.var sa.1) fun ld =>
                         .store (t := i32) (.var ld) (.var da.1)
                           (.let_ ⟨.add i32, (.var pm.1, .imm 1, ())⟩ fun pn =>
                            .jump Jcp.1 (.var pn.1, ())))
                        (.jump Js2.1 ())) .nil) fun Jcp => .jump Jcp.1 (.imm 0, ()))
                    (.jump Js2.1 ()))
               (.jump Js1.1 (.var p.1, .var p.2.1, .var p.2.2.1, ())))
          (.ret (.var p.1, ()))) .nil)
      fun Js => .jump Js.1 (.imm 0, .imm 0, .imm 0, .imm 0, ())) m0 := by
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0; have hac32 := ks_acap32 hE
  have hmc32 : E.maxCl < 2 ^ 32 := Nat.lt_of_le_of_lt (kittenSub_maxCl_bounds hE).2 (by decide)
  let curOff (cid : Nat) : Nat :=
    if cid < ks0.nc.toNat then kittenClauseOff ks0 cid else ks0.alen.toNat
  refine wp_while_state (ts := [i32, i32, i32, i32]) (α := Nat × KittenState)
    (fun p => (p.2.nc, p.2.alen, p.2.hdrTail[4]?.getD 0#32, BitVec.ofNat 32 p.1, ()))
    (fun p => n_orig'.toNat - p.1)
    (fun p mp => p.1 ≤ n_orig'.toNat ∧ p.2.nc.toNat ≤ p.1 ∧
      KittenInv E.cap P p.2 ∧ KittenTrailSynced p.2 ∧ p.2.max_v = E.mv32 ∧ p.2.nv = ks0.nv ∧
      p.2.nassump = 0#32 ∧ p.2.acap = ks0.acap ∧ p.2.alen.toNat ≤ curOff p.1 ∧
      (∀ c, p.1 ≤ c → c < n_orig'.toNat → p.2.clOff[c]? = ks0.clOff[c]? ∧
        (p.2.clSz[c]?.getD 0#32 &&& 0x3FFF#32) = (ks0.clSz[c]?.getD 0#32 &&& 0x3FFF#32)) ∧
      (∀ j, curOff p.1 ≤ j → j < ks0.alen.toNat → p.2.arena[j]? = ks0.arena[j]?) ∧
      K3ShrinkMem E kPtr p.2 Rtail mp)
    (fun _ hJc => head_wp_jump rfl
      (by dsimp only [vals, Arg.val]; rw [hst0_nc, hst0_al, hst0_nu]; rfl) <|
      hJc (0, st0) m0 ⟨Nat.zero_le _, by rw [hst0_nc]; exact Nat.zero_le _, hst0_inv, hst0_sync,
        hst0_mv, hst0_nv, hst0_na, hst0_ac, by rw [hst0_al]; exact Nat.zero_le _,
        fun c _ hc =>
          ⟨by rw [hco0], hmask0 c (Nat.lt_of_lt_of_le hc (Nat.le_trans hn_le hcl0.nc_le))⟩,
        fun _ _ _ => by rw [har0], hm_st0⟩) ?_
  rintro _ ⟨cid, st⟩ mc ⟨hcid_le, hnc_le, hst_inv, hst_sync, hst_mv, hst_nv, hst_na,
    hst_ac, hdst_le, hrem_cl, hrem_ar, hmc⟩ ihc; rw [Blocks.get_here]
  have hbc : (BitVec.ofNat 32 cid).toNat = cid :=
    ks_ofNat32 (Nat.lt_of_le_of_lt hcid_le n_orig'.isLt)
  have hst_sh := kittenInv_shapes_at hE hst_inv hst_mv
  refine ks_jnz_ult32 rfl rfl (fun hcid_lt0 => ?_) fun _ =>
    head_wp_ret rfl (hcont st.nc st mc hst_inv hst_mv hst_na rfl hst_nv hst_ac hmc)
  have hcid_lt : cid < n_orig'.toNat := hbc ▸ hcid_lt0
  have hcid_ks : cid < ks0.nc.toNat := Nat.lt_of_lt_of_le hcid_lt hn_le
  have hcid_mc : cid < E.maxCl := Nat.lt_of_lt_of_le hcid_ks hcl0.nc_le
  have hcid_cs : cid < st.clSz.length := hst_sh.clSz_len.symm ▸ hcid_mc
  have hcid_co : cid < st.clOff.length := hst_sh.clOff_len.symm ▸ hcid_mc
  have hstep_off : curOff cid ≤ curOff (cid + 1) := by
    dsimp only [curOff]; rw [ite_eq_left hcid_ks]
    exact Nat.le_trans (Nat.le_add_right _ _) (k3s_curOff_step hcl0 hcid_ks)
  dsimp only [K3ShrinkMem] at hmc
  refine ks_ld32_a rfl hbc hcid_cs (k2i_pull6 ▸ hmc) <|
    wp_join_state (ts := [i32, i32, i32]) (α := KittenState)
      (fun s => (s.nc, s.alen, s.hdrTail[4]?.getD 0#32, ()))
      (fun s ms => s.nc.toNat ≤ cid + 1 ∧ KittenInv E.cap P s ∧ KittenTrailSynced s ∧
        s.max_v = E.mv32 ∧ s.nv = ks0.nv ∧ s.nassump = 0#32 ∧ s.acap = ks0.acap ∧
        s.alen.toNat ≤ curOff (cid + 1) ∧
        (∀ c, cid + 1 ≤ c → c < n_orig'.toNat → s.clOff[c]? = ks0.clOff[c]? ∧
          (s.clSz[c]?.getD 0#32 &&& 0x3FFF#32) = (ks0.clSz[c]?.getD 0#32 &&& 0x3FFF#32)) ∧
        (∀ j, curOff (cid + 1) ≤ j → j < ks0.alen.toNat → s.arena[j]? = ks0.arena[j]?) ∧
        K3ShrinkMem E kPtr s Rtail ms)
      (fun _ s ms ⟨hs_nc, hs_i, hs_s, hs_mv, hs_nv, hs_na, hs_ac, hs_al, hs_cl, hs_ar, hms⟩ => by
        rw [Blocks.get_here]
        refine head_wp_add rfl rfl <| head_wp_jump rfl ?_
          (ihc (cid + 1, s) ms (Nat.sub_lt_sub_left hcid_lt (Nat.lt_succ_self cid))
            ⟨hcid_lt, hs_nc, hs_i, hs_s, hs_mv, hs_nv, hs_na, hs_ac, hs_al, hs_cl, hs_ar, hms⟩)
        dsimp only [vals, Arg.val]
        rw [ks_ofNat32_add1 (Nat.lt_of_le_of_lt hcid_lt n_orig'.isLt)])
      fun _ hJ1 => head_wp_and rfl rfl <| ks_jnz_ne32 rfl rfl (fun _ => ?_) fun _ =>
        head_wp_jump rfl rfl <| hJ1 st mc ⟨Nat.le_trans hnc_le (Nat.le_succ cid), hst_inv, hst_sync,
          hst_mv, hst_nv, hst_na, hst_ac, Nat.le_trans hdst_le hstep_off,
          fun c hc1 hc2 => hrem_cl c (Nat.le_of_succ_le hc1) hc2,
          fun j hj1 hj2 => hrem_ar j (Nat.le_trans hstep_off hj1) hj2, hmc⟩
  let raw := st.clSz[cid]'hcid_cs; let sz := raw &&& 16383#32; let src := st.clOff[cid]'hcid_co
  have hrem_c := hrem_cl cid (Nat.le_refl _) hcid_lt
  have hsz_eq : sz = (ks0.clSz[cid]?.getD 0#32 &&& 0x3FFF#32) := by
    dsimp only [sz, raw]
    rw [← Option.getD_some (a := st.clSz[cid]'hcid_cs) (b := 0#32),
      ← List.getElem?_eq_getElem hcid_cs]; exact hrem_c.2
  have hsz_nat : sz.toNat = kittenClauseSize ks0 cid := by rw [hsz_eq]; rfl
  have hsz_max : sz.toNat ≤ 16383 := by
    dsimp only [sz]; rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
  have hsrc_eq : src.toNat = kittenClauseOff ks0 cid := by
    unfold kittenClauseOff; rw [← hrem_c.1, List.getElem?_eq_getElem hcid_co, Option.getD_some]
  have hwf0 := hcl0.cl_wf cid hcid_ks
  have hcur_eq : curOff cid = src.toNat := by dsimp only [curOff]; rw [ite_eq_left hcid_ks, hsrc_eq]
  have hdst_le_src : st.alen.toNat ≤ src.toNat := hcur_eq ▸ hdst_le
  have hcur1_ge : src.toNat + sz.toNat ≤ curOff (cid + 1) := by
    dsimp only [curOff]; rw [hsrc_eq, hsz_nat]; exact k3s_curOff_step hcl0 hcid_ks
  have hco_le : curOff (cid + 1) ≤ ks0.alen.toNat := by
    dsimp only [curOff]; by_cases h1 : cid + 1 < ks0.nc.toNat
    · rw [ite_eq_left h1]; exact Nat.le_trans (Nat.le_add_right _ _) (hcl0.cl_wf (cid + 1) h1).1
    · rw [ite_eq_right h1]; exact Nat.le_refl _
  have hdst_sum_le : st.alen.toNat + sz.toNat ≤ curOff (cid + 1) :=
    Nat.le_trans (Nat.add_le_add_right hdst_le_src sz.toNat) hcur1_ge
  have hfit : st.alen.toNat + sz.toNat ≤ E.acap :=
    Nat.le_trans hdst_sum_le (Nat.le_trans hco_le hcl0.alen_le)
  have hdst_next : (st.alen + sz).toNat ≤ curOff (cid + 1) := by
    rw [ks_add32 (Nat.lt_of_le_of_lt hfit hac32)]; exact hdst_sum_le
  have hsrc_fit : src.toNat + sz.toNat ≤ st.arena.length :=
    hst_sh.arena_len.symm ▸ Nat.le_trans hcur1_ge (Nat.le_trans hco_le hcl0.alen_le)
  let lits := (ks0.arena.drop (kittenClauseOff ks0 cid)).take (kittenClauseSize ks0 cid)
  have hlits_len : lits.length = sz.toNat := by
    have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
    dsimp only [lits]; rw [List.length_take, List.length_drop, hsz_nat, hsh0.arena_len]
    exact Nat.min_eq_left (Nat.le_sub_of_add_le
      (Nat.add_comm _ _ ▸ Nat.le_trans hwf0.1 hcl0.alen_le))
  have hlits_bnd : ∀ j < sz.toNat, (lits[j]?.getD 0#32).toNat < 2 * st.nv.toNat := fun j hj => by
    rw [hst_nv, List.getElem?_eq_getElem (hlits_len.symm ▸ hj), Option.getD_some]
    exact hwf0.2.1 _ (List.mem_map_of_mem (List.getElem_mem (hlits_len.symm ▸ hj)))
  have hnc_lt : st.nc.toNat < E.maxCl := Nat.lt_of_le_of_lt hnc_le hcid_mc
  have hnc_next : (st.nc + 1#32).toNat ≤ cid + 1 := by
    rw [ks_add32_1 (Nat.lt_of_le_of_lt hnc_lt hmc32)]; exact Nat.succ_le_succ hnc_le
  refine head_wp_and (va := raw) (vb := 16383#32) rfl rfl <|
    ks_ld32_a rfl hbc hcid_co (k2i_pull5 ▸ hmc) <|
    wp_join0 (fun m2 => ∃ ar' : List (BitVec 32), ar'.length = E.acap ∧
      (∀ j < st.alen.toNat, ar'[j]? = st.arena[j]?) ∧
      (∀ j < sz.toNat, ar'[st.alen.toNat + j]? = lits[j]?) ∧
      (sz = 0#32 → ar' = st.arena) ∧
      (∀ j, curOff (cid + 1) ≤ j → j < ks0.alen.toNat → ar'[j]? = ks0.arena[j]?) ∧
      K3ShrinkMem E kPtr { st with arena := ar' } Rtail m2) ?_ ?_
  · intro _ m2 ⟨ar', har'_len, har_old, har_new, hsz0_ar, har_hi, hm2⟩; rw [Blocks.get_here]
    exact k3s_compact_kept_tail_wp hWatch hE hst_inv hst_sync hst_mv hst_na hnc_lt hsz_max hfit
      hlits_len har'_len har_old har_new hsz0_ar hlits_bnd hwf0.2.2.1 hm2
      fun stF mF ⟨hiF, hsyF, hncF, halF, hmvF, hnvF, hnaF, hacF, hremF, harF, hmF⟩ => by
        rw [← hncF, ← halF]
        refine hJ1 stF mF ⟨hncF.symm ▸ hnc_next, hiF, hsyF, hmvF, hnvF.trans hst_nv, hnaF,
          hacF.trans hst_ac, halF.symm ▸ hdst_next, fun c hc1 hc2 => ?_,
          fun j hj1 hj2 => harF.symm ▸ har_hi j hj1 hj2, hmF⟩
        have hrc := hremF c (Nat.lt_of_le_of_lt hnc_le hc1)
          (Nat.lt_of_lt_of_le hc2 (Nat.le_trans hn_le hcl0.nc_le))
        have hcc := hrem_cl c (Nat.le_of_succ_le hc1) hc2
        exact ⟨hrc.1.trans hcc.1, hrc.2.symm ▸ hcc.2⟩
  · intro _ hJ2
    refine ks_jnz_ne32 (va := st.alen) (vb := src) rfl rfl (fun hne => ?_) fun heq_ds =>
      head_wp_jump rfl rfl <| hJ2 mc ⟨st.arena, hst_sh.arena_len, fun _ _ => rfl, (fun j hj => by
        rw [heq_ds, hrem_ar (src.toNat + j) (hcur_eq.symm ▸ Nat.le_add_right src.toNat j)
          (Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left (hsz_nat ▸ hj) src.toNat) (hsrc_eq.symm ▸ hwf0.1))]
        dsimp only [lits]
        rw [List.getElem?_take_of_lt (hsz_nat.symm ▸ hj), List.getElem?_drop, hsrc_eq]),
        fun _ => rfl, fun j hj1 hj2 => hrem_ar j (Nat.le_trans hstep_off hj1) hj2, hmc⟩
    have hlt_ds : st.alen.toNat < src.toNat :=
      Nat.lt_of_le_of_ne hdst_le_src fun he => hne (BitVec.eq_of_toNat_eq he)
    refine k3s_compact_copy_loop_wp hlt_ds (hst_sh.arena_len.symm ▸ hac32) hsrc_fit
      (fun j hj1 hj2 => hrem_ar j (hcur_eq.symm ▸ hj1)
        (Nat.lt_of_lt_of_le hj2 (hsrc_eq.symm ▸ hsz_nat.symm ▸ hwf0.1)))
      (k2i_pull9 ▸ hmc) fun ar' m_cp hcp_len hlow hmid hhigh hm_cp =>
      head_wp_jump rfl rfl <| hJ2 m_cp ⟨ar', hcp_len.trans hst_sh.arena_len, hlow,
        (fun j hj => by
          rw [hmid j hj]; dsimp only [lits]
          rw [List.getElem?_take_of_lt (hsz_nat.symm ▸ hj), List.getElem?_drop, hsrc_eq]),
        (fun hsz0 => List.ext_getElem hcp_len fun j hj1 hj2 => by
          rw [← Option.some_inj, ← List.getElem?_eq_getElem hj1, ← List.getElem?_eq_getElem hj2]
          by_cases hjd : j < st.alen.toNat
          · exact hlow j hjd
          · exact hhigh j (by change st.alen.toNat + sz.toNat ≤ j
                              rw [hsz0, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero]
                              exact Nat.le_of_not_lt hjd) hj2),
        (fun j hj1 hj2 => by
          rw [hhigh j (Nat.le_trans hdst_sum_le hj1)
            (hst_sh.arena_len.symm ▸ Nat.lt_of_lt_of_le hj2 hcl0.alen_le)]
          exact hrem_ar j (Nat.le_trans hstep_off hj1) hj2),
        (by dsimp only [K3ShrinkMem]; exact k2i_pull9.symm ▸ hm_cp)⟩

/-! ## 5. Factored Prologue & Top-Level WP Theorem -/

private theorem k3s_prologue_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {P : (Nat → Bool) → Prop} {h : FullHdr} {hp : BitVec 64} {n_orig top_off core_cnt : BitVec 32}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m0 : Mem 64}
    (cont : BitVec 64 → BitVec 32 → BitVec 32 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → Expr Val Cont [i32])
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hpre : KittenShrinkPre P h scr top_off core_cnt)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m0)
    (hCont :
      let L := kittenLayoutOfCap h.scratch_cap.toNat
      let ks0 := kittenStateOfScratch L scr
      let E := kittenSubOf L ks0.max_v.toNat
      let kPtr := L.kPtr h.scratch_buf
      let Rtail := Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)
      E.Valid → KittenInv E.cap P ks0 → ks0.max_v = E.mv32 → K3ShrinkMem E kPtr ks0 Rtail m0 →
      ∀ n_orig' : BitVec 32, n_orig'.toNat ≤ ks0.nc.toNat →
        wp Γ Q X (cont kPtr E.mv32 ks0.nv
          (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
          (kPtr + BitVec.ofNat 64 (4 * E.oVals)) (kPtr + BitVec.ofNat 64 (4 * E.oWHead))
          (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) (kPtr + BitVec.ofNat 64 (4 * E.oClSz))
          (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) (kPtr + BitVec.ofNat 64 (4 * E.oUnits))
          (kPtr + BitVec.ofNat 64 (4 * E.oArena)) n_orig') m0) :
    let ptrS (b : BitVec 64) (i : Arg Val i32) (f : BitVec 64 → Expr Val Cont [i32]) :=
      Expr.let_ ⟨.zext 32 64, (i, ())⟩ fun z => .let_ ⟨.mul i64, (.var z.1, .imm 4, ())⟩ fun o =>
      .let_ ⟨.add i64, (.var b, .var o.1, ())⟩ fun a => f a.1
    let ldH (b : BitVec 64) (i : BitVec 32) (f : BitVec 32 → Expr Val Cont [i32]) :=
      ptrS b (.imm i) fun a => .load i32 (.var a) f
    wp Γ Q X
      (.let_ ⟨.add i64, (.var hp, .imm 928, ())⟩ fun ps => .load i64 (.var ps.1) fun sc =>
       .call (as := [i64]) (bs := [i64]) "kitten_max_vars" (.var sc, ()) fun mv64 =>
       .let_ ⟨.trunc 64 32, (.var mv64.1, ())⟩ fun mvc =>
       .let_ ⟨.cmp .eq i32 .bool rfl, (.var mvc.1, .imm 0, ())⟩ fun cz =>
       .jnz (.var cz.1) (.ret (.imm 0, ()))
         (.let_ ⟨.add i64, (.var hp, .imm 920, ())⟩ fun pb => .load i64 (.var pb.1) fun sb =>
          .let_ ⟨.shl i32, (.var mvc.1, .imm 1, ())⟩ fun s1 =>
          .let_ ⟨.add i32, (.imm 1280, .var s1.1, ())⟩ fun s2 =>
          ptrS sb (.var s2.1) fun k =>
          ldH k 21 fun mv => ldH k 23 fun mc => ldH k 0 fun nv =>
          ptrS k (.imm 32) fun lvl =>
          .let_ ⟨.add i32, (.imm 32, .var mv, ())⟩ fun r0 => ptrS k (.var r0.1) fun rsn =>
          .let_ ⟨.mul i32, (.imm 10, .var mv, ())⟩ fun v0 =>
          .let_ ⟨.add i32, (.imm 32, .var v0.1, ())⟩ fun v1 => ptrS k (.var v1.1) fun vals =>
          .let_ ⟨.mul i32, (.imm 10, .var mv, ())⟩ fun w0 =>
          .let_ ⟨.add i32, (.imm 32, .var w0.1, ())⟩ fun w1 =>
          .let_ ⟨.lshr i32, (.var mv, .imm 1, ())⟩ fun w2 =>
          .let_ ⟨.add i32, (.var w1.1, .var w2.1, ())⟩ fun w3 => ptrS k (.var w3.1) fun whead =>
          .let_ ⟨.mul i32, (.imm 12, .var mv, ())⟩ fun c0 =>
          .let_ ⟨.add i32, (.imm 32, .var c0.1, ())⟩ fun c1 =>
          .let_ ⟨.lshr i32, (.var mv, .imm 1, ())⟩ fun c2 =>
          .let_ ⟨.add i32, (.var c1.1, .var c2.1, ())⟩ fun c3 =>
          .let_ ⟨.shl i32, (.var mc, .imm 2, ())⟩ fun c4 =>
          .let_ ⟨.add i32, (.var c3.1, .var c4.1, ())⟩ fun c5 => ptrS k (.var c5.1) fun cl_off =>
          ptrS cl_off (.var mc) fun cl_sz => ptrS cl_sz (.var mc) fun wtail =>
          ptrS cl_sz (.var mc) fun u0 => .let_ ⟨.shl i32, (.var mv, .imm 1, ())⟩ fun u1 =>
          ptrS u0 (.var u1.1) fun units =>
          ptrS cl_sz (.var mc) fun a0 => .let_ ⟨.mul i32, (.imm 3, .var mv, ())⟩ fun a1 =>
          ptrS a0 (.var a1.1) fun arena =>
          .group (sig := [[i32]]) (fun _ => .cons (fun p =>
            cont k mv nv lvl rsn vals whead cl_off cl_sz wtail units arena p.1) .nil) fun Jnu =>
            ldH k 1 fun nc0 =>
            .let_ ⟨.cmp .ugt i32 .bool rfl, (.var n_orig, .var nc0, ())⟩ fun cgt =>
            .jnz (.var cgt.1) (ldH k 1 fun nc1 => .jump Jnu.1 (.var nc1, ()))
              (.jump Jnu.1 (.var n_orig, ())))) m0 := by
  dsimp only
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
  have hm1 : K3ShrinkMem E kPtr ks0 Rtail m0 := k3s_mem_in hpre hm0
  have hm0_hdr : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf scr ⋆ R)) m0 :=
    sep_assoc (Eq (h.At hp)) _ R ▸ hm0
  have hsh := kittenInv_shapes_at hE hinv hmv; have hcl := kittenInv_clauses_at hE hinv hmv
  have hkh0 : (kittenHdrWords ks0).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  refine ks_ld_fhdr (by decide) h.slice_scratch_cap hm0_hdr <|
    head_wp_call (vs := (h.scratch_cap, ())) rfl <| hMaxV _ _ _ _ <|
    head_wp_trunc (va := BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)) rfl (by decide) <|
    ks_jnz_eq32 (va := BitVec.setWidth 32 (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)))
      (vb := 0#32) rfl rfl (fun hz => by
      rw [hmv_eq] at hz
      have h0 := congrArg BitVec.toNat hz; rw [kittenLayout_mv32_toNat hL] at h0
      exact absurd h0 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 512) hL.1)))
    fun _ => ?_
  dsimp only; rw [hmv_eq]
  refine ks_ld_fhdr (by decide) h.slice_scratch_buf hm0_hdr <|
    head_wp_shl_imm (va := L.mv32) (c := 1) rfl (by decide) <|
    head_wp_add (va := 1280#32) (vb := L.mv32 <<< (1 : Nat)) rfl rfl <|
    ks_ptr_step (voff := 1280 + L.mv32 <<< (1 : Nat)) rfl ?_
  have hkPtr_eq : h.scratch_buf + BitVec.setWidth 64 (1280 + L.mv32 <<< (1 : Nat)) * 4 = kPtr :=
    k1_flip_kPtr_eq_c0 L hL h.scratch_buf
  dsimp only; rw [hkPtr_eq]
  have h21 : (kittenHdrWords ks0)[21]'(hkh0.symm ▸ (by decide : 21 < 32)) = E.mv32 := by
    rw [← hmv]; rfl
  have h23 : (kittenHdrWords ks0)[23]'(hkh0.symm ▸ (by decide : 23 < 32)) = E.mc32 := hcl.max_cl_eq
  have h0w : (kittenHdrWords ks0)[0]'(hkh0.symm ▸ (by decide : 0 < 32)) = ks0.nv := rfl
  have h1w : (kittenHdrWords ks0)[1]'(hkh0.symm ▸ (by decide : 1 < 32)) = ks0.nc := rfl
  refine ks_ld32_a (n := 21) rfl rfl (hkh0.symm ▸ (by decide : 21 < 32)) hm1 <|
    ks_ld32_a (n := 23) rfl rfl (hkh0.symm ▸ (by decide : 23 < 32)) hm1 <|
    ks_ld32_a (n := 0) rfl rfl (hkh0.symm ▸ (by decide : 0 < 32)) hm1 ?_
  rw [h21, h23, h0w]
  refine ks_ptr_step rfl <| head_wp_add rfl rfl <| ks_ptr_step rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| ks_ptr_step rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_lshr_imm (c := 1) rfl (by decide) <|
    head_wp_add rfl rfl <| ks_ptr_step rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_lshr_imm (c := 1) rfl (by decide) <|
    head_wp_add rfl rfl <| head_wp_shl_imm (c := 2) rfl (by decide) <| head_wp_add rfl rfl <|
    ks_ptr_step rfl <| ks_ptr_step rfl <| ks_ptr_step rfl <|
    ks_ptr_step rfl <| head_wp_shl_imm (c := 1) rfl (by decide) <| ks_ptr_step rfl <|
    ks_ptr_step rfl <| head_wp_mul rfl rfl <| ks_ptr_step rfl ?_
  dsimp only [Arg.val]
  rw [k1_ptr_lvl kPtr (E := E), k1_ptr_rsn kPtr hE, k1_ptr_vals kPtr hE, k1_ptr_whead kPtr hE,
    k3s_ptr_cloff kPtr hE, k1_ptr_clsz_step kPtr hE, k1_ptr_units_step kPtr hE,
    k1_ptr_arena_step kPtr hE, k1_ptr_wtail_step kPtr hE]
  refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
    (fun nu m' => nu.toNat ≤ ks0.nc.toNat ∧ m' = m0)
    (fun _ n_orig' _ ⟨hn_le, rfl⟩ => by
      rw [Blocks.get_here]; exact hCont hE hinv hmv hm1 n_orig' hn_le)
    fun _ hJnu => ks_ld32_a (n := 1) rfl rfl (hkh0.symm ▸ (by decide : 1 < 32)) hm1 <|
      ks_jnz_ugt32 rfl rfl
        (fun _ => ks_ld32_a (n := 1) rfl rfl (hkh0.symm ▸ (by decide : 1 < 32)) hm1 <|
          head_wp_jump rfl rfl (h1w ▸ hJnu ks0.nc m0 ⟨Nat.le_refl _, rfl⟩))
        fun hle => head_wp_jump rfl rfl (hJnu n_orig m0 ⟨h1w ▸ hle, rfl⟩)

public theorem kitten_shrink_to_clausal_core_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hWatch : Γ.Has "kitten_watch_clause" kittenWatchClauseSpec) :
    ∀ args m Q X, kittenShrinkToClausalCoreSpec args m Q X →
      Func.wp Γ kitten_shrink_to_clausal_core_body args m Q X := by
  rintro ⟨hp, n_orig, top_off, core_cnt, ⟨⟩⟩ m0 Q X ⟨P, h, scr, R, hpre, hm0, hQ⟩
  let stIdx (base : BitVec 64) (i v : Arg Val i32) (k : Expr Val Cont [i32]) :=
    Expr.let_ ⟨.zext 32 64, (i, ())⟩ fun z => .let_ ⟨.mul i64, (.var z.1, .imm 4, ())⟩ fun o =>
    .let_ ⟨.add i64, (.var base, .var o.1, ())⟩ fun a => .store (t := i32) v (.var a.1) k
  let fillFF (ptr : BitVec 64) (lim : BitVec 32) (k : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
    .group (sig := [[i32]]) (fun Js => .cons (fun p =>
      .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.1, .var lim, ())⟩ fun c =>
      .jnz (.var c.1) (stIdx ptr (.var p.1) (.imm 4294967295)
        (.let_ ⟨.add i32, (.var p.1, .imm 1, ())⟩ fun n => .jump Js.1 (.var n.1, ()))) k) .nil)
      fun Js => .jump Js.1 (.imm 0, ())
  let body (k : BitVec 64) (mv nv : BitVec 32)
      (pLvl pRsn pVals pWHead pClOff pClSz pWTail pUnits pArena : BitVec 64)
      (n_orig' : BitVec 32) : Expr Val Cont [i32] :=
    let compact := .group (sig := [[i32, i32, i32, i32]]) (fun Js => .cons (fun p =>
      .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.2.2.2.1, .var n_orig', ())⟩ fun c0 =>
      .jnz (.var c0.1)
        (.let_ ⟨.zext 32 64, (.var p.2.2.2.1, ())⟩ fun z0 =>
         .let_ ⟨.mul i64, (.var z0.1, .imm 4, ())⟩ fun o0 =>
         .let_ ⟨.add i64, (.var pClSz, .var o0.1, ())⟩ fun a0 => .load i32 (.var a0.1) fun ld4 =>
         .group (sig := [[i32, i32, i32]]) (fun _ => .cons (fun q =>
           .let_ ⟨.add i32, (.var p.2.2.2.1, .imm 1, ())⟩ fun n1 =>
           .jump Js.1 (.var q.1, .var q.2.1, .var q.2.2.1, .var n1.1, ())) .nil) fun Js1 =>
           .let_ ⟨.and i32, (.var ld4, .imm 32768, ())⟩ fun m1 =>
           .let_ ⟨.cmp .ne i32 .bool rfl, (.var m1.1, .imm 0, ())⟩ fun b1 =>
           .jnz (.var b1.1)
             (.let_ ⟨.and i32, (.var ld4, .imm 16383, ())⟩ fun sz =>
              .let_ ⟨.zext 32 64, (.var p.2.2.2.1, ())⟩ fun z1 =>
              .let_ ⟨.mul i64, (.var z1.1, .imm 4, ())⟩ fun o1 =>
              .let_ ⟨.add i64, (.var pClOff, .var o1.1, ())⟩ fun a1 =>
              .load i32 (.var a1.1) fun src =>
              .group (sig := [[]]) (fun _ => .cons (fun _ =>
                stIdx pClOff (.var p.1) (.var p.2.1) (stIdx pClSz (.var p.1) (.var sz.1)
                (.let_ ⟨.zext 32 64, (.imm 13, ())⟩ fun z13 =>
                 .let_ ⟨.mul i64, (.var z13.1, .imm 4, ())⟩ fun o13 =>
                 .let_ ⟨.add i64, (.var k, .var o13.1, ())⟩ fun a13 =>
                 .let_ ⟨.add i32, (.var p.2.1, .var sz.1, ())⟩ fun asz =>
                 .store (t := i32) (.var asz.1) (.var a13.1)
                 (.let_ ⟨.zext 32 64, (.imm 1, ())⟩ fun z1' =>
                  .let_ ⟨.mul i64, (.var z1'.1, .imm 4, ())⟩ fun o1' =>
                  .let_ ⟨.add i64, (.var k, .var o1'.1, ())⟩ fun a1' =>
                  .let_ ⟨.add i32, (.var p.1, .imm 1, ())⟩ fun nc1 =>
                  .store (t := i32) (.var nc1.1) (.var a1'.1)
                  (.group (sig := [[i32]]) (fun _ => .cons (fun pu =>
                    .let_ ⟨.add i32, (.var p.1, .imm 1, ())⟩ fun u1 =>
                    .let_ ⟨.add i32, (.var p.2.1, .var sz.1, ())⟩ fun u2 =>
                    .jump Js1.1 (.var u1.1, .var u2.1, .var pu.1, ())) .nil) fun Jt =>
                    .let_ ⟨.cmp .eq i32 .bool rfl, (.var sz.1, .imm 1, ())⟩ fun ce1 =>
                    .jnz (.var ce1.1)
                      (.group (sig := [[i32]])
                        (fun _ => .cons (fun pu => .jump Jt.1 (.var pu.1, ())) .nil)
                        fun Jt2 =>
                        .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.2.2.1, .var mv, ())⟩ fun cu =>
                        .jnz (.var cu.1)
                          (stIdx pUnits (.var p.2.2.1) (.var p.1)
                            (.let_ ⟨.add i32, (.var p.2.2.1, .imm 1, ())⟩ fun nu1 =>
                             stIdx k (.imm 29) (.var nu1.1) (.jump Jt2.1 (.var nu1.1, ()))))
                          (.jump Jt2.1 (.var p.2.2.1, ())))
                      (.group (sig := [[]])
                        (fun _ => .cons (fun _ => .jump Jt.1 (.var p.2.2.1, ())) .nil)
                        fun Jt2 =>
                        .let_ ⟨.cmp .uge i32 .bool rfl, (.var sz.1, .imm 2, ())⟩ fun cg2 =>
                        .jnz (.var cg2.1)
                          (.let_ ⟨.zext 32 64, (.var p.2.1, ())⟩ fun zd =>
                           .let_ ⟨.mul i64, (.var zd.1, .imm 4, ())⟩ fun od =>
                           .let_ ⟨.add i64, (.var pArena, .var od.1, ())⟩ fun ad =>
                           .load i32 (.var ad.1) fun ld0 =>
                           .let_ ⟨.add i32, (.var p.2.1, .imm 1, ())⟩ fun d1 =>
                           .let_ ⟨.zext 32 64, (.var d1.1, ())⟩ fun zd1 =>
                           .let_ ⟨.mul i64, (.var zd1.1, .imm 4, ())⟩ fun od1 =>
                           .let_ ⟨.add i64, (.var pArena, .var od1.1, ())⟩ fun ad1 =>
                           .load i32 (.var ad1.1) fun ld1 =>
                           .call (as := [i64, i32, i32, i32]) (bs := []) "kitten_watch_clause"
                             (.var k, .var p.1, .var ld0, .var ld1, ()) fun _ => .jump Jt2.1 ())
                          (.jump Jt2.1 ()))))))) .nil) fun Js2 =>
                .let_ ⟨.cmp .ne i32 .bool rfl, (.var p.2.1, .var src, ())⟩ fun cne =>
                .jnz (.var cne.1)
                  (.group (sig := [[i32]]) (fun Jcp => .cons (fun pm =>
                    .let_ ⟨.cmp .ult i32 .bool rfl, (.var pm.1, .var sz.1, ())⟩ fun cm =>
                    .jnz (.var cm.1)
                      (.let_ ⟨.add i32, (.var p.2.1, .var pm.1, ())⟩ fun d1 =>
                       .let_ ⟨.zext 32 64, (.var d1.1, ())⟩ fun d2 =>
                       .let_ ⟨.mul i64, (.var d2.1, .imm 4, ())⟩ fun d3 =>
                       .let_ ⟨.add i64, (.var pArena, .var d3.1, ())⟩ fun da =>
                       .let_ ⟨.add i32, (.var src, .var pm.1, ())⟩ fun s1 =>
                       .let_ ⟨.zext 32 64, (.var s1.1, ())⟩ fun s2 =>
                       .let_ ⟨.mul i64, (.var s2.1, .imm 4, ())⟩ fun s3 =>
                       .let_ ⟨.add i64, (.var pArena, .var s3.1, ())⟩ fun sa =>
                       .load i32 (.var sa.1) fun ld =>
                       .store (t := i32) (.var ld) (.var da.1)
                         (.let_ ⟨.add i32, (.var pm.1, .imm 1, ())⟩ fun pn =>
                          .jump Jcp.1 (.var pn.1, ())))
                      (.jump Js2.1 ())) .nil) fun Jcp => .jump Jcp.1 (.imm 0, ()))
                  (.jump Js2.1 ()))
             (.jump Js1.1 (.var p.1, .var p.2.1, .var p.2.2.1, ())))
        (.ret (.var p.1, ()))) .nil) fun Js => .jump Js.1 (.imm 0, .imm 0, .imm 0, .imm 0, ())
    let hdrRst := stIdx k (.imm 2) (.imm 0) (stIdx k (.imm 3) (.imm 0) (stIdx k (.imm 4) (.imm 0)
      (stIdx k (.imm 5) (.var nv)
        (.let_ ⟨.zext 32 64, (.imm 9, ())⟩ fun z9 =>
         .let_ ⟨.mul i64, (.var z9.1, .imm 4, ())⟩ fun o9 =>
         .let_ ⟨.add i64, (.var k, .var o9.1, ())⟩ fun a9 =>
         .let_ ⟨.zext 32 64, (.imm 8, ())⟩ fun z8 =>
         .let_ ⟨.mul i64, (.var z8.1, .imm 4, ())⟩ fun o8 =>
         .let_ ⟨.add i64, (.var k, .var o8.1, ())⟩ fun a8 => .load i32 (.var a8.1) fun ld8 =>
         .store (t := i32) (.var ld8) (.var a9.1)
           (stIdx k (.imm 6) (.imm 0) (stIdx k (.imm 26) (.imm 4294967295)
             (stIdx k (.imm 18) (.imm 0) (stIdx k (.imm 16) (.imm 0) (stIdx k (.imm 17) (.imm 0)
               (stIdx k (.imm 29) (.imm 0) (stIdx k (.imm 1) (.imm 0)
                 (stIdx k (.imm 13) (.imm 0) compact))))))))))))
    let fillLoops := .let_ ⟨.shl i32, (.var nv, .imm 1, ())⟩ fun nl =>
      .group (sig := [[i32]]) (fun Js => .cons (fun p =>
        .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.1, .var nl.1, ())⟩ fun c =>
        .jnz (.var c.1)
          (.let_ ⟨.zext 32 64, (.var p.1, ())⟩ fun e =>
           .let_ ⟨.add i64, (.var pVals, .var e.1, ())⟩ fun a =>
           .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun v =>
           .store (t := i8) (.var v.1) (.var a.1)
             (.let_ ⟨.add i32, (.var p.1, .imm 1, ())⟩ fun n => .jump Js.1 (.var n.1, ())))
          (fillFF pWHead nl.1 (fillFF pWTail nl.1 hdrRst))) .nil) fun Js => .jump Js.1 (.imm 0, ())
    let rstLR := .group (sig := [[i32]]) (fun Js => .cons (fun p =>
      .let_ ⟨.cmp .ult i32 .bool rfl, (.var p.1, .var nv, ())⟩ fun c =>
      .jnz (.var c.1) (stIdx pLvl (.var p.1) (.imm 0) (stIdx pRsn (.var p.1) (.imm 4294967295)
        (.let_ ⟨.add i32, (.var p.1, .imm 1, ())⟩ fun n => .jump Js.1 (.var n.1, ())))) fillLoops)
      .nil) fun Js => .jump Js.1 (.imm 0, ())
    .group (sig := [[i32]]) (fun Js => .cons (fun p1 =>
      .let_ ⟨.cmp .ult i32 .bool rfl, (.var p1.1, .var core_cnt, ())⟩ fun c =>
      .jnz (.var c.1)
        (.let_ ⟨.add i32, (.var top_off, .var p1.1, ())⟩ fun i0 =>
         .let_ ⟨.zext 32 64, (.var i0.1, ())⟩ fun z0 =>
         .let_ ⟨.mul i64, (.var z0.1, .imm 4, ())⟩ fun o0 =>
         .let_ ⟨.add i64, (.var pArena, .var o0.1, ())⟩ fun a0 => .load i32 (.var a0.1) fun dc =>
         .group (sig := [[]]) (fun _ => .cons (fun _ =>
           .let_ ⟨.add i32, (.var p1.1, .imm 1, ())⟩ fun nx => .jump Js.1 (.var nx.1, ())) .nil)
           fun J1 =>
           .let_ ⟨.cmp .ult i32 .bool rfl, (.var dc, .var n_orig', ())⟩ fun cd =>
           .jnz (.var cd.1)
             (.let_ ⟨.zext 32 64, (.var dc, ())⟩ fun z1 =>
              .let_ ⟨.mul i64, (.var z1.1, .imm 4, ())⟩ fun o1 =>
              .let_ ⟨.add i64, (.var pClSz, .var o1.1, ())⟩ fun a1 =>
              .let_ ⟨.zext 32 64, (.var dc, ())⟩ fun z2 =>
              .let_ ⟨.mul i64, (.var z2.1, .imm 4, ())⟩ fun o2 =>
              .let_ ⟨.add i64, (.var pClSz, .var o2.1, ())⟩ fun a2 =>
              .load i32 (.var a2.1) fun ld =>
              .let_ ⟨.or i32, (.var ld, .imm 32768, ())⟩ fun v =>
              .store (t := i32) (.var v.1) (.var a1.1) (.jump J1.1 ()))
             (.jump J1.1 ())) rstLR) .nil) fun Js => .jump Js.1 (.imm 0, ())
  refine ks_func_wp rfl <| k3s_prologue_wp body hMaxV hpre hm0 ?_
  intro L ks0 E kPtr Rtail hE hinv hmv hm1 n_orig' hn_le
  clear hm0
  have hsh := kittenInv_shapes_at hE hinv hmv; have hcl := kittenInv_clauses_at hE hinv hmv
  have hkh0 : (kittenHdrWords ks0).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have hac32 := ks_acap32 hE
  have hpre_list : top_off.toNat + core_cnt.toNat ≤ E.acap := by
    have h1 := hpre.list_le; have h2 := congrArg BitVec.toNat hcl.acap_eq
    rw [ks_ofNat32 hac32] at h2; rwa [h2] at h1
  have hn_mc : n_orig'.toNat ≤ E.maxCl := Nat.le_trans hn_le hcl.nc_le
  have hnv_le : ks0.nv.toNat ≤ E.effV := hcl.nv_le
  have hnl_eq : (ks0.nv <<< (1 : Nat)).toNat = 2 * ks0.nv.toNat :=
    k2i_shl1_toNat ks0.nv (Nat.lt_of_le_of_lt (Nat.le_trans hnv_le (kittenSub_effV_bounds hE).2.1)
      (by decide))
  have hnl_le : (ks0.nv <<< (1 : Nat)).toNat ≤ 2 * E.effV :=
    hnl_eq.symm ▸ Nat.mul_le_mul_left 2 hnv_le
  dsimp only [K3ShrinkMem] at hm1
  dsimp only [body]
  refine k3s_mark_core_loop_wp hE hn_mc hsh.clSz_len hsh.arena_len hpre_list
    (k2i_pull7 ▸ k2i_pull9 ▸ hm1) fun clSzM m_mk hcsM_len hcsM_mask hm_mk => ?_
  have hm_mk1 : K3ShrinkMem E kPtr { ks0 with clSz := clSzM } Rtail m_mk := by
    dsimp only [K3ShrinkMem]; exact k2i_pull9.symm ▸ k2i_pull7.symm ▸ hm_mk
  clear hm1 hm_mk; dsimp only [K3ShrinkMem] at hm_mk1
  refine k3s_reset_lvl_rsn_loop (hsh.lvlArr_len.symm ▸ hnv_le) (hsh.rsn_len.symm ▸ hnv_le)
    (k2i_pull2 ▸ k2i_pull2 ▸ hm_mk1) fun lvl' rsn' m_lr hll hrl hl_p hr_p hm_lr => ?_
  have hm_lr1 :
      K3ShrinkMem E kPtr { ks0 with clSz := clSzM, lvlArr := lvl', rsn := rsn' } Rtail m_lr := by
    dsimp only [K3ShrinkMem]; exact k2i_pull2.symm ▸ k2i_pull2.symm ▸ hm_lr
  clear hm_mk1 hm_lr; dsimp only [K3ShrinkMem] at hm_lr1
  refine head_wp_shl_imm (c := 1) rfl (by decide) <|
    k3s_fill_i8_zero_loop (hsh.vals_len.symm ▸ hnl_le) (k2i_pull3 ▸ hm_lr1)
      fun vals' m_va hvl hvp hm_va =>
    k3s_fill_i32_ff_loop (hsh.whead_len.symm ▸ hnl_le) (k2i_pull4 ▸ k2i_pull3.symm ▸ hm_va)
      fun wh' m_wh hwl hwhp hm_wh =>
    k3s_fill_i32_ff_loop (hsh.wtail_len.symm ▸ hnl_le) (k2i_pull7 ▸ k2i_pull4.symm ▸ hm_wh)
      fun wt' m_wt hwtl hwtp hm_wt => ?_
  have hm_wt1 : K3ShrinkMem E kPtr
      { ks0 with
        clSz := clSzM, lvlArr := lvl', rsn := rsn',
        vals := vals', whead := wh', wtail := wt' } Rtail m_wt := by
    dsimp only [K3ShrinkMem]; exact k2i_pull7.symm ▸ hm_wt
  clear hm_lr1 hm_va hm_wh hm_wt
  refine k3s_hdr_reset_wp hkh0 hm_wt1 fun m_rst hm_st0 => ?_
  have hst0_reset := k3s_hdr_reset_post hE hsh hcl hmv hpre.nassump_zero
    hcsM_len hll hrl hvl hwl hwtl hl_p hr_p
    (fun l hl => hvp l (hnl_eq.symm ▸ hl)) (fun l hl => hwhp l (hnl_eq.symm ▸ hl))
    (fun l hl => hwtp l (hnl_eq.symm ▸ hl))
  exact k3s_compact_loop_wp hWatch hE hinv hmv hn_le (hst0_reset.1 P) hst0_reset.2 hmv rfl
    hpre.nassump_zero rfl rfl rfl
    (by rw [List.getElem?_set_self (by rw [List.length_set, hsh.hdrTail_len]; decide)]; decide)
    rfl rfl hcsM_mask hm_st0 (k3s_post_finish hpre hQ)

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
