/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1AsgnHelpers
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof for `kitten_assign` (`Proofs.Kitten.kitten_assign`)

Direct `FC.Head` proof over polymorphic continuation phases (`0` `ProofPrelude`, `0` `SubExpr`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. Pure Arithmetic & `FC.Head` Micro-Kit -/

private theorem ka_func_wp {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h

private theorem ka_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem ka_addr4 {b : BitVec 64} {idx : BitVec 32} {n : Nat} (hn : idx.toNat = n) :
    b + idx.setWidth 64 * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx.setWidth 64 * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, ka_z64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]

private theorem ka_addr1 {b : BitVec 64} {idx : BitVec 32} {n : Nat} (hn : idx.toNat = n) :
    b + idx.setWidth 64 = b + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [ka_z64, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul, hn,
      Nat.mod_eq_of_lt (hn ▸ Nat.lt_trans idx.isLt (by decide))]

private theorem ka_add32 {a b : BitVec 32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem ka_add32_1 {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 := ka_add32 (b := 1#32) h

private theorem ka_acap_lt {E : KittenSub} (hE : E.Valid) : E.acap < 2 ^ 30 := by
  have hb := (kittenSub_acap_bounds hE).2
  unfold Ref.dimacsBound at hb; exact Nat.lt_trans hb (by decide)

private theorem ka_add_rsz_lt32 {a b : Nat} (ha : a < 2 ^ 30) (hb : b ≤ 0x3FFF) :
    a + b + 1 < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add_of_lt_of_le ha hb) 1) (by decide)

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem ka_ptr_wp {base : BitVec 64} {idx : Arg Val i32} {v : BitVec 32}
    {k : K1 rs i64} (hi : idx.val = v)
    (hk : wp Γ Q X (k (base + v.setWidth 64 * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (idx, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) k) m :=
  head_wp_zext hi (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl hk

private theorem ka_ld32 {base : BitVec 64} {idx : Arg Val i32} {v : BitVec 32}
    {xs : List (BitVec 32)} {S : Mem 64 → Prop} {n : Nat} {k : Val i32 → Expr Val Cont rs}
    (hi : idx.val = v) (hn : v.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ S) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (idx, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun a =>
      .load i32 (.var a.1) k) m :=
  ka_ptr_wp hi <| wp_load_array (t := i32) (by decide) (ka_addr4 hn) hlt hm hk

private theorem ka_st32 {base : BitVec 64} {idx : Arg Val i32} {vi : BitVec 32}
    {xs : List (BitVec 32)} {S : Mem 64 → Prop} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont rs}
    (hi : idx.val = vi) (hn : vi.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ S) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ S) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (idx, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun a =>
      .store (t := i32) v (.var a.1) k) m :=
  ka_ptr_wp hi <| wp_store_array (t := i32) (by decide) (ka_addr4 hn) hlt hm hk

private theorem ka_st8_imm {base : BitVec 64} {idx : BitVec 32} {xs : List (BitVec 8)}
    {S : Mem 64 → Prop} {n : Nat} {c : BitVec 32} {b : BitVec 8} {k : Expr Val Cont rs}
    (hn : idx.toNat = n) (hlt : n < xs.length) (hb : c.setWidth 8 = b)
    (hm : (array (t := i8) base xs ⋆ S) m)
    (hk : ∀ m', (array (t := i8) base (xs.set n b) ⋆ S) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun z =>
      .let_ (Op.mk (.add i64) (.var base, .var z.1, ())) fun a =>
      .let_ (Op.mk (.trunc 32 8) (.imm c, ())) fun v =>
      .store (t := i8) (.var v.1) (.var a.1) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_trunc_lit (by decide) hb <|
    wp_store_array (t := i8) (by decide) (ka_addr1 hn) hlt hm hk

private theorem ka_jnz_ult {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m)
    (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i32 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))

private theorem ka_jnz_ule {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m)
    (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule i32 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.lt_of_not_le (of_decide_eq_false h)))

private theorem ka_jnz_ugt {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m)
    (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))

private theorem ka_jnz_eq {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (hT : va = vb → wp Γ Q X e₁ m)
    (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))

private theorem ka_jnz_ne {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ha : a.val = va) (hb : b.val = vb) (hT : va ≠ vb → wp Γ Q X e₁ m)
    (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i32 .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (bne_eq_false_iff_eq.mp h))

end HeadKit

/-! ## 2. Phase WP Lemmas -/

private theorem k1_asgn_after_ticks_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {lit rsn tk' : BitVec 32} {nant : BitVec 32}
    {lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)}
    {arFin clOff' clSz' : List (BitVec 32)} {R : Mem 64 → Prop} {m8 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hsync : KittenTrailSynced ks)
    (hmv : ks.max_v = E.mv32) (hlit : lit.toNat < 2 * ks.nv.toNat)
    (hk0 : ks.lvl = 0#32) (hrsn_ne : rsn ≠ 0xFFFFFFFF#32)
    (hrsn_nc : rsn.toNat < ks.nc.toNat)
    (hrsn_lits : ∀ x ∈ kittenClauseLits ks rsn.toNat, x = lit.toNat ∨ ks.vals[x]? = some 2#8)
    (hrsn_mem : lit.toNat ∈ kittenClauseLits ks rsn.toNat)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hna_le16k : nant.toNat ≤ 0xFFFF)
    (hal_na_lt : ks.alen.toNat + nant.toNat < E.acap)
    (harFin_len : arFin.length = E.acap)
    (harFin_pre : ∀ i < ks.alen.toNat, arFin[i]? = ks.arena[i]?)
    (harFin_ant : ∀ j < nant.toNat, (arFin[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat)
    (harFin_lit : arFin[ks.alen.toNat + nant.toNat]? = some lit)
    (hclOff_def : clOff' = ks.clOff.set ks.nc.toNat (BitVec.ofNat 32 (ks.alen.toNat + nant.toNat)))
    (hclSz_def : clSz' =
      ks.clSz.set ks.nc.toNat (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant.toNat <<< 16)))
    (hm8_u : (array (t := i32) kPtr (kittenHdrWords
      { ks with nc := ks.nc + 1#32, alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1),
                ticks := tk', lvlArr := lvl0, vals := vals0,
                clOff := clOff', clSz := clSz', arena := arFin }) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
        k1AsgnUnitsRest E kPtr ks
          { ks with nc := ks.nc + 1#32, alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1),
                    ticks := tk', lvlArr := lvl0, vals := vals0,
                    clOff := clOff', clSz := clSz', arena := arFin } R)) m8)
    {J2 : Cont [i32]}
    (hJ2 : ∀ ksL m', ksL.max_v = E.mv32 → K1AsgnMidOk E P kPtr ks ksL lit rsn ks.nc →
      (array (t := i32) kPtr (kittenHdrWords ksL) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                  k1AsgnTailMem E kPtr ks ksL R)))))) m' → J2 (ks.nc, ()) m') :
    let ptr := fun (b : BitVec 64) (i : Arg Val i32) (k : BitVec 64 → Expr Val Cont []) =>
      .let_ (Op.mk (.zext 32 64) (i, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var b, .var o.1, ())) fun a => k a.1
    wp Γ Q X
      (ptr (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) (.var E.mc32) fun p0 =>
      .let_ (Op.mk (.shl i32) (.var E.mv32, .imm 1, ())) fun mv2 =>
      ptr p0 (.var mv2.1) fun pU =>
      ptr kPtr (.imm 29) fun pH => .load i32 (.var pH) fun nu =>
      .group (sig := [[]]) (fun _ => .cons (fun _ => .jump J2 (.var ks.nc, ())) .nil) fun Js =>
      .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var nu, .var E.mv32, ())) fun c =>
      .jnz (.var c.1)
        (ptr pU (.var nu) fun aU => .store (t := i32) (.var ks.nc) (.var aU)
          (ptr kPtr (.imm 29) fun aH =>
            .let_ (Op.mk (.add i32) (.var nu, .imm 1, ())) fun nu1 =>
            .store (t := i32) (.var nu1.1) (.var aH) (.jump Js.1 ())))
        (.jump Js.1 ())) m8 := by
  dsimp only
  have hsh := kittenInv_shapes_at hE hinv hmv
  let ksT : KittenState :=
    { ks with
      nc := ks.nc + 1#32, alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1),
      ticks := tk', lvlArr := lvl0, vals := vals0,
      clOff := clOff', clSz := clSz', arena := arFin }
  have hkhT : (kittenHdrWords ksT).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h29_lt : 29 < (kittenHdrWords ksT).length := hkhT.symm ▸ (by decide)
  have h29 : (kittenHdrWords ksT)[29]'h29_lt = ks.hdrTail[4]?.getD 0#32 := by
    have ht : 4 < ks.hdrTail.length := hsh.hdrTail_len.symm ▸ (by decide)
    change ks.hdrTail[4]'ht = ks.hdrTail[4]?.getD 0#32
    rw [List.getElem?_eq_getElem ht, Option.getD_some]
  refine ka_ptr_wp rfl <| head_wp_shl_imm (c := 1) rfl rfl <| ka_ptr_wp rfl <|
    ka_ld32 (n := 29) rfl rfl h29_lt hm8_u ?_
  rw [h29]
  refine wp_join0 (fun m' => ∃ ksL : KittenState,
      ksL.max_v = E.mv32 ∧ K1AsgnMidOk E P kPtr ks ksL lit rsn ks.nc ∧
      (array (t := i32) kPtr (kittenHdrWords ksL) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                  k1AsgnTailMem E kPtr ks ksL R)))))) m')
    (fun _ m' ⟨ksL, hmvL, hmidL, hm'⟩ => by rw [Blocks.get_here]; exact hJ2 ksL m' hmvL hmidL hm')
    fun _ hJ_nu => ka_jnz_ult rfl rfl (fun hnu_lt => ?_) fun hnu_ge => ?_
  · have hnu_mv : (ks.hdrTail[4]?.getD 0#32).toNat < E.effV :=
      kittenSub_mv32_toNat hE ▸ hnu_lt
    have hnu_u : (ks.hdrTail[4]?.getD 0#32).toNat < ks.units.length :=
      hsh.units_len.symm ▸ hnu_mv
    have hm8' := k1_asgn_p1 ▸ hm8_u
    dsimp only [Arg.val]
    rw [show (4#64 : BitVec 64) = 4 from rfl, k1_ptr_units_step kPtr hE]
    refine ka_st32 rfl rfl hnu_u hm8' fun m9 hm9 => ?_
    have hm9' := k1_asgn_p1 ▸ hm9
    refine ka_ptr_wp rfl <| head_wp_add rfl rfl <|
      wp_store_array (t := i32) (by decide) (ka_addr4 (n := 29) rfl) h29_lt hm9' fun m10 hm10 =>
      head_wp_jump rfl rfl ?_
    let units' := ks.units.set (ks.hdrTail[4]?.getD 0#32).toNat ks.nc
    let hdrT' := ks.hdrTail.set 4 (ks.hdrTail[4]?.getD 0#32 + 1#32)
    let ksL : KittenState :=
      { ks with
        nc := ks.nc + 1#32, alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1),
        ticks := tk', hdrTail := hdrT',
        clOff := ks.clOff.set ks.nc.toNat (BitVec.ofNat 32 (ks.alen.toNat + nant.toNat)),
        clSz := ks.clSz.set ks.nc.toNat
          (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant.toNat <<< 16)),
        units := units', arena := arFin }
    have hhdr_u : (kittenHdrWords ksT).set 29 (ks.hdrTail[4]?.getD 0#32 + 1) =
        kittenHdrWords ksL := by
      dsimp only [ksT, ksL, hdrT']; rw [k1_asgn_hdr_set29]; rfl
    dsimp only [Arg.val] at hm10; rw [hhdr_u] at hm10
    have hm10_mid := k1_asgn_units_to_mid (ksBT := ksT) (ksL := ksL)
      rfl rfl hclOff_def hclSz_def rfl rfl rfl hm10
    exact hJ_nu m10 ⟨ksL, hmv, k1_asgn_mid_of_learn (kPtr := kPtr) (tk' := tk') hE hinv hsync hmv
      hlit hk0 hrsn_ne hrsn_nc hrsn_lits hrsn_mem hnc_lt hna_le16k hal_na_lt
      harFin_len harFin_pre harFin_ant harFin_lit
      (List.length_set.trans hsh.units_len) (List.length_set.trans hsh.hdrTail_len)
      (fun _ _ hne => List.getElem?_set_ne hne.symm) (Or.inl ⟨hnu_mv, rfl, rfl⟩), hm10_mid⟩
  · have hnu_nmv : ¬ (ks.hdrTail[4]?.getD 0#32).toNat < E.effV :=
      Nat.not_lt.mpr (kittenSub_mv32_toNat hE ▸ hnu_ge)
    let ksL : KittenState :=
      { ks with
        nc := ks.nc + 1#32, alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1),
        ticks := tk', hdrTail := ks.hdrTail,
        clOff := ks.clOff.set ks.nc.toNat (BitVec.ofNat 32 (ks.alen.toNat + nant.toNat)),
        clSz := ks.clSz.set ks.nc.toNat
          (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant.toNat <<< 16)),
        units := ks.units, arena := arFin }
    have hm8_mid := k1_asgn_units_to_mid (ksBT := ksT) (ksL := ksL)
      rfl rfl hclOff_def hclSz_def rfl rfl rfl hm8_u
    exact head_wp_jump rfl rfl <| hJ_nu m8 ⟨ksL, hmv,
      k1_asgn_mid_of_learn (kPtr := kPtr) (tk' := tk') hE hinv hsync hmv hlit hk0 hrsn_ne hrsn_nc
        hrsn_lits hrsn_mem hnc_lt hna_le16k hal_na_lt harFin_len harFin_pre harFin_ant harFin_lit
        hsh.units_len hsh.hdrTail_len (fun _ _ _ => rfl) (Or.inr ⟨hnu_nmv, rfl, rfl⟩), hm8_mid⟩

private theorem k1_asgn_post_while_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {lit nant rsz : BitVec 32}
    {lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)} {arFin : List (BitVec 32)}
    {R : Mem 64 → Prop} {m3 : Mem 64} {K_ticks : Expr Val Cont []}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hlvl0_eq : lvl0 = ks.lvlArr.set (lit >>> 1).toNat ks.lvl)
    (hvals0_eq : vals0 = (ks.vals.set lit.toNat 1#8).set (lit ^^^ 1#32).toNat 2#8)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hrsz_le16k : rsz.toNat ≤ 0x3FFF)
    (hna_le_rsz : nant.toNat ≤ rsz.toNat) (harFin_len : arFin.length = E.acap)
    (hm3_l : (array (t := i32) kPtr (kittenHdrWords ks) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) arFin ⋆
            k1AsgnLearnRest E kPtr ks lvl0 vals0 R)))) m3)
    (hTicks : ∀ tk' m8,
      let clOff' := ks.clOff.set ks.nc.toNat (BitVec.ofNat 32 (ks.alen.toNat + nant.toNat))
      let clSz' := ks.clSz.set ks.nc.toNat
        (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant.toNat <<< 16))
      (array (t := i32) kPtr (kittenHdrWords
        { ks with nc := ks.nc + 1#32, alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1),
                  ticks := tk', lvlArr := lvl0, vals := vals0,
                  clOff := clOff', clSz := clSz', arena := arFin }) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
          k1AsgnUnitsRest E kPtr ks
            { ks with nc := ks.nc + 1#32, alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1),
                      ticks := tk', lvlArr := lvl0, vals := vals0,
                      clOff := clOff', clSz := clSz', arena := arFin } R)) m8 →
      wp Γ Q X K_ticks m8) :
    let ptr := fun (b : BitVec 64) (i : Arg Val i32) (k : BitVec 64 → Expr Val Cont []) =>
      .let_ (Op.mk (.zext 32 64) (i, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var b, .var o.1, ())) fun a => k a.1
    wp Γ Q X
      (ptr (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) (.var ks.nc) fun p0 =>
      .let_ (Op.mk (.add i32) (.var ks.alen, .var nant, ())) fun aln =>
      .store (t := i32) (.var aln.1) (.var p0)
        (.group (sig := [[i32]]) (fun _ => .cons (fun pe =>
          ptr (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) (.var ks.nc) fun p1 =>
          .let_ (Op.mk (.or i32) (.imm 1, .imm 16384, ())) fun f0 =>
          .let_ (Op.mk (.shl i32) (.var pe.1, .imm 16, ())) fun f1 =>
          .let_ (Op.mk (.or i32) (.var f0.1, .var f1.1, ())) fun f2 =>
          .store (t := i32) (.var f2.1) (.var p1)
            (ptr kPtr (.imm 13) fun p2 =>
            .let_ (Op.mk (.add i32) (.var ks.alen, .var nant, ())) fun a1 =>
            .let_ (Op.mk (.add i32) (.var a1.1, .imm 1, ())) fun a2 =>
            .store (t := i32) (.var a2.1) (.var p2)
              (ptr kPtr (.imm 1) fun p3 =>
              .let_ (Op.mk (.add i32) (.var ks.nc, .imm 1, ())) fun nc1 =>
              .store (t := i32) (.var nc1.1) (.var p3)
                (.call (as := [i64, i64]) (bs := []) "kitten_add_ticks" (.var kPtr, .imm 1, ())
                  fun _ => K_ticks)))) .nil)
          fun Je =>
          .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var nant, .imm 65535, ())) fun ce =>
          .jnz (.var ce.1) (.jump Je.1 (.imm 65535, ())) (.jump Je.1 (.var nant, ())))) m3 := by
  dsimp only
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have hna_le16k : nant.toNat ≤ 0xFFFF :=
    Nat.le_trans hna_le_rsz (Nat.le_trans hrsz_le16k (by decide))
  have hnc_co : ks.nc.toNat < ks.clOff.length := hsh.clOff_len.symm ▸ hnc_lt
  have hnc_csz : ks.nc.toNat < ks.clSz.length := hsh.clSz_len.symm ▸ hnc_lt
  have hclOff_bv : ks.alen + nant = BitVec.ofNat 32 (ks.alen.toNat + nant.toNat) :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat])
  refine ka_ptr_wp rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (ka_addr4 rfl) hnc_co (k1_asgn_p1 ▸ hm3_l)
      fun m4 hm4 => ?_
  have hm4_l := k1_asgn_p1 ▸ hm4
  dsimp only [Arg.val] at hm4_l
  let clOff' := ks.clOff.set ks.nc.toNat (BitVec.ofNat 32 (ks.alen.toNat + nant.toNat))
  rw [hclOff_bv] at hm4_l
  refine k1_wp_val_group (nant, ()) (fun _ => ?_) fun _ hJe =>
    ka_jnz_ugt rfl rfl (fun h => absurd h (Nat.not_lt.mpr hna_le16k))
      fun _ => head_wp_jump rfl rfl hJe
  rw [Blocks.get_here]
  have hm4_s := k1_asgn_p1 ▸ (k1_asgn_p1 (X := array (t := i32)
    (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) clOff') ▸ hm4_l)
  refine ka_ptr_wp rfl <| head_wp_or rfl rfl <| head_wp_shl_imm (c := 16) rfl rfl <|
    head_wp_or rfl rfl <|
    wp_store_array (t := i32) (by decide) (ka_addr4 rfl) hnc_csz hm4_s fun m5 hm5 => ?_
  have hm5_l := k1_asgn_p1 (X := array (t := i32)
    (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) clOff').symm ▸ (k1_asgn_p1.symm ▸ hm5)
  dsimp only [Arg.val] at hm5_l
  let clSz' := ks.clSz.set ks.nc.toNat (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant.toNat <<< 16))
  have hcsz_eq : ((1 : BitVec 32) ||| (16384 : BitVec 32) ||| nant <<< (16 : Nat)) =
      (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant.toNat <<< 16)) := by
    rw [BitVec.ofNat_toNat]; rfl
  rw [hcsz_eq] at hm5_l
  have h13_lt : 13 < (kittenHdrWords ks).length := hkh.symm ▸ (by decide)
  have h1_lt : 1 < ((kittenHdrWords ks).set 13 (ks.alen + nant + 1)).length := by
    rw [List.length_set, hkh]; decide
  refine ka_ptr_wp rfl <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (ka_addr4 (n := 13) rfl) h13_lt hm5_l fun m6 hm6 =>
    ka_ptr_wp rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (ka_addr4 (n := 1) rfl) h1_lt hm6 fun m7 hm7 => ?_
  dsimp only [Arg.val] at hm7
  let ksBT : KittenState :=
    { ks with
      nc := ks.nc + 1#32, alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1),
      lvlArr := lvl0, vals := vals0, clOff := clOff', clSz := clSz', arena := arFin }
  have hal1 : ks.alen + nant + (1 : BitVec 32) =
      BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1) := by
    rw [hclOff_bv]; exact BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_add_mod])
  have hhdrBT : ((kittenHdrWords ks).set 13 (ks.alen + nant + (1 : BitVec 32))).set 1
      (ks.nc + (1 : BitVec 32)) = kittenHdrWords ksBT := by
    rw [hal1, k1_asgn_hdr_set13_1]; rfl
  rw [hhdrBT] at hm7
  have hm7_mem := k1_asgn_learn_to_mem (E := E) (kPtr := kPtr) (ks := ks) (ksBT := ksBT)
    rfl rfl rfl rfl rfl rfl rfl hm7
  have hshBT : ksBT.ShapesOk E :=
    { hsh with
      lvlArr_len := by dsimp only [ksBT]; rw [hlvl0_eq, List.length_set, hsh.lvlArr_len]
      vals_len := by
        dsimp only [ksBT]; rw [hvals0_eq, List.length_set, List.length_set, hsh.vals_len]
      clOff_len := List.length_set.trans hsh.clOff_len
      clSz_len := List.length_set.trans hsh.clSz_len
      arena_len := harFin_len }
  exact wp_call_of_spec _ _ (hAddTicks (kPtr, 1#64, ()) _ _ _
    ⟨E, ksBT, R, hE, hshBT, hm7_mem, fun tk' m8 hm8 =>
      hTicks tk' m8 (k1_asgn_mem_to_units rfl rfl rfl hm8)⟩)

private theorem k1_asgn_while_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {lit rsn rsz roff : BitVec 32}
    {lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)} {R : Mem 64 → Prop} {m_ar0 : Mem 64}
    {K : BitVec 32 → Expr Val Cont []}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hsync : KittenTrailSynced ks)
    (hmv : ks.max_v = E.mv32) (hrsn_nc : rsn.toNat < ks.nc.toNat)
    (hrsn_lits : ∀ x ∈ kittenClauseLits ks rsn.toNat, x = lit.toNat ∨ ks.vals[x]? = some 2#8)
    (hrsn_mem : lit.toNat ∈ kittenClauseLits ks rsn.toNat)
    (hrsz_eq : rsz.toNat = kittenClauseSize ks rsn.toNat)
    (hroff_eq : roff.toNat = kittenClauseOff ks rsn.toNat)
    (hrsz_le16k : rsz.toNat ≤ 0x3FFF) (hal_rsz_le : ks.alen.toNat + rsz.toNat + 1 ≤ E.acap)
    (har0_inv : K1AsgnWhileInv E kPtr ks lvl0 vals0 R roff rsz lit
      (1#32, 0#32, ks.arena.set ks.alen.toNat rsn) m_ar0)
    (hK : ∀ (nant : BitVec 32) (ar' : List (BitVec 32)) (m2 : Mem 64),
      nant.toNat ≤ rsz.toNat → ks.alen.toNat + nant.toNat < E.acap → ar'.length = E.acap →
      (∀ j < ks.alen.toNat, ar'[j]? = ks.arena[j]?) →
      (∀ j < nant.toNat, (ar'[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat) →
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar' ⋆
          k1AsgnWhileRest E kPtr ks lvl0 vals0 R)) m2 → wp Γ Q X (K nant) m2) :
    let ptr := fun (b : BitVec 64) (i : Arg Val i32) (k : BitVec 64 → Expr Val Cont []) =>
      .let_ (Op.mk (.zext 32 64) (i, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var b, .var o.1, ())) fun a => k a.1
    wp Γ Q X
      (.group (sig := [[i32, i32]]) (fun Js => .cons (fun p =>
        .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p.2.1, .var rsz, ())) fun c0 =>
        .jnz (.var c0.1)
          (.let_ (Op.mk (.add i32) (.var roff, .var p.2.1, ())) fun ix =>
          ptr (kPtr + BitVec.ofNat 64 (4 * E.oArena)) (.var ix.1) fun pa =>
          .load i32 (.var pa) fun ol =>
          .group (sig := [[i32]]) (fun _ => .cons (fun pn =>
            .let_ (Op.mk (.add i32) (.var p.2.1, .imm 1, ())) fun ri1 =>
            .jump Js.1 (.var pn.1, .var ri1.1, ())) .nil) fun Jin =>
          .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var ol, .var lit, ())) fun c1 =>
          .jnz (.var c1.1)
            (.let_ (Op.mk (.lshr i32) (.var ol, .imm 1, ())) fun ov =>
            ptr (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) (.var ov.1) fun pr =>
            .load i32 (.var pr) fun orsn =>
            .group (sig := [[i32]]) (fun _ => .cons (fun pn =>
              .jump Jin.1 (.var pn.1, ())) .nil) fun Jor =>
            .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var orsn, .imm 4294967295, ())) fun c2 =>
            .jnz (.var c2.1)
              (.let_ (Op.mk (.add i32) (.var ks.alen, .var p.1, ())) fun s0 =>
              .let_ (Op.mk (.add i32) (.var s0.1, .imm 1, ())) fun s1 =>
              .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var s1.1, .var ks.acap, ())) fun c3 =>
              .jnz (.var c3.1)
                (.let_ (Op.mk (.add i32) (.var ks.alen, .var p.1, ())) fun s2 =>
                ptr (kPtr + BitVec.ofNat 64 (4 * E.oArena)) (.var s2.1) fun ps =>
                .store (t := i32) (.var orsn) (.var ps)
                  (.let_ (Op.mk (.add i32) (.var p.1, .imm 1, ())) fun na1 =>
                  .jump Jor.1 (.var na1.1, ())))
                (.jump Jor.1 (.var p.1, ())))
              (.jump Jor.1 (.var p.1, ())))
            (.jump Jin.1 (.var p.1, ())))
          (K p.1)) .nil) fun Js => .jump Js.1 (.var 1#32, .imm 0, ())) m_ar0 := by
  dsimp only
  have hac_lt := ka_acap_lt hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hacap_eq : ks.acap.toNat = E.acap := by
    rw [hcl.acap_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hac_lt (by decide))]
  have hwf_r := hcl.cl_wf rsn.toNat hrsn_nc
  refine wp_while_state (ts := [i32, i32]) (α := BitVec 32 × BitVec 32 × List (BitVec 32))
    (fun st => (st.1, (st.2.1, ()))) (fun st => rsz.toNat - st.2.1.toNat)
    (K1AsgnWhileInv E kPtr ks lvl0 vals0 R roff rsz lit)
    (fun _ hL => head_wp_jump rfl rfl (hL (1#32, 0#32, ks.arena.set ks.alen.toNat rsn) m_ar0
      har0_inv)) ?_
  rintro _ ⟨nant, ri, ar'⟩ m2 ⟨hri_le, hna_ge, hna_le, hseen, har'_len, har'_pre, har'_ant, hm2⟩ ih
  dsimp only at hri_le hna_ge hna_le hseen har'_len har'_pre har'_ant hm2
  rw [Blocks.get_here]
  refine ka_jnz_ult rfl rfl (fun hri_lt => ?_) fun hri_ge => ?_
  · have hro_lt_al : roff.toNat + ri.toNat < ks.alen.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hrsz_eq ▸ hri_lt) roff.toNat)
        (hroff_eq ▸ hwf_r.1)
    have hro_lt_ac : roff.toNat + ri.toNat < E.acap := Nat.lt_of_lt_of_le hro_lt_al hcl.alen_le
    have hro_add : (roff + ri).toNat = roff.toNat + ri.toNat :=
      ka_add32 (Nat.lt_trans (Nat.lt_trans hro_lt_ac hac_lt) (by decide))
    have hro_len : roff.toNat + ri.toNat < ar'.length := har'_len.symm ▸ hro_lt_ac
    refine head_wp_add rfl rfl <| ka_ld32 rfl hro_add hro_len (k1_asgn_p1 ▸ hm2) ?_
    let ol := ar'[roff.toNat + ri.toNat]'hro_len
    have hol_eq_ar : ol = ks.arena[roff.toNat + ri.toNat]?.getD 0#32 := by
      have h := har'_pre (roff.toNat + ri.toNat) hro_lt_al
      rw [List.getElem?_eq_getElem hro_len] at h; rw [← h, Option.getD_some]
    have hol_eq : ol = ks.arena[kittenClauseOff ks rsn.toNat + ri.toNat]?.getD 0#32 :=
      hroff_eq ▸ hol_eq_ar
    have hri1 : (ri + 1#32).toNat = ri.toNat + 1 :=
      ka_add32_1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hri_lt hrsz_le16k))
        (by decide))
    refine wp_join_group
      (fun (p : BitVec 32 × PUnit) m3 =>
        ∃ ar'', K1AsgnWhileInv E kPtr ks lvl0 vals0 R roff rsz lit (p.1, ri + 1#32, ar'') m3)
      (fun _ ⟨na', ⟨⟩⟩ m3 ⟨ar'', hInv'⟩ => by
        rw [Blocks.get_here]
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          ih (na', ri + 1#32, ar'') m3 (hri1 ▸ Nat.sub_lt_sub_left hri_lt (Nat.lt_succ_self _))
            hInv')
      fun _ hJ_in => ka_jnz_ne rfl rfl (fun hol_ne => ?_) fun _ => head_wp_jump rfl rfl <|
        hJ_in (nant, ()) m2 ⟨ar', hri1 ▸ Nat.succ_le_of_lt hri_lt, hna_ge,
          Nat.le_trans hna_le (hri1 ▸ Nat.add_le_add_left (Nat.le_succ _) 1),
          fun _ => Nat.le_trans hna_le (hri1 ▸ Nat.add_comm 1 ri.toNat ▸ Nat.le_refl _),
          har'_len, har'_pre, har'_ant, hm2⟩
    obtain ⟨_, hol_rsn_len, hol_rsn_nc⟩ :=
      k1_asgn_orsn_ok hE hinv hsync hmv hrsn_nc hrsn_lits (hrsz_eq ▸ hri_lt) hol_eq hol_ne
    refine head_wp_lshr_imm (c := 1) rfl rfl <| ka_ld32 rfl rfl hol_rsn_len hm2 ?_
    let orsn := ks.rsn[(ol >>> (1 : Nat)).toNat]'hol_rsn_len
    have horsn_get : ks.rsn[(ol >>> (1 : Nat)).toNat]?.getD 0xFFFFFFFF#32 = orsn := by
      rw [List.getElem?_eq_getElem hol_rsn_len, Option.getD_some]
    have hkeep := k1_asgn_keep_inv hri_lt hna_ge hna_le hseen har'_len har'_pre har'_ant hm2
      hol_eq_ar hol_ne hri1
    refine wp_join_group
      (fun (p : BitVec 32 × PUnit) m3 =>
        ∃ ar'', K1AsgnWhileInv E kPtr ks lvl0 vals0 R roff rsz lit (p.1, ri + 1#32, ar'') m3)
      (fun _ ⟨na', ⟨⟩⟩ m3 ⟨ar'', hInv'⟩ => by
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ_in (na', ()) m3 ⟨ar'', hInv'⟩))
      fun _ hJ_or => ka_jnz_ne rfl rfl (fun horsn_ne => ?_) fun _ =>
        head_wp_jump rfl rfl (hJ_or (nant, ()) m2 hkeep)
    have hna_le_rsz1 : nant.toNat ≤ rsz.toNat :=
      Nat.le_trans hna_le (Nat.add_comm 1 ri.toNat ▸ Nat.succ_le_of_lt hri_lt)
    have hal_na_32 : ks.alen.toNat + nant.toNat + 1 < 2 ^ 32 :=
      ka_add_rsz_lt32 (Nat.lt_of_le_of_lt hcl.alen_le hac_lt) (Nat.le_trans hna_le_rsz1 hrsz_le16k)
    have hal_na_eq : (ks.alen + nant).toNat = ks.alen.toNat + nant.toNat :=
      ka_add32 (Nat.lt_of_succ_lt hal_na_32)
    have hal_na1_eq : (ks.alen + nant + 1#32).toNat = ks.alen.toNat + nant.toNat + 1 :=
      (ka_add32_1 (hal_na_eq.symm ▸ hal_na_32)).trans (congrArg (· + 1) hal_na_eq)
    refine head_wp_add rfl rfl <| head_wp_add rfl rfl <|
      ka_jnz_ult rfl rfl (fun h_na => ?_) fun _ => head_wp_jump rfl rfl (hJ_or (nant, ()) m2 hkeep)
    have hna_sum_lt : ks.alen.toNat + nant.toNat + 1 < E.acap :=
      hacap_eq ▸ hal_na1_eq ▸ h_na
    have hna_idx_lt : (ks.alen + nant).toNat < ar'.length :=
      har'_len.symm ▸ hal_na_eq.symm ▸ Nat.lt_of_succ_lt hna_sum_lt
    have hna1_eq : (nant + 1#32).toNat = nant.toNat + 1 :=
      ka_add32_1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.le_trans hna_le_rsz1 hrsz_le16k) 1) (by decide))
    refine head_wp_add rfl rfl <|
      ka_st32 rfl rfl hna_idx_lt (k1_asgn_p1 ▸ hm2) fun m3 hm3 =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
    dsimp only [Arg.val] at hm3
    exact hJ_or (nant + 1#32, ()) m3 (k1_asgn_push_inv hri_lt hna_ge hna_le hseen har'_len har'_pre
      har'_ant (k1_asgn_p1 ▸ hm3) hri1 hna1_eq hal_na_eq hna_idx_lt hol_eq_ar hol_ne
      ((horsn_get ▸ hol_rsn_nc) horsn_ne))
  · have hri_eq : ri.toNat = rsz.toNat := Nat.le_antisymm hri_le hri_ge
    obtain ⟨k_lit, hk_lt, hk_eq⟩ := k1_asgn_seen_of_mem hrsn_mem
    have hna_le_rsz : nant.toNat ≤ rsz.toNat :=
      hri_eq ▸ hseen ⟨k_lit, hri_eq.symm ▸ hrsz_eq ▸ hk_lt, hroff_eq ▸ hk_eq⟩
    have hal_na_lt : ks.alen.toNat + nant.toNat < E.acap :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hna_le_rsz _) (Nat.lt_of_succ_le hal_rsz_le)
    exact hK nant ar' m2 hna_le_rsz hal_na_lt har'_len har'_pre har'_ant hm2

private theorem k1_asgn_prologue_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {lit : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {K : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → Expr Val Cont []}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hlit : lit.toNat < 2 * ks.nv.toNat) (hm : (kittenMem E kPtr ks ⋆ R) m)
    (hK : ∀ (m1 : Mem 64) (lvl0 : List (BitVec 32)) (vals0 : List (BitVec 8)),
      lvl0 = ks.lvlArr.set (lit >>> (1 : Nat)).toNat ks.lvl →
      vals0 = (ks.vals.set lit.toNat 1#8).set (lit ^^^ 1#32).toNat 2#8 →
      (array (t := i32) kPtr (kittenHdrWords ks) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
          (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
            k1AsgnPreRest E kPtr ks R))) m1 →
      wp Γ Q X (K E.mv32 E.mc32 (lit >>> (1 : Nat)) ks.trl_end
        (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) (kPtr + BitVec.ofNat 64 (4 * E.oTrl))
        (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.lvl) m1) :
    let ptr := fun (b : BitVec 64) (i : Arg Val i32) (k : BitVec 64 → Expr Val Cont []) =>
      .let_ (Op.mk (.zext 32 64) (i, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var b, .var o.1, ())) fun a => k a.1
    wp Γ Q X
      (ptr kPtr (.imm 21) fun p0 => .load i32 (.var p0) fun mv =>
      ptr kPtr (.imm 23) fun p1 => .load i32 (.var p1) fun mc =>
      .let_ (Op.mk (.lshr i32) (.var lit, .imm 1, ())) fun v =>
      ptr kPtr (.imm 4) fun p2 => .load i32 (.var p2) fun te =>
      ptr kPtr (.imm 32) fun pLvl =>
      .let_ (Op.mk (.add i32) (.imm 32, .var mv, ())) fun oRsn => ptr kPtr (.var oRsn.1) fun pRsn =>
      .let_ (Op.mk (.mul i32) (.imm 5, .var mv, ())) fun m5 =>
      .let_ (Op.mk (.add i32) (.imm 32, .var m5.1, ())) fun oTrl =>
      ptr kPtr (.var oTrl.1) fun pTrl =>
      .let_ (Op.mk (.mul i32) (.imm 6, .var mv, ())) fun m6 =>
      .let_ (Op.mk (.add i32) (.imm 32, .var m6.1, ())) fun oFl => ptr kPtr (.var oFl.1) fun pFl =>
      .let_ (Op.mk (.mul i32) (.imm 10, .var mv, ())) fun m10 =>
      .let_ (Op.mk (.add i32) (.imm 32, .var m10.1, ())) fun oV => ptr kPtr (.var oV.1) fun pVals =>
      ptr kPtr (.imm 2) fun p3 => .load i32 (.var p3) fun klvl =>
      .let_ (Op.mk (.zext 32 64) (.var lit, ())) fun z1 =>
      .let_ (Op.mk (.add i64) (.var pVals, .var z1.1, ())) fun a1 =>
      .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun t1 =>
      .store (t := i8) (.var t1.1) (.var a1.1)
        (.let_ (Op.mk (.xor i32) (.var lit, .imm 1, ())) fun nl =>
        .let_ (Op.mk (.zext 32 64) (.var nl.1, ())) fun z2 =>
        .let_ (Op.mk (.add i64) (.var pVals, .var z2.1, ())) fun a2 =>
        .let_ (Op.mk (.trunc 32 8) (.imm 2, ())) fun t2 =>
        .store (t := i8) (.var t2.1) (.var a2.1)
          (ptr pLvl (.var v.1) fun a3 => .store (t := i32) (.var klvl) (.var a3)
            (K mv mc v.1 te pRsn pTrl pFl klvl)))) m := by
  dsimp only
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have hm_pre := k1_asgn_mem_to_pre hm
  have h21 : (kittenHdrWords ks)[21]'(hkh.symm ▸ (by decide)) = E.mv32 := by rw [← hmv]; rfl
  have h23 : (kittenHdrWords ks)[23]'(hkh.symm ▸ (by decide)) = E.mc32 := hcl.max_cl_eq
  have hlit_v : lit.toNat < ks.vals.length :=
    hsh.vals_len.symm ▸ Nat.lt_of_lt_of_le hlit (Nat.mul_le_mul_left 2 hcl.nv_le)
  have hnl_v : (lit ^^^ 1#32).toNat < (ks.vals.set lit.toNat 1#8).length :=
    List.length_set.symm ▸ hsh.vals_len.symm ▸
      Nat.lt_of_lt_of_le (k1_bv32_xor1_lt hlit).2 (Nat.mul_le_mul_left 2 hcl.nv_le)
  have hv_l : (lit >>> (1 : Nat)).toNat < ks.lvlArr.length :=
    hsh.lvlArr_len.symm ▸ Nat.lt_of_lt_of_le (k1_bv32_div2_lt hlit).2 hcl.nv_le
  refine ka_ld32 (n := 21) rfl rfl (hkh.symm ▸ (by decide)) hm_pre ?_; rw [h21]
  refine ka_ld32 (n := 23) rfl rfl (hkh.symm ▸ (by decide)) hm_pre ?_; rw [h23]
  refine head_wp_lshr_imm (c := 1) rfl rfl <|
    ka_ld32 (n := 4) rfl rfl (hkh.symm ▸ (by decide)) hm_pre <|
    ka_ptr_wp rfl <| head_wp_add rfl rfl <| ka_ptr_wp rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| ka_ptr_wp rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| ka_ptr_wp rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| ka_ptr_wp rfl <|
    ka_ld32 (n := 2) rfl rfl (hkh.symm ▸ (by decide)) hm_pre ?_
  dsimp only [Arg.val]
  rw [show (4#64 : BitVec 64) = 4 from rfl, k1_ptr_lvl kPtr (E := E), k1_ptr_rsn kPtr hE,
    k1_ptr_trl kPtr hE, k1_ptr_flags kPtr hE, k1_ptr_vals kPtr hE]
  have hm_v := k1_asgn_p1 ▸ (k1_asgn_p1 (X := array (t := i32)
    (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr) ▸ hm_pre)
  refine ka_st8_imm rfl hlit_v rfl hm_v fun m1 hm1 =>
    head_wp_xor rfl rfl <| ka_st8_imm rfl hnl_v rfl hm1 fun m2 hm2 => ?_
  have hm2_l := k1_asgn_p1 ▸ (k1_asgn_p1 (X := array (t := i32)
    (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr).symm ▸ (k1_asgn_p1.symm ▸ hm2))
  exact ka_st32 rfl rfl hv_l hm2_l fun m3 hm3 => hK m3 _ _ rfl rfl (k1_asgn_p1 ▸ hm3)

private theorem k1_asgn_learn_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {lit rsn : BitVec 32}
    {lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {J : Cont [i32]}
    {K_body : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 32 → BitVec 32 → BitVec 32 → Cont [i32] → Expr Val Cont []}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hrsn_or : rsn = 0xFFFFFFFF#32 ∨ (rsn.toNat < ks.nc.toNat ∧
      (∀ x ∈ kittenClauseLits ks rsn.toNat, x = lit.toNat ∨ ks.vals[x]? = some 2#8) ∧
      lit.toNat ∈ kittenClauseLits ks rsn.toNat))
    (hm1_mid : (array (t := i32) kPtr (kittenHdrWords ks) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
              (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                k1AsgnTailMem E kPtr ks ks R)))))) m1)
    (hfb : J (rsn, ()) m1)
    (hBody : ∀ (rsz roff : BitVec 32) (J2 : Cont [i32]) (m_ar0 : Mem 64),
      ks.lvl = 0#32 → rsn ≠ 0xFFFFFFFF#32 → rsn.toNat < ks.nc.toNat →
      (∀ x ∈ kittenClauseLits ks rsn.toNat, x = lit.toNat ∨ ks.vals[x]? = some 2#8) →
      lit.toNat ∈ kittenClauseLits ks rsn.toNat →
      ks.nc.toNat < E.maxCl → rsz.toNat ≤ 0x3FFF → ks.alen.toNat + rsz.toNat + 1 ≤ E.acap →
      rsz.toNat = kittenClauseSize ks rsn.toNat → roff.toNat = kittenClauseOff ks rsn.toNat →
      K1AsgnWhileInv E kPtr ks lvl0 vals0 R roff rsz lit
        (1#32, 0#32, ks.arena.set ks.alen.toNat rsn) m_ar0 →
      (∀ v m', J (v, ()) m' → J2 (v, ()) m') →
      wp Γ Q X (K_body (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
        (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) (kPtr + BitVec.ofNat 64 (4 * E.oArena))
        ks.nc ks.alen ks.acap rsz roff 1#32 J2) m_ar0) :
    let ptr := fun (b : BitVec 64) (i : Arg Val i32) (k : BitVec 64 → Expr Val Cont []) =>
      .let_ (Op.mk (.zext 32 64) (i, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var b, .var o.1, ())) fun a => k a.1
    wp Γ Q X
      (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var ks.lvl, .imm 0, ())) fun c0 =>
      .jnz (.var c0.1)
        (.let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var rsn, .imm 4294967295, ())) fun c1 =>
        .jnz (.var c1.1)
          (.let_ (Op.mk (.mul i32) (.imm 12, .var E.mv32, ())) fun m12 =>
          .let_ (Op.mk (.add i32) (.imm 32, .var m12.1, ())) fun a1 =>
          .let_ (Op.mk (.lshr i32) (.var E.mv32, .imm 1, ())) fun s1 =>
          .let_ (Op.mk (.add i32) (.var a1.1, .var s1.1, ())) fun a2 =>
          .let_ (Op.mk (.shl i32) (.var E.mc32, .imm 2, ())) fun s2 =>
          .let_ (Op.mk (.add i32) (.var a2.1, .var s2.1, ())) fun a3 =>
          ptr kPtr (.var a3.1) fun pCo =>
          ptr pCo (.var E.mc32) fun pCs =>
          ptr pCs (.var E.mc32) fun pAr0 =>
          .let_ (Op.mk (.mul i32) (.imm 3, .var E.mv32, ())) fun m3 =>
          ptr pAr0 (.var m3.1) fun pAr =>
          ptr pCs (.var rsn) fun pR => .load i32 (.var pR) fun rsz_raw =>
          .group (sig := [[i32]]) (fun _ => .cons (fun p => .jump J (.var p.1, ())) .nil) fun J1 =>
          .let_ (Op.mk (.and i32) (.var rsz_raw, .imm 16383, ())) fun rsz0 =>
          .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var rsz0.1, .imm 1, ())) fun c2 =>
          .jnz (.var c2.1)
            (ptr kPtr (.imm 1) fun p1 => .load i32 (.var p1) fun nc =>
            ptr kPtr (.imm 13) fun p2 => .load i32 (.var p2) fun alen =>
            ptr kPtr (.imm 14) fun p3 => .load i32 (.var p3) fun acap =>
            .let_ (Op.mk (.and i32) (.var rsz_raw, .imm 16383, ())) fun rsz =>
            ptr pCo (.var rsn) fun p4 => .load i32 (.var p4) fun roff =>
            .group (sig := [[i32]]) (fun _ => .cons (fun p => .jump J1.1 (.var p.1, ())) .nil)
              fun J2 =>
            .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var nc, .var E.mc32, ())) fun c3 =>
            .jnz (.var c3.1)
              (.let_ (Op.mk (.add i32) (.var alen, .var rsz.1, ())) fun s0 =>
              .let_ (Op.mk (.add i32) (.var s0.1, .imm 1, ())) fun s1 =>
              .let_ (Op.mk (.cmp .ule i32 .bool rfl) (.var s1.1, .var acap, ())) fun c4 =>
              .jnz (.var c4.1)
                (.let_ (Op.mk (.add i32) (.var alen, .imm 0, ())) fun al0 =>
                ptr pAr (.var al0.1) fun pa0 => .store (t := i32) (.var rsn) (.var pa0)
                  (.let_ (Op.mk (.add i32) (.imm 0, .imm 1, ())) fun na0 =>
                    K_body pCo pCs pAr nc alen acap rsz.1 roff na0.1 J2.1))
                (.jump J2.1 (.var rsn, ())))
              (.jump J2.1 (.var rsn, ())))
            (.jump J1.1 (.var rsn, ())))
          (.jump J (.var rsn, ())))
        (.jump J (.var rsn, ()))) m1 := by
  dsimp only
  refine ka_jnz_eq rfl rfl (fun hk0 => ka_jnz_ne rfl rfl (fun hrsn_ne => ?_)
    fun _ => head_wp_jump rfl rfl hfb) fun _ => head_wp_jump rfl rfl hfb
  obtain ⟨hrsn_nc, hrsn_lits, hrsn_mem⟩ := hrsn_or.resolve_left hrsn_ne
  have hac_lt := ka_acap_lt hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have hrsz_len : rsn.toNat < ks.clSz.length :=
    hsh.clSz_len.symm ▸ Nat.lt_of_lt_of_le hrsn_nc hcl.nc_le
  have hroff_len : rsn.toNat < ks.clOff.length :=
    hsh.clOff_len.symm ▸ Nat.lt_of_lt_of_le hrsn_nc hcl.nc_le
  have hm1_l := k1_asgn_to_learn hm1_mid
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_lshr_imm (c := 1) rfl rfl <|
    head_wp_add rfl rfl <| head_wp_shl_imm (c := 2) rfl rfl <| head_wp_add rfl rfl <|
    ka_ptr_wp rfl <| ka_ptr_wp rfl <| ka_ptr_wp rfl <| head_wp_mul rfl rfl <| ka_ptr_wp rfl ?_
  dsimp only [Arg.val]
  rw [show (4#64 : BitVec 64) = 4 from rfl, k1_asgn_ptr_cloff kPtr hE,
    k1_ptr_clsz_step kPtr hE, k1_ptr_arena_step kPtr hE]
  have hm1_csz := k1_asgn_p1 ▸ (k1_asgn_p1 (X := array (t := i32)
    (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff) ▸ hm1_l)
  refine ka_ld32 rfl rfl hrsz_len hm1_csz <|
    wp_join_group J (fun _ ⟨_, ⟨⟩⟩ _ hv => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl hv)
      fun J1 hJ1 => head_wp_and rfl rfl <|
        ka_jnz_ugt rfl rfl (fun _ => ?_) fun _ => head_wp_jump rfl rfl (hJ1 _ _ hfb)
  refine ka_ld32 (n := 1) rfl rfl (hkh.symm ▸ (by decide)) hm1_l <|
    ka_ld32 (n := 13) rfl rfl (hkh.symm ▸ (by decide)) hm1_l <|
    ka_ld32 (n := 14) rfl rfl (hkh.symm ▸ (by decide)) hm1_l <|
    head_wp_and rfl rfl <| ka_ld32 rfl rfl hroff_len (k1_asgn_p1 ▸ hm1_l) <|
    wp_join_group J1 (fun _ ⟨_, ⟨⟩⟩ _ hv => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl hv)
      fun J2 hJ2 => ka_jnz_ult rfl rfl (fun hmc_cond => ?_)
        fun _ => head_wp_jump rfl rfl (hJ2 _ _ (hJ1 _ _ hfb))
  let rsz : BitVec 32 := ks.clSz[rsn.toNat]'hrsz_len &&& 16383#32
  let roff : BitVec 32 := ks.clOff[rsn.toNat]'hroff_len
  have hrsz_le16k : rsz.toNat ≤ 0x3FFF := by
    dsimp only [rsz]; rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
  have hnc_lt : ks.nc.toNat < E.maxCl := kittenSub_mc32_toNat hE ▸ hmc_cond
  have hacap_eq : ks.acap.toNat = E.acap := by
    rw [hcl.acap_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hac_lt (by decide))]
  have hal_rsz_32 : ks.alen.toNat + rsz.toNat + 1 < 2 ^ 32 :=
    ka_add_rsz_lt32 (Nat.lt_of_le_of_lt hcl.alen_le hac_lt) hrsz_le16k
  have hal_rsz_eq : (ks.alen + rsz + 1#32).toNat = ks.alen.toNat + rsz.toNat + 1 :=
    (ka_add32_1 (ka_add32 (Nat.lt_of_succ_lt hal_rsz_32) ▸ hal_rsz_32)).trans
      (congrArg (· + 1) (ka_add32 (Nat.lt_of_succ_lt hal_rsz_32)))
  refine head_wp_add rfl rfl <| head_wp_add rfl rfl <|
    ka_jnz_ule rfl rfl (fun hal_cond => ?_) fun _ => head_wp_jump rfl rfl (hJ2 _ _ (hJ1 _ _ hfb))
  have hal_rsz_le : ks.alen.toNat + rsz.toNat + 1 ≤ E.acap :=
    hacap_eq ▸ hal_rsz_eq ▸ hal_cond
  have har_len0 : ks.alen.toNat < ks.arena.length :=
    hsh.arena_len.symm ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_succ_le hal_rsz_le)
  have hrsz_eq : rsz.toNat = kittenClauseSize ks rsn.toNat := by
    dsimp only [rsz]; unfold kittenClauseSize
    rw [List.getElem?_eq_getElem hrsz_len, Option.getD_some]
  have hroff_eq : roff.toNat = kittenClauseOff ks rsn.toNat := by
    dsimp only [roff]; unfold kittenClauseOff
    rw [List.getElem?_eq_getElem hroff_len, Option.getD_some]
  refine head_wp_add rfl rfl <|
    ka_st32 rfl (congrArg BitVec.toNat (BitVec.add_zero ks.alen)) har_len0 (k1_asgn_p3 ▸ hm1_l)
      fun m_ar0 hm_ar0 => head_wp_add rfl rfl ?_
  have har0_inv := k1_asgn_ar0_inv (roff := roff) (rsz := rsz) (lit := lit) hsh.arena_len har_len0
    hrsn_nc (k1_asgn_learn_to_while (k1_asgn_p3.symm ▸ hm_ar0))
  exact hBody rsz roff J2 m_ar0 hk0 hrsn_ne hrsn_nc hrsn_lits hrsn_mem hnc_lt hrsz_le16k hal_rsz_le
    hrsz_eq hroff_eq har0_inv fun v m' hv => hJ2 (v, ()) m' (hJ1 (v, ()) m' hv)

/-! ## 3. Main Soundness Theorem -/

/-- FrameCalc `Func.wp` proof for `kitten_assign`. -/
public theorem kitten_assign_wp (Γ : Env)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec) :
    ∀ args m Q X, kittenAssignSpec args m Q X →
      Func.wp Γ kitten_assign_body args m Q X := by
  rintro ⟨kPtr, lit, rsn, ⟨⟩⟩ m Q X
    ⟨E, P, ks, R, hE, hinv, hsync, hmv, hlit, hte, hun, hlvl0, hdec, hrsn_or, hm, hQ⟩
  let ptr : BitVec 64 → Arg Val i32 → (BitVec 64 → Expr Val Cont []) → Expr Val Cont [] :=
    fun b i k =>
    .let_ (Op.mk (.zext 32 64) (i, ())) fun z =>
    .let_ (Op.mk (.mul i64) (.var z.1, .imm 4, ())) fun o =>
    .let_ (Op.mk (.add i64) (.var b, .var o.1, ())) fun a => k a.1
  let eTail := fun (pRsn pTrl pFl : BitVec 64) (v te stored_rsn : BitVec 32) =>
    ptr pRsn (.var v) fun a0 => .store (t := i32) (.var stored_rsn) (.var a0)
      (ptr pTrl (.var te) fun a1 => .store (t := i32) (.var lit) (.var a1)
        (ptr kPtr (.imm 4) fun a2 =>
          .let_ (Op.mk (.add i32) (.var te, .imm 1, ())) fun te1 =>
          .store (t := i32) (.var te1.1) (.var a2)
            (.group (sig := [[]]) (fun _ => .cons (fun _ =>
              ptr pFl (.var v) fun a3 => .load i32 (.var a3) fun fl =>
              ptr pFl (.var v) fun a4 =>
              .group (sig := [[i32]]) (fun _ => .cons (fun p =>
                .store (t := i32) (.var p.1) (.var a4) (.ret ())) .nil) fun Jf =>
                .let_ (Op.mk (.and i32) (.var lit, .imm 1, ())) fun b =>
                .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var b.1, .imm 0, ())) fun c =>
                .jnz (.var c.1)
                  (.let_ (Op.mk (.or i32) (.var fl, .imm 1, ())) fun r => .jump Jf.1 (.var r.1, ()))
                  (.let_ (Op.mk (.not i32) (.imm 1, ())) fun m =>
                  .let_ (Op.mk (.and i32) (.var fl, .var m.1, ())) fun r =>
                  .jump Jf.1 (.var r.1, ()))) .nil) fun Ju =>
              ptr kPtr (.imm 5) fun a5 => .load i32 (.var a5) fun un =>
              .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var un, .imm 0, ())) fun cu =>
              .jnz (.var cu.1)
                (ptr kPtr (.imm 5) fun a6 => ptr kPtr (.imm 5) fun a7 =>
                  .load i32 (.var a7) fun un1 =>
                  .let_ (Op.mk (.sub i32) (.var un1, .imm 1, ())) fun un2 =>
                  .store (t := i32) (.var un2.1) (.var a6) (.jump Ju.1 ()))
                (.jump Ju.1 ()))))
  let eAfter := fun (pCs : BitVec 64) (mv mc nc : BitVec 32) (J2 : Cont [i32]) =>
    ptr pCs (.var mc) fun p0 =>
    .let_ (Op.mk (.shl i32) (.var mv, .imm 1, ())) fun mv2 =>
    ptr p0 (.var mv2.1) fun pU =>
    ptr kPtr (.imm 29) fun pH => .load i32 (.var pH) fun nu =>
    .group (sig := [[]]) (fun _ => .cons (fun _ => .jump J2 (.var nc, ())) .nil) fun Js =>
    .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var nu, .var mv, ())) fun c =>
    .jnz (.var c.1)
      (ptr pU (.var nu) fun aU => .store (t := i32) (.var nc) (.var aU)
        (ptr kPtr (.imm 29) fun aH =>
          .let_ (Op.mk (.add i32) (.var nu, .imm 1, ())) fun nu1 =>
          .store (t := i32) (.var nu1.1) (.var aH) (.jump Js.1 ())))
      (.jump Js.1 ())
  let ePost := fun (pCo pCs : BitVec 64) (mv mc nc alen nant : BitVec 32) (J2 : Cont [i32]) =>
    ptr pCo (.var nc) fun p0 =>
    .let_ (Op.mk (.add i32) (.var alen, .var nant, ())) fun aln =>
    .store (t := i32) (.var aln.1) (.var p0)
      (.group (sig := [[i32]]) (fun _ => .cons (fun pe =>
        ptr pCs (.var nc) fun p1 =>
        .let_ (Op.mk (.or i32) (.imm 1, .imm 16384, ())) fun f0 =>
        .let_ (Op.mk (.shl i32) (.var pe.1, .imm 16, ())) fun f1 =>
        .let_ (Op.mk (.or i32) (.var f0.1, .var f1.1, ())) fun f2 =>
        .store (t := i32) (.var f2.1) (.var p1)
          (ptr kPtr (.imm 13) fun p2 =>
          .let_ (Op.mk (.add i32) (.var alen, .var nant, ())) fun a1 =>
          .let_ (Op.mk (.add i32) (.var a1.1, .imm 1, ())) fun a2 =>
          .store (t := i32) (.var a2.1) (.var p2)
            (ptr kPtr (.imm 1) fun p3 =>
            .let_ (Op.mk (.add i32) (.var nc, .imm 1, ())) fun nc1 =>
            .store (t := i32) (.var nc1.1) (.var p3)
              (.call (as := [i64, i64]) (bs := []) "kitten_add_ticks" (.var kPtr, .imm 1, ())
                fun _ => eAfter pCs mv mc nc J2)))) .nil) fun Je =>
        .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var nant, .imm 65535, ())) fun ce =>
        .jnz (.var ce.1) (.jump Je.1 (.imm 65535, ())) (.jump Je.1 (.var nant, ())))
  let eBody : BitVec 64 → BitVec 32 → BitVec 32 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 32 → BitVec 32 → BitVec 32 → Cont [i32] → Expr Val Cont [] :=
    fun pRsn mv mc pCo pCs pAr nc alen acap rsz roff na0 J2 =>
    .group (sig := [[i32, i32]]) (fun Js => .cons (fun p =>
      .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p.2.1, .var rsz, ())) fun c0 =>
      .jnz (.var c0.1)
        (.let_ (Op.mk (.add i32) (.var roff, .var p.2.1, ())) fun ix =>
        ptr pAr (.var ix.1) fun pa => .load i32 (.var pa) fun ol =>
        .group (sig := [[i32]]) (fun _ => .cons (fun pn =>
          .let_ (Op.mk (.add i32) (.var p.2.1, .imm 1, ())) fun ri1 =>
          .jump Js.1 (.var pn.1, .var ri1.1, ())) .nil) fun Jin =>
        .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var ol, .var lit, ())) fun c1 =>
        .jnz (.var c1.1)
          (.let_ (Op.mk (.lshr i32) (.var ol, .imm 1, ())) fun ov =>
          ptr pRsn (.var ov.1) fun pr => .load i32 (.var pr) fun orsn =>
          .group (sig := [[i32]]) (fun _ => .cons (fun pn => .jump Jin.1 (.var pn.1, ())) .nil)
            fun Jor =>
          .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var orsn, .imm 4294967295, ())) fun c2 =>
          .jnz (.var c2.1)
            (.let_ (Op.mk (.add i32) (.var alen, .var p.1, ())) fun s0 =>
            .let_ (Op.mk (.add i32) (.var s0.1, .imm 1, ())) fun s1 =>
            .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var s1.1, .var acap, ())) fun c3 =>
            .jnz (.var c3.1)
              (.let_ (Op.mk (.add i32) (.var alen, .var p.1, ())) fun s2 =>
              ptr pAr (.var s2.1) fun ps => .store (t := i32) (.var orsn) (.var ps)
                (.let_ (Op.mk (.add i32) (.var p.1, .imm 1, ())) fun na1 =>
                .jump Jor.1 (.var na1.1, ())))
              (.jump Jor.1 (.var p.1, ())))
            (.jump Jor.1 (.var p.1, ())))
          (.jump Jin.1 (.var p.1, ())))
        (.let_ (Op.mk (.add i32) (.var alen, .var p.1, ())) fun aln =>
        ptr pAr (.var aln.1) fun pan => .store (t := i32) (.var lit) (.var pan)
          (ePost pCo pCs mv mc nc alen p.1 J2))) .nil)
      fun Js => .jump Js.1 (.var na0, .imm 0, ())
  let eLearn : BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → Cont [i32] → Expr Val Cont [] :=
    fun pRsn mv mc klvl J =>
    .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var klvl, .imm 0, ())) fun c0 =>
    .jnz (.var c0.1)
      (.let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var rsn, .imm 4294967295, ())) fun c1 =>
      .jnz (.var c1.1)
        (.let_ (Op.mk (.mul i32) (.imm 12, .var mv, ())) fun m12 =>
        .let_ (Op.mk (.add i32) (.imm 32, .var m12.1, ())) fun a1 =>
        .let_ (Op.mk (.lshr i32) (.var mv, .imm 1, ())) fun s1 =>
        .let_ (Op.mk (.add i32) (.var a1.1, .var s1.1, ())) fun a2 =>
        .let_ (Op.mk (.shl i32) (.var mc, .imm 2, ())) fun s2 =>
        .let_ (Op.mk (.add i32) (.var a2.1, .var s2.1, ())) fun a3 =>
        ptr kPtr (.var a3.1) fun pCo => ptr pCo (.var mc) fun pCs =>
        ptr pCs (.var mc) fun pAr0 =>
        .let_ (Op.mk (.mul i32) (.imm 3, .var mv, ())) fun m3 =>
        ptr pAr0 (.var m3.1) fun pAr =>
        ptr pCs (.var rsn) fun pR => .load i32 (.var pR) fun rsz_raw =>
        .group (sig := [[i32]]) (fun _ => .cons (fun p => .jump J (.var p.1, ())) .nil) fun J1 =>
        .let_ (Op.mk (.and i32) (.var rsz_raw, .imm 16383, ())) fun rsz0 =>
        .let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var rsz0.1, .imm 1, ())) fun c2 =>
        .jnz (.var c2.1)
          (ptr kPtr (.imm 1) fun p1 => .load i32 (.var p1) fun nc =>
          ptr kPtr (.imm 13) fun p2 => .load i32 (.var p2) fun alen =>
          ptr kPtr (.imm 14) fun p3 => .load i32 (.var p3) fun acap =>
          .let_ (Op.mk (.and i32) (.var rsz_raw, .imm 16383, ())) fun rsz =>
          ptr pCo (.var rsn) fun p4 => .load i32 (.var p4) fun roff =>
          .group (sig := [[i32]]) (fun _ => .cons (fun p => .jump J1.1 (.var p.1, ())) .nil)
            fun J2 =>
          .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var nc, .var mc, ())) fun c3 =>
          .jnz (.var c3.1)
            (.let_ (Op.mk (.add i32) (.var alen, .var rsz.1, ())) fun s0 =>
            .let_ (Op.mk (.add i32) (.var s0.1, .imm 1, ())) fun s1 =>
            .let_ (Op.mk (.cmp .ule i32 .bool rfl) (.var s1.1, .var acap, ())) fun c4 =>
            .jnz (.var c4.1)
              (.let_ (Op.mk (.add i32) (.var alen, .imm 0, ())) fun al0 =>
              ptr pAr (.var al0.1) fun pa0 => .store (t := i32) (.var rsn) (.var pa0)
                (.let_ (Op.mk (.add i32) (.imm 0, .imm 1, ())) fun na0 =>
                  eBody pRsn mv mc pCo pCs pAr nc alen acap rsz.1 roff na0.1 J2.1))
              (.jump J2.1 (.var rsn, ())))
            (.jump J2.1 (.var rsn, ())))
          (.jump J1.1 (.var rsn, ())))
        (.jump J (.var rsn, ())))
      (.jump J (.var rsn, ()))
  refine ka_func_wp (e :=
    ptr kPtr (.imm 21) fun p0 => .load i32 (.var p0) fun mv =>
    ptr kPtr (.imm 23) fun p1 => .load i32 (.var p1) fun mc =>
    .let_ (Op.mk (.lshr i32) (.var lit, .imm 1, ())) fun v =>
    ptr kPtr (.imm 4) fun p2 => .load i32 (.var p2) fun te =>
    ptr kPtr (.imm 32) fun pLvl =>
    .let_ (Op.mk (.add i32) (.imm 32, .var mv, ())) fun oRsn => ptr kPtr (.var oRsn.1) fun pRsn =>
    .let_ (Op.mk (.mul i32) (.imm 5, .var mv, ())) fun m5 =>
    .let_ (Op.mk (.add i32) (.imm 32, .var m5.1, ())) fun oTrl => ptr kPtr (.var oTrl.1) fun pTrl =>
    .let_ (Op.mk (.mul i32) (.imm 6, .var mv, ())) fun m6 =>
    .let_ (Op.mk (.add i32) (.imm 32, .var m6.1, ())) fun oFl => ptr kPtr (.var oFl.1) fun pFl =>
    .let_ (Op.mk (.mul i32) (.imm 10, .var mv, ())) fun m10 =>
    .let_ (Op.mk (.add i32) (.imm 32, .var m10.1, ())) fun oV => ptr kPtr (.var oV.1) fun pVals =>
    ptr kPtr (.imm 2) fun p3 => .load i32 (.var p3) fun klvl =>
    .let_ (Op.mk (.zext 32 64) (.var lit, ())) fun z1 =>
    .let_ (Op.mk (.add i64) (.var pVals, .var z1.1, ())) fun a1 =>
    .let_ (Op.mk (.trunc 32 8) (.imm 1, ())) fun t1 =>
    .store (t := i8) (.var t1.1) (.var a1.1)
      (.let_ (Op.mk (.xor i32) (.var lit, .imm 1, ())) fun nl =>
      .let_ (Op.mk (.zext 32 64) (.var nl.1, ())) fun z2 =>
      .let_ (Op.mk (.add i64) (.var pVals, .var z2.1, ())) fun a2 =>
      .let_ (Op.mk (.trunc 32 8) (.imm 2, ())) fun t2 =>
      .store (t := i8) (.var t2.1) (.var a2.1)
        (ptr pLvl (.var v.1) fun a3 => .store (t := i32) (.var klvl) (.var a3)
          (.group (sig := [[i32]]) (fun _ => .cons (fun p => eTail pRsn pTrl pFl v.1 te p.1) .nil)
            fun J => eLearn pRsn mv mc klvl J.1)))) rfl ?_
  refine k1_asgn_prologue_wp
      (K := fun mv mc v te pRsn pTrl pFl klvl =>
        .group (sig := [[i32]]) (fun _ => .cons (fun p => eTail pRsn pTrl pFl v te p.1) .nil)
          fun J => eLearn pRsn mv mc klvl J.1)
      hE hinv hmv hlit hm fun m1 lvl0 vals0 hlvl0_eq hvals0_eq hm1 =>
    wp_join_state1 (fun st : KittenState × BitVec 32 => st.2)
      (fun st m' => st.1.max_v = E.mv32 ∧ K1AsgnMidOk E P kPtr ks st.1 lit rsn st.2 ∧
        (array (t := i32) kPtr (kittenHdrWords st.1) ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                  (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                    k1AsgnTailMem E kPtr ks st.1 R)))))) m')
      (fun _ ⟨ksB, stored_rsn⟩ m' ⟨hmvB, hmid, hm'⟩ => by
        rw [Blocks.get_here]
        exact k1_asgn_tail_wp hE hlit hte hun hmvB hlvl0_eq hvals0_eq hmid hm' hQ)
      fun _ hJ =>
        let hm1_mid := k1_asgn_pre_to_mid hm1
        let hmid_self := k1_asgn_mid_self (kPtr := kPtr) hE hinv hsync hmv hlvl0 hdec hrsn_or
        k1_asgn_learn_wp
          (K_body := fun pCo pCs pAr nc alen acap rsz roff na0 J2 =>
            eBody (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) E.mv32 E.mc32 pCo pCs pAr nc alen acap
              rsz roff na0 J2)
          hE hinv hmv hrsn_or hm1_mid (hJ (ks, rsn) m1 ⟨hmv, hmid_self, hm1_mid⟩)
          fun rsz roff J2 m_ar0 hk0 hrsn_ne hrsn_nc hrsn_lits hrsn_mem hnc_lt hrsz_le16k
            hal_rsz_le hrsz_eq hroff_eq har0_inv hJ2 =>
          k1_asgn_while_wp
            (K := fun nant =>
              .let_ (Op.mk (.add i32) (.var ks.alen, .var nant, ())) fun aln =>
              ptr (kPtr + BitVec.ofNat 64 (4 * E.oArena)) (.var aln.1) fun pan =>
                .store (t := i32) (.var lit) (.var pan)
                  (ePost (kPtr + BitVec.ofNat 64 (4 * E.oClOff))
                    (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) E.mv32 E.mc32 ks.nc ks.alen nant J2))
            hE hinv hsync hmv hrsn_nc hrsn_lits hrsn_mem hrsz_eq hroff_eq hrsz_le16k
            hal_rsz_le har0_inv fun nant ar' m2 hna_le_rsz hal_na_lt har'_len har'_pre har'_ant
              hm2 =>
            have hac_lt := ka_acap_lt hE
            have hal_na_idx : (ks.alen + nant).toNat = ks.alen.toNat + nant.toNat :=
              ka_add32 (Nat.lt_trans (Nat.lt_trans hal_na_lt hac_lt) (by decide))
            have hal_na_ar : ks.alen.toNat + nant.toNat < ar'.length := har'_len.symm ▸ hal_na_lt
            head_wp_add rfl rfl <| ka_st32 rfl hal_na_idx hal_na_ar (k1_asgn_p1 ▸ hm2)
              fun m3 hm3 =>
              k1_asgn_post_while_wp
                (K_ticks := eAfter (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) E.mv32 E.mc32 ks.nc J2)
                hAddTicks hE hinv hmv hlvl0_eq hvals0_eq hnc_lt hrsz_le16k
                hna_le_rsz (List.length_set.trans har'_len)
                (k1_asgn_while_to_learn (k1_asgn_p1 ▸ hm3))
                fun tk' m8 hm8 =>
                  k1_asgn_after_ticks_wp hE hinv hsync hmv hlit hk0 hrsn_ne hrsn_nc hrsn_lits
                    hrsn_mem hnc_lt (Nat.le_trans hna_le_rsz (Nat.le_trans hrsz_le16k (by decide)))
                    hal_na_lt (List.length_set.trans har'_len)
                    (fun i hi => by
                      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hi
                        (Nat.le_add_right _ _)))]
                      exact har'_pre i hi)
                    (fun j hj => by
                      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hj _))]
                      exact har'_ant j hj)
                    (List.getElem?_set_self hal_na_ar) rfl rfl hm8
                    fun ksL m' hmvL hmidL hmL =>
                      hJ2 ks.nc m' (hJ (ksL, ks.nc) m' ⟨hmvL, hmidL, hmL⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
