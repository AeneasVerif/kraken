/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Forward.ScanLitHelpers
public import LeanQbe.T.Examples.Kissat.Src.Forward
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_forward_scan_literal`
(`Proofs.Forward.kissat_forward_scan_literal`)

Direct `O(1)` `FC.Head` soundness proof against `Spec.Forward.forwardScanLiteralSpec`,
delegating tail compaction to `ScanLitHelpers.sl_compact_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Spec.Limits LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Src.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Header, Memory Predicate & Pure Arithmetic Helpers -/

private noncomputable def slH (h : FullHdr) (ni nr : BitVec 64) : FullHdr :=
  { h with num_irred := ni, num_redundant := nr }

private theorem slH_self (h : FullHdr) : slH h h.num_irred h.num_redundant = h := rfl

private theorem slHdr_set_ag (h : FullHdr) (ni nr ag wu asz ag' : BitVec 64) :
    (slHdr (slH h ni nr) ag wu asz).set_arena_garbage ag' = slHdr (slH h ni nr) ag' wu asz := by
  cases h; rfl

private theorem slHdr_set_asz' (h : FullHdr) (ni nr ag wu asz asz' : BitVec 64) :
    (slHdr (slH h ni nr) ag wu asz).set_ant_sz asz' = slHdr (slH h ni nr) ag wu asz' := by
  cases h; rfl

private theorem slHdr_fin (h : FullHdr) (ag wu asz ni nr : BitVec 64) :
    ((((h.set_arena_garbage ag).set_wusable wu).set_ant_sz asz).set_num_irred ni).set_num_redundant
      nr = slHdr (slH h ni nr) ag wu asz := by
  cases h; rfl

private theorem slHdr_noop (h : FullHdr) :
    ((((h.set_arena_garbage h.arena_garbage).set_wusable h.wusable).set_ant_sz
      h.ant_sz).set_num_irred h.num_irred).set_num_redundant h.num_redundant = h := by
  cases h; rfl

private theorem slHdr_set_nr (h : FullHdr) (ag wu asz ni nr nr' : BitVec 64) :
    (slHdr (slH h ni nr) ag wu asz).set_num_redundant nr' = slHdr (slH h ni nr') ag wu asz := by
  cases h; rfl

private theorem slHdr_set_ni (h : FullHdr) (ag wu asz ni nr ni' : BitVec 64) :
    (slHdr (slH h ni nr) ag wu asz).set_num_irred ni' = slHdr (slH h ni' nr) ag wu asz := by
  cases h; rfl

private theorem slHdr_dec (h : FullHdr) (ag wu asz ni nr : BitVec 64) (chdr : BitVec 32) :
    let hc := decClauseCountHdr (slHdr (slH h ni nr) ag wu asz) chdr
    hc = slHdr (slH h hc.num_irred hc.num_redundant) ag wu asz := by
  dsimp only; unfold decClauseCountHdr
  by_cases h1 : (chdr &&& 0x00080000#32) ≠ 0#32
  · rw [ite_eq_left h1]; rfl
  · rw [ite_eq_right h1]
    by_cases h2 : (chdr &&& 0x00400000#32) ≠ 0#32
    · rw [ite_eq_left h2]
      by_cases h3 : 0#64 < (slHdr (slH h ni nr) ag wu asz).num_redundant
      · rw [ite_eq_left h3, slHdr_set_nr]; rfl
      · rw [ite_eq_right h3]; rfl
    · rw [ite_eq_right h2]
      by_cases h4 : 0#64 < (slHdr (slH h ni nr) ag wu asz).num_irred
      · rw [ite_eq_left h4, slHdr_set_ni]; rfl
      · rw [ite_eq_right h4]; rfl

private theorem sl_ok_slH {h : FullHdr} {ag wu asz ni0 nr0 ni1 nr1 : BitVec 64}
    {vals lm : List (BitVec 8)} {fl ar wvec wstk occ : List (BitVec 32)}
    (hok : ScanLitOk (slHdr (slH h ni0 nr0) ag wu asz) vals lm fl ar wvec wstk occ) :
    ScanLitOk (slHdr (slH h ni1 nr1) ag wu asz) vals lm fl ar wvec wstk occ :=
  { max_vars_lt := hok.max_vars_lt, arena_cap_lt := hok.arena_cap_lt, wcap_lt := hok.wcap_lt,
    cur_vars_le := hok.cur_vars_le, arena_len_le := hok.arena_len_le, wlen_le := hok.wlen_le,
    vals_len := hok.vals_len, lm_len := hok.lm_len, fl_len := hok.fl_len, ar_len := hok.ar_len,
    wvec_len := hok.wvec_len, wstk_len := hok.wstk_len, occ_len := hok.occ_len,
    dense_nz := hok.dense_nz }

private theorem sl_with_flags {h : FullHdr} {F_cur : List (List Nat)}
    {vals lm : List (BitVec 8)} {ar0 wvec0 wstk0 occ fl fl' ar wstk : List (BitVec 32)}
    {cref scan_lit : BitVec 32} {off_s end_s p q : Nat} {ag : BitVec 64}
    (hinv : ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s p q
      ag fl ar wstk) (hfl' : fl'.length = h.max_vars.toNat) :
    ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s p q
      ag fl' ar wstk :=
  ⟨{ hinv.1 with fl_len := hfl' }, hinv.2⟩

private def SlMem (hp : BitVec 64) (h : FullHdr) (ag wu asz ni nr : BitVec 64)
    (vals lm : List (BitVec 8)) (fl ar wvec wstk occ : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((slHdr (slH h ni nr) ag wu asz).At hp) ⋆
    (array (t := i8) h.values vals ⋆ (array (t := i8) h.lit_mark lm ⋆
      (array (t := i32) h.flags fl ⋆ (array (t := i32) h.arena ar ⋆
        (array (t := i32) h.watch_vec wvec ⋆ (array (t := i32) h.watch_stk wstk ⋆
          (array (t := i32) h.work_stk2 occ ⋆ R)))))))

private theorem slMem_to_mark {H V L Fl Ar Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (V ⋆ (L ⋆ (Fl ⋆ (Ar ⋆ Rest))))) m) :
    (H ⋆ Ar ⋆ V ⋆ Fl ⋆ (L ⋆ Rest)) m := by
  simp only [sep_assoc] at hm ⊢
  rw [sep_comm_l Fl Ar, sep_comm_l L Ar, sep_comm_l V Ar, sep_comm_l L Fl] at hm; exact hm

private theorem slMem_of_mark {H V L Fl Ar Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ Ar ⋆ V ⋆ Fl ⋆ (L ⋆ Rest)) m) :
    (H ⋆ (V ⋆ (L ⋆ (Fl ⋆ (Ar ⋆ Rest))))) m := by
  simp only [sep_assoc] at hm ⊢
  rw [sep_comm_l Fl L, sep_comm_l Ar V, sep_comm_l Ar L, sep_comm_l Ar Fl] at hm; exact hm

private theorem sl_mul2_add1_lt {l cv mx : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mx) :
    2 * l + 1 < 4 * mx := by
  have h1 := Nat.mul_le_mul_left 2 hl; rw [Nat.mul_succ, ← Nat.mul_assoc] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans h1 (Nat.mul_le_mul_left 4 hcv))

private theorem sl_xor1_lt {x cv : Nat} (h : x < 2 * cv) : x ^^^ 1 < 2 * cv := by
  have hdiv : (x ^^^ 1) / 2 < cv := by
    have := litVar_litNeg x; unfold litVar litNeg at this
    rw [this]; exact Nat.div_lt_of_lt_mul h
  have hmod : (x ^^^ 1) % 2 < 2 := Nat.mod_lt _ (by decide)
  have h2 := Nat.mul_le_mul_left 2 hdiv; rw [Nat.mul_succ] at h2
  have hlt : 2 * ((x ^^^ 1) / 2) + (x ^^^ 1) % 2 < 2 * ((x ^^^ 1) / 2) + 2 :=
    Nat.add_lt_add_left hmod _
  rw [Nat.div_add_mod] at hlt
  exact Nat.lt_of_lt_of_le hlt h2

private theorem sl_add1_64 {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem sl_add2_64 {a : BitVec 64} (h : a.toNat + 2 < 2 ^ 64) :
    (a + 2#64).toNat = a.toNat + 2 := by
  rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h]

private theorem sl_add1_32 {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem sl_shl1_lit (x : BitVec 32) :
    (x.setWidth 64 <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, Nat.shiftLeft_eq, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt (by decide : 0 < 2))
      (by decide))]

private theorem sl_shl1_add1_lit (x : BitVec 32) :
    (x.setWidth 64 <<< (1 : Nat) + 1#64).toNat = 2 * x.toNat + 1 := by
  rw [BitVec.toNat_add, sl_shl1_lit, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ
      (Nat.mul_lt_mul_of_pos_left x.isLt (by decide : 0 < 2))) (by decide))]

private theorem sl_addr1 (b idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    b + idx = b + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq (by
    change idx.toNat = (BitVec.ofNat 64 (1 * n)).toNat
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt])

private theorem sl_addr4 (b idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq (by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm])

private theorem sl_lm_nz_getD {lm : List (BitVec 8)} {x : Nat} (hbd : x < lm.length)
    (hnz : (lm[x]'hbd).setWidth 32 ≠ 0#32) : lm[x]?.getD 0#8 ≠ 0#8 := by
  rw [List.getElem?_eq_getElem hbd, Option.getD_some]; intro h0; apply hnz; rw [h0]; rfl

private theorem sl_vals_ff {F_cur : List (List Nat)} {cv : Nat} {vals : List (BitVec 8)} {x : Nat}
    (hvs : Level0ValsSound F_cur cv vals) (hx_lt : x < 2 * cv) (hbd : x < vals.length)
    (hnp : ¬ ((0#32 : BitVec 32).slt ((vals[x]'hbd).signExtend 32) = true))
    (hnz : (vals[x]'hbd).signExtend 32 ≠ 0#32) : vals[x]?.getD 0#8 = 0xFF#8 := by
  have hdom := hvs.domain x hx_lt
  rw [List.getElem?_eq_getElem hbd, Option.getD_some] at hdom ⊢
  exact bv8_dom_neg_of_not_pos_ne0 hdom hnp hnz

private theorem sl_ng_of_and {ar : List (BitVec 32)} {cr : Nat}
    (hbd : cr < ar.length) (hc : (ar[cr]'hbd &&& 0x00080000#32) = 0#32) :
    arenaClauseGarb ar cr = false := by
  unfold arenaClauseGarb arenaHdr; rw [List.getElem?_eq_getElem hbd, Option.getD_some, hc]; rfl

/-! ## 2. `FC.Head` Memory & Control Micro-Kit -/

private theorem sl_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem sl_ld_r {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hl : ∀ {m1}, Q m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  sl_ld_l (sep_comm P Q ▸ hm) hl
private theorem sl_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem sl_st_r {P Q Q' : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ Q) m) (hs : ∀ {m1}, Q m1 → storeOk m1 t a ∧ Q' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P ⋆ Q') (storeMem m t a v) :=
  let ⟨h1, h2⟩ := sl_st_l (sep_comm P Q ▸ hm) hs; ⟨h1, sep_comm Q' P ▸ h2⟩

section HeadKit
variable {Γ : Env} {Q : Post [i32]} {X : XPost} {hp : BitVec 64} {h : FullHdr}
  {ag wu asz ni nr : BitVec 64} {vals lm : List (BitVec 8)}
  {fl ar wvec wstk occ : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}

private theorem sl_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont [i32]}
    (hoff : off + 8 ≤ 1152)
    (hs : ((slHdr (slH h ni nr) ag wu asz).toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m := head_wp_add rfl rfl <| head_wp_load rfl (sl_ld_l hm fun h1 => by
  have hbl := FullHdr.toBytes_length (slHdr (slH h ni nr) ag wu asz)
  have hsp := bytes_slice hp _ off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; exact loadVal_cell64 (hsp ▸ (show bytes hp _ _ from h1))) hk

private theorem sl_st_hdr {off : Nat} {v0 : BitVec 64} {v1 : Val i64}
    {ag' wu' asz' ni' nr' : BitVec 64} {k : Expr Val Cont [i32]} (hoff : off + 8 ≤ 1152)
    (hs : ((slHdr (slH h ni nr) ag wu asz).toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hu : (slHdr (slH h ni nr) ag wu asz).toBytes.take off ++ Int.toBytes 8 v1.toInt ++
      (slHdr (slH h ni nr) ag wu asz).toBytes.drop (off + 8) =
      (slHdr (slH h ni' nr') ag' wu' asz').toBytes)
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hk : ∀ m', SlMem hp h ag' wu' asz' ni' nr' vals lm fl ar wvec wstk occ R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (.var v1) (.var p.1) k) m := by
  have hst := sl_st_l hm fun h1 => by
    have hbl := FullHdr.toBytes_length (slHdr (slH h ni nr) ag wu asz)
    have hsp := bytes_slice hp (slHdr (slH h ni nr) ag wu asz).toBytes off 8
      (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hs] at hsp; have hr := store_cell64 v1 (hsp ▸ (show bytes hp _ _ from h1))
    refine ⟨hr.1, ?_⟩; show bytes hp (slHdr (slH h ni' nr') ag' wu' asz').toBytes _
    rw [← hu, bytes_slice_replace hp _ (Int.toBytes 8 v1.toInt) off 8
      (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2
  exact head_wp_add rfl rfl ⟨hst.1, hk _ hst.2⟩

private theorem sl_ld32 {base idx : BitVec 64} {n : Nat} {v : BitVec 32}
    {k : Val i32 → Expr Val Cont [i32]} (hn : idx.toNat = n)
    (hl : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl (sl_addr4 base idx hn ▸ hl) hk

private theorem sl_ld8 {base idx : BitVec 64} {n : Nat} {v : BitVec 8}
    {k : Val i8 → Expr Val Cont [i32]} (hn : idx.toNat = n)
    (hl : loadVal m i8 (base + BitVec.ofNat 64 (i8.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var base, .var idx, ())) fun p =>
      .load i8 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (sl_addr1 base idx hn ▸ hl) hk

private theorem sl_ld_vals {idx : BitVec 64} {n : Nat} {k : Val i8 → Expr Val Cont [i32]}
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hn : idx.toNat = n) (hi : n < vals.length) :
    wp Γ Q X (k (vals[n]'hi)) m → wp Γ Q X (.let_ (Op.mk (.add i64) (.var h.values, .var idx, ()))
      fun p => .load i8 (.var p.1) k) m :=
  sl_ld8 hn (sl_ld_r hm (loadVal_array (t := i8) (by decide) hi))

private theorem sl_ld_lm {idx : BitVec 64} {n : Nat} {k : Val i8 → Expr Val Cont [i32]}
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hn : idx.toNat = n) (hi : n < lm.length) :
    wp Γ Q X (k (lm[n]'hi)) m → wp Γ Q X (.let_ (Op.mk (.add i64) (.var h.lit_mark, .var idx, ()))
      fun p => .load i8 (.var p.1) k) m :=
  sl_ld8 hn (sl_ld_r hm fun h1 => sl_ld_r h1 (loadVal_array (t := i8) (by decide) hi))

private theorem sl_ld_ar {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [i32]}
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hn : idx.toNat = n) (hi : n < ar.length) :
    wp Γ Q X (k (ar[n]'hi)) m → wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ()))
      fun o => .let_ (Op.mk (.add i64) (.var h.arena, .var o.1, ())) fun p =>
        .load i32 (.var p.1) k) m :=
  sl_ld32 hn (sl_ld_r hm fun h1 => sl_ld_r h1 fun h2 =>
    sl_ld_r h2 fun h3 => sl_ld_r h3 (loadVal_array (t := i32) (by decide) hi))

private theorem sl_st_ar_or {idx : BitVec 64} {n : Nat} {a b : BitVec 32} {k : Expr Val Cont [i32]}
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hn : idx.toNat = n) (hi : n < ar.length)
    (hk : ∀ m', SlMem hp h ag wu asz ni nr vals lm fl (ar.set n (a ||| b)) wvec wstk occ R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.arena, .var o.1, ())) fun p =>
      .let_ (Op.mk (.or i32) (.var a, .imm b, ())) fun v =>
        .store (.var v.1) (.var p.1) k) m :=
  let hs := sl_st_r hm fun h1 => sl_st_r h1 fun h2 =>
    sl_st_r h2 fun h3 => sl_st_r h3 (store_array (t := i32) (a ||| b) (by decide) hi)
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_or (va := a) (vb := b) rfl rfl
    ⟨sl_addr4 h.arena idx hn ▸ hs.1, hk _ (sl_addr4 h.arena idx hn ▸ hs.2)⟩

private theorem sl_ld_wvec {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [i32]}
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hn : idx.toNat = n) (hi : n < wvec.length) :
    wp Γ Q X (k (wvec[n]'hi)) m → wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ()))
      fun o => .let_ (Op.mk (.add i64) (.var h.watch_vec, .var o.1, ())) fun p =>
        .load i32 (.var p.1) k) m :=
  sl_ld32 hn (sl_ld_r hm fun h1 => sl_ld_r h1 fun h2 => sl_ld_r h2 fun h3 =>
    sl_ld_r h3 fun h4 => sl_ld_r h4 (loadVal_array (t := i32) (by decide) hi))

private theorem sl_ld_wstk {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [i32]}
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hn : idx.toNat = n) (hi : n < wstk.length) :
    wp Γ Q X (k (wstk[n]'hi)) m → wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ()))
      fun o => .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o.1, ())) fun p =>
        .load i32 (.var p.1) k) m :=
  sl_ld32 hn (sl_ld_r hm fun h1 => sl_ld_r h1 fun h2 => sl_ld_r h2 fun h3 =>
    sl_ld_r h3 fun h4 => sl_ld_r h4 fun h5 => sl_ld_r h5 (loadVal_array (t := i32) (by decide) hi))

private theorem sl_st_wstk {idx : BitVec 64} {n : Nat} {v : Val i32} {k : Expr Val Cont [i32]}
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hn : idx.toNat = n) (hi : n < wstk.length)
    (hk : ∀ m', SlMem hp h ag wu asz ni nr vals lm fl ar wvec (wstk.set n v) occ R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o.1, ())) fun p =>
        .store (.var v) (.var p.1) k) m :=
  let hs := sl_st_r hm fun h1 => sl_st_r h1 fun h2 => sl_st_r h2 fun h3 =>
    sl_st_r h3 fun h4 => sl_st_r h4 fun h5 => sl_st_r h5 (store_array (t := i32) v (by decide) hi)
  head_wp_mul rfl rfl <| head_wp_add rfl rfl
    ⟨sl_addr4 h.watch_stk idx hn ▸ hs.1, hk _ (sl_addr4 h.watch_stk idx hn ▸ hs.2)⟩

private theorem sl_ld_occ {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [i32]}
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hn : idx.toNat = n) (hi : n < occ.length) :
    wp Γ Q X (k (occ[n]'hi)) m → wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ()))
      fun o => .let_ (Op.mk (.add i64) (.var h.work_stk2, .var o.1, ())) fun p =>
        .load i32 (.var p.1) k) m :=
  sl_ld32 hn (sl_ld_r hm fun h1 => sl_ld_r h1 fun h2 => sl_ld_r h2 fun h3 =>
    sl_ld_r h3 fun h4 => sl_ld_r h4 fun h5 => sl_ld_r h5 fun h6 =>
      sl_ld_r h6 (loadVal_array (t := i32) (by decide) hi))

private theorem sl_shl1 {a : BitVec 64} {k : K1 [i32] i64}
    (h : wp Γ Q X (k (a <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun p =>
      .let_ (Op.mk (.shl i64) (.var a, .var p.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl (by decide) h

private theorem sl_zext {a : BitVec 32} {k : K1 [i32] i64}
    (h : wp Γ Q X (k (a.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var a, ())) k) m :=
  head_wp_zext (va := a) rfl (by decide) h

private theorem sl_add1 {a : BitVec 64} {k : K1 [i32] i64} (h : wp Γ Q X (k (a + 1#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .imm 1#64, ())) k) m :=
  head_wp_add (va := a) (vb := 1#64) rfl rfl h

private theorem sl_jnz_ult64 {a b : BitVec 64} {e1 e2 : Expr Val Cont [i32]}
    (h1 : a.toNat < b.toNat → wp Γ Q X e1 m) (h2 : b.toNat ≤ a.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var a, .var b, ())) fun p =>
      .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_ult (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ult] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.le_of_not_lt (by rw [BitVec.ult] at h; exact of_decide_eq_false h)))

private theorem sl_jnz_ult32 {a b : BitVec 32} {e1 e2 : Expr Val Cont [i32]}
    (h1 : a.toNat < b.toNat → wp Γ Q X e1 m) (h2 : b.toNat ≤ a.toNat → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var a, .var b, ())) fun p =>
      .jnz (.var p.1) e1 e2) m :=
  head_wp_cmp_ult (va := a) (vb := b) rfl rfl <| head_wp_jnz rfl
    (fun h => h1 (by rw [BitVec.ult] at h; exact of_decide_eq_true h))
    (fun h => h2 (Nat.le_of_not_lt (by rw [BitVec.ult] at h; exact of_decide_eq_false h)))

private theorem sl_jnz_u8_eq0 {v : BitVec 8} {e1 e2 : Expr Val Cont [i32]}
    (h1 : v.setWidth 32 = 0#32 → wp Γ Q X e1 m) (h2 : v.setWidth 32 ≠ 0#32 → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z8 =>
      .let_ (Op.mk (.zext 8 32) (.var v, ())) fun v32 =>
      .let_ (Op.mk (.zext 8 32) (.var z8.1, ())) fun z32 =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var v32.1, .var z32.1, ())) fun b =>
      .jnz (.var b.1) e1 e2) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext (va := v) rfl (by decide) <|
    head_wp_zext (va := 0#8) rfl (by decide) <| head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
      (fun h => h1 (beq_iff_eq.mp h)) (fun h => h2 (beq_eq_false_iff_ne.mp h))

private theorem sl_jnz_u8_ne0 {v : BitVec 8} {e1 e2 : Expr Val Cont [i32]}
    (h1 : v.setWidth 32 ≠ 0#32 → wp Γ Q X e1 m) (h2 : v.setWidth 32 = 0#32 → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z8 =>
      .let_ (Op.mk (.zext 8 32) (.var v, ())) fun v32 =>
      .let_ (Op.mk (.zext 8 32) (.var z8.1, ())) fun z32 =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var v32.1, .var z32.1, ())) fun b =>
      .jnz (.var b.1) e1 e2) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext (va := v) rfl (by decide) <|
    head_wp_zext (va := 0#8) rfl (by decide) <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
      (fun h => h1 (bne_iff_ne.mp h)) (fun h => h2 (by simpa using h))

private theorem sl_jnz_i8_sgt0 {v : BitVec 8} {e1 e2 : Expr Val Cont [i32]}
    (h1 : (0#32 : BitVec 32).slt (v.signExtend 32) = true → wp Γ Q X e1 m)
    (h2 : (0#32 : BitVec 32).slt (v.signExtend 32) = false → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z8 =>
      .let_ (Op.mk (.sext 8 32) (.var v, ())) fun v32 =>
      .let_ (Op.mk (.sext 8 32) (.var z8.1, ())) fun z32 =>
      .let_ (Op.mk (.cmp .sgt i32 .bool rfl) (.var v32.1, .var z32.1, ())) fun b =>
      .jnz (.var b.1) e1 e2) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext (va := v) rfl (by decide) <|
    head_wp_sext (va := 0#8) rfl (by decide) <| head_wp_cmp_sgt rfl rfl <| head_wp_jnz rfl h1 h2

private theorem sl_jnz_i8_eq0 {v : BitVec 8} {e1 e2 : Expr Val Cont [i32]}
    (h1 : v.signExtend 32 = 0#32 → wp Γ Q X e1 m)
    (h2 : v.signExtend 32 ≠ 0#32 → wp Γ Q X e2 m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z8 =>
      .let_ (Op.mk (.sext 8 32) (.var v, ())) fun v32 =>
      .let_ (Op.mk (.sext 8 32) (.var z8.1, ())) fun z32 =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var v32.1, .var z32.1, ())) fun b =>
      .jnz (.var b.1) e1 e2) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext (va := v) rfl (by decide) <|
    head_wp_sext (va := 0#8) rfl (by decide) <| head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
      (fun h => h1 (beq_iff_eq.mp h)) (fun h => h2 (beq_eq_false_iff_ne.mp h))

private theorem sl_preamble_wp {scan_lit : BitVec 32}
    {k : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Tup Val [i64] → Val i64 →
      Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i32]}
    (hh0 : slHdr (slH h ni nr) ag wu asz = h)
    (h2sl0 : 2 * scan_lit.toNat < wvec.length) (h2sl1 : 2 * scan_lit.toNat + 1 < wvec.length)
    (hsl_occ : scan_lit.toNat < occ.length)
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hret : Q (0xFFFFFFFF#32, ()) m)
    (hk : wp Γ Q X (k h.arena h.lit_mark h.values h.watch_vec h.watch_stk
      ((wvec[2 * scan_lit.toNat]'h2sl0).setWidth 64, ()) h.work_stk2
      (1#64 + ((occ[scan_lit.toNat]'hsl_occ).setWidth 64 + 31#64) >>> 5, ())
      ((wvec[2 * scan_lit.toNat]'h2sl0).setWidth 64 +
        (wvec[2 * scan_lit.toNat + 1]'h2sl1).setWidth 64, ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 112), ())) fun p0 =>
       .load i64 (.var p0.1) fun par =>
       .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 808), ())) fun p1 =>
       .load i64 (.var p1.1) fun plm =>
       .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 64), ())) fun p2 =>
       .load i64 (.var p2.1) fun pvals =>
       .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 104), ())) fun p3 =>
       .load i64 (.var p3.1) fun pwv =>
       .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 120), ())) fun p4 =>
       .load i64 (.var p4.1) fun pws =>
       .let_ (Op.mk (.zext 32 64) (.var scan_lit, ())) fun z0 =>
       .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s0 =>
       .let_ (Op.mk (.shl i64) (.var z0.1, .var s0.1, ())) fun l0 =>
       .let_ (Op.mk (.mul i64) (.var l0.1, .imm 4#64, ())) fun m0 =>
       .let_ (Op.mk (.add i64) (.var pwv, .var m0.1, ())) fun a0 =>
       .load i32 (.var a0.1) fun v0 =>
       .let_ (Op.mk (.zext 32 64) (.var v0, ())) fun off =>
       .let_ (Op.mk (.zext 32 64) (.var scan_lit, ())) fun z1 =>
       .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s1 =>
       .let_ (Op.mk (.shl i64) (.var z1.1, .var s1.1, ())) fun l1 =>
       .let_ (Op.mk (.add i64) (.var l1.1, .imm 1#64, ())) fun l1p =>
       .let_ (Op.mk (.mul i64) (.var l1p.1, .imm 4#64, ())) fun m1 =>
       .let_ (Op.mk (.add i64) (.var pwv, .var m1.1, ())) fun a1 =>
       .load i32 (.var a1.1) fun v1 =>
       .let_ (Op.mk (.zext 32 64) (.var v1, ())) fun wsz =>
       .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var wsz.1, .imm 0#64, ())) fun b0 =>
       .jnz (.var b0.1) (.ret (.imm 0xFFFFFFFF#32, ()))
         (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 856), ())) fun p5 =>
          .load i64 (.var p5.1) fun pocc =>
          .let_ (Op.mk (.zext 32 64) (.var scan_lit, ())) fun z2 =>
          .let_ (Op.mk (.mul i64) (.var z2.1, .imm 4#64, ())) fun m2 =>
          .let_ (Op.mk (.add i64) (.var pocc, .var m2.1, ())) fun a2 =>
          .load i32 (.var a2.1) fun v2 =>
          .let_ (Op.mk (.zext 32 64) (.var v2, ())) fun nw =>
          .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var nw.1, .imm 0#64, ())) fun b1 =>
          .jnz (.var b1.1) (.ret (.imm 0xFFFFFFFF#32, ()))
            (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var nw.1, .imm 1000#64, ())) fun b2 =>
             .jnz (.var b2.1) (.ret (.imm 0xFFFFFFFF#32, ()))
               (.let_ (Op.mk (.add i64) (.var nw.1, .imm 31#64, ())) fun n31 =>
                .let_ (Op.mk (.sext 32 64) (.imm 5#32, ())) fun s5 =>
                .let_ (Op.mk (.lshr i64) (.var n31.1, .var s5.1, ())) fun sh =>
                .let_ (Op.mk (.add i64) (.imm 1#64, .var sh.1, ())) fun st =>
                .let_ (Op.mk (.add i64) (.var off.1, .var wsz.1, ())) fun en =>
                  k par plm pvals pwv pws off pocc st en)))) m :=
  sl_ld_hdr (val := h.arena) (by decide) (by rw [hh0]; exact h.slice_arena) hm <|
    sl_ld_hdr (val := h.lit_mark) (by decide) (by rw [hh0]; exact h.slice_lit_mark) hm <|
    sl_ld_hdr (val := h.values) (by decide) (by rw [hh0]; exact h.slice_values) hm <|
    sl_ld_hdr (val := h.watch_vec) (by decide) (by rw [hh0]; exact h.slice_watch_vec) hm <|
    sl_ld_hdr (val := h.watch_stk) (by decide) (by rw [hh0]; exact h.slice_watch_stk) hm <|
    sl_zext <| sl_shl1 <| sl_ld_wvec hm (sl_shl1_lit scan_lit) h2sl0 <| sl_zext <|
    sl_zext <| sl_shl1 <| sl_add1 <| sl_ld_wvec hm (sl_shl1_add1_lit scan_lit) h2sl1 <| sl_zext <|
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_ret rfl hret) fun _ =>
    sl_ld_hdr (val := h.work_stk2) (by decide) (by rw [hh0]; exact h.slice_work_stk2) hm <|
    sl_zext <| sl_ld_occ hm (bv32_setWidth64_toNat scan_lit) hsl_occ <| sl_zext <|
    head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_ret rfl hret) fun _ =>
    head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_ret rfl hret) fun _ =>
    head_wp_add rfl rfl <| head_wp_sext rfl (by decide) <|
    head_wp_lshr_imm (c := 5) rfl (by decide) <|
    head_wp_add (va := 1#64) (vb := ((occ[scan_lit.toNat]'hsl_occ).setWidth 64 + 31#64) >>> 5)
      rfl rfl <|
    head_wp_add (va := (wvec[2 * scan_lit.toNat]'h2sl0).setWidth 64)
      (vb := (wvec[2 * scan_lit.toNat + 1]'h2sl1).setWidth 64) rfl rfl hk

private theorem sl_outer_step_wp {p : BitVec 64}
    {eT eF : Val i32 → Tup Val [i64] → Expr Val Cont [i32]}
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hp_ws : p.toNat < wstk.length)
    (hT : (wstk[p.toNat]'hp_ws &&& 0x80000000#32) ≠ 0#32 →
      wp Γ Q X (eT (wstk[p.toNat]'hp_ws) (p + 1#64, ())) m)
    (hF : (wstk[p.toNat]'hp_ws &&& 0x80000000#32) = 0#32 →
      wp Γ Q X (eF (wstk[p.toNat]'hp_ws) (p + 1#64, ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (.var p, .imm 4#64, ())) fun o =>
       .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o.1, ())) fun a =>
       .load i32 (.var a.1) fun w0 =>
       .let_ (Op.mk (.add i64) (.var p, .imm 1#64, ())) fun p1 =>
       .let_ (Op.mk (.and i32) (.var w0, .imm 0x80000000#32, ())) fun f =>
       .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var f.1, .imm 0#32, ())) fun b =>
       .jnz (.var b.1) (eT w0 p1) (eF w0 p1)) m :=
  sl_ld_wstk hm rfl hp_ws <| sl_add1 <| head_wp_and (va := wstk[p.toNat]'hp_ws)
    (vb := 0x80000000#32) rfl rfl <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (by simpa using h))

private theorem sl_occ_head_wp {p1 end_s steps : BitVec 64} {n1 : Nat}
    {eB : Expr Val Cont [i32]}
    {eG eK : Val i32 → Tup Val [i64] → Tup Val [i64] → Val i32 → Expr Val Cont [i32]}
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hn1 : p1.toNat = n1) (hlt : n1 < end_s.toNat) (hp1_ws : n1 < wstk.length)
    (hcr_ar : (wstk[n1]'hp1_ws).toNat < ar.length)
    (hG : wp Γ Q X (eG (wstk[n1]'hp1_ws) (p1 + 1#64, ()) (steps + 1#64, ())
      (ar[(wstk[n1]'hp1_ws).toNat]'hcr_ar)) m)
    (hK : (ar[(wstk[n1]'hp1_ws).toNat]'hcr_ar &&& 0x00080000#32) = 0#32 →
      wp Γ Q X (eK (wstk[n1]'hp1_ws) (p1 + 1#64, ()) (steps + 1#64, ())
        (ar[(wstk[n1]'hp1_ws).toNat]'hcr_ar)) m) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var p1, .var end_s, ())) fun b0 =>
       .jnz (.var b0.1) eB
         (.let_ (Op.mk (.mul i64) (.var p1, .imm 4#64, ())) fun o =>
          .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o.1, ())) fun a =>
          .load i32 (.var a.1) fun cr =>
          .let_ (Op.mk (.add i64) (.var p1, .imm 1#64, ())) fun p2 =>
          .let_ (Op.mk (.add i64) (.var steps, .imm 1#64, ())) fun st1 =>
          .let_ (Op.mk (.zext 32 64) (.var cr, ())) fun cr64 =>
          .let_ (Op.mk (.mul i64) (.var cr64.1, .imm 4#64, ())) fun oc =>
          .let_ (Op.mk (.add i64) (.var h.arena, .var oc.1, ())) fun ac =>
          .load i32 (.var ac.1) fun chdr =>
          .let_ (Op.mk (.and i32) (.var chdr, .imm 0x00080000#32, ())) fun fg =>
          .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var fg.1, .imm 0#32, ())) fun bg =>
          .jnz (.var bg.1) (eG cr p2 st1 chdr) (eK cr p2 st1 chdr))) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun hge => absurd hlt (Nat.not_lt.mpr
      (hn1 ▸ (by rw [BitVec.ule] at hge; exact of_decide_eq_true hge)))) fun _ =>
    sl_ld_wstk hm hn1 hp1_ws <| sl_add1 <| sl_add1 <| sl_zext <|
    sl_ld_ar hm (bv32_setWidth64_toNat (wstk[n1]'hp1_ws)) hcr_ar <|
    head_wp_and (va := ar[(wstk[n1]'hp1_ws).toNat]'hcr_ar) (vb := 0x00080000#32) rfl rfl <|
    head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun _ => hG) fun h => hK (by simpa using h)

private theorem sl_push2_wp {q : BitVec 64} {w0 cr : Val i32}
    {k : Tup Val [i64] → Expr Val Cont [i32]}
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hq1 : (q + 1#64).toNat = q.toNat + 1) (hq1_ws : q.toNat + 1 < wstk.length)
    (hk : ∀ m', SlMem hp h ag wu asz ni nr vals lm fl ar wvec
      ((wstk.set q.toNat w0).set (q.toNat + 1) cr) occ R m' → wp Γ Q X (k (q + 2#64, ())) m') :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (.var q, .imm 4#64, ())) fun o0 =>
       .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o0.1, ())) fun a0 =>
       .store (.var w0) (.var a0.1)
         (.let_ (Op.mk (.add i64) (.var q, .imm 1#64, ())) fun qp1 =>
          .let_ (Op.mk (.mul i64) (.var qp1.1, .imm 4#64, ())) fun o1 =>
          .let_ (Op.mk (.add i64) (.var h.watch_stk, .var o1.1, ())) fun a1 =>
          .store (.var cr) (.var a1.1)
            (.let_ (Op.mk (.add i64) (.var q, .imm 2#64, ())) fun q2 => k q2))) m :=
  sl_st_wstk hm rfl (Nat.lt_trans (Nat.lt_succ_self _) hq1_ws) fun m1 hm1 => sl_add1 <|
    sl_st_wstk hm1 hq1 (by rw [List.length_set]; exact hq1_ws) fun m2 hm2 =>
    head_wp_add (va := q) (vb := 2#64) rfl rfl (hk m2 hm2)

private theorem sl_ld_ar_c3j {cr j : BitVec 32} {k : Val i32 → Expr Val Cont [i32]}
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hn : (cr.setWidth 64 + 3#64 + j.setWidth 64).toNat = cr.toNat + 3 + j.toNat)
    (hi : cr.toNat + 3 + j.toNat < ar.length)
    (hk : wp Γ Q X (k (ar[cr.toNat + 3 + j.toNat]'hi)) m) :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var cr, ())) fun c64 =>
       .let_ (Op.mk (.add i64) (.var c64.1, .imm 3#64, ())) fun c3 =>
       .let_ (Op.mk (.zext 32 64) (.var j, ())) fun j64 =>
       .let_ (Op.mk (.add i64) (.var c3.1, .var j64.1, ())) fun idx =>
       .let_ (Op.mk (.mul i64) (.var idx.1, .imm 4#64, ())) fun o =>
       .let_ (Op.mk (.add i64) (.var h.arena, .var o.1, ())) fun a => .load i32 (.var a.1) k) m :=
  sl_zext <| head_wp_add (va := cr.setWidth 64) (vb := 3#64) rfl rfl <| sl_zext <|
    head_wp_add (va := cr.setWidth 64 + 3#64) (vb := j.setWidth 64) rfl rfl <| sl_ld_ar hm hn hi hk

private theorem sl_retire_st_wp {cr chdr dsz : BitVec 32} {k : Expr Val Cont [i32]}
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m) (hcr : cr.toNat < ar.length)
    (hk : ∀ m', SlMem hp h (ag + 3#64 + dsz.setWidth 64) wu asz ni nr vals lm fl
      (ar.set cr.toNat (chdr ||| 0x00080000#32)) wvec wstk occ R m' → wp Γ Q X k m') :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var cr, ())) fun c64 =>
       .let_ (Op.mk (.mul i64) (.var c64.1, .imm 4#64, ())) fun o =>
       .let_ (Op.mk (.add i64) (.var h.arena, .var o.1, ())) fun a =>
       .let_ (Op.mk (.or i32) (.var chdr, .imm 0x00080000#32, ())) fun g =>
       .store (.var g.1) (.var a.1)
         (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 472), ())) fun p0 =>
          .load i64 (.var p0.1) fun ag0 =>
          .let_ (Op.mk (.add i64) (.var ag0, .imm 3#64, ())) fun ag3 =>
          .let_ (Op.mk (.zext 32 64) (.var dsz, ())) fun d64 =>
          .let_ (Op.mk (.add i64) (.var ag3.1, .var d64.1, ())) fun ag1 =>
          .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 472), ())) fun p1 =>
          .store (.var ag1.1) (.var p1.1) k)) m :=
  let hs := slHdr (slH h ni nr) ag wu asz
  sl_zext <| sl_st_ar_or hm (bv32_setWidth64_toNat cr) hcr fun m1 hm1 =>
    sl_ld_hdr (val := ag) (by decide) hs.slice_arena_garbage hm1 <|
    head_wp_add (va := ag) (vb := 3#64) rfl rfl <| sl_zext <|
    head_wp_add (va := ag + 3#64) (vb := dsz.setWidth 64) rfl rfl <|
    sl_st_hdr (by decide) hs.slice_arena_garbage
      (by rw [hs.set_arena_garbage_toBytes, slHdr_set_ag]) hm1 hk

private theorem sl_bin_check_wp {steps p1 q1 : BitVec 64} {w0 scan_lit res : BitVec 32}
    {check_bins : Bool} {Jbrk : Cont [i64, i64, i64, i32]} {Js : Cont [i32]}
    {F_cur : List (List Nat)} {ar0 : List (BitVec 32)} {cref : BitVec 32}
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hcv_lm : 2 * h.cur_vars.toNat ≤ lm.length)
    (hcb_mem : check_bins = true → scan_lit.toNat ∈ arenaClauseLits ar0 cref.toNat)
    (hlm_iff : ∀ y < 2 * h.cur_vars.toNat,
      lm[y]?.getD 0#8 ≠ 0#8 → y ∈ arenaClauseLits ar0 cref.toNat)
    (hent_C : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar0 cref.toNat)))
    (hot_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hent_bin : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [scan_lit.toNat, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hres_p : ScanResOk F_cur lm ar0 cref res)
    (hBrk : ∀ r, ScanResOk F_cur lm ar0 cref r → Jbrk (steps, p1, q1, r, ()) m)
    (hJs : ScanResOk F_cur lm ar0 cref res → Js (res, ()) m) :
    wp Γ Q X
      (.jnz (.var check_bins)
        (.let_ (Op.mk (.and i32) (.var w0, .imm 0x7FFFFFFF#32, ())) fun ot =>
         .let_ (Op.mk (.zext 32 64) (.var ot.1, ())) fun ot64 =>
         .let_ (Op.mk (.add i64) (.var h.lit_mark, .var ot64.1, ())) fun lma =>
         .load i8 (.var lma.1) fun lmv =>
         .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z8 =>
         .let_ (Op.mk (.zext 8 32) (.var lmv, ())) fun lm32 =>
         .let_ (Op.mk (.zext 8 32) (.var z8.1, ())) fun z32 =>
         .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var lm32.1, .var z32.1, ())) fun bne =>
         .jnz (.var bne.1)
           (.jump Jbrk (.var steps, .var p1, .var q1, .imm 0xFFFFFFFE#32, ()))
           (.let_ (Op.mk (.xor i32) (.var ot.1, .imm 1#32, ())) fun otx =>
            .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var otx.1, .var scan_lit, ())) fun bn =>
            .jnz (.var bn.1)
              (.let_ (Op.mk (.xor i32) (.var ot.1, .imm 1#32, ())) fun otx2 =>
               .let_ (Op.mk (.zext 32 64) (.var otx2.1, ())) fun otx64 =>
               .let_ (Op.mk (.add i64) (.var h.lit_mark, .var otx64.1, ())) fun lna =>
               .load i8 (.var lna.1) fun lnv =>
               .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun nz8 =>
               .let_ (Op.mk (.zext 8 32) (.var lnv, ())) fun ln32 =>
               .let_ (Op.mk (.zext 8 32) (.var nz8.1, ())) fun nz32 =>
               .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var ln32.1, .var nz32.1, ())) fun bnz =>
               .jnz (.var bnz.1)
                 (.let_ (Op.mk (.xor i32) (.var ot.1, .imm 1#32, ())) fun otx3 =>
                  .jump Jbrk (.var steps, .var p1, .var q1, .var otx3.1, ()))
                 (.jump Js (.var res, ())))
              (.jump Js (.var res, ()))))
        (.jump Js (.var res, ()))) m := by
  let ot := w0 &&& 0x7FFFFFFF#32
  have hot_lm : ot.toNat < lm.length := Nat.lt_of_lt_of_le hot_lt hcv_lm
  have hotn_lt : (ot ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := sl_xor1_lt hot_lt
  have hotn_lm : (ot ^^^ 1#32).toNat < lm.length := Nat.lt_of_lt_of_le hotn_lt hcv_lm
  refine head_wp_jnz rfl ?_ fun _ => head_wp_jump rfl rfl (hJs hres_p)
  intro hcb_t
  refine head_wp_and (va := w0) (vb := 0x7FFFFFFF#32) rfl rfl <| sl_zext <|
    sl_ld_lm hm (bv32_setWidth64_toNat ot) hot_lm <| sl_jnz_u8_ne0
      (fun _ => head_wp_jump rfl rfl (hBrk 0xFFFFFFFE#32 (Or.inr (Or.inl rfl))))
      fun _ => head_wp_xor (va := ot) (vb := 1#32) rfl rfl <| head_wp_cmp_ne rfl rfl <|
        head_wp_jnz rfl
          (fun hne_b =>
            have hne_sl : (ot ^^^ 1#32).toNat ≠ scan_lit.toNat :=
              fun heq => bne_iff_ne.mp hne_b (BitVec.eq_of_toNat_eq heq)
            head_wp_xor (va := ot) (vb := 1#32) rfl rfl <| sl_zext <|
              sl_ld_lm hm (bv32_setWidth64_toNat (ot ^^^ 1#32)) hotn_lm <| sl_jnz_u8_ne0
                (fun hnz => head_wp_xor (va := ot) (vb := 1#32) rfl rfl <|
                  head_wp_jump rfl rfl <| hBrk (ot ^^^ 1#32)
                    (Or.inr (Or.inr ⟨hlm_iff _ hotn_lt (sl_lm_nz_getD hotn_lm hnz),
                      sl_lm_nz_getD hotn_lm hnz,
                      fwd_scan_bin_strengthen hent_C hent_bin (hcb_mem hcb_t) hne_sl⟩)))
                fun _ => head_wp_jump rfl rfl (hJs hres_p))
          fun _ => head_wp_jump rfl rfl (hJs hres_p)

private theorem sl_j_unmarked_wp {subs_d : Bool} {cand_j j dl : BitVec 32}
    {F_cur : List (List Nat)} {ar0 : List (BitVec 32)} {cref : BitVec 32}
    {J75 : Cont [.bool, i32, .bool]} {Bj : Cont [.bool, i32, .bool, i32]}
    {eRet : Expr Val Cont [i32]}
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hcv_lt : h.cur_vars.toNat < 2 * 2 ^ 28) (hcv_lm : 2 * h.cur_vars.toNat ≤ lm.length)
    (hcv_vals : 2 * h.cur_vars.toNat ≤ vals.length)
    (hvs : Level0ValsSound F_cur h.cur_vars.toNat vals)
    (hlm_iff : ∀ y < 2 * h.cur_vars.toNat,
      lm[y]?.getD 0#8 ≠ 0#8 → y ∈ arenaClauseLits ar0 cref.toNat)
    (hdl_lt : dl.toNat < 2 * h.cur_vars.toNat)
    (hRet : wp Γ Q X eRet m)
    (hAb1 : subs_d = true → Bj (false, cand_j, false, j, ()) m)
    (hAb2 : Bj (subs_d, 0xFFFFFFFF#32, false, j, ()) m)
    (hCand : subs_d = true → dl ^^^ 1#32 ≠ 0xFFFFFFFF#32 →
      (dl ^^^ 1#32).toNat ∈ arenaClauseLits ar0 cref.toNat →
      lm[(dl ^^^ 1#32).toNat]?.getD 0#8 ≠ 0#8 → J75 (false, dl ^^^ 1#32, false, ()) m)
    (hFalse : vals[dl.toNat]?.getD 0#8 = 0xFF#8 → J75 (subs_d, cand_j, false, ()) m) :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var dl, ())) fun dl64 =>
       .let_ (Op.mk (.add i64) (.var h.values, .var dl64.1, ())) fun va =>
       .load i8 (.var va.1) fun dv =>
       .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun vz8 =>
       .let_ (Op.mk (.sext 8 32) (.var dv, ())) fun dv32 =>
       .let_ (Op.mk (.sext 8 32) (.var vz8.1, ())) fun vz32 =>
       .let_ (Op.mk (.cmp .sgt i32 .bool rfl) (.var dv32.1, .var vz32.1, ())) fun bgt =>
       .jnz (.var bgt.1) eRet
         (.group (sig := [[.bool, i32]]) (fun _ =>
            Blocks.cons (fun st2 => .jump J75 (.var st2.1, .var st2.2.1, .imm false, ()))
              Blocks.nil) fun Jdv =>
          .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun vz8b =>
          .let_ (Op.mk (.sext 8 32) (.var dv, ())) fun dv32b =>
          .let_ (Op.mk (.sext 8 32) (.var vz8b.1, ())) fun vz32b =>
          .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var dv32b.1, .var vz32b.1, ())) fun bzeq =>
          .jnz (.var bzeq.1)
            (.jnz (.var subs_d)
              (.let_ (Op.mk (.xor i32) (.var dl, .imm 1#32, ())) fun dln =>
               .let_ (Op.mk (.zext 32 64) (.var dln.1, ())) fun dln64 =>
               .let_ (Op.mk (.add i64) (.var h.lit_mark, .var dln64.1, ())) fun lna =>
               .load i8 (.var lna.1) fun lnv =>
               .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun nz8 =>
               .let_ (Op.mk (.zext 8 32) (.var lnv, ())) fun ln32 =>
               .let_ (Op.mk (.zext 8 32) (.var nz8.1, ())) fun nz32 =>
               .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var ln32.1, .var nz32.1, ())) fun bln =>
               .jnz (.var bln.1)
                 (.jump Bj (.imm false, .var cand_j, .imm false, .var j, ()))
                 (.let_ (Op.mk (.xor i32) (.var dl, .imm 1#32, ())) fun dln2 =>
                  .jump Jdv.1 (.imm false, .var dln2.1, ())))
              (.jump Bj (.var subs_d, .imm 0xFFFFFFFF#32, .imm false, .var j, ())))
            (.jump Jdv.1 (.var subs_d, .var cand_j, ())))) m := by
  have hdl_vals : dl.toNat < vals.length := Nat.lt_of_lt_of_le hdl_lt hcv_vals
  have hdln_lt : (dl ^^^ 1#32).toNat < 2 * h.cur_vars.toNat := sl_xor1_lt hdl_lt
  have hdln_lm : (dl ^^^ 1#32).toNat < lm.length := Nat.lt_of_lt_of_le hdln_lt hcv_lm
  refine sl_zext <| sl_ld_vals hm (bv32_setWidth64_toNat dl) hdl_vals <|
    sl_jnz_i8_sgt0 (fun _ => hRet) fun hnp_f =>
      wp_join_state (ts := [.bool, i32]) (α := Bool × BitVec 32) (fun s => (s.1, s.2, ()))
        (fun s m1 => m = m1 ∧ J75 (s.1, s.2, false, ()) m)
        (fun _ ⟨s2, c2⟩ _ ⟨hm_eq, hj⟩ => by
          cases hm_eq; rw [Blocks.get_here]; exact head_wp_jump rfl rfl hj)
        fun Jdv hJdv => sl_jnz_i8_eq0
          (fun _ => head_wp_jnz rfl
            (fun hst => head_wp_xor (va := dl) (vb := 1#32) rfl rfl <| sl_zext <|
              sl_ld_lm hm (bv32_setWidth64_toNat (dl ^^^ 1#32)) hdln_lm <| sl_jnz_u8_eq0
                (fun _ => head_wp_jump rfl rfl (hAb1 hst))
                fun hnz_dln => head_wp_xor (va := dl) (vb := 1#32) rfl rfl <|
                  head_wp_jump rfl rfl <| hJdv (false, dl ^^^ 1#32) m
                    ⟨rfl, hCand hst (fwd_bv32_ne_sent_of_lt (Nat.lt_trans hdln_lt
                        (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hcv_lt (by decide : 0 < 2))
                          (by decide))))
                      (hlm_iff _ hdln_lt (sl_lm_nz_getD hdln_lm hnz_dln))
                      (sl_lm_nz_getD hdln_lm hnz_dln)⟩)
            fun _ => head_wp_jump rfl rfl hAb2)
          fun hnz_v => head_wp_jump rfl rfl <| hJdv (subs_d, cand_j) m
            ⟨rfl, hFalse (sl_vals_ff hvs hdl_lt hdl_vals (by rw [hnp_f]; decide) hnz_v)⟩

private theorem sl_occ_filter_dsz_wp {cr cref chdr : BitVec 32} {Jpush : Cont []}
    {eK : Val i32 → Expr Val Cont [i32]}
    (hm : SlMem hp h ag wu asz ni nr vals lm fl ar wvec wstk occ R m)
    (hn : (cr.setWidth 64 + 2#64).toNat = cr.toNat + 2) (hi : cr.toNat + 2 < ar.length)
    (hJ : Jpush () m) (hK : cr ≠ cref → wp Γ Q X (eK (ar[cr.toNat + 2]'hi)) m) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var cr, .var cref, ())) fun b0 =>
       .jnz (.var b0.1) (.jump Jpush ())
         (.let_ (Op.mk (.and i32) (.var chdr, .imm 0x00400000#32, ())) fun fr =>
          .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var fr.1, .imm 0#32, ())) fun b1 =>
          .jnz (.var b1.1) (.jump Jpush ())
            (.let_ (Op.mk (.zext 32 64) (.var cr, ())) fun c64 =>
             .let_ (Op.mk (.add i64) (.var c64.1, .imm 2#64, ())) fun c2 =>
             .let_ (Op.mk (.mul i64) (.var c2.1, .imm 4#64, ())) fun o =>
             .let_ (Op.mk (.add i64) (.var h.arena, .var o.1, ())) fun a =>
             .load i32 (.var a.1) eK))) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl hJ) fun hne =>
    head_wp_and (va := chdr) (vb := 0x00400000#32) rfl rfl <| head_wp_cmp_ne rfl rfl <|
      head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl hJ) fun _ =>
        sl_zext <| head_wp_add (va := cr.setWidth 64) (vb := 2#64) rfl rfl <|
          sl_ld_ar hm hn hi (hK (beq_eq_false_iff_ne.mp hne))

private theorem sl_ant_ret_wp {steps_b : BitVec 64} {res_b : BitVec 32}
    (hm : SlMem hp h ag wu h.ant_sz ni nr vals lm fl ar wvec wstk occ R m)
    (hk : ∀ m', SlMem hp h ag wu (h.ant_sz + steps_b) ni nr vals lm fl ar wvec wstk occ R m' →
      Q (res_b, ()) m') :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 1136), ())) fun p0 =>
       .load i64 (.var p0.1) fun a0 =>
       .let_ (Op.mk (.add i64) (.var a0, .var steps_b, ())) fun a1 =>
       .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 1136), ())) fun p1 =>
       .store (.var a1.1) (.var p1.1) (.ret (.var res_b, ()))) m :=
  let hs := slHdr (slH h ni nr) ag wu h.ant_sz
  sl_ld_hdr (val := h.ant_sz) (by decide) hs.slice_ant_sz hm <|
    head_wp_add (va := h.ant_sz) (vb := steps_b) rfl rfl <|
    sl_st_hdr (by decide) hs.slice_ant_sz
      (by rw [hs.set_ant_sz_toBytes, slHdr_set_asz']) hm fun m' hm' => head_wp_ret rfl (hk m' hm')

end HeadKit

/-! ## 3. Inner Loop State Postcondition & Main WP Proof -/

private def SlJPost (hp : BitVec 64) (h : FullHdr) (F_cur : List (List Nat))
    (vals lm : List (BitVec 8)) (ar0 wvec0 wstk0 occ0 wstk_p ar : List (BitVec 32))
    (cref scan_lit cr dsz : BitVec 32) (off_s end_s p q : Nat) (R : Mem 64 → Prop) (mp : Mem 64)
    (cand_b : BitVec 32) (sat_b : Bool) (j_b : BitVec 32) (ms : Mem 64) : Prop :=
  (sat_b = true → ∃ ag' ni' nr' fl' ar',
    ScanLoopInv (slH h ni' nr') F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit off_s end_s
      (p + 2) q ag' fl' ar' wstk_p ∧
    SlMem hp h ag' h.wusable h.ant_sz ni' nr' vals lm fl' ar' wvec0 wstk_p occ0 R ms) ∧
  (sat_b = false → ms = mp ∧
    (cand_b ≠ 0xFFFFFFFF#32 → j_b = dsz ∧
      cand_b.toNat ∈ arenaClauseLits ar0 cref.toNat ∧ lm[cand_b.toNat]?.getD 0#8 ≠ 0#8 ∧
      cand_b.toNat ^^^ 1 ∈ arenaClauseLits ar cr.toNat ∧
      ∀ t < dsz.toNat, let dl := (ar[cr.toNat + 3 + t]?.getD 0#32).toNat
        dl ∈ arenaClauseLits ar0 cref.toNat ∨ vals[dl]?.getD 0#8 = 0xFF#8 ∨
        dl = cand_b.toNat ^^^ 1))

private def SlOuterState (hp : BitVec 64) (h : FullHdr) (F_cur : List (List Nat))
    (vals lm : List (BitVec 8)) (ar0 wvec0 wstk0 occ0 : List (BitVec 32))
    (cref scan_lit : BitVec 32) (off_s end_s : Nat) (R : Mem 64 → Prop)
    (p q : BitVec 64) (res : BitVec 32) (mp : Mem 64) : Prop :=
  ∃ ag_p ni_p nr_p fl_p ar_p wstk_p,
    ScanLoopInv (slH h ni_p nr_p) F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
      off_s end_s p.toNat q.toNat ag_p fl_p ar_p wstk_p ∧
    ScanResOk F_cur lm ar0 cref res ∧
    SlMem hp h ag_p h.wusable h.ant_sz ni_p nr_p vals lm fl_p ar_p wvec0 wstk_p occ0 R mp

private theorem sl_retire_call_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {vals lm : List (BitVec 8)}
    {ar0 wvec0 wstk0 occ0 fl_p ar_p wstk_p : List (BitVec 32)}
    {subs_d : Bool} {cand_j j cref scan_lit cr dsz : BitVec 32}
    {off_s end_s p q : Nat} {ag_p ni_p nr_p : BitVec 64} {R : Mem 64 → Prop} {mp : Mem 64}
    {Bj : Cont [.bool, i32, .bool, i32]}
    (href0 : cref.toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat)
    (hinv_skip : ScanLoopInv (slH h ni_p nr_p) F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
      off_s end_s (p + 2) q ag_p fl_p ar_p wstk_p)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs ar_p h.arena_len.toNat)
    (hne_cref : cr.toNat ≠ cref.toNat) (hcr_ar : cr.toNat < ar_p.length)
    (hcr2_ar : cr.toNat + 2 < ar_p.length)
    (hcr_bd : cr.toNat + 3 + arenaClauseSize ar_p cr.toNat ≤ h.arena_len.toNat)
    (hmp : SlMem hp h ag_p h.wusable h.ant_sz ni_p nr_p vals lm fl_p ar_p wvec0 wstk_p occ0 R mp)
    (hBj : ∀ r m',
      SlJPost hp h F_cur vals lm ar0 wvec0 wstk0 occ0 wstk_p ar_p cref scan_lit cr dsz
        off_s end_s p q R mp r.2.1 r.2.2.1 r.2.2.2.1 m' → Bj r m') :
    wp Γ Q X
      (.call (as := [i64, i32]) (bs := []) "kissat_forward_mark_removed_clause"
        (.var hp, .var cr, ()) fun _ =>
       .call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
         (.var hp, .var (ar_p[cr.toNat]'hcr_ar), ()) fun _ =>
       .let_ (Op.mk (.zext 32 64) (.var cr, ())) fun c64 =>
       .let_ (Op.mk (.mul i64) (.var c64.1, .imm 4#64, ())) fun o =>
       .let_ (Op.mk (.add i64) (.var h.arena, .var o.1, ())) fun a =>
       .let_ (Op.mk (.or i32) (.var (ar_p[cr.toNat]'hcr_ar), .imm 0x00080000#32, ())) fun g =>
       .store (.var g.1) (.var a.1)
         (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 472), ())) fun p0 =>
          .load i64 (.var p0.1) fun ag0 =>
          .let_ (Op.mk (.add i64) (.var ag0, .imm 3#64, ())) fun ag3 =>
          .let_ (Op.mk (.zext 32 64) (.var dsz, ())) fun d64 =>
          .let_ (Op.mk (.add i64) (.var ag3.1, .var d64.1, ())) fun ag1 =>
          .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 472), ())) fun p1 =>
          .store (.var ag1.1) (.var p1.1)
            (.jump Bj (.var subs_d, .var cand_j, .imm true, .var j, ())))) mp := by
  have hok_p := sl_ok_to_base hinv_skip.1
  let h_s := slHdr (slH h ni_p nr_p) ag_p h.wusable h.ant_sz
  let chdr := ar_p[cr.toNat]'hcr_ar
  refine head_wp_call rfl <| hMarkRem (hp, cr, ()) mp _ X
    ⟨h_s, ar_p, vals, fl_p, _, hok_p.max_vars_lt, hok_p.arena_cap_lt, hok_p.cur_vars_le,
      hok_p.arena_len_le, hok_p.ar_len, hok_p.vals_len, hok_p.fl_len, hcr2_ar, fun _ => hcr_bd,
      slMem_to_mark hmp, fun fl' m1 hfl'_l _ hm1 => ?_⟩
  have hfl' : fl'.length = h.max_vars.toNat := hfl'_l.trans hok_p.fl_len
  have hm1' : SlMem hp h ag_p h.wusable h.ant_sz ni_p nr_p vals lm fl' ar_p
      wvec0 wstk_p occ0 R m1 := slMem_of_mark hm1
  refine head_wp_call rfl <| hDec (hp, chdr, ()) m1 _ X ⟨h_s, _, hm1', fun m2 hm2 => ?_⟩
  let hc := decClauseCountHdr h_s chdr
  let ag_g := ag_p + 3#64 + dsz.setWidth 64
  let ar_g := ar_p.set cr.toNat (chdr ||| 0x00080000#32)
  have hhc_eq : hc = slHdr (slH h hc.num_irred hc.num_redundant) ag_p h.wusable h.ant_sz :=
    slHdr_dec h ag_p h.wusable h.ant_sz ni_p nr_p chdr
  have hm2' : SlMem hp h ag_p h.wusable h.ant_sz hc.num_irred hc.num_redundant
      vals lm fl' ar_p wvec0 wstk_p occ0 R m2 := by
    unfold SlMem; rw [← hhc_eq]; exact hm2
  refine sl_retire_st_wp hm2' hcr_ar fun m4 hm4 =>
    head_wp_jump rfl rfl <| hBj (subs_d, cand_j, true, j, ()) m4
      ⟨fun _ => ⟨ag_g, hc.num_irred, hc.num_redundant, fl', ar_g, ?_, hm4⟩,
        fun hf => Bool.noConfusion hf⟩
  have har_g_eq : ar_g = ar_p.set cr.toNat (arenaHdr ar_p cr.toNat ||| 0x00080000#32) := by
    dsimp only [ar_g, chdr]; unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_ar, Option.getD_some]
  have h1 := sl_mark_garb (h := slH h ni_p nr_p) (ag' := ag_g) hinv_skip href0 hcr_mem hne_cref
  rw [← har_g_eq] at h1
  have h2 := sl_with_flags h1 hfl'
  exact ⟨sl_ok_slH (sl_ok_of_hdr h2.1), h2.2⟩

private theorem sl_compact_to_mem {hp : BitVec 64} {h : FullHdr} {ag wu ni nr : BitVec 64}
    {vals lm : List (BitVec 8)} {fl ar wvec wstk occ : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((slHdr (slH h ni nr) ag wu (slH h ni nr).ant_sz).At hp) ⋆
      array (t := i8) (slH h ni nr).values vals ⋆ array (t := i8) (slH h ni nr).lit_mark lm ⋆
      array (t := i32) (slH h ni nr).flags fl ⋆ array (t := i32) (slH h ni nr).arena ar ⋆
      array (t := i32) (slH h ni nr).watch_vec wvec ⋆
      array (t := i32) (slH h ni nr).watch_stk wstk ⋆
      array (t := i32) (slH h ni nr).work_stk2 occ ⋆
      fwdEmpFrame hp (slHdr (slH h ni nr) ag wu (slH h ni nr).ant_sz) ⋆ R) m) :
    SlMem hp h ag wu h.ant_sz ni nr vals lm fl ar wvec wstk occ R m := by
  simpa only [SlMem, slH, fwdEmpFrame, sep_emp, sep_assoc] using hm

private theorem sl_mem_to_compact {hp : BitVec 64} {h : FullHdr} {ag ni nr : BitVec 64}
    {vals lm : List (BitVec 8)} {fl ar wvec wstk occ : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : SlMem hp h ag h.wusable h.ant_sz ni nr vals lm fl ar wvec wstk occ R m) :
    (Eq ((slHdr (slH h ni nr) ag (slH h ni nr).wusable (slH h ni nr).ant_sz).At hp) ⋆
      array (t := i8) (slH h ni nr).values vals ⋆ array (t := i8) (slH h ni nr).lit_mark lm ⋆
      array (t := i32) (slH h ni nr).flags fl ⋆ array (t := i32) (slH h ni nr).arena ar ⋆
      array (t := i32) (slH h ni nr).watch_vec wvec ⋆
      array (t := i32) (slH h ni nr).watch_stk wstk ⋆
      array (t := i32) (slH h ni nr).work_stk2 occ ⋆
      fwdEmpFrame hp
        (slHdr (slH h ni nr) ag (slH h ni nr).wusable (slH h ni nr).ant_sz) ⋆ R) m := by
  simpa only [SlMem, slH, fwdEmpFrame, sep_emp, sep_assoc] using hm

private theorem sl_inner_j_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    {hp : BitVec 64} {h : FullHdr} {F_cur : List (List Nat)} {vals lm : List (BitVec 8)}
    {ar0 wvec0 wstk0 occ0 fl_p ar_p wstk_p : List (BitVec 32)}
    {cref scan_lit cr dsz : BitVec 32} {off_s end_s p q : Nat} {ag_p ni_p nr_p : BitVec 64}
    {R : Mem 64 → Prop} {mp : Mem 64} {Bj : Cont [.bool, i32, .bool, i32]}
    (hvs : Level0ValsSound F_cur h.cur_vars.toNat vals)
    (href0 : cref.toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat)
    (hlm_iff : ∀ y < 2 * h.cur_vars.toNat,
      lm[y]?.getD 0#8 ≠ 0#8 → y ∈ arenaClauseLits ar0 cref.toNat)
    (hinv_skip : ScanLoopInv (slH h ni_p nr_p) F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
      off_s end_s (p + 2) q ag_p fl_p ar_p wstk_p)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs ar_p h.arena_len.toNat)
    (hng_cr : arenaClauseGarb ar_p cr.toNat = false) (hne_cref : cr.toNat ≠ cref.toNat)
    (hcr_ar : cr.toNat < ar_p.length) (hcr2_ar : cr.toNat + 2 < ar_p.length)
    (hdsz_eq : dsz.toNat = arenaClauseSize ar_p cr.toNat)
    (hcr_bd : cr.toNat + 3 + arenaClauseSize ar_p cr.toNat ≤ h.arena_len.toNat)
    (hcr_bd_ar : cr.toNat + 3 + arenaClauseSize ar_p cr.toNat ≤ ar_p.length)
    (hmp : SlMem hp h ag_p h.wusable h.ant_sz ni_p nr_p vals lm fl_p ar_p wvec0 wstk_p occ0 R mp)
    (hBj : ∀ r m',
      SlJPost hp h F_cur vals lm ar0 wvec0 wstk0 occ0 wstk_p ar_p cref scan_lit cr dsz
        off_s end_s p q R mp r.2.1 r.2.2.1 r.2.2.2.1 m' → Bj r m') :
    wp Γ Q X
      (.group (sig := [[.bool, i32, i32]]) (fun Lj =>
        Blocks.cons (fun st =>
          .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var st.2.2.1, .var dsz, ())) fun bj =>
          .jnz (.var bj.1)
            (.let_ (Op.mk (.zext 32 64) (.var cr, ())) fun c64 =>
             .let_ (Op.mk (.add i64) (.var c64.1, .imm 3#64, ())) fun c3 =>
             .let_ (Op.mk (.zext 32 64) (.var st.2.2.1, ())) fun j64 =>
             .let_ (Op.mk (.add i64) (.var c3.1, .var j64.1, ())) fun idx =>
             .let_ (Op.mk (.mul i64) (.var idx.1, .imm 4#64, ())) fun off =>
             .let_ (Op.mk (.add i64) (.var h.arena, .var off.1, ())) fun addr =>
             .load i32 (.var addr.1) fun dl =>
             .group (sig := [[.bool, i32, .bool]]) (fun _ =>
               Blocks.cons (fun st1 =>
                 .let_ (Op.mk (.add i32) (.var st.2.2.1, .imm 1#32, ())) fun jn =>
                 .jump Lj.1 (.var st1.1, .var st1.2.1, .var jn.1, ())) Blocks.nil) fun J75 =>
               .let_ (Op.mk (.zext 32 64) (.var dl, ())) fun dl64 =>
               .let_ (Op.mk (.add i64) (.var h.lit_mark, .var dl64.1, ())) fun lma =>
               .load i8 (.var lma.1) fun lmv =>
               .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z8 =>
               .let_ (Op.mk (.zext 8 32) (.var lmv, ())) fun lm32 =>
               .let_ (Op.mk (.zext 8 32) (.var z8.1, ())) fun z32 =>
               .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var lm32.1, .var z32.1, ())) fun blm =>
               .jnz (.var blm.1)
                 (.let_ (Op.mk (.zext 32 64) (.var dl, ())) fun dl64b =>
                  .let_ (Op.mk (.add i64) (.var h.values, .var dl64b.1, ())) fun va =>
                  .load i8 (.var va.1) fun dv =>
                  .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun vz8 =>
                  .let_ (Op.mk (.sext 8 32) (.var dv, ())) fun dv32 =>
                  .let_ (Op.mk (.sext 8 32) (.var vz8.1, ())) fun vz32 =>
                  .let_ (Op.mk (.cmp .sgt i32 .bool rfl) (.var dv32.1, .var vz32.1, ())) fun bgt =>
                  .jnz (.var bgt.1)
                    (.call (as := [i64, i32]) (bs := []) "kissat_forward_mark_removed_clause"
                      (.var hp, .var cr, ()) fun _ =>
                     .call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
                       (.var hp, .var (ar_p[cr.toNat]'hcr_ar), ()) fun _ =>
                     .let_ (Op.mk (.zext 32 64) (.var cr, ())) fun cr64g =>
                     .let_ (Op.mk (.mul i64) (.var cr64g.1, .imm 4#64, ())) fun ocg =>
                     .let_ (Op.mk (.add i64) (.var h.arena, .var ocg.1, ())) fun acg =>
                     .let_ (Op.mk (.or i32) (.var (ar_p[cr.toNat]'hcr_ar), .imm 0x00080000#32, ()))
                       fun ghdr =>
                     .store (.var ghdr.1) (.var acg.1)
                       (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 472), ()))
                         fun pag1 =>
                        .load i64 (.var pag1.1) fun ag0 =>
                        .let_ (Op.mk (.add i64) (.var ag0, .imm 3#64, ())) fun ag3 =>
                        .let_ (Op.mk (.zext 32 64) (.var dsz, ())) fun dsz64 =>
                        .let_ (Op.mk (.add i64) (.var ag3.1, .var dsz64.1, ())) fun ag1 =>
                        .let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 472), ()))
                          fun pag2 =>
                        .store (.var ag1.1) (.var pag2.1)
                          (.jump Bj (.var st.1, .var st.2.1, .imm true, .var st.2.2.1, ()))))
                    (.group (sig := [[.bool, i32]]) (fun _ =>
                       Blocks.cons (fun st2 =>
                         .jump J75.1 (.var st2.1, .var st2.2.1, .imm false, ())) Blocks.nil)
                       fun Jdv =>
                     .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun vz8b =>
                     .let_ (Op.mk (.sext 8 32) (.var dv, ())) fun dv32b =>
                     .let_ (Op.mk (.sext 8 32) (.var vz8b.1, ())) fun vz32b =>
                     .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var dv32b.1, .var vz32b.1, ()))
                       fun bzeq =>
                     .jnz (.var bzeq.1)
                       (.jnz (.var st.1)
                         (.let_ (Op.mk (.xor i32) (.var dl, .imm 1#32, ())) fun dln =>
                          .let_ (Op.mk (.zext 32 64) (.var dln.1, ())) fun dln64 =>
                          .let_ (Op.mk (.add i64) (.var h.lit_mark, .var dln64.1, ())) fun lna =>
                          .load i8 (.var lna.1) fun lnv =>
                          .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun nz8 =>
                          .let_ (Op.mk (.zext 8 32) (.var lnv, ())) fun ln32 =>
                          .let_ (Op.mk (.zext 8 32) (.var nz8.1, ())) fun nz32 =>
                          .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var ln32.1, .var nz32.1, ()))
                            fun bln =>
                          .jnz (.var bln.1)
                            (.jump Bj (.imm false, .var st.2.1, .imm false, .var st.2.2.1, ()))
                            (.let_ (Op.mk (.xor i32) (.var dl, .imm 1#32, ())) fun dln2 =>
                             .jump Jdv.1 (.imm false, .var dln2.1, ())))
                         (.jump Bj (.var st.1, .imm 0xFFFFFFFF#32, .imm false, .var st.2.2.1, ())))
                       (.jump Jdv.1 (.var st.1, .var st.2.1, ()))))
                 (.jump J75.1 (.var st.1, .var st.2.1, .imm false, ())))
            (.jump Bj (.var st.1, .var st.2.1, .imm false, .var st.2.2.1, ())))
        Blocks.nil) (fun Lj => .jump Lj.1 (.imm true, .imm 0xFFFFFFFF#32, .imm 0#32, ()))) mp := by
  have hok_p := sl_ok_to_base hinv_skip.1
  have hmx := hok_p.max_vars_lt; have harc := hok_p.arena_cap_lt; have hcv := hok_p.cur_vars_le
  unfold dimacsBound at hmx harc
  have hcv_lt : h.cur_vars.toNat < 2 * 2 ^ 28 := Nat.lt_of_le_of_lt hcv hmx
  have hcv_lm : 2 * h.cur_vars.toNat ≤ lm.length := hok_p.lm_len ▸ Nat.mul_le_mul_left 2 hcv
  have hcv_vals : 2 * h.cur_vars.toNat ≤ vals.length := hok_p.vals_len ▸ Nat.mul_le_mul_left 2 hcv
  have hcr_dsz : cr.toNat + 3 + dsz.toNat ≤ ar_p.length := hdsz_eq ▸ hcr_bd_ar
  have hlits_lt := hinv_skip.2.1.lits_lt cr.toNat hcr_mem hng_cr
  refine wp_while_state (ts := [.bool, i32, i32]) (α := Bool × BitVec 32 × BitVec 32)
    (fun s => (s.1, s.2.1, s.2.2, ())) (fun s => dsz.toNat - s.2.2.toNat)
    (fun s mJ => mp = mJ ∧ (s.1 = true → s.2.1 = 0xFFFFFFFF#32) ∧
      OccJLoopInv vals lm ar0 ar_p cref cr dsz s.2.1 s.2.2) ?_ ?_
  · intro Lj hLj
    exact head_wp_jump rfl rfl <| hLj (true, 0xFFFFFFFF#32, 0#32) mp
      ⟨rfl, fun _ => rfl, Nat.zero_le _, fun _ _ ht => absurd ht (Nat.not_lt_zero _),
        fun h => absurd rfl h⟩
  · intro Lj st mJ hst ihj
    rcases hst with ⟨rfl, hsc, hj_le, hc_none, hc_some⟩
    rw [Blocks.get_here]; dsimp only
    let subs_d := st.1; let cand_j := st.2.1; let j := st.2.2
    refine sl_jnz_ult32 ?_ fun hj_ge => head_wp_jump rfl rfl <|
      hBj (subs_d, cand_j, false, j, ()) mp
        ⟨fun hf => Bool.noConfusion hf, fun _ => ⟨rfl, fun hne =>
          have hj_eq : st.2.2 = dsz := BitVec.eq_of_toNat_eq (Nat.le_antisymm hj_le hj_ge)
          let ⟨hmC, hlmC, hnD, hall⟩ := hc_some hne
          ⟨hj_eq, hmC, hlmC, hnD, fun t ht => hall t (hj_eq ▸ ht)⟩⟩⟩
    intro hj_lt
    have hcrj : cr.toNat + 3 + j.toNat < ar_p.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) hcr_dsz
    have hcrj_toNat : (cr.setWidth 64 + 3#64 + j.setWidth 64).toNat = cr.toNat + 3 + j.toNat := by
      have h64 : cr.toNat + 3 + j.toNat < 2 ^ 64 := Nat.lt_trans
        (Nat.lt_of_lt_of_le hcrj (hok_p.ar_len ▸ Nat.le_of_lt harc)) (by decide)
      have h3_64 : cr.toNat + 3 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h64
      rw [BitVec.toNat_add, BitVec.toNat_add, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
        show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt h3_64, Nat.mod_eq_of_lt h64]
    let dl := ar_p[cr.toNat + 3 + j.toNat]'hcrj
    have hdl_memD : dl.toNat ∈ arenaClauseLits ar_p cr.toNat := by
      rw [sl_mem_clause_lits_iff hcr_bd_ar]
      exact ⟨j.toNat, hdsz_eq ▸ hj_lt, by rw [List.getElem?_eq_getElem hcrj, Option.getD_some]⟩
    have hdl_eq' : ar_p[cr.toNat + 3 + j.toNat]?.getD 0#32 = dl := by
      rw [List.getElem?_eq_getElem hcrj, Option.getD_some]
    have hdl_lt : dl.toNat < 2 * h.cur_vars.toNat := hlits_lt _ hdl_memD
    have hdl_lm : dl.toNat < lm.length := Nat.lt_of_lt_of_le hdl_lt hcv_lm
    have hj1 : (j + 1#32).toNat = j.toNat + 1 := sl_add1_32 (Nat.lt_of_le_of_lt hj_lt dsz.isLt)
    refine sl_ld_ar_c3j hmp hcrj_toNat hcrj <|
      wp_join_state (ts := [.bool, i32, .bool]) (α := Bool × BitVec 32 × Bool)
        (fun s => (s.1, s.2.1, s.2.2, ()))
        (fun s m1 => mp = m1 ∧ (s.1 = true → s.2.1 = 0xFFFFFFFF#32) ∧
          OccJLoopInv vals lm ar0 ar_p cref cr dsz s.2.1 (j + 1#32)) ?_ ?_
    · intro _ s1 _ hs1; rcases hs1 with ⟨rfl, hsc1, hinv1⟩
      rw [Blocks.get_here]; dsimp only
      exact head_wp_add (va := j) (vb := 1#32) rfl rfl <| head_wp_jump rfl rfl <|
        ihj (s1.1, s1.2.1, j + 1#32) mp (Nat.sub_lt_sub_left hj_lt (hj1 ▸ Nat.lt_succ_self j.toNat))
          ⟨rfl, hsc1, hinv1⟩
    · intro J75 hJ75
      refine sl_zext <| sl_ld_lm hmp (bv32_setWidth64_toNat dl) hdl_lm <|
        sl_jnz_u8_eq0 ?_ fun hnz => head_wp_jump rfl rfl <|
          hJ75 (subs_d, cand_j, false) mp ⟨rfl, hsc, sl_j_keep ⟨hj_le, hc_none, hc_some⟩
            hdl_eq' (Or.inl (hlm_iff _ hdl_lt (sl_lm_nz_getD hdl_lm hnz))) hj_lt⟩
      intro _
      exact sl_j_unmarked_wp hmp hcv_lt hcv_lm hcv_vals hvs hlm_iff hdl_lt
        (sl_retire_call_wp hMarkRem hDec href0 hinv_skip hcr_mem hne_cref hcr_ar hcr2_ar hcr_bd
          hmp hBj)
        (fun hst => hBj (false, cand_j, false, j, ()) mp
          ⟨fun hf => Bool.noConfusion hf, fun _ => ⟨rfl, fun hne => absurd (hsc hst) hne⟩⟩)
        (hBj (subs_d, 0xFFFFFFFF#32, false, j, ()) mp
          ⟨fun hf => Bool.noConfusion hf, fun _ => ⟨rfl, fun hne => absurd rfl hne⟩⟩)
        (fun hst hne_c hmem_dln hlm_dln => hJ75 (false, dl ^^^ 1#32, false) mp
          ⟨rfl, fun hf => Bool.noConfusion hf,
            sl_j_cand (hc_none (hsc hst)) hdl_eq' hmem_dln hlm_dln hdl_memD hne_c hj_lt⟩)
        fun hff => hJ75 (subs_d, cand_j, false) mp
          ⟨rfl, hsc, sl_j_keep ⟨hj_le, hc_none, hc_some⟩ hdl_eq' (Or.inr hff) hj_lt⟩

/-- Canonical `Spec.Forward.forwardScanLiteralSpec` WP soundness proof for
`kissat_forward_scan_literal`. -/
public theorem kissat_forward_scan_literal_wp (Γ : Env)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
    ∀ a m Q X, forwardScanLiteralSpec a m Q X →
      Func.wp Γ kissat_forward_scan_literal_body a m Q X := by
  rintro ⟨hp, cref, sz, scan_lit, check_bins, ⟨⟩⟩ m0 Q X
    ⟨h, F_cur, vals, lm, fl0, ar0, wvec0, wstk0, occ0, R, hok0, hvs, ha0, hdw0, hnd0, hsrch0,
      href0, hng0, hsz0, hscan_lt, hcb_mem, hlm_iff, hm0, hQ⟩
  have hret_same : Q (0xFFFFFFFF#32, ()) m0 := by
    refine hQ 0xFFFFFFFF#32 h.arena_garbage h.wusable h.ant_sz h.num_irred h.num_redundant
      fl0 ar0 wvec0 wstk0 occ0 m0 ?_ ha0 hdw0 hnd0 rfl hsrch0 rfl hng0 rfl rfl (Or.inl rfl) ?_
    · rw [slHdr_noop]; exact hok0
    · rw [slHdr_noop]; exact hm0
  have hmem0 : SlMem hp h h.arena_garbage h.wusable h.ant_sz h.num_irred h.num_redundant
      vals lm fl0 ar0 wvec0 wstk0 occ0 R m0 := by
    simpa only [SlMem, slH_self, slHdr_self, sep_assoc] using hm0
  clear hm0
  have hmx := hok0.max_vars_lt; have harc := hok0.arena_cap_lt; have hwc := hok0.wcap_lt
  have hcv := hok0.cur_vars_le; have hwl_le := hok0.wlen_le; have hal := hok0.arena_len_le
  unfold dimacsBound at hmx harc hwc
  have h2sl1 : 2 * scan_lit.toNat + 1 < wvec0.length :=
    hok0.wvec_len ▸ sl_mul2_add1_lt hscan_lt hcv
  have h2sl0 : 2 * scan_lit.toNat < wvec0.length := Nat.lt_trans (Nat.lt_succ_self _) h2sl1
  have hsl_occ : scan_lit.toNat < occ0.length :=
    hok0.occ_len ▸ Nat.lt_of_lt_of_le hscan_lt (Nat.mul_le_mul_left 2 hcv)
  have hcv_lm : 2 * h.cur_vars.toNat ≤ lm.length := hok0.lm_len ▸ Nat.mul_le_mul_left 2 hcv
  have hbd_sl : watchOff wvec0 scan_lit.toNat + watchSize wvec0 scan_lit.toNat ≤ h.wcap.toNat :=
    Nat.le_trans (hdw0.layout.bounds scan_lit.toNat hscan_lt) hwl_le
  have hbd64 : watchOff wvec0 scan_lit.toNat + watchSize wvec0 scan_lit.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hbd_sl hwc) (by decide)
  have hent_C := ha0.entails cref.toNat href0 hng0
  have hh0 : slHdr (slH h h.num_irred h.num_redundant) h.arena_garbage h.wusable h.ant_sz = h := by
    rw [slH_self, slHdr_self]
  dsimp only [Func.wp, kissat_forward_scan_literal_body]
  refine sl_preamble_wp hh0 h2sl0 h2sl1 hsl_occ hmem0 hret_same ?_
  let off_s := (wvec0[2 * scan_lit.toNat]'h2sl0).setWidth 64
  let sz_s := (wvec0[2 * scan_lit.toNat + 1]'h2sl1).setWidth 64
  let end_s := off_s + sz_s
  have hoff_eq : off_s.toNat = watchOff wvec0 scan_lit.toNat := by
    dsimp only [off_s]; unfold watchOff
    rw [bv32_setWidth64_toNat, List.getElem?_eq_getElem h2sl0, Option.getD_some]
  have hsz_eq : sz_s.toNat = watchSize wvec0 scan_lit.toNat := by
    dsimp only [sz_s]; unfold watchSize
    rw [bv32_setWidth64_toNat, List.getElem?_eq_getElem h2sl1, Option.getD_some]
  have hend_eq : end_s.toNat = off_s.toNat + sz_s.toNat := by
    dsimp only [end_s]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (hoff_eq ▸ hsz_eq ▸ hbd64)]
  have hoff_le : off_s.toNat ≤ end_s.toNat := hend_eq ▸ Nat.le_add_right _ _
  have hend_le : end_s.toNat ≤ h.wcap.toNat := hend_eq ▸ hoff_eq ▸ hsz_eq ▸ hbd_sl
  have hsz_sub : end_s.toNat - off_s.toNat = watchSize wvec0 scan_lit.toNat := by
    rw [hend_eq, Nat.add_sub_cancel_left, hsz_eq]
  have hend64 : end_s.toNat < 2 ^ 64 := hend_eq ▸ hoff_eq ▸ hsz_eq ▸ hbd64
  let OS := SlOuterState hp h F_cur vals lm ar0 wvec0 wstk0 occ0 cref scan_lit
    off_s.toNat end_s.toNat R
  refine wp_join_state (ts := [i64, i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ()))
    (fun s mb => OS s.2.1 s.2.2.1 s.2.2.2 mb) ?_ ?_
  · intro _ sb mb hsb
    rcases hsb with ⟨ag_b, ni_b, nr_b, fl_b, ar_b, wstk_b, hinv_b, hres_b, hmb⟩
    rw [Blocks.get_here]; dsimp only
    let steps_b := sb.1; let res_b := sb.2.2.2
    refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
      (fun s => (s.1, s.2, ()))
      (fun _ mf => ∃ wu' wvec' wstk' occ',
        ScanPostOk (slH h ni_b nr_b) F_cur vals lm ar0 cref ag_b wu' fl_b ar_b wvec' wstk' occ' ∧
        SlMem hp h ag_b wu' h.ant_sz ni_b nr_b vals lm fl_b ar_b wvec' wstk' occ' R mf) ?_ ?_
    · intro _ _ mf hmf_ex
      rcases hmf_ex with ⟨wu', wvec', wstk', occ', hpost, hmf⟩
      rw [Blocks.get_here]
      refine sl_ant_ret_wp hmf fun m_end hm_end => ?_
      refine hQ res_b ag_b wu' (h.ant_sz + steps_b) ni_b nr_b fl_b ar_b wvec' wstk' occ' m_end
        (slHdr_fin h ag_b wu' _ ni_b nr_b ▸ sl_ok_of_hdr hpost.1)
        hpost.2.1 hpost.2.2.1 hpost.2.2.2.1 hpost.2.2.2.2.2.1 hpost.2.2.2.2.1
        hpost.2.2.2.2.2.2.1 hpost.2.2.2.2.2.2.2.1 hpost.2.2.2.2.2.2.2.2.1
        hpost.2.2.2.2.2.2.2.2.2 hres_b ?_
      rw [slHdr_fin]; simpa only [SlMem, sep_assoc] using hm_end
    · intro Jf hJf
      exact sl_compact_wp (h := slH h ni_b nr_b) fwdEmpFrame_ok hdw0 hinv_b hscan_lt hoff_eq
        hsz_sub hend_le (sl_mem_to_compact hmb) fun p_f q_f wu' wvec' wstk' occ' mf hpost hmf =>
          hJf (p_f, q_f) mf ⟨wu', wvec', wstk', occ', hpost, sl_compact_to_mem hmf⟩
  · intro Jbrk hBrk
    refine wp_while_state (ts := [i64, i64, i64, i32])
      (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32)
      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ())) (fun s => end_s.toNat - s.2.1.toNat)
      (fun s mp => OS s.2.1 s.2.2.1 s.2.2.2 mp) ?_ ?_
    · intro Jlp hLp
      refine head_wp_jump rfl rfl <| hLp (_, off_s, off_s, 0xFFFFFFFF#32) m0
        ⟨h.arena_garbage, h.num_irred, h.num_redundant, fl0, ar0, wstk0, ?_, Or.inl rfl, hmem0⟩
      refine ⟨(slHdr_self h).symm ▸ hok0, ha0, hnd0, hsrch0, rfl, rfl, hng0, rfl, rfl,
        Nat.le_refl _, Nat.le_refl _, hoff_le, fun _ _ => rfl, fun _ _ _ => rfl,
        by rw [Nat.sub_self]; exact .empty, ?_⟩
      rw [hsz_sub, hoff_eq]; exact hdw0.slices scan_lit.toNat hscan_lt
    · intro Jlp sp mp hsp ih
      rcases hsp with ⟨ag_p, ni_p, nr_p, fl_p, ar_p, wstk_p, hinv_p, hres_p, hmp⟩
      rw [Blocks.get_here]; dsimp only
      let steps := sp.1; let p := sp.2.1; let q := sp.2.2.1; let res := sp.2.2.2
      have hok_p := sl_ok_to_base hinv_p.1
      have hws_p : wstk_p.length = h.wcap.toNat := hok_p.wstk_len
      have har_p : ar_p.length = h.arena_cap.toNat := hok_p.ar_len
      have hq_le := hinv_p.2.2.2.2.2.2.2.2.2.2.1
      refine sl_jnz_ult64 ?_ fun _ => head_wp_jump rfl rfl <|
        hBrk (steps, p, q, res) mp ⟨ag_p, ni_p, nr_p, fl_p, ar_p, wstk_p, hinv_p, hres_p, hmp⟩
      intro hp_lt
      have hp_ws : p.toNat < wstk_p.length := hws_p ▸ Nat.lt_of_lt_of_le hp_lt hend_le
      have hp1 : (p + 1#64).toNat = p.toNat + 1 := sl_add1_64 (Nat.lt_of_le_of_lt hp_lt hend64)
      have hq1 : (q + 1#64).toNat = q.toNat + 1 :=
        sl_add1_64 (Nat.lt_of_le_of_lt (Nat.succ_le_succ hq_le) (Nat.lt_of_le_of_lt hp_lt hend64))
      let w0 := wstk_p[p.toNat]'hp_ws
      refine sl_outer_step_wp hmp hp_ws ?_ ?_
      · intro hflag
        obtain ⟨hq_ws, _, hot_lt, hent_bin, hinv_bin⟩ := sl_push_bin hinv_p hp_lt hp_ws hflag
        refine sl_st_wstk hmp rfl hq_ws fun m_s hm_s => sl_add1 <|
          wp_join_state1 (t := i32) (α := BitVec 32) id (fun r mJ =>
            m_s = mJ ∧ ScanResOk F_cur lm ar0 cref r) ?_ ?_
        · intro _ r _ hmr; rcases hmr with ⟨rfl, hr⟩; rw [Blocks.get_here]
          exact head_wp_jump rfl rfl <| ih (steps, p + 1#64, q + 1#64, r) m_s
            (Nat.sub_lt_sub_left hp_lt (hp1 ▸ Nat.lt_succ_self p.toNat))
            ⟨ag_p, ni_p, nr_p, fl_p, ar_p, _, hp1 ▸ hq1 ▸ hinv_bin, hr, hm_s⟩
        · intro Js hJs
          exact sl_bin_check_wp hm_s hcv_lm hcb_mem hlm_iff hent_C hot_lt hent_bin hres_p
            (fun r hr => hBrk (steps, p + 1#64, q + 1#64, r) m_s
              ⟨ag_p, ni_p, nr_p, fl_p, ar_p, _, hp1 ▸ hq1 ▸ hinv_bin, hr, hm_s⟩)
            fun hr => hJs res m_s ⟨rfl, hr⟩
      · intro hflag
        obtain ⟨hp1_lt, hocc_fn⟩ := sl_occ_info hinv_p hp_lt hp_ws hflag
        have hp1_ws : p.toNat + 1 < wstk_p.length := hws_p ▸ Nat.lt_of_lt_of_le hp1_lt hend_le
        obtain ⟨_, hcr_mem, hinv_skip, hq1_ws, hinv_push⟩ := hocc_fn hp1_ws
        let cr := wstk_p[p.toNat + 1]'hp1_ws
        have hp2_le : p.toNat + 2 ≤ end_s.toNat := hinv_skip.2.2.2.2.2.2.2.2.2.2.2.1
        have hp2 : (p + 1#64 + 1#64).toNat = p.toNat + 2 := by
          rw [sl_add1_64 (by rw [hp1]; exact Nat.lt_of_le_of_lt hp2_le hend64), hp1]
        have hq2 : (q + 2#64).toNat = q.toNat + 2 := sl_add2_64 <|
          Nat.lt_of_le_of_lt (Nat.add_le_add_right hq_le 2) (Nat.lt_of_le_of_lt hp2_le hend64)
        have hdec2 : end_s.toNat - (p + 1#64 + 1#64).toNat < end_s.toNat - p.toNat :=
          hp2 ▸ Nat.sub_lt_sub_left hp_lt (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))
        have hwf_cr := hinv_p.2.1.refs_wf cr.toNat hcr_mem
        have hcr_bd : cr.toNat + 3 + arenaClauseSize ar_p cr.toNat ≤ h.arena_len.toNat :=
          Nat.le_trans hwf_cr.2.2.1 hwf_cr.2.2.2.1
        have hcr_bd_ar : cr.toNat + 3 + arenaClauseSize ar_p cr.toNat ≤ ar_p.length :=
          har_p ▸ Nat.le_trans hcr_bd hal
        have hcr2_ar : cr.toNat + 2 < ar_p.length :=
          Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) cr.toNat)
            (Nat.le_add_right _ _)) hcr_bd_ar
        have hcr_ar : cr.toNat < ar_p.length :=
          Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) hcr2_ar
        refine sl_occ_head_wp hmp hp1 hp1_lt hp1_ws hcr_ar
          (head_wp_jump rfl rfl <| ih (steps + 1#64, p + 1#64 + 1#64, q, res) mp hdec2
            ⟨ag_p, ni_p, nr_p, fl_p, ar_p, wstk_p, hp2 ▸ hinv_skip, hres_p, hmp⟩) fun hc_ng => by
          have hng_cr : arenaClauseGarb ar_p cr.toNat = false := sl_ng_of_and hcr_ar hc_ng
          refine wp_join0 (fun mJ => mJ = mp)
            (fun _ _ hm_eq => by
              cases hm_eq; rw [Blocks.get_here]
              exact sl_push2_wp hmp hq1 hq1_ws fun m2 hm2 => head_wp_jump rfl rfl <|
                ih (steps + 1#64, p + 1#64 + 1#64, q + 2#64, res) m2 hdec2
                  ⟨ag_p, ni_p, nr_p, fl_p, ar_p, _, hp2 ▸ hq2 ▸ hinv_push, hres_p, hm2⟩)
            fun Jpush hJpush => by
              have hcr2_toNat : (cr.setWidth 64 + 2#64).toNat = cr.toNat + 2 := by
                have h64 : cr.toNat + 2 < 2 ^ 64 := Nat.lt_trans
                  (Nat.lt_of_lt_of_le hcr2_ar (har_p ▸ Nat.le_of_lt harc)) (by decide)
                rw [BitVec.toNat_add, bv32_setWidth64_toNat,
                  show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h64]
              refine sl_occ_filter_dsz_wp hmp hcr2_toNat hcr2_ar (hJpush mp rfl) fun hne_cr => by
                have hne_cref : cr.toNat ≠ cref.toNat :=
                  fun heq => hne_cr (BitVec.eq_of_toNat_eq heq)
                let dsz := ar_p[cr.toNat + 2]'hcr2_ar
                have hdsz_eq : dsz.toNat = arenaClauseSize ar_p cr.toNat := by
                  dsimp only [dsz]; unfold arenaClauseSize
                  rw [List.getElem?_eq_getElem hcr2_ar, Option.getD_some]
                have hcr_dsz : cr.toNat + 3 + dsz.toNat ≤ ar_p.length := hdsz_eq ▸ hcr_bd_ar
                refine wp_join_state (ts := [.bool, i32, .bool, i32])
                  (α := Bool × BitVec 32 × Bool × BitVec 32)
                  (fun b => (b.1, b.2.1, b.2.2.1, b.2.2.2, ()))
                  (fun b ms => SlJPost hp h F_cur vals lm ar0 wvec0 wstk0 occ0 wstk_p ar_p cref
                    scan_lit cr dsz off_s.toNat end_s.toNat p.toNat q.toNat R mp
                    b.2.1 b.2.2.1 b.2.2.2 ms) ?_ ?_
                · intro _ b ms hms; rcases hms with ⟨hsat, hnsat⟩
                  rw [Blocks.get_here]; dsimp only
                  let cand_b := b.2.1
                  refine head_wp_jnz rfl ?_ ?_
                  · intro hst; obtain ⟨ag', ni', nr', fl', ar', hinv_g, hmg⟩ := hsat hst
                    exact head_wp_jump rfl rfl <| hBrk (steps + 1#64, p + 1#64 + 1#64, q, res) ms
                      ⟨ag', ni', nr', fl', ar', wstk_p, hp2 ▸ hinv_g, hres_p, hmg⟩
                  · intro hsf; obtain ⟨rfl, hcand⟩ := hnsat hsf
                    refine sl_push2_wp hmp hq1 hq1_ws fun m2 hm2 => head_wp_jnz rfl
                      (fun _ => head_wp_jump rfl rfl <|
                        hBrk (steps + 1#64, p + 1#64 + 1#64, q + 2#64, 0xFFFFFFFE#32) m2
                          ⟨ag_p, ni_p, nr_p, fl_p, ar_p, _, hp2 ▸ hq2 ▸ hinv_push,
                            Or.inr (Or.inl rfl), hm2⟩) fun _ =>
                      wp_join_state1 (t := i32) (α := BitVec 32) id
                        (fun r mJ => m2 = mJ ∧ ScanResOk F_cur lm ar0 cref r)
                        (fun _ r _ hmr => by
                          rcases hmr with ⟨rfl, hr⟩; rw [Blocks.get_here]
                          exact head_wp_jump rfl rfl <|
                            ih (steps + 1#64, p + 1#64 + 1#64, q + 2#64, r) m2 hdec2
                              ⟨ag_p, ni_p, nr_p, fl_p, ar_p, _, hp2 ▸ hq2 ▸ hinv_push, hr, hm2⟩)
                        fun Jr hJr => head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
                          (fun hne_b =>
                            let ⟨_, hmemC, hlmC, hnegD, hallD⟩ := hcand (bne_iff_ne.mp hne_b)
                            let hss := sl_occ_subsumed hvs hinv_p.2.1 hinv_p.2.2.1
                              hinv_p.2.2.2.2.1 hinv_p.2.2.2.2.2.2.2.2.1 href0
                              hinv_p.2.2.2.2.2.2.1 hcr_dsz hcr_mem hng_cr hdsz_eq hnegD hallD
                            head_wp_jump rfl rfl <| hJr cand_b m2
                              ⟨rfl, Or.inr (Or.inr ⟨hmemC, hlmC, hss⟩)⟩)
                          fun _ => head_wp_jump rfl rfl <| hJr res m2 ⟨rfl, hres_p⟩
                · intro Bj hBj
                  exact sl_inner_j_wp hMarkRem hDec hvs href0 hlm_iff hinv_skip hcr_mem hng_cr
                    hne_cref hcr_ar hcr2_ar hdsz_eq hcr_bd hcr_bd_ar hmp
                    fun r m' hp' => hBj (r.1, r.2.1, r.2.2.1, r.2.2.2.1) m' hp'

end LeanQbe.T.Examples.Kissat.Proofs.Forward
