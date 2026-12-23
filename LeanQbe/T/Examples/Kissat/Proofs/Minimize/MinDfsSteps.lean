/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Minimize.MinDfsHelpers
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Sub-Expression WP Steps for `kissat_minimize_literal` (`Proofs.Minimize.MinDfsSteps`)

Pure `FC.Head` WP proofs for the factored sub-expressions of
`Src.Minimize.kissat_minimize_literal_body`:
`dfsBrkExpr`, `dfsCuExpr`, `dfsCdExpr`, `dfsBodyExpr`, `dfsBinExpr`, and `dfsBigExpr`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open Std Std.ExtHashMap Std.Internal.Sat LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize

/-! ## 0. Pure `Nat`, `BitVec`, `DfsMem` & Head-Step Micro-Kit -/

private theorem dfs_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem dfs_ofNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
private theorem dfs_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem dfs_add1_64 {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1).toNat = a.toNat + 1 := dfs_add_toNat h
private theorem dfs_add1_32 {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem dfs_sub1_64 {a : BitVec 64} (h : 1 ≤ a.toNat) :
    (a - 1).toNat = a.toNat - 1 := BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem dfs_shl1_64 {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem dfs_shl1_add1_64 {x : BitVec 64} (h : 2 * x.toNat + 1 < 2 ^ 64) :
    (x <<< (1 : Nat) + 1).toNat = 2 * x.toNat + 1 := by
  have h1 := dfs_shl1_64 (Nat.lt_trans (Nat.lt_succ_self _) h)
  rw [dfs_add1_64 (h1 ▸ h), h1]
private theorem dfs_shr1_32 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem dfs_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]; rfl)
private theorem dfs_addr1 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx = base + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, ← hn, show i8.bytes = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt idx.isLt])
private theorem dfs_add_ofNat (n k : Nat) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 k = BitVec.ofNat 64 (n + k) := (BitVec.ofNat_add n k).symm
private theorem dfs_lt31_2x {x : Nat} (h : x < 2 ^ 31) : 2 * x + 1 < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h (by decide)) 1) (by decide)
private theorem dfs_2x1_lt {x mv n : Nat} (hx : x < mv) (hn : 2 * mv ≤ n) : 2 * x + 1 < n := by
  have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hx)
  rw [Nat.mul_succ] at h1; exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1) hn
private theorem dfs_stk_set_odd_drop {h : FullHdr} {vals mrk : List (BitVec 8)}
    {lvl rsns trl ar ws : List (BitVec 32)} {sp idx0 : Nat} {idxs : List Nat} {w : BitVec 32}
    (hstk : DfsMinStkInv h vals lvl rsns trl ar ws mrk sp idx0 idxs true) :
    DfsMinStkInv h vals lvl rsns trl ar (ws.set (2 * sp + 1) w) mrk sp idx0 idxs false := by
  refine ⟨hstk.len, hstk.idx0_eq, hstk.bd, hstk.dec, hstk.lvl_le_root, fun j hj => ?_,
    fun hc => by cases hc⟩
  have hne : 2 * sp + 1 ≠ 2 * j := fun he => by
    have h1 := congrArg (· % 2) he
    rw [Nat.mul_add_mod, Nat.mul_mod_right] at h1; exact Nat.one_ne_zero h1
  rw [List.getElem?_set_ne hne]; exact hstk.slot j hj
private theorem dfs_hdr_setTicks (h : FullHdr) (d : DfsScratch) (t : BitVec 64) :
    (d.hdr h).set_search_ticks t = ({ d with ticks := t }.hdr h) := by rcases h with ⟨⟨⟩⟩; rfl
private theorem dfs_hdr_max_vars (h : FullHdr) (d : DfsScratch) :
    (d.hdr h).max_vars = h.max_vars := rfl
private theorem dfs_hdr_ticks (h : FullHdr) (d : DfsScratch) :
    (d.hdr h).search_ticks = d.ticks := rfl

private theorem dfs_mem_hdr (hp : Val i64) (h : FullHdr) (d : DfsScratch)
    (rsns lvl ar ws2 : List (BitVec 32)) (R : Mem 64 → Prop) :
    DfsMem hp h d rsns lvl ar ws2 R =
      (Eq ((d.hdr h).At hp) ⋆ (array (t := i32) h.reason rsns ⋆ (array (t := i8) h.mark d.mrk ⋆
        (array (t := i32) h.level lvl ⋆ (array (t := i32) h.arena ar ⋆
          (array (t := i32) h.wsort d.wsort ⋆ (array (t := i32) h.work_stk2 ws2 ⋆
            (array (t := i32) h.min_clr d.min_clr ⋆ R)))))))) := by
  unfold DfsMem
  rw [sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc]
private theorem dfs_mem_wsort (hp : Val i64) (h : FullHdr) (d : DfsScratch)
    (rsns lvl ar ws2 : List (BitVec 32)) (R : Mem 64 → Prop) :
    DfsMem hp h d rsns lvl ar ws2 R =
      (array (t := i32) h.wsort d.wsort ⋆
        ((Eq ((d.hdr h).At hp) ⋆ array (t := i32) h.reason rsns ⋆ array (t := i8) h.mark d.mrk ⋆
          array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar) ⋆
          (array (t := i32) h.work_stk2 ws2 ⋆ (array (t := i32) h.min_clr d.min_clr ⋆ R)))) := by
  unfold DfsMem
  rw [sep_comm _ (array (t := i32) h.wsort d.wsort), sep_assoc, sep_assoc, sep_assoc]

section HeadKit
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {hp : Val i64} {h : FullHdr} {d : DfsScratch}
  {rsns lvl ar ws2 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}

private theorem dfs_zext {x : BitVec 32} {k : K1 [.bool] i64}
    (hk : wp Γ Q X (k (x.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) k) m := head_wp_zext rfl (by decide) hk
private theorem dfs_add {n : Nat} {x y : BitVec n} {k : K1 [.bool] (.bits n)}
    (hk : wp Γ Q X (k (x + y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add (.bits n)) (.var x, .var y, ())) k) m := head_wp_add rfl rfl hk
private theorem dfs_addi {n : Nat} {x y : BitVec n} {k : K1 [.bool] (.bits n)}
    (hk : wp Γ Q X (k (x + y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add (.bits n)) (.var x, .imm y, ())) k) m := head_wp_add rfl rfl hk
private theorem dfs_subi {n : Nat} {x y : BitVec n} {k : K1 [.bool] (.bits n)}
    (hk : wp Γ Q X (k (x - y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub (.bits n)) (.var x, .imm y, ())) k) m := head_wp_sub rfl rfl hk
private theorem dfs_andi {n : Nat} {x y : BitVec n} {k : K1 [.bool] (.bits n)}
    (hk : wp Γ Q X (k (x &&& y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and (.bits n)) (.var x, .imm y, ())) k) m := head_wp_and rfl rfl hk
private theorem dfs_or {n : Nat} {x y : BitVec n} {k : K1 [.bool] (.bits n)}
    (hk : wp Γ Q X (k (x ||| y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or (.bits n)) (.var x, .var y, ())) k) m := head_wp_or rfl rfl hk
private theorem dfs_ori {n : Nat} {x y : BitVec n} {k : K1 [.bool] (.bits n)}
    (hk : wp Γ Q X (k (x ||| y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or (.bits n)) (.var x, .imm y, ())) k) m := head_wp_or rfl rfl hk
private theorem dfs_lshr1 {x : BitVec 32} {k : K1 [.bool] i32}
    (hk : wp Γ Q X (k (x >>> (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i32) (.var x, .imm 1, ())) k) m :=
  head_wp_lshr_imm (va := x) rfl rfl hk
private theorem dfs_shl1 {x : BitVec 64} {k : K1 [.bool] i64}
    (hk : wp Γ Q X (k (x <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s =>
      .let_ (Op.mk (.shl i64) (.var x, .var s.1, ())) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := x) rfl rfl hk
private theorem dfs_idx4 {base idx : BitVec 64} {k : K1 [.bool] i64}
    (hk : wp Γ Q X (k (base + idx * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl hk

private theorem dfs_ld_hdr {val : BitVec 64} {off : Nat} {k : Val i64 → Expr Val Cont [.bool]}
    (hoff : off + 8 ≤ 1152) (hslice : ((d.hdr h).toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : DfsMem hp h d rsns lvl ar ws2 R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length (d.hdr h)
  have hsp := bytes_slice hp (d.hdr h).toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; rw [dfs_mem_hdr] at hm
  have hm1 : (bytes hp (d.hdr h).toBytes ⋆ _) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk

private theorem dfs_st_ticks {val : BitVec 64} {k : Expr Val Cont [.bool]}
    (hm : DfsMem hp h d rsns lvl ar ws2 R m)
    (hk : ∀ m', DfsMem hp h { d with ticks := val } rsns lvl ar ws2 R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm 600, ())) fun p =>
      .store (t := i64) (.var val) (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : 600 + 8 ≤ (d.hdr h).toBytes.length :=
    (FullHdr.toBytes_length (d.hdr h)).symm ▸ (by decide)
  have hfit : (d.hdr h).toBytes.length ≤ 2 ^ 64 :=
    (FullHdr.toBytes_length (d.hdr h)).symm ▸ (by decide)
  have hsp := bytes_slice hp (d.hdr h).toBytes 600 8 hlen hfit
  rw [(d.hdr h).slice_search_ticks] at hsp; rw [dfs_mem_hdr] at hm
  have hm1 : (bytes hp (d.hdr h).toBytes ⋆ _) m := hm
  rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  rw [dfs_mem_hdr, ← dfs_hdr_setTicks h d val]
  show (bytes hp ((d.hdr h).set_search_ticks val).toBytes ⋆ _) m'
  rw [← (d.hdr h).set_search_ticks_toBytes val,
    bytes_slice_replace hp (d.hdr h).toBytes (Int.toBytes 8 val.toInt) 600 8 hlen
      (Int.toBytes_length _ _) hfit, sep_assoc]
  exact hm'

private theorem dfs_ld_rsns {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < rsns.length) (hm : DfsMem hp h d rsns lvl ar ws2 R m)
    (hk : wp Γ Q X (k (rsns[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.reason, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (dfs_addr4 hn) hlt (by
      unfold DfsMem at hm
      rw [sep_comm (Eq _), sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc, sep_assoc,
        sep_assoc] at hm; exact hm) hk
private theorem dfs_ld_mrk {idx : BitVec 64} {n : Nat} {k : Val i8 → Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < d.mrk.length) (hm : DfsMem hp h d rsns lvl ar ws2 R m)
    (hk : wp Γ Q X (k (d.mrk[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var h.mark, .var idx, ())) fun p =>
      .load i8 (.var p.1) k) m :=
  head_wp_add rfl rfl <| wp_load_array (t := i8) (by decide) (dfs_addr1 hn) hlt (by
    unfold DfsMem at hm
    rw [sep_comm _ (array (t := i8) h.mark d.mrk), sep_assoc, sep_assoc, sep_assoc, sep_assoc,
      sep_assoc, sep_assoc] at hm; exact hm) hk
private theorem dfs_ld_lvl {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < lvl.length) (hm : DfsMem hp h d rsns lvl ar ws2 R m)
    (hk : wp Γ Q X (k (lvl[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.level, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (dfs_addr4 hn) hlt (by
      unfold DfsMem at hm
      rw [sep_comm _ (array (t := i32) h.level lvl), sep_assoc, sep_assoc, sep_assoc, sep_assoc,
        sep_assoc] at hm; exact hm) hk
private theorem dfs_ld_ar {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < ar.length) (hm : DfsMem hp h d rsns lvl ar ws2 R m)
    (hk : wp Γ Q X (k (ar[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.arena, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (dfs_addr4 hn) hlt (by
      unfold DfsMem at hm
      rw [sep_comm _ (array (t := i32) h.arena ar), sep_assoc, sep_assoc, sep_assoc,
        sep_assoc] at hm; exact hm) hk
private theorem dfs_ld_wsort {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < d.wsort.length) (hm : DfsMem hp h d rsns lvl ar ws2 R m)
    (hk : wp Γ Q X (k (d.wsort[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.wsort, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (dfs_addr4 hn) hlt
      (dfs_mem_wsort hp h d rsns lvl ar ws2 R ▸ hm) hk
private theorem dfs_st_wsort_ptr {idx : BitVec 64} {n : Nat} {v : Arg Val i32} {val : BitVec 32}
    {k : Expr Val Cont [.bool]} (hv : v.val = val) (hn : idx.toNat = n) (hlt : n < d.wsort.length)
    (hm : DfsMem hp h d rsns lvl ar ws2 R m)
    (hk : ∀ m', DfsMem hp h { d with wsort := d.wsort.set n val } rsns lvl ar ws2 R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var (h.wsort + idx * 4#64)) k) m :=
  wp_store_array (t := i32) (by decide) (dfs_addr4 hn) hlt
    (dfs_mem_wsort hp h d rsns lvl ar ws2 R ▸ hm)
    fun m' hm' => hk m' (by rw [dfs_mem_wsort]; exact hv ▸ hm')
private theorem dfs_st_wsort {idx : BitVec 64} {n : Nat} {v : Arg Val i32} {val : BitVec 32}
    {k : Expr Val Cont [.bool]} (hv : v.val = val) (hn : idx.toNat = n) (hlt : n < d.wsort.length)
    (hm : DfsMem hp h d rsns lvl ar ws2 R m)
    (hk : ∀ m', DfsMem hp h { d with wsort := d.wsort.set n val } rsns lvl ar ws2 R m' →
      wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.wsort, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  dfs_idx4 <| dfs_st_wsort_ptr hv hn hlt hm hk
private theorem dfs_ld_ws2 {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont [.bool]}
    (hn : idx.toNat = n) (hlt : n < ws2.length) (hm : DfsMem hp h d rsns lvl ar ws2 R m)
    (hk : wp Γ Q X (k (ws2[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.work_stk2, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (dfs_addr4 hn) hlt (by
      unfold DfsMem at hm
      rw [sep_comm _ (array (t := i32) h.work_stk2 ws2), sep_assoc, sep_assoc] at hm; exact hm) hk

private theorem dfs_jnz_eq {n : Nat} {va vb : BitVec n} {b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont [.bool]} (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl hb <| head_wp_jnz rfl (hT ∘ beq_iff_eq.mp) (hF ∘ beq_eq_false_iff_ne.mp)
private theorem dfs_jnz_ne {n : Nat} {va vb : BitVec n} {b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont [.bool]} (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl hb <| head_wp_jnz rfl (hT ∘ bne_iff_ne.mp) (hF ∘ bne_eq_false_iff_eq.mp)
private theorem dfs_jnz_ult {n : Nat} {va vb : BitVec n} {b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont [.bool]} (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl hb <| head_wp_jnz rfl
    (hT ∘ of_decide_eq_true) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem dfs_jnz_ule {n : Nat} {va vb : BitVec n} {b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont [.bool]} (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ule rfl hb <| head_wp_jnz rfl
    (hT ∘ of_decide_eq_true) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem dfs_jnz_ugt {n : Nat} {va vb : BitVec n} {b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont [.bool]} (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl hb <| head_wp_jnz rfl
    (hT ∘ of_decide_eq_true) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem dfs_jnz_uge {n : Nat} {va vb : BitVec n} {b : Arg Val (.bits n)}
    {e₁ e₂ : Expr Val Cont [.bool]} (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (.var va, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_uge rfl hb <| head_wp_jnz rfl
    (hT ∘ of_decide_eq_true) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))

private theorem dfs_jnz_bit8 {byte : BitVec 8} {m32 : BitVec 32} {e₁ e₂ : Expr Val Cont [.bool]}
    (hT : (byte &&& m32.setWidth 8) ≠ 0#8 → wp Γ Q X e₁ m)
    (hF : (byte &&& m32.setWidth 8) = 0#8 → wp Γ Q X e₂ m) :
    wp Γ Q X
      (.let_ (Op.mk (.trunc 32 8) (.imm m32, ())) fun p0 =>
       .let_ (Op.mk (.zext 8 32) (.var byte, ())) fun p1 =>
       .let_ (Op.mk (.zext 8 32) (.var p0.1, ())) fun p2 =>
       .let_ (Op.mk (.and i32) (.var p1.1, .var p2.1, ())) fun p3 =>
       .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun p4 =>
       .let_ (Op.mk (.zext 8 32) (.var p4.1, ())) fun p5 =>
       .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p3.1, .var p5.1, ())) fun p6 =>
       .jnz (.var p6.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_and rfl rfl <| head_wp_trunc rfl (by decide) <| head_wp_zext rfl (by decide) <|
    head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
      (fun ht => hT fun h0 => (bne_iff_ne.mp ht) ((bv8_and_zext32_zero_iff byte _).mpr h0))
      (fun hf => hF ((bv8_and_zext32_zero_iff byte _).mp (bne_eq_false_iff_eq.mp hf)))

end HeadKit

/-! ## 1. Public Bounds, Invariants & Break-Unwind WP -/

@[expose] public noncomputable def dfsMinLitMaxSteps (h : FullHdr) : Nat :=
  (h.arena_len.toNat + h.cur_vars.toNat) * 4 + 64

public theorem dfsMinLit_maxSteps_toNat {h : FullHdr}
    (hal : h.arena_len.toNat < 2 ^ 32) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmv : h.max_vars.toNat < 2 ^ 32) :
    ((h.arena_len + h.cur_vars) * 4 + 64).toNat = dfsMinLitMaxSteps h := by
  unfold dfsMinLitMaxSteps
  have hsum : h.arena_len.toNat + h.cur_vars.toNat < 2 ^ 32 + 2 ^ 32 :=
    Nat.add_lt_add hal (Nat.lt_of_le_of_lt hcv hmv)
  have h1 : (h.arena_len + h.cur_vars).toNat = h.arena_len.toNat + h.cur_vars.toNat :=
    dfs_add_toNat (Nat.lt_trans hsum (by decide))
  have h2 : ((h.arena_len + h.cur_vars) * 4).toNat =
      (h.arena_len.toNat + h.cur_vars.toNat) * 4 := by
    rw [BitVec.toNat_mul, h1, show (4 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hsum (by decide)) (by decide))]
  rw [dfs_add_toNat (by
    rw [h2, show (64 : BitVec 64).toNat = 64 from rfl]
    exact Nat.lt_trans (Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_right hsum (by decide)) 64) (by decide)), h2]
  rfl

@[expose] public def DfsMinBrkPost (hp : Val i64) (h : FullHdr)
    (vals mrk0 : List (BitVec 8)) (mclr0 wsort0 lvl rsns ws2 ar trl : List (BitVec 32))
    (keepSet : List Nat) (root_lit : BitVec 32) (idx0 : Nat) (R : Mem 64 → Prop) :
    Tup Val [i64, i64, .bool, i64] → Mem 64 → Prop :=
  fun (_cd, sp, ok, _steps, ()) m' =>
    ∃ d : DfsScratch,
      d.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet ∧
      DfsMem hp h d rsns lvl ar ws2 R m' ∧
      (if ok then
        ∃ idxs lim, DfsMinStkInv h vals lvl rsns trl ar d.wsort d.mrk 0 idx0 idxs true ∧
          sp.toNat = 0 ∧ lim = (d.wsort[1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat ∧
          (if (rsns[root_lit.toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
            then 1 else arenaClauseSize ar
              (rsns[root_lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat) ≤ lim ∧
          DfsFrameCov h vals lvl rsns trl ar d.mrk idx0 lim
       else
        sp.toNat < h.max_vars.toNat ∧
        ∃ idxs, DfsMinStkInv h vals lvl rsns trl ar d.wsort d.mrk sp.toNat idx0 idxs false)

@[expose] public def DfsMinLpInv (hp : Val i64) (h : FullHdr)
    (vals mrk0 : List (BitVec 8)) (mclr0 wsort0 lvl rsns ws2 ar trl : List (BitVec 32))
    (keepSet : List Nat) (idx0 : Nat) (R : Mem 64 → Prop) :
    Nat → Tup Val [i64, i64, i64] → Mem 64 → Prop :=
  fun n (cd, sp, steps, ()) m' =>
    sp.toNat < h.max_vars.toNat ∧ cd.toNat < h.min_depth.toNat ∧
    steps.toNat ≤ dfsMinLitMaxSteps h ∧ n = dfsMinLitMaxSteps h - steps.toNat ∧
    ∃ (d : DfsScratch) (idxs : List Nat),
      d.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet ∧
      DfsMem hp h d rsns lvl ar ws2 R m' ∧
      DfsMinStkInv h vals lvl rsns trl ar d.wsort d.mrk sp.toNat idx0 idxs true

@[expose] public noncomputable def dfsBrkExpr {V : Ty → Type} {C : List Ty → Type}
    (hp pWsort sp : V i64) (ok : V .bool) : Expr V C [.bool] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .jnz (.var ok) (.ret (.imm true, ()))
    (.group (sig := [[i64]]) (fun Js => .cons (fun j =>
      .let_ (Op.mk (.cmp .ule i64 .bool rfl) (.var j.fst, .var sp, ())) fun p_33 =>
      .jnz (.var p_33.fst)
        (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p_34 =>
         .let_ (op64 (.shl i64) (.var j.fst) (.var p_34.fst)) fun p_35 =>
         .let_ (op64 (.mul i64) (.var p_35.fst) (.imm 4)) fun p_36 =>
         .let_ (op64 (.add i64) (.var pWsort) (.var p_36.fst)) fun p_37 =>
         .load i32 (.var p_37.fst) fun ld =>
         .let_ (Op.mk (.trunc 32 8) (.imm 4, ())) fun p_38 =>
         .call "kissat_minimize_mark" (as := [i64, i32, i8]) (bs := [])
           (.var hp, .var ld, .var p_38.fst, ()) fun _ =>
         .let_ (op64 (.add i64) (.var j.fst) (.imm 1)) fun j1 =>
         .jump Js.fst (.var j1.fst, ()))
        (.ret (.imm false, ()))) .nil)
      fun Js => .jump Js.fst (.imm 1, ()))

public theorem dfs_brk_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)} {mclr0 wsort0 lvl rsns ws2 ar trl : List (BitVec 32)}
    {keepSet : List Nat} {root_lit : BitVec 32} {idx0 : Nat}
    {hp sp_b cd_b steps_b : Val i64} {ok_b : Val .bool} {m_b : Mem 64}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost}
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec)
    (hb : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hi0 : idx0 < h.trail_end.toNat)
    (hi0_eq : (trl[idx0]?.getD 0#32).toNat = root_lit.toNat ^^^ 1)
    (hrv_root : (trl[idx0]?.getD 0#32).toNat / 2 = root_lit.toNat / 2)
    (hrl_lvl : (lvl[root_lit.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hno8 : ∀ v < h.cur_vars.toNat,
      (lvl[v]?.getD 0#32).toNat ≤ (lvl[root_lit.toNat / 2]?.getD 0#32).toNat →
      (mrk0[v]?.getD 0#8 &&& 8#8) = 0#8)
    (hQ : ∀ (ok : Bool) (mrk' : List (BitVec 8)) (mclr' wsort' : List (BitVec 32))
        (mcl' mcf' ticks' : BitVec 64) (m' : Mem 64),
      let h' := minDfsHdrUpd h mcl' mcf' ticks'
      MinMarkPost h vals mrk0 mrk' mclr0 mclr' wsort0 wsort' trl lvl rsns ar mcl' mcf' keepSet →
      (ok = true →
        (∀ keep', (∀ l ∈ keepSet, l = root_lit.toNat ∨ l ∈ keep') →
          MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
            mcl'.toNat mcf' vals mrk' mclr' trl lvl rsns ar keep') ∧
        MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
          (minMarkHdr h' mrk' (root_lit.toNat / 2) 2#8).min_clr_len.toNat
          (minMarkHdr h' mrk' (root_lit.toNat / 2) 2#8).min_clr_full
          vals (minMarkMrk h' mrk' (root_lit.toNat / 2) 2#8)
          (minMarkMclr h' mrk' mclr' (root_lit.toNat / 2) 2#8) trl lvl rsns ar keepSet) →
      (Eq (h'.At hp) ⋆ array (t := i32) h.reason rsns ⋆ array (t := i8) h.mark mrk' ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
       array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.work_stk2 ws2 ⋆
       array (t := i32) h.min_clr mclr' ⋆ R) m' →
      Q (ok, ()) m')
    (hm_post_false : ∀ (d_f : DfsScratch) m_f,
      d_f.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet →
      DfsMem hp h d_f rsns lvl ar ws2 R m_f → Q (false, ()) m_f)
    (hB : DfsMinBrkPost hp h vals mrk0 mclr0 wsort0 lvl rsns ws2 ar trl keepSet root_lit idx0 R
      (cd_b, sp_b, ok_b, steps_b, ()) m_b) :
    wp Γ Q X (dfsBrkExpr hp h.wsort sp_b ok_b) m_b := by
  have hmv := hb.mv_lt
  dsimp only [dfsBrkExpr]
  rcases hB with ⟨db, hsi_b, hm_b, hok_b⟩
  cases ok_b with
  | true =>
    simp only [↓reduceIte] at hok_b
    rcases hok_b with ⟨idxs_b, lim_b, hstk_b, hsp0, hlim_eq, hlim_le, hcov_b⟩
    have hlen1 : idxs_b.length = 1 := hstk_b.len
    have hid0 : idxs_b = [idx0] := by
      rcases idxs_b with _ | ⟨x0, xs⟩ <;> simp at hlen1
      subst hlen1; have hx := hstk_b.idx0_eq; simp at hx; subst hx; rfl
    subst hid0
    obtain ⟨hdrop, hmk⟩ := dfsMinLitDfs_ok_final hb htr hsi_b hi0 hi0_eq hrl_lvl hno8
      (by rw [hlim_eq]; exact m8_bv32_and_mask31_lt _) hlim_le hcov_b
    exact head_wp_jnz rfl (fun _ => head_wp_ret rfl <|
      hQ true db.mrk db.min_clr db.wsort db.mcl db.mcf db.ticks m_b hsi_b
        (fun _ => ⟨hdrop, hmk⟩) hm_b) (fun hf => Bool.noConfusion hf)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hok_b
    rcases hok_b with ⟨hsp_b_lt, idxs_b, hstk_b⟩
    refine head_wp_jnz rfl (fun ht => Bool.noConfusion ht) fun _ => ?_
    have hsp1_64 : sp_b.toNat + 1 < 2 ^ 64 :=
      Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_trans hsp_b_lt hmv) 1) (by decide)
    refine wp_while_state1 (t := i64) (α := Nat × DfsScratch) (fun st => BitVec.ofNat 64 st.1)
      (fun st => sp_b.toNat + 1 - st.1)
      (fun st m_j => 1 ≤ st.1 ∧ st.1 ≤ sp_b.toNat + 1 ∧
        st.2.wsort = db.wsort ∧ st.2.ticks = db.ticks ∧
        st.2.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet ∧
        (∀ k, st.1 ≤ k → ∀ hk : k < idxs_b.length,
          st.2.mrk[(trl[idxs_b[k]'hk]?.getD 0#32).toNat / 2]?.getD 0#8 = 0#8) ∧
        DfsMem hp h st.2 rsns lvl ar ws2 R m_j)
      (fun _ hJp => head_wp_jump rfl rfl <| hJp (1, db) m_b
        ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le _), rfl, rfl, hsi_b,
          fun k hk1 hk2 => (hstk_b.slot k hk2).2 hk1, hm_b⟩) ?_
    rintro Jp ⟨j, dj⟩ m_j ⟨hj1, hj_le, hws_eq, htk_eq, hsi_j, hclr_j, hm_j⟩ ih
    rw [Blocks.get_here]; dsimp only at hj1 hj_le hws_eq htk_eq hsi_j hclr_j hm_j ⊢
    have hj64 : j < 2 ^ 64 := Nat.lt_of_le_of_lt hj_le hsp1_64
    have hj_n : (BitVec.ofNat 64 j).toNat = j := dfs_ofNat hj64
    refine dfs_jnz_ule (vb := sp_b) rfl (fun hj_ule => ?_)
      (fun _ => head_wp_ret rfl <| hm_post_false dj m_j hsi_j hm_j)
    have hj_le_sp : j ≤ sp_b.toNat := hj_n ▸ hj_ule
    have hj_lt_mv : j < h.max_vars.toNat := Nat.lt_of_le_of_lt hj_le_sp hsp_b_lt
    have hj_idxs : j < idxs_b.length := hstk_b.len.symm ▸ Nat.lt_succ_of_le hj_le_sp
    have h2j_len : 2 * j < dj.wsort.length :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hj_lt_mv (by decide))
        (hsi_j.wsort_len.symm ▸ hb.wsort_len)
    have h2j_n : (BitVec.ofNat 64 j <<< (1 : Nat)).toNat = 2 * j := by
      rw [dfs_shl1_64 (by
        rw [hj_n]; exact Nat.lt_trans (Nat.lt_succ_self _)
          (dfs_lt31_2x (Nat.lt_trans hj_lt_mv hmv))), hj_n]
    refine dfs_shl1 <| dfs_ld_wsort h2j_n h2j_len hm_j <| head_wp_trunc rfl (by decide) <|
      head_wp_call rfl ?_
    let sv := dj.wsort[2 * j]'h2j_len
    have hsv_nat : sv.toNat = (trl[idxs_b[j]'hj_idxs]?.getD 0#32).toNat / 2 := by
      have hslot := (hstk_b.slot j hj_idxs).1
      rw [← hws_eq, List.getElem?_eq_getElem h2j_len, Option.getD_some] at hslot; exact hslot
    have hsv_lt : sv.toNat < h.cur_vars.toNat :=
      hsv_nat ▸ Nat.div_lt_of_lt_mul (htr.trail_lits_lt _ (hstk_b.bd j hj_idxs))
    have hsv_lvl_root : (lvl[sv.toNat]?.getD 0#32).toNat ≤
        (lvl[root_lit.toNat / 2]?.getD 0#32).toNat :=
      hsv_nat ▸ hrv_root ▸ hstk_b.lvl_le_root j hj_idxs
    have hno8_sv : (dj.mrk[sv.toNat]?.getD 0#8 &&& 8#8) = 0#8 := by
      rw [hsi_j.bit8_pres sv.toNat hsv_lt]; exact hno8 sv.toNat hsv_lt hsv_lvl_root
    have hz_sv : dj.mrk[sv.toNat]?.getD 0#8 = 0#8 :=
      hsv_nat ▸ hclr_j j (Nat.le_refl _) hj_idxs
    apply hMm
    refine dfs_minMarkSpec_zero_inv hb hsi_j hm_j 4#8 fun m_j1 hm_j1 => ?_
    have hj1_nat : (BitVec.ofNat 64 j + 1#64).toNat = (BitVec.ofNat 64 j).toNat + 1 := by
      rw [hj_n, dfs_add_ofNat, dfs_ofNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt
        (Nat.lt_succ_of_le hj_le_sp)) hsp1_64)]
    have hstk_b' :
        DfsMinStkInv h vals lvl rsns trl ar dj.wsort db.mrk sp_b.toNat idx0 idxs_b false :=
      hws_eq.symm ▸ hstk_b
    have hj_idxs' : (BitVec.ofNat 64 j).toNat < idxs_b.length := hj_n.symm ▸ hj_idxs
    have hsv_nat' :
        sv.toNat = (trl[idxs_b[(BitVec.ofNat 64 j).toNat]'hj_idxs']?.getD 0#32).toNat / 2 := by
      simp only [hj_n, hsv_nat]
    obtain ⟨hsi_j1, hclr_j1⟩ := dfsMinLit_unwind_post hb htr hsi_j hstk_b'
      (j_bv := BitVec.ofNat 64 j) hj_idxs' hsv_nat' hsv_lt hno8_sv hz_sv hj1_nat
      (fun k hk => hclr_j k (hj_n ▸ hk))
    let h' := minMarkHdr (dj.hdr h) dj.mrk sv.toNat 4#8
    let dj1 : DfsScratch :=
      { dj with
        mrk := minMarkMrk (dj.hdr h) dj.mrk sv.toNat 4#8
        min_clr := minMarkMclr (dj.hdr h) dj.mrk dj.min_clr sv.toNat 4#8
        mcl := h'.min_clr_len, mcf := h'.min_clr_full }
    refine dfs_addi <| head_wp_jump rfl (congrArg (·, ()) (dfs_add_ofNat j 1)) <|
      ih (j + 1, dj1) m_j1 (Nat.sub_lt_sub_left (Nat.lt_succ_of_le hj_le_sp) (Nat.lt_succ_self j))
        ⟨Nat.le_trans hj1 (Nat.le_succ j), Nat.succ_le_succ hj_le_sp, hws_eq, htk_eq, hsi_j1,
          fun k hk => hclr_j1 k (by rw [hj1_nat, hj_n]; exact hk), hm_j1⟩

/-! ## 2. `dfsCuExpr`, `dfsCdExpr`, `dfsBodyExpr` & `dfsBigPushExpr` -/

@[expose] public noncomputable def dfsCuExpr {V : Ty → Type} {C : List Ty → Type}
    (hp clvl pShrinkStk sp cd steps : V i64) (ul : V i32) (check_used : V .bool)
    (Js : C [i64, i64, .bool, i64]) (Jcu : C []) : Expr V C [.bool] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .jnz (.var check_used)
    (.let_ (Op.mk (.zext 32 64) (.var ul, ())) fun p_88 =>
     .let_ (op64 (.add i64) (.var hp) (.imm 768)) fun p_mv_a =>
     .load i64 (.var p_mv_a.fst) fun mv_ld =>
     .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p_88.fst, .var mv_ld, ())) fun p_89 =>
     .jnz (.var p_89.fst)
       (.let_ (Op.mk (.zext 32 64) (.var ul, ())) fun p_90 =>
        .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p_90.fst, .var clvl, ())) fun p2 =>
        .jnz (.var p2.fst)
          (.let_ (Op.mk (.zext 32 64) (.var ul, ())) fun p3 =>
           .let_ (op64 (.mul i64) (.var p3.fst) (.imm 4)) fun p4 =>
           .let_ (op64 (.add i64) (.var pShrinkStk) (.var p4.fst)) fun p5 =>
           .load i32 (.var p5.fst) fun ld =>
           .let_ (Op.mk (.cmp .ule i32 .bool rfl) (.var ld, .imm 1, ())) fun p6 =>
           .jnz (.var p6.fst)
             (.jump Js (.var cd, .var sp, .imm false, .var steps, ()))
             (.jump Jcu ()))
          (.jump Jcu ()))
       (.jump Jcu ()))
    (.jump Jcu ())

private theorem dfs_cu_wp {Γ : Env} {h : FullHdr} {mrk0 : List (BitVec 8)}
    {mclr0 wsort0 lvl rsns ws2 ar trl vals}
    {hb : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals}
    {d : DfsScratch} {hp sp cd steps : Val i64} {ul : Val i32} {check_used : Val .bool}
    {Js : Cont [i64, i64, .bool, i64]} {Jcu : Cont []}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {m_p : Mem 64}
    (hm_p : DfsMem hp h d rsns lvl ar ws2 R m_p)
    (hB : Js (cd, sp, false, steps, ()) m_p) (hJcu : Jcu () m_p) :
    wp Γ Q X (dfsCuExpr hp h.cur_level h.work_stk2 sp cd steps ul check_used Js Jcu) m_p := by
  dsimp only [dfsCuExpr]
  refine head_wp_jnz rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hJcu)
  refine dfs_zext <| dfs_ld_hdr (by decide) (d.hdr h).slice_max_vars hm_p <|
    dfs_jnz_ult (vb := (d.hdr h).max_vars) rfl (fun hul_mv => ?_)
      (fun _ => head_wp_jump rfl rfl hJcu)
  refine dfs_zext <| dfs_jnz_ult (vb := h.cur_level) rfl (fun _ => ?_)
    (fun _ => head_wp_jump rfl rfl hJcu)
  have hul_ws2 : ul.toNat < ws2.length :=
    Nat.lt_of_lt_of_le ((dfs_z64 ul ▸ dfs_hdr_max_vars h d ▸ hul_mv)) hb.ws2_len
  refine dfs_zext <| dfs_ld_ws2 (dfs_z64 ul) hul_ws2 hm_p <|
    dfs_jnz_ule (vb := 1#32) rfl (fun _ => head_wp_jump rfl rfl hB)
      (fun _ => head_wp_jump rfl rfl hJcu)

@[expose] public noncomputable def dfsCdExpr {V : Ty → Type} {C : List Ty → Type}
    (cd : V i64) (rsn : V i32) (Jcd : C [i64]) : Expr V C [.bool] :=
  .let_ (Op.mk (.and i32) (.var rsn, .imm 2147483648, ())) fun p1 =>
  .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p1.fst, .imm 0, ())) fun p2 =>
  .jnz (.var p2.fst)
    (.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var cd, .imm 0, ())) fun p3 =>
     .jnz (.var p3.fst)
       (.let_ (Op.mk (.sub i64) (.var cd, .imm 1, ())) fun p4 =>
        .jump Jcd (.var p4.fst, ()))
       (.jump Jcd (.var cd, ())))
    (.jump Jcd (.var cd, ()))

private theorem dfs_cd_wp {Γ : Env} {h : FullHdr} {Q : Post [.bool]} {X : XPost}
    {cd : Val i64} {rsn : Val i32} {Jcd : Cont [i64]} {m4 : Mem 64}
    (hcd_lt : cd.toNat < h.min_depth.toNat)
    (hJcd : ∀ cd', cd'.toNat < h.min_depth.toNat → Jcd (cd', ()) m4) :
    wp Γ Q X (dfsCdExpr cd rsn Jcd) m4 := by
  dsimp only [dfsCdExpr]
  refine dfs_andi <| dfs_jnz_ne (vb := 0#32) rfl (fun _ => ?_)
    (fun _ => head_wp_jump rfl rfl (hJcd cd hcd_lt))
  refine dfs_jnz_ugt (vb := 0#64) rfl (fun hpos => ?_)
    (fun _ => head_wp_jump rfl rfl (hJcd cd hcd_lt))
  exact dfs_subi <| head_wp_jump rfl rfl <| hJcd (cd - 1)
    (by rw [dfs_sub1_64 hpos]; exact Nat.lt_trans (Nat.sub_lt hpos (by decide)) hcd_lt)

@[expose] public noncomputable def dfsBodyExpr {V : Ty → Type} {C : List Ty → Type}
    (hp pRsns pMark pLvl pShrinkStk sp cd steps _cur_vars _mv clvl : V i64)
    (v u : V i32) (check_used : V .bool)
    (B : C [i64, i64, .bool, i64]) (L : C [i64, i64, i64])
    (kPush : Expr V C [.bool]) : Expr V C [.bool] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  let op32 (c : OpCode [i32, i32] [i32]) (a b : Arg V i32) := Op.mk c (a, b, ())
  .let_ (Op.mk (.zext 32 64) (.var u, ())) fun p_63 =>
  .let_ (op64 (.mul i64) (.var p_63.fst) (.imm 4)) fun p_64 =>
  .let_ (op64 (.add i64) (.var pLvl) (.var p_64.fst)) fun p_65 =>
  .load i32 (.var p_65.fst) fun ld_14 =>
  .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var u, .var v, ())) fun p_66 =>
  .jnz (.var p_66.fst)
    (.jump L (.var cd, .var sp, .var steps, ()))
    (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var ld_14, .imm 0, ())) fun p_67 =>
     .jnz (.var p_67.fst)
       (.jump L (.var cd, .var sp, .var steps, ()))
       (.let_ (Op.mk (.zext 32 64) (.var u, ())) fun p_68 =>
        .let_ (op64 (.add i64) (.var pMark) (.var p_68.fst)) fun p_69 =>
        .load i8 (.var p_69.fst) fun ld_15 =>
        .let_ (Op.mk (.trunc 32 8) (.imm 2, ())) fun p_70 =>
        .let_ (Op.mk (.zext 8 32) (.var ld_15, ())) fun p_71 =>
        .let_ (Op.mk (.zext 8 32) (.var p_70.fst, ())) fun p_72 =>
        .let_ (op32 (.and i32) (.var p_71.fst) (.var p_72.fst)) fun p_73 =>
        .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun p_74 =>
        .let_ (Op.mk (.zext 8 32) (.var p_74.fst, ())) fun p_75 =>
        .let_ (Op.mk (.cmp .ne i32 .bool rfl)
          (.var p_73.fst, .var p_75.fst, ())) fun p_76 =>
        .jnz (.var p_76.fst)
          (.jump L (.var cd, .var sp, .var steps, ()))
          (.let_ (Op.mk (.trunc 32 8) (.imm 4, ())) fun p_77 =>
           .let_ (Op.mk (.zext 8 32) (.var ld_15, ())) fun p_78 =>
           .let_ (Op.mk (.zext 8 32) (.var p_77.fst, ())) fun p_79 =>
           .let_ (op32 (.and i32) (.var p_78.fst) (.var p_79.fst)) fun p_80 =>
           .let_ (Op.mk (.trunc 32 8) (.imm 0, ())) fun p_81 =>
           .let_ (Op.mk (.zext 8 32) (.var p_81.fst, ())) fun p_82 =>
           .let_ (Op.mk (.cmp .ne i32 .bool rfl)
             (.var p_80.fst, .var p_82.fst, ())) fun p_83 =>
           .jnz (.var p_83.fst)
             (.jump B (.var cd, .var sp, .imm false, .var steps, ()))
             (.let_ (Op.mk (.zext 32 64) (.var u, ())) fun p_84 =>
              .let_ (op64 (.mul i64) (.var p_84.fst) (.imm 4)) fun p_85 =>
              .let_ (op64 (.add i64) (.var pRsns) (.var p_85.fst)) fun p_86 =>
              .load i32 (.var p_86.fst) fun ld_16 =>
              .let_ (Op.mk (.cmp .eq i32 .bool rfl)
                (.var ld_16, .imm 4294967295, ())) fun p_87 =>
              .jnz (.var p_87.fst)
                (.let_ (Op.mk (.trunc 32 8) (.imm 4, ())) fun p_88 =>
                 .call "kissat_minimize_mark" (as := [i64, i32, i8]) (bs := [])
                   (.var hp, .var u, .var p_88.fst, ()) fun _ =>
                 .jump B (.var cd, .var sp, .imm false, .var steps, ()))
                (.group (sig := [[]]) (fun _ => .cons (fun _ => kPush) .nil)
                 fun Js_2 => dfsCuExpr hp clvl pShrinkStk sp cd steps
                   ld_14 check_used B Js_2.fst)))))

private theorem dfsMinLit_step_top_cov {F_cur : List (List Nat)} {h : FullHdr}
    {vals : List (BitVec 8)} {lvl rsns trl ar wsort1 : List (BitVec 32)}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hal : h.arena_len.toNat ≤ ar.length) {mrk1 : List (BitVec 8)}
    {sp idx0 : Nat} {idxs : List Nat}
    (hstk : DfsMinStkInv h vals lvl rsns trl ar wsort1 mrk1 sp idx0 idxs true)
    (hi0_lvl : (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hw_len : 2 * h.max_vars.toNat ≤ wsort1.length) (hsp : sp < h.max_vars.toNat)
    (hsp_idxs : sp < idxs.length) (newPw : BitVec 32)
    (hpar_eq : (if (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
          0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar
        (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat) <
        2147483648 →
      (newPw &&& 0x7FFFFFFF#32).toNat = (wsort1[2 * sp + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat + 1)
    {pos : Nat} (hpos_nat : pos = (wsort1[2 * sp + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat)
    (hsz_lt : pos < if (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
        0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar
      (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat)
    (hcov_sp : DfsFrameCov h vals lvl rsns trl ar mrk1 (idxs[sp]'hsp_idxs) pos)
    (hstep :
      let q := dfsRsnLit ar
        (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32) pos
      q / 2 = (trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2 ∨
      ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
      ∃ j < idxs[sp]'hsp_idxs, (trl[j]?.getD 0#32).toNat = q ^^^ 1 ∧
        ((lvl[q / 2]?.getD 0#32).toNat = 0 ∨ (mrk1[q / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)) :
    DfsMinStkInv h vals lvl rsns trl ar (wsort1.set (2 * sp + 1) newPw) mrk1 sp idx0 idxs true := by
  refine dfsMinStkInv_step_top hstk hw_len hsp newPw fun _ => ?_
  by_cases hcsz_lt : (if (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
      0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar
      (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
        0xFFFFFFFF#32).toNat) < 2147483648
  · rw [hpar_eq hcsz_lt, ← hpos_nat]
    exact dfsFrameCov_step htr hal (hstk.bd sp hsp_idxs)
      (Nat.lt_of_le_of_lt (hstk.lvl_le_root sp hsp_idxs) hi0_lvl) hcov_sp hsz_lt hstep
  · have hcov0 := hcov_sp
    dsimp only [DfsFrameCov] at hcov0 ⊢
    rcases hcov0 with ⟨hne, hif⟩; refine ⟨hne, ?_⟩
    by_cases hbin : (rsns[(trl[idxs[sp]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
        0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
    · simp only [eq_true hbin, ↓reduceIte] at hcsz_lt
      exact False.elim (hcsz_lt (by decide))
    · simp only [eq_false hbin, ↓reduceIte] at hcsz_lt hif ⊢
      exact ⟨hif.1, hif.2.1, hif.2.2.1, Or.inl (Nat.le_of_not_lt hcsz_lt)⟩

private theorem dfs_body_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)} {mclr0 wsort0 lvl rsns ws2 ar trl : List (BitVec 32)}
    {keepSet : List Nat} {d d2 : DfsScratch} {idx0 : Nat} {root_lit : BitVec 32}
    {hp sp cd steps : Val i64} {idxs : List Nat}
    {v pos rsn lit newPw u_c0 : Val i32} {check_used : Val .bool} {m : Mem 64}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {B : Cont [i64, i64, .bool, i64]}
    {L : Cont [i64, i64, i64]} {kPush : Expr Val Cont [.bool]}
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec)
    (hb : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hrv_root : (trl[idx0]?.getD 0#32).toNat / 2 = root_lit.toNat / 2)
    (hi0_lvl : (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hno8 : ∀ w < h.cur_vars.toNat,
      (lvl[w]?.getD 0#32).toNat ≤ (lvl[root_lit.toNat / 2]?.getD 0#32).toNat →
      (mrk0[w]?.getD 0#8 &&& 8#8) = 0#8)
    (hB : ∀ r m', DfsMinBrkPost hp h vals mrk0 mclr0 wsort0 lvl rsns ws2 ar trl keepSet
      root_lit idx0 R r m' → B r m')
    (hL : ∀ n' ys m', n' < dfsMinLitMaxSteps h - steps.toNat →
      DfsMinLpInv hp h vals mrk0 mclr0 wsort0 lvl rsns ws2 ar trl keepSet idx0 R n' ys m' → L ys m')
    (hsp_lt : sp.toNat < h.max_vars.toNat) (hcd_lt : cd.toNat < h.min_depth.toNat)
    (hlt_st : steps.toNat < dfsMinLitMaxSteps h)
    (hsteps1 : (steps + 1).toNat = steps.toNat + 1)
    (hdec_n : dfsMinLitMaxSteps h - (steps + 1).toNat < dfsMinLitMaxSteps h - steps.toNat)
    (hsp_idxs : sp.toNat < idxs.length)
    (hsi : d.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet)
    (hsi_p : d2.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet) (hmrk_d2 : d2.mrk = d.mrk)
    (hd2_ws : d2.wsort = d.wsort.set (2 * sp.toNat + 1) newPw)
    (hstk : DfsMinStkInv h vals lvl rsns trl ar d.wsort d.mrk sp.toNat idx0 idxs true)
    (hstk2_drop : DfsMinStkInv h vals lvl rsns trl ar d2.wsort d2.mrk sp.toNat idx0 idxs false)
    (hv_nat : v.toNat = (trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2)
    (hpos_nat : pos.toNat = (d.wsort[2 * sp.toNat + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat)
    (hpar_eq : (if (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar
        (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat) <
        2147483648 →
      (newPw &&& 0x7FFFFFFF#32).toNat =
        (d.wsort[2 * sp.toNat + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat + 1)
    (hsz_lt : pos.toNat < if (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD
        0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then 1 else
        arenaClauseSize ar (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD
          0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat)
    (hrsn_eq : rsn = rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
      0xFFFFFFFF#32)
    (hcov_sp : DfsFrameCov h vals lvl rsns trl ar d.mrk (idxs[sp.toNat]'hsp_idxs) pos.toNat)
    (hlit_eq : lit.toNat = dfsRsnLit ar rsn pos.toNat) (hu_eq_lit : u_c0 = lit >>> (1 : Nat))
    (hu_cv : (lit >>> (1 : Nat)).toNat < h.cur_vars.toNat)
    (hm : DfsMem hp h d2 rsns lvl ar ws2 R m)
    (hkPush : ∀ u_idx (_hu_idx_lt : u_idx < idxs[sp.toNat]'hsp_idxs)
      (_hu_idx_eq : (trl[u_idx]?.getD 0#32).toNat = lit.toNat ^^^ 1)
      (_hu_bd_lt : (lit >>> (1 : Nat)).toNat < h.cur_vars.toNat)
      (_hu_nat_idx : (lit >>> (1 : Nat)).toNat = (trl[u_idx]?.getD 0#32).toNat / 2)
      (_hu_lvl_root : (lvl[(trl[u_idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
        (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
      (_hno8_u : (d.mrk[(lit >>> (1 : Nat)).toNat]?.getD 0#8 &&& 8#8) = 0#8)
      (_hmu2 : (d.mrk[(lit >>> (1 : Nat)).toNat]?.getD 0#8 &&& 2#8) = 0#8)
      (_hmu4 : (d.mrk[(lit >>> (1 : Nat)).toNat]?.getD 0#8 &&& 4#8) = 0#8)
      (_hrsn_u_ne : rsns[(lit >>> (1 : Nat)).toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32),
      wp Γ Q X kPush m) :
    wp Γ Q X (dfsBodyExpr hp h.reason h.mark h.level h.work_stk2 sp cd
      (steps + 1) h.cur_vars h.max_vars h.cur_level v u_c0 check_used B L kPush) m := by
  subst hu_eq_lit
  let maxSteps := dfsMinLitMaxSteps h
  have hu_mv : (lit >>> (1 : Nat)).toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hu_cv hb.cv_le
  have hu_lvl_len : (lit >>> (1 : Nat)).toNat < lvl.length := Nat.lt_of_lt_of_le hu_mv hb.lvl_len
  have hu_mrk_len : (lit >>> (1 : Nat)).toNat < d2.mrk.length :=
    Nat.lt_of_lt_of_le hu_mv (hsi_p.mrk_len.symm ▸ hb.mrk_len)
  have hu_rsns_len : (lit >>> (1 : Nat)).toNat < rsns.length := Nat.lt_of_lt_of_le hu_mv hb.rsns_len
  let mu := d2.mrk[(lit >>> (1 : Nat)).toNat]'hu_mrk_len
  have hmu_eq : mu = d.mrk[(lit >>> (1 : Nat)).toNat]?.getD 0#8 := by
    rw [List.getElem?_eq_getElem (hmrk_d2 ▸ hu_mrk_len), Option.getD_some]
    dsimp only [mu]; simp only [hmrk_d2]
  have hq_lit : dfsRsnLit ar rsn pos.toNat = lit.toNat := hlit_eq.symm
  dsimp only [dfsRsnLit] at hq_lit
  dsimp only [dfsBodyExpr]
  refine dfs_zext <| dfs_ld_lvl (dfs_z64 _) hu_lvl_len hm <|
    dfs_jnz_eq (vb := v) rfl (fun heq_uv => ?_) (fun hne_uv => ?_)
  · have heq_var : lit.toNat / 2 = (trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2 := by
      rw [← hv_nat, ← dfs_shr1_32, heq_uv]
    exact head_wp_jump rfl rfl <| hL (maxSteps - (steps + 1).toNat) (cd, sp, steps + 1, ()) m hdec_n
      ⟨hsp_lt, hcd_lt, hsteps1 ▸ Nat.succ_le_of_lt hlt_st, rfl, d2, idxs, hsi_p, hm, by
        rw [hd2_ws, hmrk_d2]
        exact dfsMinLitDfs_ok_res htr hb.ar_len hstk hi0_lvl
          (hsi.wsort_len.symm ▸ hb.wsort_len) hsp_lt hsp_idxs newPw hpar_eq (hpos_nat ▸ hsz_lt)
          (u_idx := 0) (by
            dsimp only [dfsRsnLit]; rw [← hpos_nat, ← hrsn_eq, hq_lit]; exact Or.inl heq_var)⟩
  · have hu_neq : lit.toNat / 2 ≠ (trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2 := by
      rw [← hv_nat]; intro heq; exact hne_uv (BitVec.eq_of_toNat_eq ((dfs_shr1_32 lit).trans heq))
    refine dfs_jnz_eq (vb := 0#32) rfl (fun hlvl0 => ?_) (fun hlvl_ne => ?_)
    · have hl0_q : (lvl[dfsRsnLit ar (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat /
          2]?.getD 0xFFFFFFFF#32) pos.toNat / 2]?.getD 0#32).toNat = 0 := by
        dsimp only [dfsRsnLit]; rw [← hrsn_eq, hq_lit, ← dfs_shr1_32,
          List.getElem?_eq_getElem hu_lvl_len, Option.getD_some]
        exact congrArg BitVec.toNat hlvl0
      have hfl0 := dfsFrameCov_lvl0_falsified htr hb.ar_len (hstk.bd sp.toNat hsp_idxs)
        (Nat.lt_of_le_of_lt (hstk.lvl_le_root sp.toNat hsp_idxs) hi0_lvl) hcov_sp hsz_lt
        (by dsimp only [dfsRsnLit]; rw [← hrsn_eq, hq_lit]; exact hu_neq) hl0_q
      exact head_wp_jump rfl rfl <| hL (maxSteps - (steps + 1).toNat) (cd, sp, steps + 1, ()) m
        hdec_n ⟨hsp_lt, hcd_lt, hsteps1 ▸ Nat.succ_le_of_lt hlt_st, rfl, d2, idxs, hsi_p, hm, by
          rw [hd2_ws, hmrk_d2]
          exact dfsMinLit_step_top_cov htr hb.ar_len hstk hi0_lvl
            (hsi.wsort_len.symm ▸ hb.wsort_len) hsp_lt hsp_idxs newPw hpar_eq hpos_nat hsz_lt
            hcov_sp (Or.inr (Or.inl hfl0))⟩
    · have hlv_nz : (lvl[dfsRsnLit ar (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat /
          2]?.getD 0xFFFFFFFF#32) pos.toNat / 2]?.getD 0#32).toNat ≠ 0 := by
        dsimp only [dfsRsnLit]; rw [← hrsn_eq, hq_lit, ← dfs_shr1_32,
          List.getElem?_eq_getElem hu_lvl_len, Option.getD_some]
        exact fun h0 => hlvl_ne (BitVec.eq_of_toNat_eq h0)
      have hfc := dfsFrameCov_edge_exists htr hb.ar_len (hstk.bd sp.toNat hsp_idxs)
        (Nat.lt_of_le_of_lt (hstk.lvl_le_root sp.toNat hsp_idxs) hi0_lvl) hcov_sp hsz_lt
        (by dsimp only [dfsRsnLit]; rw [← hrsn_eq, hq_lit]; exact hu_neq) hlv_nz
      dsimp only [dfsRsnLit] at hfc; rw [← hrsn_eq, hq_lit] at hfc
      obtain ⟨hu_lt2, u_idx, hu_idx_lt, hu_idx_eq, hu_lvl_le⟩ := hfc
      have hu_bd_lt : (lit >>> (1 : Nat)).toNat < h.cur_vars.toNat :=
        (dfs_shr1_32 lit).symm ▸ Nat.div_lt_of_lt_mul hu_lt2
      obtain ⟨hu_nat_idx, hu_lvl_root, hno8_u⟩ := dfsMinLit_leaf_pre hsi hstk hsp_idxs
        hu_idx_eq hu_lvl_le hu_bd_lt hno8 hrv_root
      refine dfs_zext <| dfs_ld_mrk (dfs_z64 _) hu_mrk_len hm <|
        dfs_jnz_bit8 (fun hmu_is2 => ?_) (fun hmu_n2 => ?_)
      · exact head_wp_jump rfl rfl <| hL (maxSteps - (steps + 1).toNat) (cd, sp, steps + 1, ()) m
          hdec_n ⟨hsp_lt, hcd_lt, hsteps1 ▸ Nat.succ_le_of_lt hlt_st, rfl, d2, idxs, hsi_p, hm, by
            rw [hd2_ws, hmrk_d2]
            refine dfsMinLit_step_top_cov htr hb.ar_len hstk hi0_lvl
              (hsi.wsort_len.symm ▸ hb.wsort_len) hsp_lt hsp_idxs newPw hpar_eq hpos_nat hsz_lt
              hcov_sp (Or.inr (Or.inr ⟨u_idx, hu_idx_lt,
                by dsimp only [dfsRsnLit]; rw [← hrsn_eq, hq_lit]; exact hu_idx_eq, Or.inr ?_⟩))
            dsimp only [dfsRsnLit]; rw [← hrsn_eq, hq_lit, ← dfs_shr1_32, ← hmu_eq]; exact hmu_is2⟩
      · refine dfs_jnz_bit8 (fun _ => head_wp_jump rfl rfl <|
            hB (cd, sp, false, steps + 1, ()) m ⟨d2, hsi_p, hm, ⟨hsp_lt, idxs, hstk2_drop⟩⟩)
          (fun hmu_n4 => ?_)
        refine dfs_zext <| dfs_ld_rsns (dfs_z64 _) hu_rsns_len hm <|
          dfs_jnz_eq (vb := 0xFFFFFFFF#32) rfl (fun _ => ?_) (fun hrsn_ne => ?_)
        · refine head_wp_trunc rfl (by decide) <| head_wp_call rfl ?_
          apply hMm
          exact dfsMinLitDfs_poison_leaf hb htr hsi_p hstk2_drop hsp_idxs hu_idx_lt hu_nat_idx
            hu_bd_lt (u_bv := lit >>> (1 : Nat)) (hmrk_d2 ▸ hno8_u) (hmrk_d2 ▸ hmu_eq ▸ hmu_n2)
            (hmrk_d2 ▸ hmu_eq ▸ hmu_n4) hm fun d4 m4 _ _ hsi4 hm4 hstk4 =>
            head_wp_jump rfl rfl <| hB (cd, sp, false, steps + 1, ()) m4
              ⟨d4, hsi4, hm4, ⟨hsp_lt, idxs, hstk4⟩⟩
        · have hrsn_u_ne : rsns[(lit >>> (1 : Nat)).toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
            rw [List.getElem?_eq_getElem hu_rsns_len, Option.getD_some]; exact hrsn_ne
          refine wp_join0 (fun m_cu => m = m_cu) (fun _ _ hm_eq => by
            subst hm_eq; rw [Blocks.get_here]
            exact hkPush u_idx hu_idx_lt hu_idx_eq hu_bd_lt hu_nat_idx hu_lvl_root hno8_u
              (hmu_eq ▸ hmu_n2) (hmu_eq ▸ hmu_n4) hrsn_u_ne) ?_
          intro Jcu hJcu
          exact dfs_cu_wp (hb := hb) hm
            (hB (cd, sp, false, steps + 1, ()) m ⟨d2, hsi_p, hm, ⟨hsp_lt, idxs, hstk2_drop⟩⟩)
            (hJcu m rfl)

@[expose] public noncomputable def dfsBigPushExpr {V : Ty → Type} {C : List Ty → Type}
    (pWsort sp cd steps mv mdepth : V i64) (u : V i32)
    (B : C [i64, i64, .bool, i64]) (L : C [i64, i64, i64]) : Expr V C [.bool] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .let_ (op64 (.add i64) (.var cd) (.imm 1)) fun cd1 =>
  .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var cd1.fst, .var mdepth, ())) fun c_cd =>
  .jnz (.var c_cd.fst)
    (.jump B (.var cd, .var sp, .imm false, .var steps, ()))
    (.let_ (op64 (.add i64) (.var sp) (.imm 1)) fun sp1 =>
     .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var sp1.fst, .var mv, ())) fun c_sp =>
     .jnz (.var c_sp.fst)
       (.jump B (.var cd, .var sp, .imm false, .var steps, ()))
       (.let_ (op64 (.add i64) (.var cd) (.imm 1)) fun cd2 =>
        .let_ (op64 (.add i64) (.var sp) (.imm 1)) fun sp2 =>
        .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun a1 =>
        .let_ (op64 (.shl i64) (.var sp2.fst) (.var a1.fst)) fun a2 =>
        .let_ (op64 (.mul i64) (.var a2.fst) (.imm 4)) fun a3 =>
        .let_ (op64 (.add i64) (.var pWsort) (.var a3.fst)) fun a4 =>
        .store (.var u) (.var a4.fst)
          (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun b1 =>
           .let_ (op64 (.shl i64) (.var sp2.fst) (.var b1.fst)) fun b2 =>
           .let_ (op64 (.add i64) (.var b2.fst) (.imm 1)) fun b3 =>
           .let_ (op64 (.mul i64) (.var b3.fst) (.imm 4)) fun b4 =>
           .let_ (op64 (.add i64) (.var pWsort) (.var b4.fst)) fun b5 =>
           .store (t := i32) (.imm 2147483648) (.var b5.fst)
             (.jump L (.var cd2.fst, .var sp2.fst, .var steps, ())))))

private theorem dfs_big_push_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)} {mclr0 wsort0 lvl rsns ws2 ar trl : List (BitVec 32)}
    {keepSet : List Nat} {d d2 : DfsScratch} {idx0 u_idx : Nat} {root_lit : BitVec 32}
    {hp sp cd steps : Val i64} {idxs : List Nat} {pos rsn newPw lit : Val i32}
    {m' : Mem 64} {R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost}
    {B : Cont [i64, i64, .bool, i64]} {L : Cont [i64, i64, i64]}
    (hb : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hi0_lvl : (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hB : ∀ r m', DfsMinBrkPost hp h vals mrk0 mclr0 wsort0 lvl rsns ws2 ar trl keepSet
      root_lit idx0 R r m' → B r m')
    (hL : ∀ n' ys m', n' < dfsMinLitMaxSteps h - steps.toNat →
      DfsMinLpInv hp h vals mrk0 mclr0 wsort0 lvl rsns ws2 ar trl keepSet idx0 R n' ys m' → L ys m')
    (hsp_lt : sp.toNat < h.max_vars.toNat) (hcd_lt : cd.toNat < h.min_depth.toNat)
    (hlt_st : steps.toNat < dfsMinLitMaxSteps h)
    (hsteps1 : (steps + 1).toNat = steps.toNat + 1)
    (hdec_n : dfsMinLitMaxSteps h - (steps + 1).toNat < dfsMinLitMaxSteps h - steps.toNat)
    (hsp_idxs : sp.toNat < idxs.length)
    (hsi : d.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet)
    (hsi_p : d2.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet)
    (hd2_eq : d2 = { d with wsort := d.wsort.set (2 * sp.toNat + 1) newPw })
    (hstk : DfsMinStkInv h vals lvl rsns trl ar d.wsort d.mrk sp.toNat idx0 idxs true)
    (hstk2_drop : DfsMinStkInv h vals lvl rsns trl ar d2.wsort d2.mrk sp.toNat idx0 idxs false)
    (hpos_nat : pos.toNat = (d.wsort[2 * sp.toNat + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat)
    (hpar_eq : (if (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar
        (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat) <
        2147483648 →
      (newPw &&& 0x7FFFFFFF#32).toNat =
        (d.wsort[2 * sp.toNat + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat + 1)
    (hsz_lt : pos.toNat < if (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD
        0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then 1 else
        arenaClauseSize ar (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD
          0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat)
    (hrsn_eq : rsn = rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
      0xFFFFFFFF#32)
    (hlit_eq : lit.toNat = dfsRsnLit ar rsn pos.toNat)
    (hu_idx_lt : u_idx < idxs[sp.toNat]'hsp_idxs)
    (hu_idx_eq : (trl[u_idx]?.getD 0#32).toNat = lit.toNat ^^^ 1)
    (hu_bd_lt : (lit >>> (1 : Nat)).toNat < h.cur_vars.toNat)
    (hu_nat_idx : (lit >>> (1 : Nat)).toNat = (trl[u_idx]?.getD 0#32).toNat / 2)
    (hu_lvl_root : (lvl[(trl[u_idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
      (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hno8_u : (d.mrk[(lit >>> (1 : Nat)).toNat]?.getD 0#8 &&& 8#8) = 0#8)
    (hmu2 : (d.mrk[(lit >>> (1 : Nat)).toNat]?.getD 0#8 &&& 2#8) = 0#8)
    (hmu4 : (d.mrk[(lit >>> (1 : Nat)).toNat]?.getD 0#8 &&& 4#8) = 0#8)
    (hrsn_u_ne : rsns[(lit >>> (1 : Nat)).toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hm2 : DfsMem hp h d2 rsns lvl ar ws2 R m') :
    wp Γ Q X (dfsBigPushExpr h.wsort sp cd (steps + 1) h.max_vars h.min_depth
      (lit >>> (1 : Nat)) B L) m' := by
  let maxSteps := dfsMinLitMaxSteps h
  have hcd1_nat : (cd + 1).toNat = cd.toNat + 1 :=
    dfs_add1_64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hcd_lt) h.min_depth.isLt)
  have hsp1_nat : (sp + 1).toNat = sp.toNat + 1 :=
    dfs_add1_64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hsp_lt) h.max_vars.isLt)
  dsimp only [dfsBigPushExpr]
  refine dfs_addi <| dfs_jnz_uge (vb := h.min_depth) rfl
    (fun _ => head_wp_jump rfl rfl <|
      hB (cd, sp, false, steps + 1, ()) m' ⟨d2, hsi_p, hm2, hsp_lt, idxs, hstk2_drop⟩)
    (fun hcd1_ult => ?_)
  refine dfs_addi <| dfs_jnz_uge (vb := h.max_vars) rfl
    (fun _ => head_wp_jump rfl rfl <|
      hB (cd, sp, false, steps + 1, ()) m' ⟨d2, hsi_p, hm2, hsp_lt, idxs, hstk2_drop⟩)
    (fun hsp1_ult => ?_)
  have hcd1_lt : cd.toNat + 1 < h.min_depth.toNat := hcd1_nat ▸ hcd1_ult
  have hsp1_lt : sp.toNat + 1 < h.max_vars.toNat := hsp1_nat ▸ hsp1_ult
  have h2sp1_lt : 2 * (sp.toNat + 1) + 1 < d2.wsort.length :=
    dfs_2x1_lt hsp1_lt (hsi_p.wsort_len.symm ▸ hb.wsort_len)
  have h2sp1_ev_n : ((sp + 1) <<< (1 : Nat)).toNat = 2 * (sp.toNat + 1) := by
    rw [dfs_shl1_64 (by
      rw [hsp1_nat]; exact Nat.lt_trans (Nat.lt_succ_self _)
        (dfs_lt31_2x (Nat.lt_trans hsp1_lt hb.mv_lt))), hsp1_nat]
  have h2sp1_od_n : ((sp + 1) <<< (1 : Nat) + 1).toNat = 2 * (sp.toNat + 1) + 1 := by
    rw [dfs_shl1_add1_64 (by rw [hsp1_nat]; exact dfs_lt31_2x (Nat.lt_trans hsp1_lt hb.mv_lt)),
      hsp1_nat]
  refine dfs_addi <| dfs_addi <| dfs_shl1 <|
    dfs_st_wsort rfl h2sp1_ev_n (Nat.lt_trans (Nat.lt_succ_self _) h2sp1_lt) hm2 fun m1 hm1 =>
    dfs_shl1 <| dfs_addi <|
    dfs_st_wsort (val := 0x80000000#32) rfl h2sp1_od_n (List.length_set.symm ▸ h2sp1_lt) hm1
      fun m2 hm2' => ?_
  obtain ⟨hsi3, hstk3⟩ := dfsMinLit_push_stk hb htr hsi hstk hi0_lvl hsp_idxs hsp1_lt hpar_eq
    m8_bv32_mask31_hi_eq0 hpos_nat hsz_lt hu_bd_lt hu_idx_lt hu_idx_eq hu_nat_idx hu_lvl_root
    hno8_u hmu2 hmu4 hrsn_u_ne hrsn_eq hlit_eq
  subst hd2_eq
  exact head_wp_jump rfl rfl <| hL (maxSteps - (steps + 1).toNat) (cd + 1, sp + 1, steps + 1, ()) m2
    hdec_n ⟨hsp1_nat.symm ▸ hsp1_lt, hcd1_nat.symm ▸ hcd1_lt, hsteps1 ▸ Nat.succ_le_of_lt hlt_st,
      rfl, _, idxs ++ [u_idx], hsi3, hm2', hsp1_nat.symm ▸ hstk3⟩

/-! ## 3. Shared Pop WP & Binary-Reason Step (`dfsBinExpr`, `dfs_bin_wp`) -/

@[expose] public noncomputable def dfsBigPopExpr {V : Ty → Type} {C : List Ty → Type}
    (hp sp cd steps : V i64) (v pword : V i32)
    (B : C [i64, i64, .bool, i64]) (L : C [i64, i64, i64]) : Expr V C [.bool] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var sp, .imm 0, ())) fun c_z =>
  .jnz (.var c_z.fst)
    (.jump B (.var cd, .var sp, .imm true, .var steps, ()))
    (.let_ (Op.mk (.trunc 32 8) (.imm 2, ())) fun t2 =>
     .call "kissat_minimize_mark" (as := [i64, i32, i8]) (bs := [])
       (.var hp, .var v, .var t2.fst, ()) fun _ =>
     .group (sig := [[i64]]) (fun _Js => .cons (fun cd' =>
       .let_ (op64 (.sub i64) (.var sp) (.imm 1)) fun spm1 =>
       .jump L (.var cd'.fst, .var spm1.fst, .var steps, ())) .nil)
       fun Js => dfsCdExpr cd pword Js.fst)

private theorem dfs_pop_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)} {mclr0 wsort0 lvl rsns ws2 ar trl : List (BitVec 32)}
    {keepSet : List Nat} {d : DfsScratch} {idx0 : Nat} {root_lit : BitVec 32}
    {hp sp cd steps : Val i64} {idxs : List Nat} {v pword pos rsn : Val i32}
    {m' : Mem 64} {R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost}
    {B : Cont [i64, i64, .bool, i64]} {L : Cont [i64, i64, i64]}
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec)
    (hb : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hrv_root : (trl[idx0]?.getD 0#32).toNat / 2 = root_lit.toNat / 2)
    (hi0_lvl : (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hB : ∀ r m', DfsMinBrkPost hp h vals mrk0 mclr0 wsort0 lvl rsns ws2 ar trl keepSet
      root_lit idx0 R r m' → B r m')
    (hL : ∀ n' ys m', n' < dfsMinLitMaxSteps h - steps.toNat →
      DfsMinLpInv hp h vals mrk0 mclr0 wsort0 lvl rsns ws2 ar trl keepSet idx0 R n' ys m' → L ys m')
    (hsp_lt : sp.toNat < h.max_vars.toNat) (hcd_lt : cd.toNat < h.min_depth.toNat)
    (hlt_st : steps.toNat < dfsMinLitMaxSteps h)
    (hsteps1 : (steps + 1).toNat = steps.toNat + 1)
    (hdec_n : dfsMinLitMaxSteps h - (steps + 1).toNat < dfsMinLitMaxSteps h - steps.toNat)
    (hsp_idxs : sp.toNat < idxs.length)
    (hsi : d.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet)
    (hstk : DfsMinStkInv h vals lvl rsns trl ar d.wsort d.mrk sp.toNat idx0 idxs true)
    (hv_nat : v.toNat = (trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2)
    (hv_lt : v.toNat < h.cur_vars.toNat)
    (hpos_nat : pos.toNat = (d.wsort[2 * sp.toNat + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat)
    (hpos_pw : pos = pword &&& 0x7FFFFFFF#32)
    (hrsn_eq : rsn = rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
      0xFFFFFFFF#32)
    (hcov_sp : DfsFrameCov h vals lvl rsns trl ar d.mrk (idxs[sp.toNat]'hsp_idxs) pos.toNat)
    (hlim_le : (if (rsn &&& 0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar rsn.toNat) ≤
      pos.toNat)
    (hm' : DfsMem hp h d rsns lvl ar ws2 R m') :
    wp Γ Q X (dfsBigPopExpr hp sp cd (steps + 1) v pword B L) m' := by
  let maxSteps := dfsMinLitMaxSteps h
  dsimp only [dfsBigPopExpr]
  refine dfs_jnz_eq (vb := 0#64) rfl (fun hsp0_bv => ?_) (fun hsp_ne => ?_)
  · have hsp0 : sp.toNat = 0 := congrArg BitVec.toNat hsp0_bv
    have h0_lt : 0 < idxs.length := hstk.len.symm ▸ Nat.succ_pos _
    have hi0_eq_w : idxs[sp.toNat]'hsp_idxs = idx0 := by
      have he := hstk.idx0_eq; rw [List.getElem?_eq_getElem h0_lt] at he
      exact (show idxs[sp.toNat]'hsp_idxs = idxs[0]'h0_lt by simp only [hsp0]).trans
        (Option.some.inj he)
    simp only [hi0_eq_w] at hcov_sp hrsn_eq
    exact head_wp_jump rfl rfl <| hB (cd, sp, true, steps + 1, ()) m'
      ⟨d, hsi, hm', idxs, pos.toNat, hsp0 ▸ hstk, hsp0, by rw [hpos_nat, hsp0],
        by simp only [← hrv_root, ← hrsn_eq]; exact hlim_le, hcov_sp⟩
  · have hsp_gt0 : 0 < sp.toNat := Nat.pos_of_ne_zero fun h0 => hsp_ne (BitVec.eq_of_toNat_eq h0)
    refine head_wp_trunc rfl (by decide) <| head_wp_call rfl ?_
    apply hMm
    refine dfsMinLitDfs_pop_state hb htr hsi hstk hsp_gt0 hsp_idxs hi0_lvl hv_nat hv_lt
      (lim := pos.toNat) (hpos_pw ▸ m8_bv32_and_mask31_lt pword) (hrsn_eq ▸ hlim_le)
      hcov_sp hm' fun d4 m4 _ _ hsi4 hstk4 hm4 => ?_
    refine wp_join_state1 (t := i64) (α := BitVec 64) id
      (fun cd' m_cd => cd'.toNat < h.min_depth.toNat ∧ m4 = m_cd)
      (fun _ cd' _ ⟨hcd', hm_eq⟩ => by
        subst hm_eq; rw [Blocks.get_here]
        have hsp_m1 : (sp - 1).toNat = sp.toNat - 1 := dfs_sub1_64 hsp_gt0
        exact dfs_subi <| head_wp_jump rfl rfl <|
          hL (maxSteps - (steps + 1).toNat) (cd', sp - 1, steps + 1, ()) m4 hdec_n
            ⟨hsp_m1.symm ▸ Nat.lt_trans (Nat.sub_lt hsp_gt0 (by decide)) hsp_lt, hcd',
              hsteps1 ▸ Nat.succ_le_of_lt hlt_st, rfl, d4, idxs.take sp.toNat, hsi4, hm4,
              hsp_m1.symm ▸ hstk4⟩) ?_
    intro Jcd hJcd
    exact dfs_cd_wp hcd_lt fun cd' hcd' => hJcd cd' m4 ⟨hcd', rfl⟩

@[expose] public noncomputable def dfsBinExpr {V : Ty → Type} {C : List Ty → Type}
    (hp pRsns pMark pLvl pWsort pShrinkStk sp cd steps cur_vars mv clvl mdepth : V i64)
    (v pword pos rsn : V i32) (check_used : V .bool)
    (B : C [i64, i64, .bool, i64]) (L : C [i64, i64, i64]) : Expr V C [.bool] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  let op32 (c : OpCode [i32, i32] [i32]) (a b : Arg V i32) := Op.mk c (a, b, ())
  .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var pos, .imm 0, ())) fun p_52 =>
  .jnz (.var p_52.fst)
    (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p_53 =>
     .let_ (op64 (.shl i64) (.var sp) (.var p_53.fst)) fun p_54 =>
     .let_ (op64 (.add i64) (.var p_54.fst) (.imm 1)) fun p_55 =>
     .let_ (op64 (.mul i64) (.var p_55.fst) (.imm 4)) fun p_56 =>
     .let_ (op64 (.add i64) (.var pWsort) (.var p_56.fst)) fun p_57 =>
     .let_ (op32 (.or i32) (.var pword) (.imm 1)) fun p_58 =>
     .store (.var p_58.fst) (.var p_57.fst)
       (.let_ (op32 (.and i32) (.var rsn) (.imm 2147483647)) fun p_59 =>
        .let_ (Op.mk (.lshr i32) (.var p_59.fst, .imm 1, ())) fun p_60 =>
        .let_ (Op.mk (.zext 32 64) (.var p_60.fst, ())) fun p_61 =>
        .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var p_61.fst, .var cur_vars, ())) fun p_62 =>
        .jnz (.var p_62.fst)
          (.jump B (.var cd, .var sp, .imm false, .var steps, ()))
          (dfsBodyExpr hp pRsns pMark pLvl pShrinkStk sp cd steps cur_vars mv clvl
            v p_60.fst check_used B L
            (.let_ (Op.mk (.zext 32 64) (.var p_60.fst, ())) fun p_u64 =>
             .let_ (op64 (.mul i64) (.var p_u64.fst) (.imm 4)) fun p_uoff =>
             .let_ (op64 (.add i64) (.var pRsns) (.var p_uoff.fst)) fun p_uaddr =>
             .load i32 (.var p_uaddr.fst) fun rsn_u =>
             .let_ (op32 (.and i32) (.var rsn_u) (.imm 2147483648)) fun p_ub =>
             .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var p_ub.fst, .imm 0, ())) fun p_ub0 =>
             .jnz (.var p_ub0.fst)
               (dfsBigPushExpr pWsort sp cd steps mv mdepth p_60.fst B L)
               (.let_ (op64 (.add i64) (.var sp) (.imm 1)) fun p_89 =>
                .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var p_89.fst, .var mv, ())) fun p =>
                .jnz (.var p.fst)
                  (.jump B (.var cd, .var sp, .imm false, .var steps, ()))
                  (.let_ (op64 (.add i64) (.var sp) (.imm 1)) fun p =>
                   .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p_90 =>
                   .let_ (op64 (.shl i64) (.var p.fst) (.var p_90.fst)) fun p_91 =>
                   .let_ (op64 (.mul i64) (.var p_91.fst) (.imm 4)) fun p_92 =>
                   .let_ (op64 (.add i64) (.var pWsort) (.var p_92.fst)) fun p_93 =>
                   .store (.var p_60.fst) (.var p_93.fst)
                     (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p_94 =>
                      .let_ (op64 (.shl i64) (.var p.fst) (.var p_94.fst)) fun p_95 =>
                      .let_ (op64 (.add i64) (.var p_95.fst) (.imm 1)) fun p_96 =>
                      .let_ (op64 (.mul i64) (.var p_96.fst) (.imm 4)) fun p_97 =>
                      .let_ (op64 (.add i64) (.var pWsort) (.var p_97.fst)) fun p_98 =>
                      .store (t := i32) (.imm 0) (.var p_98.fst)
                        (.jump L (.var cd, .var p.fst, .var steps, ())))))))))
    (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var sp, .imm 0, ())) fun p_53 =>
     .jnz (.var p_53.fst)
       (.jump B (.var cd, .var sp, .imm true, .var steps, ()))
       (.let_ (Op.mk (.trunc 32 8) (.imm 2, ())) fun p_54 =>
        .call "kissat_minimize_mark" (as := [i64, i32, i8]) (bs := [])
          (.var hp, .var v, .var p_54.fst, ()) fun _ =>
        .group (sig := [[i64]]) (fun _Js => .cons (fun cd' =>
          .let_ (op64 (.sub i64) (.var sp) (.imm 1)) fun p_55 =>
          .jump L (.var cd'.fst, .var p_55.fst, .var steps, ())) .nil)
          fun Js => dfsCdExpr cd pword Js.fst))

public theorem dfs_bin_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)} {mclr0 wsort0 lvl rsns ws2 ar trl : List (BitVec 32)}
    {keepSet : List Nat} {d : DfsScratch} {idx0 : Nat} {root_lit : BitVec 32}
    {hp sp cd steps : Val i64} {idxs : List Nat} {v pword pos rsn : Val i32}
    {check_used : Val .bool} {m' : Mem 64}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost}
    {B : Cont [i64, i64, .bool, i64]} {L : Cont [i64, i64, i64]}
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec)
    (hb : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hrv_root : (trl[idx0]?.getD 0#32).toNat / 2 = root_lit.toNat / 2)
    (hi0_lvl : (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hno8 : ∀ w < h.cur_vars.toNat,
      (lvl[w]?.getD 0#32).toNat ≤ (lvl[root_lit.toNat / 2]?.getD 0#32).toNat →
      (mrk0[w]?.getD 0#8 &&& 8#8) = 0#8)
    (hB : ∀ r m', DfsMinBrkPost hp h vals mrk0 mclr0 wsort0 lvl rsns ws2 ar trl keepSet
      root_lit idx0 R r m' → B r m')
    (hL : ∀ n' ys m', n' < dfsMinLitMaxSteps h - steps.toNat →
      DfsMinLpInv hp h vals mrk0 mclr0 wsort0 lvl rsns ws2 ar trl keepSet idx0 R n' ys m' → L ys m')
    (hsp_lt : sp.toNat < h.max_vars.toNat) (hcd_lt : cd.toNat < h.min_depth.toNat)
    (hlt_st : steps.toNat < dfsMinLitMaxSteps h)
    (hsteps1 : (steps + 1).toNat = steps.toNat + 1)
    (hdec_n : dfsMinLitMaxSteps h - (steps + 1).toNat < dfsMinLitMaxSteps h - steps.toNat)
    (hsp_idxs : sp.toNat < idxs.length)
    (hsi : d.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet)
    (hstk : DfsMinStkInv h vals lvl rsns trl ar d.wsort d.mrk sp.toNat idx0 idxs true)
    (hv_nat : v.toNat = (trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2)
    (hv_lt : v.toNat < h.cur_vars.toNat)
    (hpos_nat : pos.toNat = (d.wsort[2 * sp.toNat + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat)
    (_hpos_pw : pos = pword &&& 0x7FFFFFFF#32)
    (hrsn_eq : rsn = rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
      0xFFFFFFFF#32)
    (hcov_sp : DfsFrameCov h vals lvl rsns trl ar d.mrk (idxs[sp.toNat]'hsp_idxs) pos.toNat)
    (hbin' : (rsn &&& 0x80000000#32) ≠ 0#32)
    (hm' : DfsMem hp h d rsns lvl ar ws2 R m') :
    wp Γ Q X (dfsBinExpr hp h.reason h.mark h.level h.wsort h.work_stk2 sp cd
      (steps + 1) h.cur_vars h.max_vars h.cur_level h.min_depth v pword pos rsn
      check_used B L) m' := by
  let maxSteps := dfsMinLitMaxSteps h
  have h2sp1_lt : 2 * sp.toNat + 1 < d.wsort.length :=
    dfs_2x1_lt hsp_lt (hsi.wsort_len.symm ▸ hb.wsort_len)
  have h2sp1_n : (sp <<< (1 : Nat) + 1).toNat = 2 * sp.toNat + 1 :=
    dfs_shl1_add1_64 (dfs_lt31_2x (Nat.lt_trans hsp_lt hb.mv_lt))
  dsimp only [dfsBinExpr]
  refine dfs_jnz_eq (vb := 0#32) rfl (fun hpos_bv => ?_) (fun hpos_ne => ?_)
  · have hpos_0 : pos.toNat = 0 := congrArg BitVec.toNat hpos_bv
    have hpos_pw0 : (pword &&& 0x7FFFFFFF#32) = 0#32 := _hpos_pw ▸ hpos_bv
    have hsz_lt : pos.toNat < if (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD
        0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then 1 else
        arenaClauseSize ar (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD
          0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat := by
      simp only [← hrsn_eq, eq_true hbin', ↓reduceIte, hpos_0]; decide
    let d2 : DfsScratch := { d with wsort := d.wsort.set (2 * sp.toNat + 1) (pword ||| 1#32) }
    have hw2_len : d2.wsort.length = wsort0.length := List.length_set.trans hsi.wsort_len
    have hsi_p := minMarkPost_with_wsort hsi hw2_len
    let lit := rsn &&& 0x7FFFFFFF#32
    have hlit_eq : lit.toNat = dfsRsnLit ar rsn pos.toNat := by
      dsimp only [dfsRsnLit, lit]; simp only [eq_true hbin', ↓reduceIte]
    refine dfs_shl1 <| dfs_addi <| dfs_idx4 <| dfs_ori <|
      dfs_st_wsort_ptr rfl h2sp1_n h2sp1_lt hm' fun m2 hm2 =>
      dfs_andi <| dfs_lshr1 <| dfs_zext <|
      dfs_jnz_uge (vb := h.cur_vars) rfl (fun hu_ge_bv => ?_) (fun hu_lt_bv => ?_)
    · exfalso
      have hu_lt_2v : lit.toNat < 2 * h.cur_vars.toNat := by
        have hfc := dfsFrameCov_lit_lt htr hb.ar_len (hstk.bd sp.toNat hsp_idxs)
          (Nat.lt_of_le_of_lt (hstk.lvl_le_root sp.toNat hsp_idxs) hi0_lvl) hcov_sp hsz_lt
        dsimp only [dfsRsnLit] at hfc hlit_eq; rwa [← hrsn_eq, ← hlit_eq] at hfc
      have hu_ge : h.cur_vars.toNat ≤ lit.toNat / 2 := by
        rw [dfs_z64, dfs_shr1_32] at hu_ge_bv; exact hu_ge_bv
      exact Nat.not_lt_of_ge hu_ge (Nat.div_lt_of_lt_mul hu_lt_2v)
    · have hu_cv : (lit >>> (1 : Nat)).toNat < h.cur_vars.toNat := dfs_z64 _ ▸ hu_lt_bv
      have hpar_eq : (if (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar
          (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
            0xFFFFFFFF#32).toNat) < 2147483648 →
          ((pword ||| 1#32) &&& 0x7FFFFFFF#32).toNat =
            (d.wsort[2 * sp.toNat + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat + 1 := fun _ => by
        rw [← hpos_nat, hpos_0]; exact m8_bv32_mask31_or1_eq hpos_pw0
      have hstk2_drop :
          DfsMinStkInv h vals lvl rsns trl ar d2.wsort d2.mrk sp.toNat idx0 idxs false :=
        dfs_stk_set_odd_drop hstk
      refine dfs_body_wp (d := d) (d2 := d2) (newPw := pword ||| 1#32) hMm hb htr hrv_root hi0_lvl
        hno8 hB hL hsp_lt hcd_lt hlt_st hsteps1 hdec_n hsp_idxs hsi hsi_p rfl rfl hstk hstk2_drop
        hv_nat hpos_nat hpar_eq hsz_lt hrsn_eq hcov_sp hlit_eq rfl hu_cv hm2
        fun u_idx hu_idx_lt hu_idx_eq hu_bd_lt hu_nat_idx hu_lvl_root hno8_u hmu2 hmu4
            hrsn_u_ne => ?_
      have hu_rsns : (lit >>> (1 : Nat)).toNat < rsns.length :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hu_cv hb.cv_le) hb.rsns_len
      refine dfs_zext <| dfs_ld_rsns (dfs_z64 _) hu_rsns hm2 <| dfs_andi <|
        dfs_jnz_eq (vb := 0#32) rfl
          (fun _ => dfs_big_push_wp hb htr hi0_lvl hB hL hsp_lt hcd_lt hlt_st hsteps1 hdec_n
            hsp_idxs hsi hsi_p rfl hstk hstk2_drop hpos_nat hpar_eq hsz_lt hrsn_eq hlit_eq
            hu_idx_lt hu_idx_eq hu_bd_lt hu_nat_idx hu_lvl_root hno8_u hmu2 hmu4 hrsn_u_ne hm2)
          (fun _ => ?_)
      have hsp1_nat : (sp + 1).toNat = sp.toNat + 1 :=
        dfs_add1_64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hsp_lt) h.max_vars.isLt)
      refine dfs_addi <| dfs_jnz_uge (vb := h.max_vars) rfl
        (fun _ => head_wp_jump rfl rfl <|
          hB (cd, sp, false, steps + 1, ()) m2 ⟨d2, hsi_p, hm2, hsp_lt, idxs, hstk2_drop⟩)
        (fun hsp1_ult => ?_)
      have hsp1_lt : sp.toNat + 1 < h.max_vars.toNat := hsp1_nat ▸ hsp1_ult
      have h2sp1_lt' : 2 * (sp.toNat + 1) + 1 < d2.wsort.length :=
        dfs_2x1_lt hsp1_lt (hsi_p.wsort_len.symm ▸ hb.wsort_len)
      have h2sp1_ev_n : ((sp + 1) <<< (1 : Nat)).toNat = 2 * (sp.toNat + 1) := by
        rw [dfs_shl1_64 (by
          rw [hsp1_nat]; exact Nat.lt_trans (Nat.lt_succ_self _)
            (dfs_lt31_2x (Nat.lt_trans hsp1_lt hb.mv_lt))), hsp1_nat]
      have h2sp1_od_n : ((sp + 1) <<< (1 : Nat) + 1).toNat = 2 * (sp.toNat + 1) + 1 := by
        rw [dfs_shl1_add1_64 (by rw [hsp1_nat]; exact dfs_lt31_2x (Nat.lt_trans hsp1_lt hb.mv_lt)),
          hsp1_nat]
      refine dfs_addi <| dfs_shl1 <|
        dfs_st_wsort rfl h2sp1_ev_n (Nat.lt_trans (Nat.lt_succ_self _) h2sp1_lt') hm2 fun m3 hm3 =>
        dfs_shl1 <| dfs_addi <|
        dfs_st_wsort (val := 0#32) rfl h2sp1_od_n (List.length_set.symm ▸ h2sp1_lt') hm3
          fun m4 hm4 => ?_
      obtain ⟨hsi3, hstk3⟩ := dfsMinLit_push_stk hb htr hsi hstk hi0_lvl hsp_idxs hsp1_lt hpar_eq
        m8_bv32_mask31_zero_eq0 hpos_nat hsz_lt hu_bd_lt hu_idx_lt hu_idx_eq hu_nat_idx hu_lvl_root
        hno8_u hmu2 hmu4 hrsn_u_ne hrsn_eq hlit_eq
      exact head_wp_jump rfl rfl <| hL (maxSteps - (steps + 1).toNat) (cd, sp + 1, steps + 1, ()) m4
        hdec_n ⟨hsp1_nat.symm ▸ hsp1_lt, hcd_lt, hsteps1 ▸ Nat.succ_le_of_lt hlt_st, rfl, _,
          idxs ++ [u_idx], hsi3, hm4, hsp1_nat.symm ▸ hstk3⟩
  · have hpos_ge1 : 1 ≤ pos.toNat :=
      Nat.pos_of_ne_zero fun h0 => hpos_ne (BitVec.eq_of_toNat_eq h0)
    exact dfs_pop_wp hMm hb htr hrv_root hi0_lvl hB hL hsp_lt hcd_lt hlt_st hsteps1 hdec_n hsp_idxs
      hsi hstk hv_nat hv_lt hpos_nat _hpos_pw hrsn_eq hcov_sp
      (by simp only [eq_true hbin', ↓reduceIte]; exact hpos_ge1) hm'

/-! ## 4. Large-Reason Step (`dfsBigTickExpr`, `dfsBigExpr`, `dfs_big_wp`) -/

@[expose] public noncomputable def dfsBigTickExpr {V : Ty → Type} {C : List Ty → Type}
    (hp is_prob : V i64) (pos : V i32) (Jtk : C []) : Expr V C [.bool] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var pos, .imm 0, ())) fun c_p0 =>
  .jnz (.var c_p0.fst)
    (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var is_prob, .imm 0, ())) fun c_pr =>
     .jnz (.var c_pr.fst)
       (.let_ (op64 (.add i64) (.var hp) (.imm 600)) fun tk_a =>
        .load i64 (.var tk_a.fst) fun tk =>
        .let_ (op64 (.add i64) (.var tk) (.imm 1)) fun tk1 =>
        .let_ (op64 (.add i64) (.var hp) (.imm 600)) fun tk_a2 =>
        .store (.var tk1.fst) (.var tk_a2.fst) (.jump Jtk ()))
       (.jump Jtk ()))
    (.jump Jtk ())

@[expose] public noncomputable def dfsBigExpr {V : Ty → Type} {C : List Ty → Type}
    (hp pArena pRsns pMark pLvl pWsort pShrinkStk sp cd steps
      alen cur_vars mv mdepth clvl is_prob : V i64)
    (v pword pos rsn : V i32) (check_used : V .bool)
    (B : C [i64, i64, .bool, i64]) (L : C [i64, i64, i64]) : Expr V C [.bool] :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  let op32 (c : OpCode [i32, i32] [i32]) (a b : Arg V i32) := Op.mk c (a, b, ())
  .let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun r64 =>
  .let_ (op64 (.add i64) (.var r64.fst) (.imm 3)) fun r3 =>
  .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var r3.fst, .var alen, ())) fun c_a =>
  .jnz (.var c_a.fst) (.jump B (.var cd, .var sp, .imm false, .var steps, ()))
    (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun r64_2 =>
     .let_ (op64 (.add i64) (.var r64_2.fst) (.imm 2)) fun r2 =>
     .let_ (op64 (.mul i64) (.var r2.fst) (.imm 4)) fun off2 =>
     .let_ (op64 (.add i64) (.var pArena) (.var off2.fst)) fun a2 =>
     .load i32 (.var a2.fst) fun sz =>
     .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var sz, .imm 3, ())) fun c_sz =>
     .jnz (.var c_sz.fst) (.jump B (.var cd, .var sp, .imm false, .var steps, ()))
       (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun r64_3 =>
        .let_ (op64 (.add i64) (.var r64_3.fst) (.imm 3)) fun r3_b =>
        .let_ (Op.mk (.zext 32 64) (.var sz, ())) fun sz64 =>
        .let_ (op64 (.add i64) (.var r3_b.fst) (.var sz64.fst)) fun end_ar =>
        .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var end_ar.fst, .var alen, ())) fun c_ar =>
        .jnz (.var c_ar.fst) (.jump B (.var cd, .var sp, .imm false, .var steps, ()))
          (.group (sig := [[]]) (fun _Jtk => .cons (fun _ =>
             .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var pos, .var sz, ())) fun c_ps =>
             .jnz (.var c_ps.fst)
               (.let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun s1 =>
                .let_ (op64 (.shl i64) (.var sp) (.var s1.fst)) fun s2 =>
                .let_ (op64 (.add i64) (.var s2.fst) (.imm 1)) fun s3 =>
                .let_ (op64 (.mul i64) (.var s3.fst) (.imm 4)) fun s4 =>
                .let_ (op64 (.add i64) (.var pWsort) (.var s4.fst)) fun s5 =>
                .let_ (op32 (.and i32) (.var pword) (.imm 2147483648)) fun hi =>
                .let_ (op32 (.add i32) (.var pos) (.imm 1)) fun p1 =>
                .let_ (op32 (.or i32) (.var hi.fst) (.var p1.fst)) fun npw =>
                .store (.var npw.fst) (.var s5.fst)
                  (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun r64_4 =>
                   .let_ (op64 (.add i64) (.var r64_4.fst) (.imm 3)) fun r3_c =>
                   .let_ (Op.mk (.zext 32 64) (.var pos, ())) fun pos64 =>
                   .let_ (op64 (.add i64) (.var r3_c.fst) (.var pos64.fst)) fun lidx =>
                   .let_ (op64 (.mul i64) (.var lidx.fst) (.imm 4)) fun loff =>
                   .let_ (op64 (.add i64) (.var pArena) (.var loff.fst)) fun ladd =>
                   .load i32 (.var ladd.fst) fun lit =>
                   .let_ (Op.mk (.lshr i32) (.var lit, .imm 1, ())) fun u =>
                   .let_ (Op.mk (.zext 32 64) (.var u.fst, ())) fun u64 =>
                   .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                     (.var u64.fst, .var cur_vars, ())) fun c_u =>
                   .jnz (.var c_u.fst) (.jump B (.var cd, .var sp, .imm false, .var steps, ()))
                     (dfsBodyExpr hp pRsns pMark pLvl pShrinkStk sp cd steps cur_vars mv clvl
                       v u.fst check_used B L
                       (dfsBigPushExpr pWsort sp cd steps mv mdepth u.fst B L))))
               (dfsBigPopExpr hp sp cd steps v pword B L)) .nil)
             fun Jtk => dfsBigTickExpr hp is_prob pos Jtk.fst)))

private theorem dfs_big_tick_wp {Γ : Env} {h : FullHdr} {d : DfsScratch}
    {rsns lvl ar ws2 : List (BitVec 32)} {hp : Val i64} {pos : Val i32}
    {Jtk : Cont []} {R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost} {m' : Mem 64}
    (hJtk : ∀ ticks2 m_tk,
      DfsMem hp h { d with ticks := ticks2 } rsns lvl ar ws2 R m_tk → Jtk () m_tk)
    (hm' : DfsMem hp h d rsns lvl ar ws2 R m') :
    wp Γ Q X (dfsBigTickExpr hp h.probing pos Jtk) m' := by
  dsimp only [dfsBigTickExpr]
  refine dfs_jnz_eq (vb := 0#32) rfl (fun _ => ?_)
    (fun _ => head_wp_jump rfl rfl (hJtk d.ticks m' hm'))
  refine dfs_jnz_eq (vb := 0#64) rfl (fun _ => ?_)
    (fun _ => head_wp_jump rfl rfl (hJtk d.ticks m' hm'))
  exact dfs_ld_hdr (by decide) (d.hdr h).slice_search_ticks hm' <| dfs_addi <|
    dfs_st_ticks hm' fun m1 hm1 => head_wp_jump rfl rfl <| hJtk _ m1 hm1

public theorem dfs_big_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)} {mclr0 wsort0 lvl rsns ws2 ar trl : List (BitVec 32)}
    {keepSet : List Nat} {d : DfsScratch} {idx0 : Nat} {root_lit : BitVec 32}
    {hp sp cd steps : Val i64} {idxs : List Nat} {v pword pos rsn : Val i32}
    {check_used : Val .bool} {m' : Mem 64} {R : Mem 64 → Prop} {Q : Post [.bool]} {X : XPost}
    {B : Cont [i64, i64, .bool, i64]} {L : Cont [i64, i64, i64]}
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec)
    (hb : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hrv_root : (trl[idx0]?.getD 0#32).toNat / 2 = root_lit.toNat / 2)
    (hi0_lvl : (lvl[(trl[idx0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hno8 : ∀ w < h.cur_vars.toNat,
      (lvl[w]?.getD 0#32).toNat ≤ (lvl[root_lit.toNat / 2]?.getD 0#32).toNat →
      (mrk0[w]?.getD 0#8 &&& 8#8) = 0#8)
    (hB : ∀ r m', DfsMinBrkPost hp h vals mrk0 mclr0 wsort0 lvl rsns ws2 ar trl keepSet
      root_lit idx0 R r m' → B r m')
    (hL : ∀ n' ys m', n' < dfsMinLitMaxSteps h - steps.toNat →
      DfsMinLpInv hp h vals mrk0 mclr0 wsort0 lvl rsns ws2 ar trl keepSet idx0 R n' ys m' → L ys m')
    (hsp_lt : sp.toNat < h.max_vars.toNat) (hcd_lt : cd.toNat < h.min_depth.toNat)
    (hlt_st : steps.toNat < dfsMinLitMaxSteps h)
    (hsteps1 : (steps + 1).toNat = steps.toNat + 1)
    (hdec_n : dfsMinLitMaxSteps h - (steps + 1).toNat < dfsMinLitMaxSteps h - steps.toNat)
    (hsp_idxs : sp.toNat < idxs.length)
    (hsi : d.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet)
    (hstk : DfsMinStkInv h vals lvl rsns trl ar d.wsort d.mrk sp.toNat idx0 idxs true)
    (hv_nat : v.toNat = (trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2)
    (hv_lt : v.toNat < h.cur_vars.toNat)
    (hpos_nat : pos.toNat = (d.wsort[2 * sp.toNat + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat)
    (_hpos_pw : pos = pword &&& 0x7FFFFFFF#32)
    (hrsn_eq : rsn = rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
      0xFFFFFFFF#32)
    (hcov_sp : DfsFrameCov h vals lvl rsns trl ar d.mrk (idxs[sp.toNat]'hsp_idxs) pos.toNat)
    (hbin_f : ¬ (rsn &&& 0x80000000#32) ≠ 0#32)
    (hm' : DfsMem hp h d rsns lvl ar ws2 R m') :
    wp Γ Q X (dfsBigExpr hp h.arena h.reason h.mark h.level h.wsort h.work_stk2 sp cd
      (steps + 1) h.arena_len h.cur_vars h.max_vars h.min_depth h.cur_level h.probing
      v pword pos rsn check_used B L) m' := by
  have hcov_big := hcov_sp; dsimp only [DfsFrameCov] at hcov_big
  rcases hcov_big with ⟨_, hif⟩; simp only [← hrsn_eq, eq_false hbin_f, ↓reduceIte] at hif
  have hwf := htr.arena.refs_wf _ hif.1
  have hr3_n : (rsn.setWidth 64 + 3).toNat = rsn.toNat + 3 := by
    rw [dfs_add_toNat (by
      rw [dfs_z64]; exact Nat.lt_trans (Nat.add_lt_add_right rsn.isLt 3) (by decide)), dfs_z64]; rfl
  have hr2_n : (rsn.setWidth 64 + 2).toNat = rsn.toNat + 2 := by
    rw [dfs_add_toNat (by
      rw [dfs_z64]; exact Nat.lt_trans (Nat.add_lt_add_right rsn.isLt 2) (by decide)), dfs_z64]; rfl
  have hr2_lt : rsn.toNat + 2 < ar.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hwf.1) hb.ar_len
  let sz := ar[rsn.toNat + 2]'hr2_lt
  have hsz_e : sz.toNat = arenaClauseSize ar rsn.toNat := by
    dsimp only [arenaClauseSize, sz]; rw [List.getElem?_eq_getElem hr2_lt, Option.getD_some]
  have hend_n : (rsn.setWidth 64 + 3 + sz.setWidth 64).toNat = rsn.toNat + 3 + sz.toNat := by
    rw [dfs_add_toNat (by
      rw [hr3_n, dfs_z64]
      exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right rsn.isLt 3) sz.isLt) (by decide)),
      hr3_n, dfs_z64]
  dsimp only [dfsBigExpr]
  refine dfs_zext <| dfs_addi <| dfs_jnz_ugt (vb := h.arena_len) rfl
    (fun hgt => False.elim (Nat.not_lt_of_ge hwf.1 (hr3_n ▸ hgt))) (fun _ => ?_)
  refine dfs_zext <| dfs_addi <| dfs_ld_ar hr2_n hr2_lt hm' <|
    dfs_jnz_ult (vb := 3#32) rfl
      (fun hlt => False.elim (Nat.not_lt_of_ge hwf.2.1 (hsz_e ▸ hlt))) (fun _ => ?_)
  refine dfs_zext <| dfs_addi <| dfs_zext <| dfs_add <|
    dfs_jnz_ugt (vb := h.arena_len) rfl
      (fun hgt => False.elim (Nat.not_lt_of_ge hwf.2.2.1 (hsz_e ▸ hend_n ▸ hgt))) (fun _ => ?_)
  refine wp_join0 (fun m_tk => ∃ ticks2 : BitVec 64,
      DfsMem hp h { d with ticks := ticks2 } rsns lvl ar ws2 R m_tk)
    ?_ (fun _ hJtk => dfs_big_tick_wp (fun t2 m2 hm2 => hJtk m2 ⟨t2, hm2⟩) hm')
  rintro _ m_tk ⟨ticks2, hm_tk⟩; rw [Blocks.get_here]
  let dt : DfsScratch := { d with ticks := ticks2 }
  have hsi2 : dt.Inv h vals mrk0 mclr0 wsort0 trl lvl rsns ar keepSet := hsi
  have h2sp1_lt : 2 * sp.toNat + 1 < dt.wsort.length :=
    dfs_2x1_lt hsp_lt (hsi2.wsort_len.symm ▸ hb.wsort_len)
  have h2sp1_n : (sp <<< (1 : Nat) + 1).toNat = 2 * sp.toNat + 1 :=
    dfs_shl1_add1_64 (dfs_lt31_2x (Nat.lt_trans hsp_lt hb.mv_lt))
  refine dfs_jnz_ult (vb := sz) rfl (fun hpos_lt => ?_) (fun hpos_ge =>
    dfs_pop_wp hMm hb htr hrv_root hi0_lvl hB hL hsp_lt hcd_lt hlt_st hsteps1 hdec_n hsp_idxs
      hsi2 hstk hv_nat hv_lt hpos_nat _hpos_pw hrsn_eq hcov_sp
      (by simp only [eq_false hbin_f, ↓reduceIte, ← hsz_e]; exact hpos_ge) hm_tk)
  have hsz_lt : pos.toNat < if (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD
      0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then 1 else
      arenaClauseSize ar (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD
        0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat := by
    simp only [← hrsn_eq, eq_false hbin_f, ↓reduceIte, ← hsz_e]; exact hpos_lt
  let newPw := (pword &&& 0x80000000#32) ||| (pos + 1)
  let d2 : DfsScratch := { dt with wsort := dt.wsort.set (2 * sp.toNat + 1) newPw }
  have hw2_len : d2.wsort.length = wsort0.length := List.length_set.trans hsi2.wsort_len
  have hsi_p := minMarkPost_with_wsort hsi2 hw2_len
  have hpar_eq : (if (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
        0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 then 1 else arenaClauseSize ar
      (rsns[(trl[idxs[sp.toNat]'hsp_idxs]?.getD 0#32).toNat / 2]?.getD
        0xFFFFFFFF#32).toNat) < 2147483648 →
      (newPw &&& 0x7FFFFFFF#32).toNat =
        (dt.wsort[2 * sp.toNat + 1]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat + 1 := fun hcsz_lt => by
    simp only [← hrsn_eq, eq_false hbin_f, ↓reduceIte, ← hsz_e] at hcsz_lt
    have hp1_lt31 : pos.toNat + 1 < 2 ^ 31 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hpos_lt) hcsz_lt
    have hp1_eq : (pos + 1).toNat = pos.toNat + 1 :=
      dfs_add1_32 (Nat.lt_trans hp1_lt31 (by decide))
    rw [← hpos_nat, m8_bv32_mask31_hi_or_add1 pword (pos + 1) (hp1_eq.symm ▸ hp1_lt31)]
    exact hp1_eq
  have har_lit_n : rsn.toNat + 3 + pos.toNat < ar.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hsz_e ▸ hpos_lt) _) (Nat.le_trans hwf.2.2.1 hb.ar_len)
  have hlidx_n : (rsn.setWidth 64 + 3 + pos.setWidth 64).toNat = rsn.toNat + 3 + pos.toNat := by
    rw [dfs_add_toNat (by
      rw [hr3_n, dfs_z64]
      exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right rsn.isLt 3) pos.isLt) (by decide)),
      hr3_n, dfs_z64]
  let lit := ar[rsn.toNat + 3 + pos.toNat]'har_lit_n
  have hlit_eq : lit.toNat = dfsRsnLit ar rsn pos.toNat := by
    dsimp only [dfsRsnLit, lit]; simp only [eq_false hbin_f, ↓reduceIte]
    rw [List.getElem?_eq_getElem har_lit_n, Option.getD_some]
  refine dfs_shl1 <| dfs_addi <| dfs_idx4 <| dfs_andi <| dfs_addi <| dfs_or <|
    dfs_st_wsort_ptr rfl h2sp1_n h2sp1_lt hm_tk fun m2 hm2 =>
    dfs_zext <| dfs_addi <| dfs_zext <| dfs_add <| dfs_ld_ar hlidx_n har_lit_n hm2 <|
    dfs_lshr1 <| dfs_zext <|
    dfs_jnz_uge (vb := h.cur_vars) rfl (fun hu_ge_bv => ?_) (fun hu_lt_bv => ?_)
  · exfalso
    have hlt_2v := htr.arena.lits_lt _ hif.1 hif.2.1 lit.toNat (by
      rw [hlit_eq]; dsimp only [dfsRsnLit]; simp only [eq_false hbin_f, ↓reduceIte]
      exact arena_lits_mem htr hb.ar_len hif.1 (hsz_e ▸ hpos_lt))
    have hu_ge : h.cur_vars.toNat ≤ lit.toNat / 2 := by
      rw [dfs_z64, dfs_shr1_32] at hu_ge_bv; exact hu_ge_bv
    exact Nat.not_lt_of_ge hu_ge (Nat.div_lt_of_lt_mul hlt_2v)
  · have hu_cv : (lit >>> (1 : Nat)).toNat < h.cur_vars.toNat := dfs_z64 _ ▸ hu_lt_bv
    have hstk2_drop :
        DfsMinStkInv h vals lvl rsns trl ar d2.wsort d2.mrk sp.toNat idx0 idxs false :=
      dfs_stk_set_odd_drop hstk
    exact dfs_body_wp (d := dt) (d2 := d2) (newPw := newPw) hMm hb htr hrv_root hi0_lvl hno8 hB hL
      hsp_lt hcd_lt hlt_st hsteps1 hdec_n hsp_idxs hsi2 hsi_p rfl rfl hstk hstk2_drop hv_nat
      hpos_nat hpar_eq hsz_lt hrsn_eq hcov_sp hlit_eq rfl hu_cv hm2
      fun u_idx hu_idx_lt hu_idx_eq hu_bd_lt hu_nat_idx hu_lvl_root hno8_u hmu2 hmu4 hrsn_u_ne =>
        dfs_big_push_wp hb htr hi0_lvl hB hL hsp_lt hcd_lt hlt_st hsteps1 hdec_n hsp_idxs hsi2
          hsi_p rfl hstk hstk2_drop hpos_nat hpar_eq hsz_lt hrsn_eq hlit_eq hu_idx_lt hu_idx_eq
          hu_bd_lt hu_nat_idx hu_lvl_root hno8_u hmu2 hmu4 hrsn_u_ne hm2

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
