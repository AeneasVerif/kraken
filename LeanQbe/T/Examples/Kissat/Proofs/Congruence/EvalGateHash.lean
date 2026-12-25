/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateAst
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Congruence Hash-Table Probe, Match & Equivalence-Fold WP (`EvalGateHash`)

Pure `O(1)` `FC.Head` WP proof (`0` `FullMem`, `0` `Proof.*`) of
`ev_hash_wp` for `evHashExpr` (hash-table lookup, lazy tombstone cleanup, AND/XOR/ITE matching,
`eval_equiv` folding, and hash-slot insertion).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Clause LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 0. Pure Bounds, Separation & `O(1)` Head-Step Micro-Kit -/

private theorem evh_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem evh_t32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

private theorem evh_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem evh_add1_32 {x y : BitVec 32} (h : x.toNat < y.toNat) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)

private theorem evh_add1_64 {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1#64).toNat = x.toNat + 1 :=
  evh_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)

private theorem evh_sub_step {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)

private theorem evh_addr64_4 (base idx : BitVec 64) :
    base + idx * 4 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * idx.toNat)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]

private theorem evh_addr32_4 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  evh_z64 idx ▸ evh_addr64_4 base (idx.setWidth 64)

private theorem evh_addr_off_4 (base : BitVec 64) (idx : BitVec 32) {k : Nat}
    (hk : k < 2 ^ 64) (hlt : idx.toNat + k < 2 ^ 64) :
    base + (idx.setWidth 64 + BitVec.ofNat 64 k) * 4 =
      base + BitVec.ofNat 64 (i32.bytes * (idx.toNat + k)) := by
  have heq : (idx.setWidth 64 + BitVec.ofNat 64 k).toNat = idx.toNat + k := by
    rw [BitVec.toNat_add, evh_z64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hlt]
  exact heq ▸ evh_addr64_4 base (idx.setWidth 64 + BitVec.ofNat 64 k)

private theorem evh_loadVal_scr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < vs.scratch_buf.length)
    (hm : EvHeap h hp vs R m) :
    loadVal m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) =
      some (vs.scratch_buf[i]'hi) := by
  have h1 := ev_carve_single_heap (a := .scratch_buf) (by decide) hm
  rw [sep_comm (Eq (h.At hp)), sep_assoc] at h1
  exact loadVal_array (t := i32) (by decide) hi h1

private theorem evh_loadVal_tmp {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (hi : i < vs.tmp_lits.length)
    (hm : EvHeap h hp vs R m) :
    loadVal m i32 (h.tmp_lits + BitVec.ofNat 64 (i32.bytes * i)) =
      some (vs.tmp_lits[i]'hi) := by
  have h1 := ev_carve_single_heap (a := .tmp_lits) (by decide) hm
  rw [sep_comm (Eq (h.At hp)), sep_assoc] at h1
  exact loadVal_array (t := i32) (by decide) hi h1

private theorem evh_store_scr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {i : Nat} (v : BitVec 32)
    (hi : i < vs.scratch_buf.length) (hm : EvHeap h hp vs R m) :
    storeOk m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) ∧
    EvHeap h hp (vs.set .scratch_buf (vs.scratch_buf.set i v)) R
      (storeMem m i32 (h.scratch_buf + BitVec.ofNat 64 (i32.bytes * i)) v) := by
  have h1 := ev_carve_single_heap (a := .scratch_buf) (by decide) hm
  rw [sep_comm (Eq (h.At hp)), sep_assoc] at h1
  obtain ⟨hok, hm'⟩ := store_array (t := i32) v (by decide) hi h1
  rw [← sep_assoc, sep_comm _ (Eq (h.At hp))] at hm'
  refine ⟨hok, ev_set_single_heap (a := .scratch_buf) (by decide) rfl ?_⟩
  have hget : (vs.set .scratch_buf (vs.scratch_buf.set i v)).scratch_buf =
      vs.scratch_buf.set i v := ArrVals.get_set_self vs .scratch_buf (vs.scratch_buf.set i v)
  show (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf
    (vs.set .scratch_buf (vs.scratch_buf.set i v)).scratch_buf ⋆ _) _
  rwa [hget]

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem evh_jnz_eq_v {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (.var va, (.var vb, ()))⟩ fun (c, ()) =>
      .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem evh_jnz_eq_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (.var va, (.imm vb, ()))⟩ fun (c, ()) =>
      .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem evh_jnz_ne_i {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (.var va, (.imm vb, ()))⟩ fun (c, ()) =>
      .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem evh_jnz_ult_v {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (.var va, (.var vb, ()))⟩ fun (c, ()) =>
      .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem evh_wp_ldHdr {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : EvHeap h hp vs R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (evL2 (.add i64) (.var hp) (.imm (BitVec.ofNat 64 off)) fun p =>
      .load i64 (.var p) k) m := by
  refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ (ArrSet h congEvalGateArrs vs ⋆ R)) m := by
    dsimp only [EvHeap] at hm; rwa [sep_assoc] at hm
  rw [hsp, sep_assoc] at hm1
  exact wp_load_cell64 hm1 hk

private theorem evh_wp_stHdr {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {off : Nat} {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hcfg : h.CfgEq h') (hm : EvHeap h hp vs R m)
    (hk : ∀ m', EvHeap h' hp vs R m' → wp Γ Q X k m') :
    wp Γ Q X (evL2 (.add i64) (.var hp) (.imm (BitVec.ofNat 64 off)) fun p =>
      .store (t := i64) v (.var p) k) m := by
  refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hlen : off + 8 ≤ h.toBytes.length := hbl.symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := hbl.symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ (ArrSet h congEvalGateArrs vs ⋆ R)) m := by
    dsimp only [EvHeap] at hm; rwa [sep_assoc] at hm
  rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  dsimp only [EvHeap]
  rw [← ArrSet.congr_hdr hcfg, sep_assoc]
  show (bytes hp h'.toBytes ⋆ (ArrSet h congEvalGateArrs vs ⋆ R)) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]
  exact hm'

private theorem evh_wp_ld32 {arr : BitVec 64} {idx : BitVec 32} {v : BitVec 32}
    {k : BitVec 32 → Expr Val Cont [i64]}
    (hl : loadVal m i32 (arr + BitVec.ofNat 64 (i32.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (evLd32 (V := Val) (L := Cont) arr idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (evh_addr32_4 arr idx ▸ hl) hk

private theorem evh_wp_ldK32 {arr : BitVec 64} {imm : BitVec 32} {n : Nat} {v : BitVec 32}
    {k : BitVec 32 → Expr Val Cont [i64]} (hn : (imm.signExtend 64).toNat = n)
    (hl : loadVal m i32 (arr + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (evLdK32 (V := Val) (L := Cont) arr imm k) m :=
  head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (by dsimp only [Arg.val]; rw [evh_addr64_4, hn]; exact hl) hk

private theorem evh_wp_ldOff32 {arr : BitVec 64} {idx : BitVec 32} {k0 : Nat} {v : BitVec 32}
    {k : BitVec 32 → Expr Val Cont [i64]} (hk0 : k0 < 2 ^ 64) (hlt : idx.toNat + k0 < 2 ^ 64)
    (hl : loadVal m i32 (arr + BitVec.ofNat 64 (i32.bytes * (idx.toNat + k0))) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (
      .let_ ⟨.zext 32 64, (.var idx, ())⟩ fun (v0, ()) =>
      evL2 (.add i64) (.var v0) (.imm (BitVec.ofNat 64 k0)) fun v1 =>
      evL2 (.mul i64) (.var v1) (.imm 4) fun v2 =>
      evL2 (.add i64) (.var arr) (.var v2) fun v3 => .load i32 (.var v3) k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <|
    head_wp_load rfl (by dsimp only [Arg.val]; rw [evh_addr_off_4 arr idx hk0 hlt]; exact hl) hk

private theorem evh_wp_ldSum32 {arr a b : BitVec 64} {v : BitVec 32}
    {k : BitVec 32 → Expr Val Cont [i64]} (hsum : a.toNat + b.toNat < 2 ^ 64)
    (hl : loadVal m i32 (arr + BitVec.ofNat 64 (i32.bytes * (a.toNat + b.toNat))) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (
      evL2 (.add i64) (.var a) (.var b) fun v0 =>
      evL2 (.mul i64) (.var v0) (.imm 4) fun v1 =>
      evL2 (.add i64) (.var arr) (.var v1) fun v2 => .load i32 (.var v2) k) m :=
  head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load rfl (by dsimp only [Arg.val]; rw [evh_addr64_4, evh_add64 hsum]; exact hl) hk

private theorem evh_wp_stSum32 {h : FullHdr} {hp a b : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {v : Arg Val i32} {k : Expr Val Cont [i64]}
    (hsum : a.toNat + b.toNat < 2 ^ 64) (hi : a.toNat + b.toNat < vs.scratch_buf.length)
    (hm : EvHeap h hp vs R m)
    (hk : ∀ m', EvHeap h hp (vs.set .scratch_buf (vs.scratch_buf.set (a.toNat + b.toNat) v.val))
      R m' → wp Γ Q X k m') :
    wp Γ Q X (
      evL2 (.add i64) (.var a) (.var b) fun v0 =>
      evL2 (.mul i64) (.var v0) (.imm 4) fun v1 =>
      evL2 (.add i64) (.var h.scratch_buf) (.var v1) fun v2 =>
      .store (t := i32) v (.var v2) k) m :=
  let hs := evh_store_scr v.val hi hm
  head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    ⟨by dsimp only [Arg.val]; rw [evh_addr64_4, evh_add64 hsum]; exact hs.1,
      hk _ (by dsimp only [Arg.val]; rw [evh_addr64_4, evh_add64 hsum]; exact hs.2)⟩

private theorem evh_wp_stSum32_trunc {h : FullHdr} {hp a b g : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {k : Expr Val Cont [i64]}
    (hsum : a.toNat + b.toNat < 2 ^ 64) (hi : a.toNat + b.toNat < vs.scratch_buf.length)
    (hm : EvHeap h hp vs R m)
    (hk : ∀ m', EvHeap h hp
      (vs.set .scratch_buf (vs.scratch_buf.set (a.toNat + b.toNat) (g.setWidth 32))) R m' →
      wp Γ Q X k m') :
    wp Γ Q X (
      evL2 (.add i64) (.var a) (.var b) fun v0 =>
      evL2 (.mul i64) (.var v0) (.imm 4) fun v1 =>
      evL2 (.add i64) (.var h.scratch_buf) (.var v1) fun v2 =>
      .let_ ⟨.trunc 64 32, (.var g, ())⟩ fun (v3, ()) =>
      .store (t := i32) (.var v3) (.var v2) k) m :=
  let hs := evh_store_scr (g.setWidth 32) hi hm
  head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_trunc rfl (by decide) <|
    ⟨by dsimp only [Arg.val]; rw [evh_addr64_4, evh_add64 hsum]; exact hs.1,
      hk _ (by dsimp only [Arg.val]; rw [evh_addr64_4, evh_add64 hsum]; exact hs.2)⟩

private theorem evh_wp_step_probe {slot ht_sz64 probes : BitVec 64} {seen : Arg Val .bool}
    {tb : BitVec 64} {J549 : Cont [i64, i64, .bool, i64]}
    (h : J549 ((slot + 1#64) &&& (ht_sz64 - 1#64), probes + 1#64, seen.val, tb, ()) m) :
    wp Γ Q X (
      evL2 (.add i64) (.var slot) (.imm 1) fun v0 =>
      evL2 (.sub i64) (.var ht_sz64) (.imm 1) fun v1 =>
      evL2 (.and i64) (.var v0) (.var v1) fun v2 =>
      evL2 (.add i64) (.var probes) (.imm 1) fun v3 =>
      .jump J549 (.var v2, (.var v3, (seen, (.var tb, ()))))) m :=
  head_wp_add rfl rfl <| head_wp_sub rfl rfl <| head_wp_and rfl rfl <|
    head_wp_add rfl rfl <| head_wp_jump rfl rfl h

private theorem evh_wp_tomb_step {slot ht_sz64 probes tomb : BitVec 64} {seen : Bool}
    {J549 : Cont [i64, i64, .bool, i64]} (hslot_lt : slot.toNat < ht_sz64.toNat)
    (htomb_lt : tomb ≠ 0xFFFFFFFFFFFFFFFF#64 → tomb.toNat < ht_sz64.toNat)
    (hnext : ∀ tb' : BitVec 64, (tb' ≠ 0xFFFFFFFFFFFFFFFF#64 → tb'.toNat < ht_sz64.toNat) →
      J549 ((slot + 1#64) &&& (ht_sz64 - 1#64), probes + 1#64, seen, tb', ()) m) :
    wp Γ Q X (
      .group (sig := [[i64]]) (fun (_J, ()) => .cons (fun (p, ()) =>
        evL2 (.add i64) (.var slot) (.imm 1) fun v0 =>
        evL2 (.sub i64) (.var ht_sz64) (.imm 1) fun v1 =>
        evL2 (.and i64) (.var v0) (.var v1) fun v2 =>
        evL2 (.add i64) (.var probes) (.imm 1) fun v3 =>
        .jump J549 (.var v2, (.var v3, (.var seen, (.var p, ()))))) .nil) fun (J, ()) =>
      evCmp64 .eq (.var tomb) (.imm 0xFFFFFFFFFFFFFFFF) fun v =>
      .jnz (.var v) (.jump J (.var slot, ())) (.jump J (.var tomb, ()))) m :=
  wp_join_state_pure (α := BitVec 64) (fun tb => (tb, ()))
    (fun tb => tb ≠ 0xFFFFFFFFFFFFFFFF#64 → tb.toNat < ht_sz64.toNat)
    (fun _ tb htb => by dsimp only [Blocks.get]; exact evh_wp_step_probe (hnext tb htb))
    (fun _ hJ => evh_jnz_eq_i
      (fun _ => head_wp_jump rfl rfl (hJ slot fun _ => hslot_lt))
      (fun _ => head_wp_jump rfl rfl (hJ tomb htomb_lt)))

end HeadKit

/-! ## 1. Sub-Call Packing & Hash-Table State Preservation -/

private theorem ev_pack_match_and {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {repr' : List (BitVec 32)} {lm' : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congMatchAndArrs ((vs.set .repr repr').set .lit_mark lm') ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ congMatchAndArrs)) vs ⋆ R)) m) :
    EvHeap h hp ((vs.set .repr repr').set .lit_mark lm') R m := by
  have h1 := ev_overlay_heap congMatchAndArrs_sub_evalGate congMatchAndArrs_nodup rfl hm
  dsimp only [EvHeap] at h1 ⊢
  have heq : ArrSet h congEvalGateArrs
      (cgOverlay congMatchAndArrs ((vs.set .repr repr').set .lit_mark lm') vs) =
      ArrSet h congEvalGateArrs ((vs.set .repr repr').set .lit_mark lm') :=
    ArrSet.congr_vals fun a _ => by
      by_cases ha : a ∈ congMatchAndArrs
      · exact cgOverlay_mem ha
      · have hnr : a ≠ .repr := fun he => ha (he ▸ by decide)
        have hnl : a ≠ .lit_mark := fun he => ha (he ▸ by decide)
        rw [cgOverlay_not_mem ha, ArrVals.get_set_ne _ hnl lm', ArrVals.get_set_ne _ hnr repr']
  rwa [heq] at h1

private theorem ev_pack_match_xor {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {repr' mclr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congMatchXorArrs ((vs.set .repr repr').set .min_clr mclr') ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ congMatchXorArrs)) vs ⋆ R)) m) :
    EvHeap h hp ((vs.set .repr repr').set .min_clr mclr') R m := by
  have h1 := ev_overlay_heap congMatchXorArrs_sub_evalGate congMatchXorArrs_nodup rfl hm
  dsimp only [EvHeap] at h1 ⊢
  have heq : ArrSet h congEvalGateArrs
      (cgOverlay congMatchXorArrs ((vs.set .repr repr').set .min_clr mclr') vs) =
      ArrSet h congEvalGateArrs ((vs.set .repr repr').set .min_clr mclr') :=
    ArrSet.congr_vals fun a _ => by
      by_cases ha : a ∈ congMatchXorArrs
      · exact cgOverlay_mem ha
      · have hnr : a ≠ .repr := fun he => ha (he ▸ by decide)
        have hnm : a ≠ .min_clr := fun he => ha (he ▸ by decide)
        rw [cgOverlay_not_mem ha, ArrVals.get_set_ne _ hnm mclr', ArrVals.get_set_ne _ hnr repr']
  rwa [heq] at h1

private theorem evCoreOk_set_ht_keep {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {slot : Nat} {gv : BitVec 32}
    (hslot : slot < ht_sz)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 vs)
    (hgat : CongGateAt maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len gv.toNat)
    (hin_gv : CongGateInSeq vs.scratch_buf g_len gv.toNat 0) :
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h vs0 (vs.set .scratch_buf (vs.scratch_buf.set (ht_off + slot) gv)) := by
  have heq : h.set_res_sz h.res_sz = h := by cases h; rfl
  exact heq ▸ evCoreOk_set_ht hslot hok hgat hin_gv h.res_sz

/-! ## 2. Structural Match & Equivalence-Fold Sub-Proof -/

private theorem ev_hash_match_body_wp (Γ : Env)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    (hAndMatch : Γ.Has "kissat_congruence_match_and" congMatchAndSpec)
    (hXorMatch : Γ.Has "kissat_congruence_match_xor" congMatchXorSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hm0 : FullHdr} {vs0 vsm0 : ArrVals} {hp ctrl64 ht_sz64 : BitVec 64} {m0 : Mem 64}
    {next_ep ent htag' harity lhs' emword elhs : BitVec 32} {tmp0 : List (BitVec 32)}
    {chg_in : Bool}
    {J548 : Cont [.bool, .bool, i64, i64, .bool, i64]}
    {J549 : Cont [i64, i64, .bool, i64]}
    {slot probes tomb : BitVec 64} {seen_self : Bool}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hmaxA : maxA ≤ congAndArityMax) (hctrl : ctrl64.toNat = ctrl_off)
    (hg_sc : g_len ≤ hm0.scratch_cap.toNat)
    (he0 : vsm0.scratch_buf[ent.toNat]? = some elhs)
    (he1 : vsm0.scratch_buf[ent.toNat + 1]? = some emword)
    (hng : (emword &&& congGarbFlag) = 0#32)
    (hent_gate : CongGateAt maxA F_cur h0.cur_vars.toNat vsm0.scratch_buf g_len ent.toNat)
    (hlhs'_lt : lhs'.toNat < 2 * h0.cur_vars.toNat)
    (hhar_cv : harity.toNat ≤ h0.cur_vars.toNat)
    (htmp_lt : ∀ k < harity.toNat, (tmp0[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hgat0 : htag' = 0#32 → ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs'.toNat =
        (List.range harity.toNat).all fun k => evalLitVal α (tmp0[k]?.getD 0#32).toNat)
    (hgat1 : htag' = 1#32 → harity.toNat ≤ 4 ∧ ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs'.toNat = xorEvalList α ((tmp0.take harity.toNat).map BitVec.toNat))
    (hgat2 : htag' = 2#32 → harity = 3#32 ∧ ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs'.toNat =
        if evalLitVal α (tmp0[0]?.getD 0#32).toNat
        then evalLitVal α (tmp0[1]?.getD 0#32).toNat
        else evalLitVal α (tmp0[2]?.getD 0#32).toNat)
    (htmp_0 : vsm0.tmp_lits = tmp0)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hm0 vs0 vsm0)
    (hm0_mem : EvHeap hm0 hp vsm0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ548 : ∀ ch_o h' vs' m', vs'.tmp_lits = tmp0 →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → J548 (ch_o, false, slot, probes, seen_self, tomb, ()) m')
    (hJ549 : ∀ h' vs' m', vs'.tmp_lits = tmp0 →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' →
      J549 ((slot + 1#64) &&& (ht_sz64 - 1#64), probes + 1#64, seen_self, tomb, ()) m') :
    wp Γ Q X (
      .group (sig := [[i32]]) (fun (_J666, ()) => .cons (fun (p666_0, ()) =>
      .group (sig := [[.bool, .bool]]) (fun (_J766, ()) => .cons (fun (_p0, (_p1, ())) =>
      evL2 (.add i64) (.var slot) (.imm 1) fun v866 =>
      evL2 (.sub i64) (.var ht_sz64) (.imm 1) fun v867 =>
      evL2 (.and i64) (.var v866) (.var v867) fun v868 =>
      evL2 (.add i64) (.var probes) (.imm 1) fun v869 =>
      .jump J549 (.var v868, (.var v869, (.var seen_self, (.var tomb, ())))) ) .nil)
        fun (J766, ()) =>
      evCmp32 .eq (.var p666_0) (.var htag') fun v767 => .jnz (.var v767) (
      evLd32 (hm0.scratch_buf) ent fun ld771 =>
      .group (sig := [[.bool, i32]]) (fun (_J772, ()) => .cons (fun (p772_0, (p772_1, ())) =>
      .jnz (.var p772_0) (
      evEquivExpr hp ctrl64 lhs' p772_1 next_ep (.var chg_in) fun p974_0 =>
      .jump J548 (.var p974_0, (.imm false, (.var slot, (.var probes, (.var seen_self,
        (.var tomb, ())))))) ) ( .jump J766 (.var chg_in, (.imm true, ())) ) ) .nil)
        fun (J772, ()) =>
      evCmp32 .eq (.var htag') (.imm 0) fun v773 => .jnz (.var v773) (
      .call "kissat_congruence_match_and" (as := [i64, i32, i32, .bool]) (bs := [.bool])
        (.var hp, (.var ent, (.var harity, (.imm true, ())))) fun (r774, ()) =>
      .jump J772 (.var r774, (.var ld771, ())) ) (
      .group (sig := [[.bool, i32]]) (fun (_J774, ()) => .cons (fun (p774_0, (p774_1, ())) =>
      .jump J772 (.var p774_0, (.var p774_1, ())) ) .nil) fun (J774, ()) =>
      evCmp32 .eq (.var htag') (.imm 1) fun v775 => .jnz (.var v775) (
      .call "kissat_congruence_match_xor" (as := [i64, i32, i32, .bool]) (bs := [i32])
        (.var hp, (.var ent, (.var harity, (.imm true, ())))) fun (r776, ()) =>
      .group (sig := [[.bool, i32]]) (fun (_J777, ()) => .cons (fun (p777_0, (p777_1, ())) =>
      .jump J774 (.var p777_0, (.var p777_1, ())) ) .nil) fun (J777, ()) =>
      evCmp32 .ne (.var r776) (.imm 4294967295) fun v778 =>
      .jnz (.var v778) (.jump J777 (.imm true, (.var r776, ())))
        (.jump J777 (.imm false, (.var ld771, ()))) ) (
      .group (sig := [[.bool]]) (fun (_J776, ()) => .cons (fun (p776_0, ()) =>
      .jump J774 (.var p776_0, (.var ld771, ())) ) .nil) fun (J776, ()) =>
      evCmp32 .eq (.var htag') (.imm 2) fun v777 => .jnz (.var v777) (
      evL2 (.and i32) (.var emword) (.imm 255) fun v778 =>
      evCmp32 .eq (.var v778) (.imm 3) fun v779 => .jnz (.var v779) (
      .let_ ⟨.zext 32 64, (.var ent, ())⟩ fun (v780, ()) =>
      evL2 (.add i64) (.var v780) (.imm 2) fun v781 =>
      evL2 (.mul i64) (.var v781) (.imm 4) fun v782 =>
      evL2 (.add i64) (.var (hm0.scratch_buf)) (.var v782) fun v783 =>
      .load i32 (.var v783) fun ld784 =>
      .let_ ⟨.zext 32 64, (.var ent, ())⟩ fun (v785, ()) =>
      evL2 (.add i64) (.var v785) (.imm 3) fun v786 =>
      evL2 (.mul i64) (.var v786) (.imm 4) fun v787 =>
      evL2 (.add i64) (.var (hm0.scratch_buf)) (.var v787) fun v788 =>
      .load i32 (.var v788) fun ld789 =>
      .let_ ⟨.zext 32 64, (.var ent, ())⟩ fun (v790, ()) =>
      evL2 (.add i64) (.var v790) (.imm 4) fun v791 =>
      evL2 (.mul i64) (.var v791) (.imm 4) fun v792 =>
      evL2 (.add i64) (.var (hm0.scratch_buf)) (.var v792) fun v793 =>
      .load i32 (.var v793) fun ld794 =>
      .group (sig := [[.bool]]) (fun (_J795, ()) => .cons (fun (p795_0, ()) =>
      .jump J776 (.var p795_0, ())) .nil) fun (J795, ()) =>
      evLdK32 (hm0.tmp_lits) 0 fun ld799 => evCmp32 .eq (.var ld784) (.var ld799) fun v800 =>
      .jnz (.var v800) (
      evLdK32 (hm0.tmp_lits) 1 fun ld804 => evCmp32 .eq (.var ld789) (.var ld804) fun v805 =>
      .jnz (.var v805) (
      evLdK32 (hm0.tmp_lits) 2 fun ld809 => evCmp32 .eq (.var ld794) (.var ld809) fun v810 =>
      .jnz (.var v810) (.jump J795 (.imm true, ())) (.jump J795 (.imm false, ())) )
        (.jump J795 (.imm false, ())) ) (.jump J795 (.imm false, ())) )
        (.jump J776 (.imm false, ())) ) (.jump J776 (.imm false, ())) ) ) )
      ( .jump J766 (.var chg_in, (.imm true, ())) ) ) .nil) fun (J666, ()) =>
      evCmp32 .eq (.var (emword >>> 28#32)) (.imm 3) fun v667 =>
      .jnz (.var v667) (.jump J666 (.imm 0, ()))
        (.jump J666 (.var (emword >>> 28#32), ()))) m0 := by
  have hsc := hok0.1.core.caps.scratch_cap_lt
  have hcv := hok0.1.hdr.cur_vars
  have hcv_le : hm0.cur_vars.toNat ≤ hm0.max_vars.toNat := hok0.1.core.bounds.cur_vars_le
  have hsc_len : vsm0.scratch_buf.length = hm0.scratch_cap.toNat :=
    hok0.1.arr_lens .scratch_buf (by decide)
  have htmp_len : vsm0.tmp_lits.length = hm0.max_vars.toNat :=
    hok0.1.arr_lens .tmp_lits (by decide)
  have hvals := cg_congValsSound_of_core hok0.1.core.witness hok0.1.core.cur_level_zero
  have ⟨elhs', mw, eff_a, hl0, hm1, helhs_lt, hbd, hst, har_cv, _, heff_le, _, _, _, hsem⟩ :=
    hent_gate
  have hmw_eq : mw = emword := Option.some.inj (hm1.symm.trans he1)
  have hel_eq : elhs' = elhs := Option.some.inj (hl0.symm.trans he0)
  rw [hel_eq] at helhs_lt
  have he0_arr : ent.toNat < vsm0.scratch_buf.length := (List.getElem?_eq_some_iff.mp he0).1
  have he0_idx : vsm0.scratch_buf[ent.toNat]'he0_arr = elhs :=
    Option.some.inj ((List.getElem?_eq_getElem he0_arr).symm.trans he0)
  let MatchP : Tup Val [.bool, i32] → Mem 64 → Prop :=
    fun xs mm => ∃ hm vs_m,
      hm.CfgEq hm0 ∧ vs_m.tmp_lits = tmp0 ∧
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 hm vs0
        vs_m ∧
      (xs.1 = true → xs.2.1.toNat < 2 * h0.cur_vars.toNat ∧
        LitEquiv (cnfOfClauses F_cur) lhs'.toNat xs.2.1.toNat) ∧
      EvHeap hm hp vs_m R mm
  refine wp_join_state_pure (α := BitVec 32) (fun eg => (eg, ()))
    (fun eg => eg = if emword >>> 28 = 3#32 then 0#32 else emword >>> 28) ?_ ?_
  · intro _ eg heg_eq
    dsimp only [Blocks.get]
    refine wp_join_group (ts := [.bool, .bool])
      (fun _ mnxt => ∃ hn vsn, vsn.tmp_lits = tmp0 ∧
        EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 hn vs0
          vsn ∧
        EvHeap hn hp vsn R mnxt)
      (fun _ _ mnxt ⟨hn, vsn, htn, hokn, hmn⟩ =>
        evh_wp_step_probe (hJ549 hn vsn mnxt htn hokn hmn))
      (fun J766 hJ766 => evh_jnz_eq_v (fun hc => by
        have hem_cases := ev_egtype_cases (heg_eq.symm.trans hc)
        have hld_elhs : loadVal m0 i32
            (hm0.scratch_buf + BitVec.ofNat 64 (i32.bytes * ent.toNat)) = some elhs :=
          he0_idx ▸ evh_loadVal_scr he0_arr hm0_mem
        refine evh_wp_ld32 hld_elhs <| wp_join_group MatchP ?_ ?_
        · rintro _ ⟨matched, mlhs, _⟩ mm ⟨hm_m, vs_m, _, htm_m, hokm, heqvm, hmm⟩
          refine head_wp_jnz rfl (fun ht => ?_) (fun _ =>
            head_wp_jump rfl rfl (hJ766 _ mm ⟨hm_m, vs_m, htm_m, hokm, hmm⟩))
          obtain ⟨hml_lt, hl_eqv⟩ := heqvm ht
          exact ev_equiv_wp Γ hEquiv hctrl hokm hlhs'_lt hml_lt hl_eqv hmm hQ2
            fun ch' h' vs' m' _ htm' hok' hm' =>
              head_wp_jump rfl rfl (hJ548 ch' h' vs' m' (htm'.trans htm_m) hok' hm')
        · intro J772 hJ772
          refine evh_jnz_eq_i (fun htag0 => ?_) (fun _ => ?_)
          · have hm_sub := ev_carve_heap congMatchAndArrs_sub_evalGate
              congMatchAndArrs_nodup hm0_mem
            refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hAndMatch
            refine ⟨maxA, F_cur, hm0, vsm0, vsm0.scratch_buf, g_len, _, hmaxA,
              hok0.1.core.bounds.max_vars_lt, hok0.1.core.bounds.cur_vars_le, hsc,
              (fun a ha => hok0.1.arr_lens a (congMatchAndArrs_sub_evalGate ha)), hvals, hok0.2.1,
              hok0.1.repr_inv, hg_sc, (fun _ _ => rfl), hcv ▸ hent_gate,
              (by rw [he1, Option.getD_some]; exact hem_cases.1 htag0),
              (fun h => absurd h (by decide)),
              (fun _ k hk => by rw [htmp_0, hcv]; exact htmp_lt k hk),
              hcv ▸ hhar_cv, hm_sub, ?_⟩
            intro ok_m repr_m lm_m mm vsm hrl hlm hmk hrepr hok_and hmm
            have hm_pack := ev_pack_match_and hmm
            have hokm := evCoreOk_and_match hok0 hrl hlm hmk hrepr
            exact head_wp_jump rfl rfl <| hJ772 (ok_m, elhs, ()) mm
              ⟨hm0, vsm, rfl, htmp_0, hokm,
                fun h => ⟨helhs_lt, ev_match_and_equiv (htmp_0 ▸ hgat0 htag0) he0 (hok_and h).2.2⟩,
                hm_pack⟩
          · refine wp_join_group MatchP (fun _ xs mf h => head_wp_jump rfl rfl (hJ772 xs mf h))
              fun J774 hJ774 => evh_jnz_eq_i (fun htag1 => ?_) (fun _ => ?_)
            · obtain ⟨_, hxor_s⟩ := hgat1 htag1
              have hcv2 : 2 ≤ hm0.cur_vars.toNat :=
                hcv.symm ▸ Nat.le_trans (hsem (hmw_eq.symm ▸ hng)).1 (Nat.le_trans heff_le har_cv)
              have hm_sub := ev_carve_heap congMatchXorArrs_sub_evalGate
                congMatchXorArrs_nodup hm0_mem
              refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hXorMatch
              refine ⟨maxA, F_cur, hm0, vsm0, vsm0.scratch_buf, g_len, _, hmaxA,
                hok0.1.core.bounds.max_vars_lt, hok0.1.core.bounds.cur_vars_le, hsc,
                (fun a ha => hok0.1.arr_lens a (congMatchXorArrs_sub_evalGate ha)), hvals,
                hok0.1.repr_inv, hcv2, hg_sc, (fun _ _ => rfl), hcv ▸ hent_gate,
                (by rw [he1, Option.getD_some]; exact hem_cases.2.1 htag1),
                (fun h => absurd h (by decide)), hcv ▸ hhar_cv,
                (fun k hk => by rw [htmp_0, hcv]; exact htmp_lt k hk), hm_sub, ?_⟩
              intro ml repr_m mclr_m mm vsm hrl hmc hrepr hok_xor hmm
              have hm_pack := ev_pack_match_xor hmm
              have hokm := evCoreOk_xor_match hok0 hrl hmc hrepr
              refine wp_join_group MatchP (fun _ xs mf h => head_wp_jump rfl rfl (hJ774 xs mf h))
                fun J777 hJ777 => evh_jnz_ne_i (fun hne => ?_) (fun _ =>
                  head_wp_jump rfl rfl <| hJ777 (false, elhs, ()) mm
                    ⟨hm0, vsm, rfl, htmp_0, hokm, (fun h => by cases h), hm_pack⟩)
              obtain ⟨_, _, hml_lt, hml_ev⟩ := hok_xor hne
              exact head_wp_jump rfl rfl <| hJ777 (true, ml, ()) mm
                ⟨hm0, vsm, rfl, htmp_0, hokm, fun _ => ⟨hcv ▸ hml_lt,
                  ev_litEquiv_of_eval fun α hα => by rw [hxor_s α hα, hml_ev α hα, htmp_0]⟩,
                  hm_pack⟩
            · refine wp_join_group (ts := [.bool]) (fun xs mf => MatchP (xs.1, elhs, ()) mf)
                (fun _ xs mf h => head_wp_jump rfl rfl (hJ774 (xs.1, elhs, ()) mf h))
                fun J776 hJ776 => evh_jnz_eq_i (fun htag2 => ?_) (fun _ =>
                  head_wp_jump rfl rfl <| hJ776 (false, ()) m0
                    ⟨hm0, vsm0, rfl, htmp_0, hok0, (fun h => by cases h), hm0_mem⟩)
              refine head_wp_and rfl rfl <| evh_jnz_eq_i (fun _ => ?_) (fun _ =>
                head_wp_jump rfl rfl <| hJ776 (false, ()) m0
                  ⟨hm0, vsm0, rfl, htmp_0, hok0, (fun h => by cases h), hm0_mem⟩)
              obtain ⟨hhar3_bv, hite_s⟩ := hgat2 htag2
              have hite_e := ev_gate_tag2_ite (hcv ▸ hent_gate) he0 he1 hng (hem_cases.2.2 htag2)
              have hbd5 : ent.toNat + 5 ≤ g_len :=
                Nat.le_trans (Nat.add_le_add_left (hite_e.1 ▸ hmw_eq ▸ hst) (ent.toNat + 2))
                  (hmw_eq ▸ hbd)
              have hbd5_sc : ent.toNat + 5 ≤ vsm0.scratch_buf.length :=
                hsc_len.symm ▸ Nat.le_trans hbd5 hg_sc
              have h2_sc : ent.toNat + 2 < vsm0.scratch_buf.length :=
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hbd5_sc
              have h3_sc : ent.toNat + 3 < vsm0.scratch_buf.length :=
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hbd5_sc
              have h4_sc : ent.toNat + 4 < vsm0.scratch_buf.length :=
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hbd5_sc
              have hhar3 : harity.toNat = 3 := by rw [hhar3_bv]; decide
              have h3_tmp : 3 ≤ tmp0.length :=
                htmp_0 ▸ htmp_len.symm ▸ hhar3 ▸ Nat.le_trans (hcv ▸ hhar_cv) hcv_le
              have h0_tl : 0 < vsm0.tmp_lits.length :=
                htmp_0.symm ▸ Nat.lt_of_lt_of_le (by decide) h3_tmp
              have h1_tl : 1 < vsm0.tmp_lits.length :=
                htmp_0.symm ▸ Nat.lt_of_lt_of_le (by decide) h3_tmp
              have h2_tl : 2 < vsm0.tmp_lits.length :=
                htmp_0.symm ▸ Nat.lt_of_lt_of_le (by decide) h3_tmp
              have hsc_lt64 : vsm0.scratch_buf.length < 2 ^ 64 :=
                hsc_len.symm ▸ Nat.lt_trans hsc (by decide)
              refine evh_wp_ldOff32 (by decide) (Nat.lt_trans h2_sc hsc_lt64)
                (evh_loadVal_scr h2_sc hm0_mem) <|
                evh_wp_ldOff32 (by decide) (Nat.lt_trans h3_sc hsc_lt64)
                (evh_loadVal_scr h3_sc hm0_mem) <|
                evh_wp_ldOff32 (by decide) (Nat.lt_trans h4_sc hsc_lt64)
                (evh_loadVal_scr h4_sc hm0_mem) <|
                wp_join_state_pure (α := Bool) (fun mb => (mb, ()))
                  (fun mb => mb = true →
                    vsm0.scratch_buf[ent.toNat + 2]'h2_sc = vsm0.tmp_lits[0]'h0_tl ∧
                    vsm0.scratch_buf[ent.toNat + 3]'h3_sc = vsm0.tmp_lits[1]'h1_tl ∧
                    vsm0.scratch_buf[ent.toNat + 4]'h4_sc = vsm0.tmp_lits[2]'h2_tl)
                  (fun _ mb hmb => head_wp_jump rfl rfl <| hJ776 (mb, ()) m0
                    ⟨hm0, vsm0, rfl, htmp_0, hok0, fun hbt => ⟨helhs_lt, by
                      obtain ⟨hc0, hc1, hc2⟩ := hmb hbt
                      have hs2 : vsm0.scratch_buf[ent.toNat + 2]? = some (vsm0.tmp_lits[0]'h0_tl) :=
                        by rw [List.getElem?_eq_getElem h2_sc, hc0]
                      have hs3 : vsm0.scratch_buf[ent.toNat + 3]? = some (vsm0.tmp_lits[1]'h1_tl) :=
                        by rw [List.getElem?_eq_getElem h3_sc, hc1]
                      have hs4 : vsm0.scratch_buf[ent.toNat + 4]? = some (vsm0.tmp_lits[2]'h2_tl) :=
                        by rw [List.getElem?_eq_getElem h4_sc, hc2]
                      have hite_f' : IteGateDef (cnfOfClauses F_cur) elhs.toNat
                          (vsm0.tmp_lits[0]'h0_tl).toNat (vsm0.tmp_lits[1]'h1_tl).toNat
                          (vsm0.tmp_lits[2]'h2_tl).toNat := by
                        have hi := hite_e.2
                        rwa [hs2, hs3, hs4, Option.getD_some, Option.getD_some,
                          Option.getD_some] at hi
                      exact ev_hash_ite_equiv (htmp_0 ▸ h3_tmp) (htmp_0 ▸ hite_s) hite_f'
                        rfl rfl rfl⟩, hm0_mem⟩)
                  (fun _ hJ795 =>
                    evh_wp_ldK32 (n := 0) rfl (evh_loadVal_tmp h0_tl hm0_mem) <|
                    evh_jnz_eq_v (fun hc0 =>
                      evh_wp_ldK32 (n := 1) rfl (evh_loadVal_tmp h1_tl hm0_mem) <|
                      evh_jnz_eq_v (fun hc1 =>
                        evh_wp_ldK32 (n := 2) rfl (evh_loadVal_tmp h2_tl hm0_mem) <|
                        evh_jnz_eq_v
                          (fun hc2 => head_wp_jump rfl rfl (hJ795 true fun _ => ⟨hc0, hc1, hc2⟩))
                          (fun _ => head_wp_jump rfl rfl (hJ795 false fun h => by cases h)))
                        (fun _ => head_wp_jump rfl rfl (hJ795 false fun h => by cases h)))
                      (fun _ => head_wp_jump rfl rfl (hJ795 false fun h => by cases h))))
      (fun _ => head_wp_jump rfl rfl (hJ766 _ m0 ⟨hm0, vsm0, htmp_0, hok0, hm0_mem⟩)))
  · intro _ hJ666
    refine evh_jnz_eq_i
      (fun h => head_wp_jump rfl rfl (hJ666 0#32
        (by rw [ite_eq_left_of_eq_true _ _ (eq_true (show emword >>> 28 = 3#32 from h))])))
      (fun h => head_wp_jump rfl rfl (hJ666 (emword >>> 28#32)
        (by rw [ite_eq_right_of_eq_false _ _ (eq_false (show emword >>> 28 ≠ 3#32 from h))]; rfl)))

/-! ## 3. Main Hash-Table Probe & Insert WP Theorem -/

public theorem ev_hash_wp (Γ : Env)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    (hAndMatch : Γ.Has "kissat_congruence_match_and" congMatchAndSpec)
    (hXorMatch : Γ.Has "kissat_congruence_match_xor" congMatchXorSpec)
    (_hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (_hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals}
    {hp g ht_off64 ht_sz64 ctrl64 v436 : BitVec 64} {m0 : Mem 64}
    {next_ep lhs' htag' harity : BitVec 32}
    {need_hash changed' ite_rw_and : Bool} {J437 : Cont [.bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hmaxA : maxA ≤ congAndArityMax) (hht_pos : 0 < ht_sz) (hg_lt : g.toNat < g_len)
    (hg_ht : g_len ≤ ht_off) (hht_le : ht_off + ht_sz ≤ hi0.scratch_cap.toNat)
    (hht_o : ht_off64.toNat = ht_off) (hht_s : ht_sz64.toNat = ht_sz)
    (hctrl : ctrl64.toNat = ctrl_off)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 hi0 vs0 vsi0)
    (hgate0 : need_hash = true →
      EvHashGateOk maxA F_cur h0.cur_vars.toNat htag' htag' harity lhs' vsi0.tmp_lits)
    (_hite_bin : need_hash = true → ite_rw_and = true → htag' = 0#32 ∧ harity = 2#32)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ437 : ∀ ch_o keep_o h' vs' m', vs'.tmp_lits = vsi0.tmp_lits →
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h' vs0 vs' →
      EvHeap h' hp vs' R m' → J437 (ch_o, keep_o, ()) m') :
    wp Γ Q X (evHashExpr hp g ht_off64 ht_sz64 ctrl64 (hi0.scratch_buf) (hi0.tmp_lits)
      v436 next_ep lhs' htag' harity need_hash changed' ite_rw_and J437) m0 := by
  subst hht_o hht_s hctrl
  have hsc := hok0.1.core.caps.scratch_cap_lt
  have hcv := hok0.1.hdr.cur_vars
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok0.1.core.bounds.cur_vars_le
  have htmp_len0 : vsi0.tmp_lits.length = hi0.max_vars.toNat :=
    hok0.1.arr_lens .tmp_lits (by decide)
  have hsc_lt32 : hi0.scratch_cap.toNat < 2 ^ 32 := Nat.lt_trans hsc (by decide)
  have hsc_lt64 : hi0.scratch_cap.toNat < 2 ^ 64 := Nat.lt_trans hsc (by decide)
  have hg_sc : g_len ≤ hi0.scratch_cap.toNat :=
    Nat.le_trans hg_ht (Nat.le_trans (Nat.le_add_right _ _) hht_le)
  have hg_t32 : (g.setWidth 32).toNat = g.toNat :=
    evh_t32 (Nat.lt_trans (Nat.lt_of_lt_of_le hg_lt hg_sc) hsc_lt32)
  unfold evHashExpr
  refine head_wp_jnz rfl (fun hnh => ?_)
    (fun _ => head_wp_jump rfl rfl (hJ437 changed' false hi0 vsi0 m0 rfl hok0 hm0))
  refine evh_wp_ldHdr (by decide) hi0.slice_inconsistent hm0 <|
    evh_jnz_eq_i (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl (hJ437 changed' false hi0 vsi0 m0 rfl hok0 hm0))
  obtain ⟨hlhs'_lt, hhar_cv, _, _, htmp_lt, _, hgat0, hgat1, hgat2, _⟩ := hgate0 hnh
  have hhar_tmp : harity.toNat ≤ vsi0.tmp_lits.length :=
    htmp_len0.symm ▸ Nat.le_trans (hcv ▸ hhar_cv) hcv_le
  refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_while_state_pure (α := BitVec 64 × BitVec 32)
      (fun st => (st.1, st.2, ())) (fun st => harity.toNat - st.2.toNat)
      (fun st => st.2.toNat ≤ harity.toNat)
      (fun _ hJ => head_wp_jump rfl rfl (hJ (_, 0#32) (Nat.zero_le _)))
      fun _ st hih_le ih => by
        dsimp only [Blocks.get]
        refine evh_jnz_ult_v (fun hih_lt => ?_) (fun _ => ?_)
        · have hih_arr : st.2.toNat < vsi0.tmp_lits.length := Nat.lt_of_lt_of_le hih_lt hhar_tmp
          have hadd1 := evh_add1_32 hih_lt
          exact head_wp_mul rfl rfl <| evh_wp_ld32 (evh_loadVal_tmp hih_arr hm0) <|
            head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_add rfl rfl <|
            head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
              ih (_, st.2 + 1#32) (hadd1.symm ▸ evh_sub_step hih_lt)
                (by rw [hadd1]; exact Nat.succ_le_of_lt hih_lt)
        · refine head_wp_sub rfl rfl <| head_wp_and rfl rfl <|
            wp_loop_break_group
              (brkTs := [.bool, .bool, i64, i64, .bool, i64])
              (lpTs := [i64, i64, .bool, i64])
              (fun _ mp => ∃ hp' vsp, vsp.tmp_lits = vsi0.tmp_lits ∧
                EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q
                  ht_off64.toNat ht_sz64.toNat scr0 scr_in h0 hp' vs0 vsp ∧
                EvHeap hp' hp vsp R mp)
              (fun remp xs mp => ∃ hp' vsp,
                xs.1.toNat < ht_sz64.toNat ∧ xs.2.1.toNat ≤ ht_sz64.toNat ∧
                remp = ht_sz64.toNat - xs.2.1.toNat ∧
                (xs.2.2.2.1 ≠ 0xFFFFFFFFFFFFFFFF#64 → xs.2.2.2.1.toNat < ht_sz64.toNat) ∧
                hp'.CfgEq hi0 ∧ vsp.tmp_lits = vsi0.tmp_lits ∧
                EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q
                  ht_off64.toNat ht_sz64.toNat scr0 scr_in h0 hp' vs0 vsp ∧
                EvHeap hp' hp vsp R mp)
              (fun _ xs mp ⟨hp', vsp, htm_p, hokp, hmp⟩ =>
                head_wp_jump rfl rfl (hJ437 xs.1 xs.2.1 hp' vsp mp htm_p hokp hmp))
              ?_
              (fun _ _ _ hL => head_wp_jump rfl rfl <|
                hL (ht_sz64.toNat - (0#64 : BitVec 64).toNat) _ m0
                  ⟨hi0, vsi0, ev_ht_slot_lt hht_pos, Nat.zero_le _, rfl,
                    (fun h => absurd rfl h), rfl, rfl, hok0, hm0⟩)
          rintro Bp Lp remp ⟨slot, probes, seen_self, tomb, ⟨⟩⟩ mp hBp hLp
            ⟨hp', vsp, hslot_lt, hpr_le, hrem, htomb_lt, hcfgp, htmp_p, hokp, hmp⟩
          dsimp only at hslot_lt hpr_le hrem htomb_lt
          subst hrem
          have hscrl_p : vsp.scratch_buf.length = hp'.scratch_cap.toNat :=
            hokp.1.arr_lens .scratch_buf (by decide)
          have hscp_eq : hp'.scratch_cap = hi0.scratch_cap :=
            congrArg FullHdrCfg.scratch_cap hcfgp.symm
          have hsc_p_eq : hp'.scratch_buf = hi0.scratch_buf :=
            congrArg FullHdrCfg.scratch_buf hcfgp.symm
          have htl_p_eq : hp'.tmp_lits = hi0.tmp_lits := congrArg FullHdrCfg.tmp_lits hcfgp.symm
          have hcv_p := hokp.1.hdr.cur_vars
          have hgat_gp := congGateSeqOk_at_of_inSeq hokp.2.2.2.1 hokp.2.2.2.2.1
          dsimp only
          refine evh_jnz_ult_v (fun hpr_lt => ?_) (fun _ =>
            head_wp_jump rfl rfl (hBp _ mp ⟨hp', vsp, htmp_p, hokp, hmp⟩))
          have hhts_sc : ht_off64.toNat + slot.toNat < vsp.scratch_buf.length :=
            hscrl_p.symm ▸ hscp_eq.symm ▸
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hslot_lt _) hht_le
          have hhts_lt64 : ht_off64.toNat + slot.toNat < 2 ^ 64 :=
            Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hslot_lt _) hht_le) hsc_lt64
          let ent := vsp.scratch_buf[ht_off64.toNat + slot.toNat]'hhts_sc
          have hent_slot :
              vsp.scratch_buf[ht_off64.toNat + slot.toNat]?.getD 0xFFFFFFFF#32 = ent := by
            rw [List.getElem?_eq_getElem hhts_sc, Option.getD_some]
          have hslot_n : ((slot + 1#64) &&& (ht_sz64 - 1#64)).toNat < ht_sz64.toNat :=
            ev_ht_slot_lt hht_pos
          have hpr1 : (probes + 1#64).toNat = probes.toNat + 1 := evh_add1_64 hpr_lt
          have hpr_step : ht_sz64.toNat - (probes + 1#64).toNat < ht_sz64.toNat - probes.toNat :=
            hpr1.symm ▸ evh_sub_step hpr_lt
          have hpr1_le : (probes + 1#64).toNat ≤ ht_sz64.toNat :=
            hpr1.symm ▸ Nat.succ_le_of_lt hpr_lt
          refine evh_wp_ldSum32 hhts_lt64 (hsc_p_eq ▸ evh_loadVal_scr hhts_sc hmp) <|
            evh_jnz_eq_i (fun _ => ?_) (fun hne_empty => ?_)
          · let InsP : Mem 64 → Prop := fun mins => ∃ h_ins vs_ins,
              vs_ins.tmp_lits = vsi0.tmp_lits ∧
              EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q
                ht_off64.toNat ht_sz64.toNat scr0 scr_in h0 h_ins vs0 vs_ins ∧
              EvHeap h_ins hp vs_ins R mins
            refine wp_join0 InsP (fun _ mins h => head_wp_jump rfl rfl (hBp _ mins h))
              fun _ hJ655 => head_wp_jnz rfl
                (fun _ => head_wp_jump rfl rfl (hJ655 mp ⟨hp', vsp, htmp_p, hokp, hmp⟩))
                fun _ => wp_join0 InsP (fun _ mins h => head_wp_jump rfl rfl (hJ655 mins h))
                  fun _ hJ656 => evh_jnz_ne_i (fun htne => ?_) (fun _ => ?_)
            · have htb_lt := htomb_lt htne
              have htt_sc : ht_off64.toNat + tomb.toNat < vsp.scratch_buf.length :=
                hscrl_p.symm ▸ hscp_eq.symm ▸
                  Nat.lt_of_lt_of_le (Nat.add_lt_add_left htb_lt _) hht_le
              have htt_lt64 : ht_off64.toNat + tomb.toNat < 2 ^ 64 :=
                Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left htb_lt _) hht_le) hsc_lt64
              rw [← hsc_p_eq]
              exact evh_wp_stSum32_trunc htt_lt64 htt_sc hmp fun m_new hm_new =>
                head_wp_jump rfl rfl <| hJ656 m_new
                  ⟨hp', vsp.set .scratch_buf (vsp.scratch_buf.set
                      (ht_off64.toNat + tomb.toNat) (g.setWidth 32)),
                    htmp_p,
                    evCoreOk_set_ht_keep htb_lt hokp
                      (hg_t32.symm ▸ hgat_gp) (hg_t32.symm ▸ hokp.2.2.2.2.1), hm_new⟩
            · refine wp_join0 InsP (fun _ mins h => head_wp_jump rfl rfl (hJ656 mins h))
                fun _ hJ658 => evh_wp_ldHdr (by decide) hp'.slice_res_sz hmp <|
                  evh_jnz_ult_v (fun _ => ?_)
                    (fun _ => head_wp_jump rfl rfl (hJ658 mp ⟨hp', vsp, htmp_p, hokp, hmp⟩))
              rw [← hsc_p_eq]
              exact evh_wp_stSum32_trunc hhts_lt64 hhts_sc hmp fun m1 hm1 =>
                evh_wp_ldHdr (by decide) hp'.slice_res_sz hm1 <| head_wp_add rfl rfl <|
                evh_wp_stHdr (h' := hp'.set_res_sz (hp'.res_sz + 1#64)) (by decide)
                  hp'.slice_res_sz (hp'.set_res_sz_toBytes _) rfl hm1 fun m2 hm2 =>
                head_wp_jump rfl rfl <| hJ658 m2
                  ⟨hp'.set_res_sz (hp'.res_sz + 1#64),
                    vsp.set .scratch_buf (vsp.scratch_buf.set
                      (ht_off64.toNat + slot.toNat) (g.setWidth 32)),
                    htmp_p,
                    evCoreOk_set_ht hslot_lt hokp (hg_t32.symm ▸ hgat_gp)
                      (hg_t32.symm ▸ hokp.2.2.2.2.1) (hp'.res_sz + 1#64), hm2⟩
          · refine evh_jnz_eq_i (fun _ =>
              evh_wp_tomb_step hslot_lt htomb_lt fun tb' htb' =>
                hLp _ _ mp hpr_step ⟨hp', vsp, hslot_n, hpr1_le, rfl, htb', hcfgp,
                  htmp_p, hokp, hmp⟩) fun hne_tomb =>
              head_wp_trunc rfl (by decide) <| evh_jnz_eq_v (fun _ =>
                evh_wp_step_probe <| hLp _ _ mp hpr_step ⟨hp', vsp, hslot_n, hpr1_le, rfl,
                  htomb_lt, hcfgp, htmp_p, hokp, hmp⟩) fun _ => ?_
            have hent_gate : CongGateAt maxA F_cur hp'.cur_vars.toNat
                vsp.scratch_buf g_len ent.toNat := by
              rcases hokp.2.2.2.2.2.2.1 slot.toNat hslot_lt with he | ht | ⟨hg_e, _⟩
              · rw [hent_slot] at he; exact absurd he hne_empty
              · rw [hent_slot] at ht; exact absurd ht hne_tomb
              · rwa [hent_slot] at hg_e
            have ⟨elhs, emword, _, he0, he1, _, _, _, _, _, _, _, _, _, _⟩ := hent_gate
            have he1_arr : ent.toNat + 1 < vsp.scratch_buf.length :=
              (List.getElem?_eq_some_iff.mp he1).1
            have he1_idx : vsp.scratch_buf[ent.toNat + 1]'he1_arr = emword :=
              Option.some.inj ((List.getElem?_eq_getElem he1_arr).symm.trans he1)
            have he1_lt64 : ent.toNat + 1 < 2 ^ 64 :=
              Nat.lt_trans (hscp_eq ▸ hscrl_p ▸ he1_arr) hsc_lt64
            refine evh_wp_ldOff32 (by decide) he1_lt64
              (hsc_p_eq ▸ he1_idx ▸ evh_loadVal_scr he1_arr hmp) <|
              head_wp_and rfl rfl <| evh_jnz_ne_i (fun _ => ?_) (fun hng => ?_)
            · rw [← hsc_p_eq]
              exact evh_wp_stSum32 hhts_lt64 hhts_sc hmp fun m_new hm_new =>
                evh_wp_tomb_step hslot_lt htomb_lt fun tb' htb' =>
                  hLp _ _ m_new hpr_step ⟨hp',
                    vsp.set .scratch_buf (vsp.scratch_buf.set
                      (ht_off64.toNat + slot.toNat) 0xFFFFFFFE#32),
                    hslot_n, hpr1_le, rfl, htb', hcfgp,
                    htmp_p,
                    evCoreOk_set_ht_tomb hslot_lt hokp, hm_new⟩
            · refine head_wp_lshr_imm rfl rfl ?_
              rw [← hsc_p_eq, ← htl_p_eq]
              exact ev_hash_match_body_wp Γ hEquiv hAndMatch hXorMatch hmaxA rfl
                (hscp_eq.symm ▸ hg_sc) he0 he1 hng (hcv_p ▸ hent_gate) hlhs'_lt hhar_cv htmp_lt
                hgat0 hgat1 hgat2 htmp_p hokp hmp hQ2
                (fun ch_o h' vs' m' htm' hok' hm' =>
                  hBp (ch_o, false, slot, probes, seen_self, tomb, ()) m'
                    ⟨h', vs', htm', hok', hm'⟩)
                (fun h' vs' m' htm' hok' hm' =>
                  hLp _ _ m' hpr_step ⟨h', vs', hslot_n, hpr1_le, rfl, htomb_lt,
                    hok'.1.hdr.cfg.symm.trans hok0.1.hdr.cfg, htm', hok', hm'⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
