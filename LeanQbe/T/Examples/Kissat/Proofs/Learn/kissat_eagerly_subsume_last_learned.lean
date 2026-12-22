/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn
public import LeanQbe.T.Examples.Kissat.Src.Learn
import LeanQbe.T.Examples.Kissat.Proofs.Learn.Basic
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_eagerly_subsume_last_learned`
(`Proofs.Learn.kissat_eagerly_subsume_last_learned`)

Pure `O(1)` `FC.Head` WP soundness proof of `Src.Learn.kissat_eagerly_subsume_last_learned_body`
against `Spec.Learn.eagerSubsumeSpec` over its exact `7`-array footprint (`EagerSubsumeMem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Reduce LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Src.Learn

/-! ## 0. Pure `Nat`/`BitVec`, `EsubMem` & `FullHdr` Micro-Kit -/

private theorem es_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem es_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem es_tr32 {x : BitVec 64} (h : x.toNat < 2 ^ 32) : (x.setWidth 32).toNat = x.toNat :=
  by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
private theorem es_add1_64 {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem es_sub1_64 {x : BitVec 64} (h : 0 < x.toNat) : (x - 1#64).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem es_add1_32 {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem es_shl1_64 {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem es_shr1_32 (x : BitVec 32) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
private theorem es_z64_add2 (cr : BitVec 32) : (cr.setWidth 64 + 2#64).toNat = cr.toNat + 2 := by
  rw [BitVec.toNat_add, es_z64, show (2#64 : BitVec 64).toNat = 2 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right cr.isLt 2) (by decide))]
private theorem es_z64_add3 (cr j : BitVec 32) :
    (cr.setWidth 64 + 3#64 + j.setWidth 64).toNat = cr.toNat + 3 + j.toNat := by
  have ha : (cr.setWidth 64 + 3#64).toNat = cr.toNat + 3 := by
    rw [BitVec.toNat_add, es_z64, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right cr.isLt 3) (by decide))]
  rw [BitVec.toNat_add, ha, es_z64,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right cr.isLt 3) j.isLt)
      (by decide))]
private theorem es_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm])
private theorem es_addr1 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx = base + BitVec.ofNat 64 (1 * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt])
private theorem es_hdr_self (h : FullHdr) :
    eagerSubsumeHdr h h.arena_garbage h.num_redundant h.eager_sub_cnt = h := by cases h; rfl
private theorem es_hdr_set_ag (h : FullHdr) (ag0 ag1 nr es : BitVec 64) :
    (eagerSubsumeHdr h ag0 nr es).set_arena_garbage ag1 = eagerSubsumeHdr h ag1 nr es := by
  cases h; rfl
private theorem es_hdr_set_nr (h : FullHdr) (ag nr0 nr1 es : BitVec 64) :
    (eagerSubsumeHdr h ag nr0 es).set_num_redundant nr1 = eagerSubsumeHdr h ag nr1 es := by
  cases h; rfl
private theorem es_hdr_set_es (h : FullHdr) (ag nr es0 es1 : BitVec 64) :
    (eagerSubsumeHdr h ag nr es0).set_eager_sub_cnt es1 = eagerSubsumeHdr h ag nr es1 := by
  cases h; rfl

private def EsubMem (hp : BitVec 64) (h : FullHdr) (ag nr es : BitVec 64)
    (lm vals : List (BitVec 8)) (tmp ar ll lvl rsns : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  EagerSubsumeMem hp (eagerSubsumeHdr h ag nr es) lm vals tmp ar ll lvl rsns ⋆ R

private def EsubInv (hp : BitVec 64) (h : FullHdr) (lm vals : List (BitVec 8))
    (tmp ar0 lvl rsns : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ ag nr es ar ll,
    EagerSubsumeArenaRel h vals lvl rsns ar0 ar ∧ ll.length = 16 ∧
    LastLearnedWf (eagerSubsumeHdr h ag nr es) ar ll ∧
    EsubMem hp h ag nr es lm vals tmp ar ll lvl rsns R m

private def EsubActLit (h : FullHdr) (vals : List (BitVec 8))
    (lvl rsns : List (BitVec 32)) (cr rl : BitVec 32) : Prop :=
  rl.toNat < 2 * h.cur_vars.toNat ∧
  BitVec.slt 0#32 (BitVec.signExtend 32 (vals[rl.toNat]?.getD 0#8)) = true ∧
  0 < (lvl[rl.toNat / 2]?.getD 0#32).toNat ∧ rsns[rl.toNat / 2]?.getD 0xFFFFFFFF#32 = cr

private theorem esub_not_act_rsn {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns : List (BitVec 32)} {cr rl : BitVec 32} {hr : rl.toNat / 2 < rsns.length}
    (hne : rsns[rl.toNat / 2]'hr ≠ cr) : ¬ EsubActLit h vals lvl rsns cr rl := fun hbad =>
  hne (by
    dsimp only [EsubActLit] at hbad
    rw [List.getElem?_eq_getElem hr, Option.getD_some] at hbad; exact hbad.2.2.2)
private theorem esub_not_act_lvl {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns : List (BitVec 32)} {cr rl : BitVec 32} {hv : rl.toNat / 2 < lvl.length}
    (hle : ¬ 0 < (lvl[rl.toNat / 2]'hv).toNat) : ¬ EsubActLit h vals lvl rsns cr rl := fun hbad =>
  hle (by
    dsimp only [EsubActLit] at hbad
    rw [List.getElem?_eq_getElem hv, Option.getD_some] at hbad; exact hbad.2.2.1)
private theorem esub_not_act_val {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns : List (BitVec 32)} {cr rl : BitVec 32} {hv : rl.toNat < vals.length}
    (hn : ¬ BitVec.slt 0#32 (BitVec.signExtend 32 (vals[rl.toNat]'hv)) = true) :
    ¬ EsubActLit h vals lvl rsns cr rl := fun hbad =>
  hn (by
    dsimp only [EsubActLit] at hbad
    rw [List.getElem?_eq_getElem hv, Option.getD_some] at hbad; exact hbad.2.1)
private theorem esub_nonact_of_scan {h : FullHdr} {vals : List (BitVec 8)}
    {lvl rsns ar : List (BitVec 32)} {cr csz : BitVec 32}
    (hcsz : csz.toNat = arenaClauseSize ar cr.toNat)
    (hscan : ∀ k < csz.toNat,
      ¬ EsubActLit h vals lvl rsns cr (ar[cr.toNat + 3 + k]?.getD 0#32)) :
    ¬ ∃ l ∈ arenaClauseLits ar cr.toNat,
      l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 1#8 ∧
      0 < (lvl[l / 2]?.getD 0#32).toNat ∧
      (rsns[l / 2]?.getD 0xFFFFFFFF#32).toNat = cr.toNat := by
  rintro ⟨l, hl_mem, hl_lt, hv1, hlv, hrsn⟩
  obtain ⟨k, hk, _, hkeq⟩ := arenaClauseLits_mem_iff hl_mem
  refine hscan k (hcsz.symm ▸ hk) ⟨hkeq.symm ▸ hl_lt, ?_, hkeq.symm ▸ hlv, ?_⟩
  · rw [hkeq, hv1]; exact i8_eq1_slt0_sext32
  · apply BitVec.eq_of_toNat_eq; rw [hkeq]; exact hrsn

private theorem es_ld_l {P Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  Exists.elim (sep_extract_eq2 h) fun _ hex => loadVal_frame hex.2 (hl hex.1)
private theorem es_ld_l2 {A B C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) (hl : ∀ {m1}, A m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  es_ld_l h fun h1 => es_ld_l h1 hl
private theorem es_ld_l4 {A B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) (hl : ∀ {m1}, A m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v := es_ld_l2 h fun h1 => es_ld_l2 h1 hl
private theorem es_ld_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P (array a xs) ▸ h)
private theorem es_st_l {P P' Q : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : (P ⋆ Q) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ Q) (storeMem m t a v) :=
  Exists.elim (sep_extract_eq2 h) fun _ hex =>
    have hr := hs hex.1; ⟨storeOk_frame hex.2 hr.1, sep_eq_subst hr.2 (storeMem_frame hex.2 hr.1 v)⟩
private theorem es_st_l2 {A A' B C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ B ⋆ C) m)
    (hs : ∀ {m1}, A m1 → storeOk m1 t a ∧ A' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A' ⋆ B ⋆ C) (storeMem m t a v) := es_st_l h fun h1 => es_st_l h1 hs
private theorem es_st_l4 {A A' B C D E : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D ⋆ E) m)
    (hs : ∀ {m1}, A m1 → storeOk m1 t a ∧ A' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A' ⋆ B ⋆ C ⋆ D ⋆ E) (storeMem m t a v) := es_st_l2 h fun h1 => es_st_l2 h1 hs
private theorem es_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m : Mem 64} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (h : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  have hr := store_array v hb hi (sep_comm P (array a xs) ▸ h)
  ⟨hr.1, sep_comm (array a (xs.set i v)) P ▸ hr.2⟩
private theorem es_hdr_ld_base {h0 : FullHdr} {hp val : BitVec 64} {off : Nat} {m : Mem 64}
    (hoff : off + 8 ≤ 1152) (hslice : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h0.At hp = m) : loadVal m i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : bytes hp h0.toBytes m := hh
  rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem es_hdr_st_base {h0 h1 : FullHdr} {hp v0 v : BitVec 64} {off : Nat} {m : Mem 64}
    (hoff : off + 8 ≤ 1152) (hslice : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At hp = m) :
    storeOk m i64 (hp + BitVec.ofNat 64 off) ∧
      Eq (h1.At hp) (storeMem m i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : bytes hp h0.toBytes m := hh
  rw [hsp] at hm1; have hr := store_cell64 v hm1
  refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hupd, bytes_slice_replace hp h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]
  exact hr.2

/-! ## 1. Modular Phase AST Definitions -/

private theorem es_func_wp_congr {as rs : List Ty} {Γ : Env} {fn : Func as rs} {args : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost} {e : Expr Val Cont rs}
    (he : @fn Val Cont args = e) (h : wp Γ Q X e m) : Func.wp Γ fn args m Q X :=
  show wp Γ Q X (@fn Val Cont args) m from he.symm ▸ h

private def esLd64 (hp : Val i64) (off : BitVec 64)
    (k : Val i64 → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm off, ())) fun p => .load i64 (.var p.1) k
private def esSt64 (hp : Val i64) (off : BitVec 64) (v : Arg Val i64)
    (k : Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (Op.mk (.add i64) (.var hp, .imm off, ())) fun p => .store (t := i64) v (.var p.1) k
private def esIdx4 (base : Val i64) (idx : Arg Val i64)
    (k : Val i64 → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (Op.mk (.mul i64) (idx, .imm 4#64, ())) fun o =>
  .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => k p.1
private def esLd32 (base : Val i64) (idx : Arg Val i64)
    (k : Val i32 → Expr Val Cont []) : Expr Val Cont [] :=
  esIdx4 base idx fun p => .load i32 (.var p) k
private def esSt32 (base : Val i64) (idx : Arg Val i64) (v : Arg Val i32)
    (k : Expr Val Cont []) : Expr Val Cont [] :=
  esIdx4 base idx fun p => .store (t := i32) v (.var p) k
private def esZ64 (x : Val i32) (k : Val i64 → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (Op.mk (.zext 32 64) (.var x, ())) fun z => k z.1
private def esA64 (a b : Arg Val i64) (k : Val i64 → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (Op.mk (.add i64) (a, b, ())) fun p => k p.1
private def esS64 (a b : Arg Val i64) (k : Val i64 → Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (Op.mk (.sub i64) (a, b, ())) fun p => k p.1
private def esLd32Off3 (base : Val i64) (cr j : Val i32)
    (k : Val i32 → Expr Val Cont []) : Expr Val Cont [] :=
  esZ64 cr fun zc => esA64 (.var zc) (.imm 3#64) fun c3 =>
  esZ64 j fun zj => esA64 (.var c3) (.var zj) fun idx => esLd32 base (.var idx) k
private def esJnzCmp (o : CmpOp) {n : Nat} (a b : Arg Val (.bits n))
    (e₁ e₂ : Expr Val Cont []) : Expr Val Cont [] :=
  .let_ (Op.mk (.cmp o (.bits n) .bool rfl) (a, b, ())) fun c => .jnz (.var c.1) e₁ e₂
private def esStLmVal (lm tmp i : Val i64) (v : BitVec 32)
    (J : Cont [i64]) : Expr Val Cont [] :=
  esLd32 tmp (.var i) fun ld => esZ64 ld fun zl => esA64 (.var lm) (.var zl) fun dst =>
  .let_ (Op.mk (.trunc 32 8) (.imm v, ())) fun b =>
  .store (t := i8) (.var b.1) (.var dst)
    (esA64 (.var i) (.imm 1#64) fun i1 => .jump J (.var i1, ()))

private def esubMarkFinishAst (hp ll_ptr i2 : BitVec 64) (J : Cont [.bool]) : Expr Val Cont [] :=
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      esSt32 ll_ptr (.var i2) (.imm 0xFFFFFFFF#32)
        (esLd64 hp 968#64 fun ld => esA64 (.var ld) (.imm 1#64) fun n =>
         esSt64 hp 968#64 (.var n) (.jump J (.imm true, ())))) Blocks.nil) fun Js =>
  esLd64 hp 496#64 fun ld => esJnzCmp .ugt (.var ld) (.imm 0#64)
    (esLd64 hp 496#64 fun ld1 => esS64 (.var ld1) (.imm 1#64) fun d =>
     esSt64 hp 496#64 (.var d) (.jump Js.1 ())) (.jump Js.1 ())

private def esubPhase34Ast (ll_ptr new_ref : BitVec 64) (sub : Bool) : Expr Val Cont [] :=
  .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .ret ()) Blocks.nil) fun Jret =>
      esJnzCmp .ult (.var new_ref) (.imm 0x80000000#64)
        (.group (sig := [[i64]]) (fun Jk => Blocks.cons (fun pk =>
            esJnzCmp .ugt (.var pk.1) (.imm 0#64)
              (esIdx4 ll_ptr (.var pk.1) fun dst => esS64 (.var pk.1) (.imm 1#64) fun k1 =>
               esLd32 ll_ptr (.var k1) fun v => .store (t := i32) (.var v) (.var dst)
                 (esS64 (.var pk.1) (.imm 1#64) fun k2 => .jump Jk.1 (.var k2, ())))
              (.let_ (Op.mk (.sext 32 64) (.imm 0#32, ())) fun z =>
               esIdx4 ll_ptr (.var z.1) fun dst =>
               .let_ (Op.mk (.trunc 64 32) (.var new_ref, ())) fun nr32 =>
               .store (t := i32) (.var nr32.1) (.var dst) (.jump Jret.1 ()))) Blocks.nil)
          fun Jk => .jump Jk.1 (.imm 3#64, ())) (.jump Jret.1 ())) Blocks.nil) fun J4 =>
  .jnz (.var sub)
    (.group (sig := [[i64, i64]]) (fun Jp => Blocks.cons (fun pq =>
        esJnzCmp .ult (.var pq.2.1) (.imm 4#64)
          (esLd32 ll_ptr (.var pq.2.1) fun ld =>
           .group (sig := [[i64]]) (fun _ => Blocks.cons (fun pq1 =>
               esA64 (.var pq.2.1) (.imm 1#64) fun p1 =>
               .jump Jp.1 (.var pq1.1, .var p1, ())) Blocks.nil) fun Jpc =>
           esJnzCmp .ne (.var ld) (.imm 0xFFFFFFFF#32)
             (esSt32 ll_ptr (.var pq.1) (.var ld)
                (esA64 (.var pq.1) (.imm 1#64) fun q1 => .jump Jpc.1 (.var q1, ())))
             (.jump Jpc.1 (.var pq.1, ())))
          (.group (sig := [[i64]]) (fun Jq => Blocks.cons (fun pqq =>
              esJnzCmp .ult (.var pqq.1) (.imm 4#64)
                (esSt32 ll_ptr (.var pqq.1) (.imm 0xFFFFFFFF#32)
                   (esA64 (.var pqq.1) (.imm 1#64) fun q1 => .jump Jq.1 (.var q1, ())))
                (.jump J4.1 ())) Blocks.nil)
            fun Jq => .jump Jq.1 (.var pq.1, ()))) Blocks.nil)
      fun Jp => .jump Jp.1 (.imm 0#64, .imm 0#64, ())) (.jump J4.1 ())

private def esubTailAst (lm tmp ll tlen new_ref : BitVec 64) (sub : Bool) : Expr Val Cont [] :=
  .group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
      esJnzCmp .ult (.var p.1) (.var tlen) (esStLmVal lm tmp p.1 0#32 Js.1)
        (esubPhase34Ast ll new_ref sub)) Blocks.nil) fun Js => .jump Js.1 (.imm 0#64, ())

private def esubLoop2bAst (hp ar ll vals lvl rsns i2 : BitVec 64) (sub2 : Bool)
    (cr hdr csz : BitVec 32) (J : Cont [.bool]) : Expr Val Cont [] :=
  .group (sig := [[.bool, i32]]) (fun _ => Blocks.cons (fun pb =>
      .group (sig := [[.bool]]) (fun _ => Blocks.cons (fun p => .jump J (.var p.1, ())) Blocks.nil)
        fun Jm =>
      .jnz (.var pb.1) (.jump Jm.1 (.var sub2, ()))
        (esZ64 cr fun zc => esIdx4 ar (.var zc) fun dst =>
         .let_ (Op.mk (.or i32) (.var hdr, .imm 524288#32, ())) fun nh =>
         .store (t := i32) (.var nh.1) (.var dst)
           (esLd64 hp 472#64 fun ag => esA64 (.var ag) (.imm 3#64) fun ag3 =>
            esZ64 csz fun zcsz => esA64 (.var ag3) (.var zcsz) fun ag' =>
            esSt64 hp 472#64 (.var ag') (esubMarkFinishAst hp ll i2 Jm.1)))) Blocks.nil) fun B2b =>
  .group (sig := [[i32]]) (fun L2b => Blocks.cons (fun pr =>
      esJnzCmp .ult (.var pr.1) (.var csz)
        (esLd32Off3 ar cr pr.1 fun rl =>
         .group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
             .let_ (Op.mk (.add i32) (.var pr.1, .imm 1#32, ())) fun r1 =>
             .jump L2b.1 (.var r1.1, ())) Blocks.nil) fun Jc =>
         esZ64 rl fun zrl => esLd64 hp 776#64 fun cv =>
         .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun s1 =>
         .let_ (Op.mk (.shl i64) (.var cv, .var s1.1, ())) fun nl =>
         esJnzCmp .ult (.var zrl) (.var nl.1)
           (esZ64 rl fun zrl1 => esA64 (.var vals) (.var zrl1) fun vp => .load i8 (.var vp) fun v =>
            .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z8 =>
            .let_ (Op.mk (.sext 8 32) (.var v, ())) fun sv =>
            .let_ (Op.mk (.sext 8 32) (.var z8.1, ())) fun sz =>
            esJnzCmp .sgt (.var sv.1) (.var sz.1)
              (.let_ (Op.mk (.lshr i32) (.var rl, .imm 1#32, ())) fun vr =>
               esZ64 vr.1 fun zvr => esLd32 lvl (.var zvr) fun lv =>
               esJnzCmp .ugt (.var lv) (.imm 0#32)
                 (.let_ (Op.mk (.lshr i32) (.var rl, .imm 1#32, ())) fun vr1 =>
                  esZ64 vr1.1 fun zvr1 => esLd32 rsns (.var zvr1) fun rs =>
                  esJnzCmp .eq (.var rs) (.var cr)
                    (.jump B2b.1 (.imm true, .var pr.1, ())) (.jump Jc.1 ()))
                 (.jump Jc.1 ())) (.jump Jc.1 ())) (.jump Jc.1 ()))
        (.jump B2b.1 (.imm false, .var pr.1, ()))) Blocks.nil)
    fun L2b => .jump L2b.1 (.imm 0#32, ())

private def esubLoop2aAst (hp lm ar ll vals lvl rsns tlen i2 : BitVec 64) (sub2 : Bool)
    (cr hdr csz : BitVec 32) (J : Cont [.bool]) : Expr Val Cont [] :=
  esZ64 csz fun zcsz =>
  .group (sig := [[i64, i64, i32]]) (fun _ => Blocks.cons (fun pb =>
      .group (sig := [[.bool]]) (fun _ => Blocks.cons (fun p => .jump J (.var p.1, ())) Blocks.nil)
        fun J2n =>
      esJnzCmp .eq (.var pb.1) (.imm 0#64)
        (esubLoop2bAst hp ar ll vals lvl rsns i2 sub2 cr hdr csz J2n.1)
        (.jump J2n.1 (.var sub2, ()))) Blocks.nil) fun B2a =>
  .group (sig := [[i64, i64, i32]]) (fun L2a => Blocks.cons (fun pl =>
      esJnzCmp .ult (.var pl.2.2.1) (.var csz)
        (.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun pc =>
            .let_ (Op.mk (.add i32) (.var pl.2.2.1, .imm 1#32, ())) fun j1 =>
            .jump L2a.1 (.var pc.1, .var pc.2.1, .var j1.1, ())) Blocks.nil) fun Jc =>
         esLd32Off3 ar cr pl.2.2.1 fun lit => esZ64 lit fun zl =>
         esA64 (.var lm) (.var zl) fun mp => .load i8 (.var mp) fun mv =>
         .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun z8 =>
         .let_ (Op.mk (.zext 8 32) (.var mv, ())) fun umv =>
         .let_ (Op.mk (.zext 8 32) (.var z8.1, ())) fun uz8 =>
         esJnzCmp .ne (.var umv.1) (.var uz8.1)
           (esS64 (.var pl.1) (.imm 1#64) fun n1 => esJnzCmp .eq (.var n1) (.imm 0#64)
              (.jump B2a.1 (.var n1, .var pl.2.1, .var pl.2.2.1, ()))
              (.jump Jc.1 (.var n1, .var pl.2.1, ())))
           (esS64 (.var pl.2.1) (.imm 1#64) fun r1 => esJnzCmp .ult (.var r1) (.var pl.1)
              (.jump B2a.1 (.var pl.1, .var r1, .var pl.2.2.1, ()))
              (.jump Jc.1 (.var pl.1, .var r1, ()))))
        (.jump B2a.1 (.var pl.1, .var pl.2.1, .var pl.2.2.1, ()))) Blocks.nil)
    fun L2a => .jump L2a.1 (.var tlen, .var zcsz, .imm 0#32, ())

private def esubLoop2Ast (hp lm tmp ar ll vals lvl rsns tlen new_ref : BitVec 64) :
    Expr Val Cont [] :=
  .group (sig := [[i64, .bool]]) (fun J2 => Blocks.cons (fun p =>
      esJnzCmp .ult (.var p.1) (.imm 4#64)
        (esLd32 ll (.var p.1) fun cr =>
         .group (sig := [[.bool]]) (fun _ => Blocks.cons (fun ps =>
             esA64 (.var p.1) (.imm 1#64) fun i1 =>
             .jump J2.1 (.var i1, .var ps.1, ())) Blocks.nil) fun J2s =>
         esJnzCmp .ne (.var cr) (.imm 0xFFFFFFFF#32)
           (esZ64 cr fun zc => esA64 (.var zc) (.imm 3#64) fun c3 =>
            esLd64 hp 48#64 fun al => esJnzCmp .ule (.var c3) (.var al)
              (esZ64 cr fun zc1 => esLd32 ar (.var zc1) fun hdr =>
               esZ64 cr fun zc2 => esA64 (.var zc2) (.imm 2#64) fun c2 =>
               esLd32 ar (.var c2) fun csz =>
               .group (sig := [[.bool]]) (fun _ => Blocks.cons (fun pi =>
                   .jump J2s.1 (.var pi.1, ())) Blocks.nil) fun J2i =>
               .let_ (Op.mk (.and i32) (.var hdr, .imm 524288#32, ())) fun hg =>
               esJnzCmp .eq (.var hg.1) (.imm 0#32)
                 (.let_ (Op.mk (.and i32) (.var hdr, .imm 4194304#32, ())) fun hr =>
                  esJnzCmp .ne (.var hr.1) (.imm 0#32)
                    (esZ64 csz fun zsz => esJnzCmp .ugt (.var zsz) (.var tlen)
                       (esZ64 cr fun zc3 => esA64 (.var zc3) (.imm 3#64) fun c3' =>
                        esZ64 csz fun zsz' => esA64 (.var c3') (.var zsz') fun cend =>
                        esLd64 hp 48#64 fun al' => esJnzCmp .ule (.var cend) (.var al')
                          (esubLoop2aAst hp lm ar ll vals lvl rsns tlen p.1 p.2.1 cr hdr csz J2i.1)
                          (.jump J2i.1 (.var p.2.1, ()))) (.jump J2i.1 (.var p.2.1, ())))
                    (.jump J2i.1 (.var p.2.1, ()))) (.jump J2i.1 (.var p.2.1, ())))
              (.jump J2s.1 (.var p.2.1, ()))) (.jump J2s.1 (.var p.2.1, ())))
        (esubTailAst lm tmp ll tlen new_ref p.2.1)) Blocks.nil)
    fun J2 => .jump J2.1 (.imm 0#64, .imm false, ())

private def esubMainAst (hp new_ref : BitVec 64) : Expr Val Cont [] :=
  esLd64 hp 808#64 fun lm => esLd64 hp 136#64 fun tmp => esLd64 hp 112#64 fun ar =>
  esLd64 hp 936#64 fun ll => esLd64 hp 64#64 fun vals => esLd64 hp 80#64 fun lvl =>
  esLd64 hp 88#64 fun rsns => esLd64 hp 192#64 fun tlen =>
  .group (sig := [[i64]]) (fun J1 => Blocks.cons (fun p =>
      esJnzCmp .ult (.var p.1) (.var tlen) (esStLmVal lm tmp p.1 1#32 J1.1)
        (esubLoop2Ast hp lm tmp ar ll vals lvl rsns tlen new_ref)) Blocks.nil)
    fun J1 => .jump J1.1 (.imm 0#64, ())

/-! ## 2. Fused `O(1)` Head-Step & `EsubMem` Combinators -/

section HeadKit
variable {Γ : Env} {Q : Post []} {X : XPost} {hp ag nr es : BitVec 64} {h : FullHdr}
  {lm vals : List (BitVec 8)} {tmp ar ll lvl rsns : List (BitVec 32)}
  {R : Mem 64 → Prop} {m : Mem 64}

private theorem es_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont []}
    (hoff : off + 8 ≤ 1152)
    (hslice : ((eagerSubsumeHdr h ag nr es).toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : EsubMem hp h ag nr es lm vals tmp ar ll lvl rsns R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (esLd64 hp (BitVec.ofNat 64 off) k) m :=
  head_wp_add rfl rfl ⟨val, es_ld_l4 hm fun a => es_ld_l4 a (es_hdr_ld_base hoff hslice), hk⟩
private theorem es_st_hdr {ag' nr' es' v0 : BitVec 64} {off : Nat} {v : Arg Val i64}
    {k : Expr Val Cont []} (hoff : off + 8 ≤ 1152)
    (hslice : ((eagerSubsumeHdr h ag nr es).toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : (eagerSubsumeHdr h ag nr es).toBytes.take off ++ Int.toBytes 8 v.val.toInt ++
      (eagerSubsumeHdr h ag nr es).toBytes.drop (off + 8) = (eagerSubsumeHdr h ag' nr' es').toBytes)
    (hm : EsubMem hp h ag nr es lm vals tmp ar ll lvl rsns R m)
    (hk : ∀ m', EsubMem hp h ag' nr' es' lm vals tmp ar ll lvl rsns R m' → wp Γ Q X k m') :
    wp Γ Q X (esSt64 hp (BitVec.ofNat 64 off) v k) m :=
  let hs := es_st_l4 hm fun a => es_st_l4 a (es_hdr_st_base hoff hslice hupd)
  head_wp_add rfl rfl ⟨hs.1, hk _ hs.2⟩
private theorem es_ld_lm {idx : BitVec 64} {n : Nat} {k : Val i8 → Expr Val Cont []}
    (hn : idx.toNat = n) (hlt : n < lm.length)
    (hm : EsubMem hp h ag nr es lm vals tmp ar ll lvl rsns R m) (hk : wp Γ Q X (k (lm[n]'hlt)) m) :
    wp Γ Q X (esA64 (.var h.lit_mark) (.var idx) fun p => .load i8 (.var p) k) m :=
  head_wp_add rfl rfl ⟨lm[n]'hlt, (es_addr1 hn).symm ▸
    es_ld_l4 hm fun a => es_ld_l2 a fun b => es_ld_l b (es_ld_r (t := i8) (by decide) hlt), hk⟩
private theorem es_st_lm_step {i : BitVec 64} {v : BitVec 32} {J : Cont [i64]}
    (hi_tmp : i.toNat < tmp.length) (hlit : (tmp[i.toNat]'hi_tmp).toNat < lm.length)
    (hm : EsubMem hp h ag nr es lm vals tmp ar ll lvl rsns R m)
    (hk : ∀ m', EsubMem hp h ag nr es (lm.set (tmp[i.toNat]'hi_tmp).toNat (v.setWidth 8))
      vals tmp ar ll lvl rsns R m' → J (i + 1#64, ()) m') :
    wp Γ Q X (esStLmVal h.lit_mark h.tmp_lits i v J) m := by
  unfold esStLmVal esLd32 esIdx4 esZ64 esA64
  refine head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨tmp[i.toNat]'hi_tmp, (es_addr4 rfl).symm ▸
    es_ld_l4 hm fun a => es_ld_l2 a (es_ld_r (t := i32) (by decide) hi_tmp),
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) ?_⟩
  have hs := es_st_l4 hm fun a => es_st_l2 a fun b =>
    es_st_l b (es_st_r (t := i8) (v.setWidth 8) (by decide) hlit)
  exact ⟨(es_addr1 (es_z64 _)).symm ▸ hs.1, head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
    hk _ ((es_addr1 (es_z64 _)).symm ▸ hs.2)⟩
private theorem es_ld_ar {idx : Arg Val i64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hn : idx.val.toNat = n) (hlt : n < ar.length)
    (hm : EsubMem hp h ag nr es lm vals tmp ar ll lvl rsns R m) (hk : wp Γ Q X (k (ar[n]'hlt)) m) :
    wp Γ Q X (esLd32 h.arena idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨ar[n]'hlt, (es_addr4 hn).symm ▸
    es_ld_l4 hm fun a => es_ld_l a (es_ld_r (t := i32) (by decide) hlt), hk⟩
private theorem es_ld_ar_off3 {cr j : BitVec 32} {k : Val i32 → Expr Val Cont []}
    (hlt : cr.toNat + 3 + j.toNat < ar.length)
    (hm : EsubMem hp h ag nr es lm vals tmp ar ll lvl rsns R m)
    (hk : wp Γ Q X (k (ar[cr.toNat + 3 + j.toNat]'hlt)) m) :
    wp Γ Q X (esLd32Off3 h.arena cr j k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <|
    head_wp_add rfl rfl <| es_ld_ar (es_z64_add3 cr j) hlt hm hk
private theorem es_ld_ll {idx : Arg Val i64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hn : idx.val.toNat = n) (hlt : n < ll.length)
    (hm : EsubMem hp h ag nr es lm vals tmp ar ll lvl rsns R m) (hk : wp Γ Q X (k (ll[n]'hlt)) m) :
    wp Γ Q X (esLd32 h.last_learned idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨ll[n]'hlt, (es_addr4 hn).symm ▸
    es_ld_l4 hm (es_ld_r (t := i32) (by decide) hlt), hk⟩
private theorem es_st_ll {idx : Arg Val i64} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont []}
    (hn : idx.val.toNat = n) (hlt : n < ll.length)
    (hm : EsubMem hp h ag nr es lm vals tmp ar ll lvl rsns R m)
    (hk : ∀ m', EsubMem hp h ag nr es lm vals tmp ar (ll.set n v.val) lvl rsns R m' →
      wp Γ Q X k m') : wp Γ Q X (esSt32 h.last_learned idx v k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    let hs := es_st_l4 hm (es_st_r (t := i32) v.val (by decide) hlt)
    ⟨(es_addr4 hn).symm ▸ hs.1, hk _ ((es_addr4 hn).symm ▸ hs.2)⟩
private theorem es_ld_vals {idx : BitVec 64} {n : Nat} {k : Val i8 → Expr Val Cont []}
    (hn : idx.toNat = n) (hlt : n < vals.length)
    (hm : EsubMem hp h ag nr es lm vals tmp ar ll lvl rsns R m)
    (hk : wp Γ Q X (k (vals[n]'hlt)) m) :
    wp Γ Q X (esA64 (.var h.values) (.var idx) fun p => .load i8 (.var p) k) m :=
  head_wp_add rfl rfl ⟨vals[n]'hlt, (es_addr1 hn).symm ▸
    es_ld_l2 hm fun a => es_ld_l a (es_ld_r (t := i8) (by decide) hlt), hk⟩
private theorem es_ld_lvl {idx : Arg Val i64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hn : idx.val.toNat = n) (hlt : n < lvl.length)
    (hm : EsubMem hp h ag nr es lm vals tmp ar ll lvl rsns R m) (hk : wp Γ Q X (k (lvl[n]'hlt)) m) :
    wp Γ Q X (esLd32 h.level idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨lvl[n]'hlt, (es_addr4 hn).symm ▸
    es_ld_l2 hm (es_ld_r (t := i32) (by decide) hlt), hk⟩
private theorem es_ld_rsns {idx : Arg Val i64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hn : idx.val.toNat = n) (hlt : n < rsns.length)
    (hm : EsubMem hp h ag nr es lm vals tmp ar ll lvl rsns R m)
    (hk : wp Γ Q X (k (rsns[n]'hlt)) m) : wp Γ Q X (esLd32 h.reason idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl ⟨rsns[n]'hlt, (es_addr4 hn).symm ▸
    es_ld_l hm (es_ld_r (t := i32) (by decide) hlt), hk⟩
private theorem es_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (esJnzCmp .ult a b e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem es_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (esJnzCmp .ugt a b e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem es_jnz_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (esJnzCmp .ule a b e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem es_jnz_sgt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.slt va = true → wp Γ Q X e₁ m) (hF : vb.slt va = false → wp Γ Q X e₂ m) :
    wp Γ Q X (esJnzCmp .sgt a b e₁ e₂) m :=
  head_wp_cmp_sgt ha hb <| head_wp_jnz rfl hT hF
private theorem es_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (esJnzCmp .eq a b e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem es_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (esJnzCmp .ne a b e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem es_group_fwd {J : Cont [.bool]} {entry : Tup Cont [[.bool]] → Expr Val Cont []}
    (h : ∀ J' : Cont [.bool], (∀ b m', J (b, ()) m' → J' (b, ()) m') →
      wp Γ Q X (entry (J', ())) m) :
    wp Γ Q X (.group (sig := [[.bool]])
      (fun _ => Blocks.cons (fun p => .jump J (.var p.1, ())) Blocks.nil) entry) m :=
  wp_join_state1 (t := .bool) (fun b : Bool => b) (fun b m' => J (b, ()) m')
    (fun _ _ _ hb => head_wp_jump rfl rfl hb) h

/-! ## 3. Factored Phase WP Proofs -/

private theorem esub_mark_finish_wp {J : Cont [.bool]} {i2 : BitVec 64}
    (hi2_16 : i2.toNat < 16) (hll_len : ll.length = 16)
    (hm0 : EsubMem hp h ag nr es lm vals tmp ar ll lvl rsns R m)
    (hJ : ∀ (nr' : BitVec 64) (m' : Mem 64),
      EsubMem hp h ag nr' (es + 1#64) lm vals tmp ar (ll.set i2.toNat 0xFFFFFFFF#32) lvl rsns R m' →
      J (true, ()) m') :
    wp Γ Q X (esubMarkFinishAst hp h.last_learned i2 J) m := by
  unfold esubMarkFinishAst
  have hi2_lt : i2.toNat < ll.length := hll_len.symm ▸ hi2_16
  refine wp_join_state0
    (fun nr' m1 => EsubMem hp h ag nr' es lm vals tmp ar ll lvl rsns R m1) ?_ ?_
  · intro _ nr' m1 hm1; rw [Blocks.get_here]
    exact es_st_ll rfl hi2_lt hm1 fun m2 hm2 =>
      es_ld_hdr (by decide) (eagerSubsumeHdr h ag nr' es).slice_eager_sub_cnt hm2 <|
      head_wp_add rfl rfl <| es_st_hdr (ag' := ag) (nr' := nr') (es' := es + 1#64) (by decide)
        (eagerSubsumeHdr h ag nr' es).slice_eager_sub_cnt
        (by dsimp only [Arg.val]
            rw [(eagerSubsumeHdr h ag nr' es).set_eager_sub_cnt_toBytes, es_hdr_set_es]; rfl) hm2
        fun m3 hm3 => head_wp_jump rfl rfl (hJ nr' m3 hm3)
  · intro _ hJnr
    exact es_ld_hdr (by decide) (eagerSubsumeHdr h ag nr es).slice_num_redundant hm0 <|
      es_jnz_ugt rfl rfl
        (fun _ => es_ld_hdr (by decide) (eagerSubsumeHdr h ag nr es).slice_num_redundant hm0 <|
          head_wp_sub rfl rfl <| es_st_hdr (ag' := ag) (nr' := nr - 1#64) (es' := es) (by decide)
            (eagerSubsumeHdr h ag nr es).slice_num_redundant
            (by dsimp only [Arg.val]
                rw [(eagerSubsumeHdr h ag nr es).set_num_redundant_toBytes, es_hdr_set_nr]; rfl) hm0
            fun m1 hm1 => head_wp_jump rfl rfl (hJnr (nr - 1#64) m1 hm1))
        (fun _ => head_wp_jump rfl rfl (hJnr nr m hm0))

private theorem esub_phase34_wp {new_ref : BitVec 64} {sub : Bool}
    (hll0_len : ll.length = 16)
    (hll0_wf : LastLearnedWf (eagerSubsumeHdr h ag nr es) ar ll)
    (hnr_ok : new_ref.toNat < 0x80000000 →
      new_ref.toNat ∈ arenaClauseRefs (eagerSubsumeHdr h ag nr es) ar)
    (hm3 : EsubMem hp h ag nr es lm vals tmp ar ll lvl rsns R m)
    (hQ : ∀ ll5 m5, ll5.length = 16 → LastLearnedWf (eagerSubsumeHdr h ag nr es) ar ll5 →
      EsubMem hp h ag nr es lm vals tmp ar ll5 lvl rsns R m5 → Q () m5) :
    wp Γ Q X (esubPhase34Ast h.last_learned new_ref sub) m := by
  let h2 := eagerSubsumeHdr h ag nr es; unfold esubPhase34Ast
  refine wp_join_state0 (fun (ll4 : List (BitVec 32)) m4 =>
    ll4.length = 16 ∧ LastLearnedWf h2 ar ll4 ∧
    EsubMem hp h ag nr es lm vals tmp ar ll4 lvl rsns R m4) ?_ ?_
  · intro _ ll4 m4 ⟨hll4_len, hll4_wf, hm4⟩; rw [Blocks.get_here]
    refine wp_join_state0 (fun (ll5 : List (BitVec 32)) m5 =>
      ll5.length = 16 ∧ LastLearnedWf h2 ar ll5 ∧
      EsubMem hp h ag nr es lm vals tmp ar ll5 lvl rsns R m5) ?_ ?_
    · intro _ ll5 m5 ⟨hll5_len, hll5_wf, hm5⟩; rw [Blocks.get_here]
      exact head_wp_ret rfl (hQ ll5 m5 hll5_len hll5_wf hm5)
    · intro _ hJ5
      refine es_jnz_ult rfl rfl (fun hnr_lt => ?_)
        (fun _ => head_wp_jump rfl rfl (hJ5 ll4 m4 ⟨hll4_len, hll4_wf, hm4⟩))
      have hnr_ref : new_ref.toNat ∈ arenaClauseRefs h2 ar := hnr_ok hnr_lt
      refine wp_while_state1 (fun st : BitVec 64 × List (BitVec 32) => st.1) (fun st => st.1.toNat)
        (fun st mk => st.1.toNat ≤ 3 ∧ st.2.length = 16 ∧ LastLearnedWf h2 ar st.2 ∧
          EsubMem hp h ag nr es lm vals tmp ar st.2 lvl rsns R mk)
        (fun _ hJk => head_wp_jump rfl rfl <| hJk (3#64, ll4) m4
          ⟨Nat.le_refl _, hll4_len, hll4_wf, hm4⟩) ?_
      rintro _ ⟨kv, llk⟩ mk ⟨hk_le, hllk_len, hllk_wf, hmk⟩ ihk; rw [Blocks.get_here]
      refine es_jnz_ugt rfl rfl (fun hk_pos => ?_) (fun _ => ?_)
      · have hk_lt : kv.toNat < llk.length := hllk_len.symm ▸ Nat.lt_of_le_of_lt hk_le (by decide)
        have hk1_lt : kv.toNat - 1 < llk.length := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hk_lt
        have hk_sub : (kv - 1#64).toNat = kv.toNat - 1 := es_sub1_64 hk_pos
        refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_sub rfl rfl <|
          es_ld_ll hk_sub hk1_lt hmk ?_
        have hs := es_st_l4 hmk (es_st_r (t := i32) (llk[kv.toNat - 1]'hk1_lt) (by decide) hk_lt)
        refine ⟨(es_addr4 rfl).symm ▸ hs.1, head_wp_sub rfl rfl <| head_wp_jump rfl rfl ?_⟩
        exact ihk (kv - 1#64, llk.set kv.toNat (llk[kv.toNat - 1]'hk1_lt)) _
          (hk_sub.symm ▸ Nat.sub_lt hk_pos (by decide))
          ⟨hk_sub.symm ▸ Nat.le_trans (Nat.sub_le _ 1) hk_le, List.length_set.trans hllk_len,
            lastLearnedWf_shift_step hllk_wf hk_pos (Nat.lt_of_le_of_lt hk_le (by decide))
              (hllk_len.symm ▸ (by decide)), (es_addr4 rfl).symm ▸ hs.2⟩
      · have h0_lt : 0 < llk.length := hllk_len.symm ▸ (by decide)
        refine head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          head_wp_trunc rfl (by decide) ?_
        have hs := es_st_l4 hmk (es_st_r (t := i32) (new_ref.setWidth 32) (by decide) h0_lt)
        refine ⟨(es_addr4 rfl).symm ▸ hs.1, head_wp_jump rfl rfl ?_⟩
        have hnr_tr := es_tr32 (Nat.lt_trans hnr_lt (by decide))
        exact hJ5 (llk.set 0 (new_ref.setWidth 32)) _ ⟨List.length_set.trans hllk_len,
          lastLearnedWf_set_mem hllk_wf (Or.inr (hnr_tr.symm ▸ hnr_ref)),
          (es_addr4 rfl).symm ▸ hs.2⟩
  · intro _ hJ4
    refine head_wp_jnz rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl (hJ4 ll m ⟨hll0_len, hll0_wf, hm3⟩))
    refine wp_while_state
      (fun st : BitVec 64 × BitVec 64 × List (BitVec 32) => (st.1, st.2.1, ()))
      (fun st => 4 - st.2.1.toNat)
      (fun st mp => st.1.toNat ≤ st.2.1.toNat ∧ st.2.1.toNat ≤ 4 ∧ st.2.2.length = 16 ∧
        LastLearnedWf h2 ar st.2.2 ∧ EsubMem hp h ag nr es lm vals tmp ar st.2.2 lvl rsns R mp)
      (fun _ hJp => head_wp_jump rfl rfl <|
        hJp (0#64, 0#64, ll) m ⟨Nat.le_refl _, Nat.zero_le _, hll0_len, hll0_wf, hm3⟩) ?_
    rintro _ ⟨qv, pv, llp⟩ mp ⟨hq_le, hp_le, hllp_len, hllp_wf, hmp⟩ ihp; rw [Blocks.get_here]
    refine es_jnz_ult rfl rfl (fun hp_lt => ?_) (fun _ => ?_)
    · have hp_16 : pv.toNat < llp.length := hllp_len.symm ▸ Nat.lt_trans hp_lt (by decide)
      have hq_16 : qv.toNat < llp.length := Nat.lt_of_le_of_lt hq_le hp_16
      have hp1 := es_add1_64 (Nat.lt_trans (Nat.add_lt_add_right hp_lt 1) (by decide))
      refine es_ld_ll rfl hp_16 hmp <| wp_join_state1 (t := i64)
        (fun st : BitVec 64 × List (BitVec 32) => st.1)
        (fun st mp' => st.1.toNat ≤ pv.toNat + 1 ∧ st.2.length = 16 ∧ LastLearnedWf h2 ar st.2 ∧
          EsubMem hp h ag nr es lm vals tmp ar st.2 lvl rsns R mp') ?_ ?_
      · rintro _ ⟨qv', llp'⟩ mp' ⟨hq'_le, hllp'_len, hllp'_wf, hmp'⟩; rw [Blocks.get_here]
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ihp (qv', pv + 1#64, llp') mp'
          (hp1.symm ▸ es_sub_succ hp_lt)
          ⟨hp1.symm ▸ hq'_le, hp1.symm ▸ Nat.succ_le_of_lt hp_lt, hllp'_len, hllp'_wf, hmp'⟩
      · intro _ hJpc
        refine es_jnz_ne rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl <|
          hJpc (qv, llp) mp ⟨Nat.le_succ_of_le hq_le, hllp_len, hllp_wf, hmp⟩)
        let crp := llp[pv.toNat]'hp_16
        have hcrp_mem : crp = 0xFFFFFFFF#32 ∨ crp.toNat ∈ arenaClauseRefs h2 ar := by
          have hw := hllp_wf pv.toNat (Nat.lt_trans hp_lt (by decide))
          rwa [List.getElem?_eq_getElem hp_16, Option.getD_some] at hw
        have hq1 := es_add1_64
          (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt hq_le hp_lt) 1) (by decide))
        exact es_st_ll rfl hq_16 hmp fun mp' hmp' => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hJpc (qv + 1#64, llp.set qv.toNat crp) mp'
            ⟨hq1.symm ▸ Nat.add_le_add_right hq_le 1, List.length_set.trans hllp_len,
              lastLearnedWf_set_mem hllp_wf hcrp_mem, hmp'⟩
    · refine wp_while_state1 (fun st : BitVec 64 × List (BitVec 32) => st.1)
        (fun st => 4 - st.1.toNat)
        (fun st mq => st.1.toNat ≤ 4 ∧ st.2.length = 16 ∧ LastLearnedWf h2 ar st.2 ∧
          EsubMem hp h ag nr es lm vals tmp ar st.2 lvl rsns R mq)
        (fun _ hJq => head_wp_jump rfl rfl <|
          hJq (qv, llp) mp ⟨Nat.le_trans hq_le hp_le, hllp_len, hllp_wf, hmp⟩) ?_
      rintro _ ⟨qq, llq⟩ mq ⟨hqq_le, hllq_len, hllq_wf, hmq⟩ ihq; rw [Blocks.get_here]
      refine es_jnz_ult rfl rfl (fun hqq_lt => ?_)
        (fun _ => head_wp_jump rfl rfl (hJ4 llq mq ⟨hllq_len, hllq_wf, hmq⟩))
      have hqq_16 : qq.toNat < llq.length := hllq_len.symm ▸ Nat.lt_trans hqq_lt (by decide)
      have hqq1 := es_add1_64 (Nat.lt_trans (Nat.add_lt_add_right hqq_lt 1) (by decide))
      exact es_st_ll rfl hqq_16 hmq fun mq' hmq' => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        ihq (qq + 1#64, llq.set qq.toNat 0xFFFFFFFF#32) mq'
          (hqq1.symm ▸ es_sub_succ hqq_lt) ⟨hqq1.symm ▸ Nat.succ_le_of_lt hqq_lt,
            List.length_set.trans hllq_len, lastLearnedWf_set_sentinel hllq_wf qq.toNat, hmq'⟩

private theorem esub_tail_wp {new_ref : BitVec 64} {lm0 : List (BitVec 8)}
    {ar0 : List (BitVec 32)} {sub2 : Bool}
    (hmv : h.max_vars.toNat < 2 * 2 ^ 28) (htl_le : h.tmp_len.toNat ≤ h.max_vars.toNat)
    (htmp_len : tmp.length = h.max_vars.toNat)
    (htmp_lt : ∀ k < h.tmp_len.toNat, (tmp[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat)
    (hlm0_len : lm0.length = 2 * h.max_vars.toNat)
    (hlm0_zero : ∀ l < 2 * h.max_vars.toNat, lm0[l]?.getD 0#8 = 0#8)
    (hlm1_len : lm.length = 2 * h.max_vars.toNat)
    (hlm1_sub : ∀ l < 2 * h.max_vars.toNat, lm[l]?.getD 0#8 ≠ 0#8 →
      ∃ j < h.tmp_len.toNat, (tmp[j]?.getD 0#32).toNat = l)
    (hrel2 : EagerSubsumeArenaRel h vals lvl rsns ar0 ar) (hll2_len : ll.length = 16)
    (hll2_wf : LastLearnedWf (eagerSubsumeHdr h ag nr es) ar ll)
    (hnr_ok : new_ref.toNat < 0x80000000 → new_ref.toNat ∈ arenaClauseRefs h ar0)
    (hm2 : EsubMem hp h ag nr es lm vals tmp ar ll lvl rsns R m)
    (hQ : ∀ (ag' nr' es' : BitVec 64) (ar' ll' : List (BitVec 32)) (m' : Mem 64),
      let h' := eagerSubsumeHdr h ag' nr' es'
      EagerSubsumeArenaRel h vals lvl rsns ar0 ar' → ll'.length = 16 → LastLearnedWf h' ar' ll' →
      (EagerSubsumeMem hp h' lm0 vals tmp ar' ll' lvl rsns ⋆ R) m' → Q () m') :
    wp Γ Q X (esubTailAst h.lit_mark h.tmp_lits h.last_learned h.tmp_len new_ref sub2) m := by
  unfold esubTailAst
  refine wp_while_state1 (fun st : BitVec 64 × List (BitVec 8) => st.1)
    (fun st => h.tmp_len.toNat - st.1.toNat)
    (fun st m3 => st.1.toNat ≤ h.tmp_len.toNat ∧ st.2.length = 2 * h.max_vars.toNat ∧
      (∀ l < 2 * h.max_vars.toNat, st.2[l]?.getD 0#8 ≠ 0#8 →
        (∃ j < h.tmp_len.toNat, (tmp[j]?.getD 0#32).toNat = l) ∧
        (∀ j < st.1.toNat, (tmp[j]?.getD 0#32).toNat ≠ l)) ∧
      EsubMem hp h ag nr es st.2 vals tmp ar ll lvl rsns R m3)
    (fun _ hJ3 => head_wp_jump rfl rfl <| hJ3 (0#64, lm) m ⟨Nat.zero_le _, hlm1_len,
      fun l hl hnz => ⟨hlm1_sub l hl hnz, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩, hm2⟩) ?_
  rintro _ ⟨i3, lm3⟩ m3 ⟨hi3_le, hlm3_len, hlm3_inv, hm3⟩ ih3; rw [Blocks.get_here]
  refine es_jnz_ult rfl rfl (fun hi3_lt => ?_) (fun hge => ?_)
  · have hi3_tmp : i3.toNat < tmp.length := htmp_len.symm ▸ Nat.lt_of_lt_of_le hi3_lt htl_le
    have hlit_lt : (tmp[i3.toNat]'hi3_tmp).toNat < 2 * h.max_vars.toNat := by
      have hw := htmp_lt i3.toNat hi3_lt
      rwa [List.getElem?_eq_getElem hi3_tmp, Option.getD_some] at hw
    have hi3_1 : (i3 + 1#64).toNat = i3.toNat + 1 := es_add1_64
      (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hi3_lt htl_le))
        (Nat.lt_trans hmv (by decide)))
    refine es_st_lm_step hi3_tmp (hlm3_len.symm ▸ hlit_lt) hm3 fun m3' hm3' =>
      ih3 (i3 + 1#64, lm3.set (tmp[i3.toNat]'hi3_tmp).toNat 0#8) m3'
        (hi3_1.symm ▸ es_sub_succ hi3_lt)
        ⟨hi3_1.symm ▸ Nat.succ_le_of_lt hi3_lt, List.length_set.trans hlm3_len, ?_, hm3'⟩
    rw [hi3_1]
    have hget : (tmp[i3.toNat]?.getD 0#32).toNat = (tmp[i3.toNat]'hi3_tmp).toNat := by
      rw [List.getElem?_eq_getElem hi3_tmp, Option.getD_some]
    rw [← hget]; exact eagerSub_lm_clear_step hlm3_len (hget ▸ hlit_lt) hlm3_inv
  · have hi3_eq : i3.toNat = h.tmp_len.toNat := Nat.le_antisymm hi3_le hge
    have hlm3_eq : lm3 = lm0 := list_bv8_eq_of_zero hlm3_len hlm0_len (fun l hl =>
      Classical.byContradiction fun hnz => by
        obtain ⟨⟨j, hj, hje⟩, hnone⟩ := hlm3_inv l hl hnz; exact hnone j (hi3_eq ▸ hj) hje)
      hlm0_zero
    exact esub_phase34_wp hll2_len hll2_wf (fun hlt => hrel2.refs_eq.symm ▸ hnr_ok hlt)
      (hlm3_eq ▸ hm3) fun ll5 m5 hll5_len hll5_wf hm5 => hQ ag nr es ar ll5 m5 hrel2 hll5_len
        hll5_wf hm5

private theorem esub_loop2b_wp {J : Cont [.bool]} {i2 : BitVec 64} {sub2 : Bool}
    {ar0 : List (BitVec 32)} {cr hdr csz : BitVec 32}
    (hmv : h.max_vars.toNat < 2 * 2 ^ 28) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat) (hlvl_len : lvl.length = h.max_vars.toNat)
    (hrs_len : rsns.length = h.max_vars.toNat) (hi2_lt : i2.toNat < 16)
    (hll2_len : ll.length = 16) (har2_len : ar.length = h.arena_cap.toNat)
    (hrel2 : EagerSubsumeArenaRel h vals lvl rsns ar0 ar) (hast2 : ArenaStructInv h ar)
    (hll2_wf : LastLearnedWf (eagerSubsumeHdr h ag nr es) ar ll)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs h ar) (hcr_lt_ar : cr.toNat < ar.length)
    (hcr_end : cr.toNat + 3 + csz.toNat ≤ ar.length)
    (hng : arenaClauseGarb ar cr.toNat = false) (hhdr_eq : arenaHdr ar cr.toNat = hdr)
    (hcsz_eq : csz.toNat = arenaClauseSize ar cr.toNat)
    (hm2 : EsubMem hp h ag nr es lm vals tmp ar ll lvl rsns R m)
    (hdone : ∀ (sb : Bool) (m' : Mem 64),
      EsubInv hp h lm vals tmp ar0 lvl rsns R m' → J (sb, ()) m')
    (hskip : J (sub2, ()) m) :
    wp Γ Q X (esubLoop2bAst hp h.arena h.last_learned h.values h.level h.reason
      i2 sub2 cr hdr csz J) m := by
  unfold esubLoop2bAst
  have hsh : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat := es_shl1_64
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt hcv_le hmv) (by decide))
      (by decide))
  refine wp_while_break_state (brkTs := [.bool, i32]) (lpTs := [i32])
    (fun st : Bool × BitVec 32 => (st.1, st.2, ()))
    (fun st ma => m = ma ∧ (st.1 = false → ∀ k < csz.toNat,
      ¬ EsubActLit h vals lvl rsns cr (ar[cr.toNat + 3 + k]?.getD 0#32)))
    (fun rj : BitVec 32 => (rj, ())) (fun rj => csz.toNat - rj.toNat)
    (fun rj ma => rj.toNat ≤ csz.toNat ∧ m = ma ∧ ∀ k < rj.toNat,
      ¬ EsubActLit h vals lvl rsns cr (ar[cr.toNat + 3 + k]?.getD 0#32)) ?_ ?_ ?_
  · rintro _ ⟨act, _⟩ ma ⟨rfl, hact⟩; rw [Blocks.get_here]
    refine es_group_fwd fun J2m hfwd => head_wp_jnz rfl
      (fun _ => head_wp_jump rfl rfl (hfwd sub2 m hskip)) fun hactf => ?_
    have hstep_rel := markGarb_eagerSubsumeArenaRel (har2_len.symm ▸ hal_le) hast2 hcr_ref hng
      (esub_nonact_of_scan hcsz_eq (hact hactf))
    refine head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      head_wp_or rfl rfl ?_
    have hs := es_st_l4 hm2 fun a =>
      es_st_l a (es_st_r (t := i32) (hdr ||| 524288#32) (by decide) hcr_lt_ar)
    refine ⟨(es_addr4 (es_z64 cr)).symm ▸ hs.1, ?_⟩
    have hm1 : EsubMem hp h ag nr es lm vals tmp (ar.set cr.toNat (hdr ||| 524288#32)) ll lvl rsns R
        _ := (es_addr4 (es_z64 cr)).symm ▸ hs.2
    refine es_ld_hdr (by decide) (eagerSubsumeHdr h ag nr es).slice_arena_garbage hm1 <|
      head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      es_st_hdr (by decide) (eagerSubsumeHdr h ag nr es).slice_arena_garbage
        (by rw [(eagerSubsumeHdr h ag nr es).set_arena_garbage_toBytes, es_hdr_set_ag]) hm1
        fun m2 hm2 => esub_mark_finish_wp hi2_lt hll2_len hm2 fun nr' m' hm' =>
          hfwd true m' <| hdone true m' ⟨_, nr', _, _, _, hrel2.trans hstep_rel,
            List.length_set.trans hll2_len,
            lastLearnedWf_set_sentinel (lastLearnedWf_of_refs_subset hll2_wf
              fun r hr => hstep_rel.refs_eq.symm ▸ hr) i2.toNat, hhdr_eq.symm ▸ hm'⟩
  · rintro B2b L2b rj ma hB2b hL2b ⟨hrj_le, rfl, hscan⟩; rw [Blocks.get_here]
    refine es_jnz_ult rfl rfl (fun hrj_lt => ?_) (fun hge => head_wp_jump rfl rfl <|
      hB2b (false, rj) m ⟨rfl, fun _ => Nat.le_antisymm hrj_le hge ▸ hscan⟩)
    have hrj_ar : cr.toNat + 3 + rj.toNat < ar.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrj_lt _) hcr_end
    have hrj1 : (rj + 1#32).toNat = rj.toNat + 1 :=
      es_add1_32 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hrj_lt) csz.isLt)
    let rl := ar[cr.toNat + 3 + rj.toNat]'hrj_ar
    refine es_ld_ar_off3 hrj_ar hm2 <| wp_join_state0
      (fun (_ : Unit) mb => m = mb ∧ ¬ EsubActLit h vals lvl rsns cr rl) ?_ ?_
    · rintro _ _ mb ⟨rfl, hnot⟩; rw [Blocks.get_here]
      refine head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hL2b (rj + 1#32) m (hrj1.symm ▸ es_sub_succ hrj_lt)
          ⟨hrj1.symm ▸ Nat.succ_le_of_lt hrj_lt, rfl, fun k hk => ?_⟩
      rw [hrj1] at hk
      by_cases hkr : k = rj.toNat
      · subst hkr; rw [List.getElem?_eq_getElem hrj_ar, Option.getD_some]; exact hnot
      · exact hscan k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkr)
    · intro _ hJc
      refine head_wp_zext rfl (by decide) <|
        es_ld_hdr (by decide) (eagerSubsumeHdr h ag nr es).slice_cur_vars hm2 <|
        head_wp_sext rfl (by decide) <| head_wp_shl_imm (va := h.cur_vars) rfl rfl <|
        es_jnz_ult rfl rfl (fun hlt1 => ?_) (fun hge1 => head_wp_jump rfl rfl <|
          hJc () m ⟨rfl, fun hbad => Nat.not_lt.mpr (es_z64 rl ▸ hsh ▸ hge1) hbad.1⟩)
      have hrl_lt : rl.toNat < 2 * h.cur_vars.toNat := es_z64 rl ▸ hsh ▸ hlt1
      have hrl_vals : rl.toNat < vals.length :=
        hvals_len.symm ▸ Nat.lt_of_lt_of_le hrl_lt (Nat.mul_le_mul_left 2 hcv_le)
      have hrl_d2 : rl.toNat / 2 < h.max_vars.toNat :=
        Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hrl_lt) hcv_le
      refine head_wp_zext rfl (by decide) <| es_ld_vals (es_z64 rl) hrl_vals hm2 <|
        head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
        head_wp_sext rfl (by decide) <| es_jnz_sgt rfl rfl (fun _ => ?_) (fun hvf =>
          head_wp_jump rfl rfl <| hJc () m ⟨rfl, esub_not_act_val (hv := hrl_vals) (by
            dsimp only [Arg.val] at hvf; change (0#32).slt _ = false at hvf; rw [hvf]; decide)⟩)
      have hsh_rl : ((rl >>> (1 : Nat)).setWidth 64).toNat = rl.toNat / 2 :=
        (es_z64 _).trans (es_shr1_32 rl)
      refine head_wp_lshr_imm (va := rl) rfl rfl <| head_wp_zext rfl (by decide) <|
        es_ld_lvl hsh_rl (hlvl_len.symm ▸ hrl_d2) hm2 <| es_jnz_ugt rfl rfl (fun _ => ?_)
          (fun hle => head_wp_jump rfl rfl <| hJc () m ⟨rfl, esub_not_act_lvl (Nat.not_lt.mpr hle)⟩)
      exact head_wp_lshr_imm (va := rl) rfl rfl <| head_wp_zext rfl (by decide) <|
        es_ld_rsns hsh_rl (hrs_len.symm ▸ hrl_d2) hm2 <| es_jnz_eq rfl rfl
          (fun _ => head_wp_jump rfl rfl <| hB2b (true, rj) m ⟨rfl, fun h => Bool.noConfusion h⟩)
          (fun hne => head_wp_jump rfl rfl <| hJc () m ⟨rfl, esub_not_act_rsn hne⟩)
  · intro _ _ _ hL2b
    exact head_wp_jump rfl rfl <| hL2b 0#32 m ⟨Nat.zero_le _, rfl,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

private theorem esub_loop2a_wp {J : Cont [.bool]} {i2 : BitVec 64} {sub2 : Bool}
    {ar0 : List (BitVec 32)} {cr hdr csz : BitVec 32}
    (hmv : h.max_vars.toNat < 2 * 2 ^ 28) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hlm_len : lm.length = 2 * h.max_vars.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat) (hlvl_len : lvl.length = h.max_vars.toNat)
    (hrs_len : rsns.length = h.max_vars.toNat) (hi2_lt : i2.toNat < 16)
    (hll2_len : ll.length = 16) (har2_len : ar.length = h.arena_cap.toNat)
    (hrel2 : EagerSubsumeArenaRel h vals lvl rsns ar0 ar) (hast2 : ArenaStructInv h ar)
    (hll2_wf : LastLearnedWf (eagerSubsumeHdr h ag nr es) ar ll)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs h ar) (hcr_lt_ar : cr.toNat < ar.length)
    (hcr_end : cr.toNat + 3 + csz.toNat ≤ ar.length)
    (hng : arenaClauseGarb ar cr.toNat = false) (hhdr_eq : arenaHdr ar cr.toNat = hdr)
    (hcsz_eq : csz.toNat = arenaClauseSize ar cr.toNat)
    (hm2 : EsubMem hp h ag nr es lm vals tmp ar ll lvl rsns R m)
    (hdone : ∀ (sb : Bool) (m' : Mem 64),
      EsubInv hp h lm vals tmp ar0 lvl rsns R m' → J (sb, ()) m')
    (hskip : J (sub2, ()) m) :
    wp Γ Q X (esubLoop2aAst hp h.lit_mark h.arena h.last_learned h.values h.level h.reason
      h.tmp_len i2 sub2 cr hdr csz J) m := by
  unfold esubLoop2aAst
  refine head_wp_zext rfl (by decide) <| wp_while_break_state (brkTs := [i64, i64, i32])
    (lpTs := [i64, i64, i32])
    (fun st : BitVec 64 × BitVec 64 × BitVec 32 => (st.1, st.2.1, st.2.2, ())) (fun _ ma => m = ma)
    (fun st : BitVec 64 × BitVec 64 × BitVec 32 => (st.1, st.2.1, st.2.2, ()))
    (fun st => csz.toNat - st.2.2.toNat) (fun st ma => st.2.2.toNat ≤ csz.toNat ∧ m = ma) ?_ ?_ ?_
  · rintro _ ⟨nv, _, _⟩ ma rfl; rw [Blocks.get_here]
    exact es_group_fwd fun J2n hfwd => es_jnz_eq rfl rfl
      (fun _ => esub_loop2b_wp hmv hcv_le hal_le hvals_len hlvl_len hrs_len hi2_lt hll2_len
        har2_len hrel2 hast2 hll2_wf hcr_ref hcr_lt_ar hcr_end hng hhdr_eq hcsz_eq hm2
        (fun sb m' hi => hfwd sb m' (hdone sb m' hi)) (hfwd sub2 m hskip))
      (fun _ => head_wp_jump rfl rfl (hfwd sub2 m hskip))
  · rintro B2a L2a ⟨nv, rv, jv⟩ ma hB2a hL2a ⟨hj_le, rfl⟩; rw [Blocks.get_here]
    refine es_jnz_ult rfl rfl (fun hj_lt => ?_)
      (fun _ => head_wp_jump rfl rfl (hB2a (nv, rv, jv) m rfl))
    have hj_ar : cr.toNat + 3 + jv.toNat < ar.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) hcr_end
    have hlit_mem : (ar[cr.toNat + 3 + jv.toNat]'hj_ar).toNat ∈ arenaClauseLits ar cr.toNat := by
      have h1 := mem_arenaClauseLits (ar := ar) (r := cr.toNat) (j := jv.toNat)
        (hcsz_eq ▸ hj_lt) hj_ar
      rwa [List.getElem?_eq_getElem hj_ar, Option.getD_some] at h1
    have hlit_lm : (ar[cr.toNat + 3 + jv.toNat]'hj_ar).toNat < lm.length :=
      hlm_len.symm ▸ Nat.lt_of_lt_of_le (hast2.lits_lt cr.toNat hcr_ref hng _ hlit_mem)
        (Nat.mul_le_mul_left 2 hcv_le)
    have hj1 := es_add1_32 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj_lt) csz.isLt)
    refine wp_join_state (ts := [i64, i64]) (fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
      (fun _ mb => m = mb) ?_ ?_
    · rintro _ ⟨nv', rv'⟩ mb rfl; rw [Blocks.get_here]
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hL2a (nv', rv', jv + 1#32) m (hj1.symm ▸ es_sub_succ hj_lt)
          ⟨hj1.symm ▸ Nat.succ_le_of_lt hj_lt, rfl⟩
    · intro _ hJc
      exact es_ld_ar_off3 hj_ar hm2 <| head_wp_zext rfl (by decide) <|
        es_ld_lm (es_z64 _) hlit_lm hm2 <| head_wp_trunc rfl (by decide) <|
        head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <| es_jnz_ne rfl rfl
          (fun _ => head_wp_sub rfl rfl <| es_jnz_eq rfl rfl
            (fun _ => head_wp_jump rfl rfl (hB2a (nv - 1#64, rv, jv) m rfl))
            (fun _ => head_wp_jump rfl rfl (hJc (nv - 1#64, rv) m rfl)))
          (fun _ => head_wp_sub rfl rfl <| es_jnz_ult rfl rfl
            (fun _ => head_wp_jump rfl rfl (hB2a (nv, rv - 1#64, jv) m rfl))
            (fun _ => head_wp_jump rfl rfl (hJc (nv, rv - 1#64) m rfl)))
  · intro _ _ _ hL2a
    exact head_wp_jump rfl rfl (hL2a (h.tmp_len, csz.setWidth 64, 0#32) m ⟨Nat.zero_le _, rfl⟩)

end HeadKit

/-! ## 4. Public WP Soundness Theorem -/

public theorem kissat_eagerly_subsume_last_learned_wp (Γ : Env) :
    ∀ xs m Q X, eagerSubsumeSpec xs m Q X →
      Func.wp Γ kissat_eagerly_subsume_last_learned_body xs m Q X := by
  rintro ⟨hp, new_ref, ⟨⟩⟩ m Q X ⟨h, lm0, vals, tmp, ar0, ll0, lvl, rsns, R, hpre, hm, hQ⟩
  have hmv : h.max_vars.toNat < 2 * 2 ^ 28 := hpre.max_vars_lt
  have hcv_le := hpre.cur_vars_le; have hal_le := hpre.arena_len_le
  have htl_le := hpre.tmp_len_le
  have hm0 : EsubMem hp h h.arena_garbage h.num_redundant h.eager_sub_cnt lm0 vals tmp ar0 ll0 lvl
      rsns R m := by unfold EsubMem; rw [es_hdr_self]; exact hm
  refine es_func_wp_congr (e := esubMainAst hp new_ref) rfl ?_
  unfold esubMainAst
  let h0 := eagerSubsumeHdr h h.arena_garbage h.num_redundant h.eager_sub_cnt
  refine es_ld_hdr (by decide) h0.slice_lit_mark hm0 <|
    es_ld_hdr (by decide) h0.slice_tmp_lits hm0 <| es_ld_hdr (by decide) h0.slice_arena hm0 <|
    es_ld_hdr (by decide) h0.slice_last_learned hm0 <| es_ld_hdr (by decide) h0.slice_values hm0 <|
    es_ld_hdr (by decide) h0.slice_level hm0 <| es_ld_hdr (by decide) h0.slice_reason hm0 <|
    es_ld_hdr (by decide) h0.slice_tmp_len hm0 ?_
  refine wp_while_state1 (fun st : BitVec 64 × List (BitVec 8) => st.1)
    (fun st => h.tmp_len.toNat - st.1.toNat)
    (fun st mL => st.1.toNat ≤ h.tmp_len.toNat ∧ st.2.length = 2 * h.max_vars.toNat ∧
      (∀ l < 2 * h.max_vars.toNat, st.2[l]?.getD 0#8 ≠ 0#8 →
        ∃ j < st.1.toNat, (tmp[j]?.getD 0#32).toNat = l) ∧
      EsubMem hp h h.arena_garbage h.num_redundant h.eager_sub_cnt st.2 vals tmp ar0 ll0 lvl rsns R
        mL)
    (fun _ hJ => head_wp_jump rfl rfl <| hJ (0#64, lm0) m ⟨Nat.zero_le _, hpre.lm_len,
      fun l hl hnz => absurd (hpre.lm_zero l hl) hnz, hm0⟩) ?_
  rintro _ ⟨i, lm1⟩ m1 ⟨hi_le, hlm1_len, hlm1_inv, hm1⟩ ih1; rw [Blocks.get_here]
  refine es_jnz_ult rfl rfl (fun hi_lt => ?_) (fun hge => ?_)
  · have hi_tmp : i.toNat < tmp.length := hpre.tmp_len_arr.symm ▸ Nat.lt_of_lt_of_le hi_lt htl_le
    have hlit_lt : (tmp[i.toNat]'hi_tmp).toNat < 2 * h.max_vars.toNat := by
      have hw := hpre.tmp_lits_lt i.toNat hi_lt
      rwa [List.getElem?_eq_getElem hi_tmp, Option.getD_some] at hw
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := es_add1_64
      (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hi_lt htl_le))
        (Nat.lt_trans hmv (by decide)))
    refine es_st_lm_step hi_tmp (hlm1_len.symm ▸ hlit_lt) hm1 fun m1' hm1' =>
      ih1 (i + 1#64, lm1.set (tmp[i.toNat]'hi_tmp).toNat 1#8) m1'
        (hi1.symm ▸ es_sub_succ hi_lt)
        ⟨hi1.symm ▸ Nat.succ_le_of_lt hi_lt, List.length_set.trans hlm1_len, ?_, hm1'⟩
    rw [hi1]
    have hget : (tmp[i.toNat]?.getD 0#32).toNat = (tmp[i.toNat]'hi_tmp).toNat := by
      rw [List.getElem?_eq_getElem hi_tmp, Option.getD_some]
    rw [← hget]; exact eagerSub_lm_step hlm1_inv
  · have hlm1_sub : ∀ l < 2 * h.max_vars.toNat, lm1[l]?.getD 0#8 ≠ 0#8 →
        ∃ j < h.tmp_len.toNat, (tmp[j]?.getD 0#32).toNat = l :=
      Nat.le_antisymm hi_le hge ▸ hlm1_inv
    unfold esubLoop2Ast
    refine wp_while_state (fun st : BitVec 64 × Bool => (st.1, st.2, ())) (fun st => 4 - st.1.toNat)
      (fun st m2 => st.1.toNat ≤ 4 ∧ EsubInv hp h lm1 vals tmp ar0 lvl rsns R m2)
      (fun _ hJ2 => head_wp_jump rfl rfl <| hJ2 (0#64, false) m1 ⟨Nat.zero_le _, _, _, _, _, _,
        EagerSubsumeArenaRel.refl h vals lvl rsns ar0, hpre.ll_len,
        by rw [es_hdr_self]; exact hpre.last_learned_wf, hm1⟩) ?_
    rintro _ ⟨i2, sub2⟩ m2 ⟨hi2_le, ag, nr, es, ar, ll, hrel2, hll2_len, hll2_wf, hm2⟩ ih2
    rw [Blocks.get_here]
    refine es_jnz_ult rfl rfl (fun hi2_lt => ?_) (fun _ => esub_tail_wp hmv htl_le hpre.tmp_len_arr
      hpre.tmp_lits_lt hpre.lm_len hpre.lm_zero hlm1_len hlm1_sub hrel2 hll2_len hll2_wf
      hpre.new_ref_ok hm2 hQ)
    have har2_len : ar.length = h.arena_cap.toNat := hrel2.ar_len.trans hpre.ar_len
    have hast2 : ArenaStructInv h ar := arenaStruct_of_eagerRel hpre.arena_struct hrel2
    have hi2_16 : i2.toNat < ll.length := hll2_len.symm ▸ Nat.lt_trans hi2_lt (by decide)
    have hi2_1 := es_add1_64 (Nat.lt_trans (Nat.add_lt_add_right hi2_lt 1) (by decide))
    refine es_ld_ll rfl hi2_16 hm2 <| wp_join_state1 (t := .bool) (fun b : Bool => b)
      (fun _ m' => EsubInv hp h lm1 vals tmp ar0 lvl rsns R m') ?_ ?_
    · intro _ sub' m' hinv'; rw [Blocks.get_here]
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ih2 (i2 + 1#64, sub') m'
        (hi2_1.symm ▸ es_sub_succ hi2_lt) ⟨hi2_1.symm ▸ Nat.succ_le_of_lt hi2_lt, hinv'⟩
    · intro J2s hJ2s
      have hskip : J2s (sub2, ()) m2 :=
        hJ2s sub2 m2 ⟨ag, nr, es, ar, ll, hrel2, hll2_len, hll2_wf, hm2⟩
      refine es_jnz_ne rfl rfl (fun hcr_ne => ?_) (fun _ => head_wp_jump rfl rfl hskip)
      have hcr_ref : (ll[i2.toNat]'hi2_16).toNat ∈ arenaClauseRefs h ar := by
        have hwf_i := hll2_wf i2.toNat (Nat.lt_trans hi2_lt (by decide))
        dsimp only at hwf_i
        rw [List.getElem?_eq_getElem hi2_16, Option.getD_some] at hwf_i
        exact hwf_i.resolve_left hcr_ne
      have hcr_wf := hast2.refs_wf _ hcr_ref
      have hcr2_lt_ar : (ll[i2.toNat]'hi2_16).toNat + 2 < ar.length :=
        har2_len.symm ▸ Nat.le_trans hcr_wf.1 hal_le
      have hcr_lt_ar : (ll[i2.toNat]'hi2_16).toNat < ar.length :=
        Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) hcr2_lt_ar
      refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        es_ld_hdr (by decide) (eagerSubsumeHdr h ag nr es).slice_arena_len hm2 <|
        es_jnz_ule rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hskip)
      refine head_wp_zext rfl (by decide) <| es_ld_ar (es_z64 _) hcr_lt_ar hm2 <|
        head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        es_ld_ar (es_z64_add2 _) hcr2_lt_ar hm2 <| es_group_fwd fun J2i hfwd => ?_
      have hskip_i : J2i (sub2, ()) m2 := hfwd sub2 m2 hskip
      refine head_wp_and rfl rfl <| es_jnz_eq rfl rfl (fun hng0 => ?_)
        (fun _ => head_wp_jump rfl rfl hskip_i)
      refine head_wp_and rfl rfl <| es_jnz_ne rfl rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl hskip_i)
      refine head_wp_zext rfl (by decide) <| es_jnz_ugt rfl rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl hskip_i)
      refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        es_ld_hdr (by decide) (eagerSubsumeHdr h ag nr es).slice_arena_len hm2 <|
        es_jnz_ule rfl rfl (fun _ => ?_) (fun _ => head_wp_jump rfl rfl hskip_i)
      let cr := ll[i2.toNat]'hi2_16
      have hng : arenaClauseGarb ar cr.toNat = false := by
        dsimp only [Arg.val] at hng0; unfold arenaClauseGarb arenaHdr
        rw [List.getElem?_eq_getElem hcr_lt_ar, Option.getD_some, hng0]; rfl
      have hhdr_eq : arenaHdr ar cr.toNat = ar[cr.toNat]'hcr_lt_ar := by
        unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_lt_ar, Option.getD_some]
      have hcsz_eq : (ar[cr.toNat + 2]'hcr2_lt_ar).toNat = arenaClauseSize ar cr.toNat := by
        unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcr2_lt_ar, Option.getD_some]
      have hcsz_bd : cr.toNat + 3 + (ar[cr.toNat + 2]'hcr2_lt_ar).toNat ≤ ar.length :=
        har2_len.symm ▸ Nat.le_trans
          (hcsz_eq.symm ▸ Nat.le_trans hcr_wf.2.2.1 hcr_wf.2.2.2.1) hal_le
      exact esub_loop2a_wp hmv hcv_le hal_le hlm1_len hpre.vals_len hpre.lvl_len hpre.rsns_len
        (Nat.lt_trans hi2_lt (by decide)) hll2_len har2_len hrel2 hast2 hll2_wf hcr_ref hcr_lt_ar
        hcsz_bd hng hhdr_eq hcsz_eq hm2 (fun sb m' hi => hfwd sb m' (hJ2s sb m' hi)) hskip_i

end LeanQbe.T.Examples.Kissat.Proofs.Learn
