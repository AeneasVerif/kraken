/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Bump
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Bump.BumpAnalyzedHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Phase-1 Reason & Unwind Helpers for `kissat_bump_analyzed` (`Proofs.Bump.BumpPhase1`)

Verifies the `allow_reasons = true && !delaying && decision_rate_allow` reason-collection loop,
binary/clause reason pushing, mark unwinding, and delay updates (`O(1)` head-step proofs,
zero `FullMem`, zero `Proof.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Src.Bump LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers LeanQbe.T.Examples.Kissat.Spec.Bump

/-- Untouched `BumpArrs` arrays during Phase 1 (`values`, `flags`, `repr`, `heap`, `pos`,
`q_prev`, `q_next`, `q_stamp`, `wsort`, `score`, `scratch_buf`) framed with caller remainder `R`. -/
public def Phase1Rem (h : FullHdr) (arrs : BumpArrs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i8) h.values arrs.values ⋆ array (t := i32) h.flags arrs.flags ⋆
    array (t := i32) h.repr arrs.repr ⋆ array (t := i32) h.heap arrs.heap ⋆
    array (t := i32) h.pos arrs.pos ⋆ array (t := i32) h.q_prev arrs.q_prev ⋆
    array (t := i32) h.q_next arrs.q_next ⋆ array (t := i32) h.q_stamp arrs.q_stamp ⋆
    array (t := i32) h.wsort arrs.wsort ⋆ array64 h.score arrs.score ⋆
    array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R

private theorem bp_sep10_eq (A U1 M U2 LRT U3 AR U4 W1 U5 : Mem 64 → Prop) :
    (A ⋆ U1 ⋆ M ⋆ U2 ⋆ LRT ⋆ U3 ⋆ AR ⋆ U4 ⋆ W1 ⋆ U5) =
      (A ⋆ M ⋆ W1 ⋆ LRT ⋆ AR ⋆ (U1 ⋆ U2 ⋆ U3 ⋆ U4 ⋆ U5)) := by
  have sw : ∀ X Y Z : Mem 64 → Prop, X ⋆ Y ⋆ Z = X ⋆ Z ⋆ Y := fun X Y Z => by
    rw [sep_assoc X Y Z, sep_comm Y Z, ← sep_assoc]
  rw [sw A U1 M, sep_assoc (A ⋆ M) U1 U2, sw (A ⋆ M) (U1 ⋆ U2) LRT,
    sep_assoc (A ⋆ M ⋆ LRT) (U1 ⋆ U2) U3, sw (A ⋆ M ⋆ LRT) (U1 ⋆ U2 ⋆ U3) AR,
    sep_assoc (A ⋆ M ⋆ LRT ⋆ AR) (U1 ⋆ U2 ⋆ U3) U4,
    sw (A ⋆ M ⋆ LRT ⋆ AR) (U1 ⋆ U2 ⋆ U3 ⋆ U4) W1,
    sep_assoc (A ⋆ M ⋆ LRT ⋆ AR ⋆ W1) (U1 ⋆ U2 ⋆ U3 ⋆ U4) U5,
    sw (A ⋆ M ⋆ LRT) AR W1, sw (A ⋆ M) LRT W1]

private theorem phase1Rem_eq (hp : BitVec 64) (h hcur : FullHdr) (ext : List (BitVec 64))
    (arrs : BumpArrs) (mrk : List (BitVec 8)) (ws1 : List (BitVec 32))
    (hfr : BumpHdrFrame h hcur) (R : Mem 64 → Prop) :
    (BumpMem hp hcur ext { arrs with mark := mrk, work_stk1 := ws1 } ⋆ R) =
      (Eq (hcur.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        array (t := i8) h.mark mrk ⋆ array (t := i32) h.work_stk1 ws1 ⋆
        array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
        array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.arena arrs.arena ⋆
        Phase1Rem h arrs R) := by
  have hcfg := hfr.cfg
  dsimp only [BumpMem, Phase1Rem]
  rw [show hcur.values = h.values from congrArg FullHdrCfg.values hcfg,
    show hcur.mark = h.mark from congrArg FullHdrCfg.mark hcfg,
    show hcur.flags = h.flags from congrArg FullHdrCfg.flags hcfg,
    show hcur.level = h.level from congrArg FullHdrCfg.level hcfg,
    show hcur.reason = h.reason from congrArg FullHdrCfg.reason hcfg,
    show hcur.tmp_lits = h.tmp_lits from congrArg FullHdrCfg.tmp_lits hcfg,
    show hcur.repr = h.repr from congrArg FullHdrCfg.repr hcfg,
    show hcur.arena = h.arena from congrArg FullHdrCfg.arena hcfg,
    show hcur.heap = h.heap from congrArg FullHdrCfg.heap hcfg,
    show hcur.pos = h.pos from congrArg FullHdrCfg.pos hcfg,
    show hcur.q_prev = h.q_prev from congrArg FullHdrCfg.q_prev hcfg,
    show hcur.q_next = h.q_next from congrArg FullHdrCfg.q_next hcfg,
    show hcur.q_stamp = h.q_stamp from congrArg FullHdrCfg.q_stamp hcfg,
    show hcur.wsort = h.wsort from congrArg FullHdrCfg.wsort hcfg,
    show hcur.work_stk1 = h.work_stk1 from congrArg FullHdrCfg.work_stk1 hcfg,
    show hcur.score = h.score from congrArg FullHdrCfg.score hcfg,
    show hcur.scratch_buf = h.scratch_buf from congrArg FullHdrCfg.scratch_buf hcfg]
  have hbase := bp_sep10_eq
    (Eq (hcur.At hp) ⋆ array64 (hp - 2304#64) ext)
    (array (t := i8) h.values arrs.values) (array (t := i8) h.mark mrk)
    (array (t := i32) h.flags arrs.flags)
    (array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
      array (t := i32) h.tmp_lits arrs.tmp_lits)
    (array (t := i32) h.repr arrs.repr) (array (t := i32) h.arena arrs.arena)
    (array (t := i32) h.heap arrs.heap ⋆ array (t := i32) h.pos arrs.pos ⋆
      array (t := i32) h.q_prev arrs.q_prev ⋆ array (t := i32) h.q_next arrs.q_next ⋆
      array (t := i32) h.q_stamp arrs.q_stamp ⋆ array (t := i32) h.wsort arrs.wsort)
    (array (t := i32) h.work_stk1 ws1)
    (array64 h.score arrs.score ⋆ array (t := i32) h.scratch_buf arrs.scratch_buf ⋆ R)
  simpa only [sep_assoc] using hbase

public theorem phase1Rem_open (hp : BitVec 64) (h hcur : FullHdr) (ext : List (BitVec 64))
    (arrs : BumpArrs) (mrk : List (BitVec 8)) (ws1 : List (BitVec 32))
    (hfr : BumpHdrFrame h hcur) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (BumpMem hp hcur ext { arrs with mark := mrk, work_stk1 := ws1 } ⋆ R) m) :
    (Eq (hcur.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      array (t := i8) h.mark mrk ⋆ array (t := i32) h.work_stk1 ws1 ⋆
      array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
      array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.arena arrs.arena ⋆
      Phase1Rem h arrs R) m :=
  phase1Rem_eq hp h hcur ext arrs mrk ws1 hfr R ▸ hm

public theorem phase1Rem_close (hp : BitVec 64) (h hcur : FullHdr) (ext : List (BitVec 64))
    (arrs : BumpArrs) (mrk : List (BitVec 8)) (ws1 : List (BitVec 32))
    (hfr : BumpHdrFrame h hcur) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (hcur.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      array (t := i8) h.mark mrk ⋆ array (t := i32) h.work_stk1 ws1 ⋆
      array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
      array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.arena arrs.arena ⋆
      Phase1Rem h arrs R) m) :
    (BumpMem hp hcur ext { arrs with mark := mrk, work_stk1 := ws1 } ⋆ R) m :=
  (phase1Rem_eq hp h hcur ext arrs mrk ws1 hfr R).symm ▸ hm

/-! ## 0. Canonical Phase-1 Memory, Pure Bounds & `O(1)` Head-Step Micro-Kit -/

private def BpMem (hp : BitVec 64) (h hcur : FullHdr) (ext : List (BitVec 64)) (arrs : BumpArrs)
    (mrk : List (BitVec 8)) (ws1 : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hcur.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
    array (t := i8) h.mark mrk ⋆ array (t := i32) h.work_stk1 ws1 ⋆
    array (t := i32) h.level arrs.level ⋆ array (t := i32) h.reason arrs.reason ⋆
    array (t := i32) h.tmp_lits arrs.tmp_lits ⋆ array (t := i32) h.arena arrs.arena ⋆
    Phase1Rem h arrs R

private def BpState (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (arrs : BumpArrs)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (h1 : FullHdr) (mrk1 : List (BitVec 8)) (ws1 : List (BitVec 32)),
    BumpHdrFrame h h1 ∧ mrk1.length = h.max_vars.toNat ∧
    ws1.length = 2 * h.max_vars.toNat ∧ BumpMarksCov h1 mrk1 ws1 ∧
    BpMem hp h h1 ext arrs mrk1 ws1 R m

section Kit
variable {Γ : Env} {Q : Post []} {X : XPost} {hp : BitVec 64} {h hcur : FullHdr}
  {ext : List (BitVec 64)} {arrs : BumpArrs} {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
  {R : Mem 64 → Prop} {m : Mem 64}

private theorem bp_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem bp_z8_32 (x : BitVec 8) : (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem bp_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem bp_add32_1 {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem bp_addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx * 4#64 = b + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq (by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm])
private theorem bp_addr1 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    b + idx = b + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq (by
    change idx.toNat = (BitVec.ofNat 64 (1 * n)).toNat
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt])

private theorem bp_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem bp_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem bp_ld_l3 {A B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B ⋆ C ⋆ D) m) (hl : ∀ {m1}, A m1 → loadVal m1 t a = some v) :
    loadVal m t a = some v := bp_ld_l hm fun h1 => bp_ld_l h1 fun h2 => bp_ld_l h2 hl
private theorem bp_st_l3 {A A' B C D : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (hm : (A ⋆ B ⋆ C ⋆ D) m) (hs : ∀ {m1}, A m1 → storeOk m1 t a ∧ A' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A' ⋆ B ⋆ C ⋆ D) (storeMem m t a v) :=
  bp_st_l hm fun h1 => bp_st_l h1 fun h2 => bp_st_l h2 hs
private theorem bp_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ hm)
private theorem bp_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ hm); ⟨h1, sep_comm _ P ▸ h2⟩
private theorem bp_hdr_ld_base {h0 : FullHdr} {val : BitVec 64} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h0.At hp = m1) : loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h0.toBytes m1 := hh
  rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem bp_hdr_st_base {h0 h1 : FullHdr} {v0 v : BitVec 64} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At hp = m1) : storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
    Eq (h1.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h0.toBytes m1 := hh
  rw [hsp] at hm1; have hr := store_cell64 v hm1
  refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hupd, bytes_slice_replace hp h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]
  exact hr.2

private theorem bp_ld_hdr {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont []}
    (hoff : off + 8 ≤ 1152) (hs : (hcur.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : BpMem hp h hcur ext arrs mrk ws1 R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (bp_ld_l3 hm fun h1 => bp_ld_l3 h1 fun h2 =>
    bp_ld_l h2 fun h3 => bp_ld_l h3 fun h4 => bp_hdr_ld_base hoff hs h4) hk
private theorem bp_st_hdr {off : Nat} {h1 : FullHdr} {v0 v : BitVec 64} {k : Expr Val Cont []}
    (hoff : off + 8 ≤ 1152) (hs : (hcur.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : hcur.toBytes.take off ++ Int.toBytes 8 v.toInt ++ hcur.toBytes.drop (off + 8) =
      h1.toBytes) (hm : BpMem hp h hcur ext arrs mrk ws1 R m)
    (hk : ∀ m', BpMem hp h h1 ext arrs mrk ws1 R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) (.var v) (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_store rfl rfl (bp_st_l3 hm fun h1 => bp_st_l3 h1 fun h2 =>
    bp_st_l h2 fun h3 => bp_st_l h3 fun h4 => bp_hdr_st_base hoff hs hupd h4) hk
private theorem bp_ld_mrk {idx : BitVec 64} {n : Nat} {k : Val i8 → Expr Val Cont []}
    (hm : BpMem hp h hcur ext arrs mrk ws1 R m) (hn : idx.toNat = n) (hi : n < mrk.length)
    (hk : wp Γ Q X (k (mrk[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var h.mark, .var idx, ())) fun p =>
      .load i8 (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_load rfl (bp_addr1 hn ▸ bp_ld_l3 hm fun h1 =>
    bp_ld_l3 h1 fun h2 => bp_arr_r (by decide) hi h2) hk
private theorem bp_st_mrk {idx : BitVec 64} {n : Nat} {v : BitVec 8} {k : Expr Val Cont []}
    (hm : BpMem hp h hcur ext arrs mrk ws1 R m) (hn : idx.toNat = n) (hi : n < mrk.length)
    (hk : ∀ m', BpMem hp h hcur ext arrs (mrk.set n v) ws1 R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var h.mark, .var idx, ())) fun p =>
      .let_ (Op.mk (.trunc 32 8) (.imm (v.setWidth 32), ())) fun pv =>
      .store (t := i8) (.var pv.1) (.var p.1) k) m :=
  head_wp_add rfl rfl <| head_wp_trunc_lit (by decide)
    (BitVec.eq_of_toNat_eq (by
      change ((v.setWidth 32).setWidth 8).toNat = v.toNat
      rw [BitVec.toNat_setWidth, bp_z8_32, Nat.mod_eq_of_lt v.isLt])) <|
    head_wp_store rfl (bp_addr1 hn) (bp_st_l3 hm fun h1 => bp_st_l3 h1 fun h2 =>
      bp_st_r (t := i8) v (by decide) hi h2) hk
private theorem bp_ld_ws1 {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : BpMem hp h hcur ext arrs mrk ws1 R m) (hn : idx.toNat = n) (hi : n < ws1.length)
    (hk : wp Γ Q X (k (ws1[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.work_stk1, .var o.1, ())) fun p =>
        .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (bp_addr4 hn ▸ bp_ld_l3 hm fun h1 => bp_ld_l h1 fun h2 => bp_ld_l h2 fun h3 =>
      bp_arr_r (by decide) hi h3) hk
private theorem bp_st_ws1 {idx : BitVec 64} {n : Nat} {v : BitVec 32} {k : Expr Val Cont []}
    (hm : BpMem hp h hcur ext arrs mrk ws1 R m) (hn : idx.toNat = n) (hi : n < ws1.length)
    (hk : ∀ m', BpMem hp h hcur ext arrs mrk (ws1.set n v) R m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.work_stk1, .var o.1, ())) fun p =>
      .store (t := i32) (.var v) (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_store rfl (bp_addr4 hn)
    (bp_st_l3 hm fun h1 => bp_st_l h1 fun h2 => bp_st_l h2 fun h3 =>
      bp_st_r (t := i32) v (by decide) hi h3) hk
private theorem bp_ld_lvl {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : BpMem hp h hcur ext arrs mrk ws1 R m) (hn : idx.toNat = n) (hi : n < arrs.level.length)
    (hk : wp Γ Q X (k (arrs.level[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.level, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (bp_addr4 hn ▸ bp_ld_l3 hm fun h1 => bp_ld_l h1 fun h2 => bp_arr_r (by decide) hi h2) hk
private theorem bp_ld_rsn {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : BpMem hp h hcur ext arrs mrk ws1 R m) (hn : idx.toNat = n) (hi : n < arrs.reason.length)
    (hk : wp Γ Q X (k (arrs.reason[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.reason, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (bp_addr4 hn ▸ bp_ld_l3 hm fun h1 => bp_arr_r (by decide) hi h1) hk
private theorem bp_ld_tmp {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : BpMem hp h hcur ext arrs mrk ws1 R m) (hn : idx.toNat = n) (hi : n < arrs.tmp_lits.length)
    (hk : wp Γ Q X (k (arrs.tmp_lits[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.tmp_lits, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (bp_addr4 hn ▸ bp_ld_l hm fun h1 => bp_ld_l h1 fun h2 => bp_arr_r (by decide) hi h2) hk
private theorem bp_ld_ar {idx : BitVec 64} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : BpMem hp h hcur ext arrs mrk ws1 R m) (hn : idx.toNat = n) (hi : n < arrs.arena.length)
    (hk : wp Γ Q X (k (arrs.arena[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.arena, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_load rfl
    (bp_addr4 hn ▸ bp_ld_l hm fun h1 => bp_arr_r (by decide) hi h1) hk

private theorem bp_zext32 {x : BitVec 32} {k : Tup Val [i64] → Expr Val Cont []}
    (h : wp Γ Q X (k (x.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) k) m := head_wp_zext rfl (by decide) h
private theorem bp_add_imm {n : Nat} {x c : BitVec n} {k : Tup Val [.bits n] → Expr Val Cont []}
    (h : wp Γ Q X (k (x + c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add (.bits n)) (.var x, .imm c, ())) k) m := head_wp_add rfl rfl h
private theorem bp_add_var {n : Nat} {x y : BitVec n} {k : Tup Val [.bits n] → Expr Val Cont []}
    (h : wp Γ Q X (k (x + y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add (.bits n)) (.var x, .var y, ())) k) m := head_wp_add rfl rfl h
private theorem bp_sub_imm {n : Nat} {x c : BitVec n} {k : Tup Val [.bits n] → Expr Val Cont []}
    (h : wp Γ Q X (k (x - c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub (.bits n)) (.var x, .imm c, ())) k) m := head_wp_sub rfl rfl h
private theorem bp_lshr1 {x : BitVec 32} {k : Tup Val [i32] → Expr Val Cont []}
    (h : wp Γ Q X (k (x >>> (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i32) (.var x, .imm 1#32, ())) k) m := head_wp_lshr_imm rfl rfl h
private theorem bp_and_imm {x c : BitVec 32} {k : Tup Val [i32] → Expr Val Cont []}
    (h : wp Γ Q X (k (x &&& c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (.var x, .imm c, ())) k) m := head_wp_and rfl rfl h
private theorem bp_jnz_ult {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
  (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem bp_jnz_ule {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
  (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem bp_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
  (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem bp_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont []} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m) (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_uge ha hb <| head_wp_jnz rfl
  (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem bp_jnz_ne_imm {va c : BitVec 32} {e₁ e₂ : Expr Val Cont []}
    (hT : va ≠ c → wp Γ Q X e₁ m) (hF : va = c → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var va, .imm c, ())) fun b =>
      .jnz (.var b.1) e₁ e₂) m := head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
  (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem bp_jnz_z8_eq0 {v : BitVec 8} {e₁ e₂ : Expr Val Cont []}
    (hT : v = 0#8 → wp Γ Q X e₁ m) (hF : v ≠ 0#8 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p0 =>
      .let_ (Op.mk (.zext 8 32) (.var v, ())) fun sv =>
      .let_ (Op.mk (.zext 8 32) (.var p0.1, ())) fun s0 =>
      .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var sv.1, .var s0.1, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_trunc_lit (by decide) rfl <| head_wp_zext rfl (by decide) <|
    head_wp_zext rfl (by decide) <| head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
      (fun ht => hT (BitVec.eq_of_toNat_eq (by
        have h1 := congrArg BitVec.toNat (beq_iff_eq.mp ht)
        change (v.setWidth 32).toNat = ((0#8 : BitVec 8).setWidth 32).toNat at h1
        rw [bp_z8_32] at h1; exact h1)))
      (fun hf => hF fun heq => (beq_eq_false_iff_ne.mp hf) (congrArg (BitVec.setWidth 32) heq))

end Kit

/-! ## 1. Modular `Prop`-Level WP Predicates & Helper Proofs -/

private def BpPushOvWp (Γ : Env) (Q : Post []) (X : XPost) (hp : BitVec 64) (h : FullHdr)
    (ov : BitVec 32) (Js : Cont []) (m : Mem 64) : Prop :=
  wp Γ Q X
    (.let_ (Op.mk (.zext 32 64) (.var ov, ())) fun p5 =>
     .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (.var p5.1, .var h.cur_vars, ())) fun p6 =>
     .jnz (.var p6.1)
       (.let_ (Op.mk (.zext 32 64) (.var ov, ())) fun p7 =>
        .let_ (Op.mk (.mul i64) (.var p7.1, .imm 4#64, ())) fun p8 =>
        .let_ (Op.mk (.add i64) (.var h.level, .var p8.1, ())) fun p9 =>
        .load i32 (.var p9.1) fun ld =>
        .let_ (Op.mk (.cmp .ugt i32 .bool (by decide)) (.var ld, .imm 0#32, ())) fun p10 =>
        .jnz (.var p10.1)
          (.let_ (Op.mk (.zext 32 64) (.var ov, ())) fun p11 =>
           .let_ (Op.mk (.add i64) (.var h.mark, .var p11.1, ())) fun p12 =>
           .load i8 (.var p12.1) fun ld =>
           .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p13 =>
           .let_ (Op.mk (.zext 8 32) (.var ld, ())) fun p14 =>
           .let_ (Op.mk (.zext 8 32) (.var p13.1, ())) fun p15 =>
           .let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (.var p14.1, .var p15.1, ())) fun p16 =>
           .jnz (.var p16.1)
             (.let_ (Op.mk (.add i64) (.var hp, .imm 272#64, ())) fun p17 =>
              .load i64 (.var p17.1) fun ld =>
              .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (.var ld, .var h.cur_vars, ()))
                fun p18 =>
              .jnz (.var p18.1)
                (.let_ (Op.mk (.zext 32 64) (.var ov, ())) fun p19 =>
                 .let_ (Op.mk (.add i64) (.var h.mark, .var p19.1, ())) fun p20 =>
                 .let_ (Op.mk (.trunc 32 8) (.imm 1#32, ())) fun p21 =>
                 .store (.var p21.1) (.var p20.1)
                   (.let_ (Op.mk (.add i64) (.var hp, .imm 272#64, ())) fun p22 =>
                    .load i64 (.var p22.1) fun ld =>
                    .let_ (Op.mk (.mul i64) (.var ld, .imm 4#64, ())) fun p23 =>
                    .let_ (Op.mk (.add i64) (.var h.work_stk1, .var p23.1, ())) fun p24 =>
                    .store (t := i32) (.var ov) (.var p24.1)
                      (.let_ (Op.mk (.add i64) (.var hp, .imm 272#64, ())) fun p =>
                       .load i64 (.var p.1) fun ld =>
                       .let_ (Op.mk (.add i64) (.var ld, .imm 1#64, ())) fun p =>
                       .let_ (Op.mk (.add i64) (.var hp, .imm 272#64, ())) fun p25 =>
                       .store (.var p.1) (.var p25.1) (.jump Js ()))))
                (.jump Js ()))
             (.jump Js ()))
          (.jump Js ()))
       (.jump Js ())) m

private theorem bump_analyzed_push_ov_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {ov : BitVec 32} {h hcur : FullHdr} {ext : List (BitVec 64)}
    {arrs : BumpArrs} {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
    {Js : Cont []} {R : Mem 64 → Prop} {m : Mem 64}
    (hl0 : BumpLengthsOk h arrs) (hfr : BumpHdrFrame h hcur)
    (hmrk_len : mrk.length = h.max_vars.toNat) (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hcov : BumpMarksCov hcur mrk ws1) (hm : BpMem hp h hcur ext arrs mrk ws1 R m)
    (hJs : ∀ m', BpState hp h ext arrs R m' → Js () m') :
    BpPushOvWp Γ Q X hp h ov Js m := by
  have hcv : hcur.cur_vars = h.cur_vars := congrArg BumpCoreHdrExceptMcl.cur_vars hfr.core
  have hmv : hcur.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hstay : wp Γ Q X (.jump Js ()) m :=
    head_wp_jump rfl rfl (hJs m ⟨hcur, mrk, ws1, hfr, hmrk_len, hws1_len, hcov, hm⟩)
  dsimp only [BpPushOvWp]
  refine bp_zext32 <| bp_jnz_ult (fun hov => ?_) (fun _ => hstay)
  rw [bp_z64] at hov
  have hov_mv : ov.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hov hl0.cur_vars_le
  refine bp_zext32 <| bp_ld_lvl hm (bp_z64 _) (hl0.level_len.symm ▸ hov_mv) <|
    bp_jnz_ugt rfl rfl (fun _ => ?_) (fun _ => hstay)
  refine bp_zext32 <| bp_ld_mrk hm (bp_z64 _) (hmrk_len.symm ▸ hov_mv) <|
    bp_jnz_z8_eq0 (fun hmrk0 => ?_) (fun _ => hstay)
  refine bp_ld_hdr (by decide) hcur.slice_min_clr_len hm <|
    bp_jnz_ult (fun hmcl_cv => ?_) (fun _ => hstay)
  have hmcl_ws1 : hcur.min_clr_len.toNat < ws1.length :=
    hws1_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hmcl_cv hl0.cur_vars_le)
      (Nat.le_mul_of_pos_left _ (by decide))
  refine bp_zext32 <| bp_st_mrk (v := 1#8) hm (bp_z64 _) (hmrk_len.symm ▸ hov_mv) fun m1 hm1 => ?_
  refine bp_ld_hdr (by decide) hcur.slice_min_clr_len hm1 <|
    bp_st_ws1 (v := ov) hm1 rfl hmcl_ws1 fun m2 hm2 => ?_
  refine bp_ld_hdr (by decide) hcur.slice_min_clr_len hm2 <| bp_add_imm <|
    bp_st_hdr (by decide) hcur.slice_min_clr_len (hcur.set_min_clr_len_toBytes _) hm2 fun m3 hm3 =>
      ?_
  have hmrk0' : mrk[ov.toNat]? = some 0#8 := by
    rw [List.getElem?_eq_getElem (hmrk_len.symm ▸ hov_mv), hmrk0]
  have hcov' := bumpMarksCov_push (hmv.symm ▸ hmrk_len) (hmv.symm ▸ hws1_len)
    (hmv.symm ▸ hcv.symm ▸ hl0.cur_vars_le) hcov (hcv.symm ▸ hov) hmrk0' (hcv.symm ▸ hmcl_cv)
  exact head_wp_jump rfl rfl (hJs m3 ⟨_, _, _,
    BumpHdrFrame.trans hfr (bumpHdrFrame_set_min_clr_len hcur (hcur.min_clr_len + 1#64)),
    by simp [hmrk_len], by simp [hws1_len], hcov', hm3⟩)

private def BpUnwindWp (Γ : Env) (Q : Post []) (X : XPost) (hp : BitVec 64) (h : FullHdr)
    (Js : Cont []) (m : Mem 64) : Prop :=
  wp Γ Q X
    (.group (sig := [[]]) (fun _ => .cons (fun _ => .jump Js ()) .nil) fun Js_out =>
     .let_ (Op.mk (.add i64) (.var hp, .imm 272#64, ())) fun p => .load i64 (.var p.1) fun ld =>
     .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (.var ld, .var (h.min_clr_len * 10, ()).1, ()))
       fun p =>
     .jnz (.var p.1)
       (.group (sig := [[]]) (fun Js_4 => .cons (fun _ =>
          .let_ (Op.mk (.add i64) (.var hp, .imm 272#64, ())) fun p =>
          .load i64 (.var p.1) fun ld =>
          .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (.var ld, .var h.min_clr_len, ())) fun p =>
          .jnz (.var p.1)
            (.let_ (Op.mk (.add i64) (.var hp, .imm 272#64, ())) fun p =>
             .load i64 (.var p.1) fun ld =>
             .let_ (Op.mk (.sub i64) (.var ld, .imm 1#64, ())) fun p =>
             .let_ (Op.mk (.add i64) (.var hp, .imm 272#64, ())) fun p2 =>
             .store (.var p.1) (.var p2.1)
               (.let_ (Op.mk (.add i64) (.var hp, .imm 272#64, ())) fun p =>
                .load i64 (.var p.1) fun ld =>
                .let_ (Op.mk (.mul i64) (.var ld, .imm 4#64, ())) fun p =>
                .let_ (Op.mk (.add i64) (.var h.work_stk1, .var p.1, ())) fun p =>
                .load i32 (.var p.1) fun ld =>
                .group (sig := [[]]) (fun _ => .cons (fun _ => .jump Js_4.1 ()) .nil) fun Js_in =>
                .let_ (Op.mk (.zext 32 64) (.var ld, ())) fun p =>
                .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (.var p.1, .var h.cur_vars, ()))
                  fun p =>
                .jnz (.var p.1)
                  (.let_ (Op.mk (.zext 32 64) (.var ld, ())) fun p =>
                   .let_ (Op.mk (.add i64) (.var h.mark, .var p.1, ())) fun p =>
                   .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p3 =>
                   .store (.var p3.1) (.var p.1) (.jump Js_in.1 ()))
                  (.jump Js_in.1 ())))
            (.call (as := [i64, i64]) (bs := []) "kissat_bump_delay" (.var hp, .imm 0#64, ())
               fun _ => .jump Js_out.1 ())) .nil)
          fun Js_in => .jump Js_in.1 ())
       (.call (as := [i64, i64]) (bs := []) "kissat_reduce_delay" (.var hp, .imm 0#64, ())
          fun _ => .jump Js_out.1 ())) m

private theorem bump_analyzed_unwind_wp {Γ : Env} {Q : Post []} {X : XPost}
    {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    {P : BitVec 64 → FullHdr → BumpArrs → (Mem 64 → Prop) → Prop}
    {hp : BitVec 64} {h hcur : FullHdr} {ext : List (BitVec 64)} {arrs : BumpArrs}
    {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
    {Js : Cont []} {R : Mem 64 → Prop} {m : Mem 64}
    (hBumpD : Γ.Has "kissat_bump_delay" (BumpTiersCallSpecW W2b [i64] [] P))
    (hRedD : Γ.Has "kissat_reduce_delay" (BumpTiersCallSpecW W2b [i64] [] P))
    (hl0 : BumpLengthsOk h arrs) (hfr : BumpHdrFrame h hcur) (hm6 : M6Geom hp ext)
    (hmrk_len : mrk.length = h.max_vars.toNat) (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hcov : BumpMarksCov hcur mrk ws1)
    (hP_upd : ∀ {h1 : FullHdr} {mrk1 : List (BitVec 8)},
      BumpHdrFrame h h1 → h1.min_clr_len.toNat ≤ h.cur_vars.toNat →
      mrk1.length = h.max_vars.toNat → P hp h1 { arrs with mark := mrk1, work_stk1 := ws1 } R)
    (hm : BpMem hp h hcur ext arrs mrk ws1 R m)
    (hJs : ∀ (hcur' : FullHdr) (ext' : List (BitVec 64)) (arrs' : BumpArrs)
      (R' : Mem 64 → Prop) (m' : Mem 64),
      BumpHdrFrame h hcur' → M6Geom hp ext' →
      (M6ExtInitOk ext → M6ExtInitOk ext' ∧ W2b ext ext') →
      BumpLengthsOk hcur' arrs' →
      arrs'.values = arrs.values → arrs'.flags = arrs.flags →
      arrs'.level = arrs.level → arrs'.reason = arrs.reason →
      arrs'.tmp_lits = arrs.tmp_lits → arrs'.arena = arrs.arena →
      BumpMarksCov hcur' arrs'.mark arrs'.work_stk1 → P hp hcur' arrs' R' →
      (BumpMem hp hcur' ext' arrs' ⋆ R') m' → Js () m') :
    BpUnwindWp Γ Q X hp h Js m := by
  have callDelay : ∀ {fn : String} (hSpec : Γ.Has fn (BumpTiersCallSpecW W2b [i64] [] P))
      {h1 : FullHdr} {mrk1 : List (BitVec 8)} {m1 : Mem 64} {Js_out : Cont []},
      BumpHdrFrame h h1 → mrk1.length = h.max_vars.toNat → BumpMarksCov h1 mrk1 ws1 →
      BpMem hp h h1 ext arrs mrk1 ws1 R m1 →
      (∀ (h2 : FullHdr) (ext' : List (BitVec 64)) (arrs2 : BumpArrs) (R' : Mem 64 → Prop)
        (m' : Mem 64), BumpHdrFrame h h2 → M6Geom hp ext' →
        (M6ExtInitOk ext → M6ExtInitOk ext' ∧ W2b ext ext') → BumpLengthsOk h2 arrs2 →
        arrs2.values = arrs.values → arrs2.flags = arrs.flags → arrs2.level = arrs.level →
        arrs2.reason = arrs.reason → arrs2.tmp_lits = arrs.tmp_lits →
        arrs2.arena = arrs.arena → BumpMarksCov h2 arrs2.mark arrs2.work_stk1 →
        P hp h2 arrs2 R' → (BumpMem hp h2 ext' arrs2 ⋆ R') m' → Js_out () m') →
      wp Γ Q X (.call (as := [i64, i64]) (bs := []) fn (.var hp, .imm 0#64, ())
        fun _ => .jump Js_out ()) m1 := by
    intro fn hSpec h1 mrk1 m1 Js_out hfr1 hmrk1 hcov1 hm1 hOut
    have hcv1 : h1.cur_vars = h.cur_vars := congrArg BumpCoreHdrExceptMcl.cur_vars hfr1.core
    have hmv1 : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr1.cfg
    have hmcl_cv1 : h1.min_clr_len.toNat ≤ h.cur_vars.toNat := hcv1 ▸ hcov1.1
    have hl1 := bumpLengthsOk_upd_mrk_ws1 hl0 hfr1
      (hmv1.symm ▸ Nat.le_trans hmcl_cv1 hl0.cur_vars_le) hmrk1 hws1_len
    refine head_wp_call rfl <| hSpec _ m1 _ X
      ⟨h1, ext, { arrs with mark := mrk1, work_stk1 := ws1 }, R, hm6, hl1,
        hP_upd hfr1 hmcl_cv1 hmrk1, phase1Rem_close hp h h1 ext arrs mrk1 ws1 hfr1 R m1 hm1,
        fun _ h2 ext' arrs2 R' m' hs hm' => ?_⟩
    have hcov1' : BumpMarksCov h1 arrs2.mark arrs2.work_stk1 := by
      rw [hs.mark_eq, hs.work_stk1_eq]; exact hcov1
    exact head_wp_jump rfl rfl (hOut h2 ext' arrs2 R' m' (BumpHdrFrame.trans hfr1 hs.hdr)
      hs.m6 hs.ext_w2a hs.lengths hs.values_eq hs.flags_eq hs.level_eq hs.reason_eq
      hs.tmp_lits_eq hs.arena_eq (bumpMarksCov_congr_hdr
        (congrArg BumpCoreHdrExceptMcl.cur_vars hs.hdr.core)
        (congrArg FullHdrCfg.max_vars hs.hdr.cfg) hs.mcl hcov1') hs.ok hm')
  dsimp only [BpUnwindWp]
  refine wp_join_group (ts := []) (fun _ m' =>
    ∃ (hcur' : FullHdr) (ext' : List (BitVec 64)) (arrs' : BumpArrs) (R' : Mem 64 → Prop),
      BumpHdrFrame h hcur' ∧ M6Geom hp ext' ∧
      (M6ExtInitOk ext → M6ExtInitOk ext' ∧ W2b ext ext') ∧ BumpLengthsOk hcur' arrs' ∧
      arrs'.values = arrs.values ∧ arrs'.flags = arrs.flags ∧ arrs'.level = arrs.level ∧
      arrs'.reason = arrs.reason ∧ arrs'.tmp_lits = arrs.tmp_lits ∧ arrs'.arena = arrs.arena ∧
      BumpMarksCov hcur' arrs'.mark arrs'.work_stk1 ∧ P hp hcur' arrs' R' ∧
      (BumpMem hp hcur' ext' arrs' ⋆ R') m') ?_ ?_
  · intro _ _ m' ⟨hcur', ext', arrs', R', hfr', hm6', hext', hl', hva, hfl, hlv, hrs, htp, har,
      hcov', hP', hm'⟩
    rw [Blocks.get_here]
    exact head_wp_jump rfl rfl
      (hJs hcur' ext' arrs' R' m' hfr' hm6' hext' hl' hva hfl hlv hrs htp har hcov' hP' hm')
  · intro Js_out hJs_out
    have hOut : ∀ (h2 : FullHdr) (ext' : List (BitVec 64)) (arrs2 : BumpArrs) (R' : Mem 64 → Prop)
        (m' : Mem 64), BumpHdrFrame h h2 → M6Geom hp ext' →
        (M6ExtInitOk ext → M6ExtInitOk ext' ∧ W2b ext ext') → BumpLengthsOk h2 arrs2 →
        arrs2.values = arrs.values → arrs2.flags = arrs.flags → arrs2.level = arrs.level →
        arrs2.reason = arrs.reason → arrs2.tmp_lits = arrs.tmp_lits →
        arrs2.arena = arrs.arena → BumpMarksCov h2 arrs2.mark arrs2.work_stk1 →
        P hp h2 arrs2 R' → (BumpMem hp h2 ext' arrs2 ⋆ R') m' → Js_out () m' :=
      fun h2 ext' arrs2 R' m' a b c d e f g hi hj hk hl hn ho =>
        hJs_out () m' ⟨h2, ext', arrs2, R', a, b, c, d, e, f, g, hi, hj, hk, hl, hn, ho⟩
    refine bp_ld_hdr (by decide) hcur.slice_min_clr_len hm <|
      bp_jnz_ugt rfl rfl (fun _ => ?_) (fun _ => callDelay hRedD hfr hmrk_len hcov hm hOut)
    refine wp_loop_group (ts := []) (fun n _ m1 => ∃ (h1 : FullHdr) (mrk1 : List (BitVec 8)),
      n = h1.min_clr_len.toNat ∧ BumpHdrFrame h h1 ∧ mrk1.length = h.max_vars.toNat ∧
      BumpMarksCov h1 mrk1 ws1 ∧ BpMem hp h h1 ext arrs mrk1 ws1 R m1) ?_
      (fun _ hIn => head_wp_jump rfl rfl
        (hIn hcur.min_clr_len.toNat () m ⟨hcur, mrk, rfl, hfr, hmrk_len, hcov, hm⟩))
    intro _ n _ m1 ih ⟨h1, mrk1, hn, hfr1, hmrk1, hcov1, hm1⟩
    rw [Blocks.get_here]; dsimp only
    have hcv1 : h1.cur_vars = h.cur_vars := congrArg BumpCoreHdrExceptMcl.cur_vars hfr1.core
    have hmv1 : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr1.cfg
    have hmcl_cv1 : h1.min_clr_len.toNat ≤ h.cur_vars.toNat := hcv1 ▸ hcov1.1
    refine bp_ld_hdr (by decide) h1.slice_min_clr_len hm1 <| bp_jnz_ugt rfl rfl (fun hgt => ?_)
      (fun _ => callDelay hBumpD hfr1 hmrk1 hcov1 hm1 hOut)
    have hpos : 0 < h1.min_clr_len.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
    have hmcl_m1 : (h1.min_clr_len - 1#64).toNat = h1.min_clr_len.toNat - 1 :=
      bv64_sub1_toNat_of_pos hpos
    have hmcl_ws1 : h1.min_clr_len.toNat - 1 < ws1.length :=
      hws1_len.symm ▸ Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.zero_lt_one)
          (Nat.le_trans hmcl_cv1 hl0.cur_vars_le))
        (Nat.le_mul_of_pos_left _ (by decide))
    have hpop := bumpMarksCov_pop (hmv1.symm ▸ hmrk1) (hmv1.symm ▸ hws1_len)
      (hmv1.symm ▸ hcv1.symm ▸ hl0.cur_vars_le) hcov1 hpos
    have hrv_cv : (ws1[h1.min_clr_len.toNat - 1]'hmcl_ws1).toNat < h.cur_vars.toNat :=
      hcv1 ▸ hpop.1
    refine bp_ld_hdr (by decide) h1.slice_min_clr_len hm1 <| bp_sub_imm <|
      bp_st_hdr (by decide) h1.slice_min_clr_len (h1.set_min_clr_len_toBytes _) hm1 fun m2 hm2 => ?_
    refine bp_ld_hdr (by decide) (h1.set_min_clr_len _).slice_min_clr_len hm2 <|
      bp_ld_ws1 hm2 hmcl_m1 hmcl_ws1 ?_
    refine wp_join_group (ts := []) (fun _ m3 => ∃ (h2 : FullHdr) (mrk2 : List (BitVec 8)),
      h2.min_clr_len.toNat < n ∧ BumpHdrFrame h h2 ∧ mrk2.length = h.max_vars.toNat ∧
      BumpMarksCov h2 mrk2 ws1 ∧ BpMem hp h h2 ext arrs mrk2 ws1 R m3)
      (fun _ _ m3 ⟨h2, mrk2, hlt, hfr2, hmrk2, hcov2, hm3⟩ => by
        rw [Blocks.get_here]
        exact head_wp_jump rfl rfl (ih h2.min_clr_len.toNat () m3 hlt
          ⟨h2, mrk2, rfl, hfr2, hmrk2, hcov2, hm3⟩)) fun _ hIn => ?_
    refine bp_zext32 <| bp_jnz_ult (fun _ => ?_)
      (fun hge => absurd (by rw [bp_z64]; exact hrv_cv) (Nat.not_lt_of_le hge))
    refine bp_zext32 <| bp_st_mrk (v := 0#8) hm2 (bp_z64 _)
      (hmrk1.symm ▸ Nat.lt_of_lt_of_le hrv_cv hl0.cur_vars_le) fun m3 hm3 => ?_
    exact head_wp_jump rfl rfl (hIn () m3 ⟨_, _, by
      change (h1.min_clr_len - 1#64).toNat < n
      rw [hmcl_m1, hn]; exact Nat.sub_lt hpos Nat.zero_lt_one,
      BumpHdrFrame.trans hfr1 (bumpHdrFrame_set_min_clr_len h1 (h1.min_clr_len - 1#64)),
      by simp [hmrk1], hpop.2, hm3⟩)

public noncomputable abbrev bumpClauseLoopStmt (hp lim : BitVec 64) (h : FullHdr)
    (rsn sz : BitVec 32) (Js_out : Cont []) : Expr Val Cont [] :=
  .group (sig := [[i32]]) (fun Js_4 => .cons (fun p_22 =>
    .let_ { sig := [i32, i32], code := .cmp .ult i32 .bool (by decide),
            args := (.var p_22.fst, .var sz, ()) } fun p_23 =>
    .jnz (.var p_23.fst)
      (.let_ { sig := [i64, i64], code := .add i64,
               args := (.var hp, .imm 272, ()) } fun p_24 =>
       .load i64 (.var p_24.fst) fun ld =>
       .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool (by decide),
               args := (.var ld, .var lim, ()) } fun p_25 =>
       .jnz (.var p_25.fst)
         (.let_ { sig := [i32], code := .zext 32 64, args := (.var rsn, ()) } fun p =>
          .let_ { sig := [i64, i64], code := .add i64, args := (.var p.fst, .imm 3, ()) } fun p =>
          .let_ { sig := [i32], code := .zext 32 64, args := (.var p_22.fst, ()) } fun p_26 =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var p.fst, .var p_26.fst, ()) } fun p =>
          .let_ { sig := [i64, i64], code := .mul i64, args := (.var p.fst, .imm 4, ()) } fun p =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var h.arena, .var p.fst, ()) } fun p =>
          .load i32 (.var p.fst) fun ld =>
          .let_ { sig := [i32, i32], code := .lshr i32, args := (.var ld, .imm 1, ()) } fun p =>
          .group (sig := [[]]) (fun _Js => .cons (fun _ =>
            .let_ { sig := [i32, i32], code := .add i32,
                    args := (.var p_22.fst, .imm 1, ()) } fun p =>
            .jump Js_4.fst (.var p.fst, ())) .nil) fun Js =>
          .let_ { sig := [i32], code := .zext 32 64, args := (.var p.fst, ()) } fun p_27 =>
          .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                  args := (.var p_27.fst, .var h.cur_vars, ()) } fun p_28 =>
          .jnz (.var p_28.fst)
            (.let_ { sig := [i32], code := .zext 32 64, args := (.var p.fst, ()) } fun p_29 =>
             .let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var p_29.fst, .imm 4, ()) } fun p_30 =>
             .let_ { sig := [i64, i64], code := .add i64,
                     args := (.var h.level, .var p_30.fst, ()) } fun p_31 =>
             .load i32 (.var p_31.fst) fun ld =>
             .let_ { sig := [i32, i32], code := .cmp .ugt i32 .bool (by decide),
                     args := (.var ld, .imm 0, ()) } fun p_32 =>
             .jnz (.var p_32.fst)
               (.let_ { sig := [i32], code := .zext 32 64, args := (.var p.fst, ()) } fun p_33 =>
                .let_ { sig := [i64, i64], code := .add i64,
                        args := (.var h.mark, .var p_33.fst, ()) } fun p_34 =>
                .load i8 (.var p_34.fst) fun ld =>
                .let_ { sig := [i32], code := .trunc 32 8, args := (.imm 0, ()) } fun p_35 =>
                .let_ { sig := [i8], code := .zext 8 32, args := (.var ld, ()) } fun p_36 =>
                .let_ { sig := [i8], code := .zext 8 32, args := (.var p_35.fst, ()) } fun p_37 =>
                .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool (by decide),
                        args := (.var p_36.fst, .var p_37.fst, ()) } fun p_38 =>
                .jnz (.var p_38.fst)
                  (.let_ { sig := [i64, i64], code := .add i64,
                           args := (.var hp, .imm 272, ()) } fun p_39 =>
                   .load i64 (.var p_39.fst) fun ld =>
                   .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                           args := (.var ld, .var h.cur_vars, ()) } fun p_40 =>
                   .jnz (.var p_40.fst)
                     (.let_ { sig := [i32], code := .zext 32 64,
                              args := (.var p.fst, ()) } fun p_41 =>
                      .let_ { sig := [i64, i64], code := .add i64,
                              args := (.var h.mark, .var p_41.fst, ()) } fun p_42 =>
                      .let_ { sig := [i32], code := .trunc 32 8, args := (.imm 1, ()) } fun p_43 =>
                      .store (.var p_43.fst) (.var p_42.fst)
                        (.let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var hp, .imm 272, ()) } fun p_44 =>
                         .load i64 (.var p_44.fst) fun ld =>
                         .let_ { sig := [i64, i64], code := .mul i64,
                                 args := (.var ld, .imm 4, ()) } fun p_45 =>
                         .let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var h.work_stk1, .var p_45.fst, ()) } fun p_46 =>
                         .store (.var p.fst) (.var p_46.fst)
                           (.let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var hp, .imm 272, ()) } fun p =>
                            .load i64 (.var p.fst) fun ld =>
                            .let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var ld, .imm 1, ()) } fun p =>
                            .let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var hp, .imm 272, ()) } fun p_47 =>
                            .store (.var p.fst) (.var p_47.fst) (.jump Js.fst ()))))
                     (.jump Js.fst ()))
                  (.jump Js.fst ()))
               (.jump Js.fst ()))
            (.jump Js.fst ()))
         (.jump Js_out ()))
      (.jump Js_out ())) .nil)
    fun Js => .jump Js.fst (.imm 0, ())

private theorem bump_analyzed_clause_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp lim : BitVec 64} {rsn sz : BitVec 32} {h hcur : FullHdr} {ext : List (BitVec 64)}
    {arrs : BumpArrs} {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
    {Js_inc : Cont []} {R : Mem 64 → Prop} {m : Mem 64}
    (hl0 : BumpLengthsOk h arrs) (hfr : BumpHdrFrame h hcur)
    (hrsn_bnd : rsn.toNat + 3 + sz.toNat ≤ h.arena_len.toNat)
    (hmrk_len : mrk.length = h.max_vars.toNat) (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hcov : BumpMarksCov hcur mrk ws1) (hm : BpMem hp h hcur ext arrs mrk ws1 R m)
    (hJs : ∀ m', BpState hp h ext arrs R m' → Js_inc () m') :
    wp Γ Q X (bumpClauseLoopStmt hp lim h rsn sz Js_inc) m := by
  have har_cap : rsn.toNat + 3 + sz.toNat ≤ arrs.arena.length :=
    hl0.arena_len_arr.symm ▸ Nat.le_trans hrsn_bnd hl0.arena_len_le
  dsimp only [bumpClauseLoopStmt]
  refine wp_loop_inv (ts := [i32]) (fun x m1 => x.1.toNat ≤ sz.toNat ∧ BpState hp h ext arrs R m1)
    (fun x _ => sz.toNat - x.1.toNat)
    (fun _ hJj => head_wp_jump rfl rfl
      (hJj (0#32, ()) m ⟨Nat.zero_le _, hcur, mrk, ws1, hfr, hmrk_len, hws1_len, hcov, hm⟩))
    fun _ ⟨j, ⟨⟩⟩ m1 ⟨_, h1, mrk1, ws1', hfr1, hmrk1, hws1', hcov1, hm1⟩ ihj => ?_
  rw [Blocks.get_here]; dsimp only
  have hexit : wp Γ Q X (.jump Js_inc ()) m1 :=
    head_wp_jump rfl rfl (hJs m1 ⟨h1, mrk1, ws1', hfr1, hmrk1, hws1', hcov1, hm1⟩)
  refine bp_jnz_ult (fun hj_lt => ?_) (fun _ => hexit)
  refine bp_ld_hdr (by decide) h1.slice_min_clr_len hm1 <| bp_jnz_ule (fun _ => ?_) (fun _ => hexit)
  have hr3 : (rsn.setWidth 64 + 3#64).toNat = rsn.toNat + 3 := by
    rw [bp_add64 (by rw [bp_z64]; exact Nat.lt_trans (Nat.add_lt_add_right rsn.isLt 3) (by decide)),
      bp_z64]; rfl
  have hr3j : (rsn.setWidth 64 + 3#64 + j.setWidth 64).toNat = rsn.toNat + 3 + j.toNat := by
    rw [bp_add64, hr3, bp_z64]
    rw [hr3, bp_z64]
    exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right rsn.isLt 3) j.isLt) (by decide)
  have hidx_lt : rsn.toNat + 3 + j.toNat < arrs.arena.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) har_cap
  have hj1 : (j + 1#32).toNat = j.toNat + 1 :=
    bp_add32_1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj_lt) sz.isLt)
  refine bp_zext32 <| bp_add_imm <| bp_zext32 <| bp_add_var <|
    bp_ld_ar hm1 hr3j hidx_lt <| bp_lshr1 ?_
  refine wp_join_group (ts := []) (fun _ m2 => BpState hp h ext arrs R m2)
    (fun _ _ m2 hst => by
      rw [Blocks.get_here]
      exact bp_add_imm <| head_wp_jump rfl rfl
        (ihj _ _ (hj1 ▸ Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self _))
          ⟨hj1 ▸ Nat.succ_le_of_lt hj_lt, hst⟩)) fun _ hIn => ?_
  exact bump_analyzed_push_ov_wp hl0 hfr1 hmrk1 hws1' hcov1 hm1 fun m2 hst => hIn () m2 hst

private def BpReasonStepWp (Γ : Env) (Q : Post []) (X : XPost) (hp lim : BitVec 64)
    (h : FullHdr) (rsn : BitVec 32) (Js_inc : Cont []) (m : Mem 64) : Prop :=
  wp Γ Q X
    (.group (sig := [[]]) (fun _ => .cons (fun _ =>
       .group (sig := [[]]) (fun _ => .cons (fun _ => .jump Js_inc ()) .nil) fun Js =>
       .let_ (Op.mk (.cmp .ne i32 .bool (by decide)) (.var rsn, .imm 4294967295#32, ())) fun p3 =>
       .jnz (.var p3.1)
         (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun p4 =>
          .let_ (Op.mk (.add i64) (.var p4.1, .imm 3#64, ())) fun p5 =>
          .let_ (Op.mk (.add i64) (.var hp, .imm 48#64, ())) fun p6 =>
          .load i64 (.var p6.1) fun ld =>
          .let_ (Op.mk (.cmp .ule i64 .bool (by decide)) (.var p5.1, .var ld, ())) fun p7 =>
          .jnz (.var p7.1)
            (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun p8 =>
             .let_ (Op.mk (.add i64) (.var p8.1, .imm 2#64, ())) fun p9 =>
             .let_ (Op.mk (.mul i64) (.var p9.1, .imm 4#64, ())) fun p10 =>
             .let_ (Op.mk (.add i64) (.var h.arena, .var p10.1, ())) fun p11 =>
             .load i32 (.var p11.1) fun ld =>
             .group (sig := [[]]) (fun _ => .cons (fun _ => .jump Js.1 ()) .nil) fun Js =>
             .let_ (Op.mk (.cmp .uge i32 .bool (by decide)) (.var ld, .imm 3#32, ())) fun p12 =>
             .jnz (.var p12.1)
               (.let_ (Op.mk (.zext 32 64) (.var rsn, ())) fun p13 =>
                .let_ (Op.mk (.add i64) (.var p13.1, .imm 3#64, ())) fun p14 =>
                .let_ (Op.mk (.zext 32 64) (.var ld, ())) fun p15 =>
                .let_ (Op.mk (.add i64) (.var p14.1, .var p15.1, ())) fun p16 =>
                .let_ (Op.mk (.add i64) (.var hp, .imm 48#64, ())) fun p17 =>
                .load i64 (.var p17.1) fun ld1 =>
                .let_ (Op.mk (.cmp .ule i64 .bool (by decide)) (.var p16.1, .var ld1, ()))
                  fun p18 =>
                .jnz (.var p18.1)
                  (.let_ (Op.mk (.add i64) (.var hp, .imm 600#64, ())) fun p19 =>
                   .load i64 (.var p19.1) fun ld2 =>
                   .let_ (Op.mk (.add i64) (.var ld2, .imm 1#64, ())) fun p20 =>
                   .let_ (Op.mk (.add i64) (.var hp, .imm 600#64, ())) fun p21 =>
                   .store (.var p20.1) (.var p21.1) (bumpClauseLoopStmt hp lim h rsn ld Js.1))
                  (.jump Js.1 ()))
               (.jump Js.1 ()))
            (.jump Js.1 ()))
         (.jump Js.1 ())) .nil) fun Js3 =>
     .let_ (Op.mk (.cmp .ne i32 .bool (by decide)) (.var rsn, .imm 4294967295#32, ())) fun p2 =>
     .jnz (.var p2.1)
       (.let_ (Op.mk (.and i32) (.var rsn, .imm 2147483648#32, ())) fun p3 =>
        .let_ (Op.mk (.cmp .ne i32 .bool (by decide)) (.var p3.1, .imm 0#32, ())) fun p4 =>
        .jnz (.var p4.1)
          (.let_ (Op.mk (.and i32) (.var rsn, .imm 2147483647#32, ())) fun p =>
           .let_ (Op.mk (.lshr i32) (.var p.1, .imm 1#32, ())) fun p =>
           .group (sig := [[]]) (fun _ => .cons (fun _ => .jump Js_inc ()) .nil) fun Js =>
           .let_ (Op.mk (.zext 32 64) (.var p.1, ())) fun p5 =>
           .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (.var p5.1, .var h.cur_vars, ()))
             fun p6 =>
           .jnz (.var p6.1)
             (.let_ (Op.mk (.zext 32 64) (.var p.1, ())) fun p7 =>
              .let_ (Op.mk (.mul i64) (.var p7.1, .imm 4#64, ())) fun p8 =>
              .let_ (Op.mk (.add i64) (.var h.level, .var p8.1, ())) fun p9 =>
              .load i32 (.var p9.1) fun ld =>
              .let_ (Op.mk (.cmp .ugt i32 .bool (by decide)) (.var ld, .imm 0#32, ())) fun p10 =>
              .jnz (.var p10.1)
                (.let_ (Op.mk (.zext 32 64) (.var p.1, ())) fun p11 =>
                 .let_ (Op.mk (.add i64) (.var h.mark, .var p11.1, ())) fun p12 =>
                 .load i8 (.var p12.1) fun ld =>
                 .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p13 =>
                 .let_ (Op.mk (.zext 8 32) (.var ld, ())) fun p14 =>
                 .let_ (Op.mk (.zext 8 32) (.var p13.1, ())) fun p15 =>
                 .let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (.var p14.1, .var p15.1, ()))
                   fun p16 =>
                 .jnz (.var p16.1)
                   (.let_ (Op.mk (.add i64) (.var hp, .imm 272#64, ())) fun p17 =>
                    .load i64 (.var p17.1) fun ld =>
                    .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (.var ld, .var h.cur_vars, ()))
                      fun p18 =>
                    .jnz (.var p18.1)
                      (.let_ (Op.mk (.zext 32 64) (.var p.1, ())) fun p19 =>
                       .let_ (Op.mk (.add i64) (.var h.mark, .var p19.1, ())) fun p20 =>
                       .let_ (Op.mk (.trunc 32 8) (.imm 1#32, ())) fun p21 =>
                       .store (.var p21.1) (.var p20.1)
                         (.let_ (Op.mk (.add i64) (.var hp, .imm 272#64, ())) fun p22 =>
                          .load i64 (.var p22.1) fun ld =>
                          .let_ (Op.mk (.mul i64) (.var ld, .imm 4#64, ())) fun p23 =>
                          .let_ (Op.mk (.add i64) (.var h.work_stk1, .var p23.1, ())) fun p24 =>
                          .store (t := i32) (.var p.1) (.var p24.1)
                            (.let_ (Op.mk (.add i64) (.var hp, .imm 272#64, ())) fun p =>
                             .load i64 (.var p.1) fun ld =>
                             .let_ (Op.mk (.add i64) (.var ld, .imm 1#64, ())) fun p =>
                             .let_ (Op.mk (.add i64) (.var hp, .imm 272#64, ())) fun p25 =>
                             .store (.var p.1) (.var p25.1) (.jump Js.1 ()))))
                      (.jump Js.1 ()))
                   (.jump Js.1 ()))
                (.jump Js.1 ()))
             (.jump Js.1 ()))
          (.jump Js3.1 ()))
       (.jump Js3.1 ())) m

private theorem bump_analyzed_reason_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp lim : BitVec 64} {rsn : BitVec 32} {h h1 : FullHdr} {ext : List (BitVec 64)}
    {arrs : BumpArrs} {mrk1 : List (BitVec 8)} {ws1' : List (BitVec 32)}
    {Js_inc : Cont []} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hl0 : BumpLengthsOk h arrs) (hfr1 : BumpHdrFrame h h1)
    (hmrk1 : mrk1.length = h.max_vars.toNat) (hws1' : ws1'.length = 2 * h.max_vars.toNat)
    (hcov1 : BumpMarksCov h1 mrk1 ws1') (hm1 : BpMem hp h h1 ext arrs mrk1 ws1' R m1)
    (hJs : ∀ m2, BpState hp h ext arrs R m2 → Js_inc () m2) :
    BpReasonStepWp Γ Q X hp lim h rsn Js_inc m1 := by
  have hal1 : h1.arena_len = h.arena_len := congrArg BumpCoreHdrExceptMcl.arena_len hfr1.core
  have hst1 : BpState hp h ext arrs R m1 := ⟨h1, mrk1, ws1', hfr1, hmrk1, hws1', hcov1, hm1⟩
  dsimp only [BpReasonStepWp]
  refine wp_join_group (ts := []) (fun _ m_r => m1 = m_r) ?_ ?_
  · rintro _ _ m_r rfl; rw [Blocks.get_here]
    refine wp_join_group (ts := []) (fun _ m2 => BpState hp h ext arrs R m2)
      (fun _ _ m2 hst => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs m2 hst))
      fun Js hJs_in => ?_
    have hstay : wp Γ Q X (.jump Js ()) m1 := head_wp_jump rfl rfl (hJs_in () m1 hst1)
    refine bp_jnz_ne_imm (fun _ => ?_) (fun _ => hstay)
    refine bp_zext32 <| bp_add_imm <| bp_ld_hdr (by decide) h1.slice_arena_len hm1 <|
      bp_jnz_ule (fun hr3_le => ?_) (fun _ => hstay)
    have hr3_64 : (rsn.setWidth 64).toNat + 3 < 2 ^ 64 := by
      rw [bp_z64]; exact Nat.lt_trans (Nat.add_lt_add_right rsn.isLt 3) (by decide)
    have hr3 : (rsn.setWidth 64 + 3#64).toNat = rsn.toNat + 3 := by
      rw [bp_add64 hr3_64, bp_z64]; rfl
    have hr2 : (rsn.setWidth 64 + 2#64).toNat = rsn.toNat + 2 := by
      rw [bp_add64 (Nat.lt_trans (Nat.add_lt_add_left (by decide : 2 < 3) _) hr3_64), bp_z64]; rfl
    rw [hr3, hal1] at hr3_le
    have hr2_ar : rsn.toNat + 2 < arrs.arena.length :=
      hl0.arena_len_arr.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.le_trans hr3_le hl0.arena_len_le)
    refine bp_zext32 <| bp_add_imm <| bp_ld_ar hm1 hr2 hr2_ar ?_
    refine wp_join_group (ts := []) (fun _ m2 => BpState hp h ext arrs R m2)
      (fun _ _ m2 hst => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs_in () m2 hst))
      fun Js_mid hJs_mid => ?_
    have hstay2 : wp Γ Q X (.jump Js_mid ()) m1 := head_wp_jump rfl rfl (hJs_mid () m1 hst1)
    refine bp_jnz_uge rfl rfl (fun _ => ?_) (fun _ => hstay2)
    refine bp_zext32 <| bp_add_imm <| bp_zext32 <| bp_add_var <|
      bp_ld_hdr (by decide) h1.slice_arena_len hm1 <|
      bp_jnz_ule (fun hsz_le => ?_) (fun _ => hstay2)
    have hr3sz : (rsn.setWidth 64 + 3#64 + (arrs.arena[rsn.toNat + 2]'hr2_ar).setWidth 64).toNat =
        rsn.toNat + 3 + (arrs.arena[rsn.toNat + 2]'hr2_ar).toNat := by
      rw [bp_add64, hr3, bp_z64]
      rw [hr3, bp_z64]
      exact Nat.lt_trans (Nat.add_lt_add (Nat.add_lt_add_right rsn.isLt 3) (BitVec.isLt _))
        (by decide)
    rw [hr3sz, hal1] at hsz_le
    refine bp_ld_hdr (by decide) h1.slice_search_ticks hm1 <| bp_add_imm <|
      bp_st_hdr (by decide) h1.slice_search_ticks (h1.set_search_ticks_toBytes _) hm1 fun m2 hm2 =>
        bump_analyzed_clause_loop_wp hl0 (BumpHdrFrame.trans hfr1
          (bumpHdrFrame_set_search_ticks h1 (h1.search_ticks + 1#64))) hsz_le hmrk1 hws1' hcov1
          hm2 fun m3 hst => hJs_mid () m3 hst
  · intro Js3 hJs3
    have hfall : wp Γ Q X (.jump Js3 ()) m1 := head_wp_jump rfl rfl (hJs3 () m1 rfl)
    refine bp_jnz_ne_imm (fun _ => ?_) (fun _ => hfall)
    refine bp_and_imm <| bp_jnz_ne_imm (fun _ => ?_) (fun _ => hfall)
    refine bp_and_imm <| bp_lshr1 <|
      wp_join_group (ts := []) (fun _ m2 => BpState hp h ext arrs R m2)
        (fun _ _ m2 hst => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJs m2 hst))
        fun _ hIn => bump_analyzed_push_ov_wp hl0 hfr1 hmrk1 hws1' hcov1 hm1
          fun m2 hst => hIn () m2 hst

/-! ## 2. Top-Level Phase-1 Reason Loop Proof (`bump_analyzed_reason_loop_wp`) -/

public theorem bump_analyzed_reason_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    {P : BitVec 64 → FullHdr → BumpArrs → (Mem 64 → Prop) → Prop}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {arrs : BumpArrs}
    {Js_out : Cont []} {R : Mem 64 → Prop} {m : Mem 64}
    (hBumpD : Γ.Has "kissat_bump_delay" (BumpTiersCallSpecW W2b [i64] [] P))
    (hRedD : Γ.Has "kissat_reduce_delay" (BumpTiersCallSpecW W2b [i64] [] P))
    (hl0 : BumpLengthsOk h arrs) (hm6 : M6Geom hp ext)
    (hcov0 : BumpMarksCov h arrs.mark arrs.work_stk1)
    (hP_upd : ∀ {h1 : FullHdr} {mrk1 : List (BitVec 8)} {ws1 : List (BitVec 32)},
      BumpHdrFrame h h1 → h1.min_clr_len.toNat ≤ h.cur_vars.toNat →
      mrk1.length = h.max_vars.toNat → ws1.length = 2 * h.max_vars.toNat →
      P hp h1 { arrs with mark := mrk1, work_stk1 := ws1 } R)
    (hm : (BumpMem hp h ext arrs ⋆ R) m)
    (hJs : ∀ (h1 : FullHdr) (ext1 : List (BitVec 64)) (arrs1 : BumpArrs)
      (R1 : Mem 64 → Prop) (m1 : Mem 64),
      BumpHdrFrame h h1 → M6Geom hp ext1 →
      (M6ExtInitOk ext → M6ExtInitOk ext1 ∧ W2b ext ext1) →
      BumpLengthsOk h1 arrs1 →
      arrs1.values = arrs.values → arrs1.flags = arrs.flags →
      arrs1.level = arrs.level → arrs1.reason = arrs.reason →
      arrs1.tmp_lits = arrs.tmp_lits → arrs1.arena = arrs.arena →
      BumpMarksCov h1 arrs1.mark arrs1.work_stk1 → P hp h1 arrs1 R1 →
      (BumpMem hp h1 ext1 arrs1 ⋆ R1) m1 →
      Js_out () m1) :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun _Js_1 => .cons (fun p =>
         .group (sig := [[i64]]) (fun Js_2 => .cons (fun p_1 =>
           .group (sig := [[]]) (fun _Js_3 => .cons (fun _ =>
             .group (sig := [[]]) (fun _Js_4 => .cons (fun _ =>
               .jump (Js_out, ()).fst ()) .nil) fun Js =>
             .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var hp, .imm 272, ()) } fun p =>
             .load i64 (.var p.fst) fun ld =>
             .let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool (by decide),
                     args := (.var ld, .var (h.min_clr_len * 10, ()).fst, ()) } fun p =>
             .jnz (.var p.fst)
               (.group (sig := [[]]) (fun Js_4 => .cons (fun _ =>
                  .let_ { sig := [i64, i64], code := .add i64,
                          args := (.var hp, .imm 272, ()) } fun p =>
                  .load i64 (.var p.fst) fun ld =>
                  .let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool (by decide),
                          args := (.var ld, .var h.min_clr_len, ()) } fun p =>
                  .jnz (.var p.fst)
                    (.let_ { sig := [i64, i64], code := .add i64,
                             args := (.var hp, .imm 272, ()) } fun p =>
                     .load i64 (.var p.fst) fun ld =>
                     .let_ { sig := [i64, i64], code := .sub i64,
                             args := (.var ld, .imm 1, ()) } fun p =>
                     .let_ { sig := [i64, i64], code := .add i64,
                             args := (.var hp, .imm 272, ()) } fun p_2 =>
                     .store (.var p.fst) (.var p_2.fst)
                       (.let_ { sig := [i64, i64], code := .add i64,
                                args := (.var hp, .imm 272, ()) } fun p =>
                        .load i64 (.var p.fst) fun ld =>
                        .let_ { sig := [i64, i64], code := .mul i64,
                                args := (.var ld, .imm 4, ()) } fun p =>
                        .let_ { sig := [i64, i64], code := .add i64,
                                args := (.var h.work_stk1, .var p.fst, ()) } fun p =>
                        .load i32 (.var p.fst) fun ld =>
                        .group (sig := [[]]) (fun _Js => .cons (fun _ =>
                          .jump Js_4.fst ()) .nil) fun Js_in =>
                        .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p =>
                        .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                                args := (.var p.fst, .var h.cur_vars, ()) } fun p =>
                        .jnz (.var p.fst)
                          (.let_ { sig := [i32], code := .zext 32 64,
                                   args := (.var ld, ()) } fun p =>
                           .let_ { sig := [i64, i64], code := .add i64,
                                   args := (.var h.mark, .var p.fst, ()) } fun p =>
                           .let_ { sig := [i32], code := .trunc 32 8,
                                   args := (.imm 0, ()) } fun p_3 =>
                           .store (.var p_3.fst) (.var p.fst) (.jump Js_in.fst ()))
                          (.jump Js_in.fst ())))
                    (.call (as := [i64, i64]) (bs := []) "kissat_bump_delay"
                       (.var hp, .imm 0, ()) fun _ => .jump Js.fst ())) .nil)
                  fun Js_in => .jump Js_in.fst ())
               (.call (as := [i64, i64]) (bs := []) "kissat_reduce_delay"
                  (.var hp, .imm 0, ()) fun _ => .jump Js.fst ())) .nil) fun Js_done =>
           .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                   args := (.var p_1.fst, .var p.fst, ()) } fun p_4 =>
           .jnz (.var p_4.fst)
             (.let_ { sig := [i64, i64], code := .add i64,
                      args := (.var hp, .imm 272, ()) } fun p_5 =>
              .load i64 (.var p_5.fst) fun ld =>
              .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool (by decide),
                      args := (.var ld, .var (h.min_clr_len * 10, ()).fst, ()) } fun p_6 =>
              .jnz (.var p_6.fst)
                (.let_ { sig := [i64, i64], code := .mul i64,
                         args := (.var p_1.fst, .imm 4, ()) } fun p_7 =>
                 .let_ { sig := [i64, i64], code := .add i64,
                         args := (.var h.tmp_lits, .var p_7.fst, ()) } fun p_8 =>
                 .load i32 (.var p_8.fst) fun ld =>
                 .let_ { sig := [i32, i32], code := .lshr i32,
                         args := (.var ld, .imm 1, ()) } fun p_9 =>
                 .group (sig := [[i32]]) (fun _Js_rsn => .cons (fun p_rsn =>
                    .group (sig := [[]]) (fun _Js_inc => .cons (fun _ =>
                      .let_ { sig := [i64, i64], code := .add i64,
                              args := (.var p_1.fst, .imm 1, ()) } fun p =>
                      .jump Js_2.fst (.var p.fst, ())) .nil) fun Js_inc =>
                    .group (sig := [[]]) (fun _Js_3 => .cons (fun _ =>
                      .group (sig := [[]]) (fun _Js_4 => .cons (fun _ =>
                        .jump Js_inc.fst ()) .nil) fun Js =>
                      .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                              args := (.var p_rsn.fst, .imm 4294967295, ()) } fun p_3 =>
                      .jnz (.var p_3.fst)
                        (.let_ { sig := [i32], code := .zext 32 64,
                                 args := (.var p_rsn.fst, ()) } fun p_4 =>
                         .let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var p_4.fst, .imm 3, ()) } fun p_5 =>
                         .let_ { sig := [i64, i64], code := .add i64,
                                 args := (.var hp, .imm 48, ()) } fun p_6 =>
                         .load i64 (.var p_6.fst) fun ld =>
                         .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool (by decide),
                                 args := (.var p_5.fst, .var ld, ()) } fun p_7 =>
                         .jnz (.var p_7.fst)
                           (.let_ { sig := [i32], code := .zext 32 64,
                                    args := (.var p_rsn.fst, ()) } fun p_8 =>
                            .let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var p_8.fst, .imm 2, ()) } fun p_9 =>
                            .let_ { sig := [i64, i64], code := .mul i64,
                                    args := (.var p_9.fst, .imm 4, ()) } fun p_10 =>
                            .let_ { sig := [i64, i64], code := .add i64,
                                    args := (.var h.arena, .var p_10.fst, ()) } fun p_11 =>
                            .load i32 (.var p_11.fst) fun ld =>
                            .group (sig := [[]]) (fun _Js_4 => .cons (fun _ =>
                              .jump Js.fst ()) .nil) fun Js =>
                            .let_ { sig := [i32, i32], code := .cmp .uge i32 .bool (by decide),
                                    args := (.var ld, .imm 3, ()) } fun p_12 =>
                            .jnz (.var p_12.fst)
                              (.let_ { sig := [i32], code := .zext 32 64,
                                       args := (.var p_rsn.fst, ()) } fun p_13 =>
                               .let_ { sig := [i64, i64], code := .add i64,
                                       args := (.var p_13.fst, .imm 3, ()) } fun p_14 =>
                               .let_ { sig := [i32], code := .zext 32 64,
                                       args := (.var ld, ()) } fun p_15 =>
                               .let_ { sig := [i64, i64], code := .add i64,
                                       args := (.var p_14.fst, .var p_15.fst, ()) } fun p_16 =>
                               .let_ { sig := [i64, i64], code := .add i64,
                                       args := (.var hp, .imm 48, ()) } fun p_17 =>
                               .load i64 (.var p_17.fst) fun ld_1 =>
                               .let_ { sig := [i64, i64], code := .cmp .ule i64 .bool (by decide),
                                       args := (.var p_16.fst, .var ld_1, ()) } fun p_18 =>
                               .jnz (.var p_18.fst)
                                 (.let_ { sig := [i64, i64], code := .add i64,
                                          args := (.var hp, .imm 600, ()) } fun p_19 =>
                                  .load i64 (.var p_19.fst) fun ld_2 =>
                                  .let_ { sig := [i64, i64], code := .add i64,
                                          args := (.var ld_2, .imm 1, ()) } fun p_20 =>
                                  .let_ { sig := [i64, i64], code := .add i64,
                                          args := (.var hp, .imm 600, ()) } fun p_21 =>
                                  .store (.var p_20.fst) (.var p_21.fst)
                                    (bumpClauseLoopStmt hp (h.min_clr_len * 10, ()).fst h
                                      p_rsn.fst ld Js.fst))
                                 (.jump Js.fst ()))
                              (.jump Js.fst ()))
                           (.jump Js.fst ()))
                        (.jump Js.fst ())) .nil) fun Js_3 =>
                    .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                            args := (.var p_rsn.fst, .imm 4294967295, ()) } fun p_2 =>
                    .jnz (.var p_2.fst)
                      (.let_ { sig := [i32, i32], code := .and i32,
                               args := (.var p_rsn.fst, .imm 2147483648, ()) } fun p_3 =>
                       .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                               args := (.var p_3.fst, .imm 0, ()) } fun p_4 =>
                       .jnz (.var p_4.fst)
                         (.let_ { sig := [i32, i32], code := .and i32,
                                  args := (.var p_rsn.fst, .imm 2147483647, ()) } fun p =>
                          .let_ { sig := [i32, i32], code := .lshr i32,
                                  args := (.var p.fst, .imm 1, ()) } fun p =>
                          .group (sig := [[]]) (fun _Js_4 => .cons (fun _ =>
                            .jump Js_inc.fst ()) .nil) fun Js =>
                          .let_ { sig := [i32], code := .zext 32 64,
                                  args := (.var p.fst, ()) } fun p_5 =>
                          .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                                  args := (.var p_5.fst, .var h.cur_vars, ()) } fun p_6 =>
                          .jnz (.var p_6.fst)
                            (.let_ { sig := [i32], code := .zext 32 64,
                                     args := (.var p.fst, ()) } fun p_7 =>
                             .let_ { sig := [i64, i64], code := .mul i64,
                                     args := (.var p_7.fst, .imm 4, ()) } fun p_8 =>
                             .let_ { sig := [i64, i64], code := .add i64,
                                     args := (.var h.level, .var p_8.fst, ()) } fun p_9 =>
                             .load i32 (.var p_9.fst) fun ld =>
                             .let_ { sig := [i32, i32], code := .cmp .ugt i32 .bool (by decide),
                                     args := (.var ld, .imm 0, ()) } fun p_10 =>
                             .jnz (.var p_10.fst)
                               (.let_ { sig := [i32], code := .zext 32 64,
                                        args := (.var p.fst, ()) } fun p_11 =>
                                .let_ { sig := [i64, i64], code := .add i64,
                                        args := (.var h.mark, .var p_11.fst, ()) } fun p_12 =>
                                .load i8 (.var p_12.fst) fun ld =>
                                .let_ { sig := [i32], code := .trunc 32 8,
                                        args := (.imm 0, ()) } fun p_13 =>
                                .let_ { sig := [i8], code := .zext 8 32,
                                        args := (.var ld, ()) } fun p_14 =>
                                .let_ { sig := [i8], code := .zext 8 32,
                                        args := (.var p_13.fst, ()) } fun p_15 =>
                                .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool (by decide),
                                        args := (.var p_14.fst, .var p_15.fst, ()) } fun p_16 =>
                                .jnz (.var p_16.fst)
                                  (.let_ { sig := [i64, i64], code := .add i64,
                                           args := (.var hp, .imm 272, ()) } fun p_17 =>
                                   .load i64 (.var p_17.fst) fun ld =>
                                   .let_ { sig := [i64, i64],
                                           code := .cmp .ult i64 .bool (by decide),
                                           args := (.var ld, .var h.cur_vars, ()) } fun p_18 =>
                                   .jnz (.var p_18.fst)
                                     (.let_ { sig := [i32], code := .zext 32 64,
                                              args := (.var p.fst, ()) } fun p_19 =>
                                      .let_ { sig := [i64, i64], code := .add i64,
                                              args := (.var h.mark, .var p_19.fst, ()) } fun p_20 =>
                                      .let_ { sig := [i32], code := .trunc 32 8,
                                              args := (.imm 1, ()) } fun p_21 =>
                                      .store (.var p_21.fst) (.var p_20.fst)
                                        (.let_ { sig := [i64, i64], code := .add i64,
                                                 args := (.var hp, .imm 272, ()) } fun p_22 =>
                                         .load i64 (.var p_22.fst) fun ld =>
                                         .let_ { sig := [i64, i64], code := .mul i64,
                                                 args := (.var ld, .imm 4, ()) } fun p_23 =>
                                         .let_ { sig := [i64, i64], code := .add i64,
                                                 args := (.var h.work_stk1,
                                                          .var p_23.fst, ()) } fun p_24 =>
                                         .store (.var p.fst) (.var p_24.fst)
                                           (.let_ { sig := [i64, i64], code := .add i64,
                                                    args := (.var hp, .imm 272, ()) } fun p =>
                                            .load i64 (.var p.fst) fun ld =>
                                            .let_ { sig := [i64, i64], code := .add i64,
                                                    args := (.var ld, .imm 1, ()) } fun p =>
                                            .let_ { sig := [i64, i64], code := .add i64,
                                                    args := (.var hp, .imm 272, ()) } fun p_25 =>
                                            .store (.var p.fst) (.var p_25.fst)
                                              (.jump Js.fst ()))))
                                     (.jump Js.fst ()))
                                  (.jump Js.fst ()))
                               (.jump Js.fst ()))
                            (.jump Js.fst ()))
                         (.jump Js_3.fst ()))
                      (.jump Js_3.fst ())) .nil) fun Js =>
                 .let_ { sig := [i32], code := .zext 32 64, args := (.var p_9.fst, ()) } fun p_2 =>
                 .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                         args := (.var p_2.fst, .var h.cur_vars, ()) } fun p_3 =>
                 .jnz (.var p_3.fst)
                   (.let_ { sig := [i32], code := .zext 32 64, args := (.var p_9.fst, ()) } fun p =>
                    .let_ { sig := [i64, i64], code := .mul i64,
                            args := (.var p.fst, .imm 4, ()) } fun p =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var h.reason, .var p.fst, ()) } fun p =>
                    .load i32 (.var p.fst) fun ld =>
                    .jump Js.fst (.var ld, ()))
                   (.jump Js.fst (.imm 4294967295, ())))
                (.jump Js_done.fst ()))
             (.jump Js_done.fst ())) .nil)
           fun Js => .jump Js.fst (.imm 0, ())) .nil) fun Js =>
       .let_ { sig := [i64, i64], code := .cmp .ugt i64 .bool (by decide),
               args := (.var h.tmp_len, .var h.cur_vars, ()) } fun p =>
       .jnz (.var p.fst)
         (.jump Js.fst (.var h.cur_vars, ()))
         (.jump Js.fst (.var h.tmp_len, ()))) m := by
  have hm_open : BpMem hp h h ext arrs arrs.mark arrs.work_stk1 R m :=
    phase1Rem_open hp h h ext arrs arrs.mark arrs.work_stk1 (BumpHdrFrame.refl h) R m hm
  refine wp_join_group (ts := [i64]) (fun x m0 => x.1.toNat ≤ h.cur_vars.toNat ∧ m = m0) ?_
    (fun _ hJ1 => bp_jnz_ugt rfl rfl
      (fun _ => head_wp_jump rfl rfl (hJ1 _ _ ⟨Nat.le_refl _, rfl⟩))
      (fun hle => head_wp_jump rfl rfl (hJ1 _ _ ⟨hle, rfl⟩)))
  rintro _ ⟨tlen, ⟨⟩⟩ m0 ⟨htlen_le, rfl⟩
  rw [Blocks.get_here]; dsimp only
  refine wp_loop_inv (ts := [i64]) (fun x m1 => x.1.toNat ≤ tlen.toNat ∧ BpState hp h ext arrs R m1)
    (fun x _ => tlen.toNat - x.1.toNat)
    (fun _ hJi => head_wp_jump rfl rfl (hJi (0#64, ()) m
      ⟨Nat.zero_le _, h, arrs.mark, arrs.work_stk1, BumpHdrFrame.refl h, hl0.mark_len,
        hl0.work_stk1_len, hcov0, hm_open⟩))
    fun _ ⟨i, ⟨⟩⟩ m1 ⟨_, h1, mrk1, ws1, hfr1, hmrk1, hws1, hcov1, hm1⟩ ihi => ?_
  rw [Blocks.get_here]; dsimp only
  refine wp_join_group (ts := []) (fun _ m1' => BpState hp h ext arrs R m1')
    (fun _ _ m1' ⟨h1', mrk1', ws1', hfr1', hmrk1', hws1', hcov1', hm1'⟩ => by
      rw [Blocks.get_here]
      exact bump_analyzed_unwind_wp hBumpD hRedD hl0 hfr1' hm6 hmrk1' hws1' hcov1'
        (fun hfr_k hmcl_k hmrk_k => hP_upd hfr_k hmcl_k hmrk_k hws1') hm1' hJs)
    fun Js_done hJs_done => ?_
  have hdone : wp Γ Q X (.jump Js_done ()) m1 :=
    head_wp_jump rfl rfl (hJs_done () m1 ⟨h1, mrk1, ws1, hfr1, hmrk1, hws1, hcov1, hm1⟩)
  refine bp_jnz_ult (fun hi_lt => ?_) (fun _ => hdone)
  refine bp_ld_hdr (by decide) h1.slice_min_clr_len hm1 <| bp_jnz_ule (fun _ => ?_) (fun _ => hdone)
  have hi_tl : i.toNat < arrs.tmp_lits.length :=
    hl0.tmp_lits_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi_lt htlen_le) hl0.cur_vars_le
  have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
    bp_add64 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi_lt) tlen.isLt)
  refine bp_ld_tmp hm1 rfl hi_tl <| bp_lshr1 ?_
  refine wp_join_group (ts := [i32]) (fun _ m_r => m1 = m_r) ?_ fun _ hJrsn => ?_
  · rintro _ ⟨rsn, ⟨⟩⟩ m_r rfl; rw [Blocks.get_here]; dsimp only
    refine wp_join_group (ts := []) (fun _ m2 => BpState hp h ext arrs R m2)
      (fun _ _ m2 hst => by
        rw [Blocks.get_here]
        exact bp_add_imm <| head_wp_jump rfl rfl
          (ihi _ _ (hi1 ▸ Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _))
            ⟨hi1 ▸ Nat.succ_le_of_lt hi_lt, hst⟩))
      fun _ hInc => bump_analyzed_reason_step_wp hl0 hfr1 hmrk1 hws1 hcov1 hm1
        fun m2 hst => hInc () m2 hst
  · refine bp_zext32 <| bp_jnz_ult (fun huv => ?_)
      (fun _ => head_wp_jump rfl rfl (hJrsn _ _ rfl))
    rw [bp_z64] at huv
    exact bp_zext32 <| bp_ld_rsn hm1 (bp_z64 _)
      (hl0.reason_len.symm ▸ Nat.lt_of_lt_of_le huv hl0.cur_vars_le) <|
      head_wp_jump rfl rfl (hJrsn _ _ rfl)

end LeanQbe.T.Examples.Kissat.Proofs.Bump
