module

public import LeanQbe.T.Examples.Kissat.Src.Parse
public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_parse_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Parse.IngestLoop0
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Kissat Parse `kissat_parse_clause` WP Proof

Canonical FrameCalc WP proof for `Src.Parse.kissat_parse_clause_body`.
-/

set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Parse

open LeanQbe
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Parse
open Std.Sat
open Std.ExtHashMap

private abbrev ParseClauseSomePost
    (F : ParseExtraFrame) (strict : Bool) (hp cnf_ptr : BitVec 64) (cnfBytes : List UInt8)
    (i0 : Nat) (accCnf : CNF Nat) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (Q : Post [i64]) (cl : CNF.Clause Nat) (rest : List UInt8) : Prop :=
  ∀ (r : BitVec 64) (h'' : FullHdr) (vs'' : ArrVals) (j : Nat) (m'' : Mem 64),
    (∀ lit ∈ cl.literals, 1 ≤ lit.fst) →
    i0 < j → j ≤ cnfBytes.length → List.drop j cnfBytes = rest →
    ParseClauseBodyHdrPres h0 h'' → (strict = true → ParseClauseTailPres h0 h'') →
    ParseHdrBounds h'' →
    ArrLensOk h'' parseClauseArrs vs'' →
    (h''.cur_vars.toNat =
      if h0.d.mv.toNat < h0.extend_cap.toNat then h''.extend_len.toNat else h0.d.mv.toNat) →
    h''.d.cur = cnf_ptr + BitVec.ofNat 64 j →
    TumbleInv (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      h''.extend_len.toNat vs''.frame_dec →
    TumbleCovers (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs''.frame_dec (shiftDownCnf (accCnf.add cl)) →
    CnfVarsLt h0.d.mv.toNat (shiftDownCnf (accCnf.add cl)) →
    r = 1#64 ∨ r = 2#64 ∨ r = 3#64 →
    (r = 1#64 → ∃ F_cur',
      ParseSparseInvW (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
        vs''.frame_dec) (shiftDownCnf (accCnf.add cl))) F_cur' h'' vs'' ∧
      (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs''.frame_dec)
        (shiftDownCnf (accCnf.add cl))).Entails (cnfOfClauses F_cur')) →
    (r = 2#64 → (shiftDownCnf (accCnf.add cl)).Unsat) →
    (∀ vext l, 2 * h0.d.mv.toNat ≤ vext.length → l < 2 * h0.d.mv.toNat →
      TumbleValsRel (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
        vs0.frame_dec vext vs0.values →
      TumbleUnusedZero (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
        h0.extend_len.toNat vs0.values →
      cl = CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l] →
      vext[l]?.getD 0#8 = 0#8 →
      r = 1#64 ∧
      TumbleValsRel (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
        vs''.frame_dec ((vext.set l 1#8).set (l ^^^ 1) 255#8) vs''.values ∧
      TumbleUnusedZero (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
        h''.extend_len.toNat vs''.values ∧
      h''.trail_end.toNat = h0.trail_end.toNat + 1) →
    (∀ vext l, 2 * h0.d.mv.toNat ≤ vext.length → l < 2 * h0.d.mv.toNat →
      TumbleValsRel (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
        vs0.frame_dec vext vs0.values →
      cl = CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l] →
      vext[l]?.getD 0#8 = 255#8 → r = 2#64) →
    (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h'' vs'' ⋆ F hp h'' ⋆ R) m'' →
    Q (r, ()) m''

private abbrev afterFiltExpr (hp tmpPtr : Val i64) (kept : Val i32) :
    Expr Val Cont [i64] :=
  Expr.group
    (fun Js : Tup Cont [[i32]] => Blocks.cons (fun p_12 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  args := (Arg.var p_12.fst, Arg.var kept, ()) } fun p_13 =>
      Expr.jnz (Arg.var p_13.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                     args := (Arg.var p_12.fst, ()) } fun p_14 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p_14.fst, Arg.imm 4, ()) } fun p_15 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var tmpPtr, Arg.var p_15.fst, ()) } fun p_16 =>
         Expr.load i32 (Arg.var p_16.fst) fun ld =>
         Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                     args := (Arg.var ld, Arg.imm 1, ()) } fun p_17 =>
         Expr.call (as := [i64, i32]) (bs := []) "kissat_activate_literal"
           (Arg.var (V := Val) (t := i64) hp, Arg.var p_17.fst, ()) fun _ =>
         Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var p_12.fst, Arg.imm 1, ()) } fun p =>
         Expr.jump Js.fst (Arg.var p.fst, ()))
        (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                     args := (Arg.var kept, Arg.imm 0, ()) } fun p_14 =>
         Expr.jnz (Arg.var p_14.fst)
           (Expr.ret (Arg.imm (t := i64) 2, ()))
           (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                        args := (Arg.var kept, Arg.imm 1, ()) } fun p_15 =>
            Expr.jnz (Arg.var p_15.fst)
              (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                           args := (Arg.imm 0, ()) } fun p_16 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var p_16.fst, Arg.imm 4, ()) } fun p_17 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var tmpPtr, Arg.var p_17.fst, ()) } fun p_18 =>
               Expr.load i32 (Arg.var p_18.fst) fun ld =>
               Expr.call (as := [i64, i32, i32, i32]) (bs := []) "kissat_assign_at_level"
                 (Arg.var hp, Arg.var ld, Arg.imm 4294967295, Arg.imm 0, ()) fun _ =>
               Expr.ret (Arg.imm (t := i64) 1, ()))
              (Expr.call (as := [i64, i32, i32, Ty.bool]) (bs := [i64]) "kissat_new_clause"
                 (Arg.var hp, Arg.var kept, Arg.imm 0, Arg.imm false, ()) fun p =>
               Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                           args := (Arg.var p.fst, Arg.imm 4294967295, ()) } fun p =>
               Expr.jnz (Arg.var p.fst)
                 (Expr.ret (Arg.imm (t := i64) 3, ()))
                 (Expr.ret (Arg.imm (t := i64) 1, ())))))) Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm (t := i32) 0, ()))

private abbrev afterLoop0Expr (hp tmpPtr markPtr valsPtr : Val i64) (cnt : Val i32)
    (taut err : Val Ty.bool) : Expr Val Cont [i64] :=
  Expr.group
    (fun Js : Tup Cont [[i32]] => Blocks.cons (fun p_8 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  args := (Arg.var p_8.fst, Arg.var cnt, ()) } fun p_9 =>
      Expr.jnz (Arg.var p_9.fst)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                     args := (Arg.var p_8.fst, ()) } fun p_10 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var p_10.fst, Arg.imm 4, ()) } fun p_11 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var tmpPtr, Arg.var p_11.fst, ()) } fun p_12 =>
         Expr.load i32 (Arg.var p_12.fst) fun ld =>
         Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                     args := (Arg.var ld, Arg.imm 1, ()) } fun p_13 =>
         Expr.group
           (fun _Js : Tup Cont [[]] => Blocks.cons (fun _ =>
              Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var p_8.fst, Arg.imm 1, ()) } fun p =>
              Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
           (fun Js =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var p_13.fst, ()) } fun p_14 =>
            Expr.load i64 (Arg.var hp) fun ld =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                        args := (Arg.var p_14.fst, Arg.var ld, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                           args := (Arg.var p_13.fst, ()) } fun p =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var markPtr, Arg.var p.fst, ()) } fun p =>
               Expr.let_ { sig := [i32], code := OpCode.trunc 32 8,
                           args := (Arg.imm 0, ()) } fun p_15 =>
               Expr.store (Arg.var p_15.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))
              (Expr.jump Js.fst ())))
        (Expr.jnz (Arg.var err)
           (Expr.ret (Arg.imm (t := i64) 0, ()))
           (Expr.jnz (Arg.var taut)
              (Expr.ret (Arg.imm (t := i64) 1, ()))
              (Expr.group
                (fun Js : Tup Cont [[i32, i32]] => Blocks.cons (fun p_10 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                              args := (Arg.var p_10.snd.fst, Arg.var cnt, ()) } fun p_11 =>
                  Expr.jnz (Arg.var p_11.fst)
                    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                 args := (Arg.var p_10.snd.fst, ()) } fun p =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                 args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var tmpPtr, Arg.var p.fst, ()) } fun p =>
                     Expr.load i32 (Arg.var p.fst) fun ld_6 =>
                     Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                 args := (Arg.var ld_6, ()) } fun p =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var valsPtr, Arg.var p.fst, ()) } fun p =>
                     Expr.load i8 (Arg.var p.fst) fun ld_7 =>
                     Expr.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                 args := (Arg.imm 0, ()) } fun p =>
                     Expr.let_ { sig := [i8], code := OpCode.sext 8 32,
                                 args := (Arg.var ld_7, ()) } fun p_12 =>
                     Expr.let_ { sig := [i8], code := OpCode.sext 8 32,
                                 args := (Arg.var p.fst, ()) } fun p =>
                     Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.sgt i32 Ty.bool rfl,
                                 args := (Arg.var p_12.fst, Arg.var p.fst, ()) } fun p =>
                     Expr.jnz (Arg.var p.fst)
                       (Expr.ret (Arg.imm (t := i64) 1, ()))
                       (Expr.group
                         (fun _Js : Tup Cont [[i32]] => Blocks.cons (fun p =>
                            Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                        args := (Arg.var p_10.snd.fst, Arg.imm 1, ()) } fun p_13 =>
                            Expr.jump Js.fst (Arg.var p.fst, Arg.var p_13.fst, ())) Blocks.nil)
                         (fun Js =>
                          Expr.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                      args := (Arg.imm 0, ()) } fun p =>
                          Expr.let_ { sig := [i8], code := OpCode.sext 8 32,
                                      args := (Arg.var ld_7, ()) } fun p_13 =>
                          Expr.let_ { sig := [i8], code := OpCode.sext 8 32,
                                      args := (Arg.var p.fst, ()) } fun p =>
                          Expr.let_
                            { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                              args := (Arg.var p_13.fst, Arg.var p.fst, ()) } fun p =>
                          Expr.jnz (Arg.var p.fst)
                            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                         args := (Arg.var p_10.fst, ()) } fun p =>
                             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                         args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var tmpPtr, Arg.var p.fst, ()) } fun p =>
                             Expr.store (Arg.var ld_6) (Arg.var p.fst)
                               (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                            args := (Arg.var p_10.fst, Arg.imm 1, ()) } fun p =>
                                Expr.jump Js.fst (Arg.var p.fst, ())))
                            (Expr.jump Js.fst (Arg.var p_10.fst, ())))))
                    (afterFiltExpr hp tmpPtr p_10.fst)) Blocks.nil)
                (fun Js => Expr.jump Js.fst (Arg.imm (t := i32) 0, Arg.imm (t := i32) 0, ()))))))
      Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm (t := i32) 0, ()))

private theorem nodup_mem_erase_ne : ∀ {xs : List Nat} {x n : Nat},
    xs.Nodup → x ∈ xs.erase n → x ≠ n := by
  intro xs x n hnd hx
  induction xs with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    by_cases han : a = n
    · subst han
      simp only [List.erase_cons_head] at hx
      exact fun h => hnd.1 (h ▸ hx)
    · have hne : (a == n) = false :=
        Bool.eq_false_iff.mpr fun h => han (beq_iff_eq.mp h)
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte] at hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact han
      · exact ih hnd.2 hx

private theorem nodup_lt_le : ∀ {n : Nat} {xs : List Nat},
    xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro xs _ hlt
    cases xs with
    | nil => simp
    | cons x _ => exact absurd (hlt x List.mem_cons_self) (by omega)
  | succ n ih =>
    intro xs hnd hlt
    by_cases hmem : n ∈ xs
    · have hnd' : (xs.erase n).Nodup := hnd.erase n
      have hlt' : ∀ x ∈ xs.erase n, x < n := by
        intro x hx
        have hmem_x : x ∈ xs := List.mem_of_mem_erase hx
        have hne : x ≠ n := nodup_mem_erase_ne hnd hx
        have := hlt x hmem_x
        omega
      have hlen := ih hnd' hlt'
      rw [List.length_erase_of_mem hmem] at hlen
      have hpos : 0 < xs.length := List.length_pos_of_mem hmem
      omega
    · exact Nat.le_trans (ih hnd (fun x hx => by
        have := hlt x hx
        have hne : x ≠ n := fun h => hmem (h ▸ hx)
        omega)) (Nat.le_succ n)

private theorem nodup_map_range (f : Nat → Nat) (m : Nat)
    (hinj : ∀ a b, a < m → b < m → f a = f b → a = b) :
    ((List.range m).map f).Nodup := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨ih (fun a b ha hb => hinj a b (by omega) (by omega)), by simp, ?_⟩
    intro x hx y hy hxy
    rw [List.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩
    rw [List.mem_range] at ha
    rw [List.mem_singleton] at hy
    subst hy
    have heq := hinj a m (by omega) (by omega) hxy
    omega

private theorem nat_eq_or_xor1_of_div2 {a b : Nat} (h : a / 2 = b / 2) :
    a = b ∨ a = b ^^^ 1 := by
  have hb : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
  have ha : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
  have h1_succ : ∀ k : Nat, Nat.testBit 1 (k + 1) = false := by
    intro k
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hp : 1 < 2 ^ (k + 1) := Nat.one_lt_pow (Nat.succ_ne_zero k) (by decide)
    rw [Nat.div_eq_of_lt hp]
    rfl
  rcases Nat.mod_two_eq_zero_or_one b with hbp | hbp <;>
    rcases Nat.mod_two_eq_zero_or_one a with hap | hap
  · left; omega
  · right
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor]
    cases k with
    | zero => simp [Nat.testBit_zero, hap, hbp]
    | succ k => rw [h1_succ k, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, h]
  · right
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor]
    cases k with
    | zero => simp [Nat.testBit_zero, hap, hbp]
    | succ k => rw [h1_succ k, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, h]
  · left; omega

private theorem parseClauseHdrPres_of_eqs {h h' : FullHdr}
    (hcfg : h.CfgEq h')
    (hcl : h'.cur_level = h.cur_level) (hprop : h'.propagated = h.propagated)
    (hfuel : h'.fuel = h.fuel) (hoom : h'.oom = h.oom) (hprob : h'.probing = h.probing)
    (hinc : h'.inconsistent = h.inconsistent) (hdm : h'.dense_mode = h.dense_mode)
    (htmp : h'.tmp_len = h.tmp_len) (hmc : h'.min_clr_len = h.min_clr_len)
    (hdel : h'.delayed_len = h.delayed_len) (hst : h'.search_ticks = h.search_ticks)
    (hstab : h'.stable = h.stable) :
    ParseClauseHdrPres h h' :=
  ⟨hcfg, hcl, hprop, hfuel, hoom, hprob, hinc, hdm, htmp, hmc, hdel, hst, hstab⟩

private theorem parseSparseInvW_with_tmp {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hsp : ParseSparseInvW F0 F_cur h vs)
    (tmp' : List (BitVec 32)) :
    ParseSparseInvW F0 F_cur h { vs with tmp_lits := tmp' } :=
  { witness := coreWitnessInv_congr_vals (vs₁ := vs) (vs₂ := { vs with tmp_lits := tmp' })
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hsp.witness
    dense_zero := hsp.dense_zero
    cur_level_zero := hsp.cur_level_zero
    arena_nodup := hsp.arena_nodup
    marks_clear := hsp.marks_clear
    last_learned := hsp.last_learned
    extend_len_le := hsp.extend_len_le }

private theorem trail_end_lt_of_unassigned {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {lit : Nat} (hlit : lit < 2 * h.cur_vars.toNat)
    (hunass : vs.values[lit]?.getD 0#8 = 0#8) :
    h.trail_end.toNat < h.cur_vars.toNat := by
  let f : Nat → Nat := fun k => (vs.trail[k]?.getD 0#32).toNat / 2
  let vars := (List.range h.trail_end.toNat).map f
  have hnd_vars : vars.Nodup := nodup_map_range f h.trail_end.toNat hw.trail_vars_nodup
  have hnot_mem : lit / 2 ∉ vars := by
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨k, hk, heq⟩
    rw [List.mem_range] at hk
    have hcases := nat_eq_or_xor1_of_div2 heq
    rcases hcases with h1 | h2
    · have ht := (hw.vals_true_iff lit hlit).mpr ⟨k, hk, h1⟩
      rw [ht] at hunass; contradiction
    · have hf := (hw.vals_false_iff lit hlit).mpr ⟨k, hk, h2⟩
      rw [hf] at hunass; contradiction
  have hnd_all : (lit / 2 :: vars).Nodup := List.nodup_cons.mpr ⟨hnot_mem, hnd_vars⟩
  have hlt_all : ∀ x ∈ lit / 2 :: vars, x < h.cur_vars.toNat := by
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · rw [List.mem_map] at hx
      rcases hx with ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      have := hw.trail_lits_lt k hk
      dsimp only [f]; omega
  have hle := nodup_lt_le hnd_all hlt_all
  simp only [List.length_cons, vars, List.length_map, List.length_range] at hle
  omega

private theorem ingest_val_false_of_vext_no_uz {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {cnt : BitVec 32} {taut : Bool} {l : Nat}
    {vext : List (BitVec 8)}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 [l] cnt taut h vs)
    (hl_lt : l < 2 * h0.d.mv.toNat) (_hvl : 2 * h0.d.mv.toNat ≤ vext.length)
    (hr0 : TumbleValsRel (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      vs0.frame_dec vext vs0.values)
    (hvextf : vext[l]?.getD 0#8 = 0xFF#8) :
    vs.values[(vs.tmp_lits[0]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 := by
  obtain ⟨_, _, htmp0⟩ := ingest_singleton_tmp0 hcs
  have hrel0 := hr0 l hl_lt
  cases htum : decide (h0.d.mv.toNat < h0.extend_cap.toNat) with
  | false =>
    have hnot : ¬ (h0.d.mv.toNat < h0.extend_cap.toNat) := of_decide_eq_false htum
    simp only [htum] at hrel0
    have htl0 : tumbleLit false vs0.frame_dec l < 2 * h0.cur_vars.toNat := by
      rw [hcs.hcv0]; simp only [hnot, ↓reduceIte]
      unfold tumbleLit tumblePi; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    have hvals := hcs.hvals_pres _ htl0
    have htl_eq : tumbleLit false vs.frame_dec l = tumbleLit false vs0.frame_dec l := rfl
    rw [htmp0, htum, htl_eq, hvals, hvextf] at *
    simpa using hrel0.symm
  | true =>
    have hpos : h0.d.mv.toNat < h0.extend_cap.toNat := of_decide_eq_true htum
    by_cases hmap0 : vs0.frame_dec[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
    · simp only [htum, hmap0] at hrel0
      rw [hrel0] at hvextf; cases hvextf
    · simp only [htum, hmap0] at hrel0
      have hfd := hcs.hfd_mono htum (l / 2) (by omega) hmap0
      have htl_eq : tumbleLit true vs.frame_dec l = tumbleLit true vs0.frame_dec l := by
        unfold tumbleLit tumblePi; simp only [↓reduceIte, hfd]
      have htm0 := (hcs.htm0 htum).2.2.1 (l / 2) (by omega)
      have hlt_ext : (vs0.frame_dec[l / 2]?.getD 0xFFFFFFFF#32).toNat < h0.extend_len.toNat := by
        rcases htm0 with hff | hlt
        · exact absurd hff hmap0
        · exact hlt
      have htl0 : tumbleLit true vs0.frame_dec l < 2 * h0.cur_vars.toNat := by
        rw [hcs.hcv0]; simp only [hpos, ↓reduceIte]
        unfold tumbleLit tumblePi; simp only [↓reduceIte]; omega
      have hvals := hcs.hvals_pres _ htl0
      rw [htmp0, htum, htl_eq, hvals, hvextf] at *
      simpa using hrel0.symm

private theorem ingest_unit_false_absurd_no_uz {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs1 vs2 : ArrVals} {cnt : BitVec 32} {taut : Bool} {l : Nat}
    {kept : Nat} {vext : List (BitVec 8)}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 [l] cnt taut h vs1)
    (hfs : IngestFiltState h vs1.tmp_lits cnt.toNat kept cnt.toNat vs2)
    (hl_lt : l < 2 * h0.d.mv.toNat) (hvl : 2 * h0.d.mv.toNat ≤ vext.length)
    (hr0 : TumbleValsRel (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      vs0.frame_dec vext vs0.values)
    (hvals2 : vs2.values = vs1.values)
    (hkept_pos : 0 < kept)
    (hvextf : vext[l]?.getD 0#8 = 0xFF#8) :
    False := by
  obtain ⟨_, hcnt1, _⟩ := ingest_singleton_tmp0 hcs
  have hk0 := hfs.hkept_zero 0 hkept_pos
  obtain ⟨j, hj, hjeq⟩ := hfs.hkept_from 0 hkept_pos
  have hj0 : j = 0 := by omega
  subst hj0
  have hvff := ingest_val_false_of_vext_no_uz hcs hl_lt hvl hr0 hvextf
  rw [hjeq, hvals2, hvff] at hk0
  cases hk0

private theorem parse_clause_sat_exit
    {F : ParseExtraFrame} (hF : ParseExtraFrameOk F)
    {Q : Post [i64]} {hp cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {i0 j kept i : Nat}
    {accCnf : CNF Nat} {F_cur : List (List Nat)} {h0 h' : FullHdr}
    {vs0 vs' : ArrVals} {cnt' : BitVec 32} {acc' : List Nat}
    {cl : CNF.Clause Nat} {rest : List UInt8}
    {mrk' : List (BitVec 8)} {tmp' : List (BitVec 32)} {m3 : Mem 64} {R : Mem 64 → Prop}
    {strict : Bool}
    (hhar : IngestAfterReadInv accCnf F_cur h0 vs0 cnfBytes i0 j cl rest acc' cnt' false h' vs')
    (hdcur1 : h'.d.cur = cnf_ptr + BitVec.ofNat 64 j)
    (hcvb0 : CnfVarsLt h0.d.mv.toNat (shiftDownCnf accCnf))
    (hent0 : (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs0.frame_dec) (shiftDownCnf accCnf)).Entails (cnfOfClauses F_cur))
    (hsp2 : ParseSparseInvW (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs'.frame_dec) (shiftDownCnf accCnf)) F_cur h' { vs' with mark := mrk' })
    (hfilt : IngestFiltState h' vs'.tmp_lits cnt'.toNat kept i
      { vs' with mark := mrk', tmp_lits := tmp' })
    (hval1 : vs'.values[(vs'.tmp_lits[i]?.getD 0#32).toNat]?.getD 0#8 = 1#8)
    (hi_lt : i < cnt'.toNat)
    (hm3 : (bytes cnf_ptr cnfBytes ⋆
      ParseClauseMem hp h' { vs' with mark := mrk', tmp_lits := tmp' } ⋆ F hp h0 ⋆ R) m3)
    (hPost : ParseClauseSomePost F strict hp cnf_ptr cnfBytes i0 accCnf h0 vs0 R Q cl rest) :
    Q (1#64, ()) m3 := by
  have hcs := hhar.hcs
  have hcomm := ingest_clause_common hcs hcvb0 hent0
  rw [← hhar.hcl_eq] at hcomm
  let vs3 := { vs' with mark := mrk', tmp_lits := tmp' }
  have hsp3 := parseSparseInvW_with_tmp hsp2 tmp'
  have hent_eq : CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs'.frame_dec) (shiftDownCnf accCnf) =
      CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs0.frame_dec)
      (shiftDownCnf accCnf) := hcs.hrel_eq
  have hkeep := ingest_exit_keep_Fcur (cl := cl) hsp3 (hent_eq ▸ hent0)
  rw [hF hp h0 h' hcs.pres.cfg hcs.pres.min_clr_len] at hm3
  refine hPost 1#64 h' vs3 j m3 hhar.hlits_ge1 hhar.hi0_lt hhar.hj_le hhar.hdrop
    (parseClauseBodyHdrPres_of_pres hcs.pres) (fun _ => parseClauseTailPres_of_pres hcs.pres)
    hcs.bounds hfilt.lens hcs.hcv hdcur1 hcs.htm hcomm.2.1 hcomm.2.2.1
    (Or.inl rfl) (fun _ => ⟨F_cur, hkeep⟩) (fun h => absurd h (by decide)) ?_ ?_ hm3
  · intro vext l hvlen hl_lt hvr huz hcl hv0
    rw [hhar.hcl_eq] at hcl
    have hacc := ingest_singleton_acc hcl
    subst hacc
    have hs := ingest_singleton_tmp0 hcs
    have hi0 : i = 0 := by omega
    subst hi0
    have hv0' := ingest_val_zero_of_vext hcs hl_lt hvlen hvr huz hv0
    rw [hv0'] at hval1; contradiction
  · intro vext l hvlen hl_lt hvr hcl hv255
    rw [hhar.hcl_eq] at hcl
    have hacc := ingest_singleton_acc hcl
    subst hacc
    have hs := ingest_singleton_tmp0 hcs
    have hi0 : i = 0 := by omega
    subst hi0
    have hv255' := ingest_val_false_of_vext_no_uz hcs hl_lt hvlen hvr hv255
    rw [hv255'] at hval1; contradiction

private theorem parse_clause_empty_exit
    {F : ParseExtraFrame} (_hF : ParseExtraFrameOk F)
    {Q : Post [i64]} {hp cnf_ptr : BitVec 64}
    {cnfBytes : List UInt8} {i0 j : Nat} {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h' h'' : FullHdr} {vs0 vs' vs3 vs4 : ArrVals} {cnt' : BitVec 32}
    {acc' : List Nat} {cl : CNF.Clause Nat} {rest : List UInt8} {m4 : Mem 64}
    {R : Mem 64 → Prop} {strict : Bool}
    (hhar : IngestAfterReadInv accCnf F_cur h0 vs0 cnfBytes i0 j cl rest acc' cnt' false h' vs')
    (hdcur1 : h'.d.cur = cnf_ptr + BitVec.ofNat 64 j)
    (hcvb0 : CnfVarsLt h0.d.mv.toNat (shiftDownCnf accCnf))
    (hent0 : (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs0.frame_dec) (shiftDownCnf accCnf)).Entails (cnfOfClauses F_cur))
    (hfilt : IngestFiltState h' vs'.tmp_lits cnt'.toNat 0 cnt'.toNat vs3)
    (hsp3 : ParseSparseInvW (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs'.frame_dec) (shiftDownCnf accCnf)) F_cur h' vs3)
    (hbh3 : ParseClauseBodyHdrPres h' h'')
    (hth3 : strict = true → ParseClauseTailPres h' h'') (hb4 : ParseHdrBounds h'')
    (hlens4 : ArrLensOk h'' parseClauseArrs vs4)
    (hd_eq : h''.d = h'.d) (helen_eq : h''.extend_len = h'.extend_len)
    (hcv_eq : h''.cur_vars = h'.cur_vars)
    (hfd4 : vs4.frame_dec = vs3.frame_dec) (hfd3 : vs3.frame_dec = vs'.frame_dec)
    (hvals3 : vs3.values = vs'.values)
    (hm4 : (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h'' vs4 ⋆ F hp h'' ⋆ R) m4)
    (hPost : ParseClauseSomePost F strict hp cnf_ptr cnfBytes i0 accCnf h0 vs0 R Q cl rest) :
    Q (2#64, ()) m4 := by
  have hcs := hhar.hcs
  have hcomm := ingest_clause_common hcs hcvb0 hent0
  rw [← hhar.hcl_eq] at hcomm
  have hbh04 := parseClauseBodyHdrPres_trans (parseClauseBodyHdrPres_of_pres hcs.pres) hbh3
  have hth04 : strict = true → ParseClauseTailPres h0 h'' := fun hs =>
    parseClauseTailPres_trans (parseClauseTailPres_of_pres hcs.pres) (hth3 hs)
  have hcv4 : h''.cur_vars.toNat =
      if h0.d.mv.toNat < h0.extend_cap.toNat then h''.extend_len.toNat else h0.d.mv.toNat := by
    rw [hcv_eq, helen_eq]; exact hcs.hcv
  have hdcur4 : h''.d.cur = cnf_ptr + BitVec.ofNat 64 j := by
    rw [hd_eq]; exact hdcur1
  have htm4 : TumbleInv (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      h''.extend_len.toNat vs4.frame_dec := by
    rw [helen_eq, hfd4, hfd3]; exact hcs.htm
  have hcov4 : TumbleCovers (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs4.frame_dec (shiftDownCnf (accCnf.add cl)) := by
    rw [hfd4, hfd3]; exact hcomm.2.1
  have hent_filt := ingest_filt_done_entails hcs hfilt hsp3.witness hcvb0 hent0
  rw [← hhar.hcl_eq] at hent_filt
  have hunsat_rel : (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs'.frame_dec) (shiftDownCnf (accCnf.add cl))).Unsat := by
    refine ing_unsat_of_entails_nil ?_
    simpa [List.take_zero] using hent_filt
  have hunsat := cnf_unsat_of_relabel_tumble hcs.htm hcomm.2.1 hcomm.2.2.1 hunsat_rel
  refine hPost 2#64 h'' vs4 j m4 hhar.hlits_ge1 hhar.hi0_lt hhar.hj_le hhar.hdrop
    hbh04 hth04 hb4 hlens4 hcv4 hdcur4 htm4 hcov4 hcomm.2.2.1
    (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide)) (fun _ => hunsat) ?_ ?_ hm4
  · intro vext l hvlen hl_lt hvr huz hcl hv0
    rw [hhar.hcl_eq] at hcl
    have hacc := ingest_singleton_acc hcl
    subst hacc
    exact absurd (ingest_empty_unit0_absurd hcs hfilt hl_lt hvlen hvr huz hvals3 hv0) False.elim
  · intro _ _ _ _ _ _ _; rfl

private theorem parse_clause_unit_exit
    {F : ParseExtraFrame} (_hF : ParseExtraFrameOk F)
    {Γ : Env} {Q : Post [i64]} {X : XPost} {hp tmpPtr cnf_ptr : BitVec 64}
    {cnfBytes : List UInt8} {i0 j : Nat} {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h' h'' : FullHdr} {vs0 vs' vs3 vs4 : ArrVals} {cnt' : BitVec 32}
    {acc' : List Nat} {cl : CNF.Clause Nat} {rest : List UInt8} {m4 : Mem 64}
    {R : Mem 64 → Prop}
    (hAssign : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (htptr : tmpPtr = h''.tmp_lits)
    (hhar : IngestAfterReadInv accCnf F_cur h0 vs0 cnfBytes i0 j cl rest acc' cnt' false h' vs')
    (hdcur1 : h'.d.cur = cnf_ptr + BitVec.ofNat 64 j)
    (hcvb0 : CnfVarsLt h0.d.mv.toNat (shiftDownCnf accCnf))
    (hent0 : (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs0.frame_dec) (shiftDownCnf accCnf)).Entails (cnfOfClauses F_cur))
    (hfilt : IngestFiltState h' vs'.tmp_lits cnt'.toNat 1 cnt'.toNat vs3)
    (hb4 : ParseHdrBounds h'') (hlens4 : ArrLensOk h'' parseClauseArrs vs4)
    {strict : Bool}
    (hbh3 : ParseClauseBodyHdrPres h' h'')
    (hth3 : strict = true → ParseClauseTailPres h' h'')
    (hsp3 : ParseSparseInvW (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs'.frame_dec) (shiftDownCnf accCnf)) F_cur h' vs3)
    (hsp4 : ParseSparseInvW (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs'.frame_dec) (shiftDownCnf accCnf)) F_cur h'' vs4)
    (htmp4 : vs4.tmp_lits = vs3.tmp_lits) (hvals4 : vs4.values = vs3.values)
    (hvals3 : vs3.values = vs'.values)
    (hfd4 : vs4.frame_dec = vs3.frame_dec) (hfd3 : vs3.frame_dec = vs'.frame_dec)
    (hcv_eq : h''.cur_vars = h'.cur_vars) (hd_eq : h''.d = h'.d)
    (helen_eq : h''.extend_len = h'.extend_len) (hte_eq : h''.trail_end = h'.trail_end)
    (hm4 : (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h'' vs4 ⋆ F hp h'' ⋆ R) m4)
    (hPost : ParseClauseSomePost F strict hp cnf_ptr cnfBytes i0 accCnf h0 vs0 R Q cl rest) :
    wp Γ Q X
      (Expr.load i32 (Arg.var (tmpPtr + BitVec.ofNat 64 0 * 4#64, ()).fst) fun ld =>
       Expr.call (as := [i64, i32, i32, i32]) (bs := []) "kissat_assign_at_level"
         (Arg.var hp, Arg.var ld, Arg.imm 4294967295, Arg.imm 0, ()) fun _ =>
       Expr.ret (Arg.imm (t := i64) 1, ())) m4 := by
  subst htptr
  have hcs := hhar.hcs
  have hcomm := ingest_clause_common hcs hcvb0 hent0
  rw [← hhar.hcl_eq] at hcomm
  have htmp_len : vs4.tmp_lits.length = h''.max_vars.toNat := hlens4 .tmp_lits (by decide)
  have hlit0_lt_cv : (vs4.tmp_lits[0]?.getD 0#32).toNat < 2 * h''.cur_vars.toNat := by
    rw [htmp4, hcv_eq]
    exact hfilt.hkept_lt 0 (by omega)
  have hmax_pos : 0 < vs4.tmp_lits.length := by
    rw [htmp_len]; have := hb4.dense.cur_vars_le; omega
  have hm_tmp := parseClauseMem_carve_sub [.tmp_lits]
    (by decide) (by decide) hp h'' vs4 (bytes cnf_ptr cnfBytes ⋆ F hp h'' ⋆ R) m4
    (sep_cast hm4 (by ac_rfl))
  rw [Spec.ArrSet.cons, Spec.ArrSet.nil, Spec.arrAtom_eq_array, Std.ExtHashMap.sep_emp] at hm_tmp
  dsimp only [Spec.ArrayFieldTag.ptr, Spec.ArrVals.get] at hm_tmp
  have hm_tmp' : (array (t := i32) h''.tmp_lits vs4.tmp_lits ⋆
      (Eq (h''.At hp) ⋆ ArrSet h'' (List.filter
        (fun x => decide ¬x ∈ [ArrayFieldTag.tmp_lits]) parseClauseArrs) vs4 ⋆
        (bytes cnf_ptr cnfBytes ⋆ F hp h'' ⋆ R))) m4 := sep_cast hm_tmp (by ac_rfl)
  have hload0 := loadVal_array (t := i32) (i := 0) (by decide) hmax_pos hm_tmp'
  have hzero : h''.tmp_lits + BitVec.ofNat 64 0 * 4#64 =
      h''.tmp_lits + BitVec.ofNat 64 (i32.bytes * 0) := by
    have h0a : BitVec.ofNat 64 0 * 4#64 = 0#64 := by decide
    have h0b : BitVec.ofNat 64 (i32.bytes * 0) = 0#64 := by decide
    rw [h0a, h0b]
  rw [← hzero] at hload0
  refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ m4 vs4.tmp_lits[0] hload0 ?_
  let lit0 := vs4.tmp_lits[0]
  have hlit0_get : lit0 = vs4.tmp_lits[0]?.getD 0#32 := by
    dsimp only [lit0]
    have hget := List.getElem?_eq_getElem hmax_pos
    rw [← Option.getD_some (a := vs4.tmp_lits[0]) (b := 0#32), ← hget]
  have hlit0_lt : lit0.toNat < 2 * h''.cur_vars.toNat := by
    rw [hlit0_get]; exact hlit0_lt_cv
  have hval0 : vs4.values[lit0.toNat]?.getD 0#8 = 0#8 := by
    rw [hlit0_get, hvals4, htmp4]
    exact hfilt.hkept_zero 0 (by omega)
  have hte_lt_cv : h''.trail_end.toNat < h''.cur_vars.toNat :=
    trail_end_lt_of_unassigned hsp4.witness hlit0_lt hval0
  have hte_lt_max : h''.trail_end.toNat < h''.max_vars.toNat :=
    Nat.lt_of_lt_of_le hte_lt_cv hb4.dense.cur_vars_le
  have hm_call : (ParseClauseMem hp h'' vs4 ⋆ F hp h'' ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m4 :=
    sep_cast hm4 (by ac_rfl)
  have hnot_guard : ¬ (h''.cur_vars.toNat ≤ lit0.toNat / 2 ∨
      h''.max_vars.toNat ≤ h''.trail_end.toNat ∨
      vs4.values[lit0.toNat]?.getD 0#8 ≠ 0#8) :=
    fun h => h.elim (fun h1 => by omega)
      (fun h2 => h2.elim (fun h3 => by omega) (fun h4 => h4 hval0))
  have hent_eq : CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs'.frame_dec) (shiftDownCnf accCnf) =
      CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs0.frame_dec)
      (shiftDownCnf accCnf) := hcs.hrel_eq
  have hadd := ingest_add_cl_pre (cl := cl) (vs := vs4) (kept := 1) hb4 hlens4 hsp4
    (hent_eq ▸ hent0)
    (fun l hl => by
      have htake := ingest_take_one_eq (xs := vs4.tmp_lits) hmax_pos
      rw [htake, List.mem_singleton] at hl
      subst hl; exact hlit0_lt_cv)
    (by
      have htake := ingest_take_one_eq (xs := vs4.tmp_lits) hmax_pos
      rw [htake]
      have hent_filt := ingest_filt_done_entails hcs hfilt hsp3.witness hcvb0 hent0
      rw [← hhar.hcl_eq, ← htmp4, htake] at hent_filt
      exact hent_filt)
  refine wp_call_of_spec _ _ (hAssign _ m4 _ _ ?_)
  dsimp only [LeanQbe.T.vals, LeanQbe.T.Arg.val, assignAtLevelSpecWith]
  refine ⟨h'', vs4, bytes cnf_ptr cnfBytes ⋆ R, hb4, hlens4, hm_call, ?_⟩
  change ¬ (h''.cur_vars.toNat ≤ vs4.tmp_lits[0].toNat / 2 ∨
    h''.max_vars.toNat ≤ h''.trail_end.toNat ∨
    vs4.values[vs4.tmp_lits[0].toNat]?.getD 0#8 ≠ 0#8) at hnot_guard
  simp only [hnot_guard, ↓reduceIte]
  intro flags' unass' phases' m5 hfl_len hph_len hm5
  rw [wp_ret]
  let h5 := ((h''.set_trail_end (h''.trail_end + 1#64)).set_unassigned unass').set_unflushed
    (h''.unflushed + 1#64)
  let vs5 : ArrVals :=
    { vs4 with
      values := (vs4.values.set lit0.toNat 1#8).set (lit0.toNat ^^^ 1) 255#8,
      flags := flags',
      level := vs4.level.set (lit0.toNat / 2) 0#32,
      reason := vs4.reason.set (lit0.toNat / 2) 4294967295#32,
      trail := vs4.trail.set h''.trail_end.toNat lit0,
      trail_pos := vs4.trail_pos.set (lit0.toNat / 2) (BitVec.ofNat 32 h''.trail_end.toNat),
      phases := phases' }
  have htake1 : List.map BitVec.toNat (List.take 1 vs4.tmp_lits) = [lit0.toNat] := by
    rw [ingest_take_one_eq hmax_pos, hlit0_get]
  rw [htake1] at hadd
  have hpres_45 : ParseClauseHdrPres h'' h5 :=
    parseClauseHdrPres_of_eqs rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hbh05 := parseClauseBodyHdrPres_trans
    (parseClauseBodyHdrPres_trans (parseClauseBodyHdrPres_of_pres hcs.pres) hbh3)
    (parseClauseBodyHdrPres_of_pres hpres_45)
  have hth05 : strict = true → ParseClauseTailPres h0 h5 := fun hs =>
    parseClauseTailPres_trans
      (parseClauseTailPres_trans (parseClauseTailPres_of_pres hcs.pres) (hth3 hs))
      (parseClauseTailPres_of_pres hpres_45)
  have hcv5 : h5.cur_vars.toNat =
      if h0.d.mv.toNat < h0.extend_cap.toNat then h5.extend_len.toNat else h0.d.mv.toNat := by
    have h1 : h5.cur_vars = h''.cur_vars := rfl
    have h2 : h5.extend_len = h''.extend_len := rfl
    rw [h1, h2, hcv_eq, helen_eq]; exact hcs.hcv
  have hdcur5 : h5.d.cur = cnf_ptr + BitVec.ofNat 64 j := by
    have : h5.d = h''.d := rfl; rw [this, hd_eq]; exact hdcur1
  have hfd5 : vs5.frame_dec = vs'.frame_dec := by
    have : vs5.frame_dec = vs4.frame_dec := rfl; rw [this, hfd4, hfd3]
  have htm5 : TumbleInv (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      h5.extend_len.toNat vs5.frame_dec := by
    have : h5.extend_len = h''.extend_len := rfl
    rw [this, helen_eq, hfd5]; exact hcs.htm
  have hcov5 : TumbleCovers (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs5.frame_dec (shiftDownCnf (accCnf.add cl)) := by
    rw [hfd5]; exact hcomm.2.1
  have hass_sp := parseSparseInvW_assign_level0 hadd.1 hadd.2.1
    { witness := hadd.2.2.1
      dense_zero := hsp4.dense_zero
      cur_level_zero := hsp4.cur_level_zero
      arena_nodup := hsp4.arena_nodup
      marks_clear := hsp4.marks_clear
      last_learned := hsp4.last_learned
      extend_len_le := hsp4.extend_len_le }
    hlit0_lt hval0 hadd.2.2.2.2 hfl_len hph_len unass' (h''.unflushed + 1#64)
  have hm5' : (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h5 vs5 ⋆ F hp h5 ⋆ R) m5 :=
    sep_cast hm5 (by ac_rfl)
  refine hPost 1#64 h5 vs5 j m5 hhar.hlits_ge1 hhar.hi0_lt hhar.hj_le hhar.hdrop
    hbh05 hth05 hass_sp.1 hass_sp.2.1 hcv5 hdcur5 htm5 hcov5 hcomm.2.2.1
    (Or.inl rfl) (fun _ => ⟨[lit0.toNat] :: F_cur, ?_⟩)
    (fun h => absurd h (by decide)) ?_ ?_ hm5'
  · rw [hfd5]
    exact ⟨hass_sp.2.2, hadd.2.2.2.1⟩
  · intro vext l hvlen hl_lt hvr huz hcl hv0
    rw [hhar.hcl_eq] at hcl
    have hacc := ingest_singleton_acc hcl
    subst hacc
    have hs := ingest_singleton_tmp0 hcs
    have hm1 : vs4.tmp_lits[0]?.getD 0#32 = vs'.tmp_lits[0]?.getD 0#32 := by
      rw [htmp4]
      have hk := hfilt.hkept_from 0 (by omega)
      rcases hk with ⟨k, hk, heq⟩
      have : k = 0 := by omega
      subst this; exact heq
    have hvl0 : vs'.values.length = 2 * h0.max_vars.toNat := by
      have hlen_v : vs'.values.length = 2 * h'.max_vars.toNat := hcs.lens .values (by decide)
      have hmx : h'.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcs.pres.cfg
      rw [hlen_v, hmx]
    have hrel_post := ingest_unit_rel_post hcs hl_lt
      (fun htum => hcs.hacc_map htum l List.mem_cons_self)
      (by rw [← hs.2.2]) hvlen hvl0 hvr huz
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [hfd5]
      simpa [vs5, lit0, hlit0_get, hm1, hvals4, hvals3] using hrel_post.1
    · have : h5.extend_len = h'.extend_len := by
        have : h5.extend_len = h''.extend_len := rfl
        rw [this, helen_eq]
      rw [this]
      simpa [vs5, lit0, hlit0_get, hm1, hvals4, hvals3] using hrel_post.2
    · have hte5 : h5.trail_end = h''.trail_end + 1#64 := rfl
      rw [hte5, hte_eq, hcs.hte]
      have hmax32 := hb4.dense.max_vars_lt
      have hte0_lt : h0.trail_end.toNat < h''.cur_vars.toNat := by
        rw [← hcs.hte, ← hte_eq]; exact hte_lt_cv
      have hcv_le : h''.cur_vars.toNat ≤ h''.max_vars.toNat := hb4.dense.cur_vars_le
      have hte_lt64 : h0.trail_end.toNat + 1 < 2 ^ 64 := by
        have := Ref.dimacsBound; omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
      exact Nat.mod_eq_of_lt hte_lt64
  · intro vext l hvlen hl_lt hvr hcl hv255
    rw [hhar.hcl_eq] at hcl
    have hacc := ingest_singleton_acc hcl
    subst hacc
    exact absurd (ingest_unit_false_absurd_no_uz hcs hfilt hl_lt hvlen hvr hvals3
      (by omega) hv255) False.elim

private theorem parse_clause_ge2_exit
    {F : ParseExtraFrame} (_hF : ParseExtraFrameOk F)
    {Γ : Env} {Q : Post [i64]} {X : XPost} {hp cnf_ptr : BitVec 64}
    {cnfBytes : List UInt8} {i0 j kept : Nat} {kept_bv : BitVec 32}
    {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h' h'' : FullHdr} {vs0 vs' vs3 vs4 : ArrVals} {cnt' : BitVec 32}
    {acc' : List Nat} {cl : CNF.Clause Nat} {rest : List UInt8} {m4 : Mem 64}
    {R : Mem 64 → Prop}
    (hNew : Γ.Has "kissat_new_clause" (newClauseSpecWith F))
    (hkept_bv : kept_bv.toNat = kept) (hge2 : 2 ≤ kept) (hle_cnt : kept ≤ cnt'.toNat)
    (hhar : IngestAfterReadInv accCnf F_cur h0 vs0 cnfBytes i0 j cl rest acc' cnt' false h' vs')
    (hdcur1 : h'.d.cur = cnf_ptr + BitVec.ofNat 64 j)
    (hcvb0 : CnfVarsLt h0.d.mv.toNat (shiftDownCnf accCnf))
    (hent0 : (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs0.frame_dec) (shiftDownCnf accCnf)).Entails (cnfOfClauses F_cur))
    (hfilt : IngestFiltState h' vs'.tmp_lits cnt'.toNat kept cnt'.toNat vs3)
    (hb4 : ParseHdrBounds h'') (hlens4 : ArrLensOk h'' parseClauseArrs vs4)
    {strict : Bool}
    (hbh3 : ParseClauseBodyHdrPres h' h'')
    (hth3 : strict = true → ParseClauseTailPres h' h'')
    (hsp3 : ParseSparseInvW (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs'.frame_dec) (shiftDownCnf accCnf)) F_cur h' vs3)
    (hsp4 : ParseSparseInvW (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs'.frame_dec) (shiftDownCnf accCnf)) F_cur h'' vs4)
    (htmp4 : vs4.tmp_lits = vs3.tmp_lits)
    (hfd4 : vs4.frame_dec = vs3.frame_dec) (hfd3 : vs3.frame_dec = vs'.frame_dec)
    (hcv_eq : h''.cur_vars = h'.cur_vars) (hd_eq : h''.d = h'.d)
    (helen_eq : h''.extend_len = h'.extend_len)
    (hm4 : (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h'' vs4 ⋆ F hp h'' ⋆ R) m4)
    (hPost : ParseClauseSomePost F strict hp cnf_ptr cnfBytes i0 accCnf h0 vs0 R Q cl rest) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32, Ty.bool]) (bs := [i64]) "kissat_new_clause"
         (Arg.var hp, Arg.var kept_bv, Arg.imm 0, Arg.imm false, ()) fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var p.fst, Arg.imm 4294967295, ()) } fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.ret (Arg.imm (t := i64) 3, ()))
         (Expr.ret (Arg.imm (t := i64) 1, ()))) m4 := by
  have hcs := hhar.hcs
  have hcomm := ingest_clause_common hcs hcvb0 hent0
  rw [← hhar.hcl_eq] at hcomm
  have hent_eq : CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs'.frame_dec) (shiftDownCnf accCnf) =
      CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs0.frame_dec)
      (shiftDownCnf accCnf) := hcs.hrel_eq
  have hkept_lits_lt : ∀ l, l ∈ List.map BitVec.toNat (List.take kept vs4.tmp_lits) →
      l < 2 * h''.cur_vars.toNat := by
    intro l hl
    rw [List.mem_map] at hl
    rcases hl with ⟨x, hx, rfl⟩
    rw [List.mem_take_iff_getElem] at hx
    rcases hx with ⟨k, hk, hget⟩
    have hk_lt : k < kept := by omega
    have hlt := hfilt.hkept_lt k hk_lt
    rw [← htmp4, List.getElem?_eq_getElem (by
      have hlen := hlens4 .tmp_lits (by decide)
      have hcv_le := hb4.dense.cur_vars_le
      have := hfilt.hcnt_le
      omega), Option.getD_some] at hlt
    rw [← hget, hcv_eq]
    exact hlt
  have hadd := ingest_add_cl_pre (cl := cl) (vs := vs4) (kept := kept) hb4 hlens4 hsp4
    (hent_eq ▸ hent0) hkept_lits_lt
    (by
      have hent_filt := ingest_filt_done_entails hcs hfilt hsp3.witness hcvb0 hent0
      rw [← hhar.hcl_eq] at hent_filt
      simpa [htmp4, hfd4, hfd3] using hent_filt)
  let c := List.map BitVec.toNat (List.take kept vs4.tmp_lits)
  let F0' := CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
    vs'.frame_dec) (shiftDownCnf (accCnf.add cl))
  have hle_max : kept ≤ h''.max_vars.toNat := by
    have hcnt := hfilt.hcnt_le
    have hcv_le := hb4.dense.cur_vars_le
    rw [← hcv_eq] at hcnt
    omega
  have hm_call : (ParseClauseMem hp h'' vs4 ⋆ F hp h'' ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m4 :=
    sep_cast hm4 (by ac_rfl)
  refine wp_call_of_spec _ _ (hNew _ m4 _ _ ?_)
  dsimp only [LeanQbe.T.vals, LeanQbe.T.Arg.val, newClauseSpecWith]
  rw [hkept_bv]
  refine ⟨F0', c :: F_cur, h'', vs4, bytes cnf_ptr cnfBytes ⋆ R,
    hb4, hlens4, hadd.2.2.1, hsp4.cur_level_zero, hsp4.dense_zero, hle_max, ?_, hm_call, ?_⟩
  · intro _
    refine ⟨hkept_lits_lt, ?_, hadd.2.2.2.2⟩
    rw [htmp4]; exact hfilt.hkept_nd
  simp only [show ¬ (kept < 2) by omega, ↓reduceIte]
  have hunit_absurd : ∀ vext l, 2 * h0.d.mv.toNat ≤ vext.length → l < 2 * h0.d.mv.toNat →
      TumbleValsRel (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
        vs0.frame_dec vext vs0.values →
      cl = CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l] → False := by
    intro vext l _ _ _ hcl
    rw [hhar.hcl_eq] at hcl
    have hacc := ingest_singleton_acc hcl
    subst hacc
    have hs := ingest_singleton_tmp0 hcs
    omega
  by_cases h2 : kept = 2
  · simp only [h2, ↓reduceIte]
    intro r_nc flags' wvec' wstk' wlen' wusable' nb' wsort' m5 hrc hb5 hlens5 hw5 hm5
    let h5 := ((h''.set_wlen wlen').set_wusable wusable').set_num_binary nb'
    let vs5 : ArrVals :=
      { vs4 with flags := flags', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
    have hpres_45 : ParseClauseHdrPres h'' h5 :=
      parseClauseHdrPres_of_eqs rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hbh05 := parseClauseBodyHdrPres_trans
      (parseClauseBodyHdrPres_trans (parseClauseBodyHdrPres_of_pres hcs.pres) hbh3)
      (parseClauseBodyHdrPres_of_pres hpres_45)
    have hth05 : strict = true → ParseClauseTailPres h0 h5 := fun hs =>
      parseClauseTailPres_trans
        (parseClauseTailPres_trans (parseClauseTailPres_of_pres hcs.pres) (hth3 hs))
        (parseClauseTailPres_of_pres hpres_45)
    have hcv5 : h5.cur_vars.toNat =
        if h0.d.mv.toNat < h0.extend_cap.toNat then h5.extend_len.toNat else h0.d.mv.toNat := by
      have h1 : h5.cur_vars = h''.cur_vars := rfl
      have h3 : h5.extend_len = h''.extend_len := rfl
      rw [h1, h3, hcv_eq, helen_eq]; exact hcs.hcv
    have hdcur5 : h5.d.cur = cnf_ptr + BitVec.ofNat 64 j := by
      have : h5.d = h''.d := rfl; rw [this, hd_eq]; exact hdcur1
    have hfd5 : vs5.frame_dec = vs'.frame_dec := by
      have : vs5.frame_dec = vs4.frame_dec := rfl; rw [this, hfd4, hfd3]
    have htm5 : TumbleInv (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
        h5.extend_len.toNat vs5.frame_dec := by
      have : h5.extend_len = h''.extend_len := rfl
      rw [this, helen_eq, hfd5]; exact hcs.htm
    have hcov5 : TumbleCovers (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
        vs5.frame_dec (shiftDownCnf (accCnf.add cl)) := by
      rw [hfd5]; exact hcomm.2.1
    have hm5' : (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h5 vs5 ⋆ F hp h5 ⋆ R) m5 :=
      sep_cast hm5 (by ac_rfl)
    sym =>
      fsteps
      · ftactic =>
        refine hPost 3#64 h5 vs5 j m5 hhar.hlits_ge1 hhar.hi0_lt hhar.hj_le hhar.hdrop
          hbh05 hth05 hb5 hlens5 hcv5 hdcur5 htm5 hcov5 hcomm.2.2.1
          (Or.inr (Or.inr rfl)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          (fun vext l hvlen hl_lt hvr _ hcl _ =>
            absurd (hunit_absurd vext l hvlen hl_lt hvr hcl) False.elim)
          (fun vext l hvlen hl_lt hvr hcl _ =>
            absurd (hunit_absurd vext l hvlen hl_lt hvr hcl) False.elim)
          hm5'
      · ftactic =>
        have hsp5 := ingest_exit_ge2 (h := h'') (h' := h5) (vs := vs4) (vs' := vs5) hw5
          (hpres_45.cur_level.trans hsp4.cur_level_zero) rfl rfl
          hsp4.marks_clear hpres_45.cfg hsp4.arena_nodup (fun _ h => h)
          hsp4.last_learned rfl hb5.extend_len_le hsp4.dense_zero
        refine hPost 1#64 h5 vs5 j m5 hhar.hlits_ge1 hhar.hi0_lt hhar.hj_le hhar.hdrop
          hbh05 hth05 hb5 hlens5 hcv5 hdcur5 htm5 hcov5 hcomm.2.2.1
          (Or.inl rfl)
          (fun _ => ⟨c :: F_cur, by rw [hfd5]; exact hsp5, by rw [hfd5]; exact hadd.2.2.2.1⟩)
          (fun h => absurd h (by decide))
          (fun vext l hvlen hl_lt hvr _ hcl _ =>
            absurd (hunit_absurd vext l hvlen hl_lt hvr hcl) False.elim)
          (fun vext l hvlen hl_lt hvr hcl _ =>
            absurd (hunit_absurd vext l hvlen hl_lt hvr hcl) False.elim)
          hm5'
  · simp only [h2, ↓reduceIte]
    intro r_nc arena' alen' wvec' wstk' wlen' wusable' fred' ni' nr' wsort' m5
      hrc hb5 hlens5 hw5 haref hanodup _ hm5
    let h5 := (((((h''.set_arena_len alen').set_wlen wlen').set_wusable
      wusable').set_first_reducible fred').set_num_irred ni').set_num_redundant nr'
    let vs5 : ArrVals :=
      { vs4 with arena := arena', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
    have hpres_45 : ParseClauseHdrPres h'' h5 :=
      parseClauseHdrPres_of_eqs rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hbh05 := parseClauseBodyHdrPres_trans
      (parseClauseBodyHdrPres_trans (parseClauseBodyHdrPres_of_pres hcs.pres) hbh3)
      (parseClauseBodyHdrPres_of_pres hpres_45)
    have hth05 : strict = true → ParseClauseTailPres h0 h5 := fun hs =>
      parseClauseTailPres_trans
        (parseClauseTailPres_trans (parseClauseTailPres_of_pres hcs.pres) (hth3 hs))
        (parseClauseTailPres_of_pres hpres_45)
    have hcv5 : h5.cur_vars.toNat =
        if h0.d.mv.toNat < h0.extend_cap.toNat then h5.extend_len.toNat else h0.d.mv.toNat := by
      have h1 : h5.cur_vars = h''.cur_vars := rfl
      have h3 : h5.extend_len = h''.extend_len := rfl
      rw [h1, h3, hcv_eq, helen_eq]; exact hcs.hcv
    have hdcur5 : h5.d.cur = cnf_ptr + BitVec.ofNat 64 j := by
      have : h5.d = h''.d := rfl; rw [this, hd_eq]; exact hdcur1
    have hfd5 : vs5.frame_dec = vs'.frame_dec := by
      have : vs5.frame_dec = vs4.frame_dec := rfl; rw [this, hfd4, hfd3]
    have htm5 : TumbleInv (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
        h5.extend_len.toNat vs5.frame_dec := by
      have : h5.extend_len = h''.extend_len := rfl
      rw [this, helen_eq, hfd5]; exact hcs.htm
    have hcov5 : TumbleCovers (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
        vs5.frame_dec (shiftDownCnf (accCnf.add cl)) := by
      rw [hfd5]; exact hcomm.2.1
    have hm5' : (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h5 vs5 ⋆ F hp h5 ⋆ R) m5 :=
      sep_cast hm5 (by ac_rfl)
    sym =>
      fsteps
      · ftactic =>
        refine hPost 3#64 h5 vs5 j m5 hhar.hlits_ge1 hhar.hi0_lt hhar.hj_le hhar.hdrop
          hbh05 hth05 hb5 hlens5 hcv5 hdcur5 htm5 hcov5 hcomm.2.2.1
          (Or.inr (Or.inr rfl)) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
          (fun vext l hvlen hl_lt hvr _ hcl _ =>
            absurd (hunit_absurd vext l hvlen hl_lt hvr hcl) False.elim)
          (fun vext l hvlen hl_lt hvr hcl _ =>
            absurd (hunit_absurd vext l hvlen hl_lt hvr hcl) False.elim)
          hm5'
      · ftactic =>
        have hsp5 := ingest_exit_ge2 (h := h'') (h' := h5) (vs := vs4) (vs' := vs5) hw5
          (hpres_45.cur_level.trans hsp4.cur_level_zero) rfl rfl
          hsp4.marks_clear hpres_45.cfg (hanodup hsp4.arena_nodup) haref
          hsp4.last_learned rfl hb5.extend_len_le hsp4.dense_zero
        refine hPost 1#64 h5 vs5 j m5 hhar.hlits_ge1 hhar.hi0_lt hhar.hj_le hhar.hdrop
          hbh05 hth05 hb5 hlens5 hcv5 hdcur5 htm5 hcov5 hcomm.2.2.1
          (Or.inl rfl)
          (fun _ => ⟨c :: F_cur, by rw [hfd5]; exact hsp5, by rw [hfd5]; exact hadd.2.2.2.1⟩)
          (fun h => absurd h (by decide))
          (fun vext l hvlen hl_lt hvr _ hcl _ =>
            absurd (hunit_absurd vext l hvlen hl_lt hvr hcl) False.elim)
          (fun vext l hvlen hl_lt hvr hcl _ =>
            absurd (hunit_absurd vext l hvlen hl_lt hvr hcl) False.elim)
          hm5'

private theorem parse_clause_after_filt
    {F : ParseExtraFrame} (hF : ParseExtraFrameOk F) {strict : Bool}
    {Γ : Env} {Q : Post [i64]} {X : XPost} {hp tmpPtr cnf_ptr : BitVec 64}
    {cnfBytes : List UInt8} {i0 j kept : Nat} {kept_bv : BitVec 32}
    {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h' : FullHdr} {vs0 vs' vs3 : ArrVals} {cnt' : BitVec 32}
    {acc' : List Nat} {cl : CNF.Clause Nat} {rest : List UInt8} {m3 : Mem 64}
    {R : Mem 64 → Prop}
    (hAct : Γ.Has "kissat_activate_literal" (activateLiteralCallSpecWith F strict))
    (hAssign : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hNew : Γ.Has "kissat_new_clause" (newClauseSpecWith F))
    (htptr : tmpPtr = h'.tmp_lits) (hkept_bv : kept_bv = BitVec.ofNat 32 kept)
    (hle_cnt : kept ≤ cnt'.toNat)
    (hhar : IngestAfterReadInv accCnf F_cur h0 vs0 cnfBytes i0 j cl rest acc' cnt' false h' vs')
    (hdcur1 : h'.d.cur = cnf_ptr + BitVec.ofNat 64 j)
    (hcvb0 : CnfVarsLt h0.d.mv.toNat (shiftDownCnf accCnf))
    (hent0 : (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs0.frame_dec) (shiftDownCnf accCnf)).Entails (cnfOfClauses F_cur))
    (hb1 : ParseHdrBounds h')
    (hfilt : IngestFiltState h' vs'.tmp_lits cnt'.toNat kept cnt'.toNat vs3)
    (hsp3 : ParseSparseInvW (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs'.frame_dec) (shiftDownCnf accCnf)) F_cur h' vs3)
    (hfd3 : vs3.frame_dec = vs'.frame_dec) (hvals3 : vs3.values = vs'.values)
    (hm3 : (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' vs3 ⋆ F hp h0 ⋆ R) m3)
    (hPost : ParseClauseSomePost F strict hp cnf_ptr cnfBytes i0 accCnf h0 vs0 R Q cl rest) :
    wp Γ Q X (afterFiltExpr hp tmpPtr kept_bv) m3 := by
  have hlt32 := parseHdrBounds_max_vars_lt32 hb1
  have hcv_le : h'.cur_vars.toNat ≤ h'.max_vars.toNat := hb1.dense.cur_vars_le
  have hkept_toNat : kept_bv.toNat = kept := by
    rw [hkept_bv, BitVec.toNat_ofNat]
    have := hfilt.hcnt_le
    exact Nat.mod_eq_of_lt (by omega)
  have hkept_le_cv : kept_bv.toNat ≤ h'.cur_vars.toNat := by
    rw [hkept_toNat]; have := hfilt.hcnt_le; omega
  rw [hF hp h0 h' hhar.hcs.pres.cfg hhar.hcs.pres.min_clr_len] at hm3
  refine ingest_loop3_wp (F := F) (strict := strict) (Rest := bytes cnf_ptr cnfBytes ⋆ R)
    htptr hAct hb1 hfilt.lens hsp3 hkept_le_cv (sep_cast hm3 (by ac_rfl)) ?_
  intro h'' vs4 m4 hcfg3 hbh3 hth3 hb4 hlens4 hsp4 htmp4 hvals4 hfd4 htptr4 hcv4 hd4 helen4
    hte4 hm4
  have hm4' : (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h'' vs4 ⋆ F hp h'' ⋆ R) m4 :=
    sep_cast hm4 (by ac_rfl)
  by_cases hk0 : kept = 0
  · have hbv0 : (kept_bv == 0#32) = true :=
      beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [hkept_toNat, hk0]; rfl))
    sym =>
      fsteps
      · ftactic =>
        subst hk0
        exact parse_clause_empty_exit hF hhar hdcur1 hcvb0 hent0 hfilt hsp3 hbh3 hth3 hb4 hlens4
          hd4 helen4 hcv4 hfd4 hfd3 hvals3 hm4' hPost
  · by_cases hk1 : kept = 1
    · have hne0 : (kept_bv == 0#32) = false := Bool.eq_false_iff.mpr fun h => by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp h)
        rw [hkept_toNat] at ht; simp at ht; exact hk0 ht
      have hbv1 : (kept_bv == 1#32) = true :=
        beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [hkept_toNat, hk1]; rfl))
      sym =>
        fsteps
        · ftactic =>
          subst hk1
          exact parse_clause_unit_exit hF hAssign (htptr.trans htptr4.symm) hhar hdcur1 hcvb0 hent0
            hfilt hb4 hlens4 hbh3 hth3 hsp3 hsp4
            htmp4 hvals4 hvals3 hfd4 hfd3 hcv4 hd4 helen4 hte4 hm4' hPost
    · have hne0 : (kept_bv == 0#32) = false := Bool.eq_false_iff.mpr fun h => by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp h)
        rw [hkept_toNat] at ht; simp at ht; exact hk0 ht
      have hne1 : (kept_bv == 1#32) = false := Bool.eq_false_iff.mpr fun h => by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp h)
        rw [hkept_toNat] at ht; simp at ht; exact hk1 ht
      sym =>
        fsteps
        · ftactic =>
          exact parse_clause_ge2_exit hF hNew hkept_toNat (by omega) hle_cnt hhar hdcur1 hcvb0 hent0
            hfilt hb4 hlens4 hbh3 hth3 hsp3 hsp4
            htmp4 hfd4 hfd3 hcv4 hd4 helen4 hm4' hPost

private theorem parse_clause_after_loop0
    {F : ParseExtraFrame} (hF : ParseExtraFrameOk F) {strict : Bool}
    {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp tmpPtr markPtr valsPtr cnf_ptr : BitVec 64}
    {cnfBytes : List UInt8} {i0 : Nat} {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h' : FullHdr} {vs0 vs' : ArrVals} {cnt' : BitVec 32} {taut' err : Bool}
    {m1 : Mem 64} {R : Mem 64 → Prop}
    (hAct : Γ.Has "kissat_activate_literal" (activateLiteralCallSpecWith F strict))
    (hAssign : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hNew : Γ.Has "kissat_new_clause" (newClauseSpecWith F))
    (htptr : tmpPtr = h0.tmp_lits) (hmptr : markPtr = h0.mark) (hvptr : valsPtr = h0.values)
    (hcvb0 : CnfVarsLt h0.d.mv.toNat (shiftDownCnf accCnf))
    (hent0 : (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
      vs0.frame_dec) (shiftDownCnf accCnf)).Entails (cnfOfClauses F_cur))
    (herrBranch : err = true → ParseClauseHdrPres h0 h' ∧ ParseHdrBounds h' ∧
      ArrLensOk h' parseClauseArrs vs' ∧ cnt'.toNat ≤ h'.d.mv.toNat ∧
      (∀ k, k < cnt'.toNat → (vs'.tmp_lits[k]?.getD 0#32).toNat / 2 < h'.d.mv.toNat) ∧
      parseClause h0.d.mv.toNat (List.drop i0 cnfBytes) = none ∧
      (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' vs' ⋆ F hp h0 ⋆ R) m1)
    (hokBranch : err = false → ∃ j cl rest acc',
      IngestAfterReadInv accCnf F_cur h0 vs0 cnfBytes i0 j cl rest acc' cnt' taut' h' vs' ∧
      h'.d.cur = cnf_ptr + BitVec.ofNat 64 j ∧
      (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' vs' ⋆ F hp h0 ⋆ R) m1)
    (hPost : match parseClause h0.d.mv.toNat (List.drop i0 cnfBytes) with
      | none => ∀ h'' vs'' m'', ParseClauseBodyHdrPres h0 h'' →
          (strict = true → ParseClauseTailPres h0 h'') → ParseHdrBounds h'' →
          ArrLensOk h'' parseClauseArrs vs'' →
          (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h'' vs'' ⋆ F hp h'' ⋆ R) m'' →
          Q (0#64, ()) m''
      | some (cl, rest) => ParseClauseSomePost F strict hp cnf_ptr cnfBytes i0 accCnf h0 vs0
          R Q cl rest) :
    wp Γ Q X (afterLoop0Expr hp tmpPtr markPtr valsPtr cnt' taut' err) m1 := by
  have hCommon : ParseClauseHdrPres h0 h' ∧ ParseHdrBounds h' ∧ ArrLensOk h' parseClauseArrs vs' ∧
      cnt'.toNat ≤ h'.d.mv.toNat ∧
      (∀ k, k < cnt'.toNat → (vs'.tmp_lits[k]?.getD 0#32).toNat / 2 < h'.d.mv.toNat) ∧
      (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' vs' ⋆ F hp h0 ⋆ R) m1 := by
    cases err
    · obtain ⟨j, cl, rest, acc', har, _, hm⟩ := hokBranch rfl
      refine ⟨har.hcs.pres, har.hcs.bounds, har.hcs.lens, ?_, ?_, hm⟩
      · rw [har.hcs.hd_mv]; exact har.hcs.hcnt_le
      · intro k hk
        have hlt := (har.hcs.htmp_wf k hk).1
        have hle := ingest_cs_cur_vars_le_mv har.hcs
        rw [har.hcs.hd_mv]
        exact Nat.div_lt_of_lt_mul (by omega)
    · obtain ⟨hpres, hb, hlens, hcnt_le, htmp_div, _, hm⟩ := herrBranch rfl
      exact ⟨hpres, hb, hlens, hcnt_le, htmp_div, hm⟩
  rcases hCommon with ⟨hpres, hb1, hlens1, hcnt_le, htmp_div, hm1⟩
  have hm_carve := parseClauseMem_carve_sub [.tmp_lits, .mark]
    (by decide) (by decide) hp h' vs' (bytes cnf_ptr cnfBytes ⋆ F hp h0 ⋆ R) m1
    (sep_cast hm1 (by ac_rfl))
  rw [Spec.ArrSet.cons, Spec.ArrSet.cons, Spec.ArrSet.nil,
      Spec.arrAtom_eq_array, Spec.arrAtom_eq_array, Std.ExtHashMap.sep_emp] at hm_carve
  dsimp only [Spec.ArrayFieldTag.ptr, Spec.ArrayFieldTag.elemTy] at hm_carve
  have htptr' : tmpPtr = h'.tmp_lits := htptr.trans (congrArg FullHdrCfg.tmp_lits hpres.cfg).symm
  have hmptr' : markPtr = h'.mark := hmptr.trans (congrArg FullHdrCfg.mark hpres.cfg).symm
  have hvptr' : valsPtr = h'.values := hvptr.trans (congrArg FullHdrCfg.values hpres.cfg).symm
  let rest1 := ArrSet h'
    (List.filter (fun x => decide ¬x ∈ [ArrayFieldTag.tmp_lits, ArrayFieldTag.mark])
      parseClauseArrs) vs' ⋆ (bytes cnf_ptr cnfBytes ⋆ F hp h0 ⋆ R)
  have hm_carve' : (Eq (h'.At hp) ⋆ array (t := i32) tmpPtr (vs'.get ArrayFieldTag.tmp_lits) ⋆
      array (t := i8) markPtr (vs'.get ArrayFieldTag.mark) ⋆ rest1) m1 := by
    dsimp only [rest1]
    rw [htptr', hmptr']
    exact sep_cast hm_carve (by ac_rfl)
  refine ingest_loop1_wp (Rest := rest1)
    htptr' hmptr' hcnt_le hb1.mv_le_max
    (parseHdrBounds_max_vars_lt32 hb1) (hlens1 .tmp_lits (by decide))
    (hlens1 .mark (by decide)) htmp_div hm_carve' ?_
  intro m2 mrk' hclr hmrk_len hm2
  let vs2 : ArrVals := { vs' with mark := mrk' }
  have hm2_pcm : (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' vs2 ⋆ F hp h0 ⋆ R) m2 := by
    have hm2_sub : (Eq (h'.At hp) ⋆ ArrSet h' [ArrayFieldTag.tmp_lits, ArrayFieldTag.mark] vs2 ⋆
        rest1) m2 := by
      rw [Spec.ArrSet.cons, Spec.ArrSet.cons, Spec.ArrSet.nil,
          Spec.arrAtom_eq_array, Spec.arrAtom_eq_array, Std.ExtHashMap.sep_emp]
      dsimp only [Spec.ArrayFieldTag.ptr, Spec.ArrayFieldTag.elemTy, Spec.ArrVals.get, vs2]
      dsimp only [Spec.ArrVals.get] at hm2
      rw [← htptr', ← hmptr']
      exact sep_cast hm2 (by ac_rfl)
    have hm2_merge := parseClauseMem_merge_sub [.tmp_lits, .mark]
      (by decide) (by decide) hp (FullHdr.CfgEq.refl h') (vs := vs') (vs' := vs2)
      (Rest := bytes cnf_ptr cnfBytes ⋆ F hp h0 ⋆ R)
      (by dsimp only [rest1] at hm2_sub; exact hm2_sub)
    have hmerge_eq : mergeArrVals [.tmp_lits, .mark] vs2 vs' = vs2 := rfl
    rw [hmerge_eq] at hm2_merge
    exact sep_cast hm2_merge (by ac_rfl)
  cases err
  · obtain ⟨j, cl, rest, acc', har, hdcur1, _⟩ := hokBranch rfl
    have hcs := har.hcs
    have hsome := har.hsome
    rw [hsome] at hPost
    have hmax0 : h0.max_vars.toNat = h'.max_vars.toNat :=
      congrArg (fun x : FullHdrCfg => x.max_vars.toNat) hpres.cfg.symm
    have hmrk0 : ∀ v, v < h'.max_vars.toNat → mrk'[v]?.getD 0#8 = 0#8 :=
      ingest_mrk_zero_of_done hclr (hmax0 ▸ hcs.hmrk_only)
    have hsp2_pair := ingest_cs_sparse_of_marks_clear hcs hmrk_len hmrk0
    have hlens2 : ArrLensOk h' parseClauseArrs vs2 := hsp2_pair.1
    have hsp2 : ParseSparseInvW (CNF.relabel (tumblePi (decide (h0.d.mv.toNat <
        h0.extend_cap.toNat)) vs'.frame_dec) (shiftDownCnf accCnf)) F_cur h' vs2 := hsp2_pair.2
    cases taut'
    · have hcnt_le_cv : cnt'.toNat ≤ h'.cur_vars.toNat := by
        let vs_rng := (List.take cnt'.toNat vs'.tmp_lits).map fun x => x.toNat / 2
        have hnd : vs_rng.Nodup := hcs.htmp_nd
        have hlt : ∀ x ∈ vs_rng, x < h'.cur_vars.toNat := by
          intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          rw [List.mem_take_iff_getElem] at hy
          rcases hy with ⟨k, hk, hget⟩
          have hk_lt : k < cnt'.toNat := by omega
          have hwf := (hcs.htmp_wf k hk_lt).1
          have hmv_eq : h'.d.mv = h0.d.mv := hcs.hd_mv
          rw [List.getElem?_eq_getElem (by
            have hlen := hlens1 .tmp_lits (by decide)
            have := hcs.hcnt_le; have := hb1.mv_le_max; rw [hmv_eq] at this; omega),
            Option.getD_some] at hwf
          rw [← hget]; omega
        have hle := nodup_lt_le hnd hlt
        simp only [vs_rng, List.length_map, List.length_take] at hle
        have hlen_tmp : vs'.tmp_lits.length = h'.max_vars.toNat := hlens1 .tmp_lits (by decide)
        have hmv_eq : h'.d.mv = h0.d.mv := hcs.hd_mv
        have := hcs.hcnt_le; have := hb1.mv_le_max; rw [hmv_eq] at this
        have hmin_eq : min cnt'.toNat vs'.tmp_lits.length = cnt'.toNat :=
          Nat.min_eq_left (by omega)
        rw [hmin_eq] at hle
        exact hle
      have hcarve2 := parseClauseMem_carve_sub [.tmp_lits, .values]
        (by decide) (by decide) hp h' vs2 (bytes cnf_ptr cnfBytes ⋆ F hp h0 ⋆ R) m2
        (sep_cast hm2_pcm (by ac_rfl))
      rw [Spec.ArrSet.cons, Spec.ArrSet.cons, Spec.ArrSet.nil,
          Spec.arrAtom_eq_array, Spec.arrAtom_eq_array, Std.ExtHashMap.sep_emp] at hcarve2
      dsimp only [Spec.ArrayFieldTag.ptr, Spec.ArrayFieldTag.elemTy, Spec.ArrVals.get] at hcarve2
      let rest2 := Eq (h'.At hp) ⋆ ArrSet h' (List.filter
        (fun x => decide ¬x ∈ [ArrayFieldTag.tmp_lits, ArrayFieldTag.values])
        parseClauseArrs) vs2 ⋆ (bytes cnf_ptr cnfBytes ⋆ F hp h0 ⋆ R)
      have hcarve2' : (array (t := i32) tmpPtr vs2.tmp_lits ⋆
          array (t := i8) valsPtr vs2.values ⋆ rest2) m2 := by
        dsimp only [rest2, vs2]
        rw [htptr', hvptr']
        exact sep_cast hcarve2 (by ac_rfl)
      sym =>
        fsteps
        · ftactic =>
          refine ingest_loop2_wp (Rest := rest2) (after := afterFiltExpr hp tmpPtr)
            htptr' hvptr' hb1 hlens2 hcs.hcl0 hcs.hdm0 hcnt_le_cv
            (fun k hk => (hcs.htmp_wf k hk).1) hcs.htmp_nd hsp2.witness.vals_domain
            hcarve2' ?_ ?_
          · intro kept i tmp' m3 hi_lt hfilt hval1 hm3
            have hm3_pcm : (bytes cnf_ptr cnfBytes ⋆
                ParseClauseMem hp h' { vs' with mark := mrk', tmp_lits := tmp' } ⋆
                F hp h0 ⋆ R) m3 := by
              let vs3 := { vs' with mark := mrk', tmp_lits := tmp' }
              have hm3_sub : (Eq (h'.At hp) ⋆
                  ArrSet h' [ArrayFieldTag.tmp_lits, ArrayFieldTag.values] vs3 ⋆
                  (ArrSet h' (List.filter
                    (fun x => decide ¬x ∈ [ArrayFieldTag.tmp_lits, ArrayFieldTag.values])
                    parseClauseArrs) vs2 ⋆ (bytes cnf_ptr cnfBytes ⋆ F hp h0 ⋆ R))) m3 := by
                rw [Spec.ArrSet.cons, Spec.ArrSet.cons, Spec.ArrSet.nil,
                    Spec.arrAtom_eq_array, Spec.arrAtom_eq_array, Std.ExtHashMap.sep_emp]
                dsimp only [Spec.ArrayFieldTag.ptr, Spec.ArrayFieldTag.elemTy, Spec.ArrVals.get,
                  vs3, vs2]
                dsimp only [rest2, vs2] at hm3
                rw [← htptr', ← hvptr']
                exact sep_cast hm3 (by ac_rfl)
              have hm3_merge := parseClauseMem_merge_sub [.tmp_lits, .values]
                (by decide) (by decide) hp (FullHdr.CfgEq.refl h') (vs := vs2) (vs' := vs3)
                (Rest := bytes cnf_ptr cnfBytes ⋆ F hp h0 ⋆ R) hm3_sub
              have hmerge_eq : mergeArrVals [.tmp_lits, .values] vs3 vs2 = vs3 := rfl
              rw [hmerge_eq] at hm3_merge
              exact sep_cast hm3_merge (by ac_rfl)
            exact parse_clause_sat_exit hF har hdcur1 hcvb0 hent0 hsp2
              hfilt hval1 hi_lt hm3_pcm hPost
          · intro kept tmp' m3 hle_cnt hfilt hm3
            let vs3 := { vs' with mark := mrk', tmp_lits := tmp' }
            have hm3_pcm : (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h' vs3 ⋆
                F hp h0 ⋆ R) m3 := by
              have hm3_sub : (Eq (h'.At hp) ⋆
                  ArrSet h' [ArrayFieldTag.tmp_lits, ArrayFieldTag.values] vs3 ⋆
                  (ArrSet h' (List.filter
                    (fun x => decide ¬x ∈ [ArrayFieldTag.tmp_lits, ArrayFieldTag.values])
                    parseClauseArrs) vs2 ⋆ (bytes cnf_ptr cnfBytes ⋆ F hp h0 ⋆ R))) m3 := by
                rw [Spec.ArrSet.cons, Spec.ArrSet.cons, Spec.ArrSet.nil,
                    Spec.arrAtom_eq_array, Spec.arrAtom_eq_array, Std.ExtHashMap.sep_emp]
                dsimp only [Spec.ArrayFieldTag.ptr, Spec.ArrayFieldTag.elemTy, Spec.ArrVals.get,
                  vs3, vs2]
                dsimp only [rest2, vs2] at hm3
                rw [← htptr', ← hvptr']
                exact sep_cast hm3 (by ac_rfl)
              have hm3_merge := parseClauseMem_merge_sub [.tmp_lits, .values]
                (by decide) (by decide) hp (FullHdr.CfgEq.refl h') (vs := vs2) (vs' := vs3)
                (Rest := bytes cnf_ptr cnfBytes ⋆ F hp h0 ⋆ R) hm3_sub
              have hmerge_eq : mergeArrVals [.tmp_lits, .values] vs3 vs2 = vs3 := rfl
              rw [hmerge_eq] at hm3_merge
              exact sep_cast hm3_merge (by ac_rfl)
            have hsp3 : ParseSparseInvW (CNF.relabel (tumblePi (decide (h0.d.mv.toNat <
                h0.extend_cap.toNat)) vs'.frame_dec) (shiftDownCnf accCnf)) F_cur h' vs3 :=
              parseSparseInvW_with_tmp hsp2 tmp'
            exact parse_clause_after_filt hF hAct hAssign hNew htptr' rfl hle_cnt har hdcur1
              hcvb0 hent0 hb1 hfilt hsp3 rfl rfl hm3_pcm hPost
    · sym =>
        fsteps
        · ftactic =>
          have hcomm := ingest_clause_common hcs hcvb0 hent0
          rw [← har.hcl_eq] at hcomm
          have hent_eq : CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
              vs'.frame_dec) (shiftDownCnf accCnf) =
              CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs0.frame_dec)
              (shiftDownCnf accCnf) := hcs.hrel_eq
          have hkeep := ingest_exit_keep_Fcur (cl := cl) hsp2 (hent_eq ▸ hent0)
          rw [hF hp h0 h' hcs.pres.cfg hcs.pres.min_clr_len] at hm2_pcm
          refine hPost 1#64 h' vs2 j m2 har.hlits_ge1 har.hi0_lt har.hj_le har.hdrop
            (parseClauseBodyHdrPres_of_pres hcs.pres)
            (fun _ => parseClauseTailPres_of_pres hcs.pres)
            hcs.bounds hlens2 hcs.hcv hdcur1 hcs.htm hcomm.2.1 hcomm.2.2.1
            (Or.inl rfl) (fun _ => ⟨F_cur, hkeep⟩)
            (fun h => absurd h (by decide)) ?_ ?_ hm2_pcm
          · intro _ l _ _ _ _ hcl _
            rw [har.hcl_eq] at hcl
            have hacc := ingest_singleton_acc hcl; subst hacc
            exact absurd (ingest_taut_unit0 hcs) (by decide)
          · intro _ l _ _ _ hcl _
            rw [har.hcl_eq] at hcl
            have hacc := ingest_singleton_acc hcl; subst hacc
            exact absurd (ingest_taut_unit0 hcs) (by decide)
  · obtain ⟨_, _, _, _, _, hnone, _⟩ := herrBranch rfl
    rw [hnone] at hPost
    rw [hF hp h0 h' hpres.cfg hpres.min_clr_len] at hm2_pcm
    sym =>
      fsteps
      · ftactic =>
        have hlens2 : ArrLensOk h' parseClauseArrs vs2 := by
          intro a ha
          cases a with
          | mark => exact hmrk_len
          | _ => exact hlens1 _ ha
        exact hPost h' vs2 m2 (parseClauseBodyHdrPres_of_pres hpres)
          (fun _ => parseClauseTailPres_of_pres hpres) hb1 hlens2 hm2_pcm

private theorem kissat_parse_clause_wp_aux
    {F : ParseExtraFrame} (hF : ParseExtraFrameOk F) {strict : Bool} (Γ : Env)
    (hNextLit : Γ.Has "kissat_next_lit" Dimacs.kissatNextLitSpec)
    (hAct : Γ.Has "kissat_activate_literal" (activateLiteralCallSpecWith F strict))
    (hAssign : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hNew : Γ.Has "kissat_new_clause" (newClauseSpecWith F)) :
    ∀ a m Q X,
      parseClauseStrictSpecWith F strict a m Q X →
      Func.wp Γ Src.Parse.kissat_parse_clause_body a m Q X := by
  intro ⟨hp, cend, _⟩ m Q X hPre
  dsimp only [parseClauseStrictSpecWith, parseClauseGenSpecWith] at hPre
  rcases hPre with ⟨accCnf, F_cur, h0, vs0, cnf_ptr, cnfBytes, i0, R,
    hb0, hlens0, hcend, hcfit, hi0_le, hcv0, hdcur0, hcl0, htm0, hcov0, hcvb0, hsp0, hent0,
    hm, hPost⟩
  unfold Func.wp Src.Parse.kissat_parse_clause_body
  dsimp only
  unfold ParseClauseMem at hm
  sym =>
    fsteps
    · ftactic => {
        have hm' : (bytes cnf_ptr cnfBytes ⋆ ParseClauseMem hp h0 vs0 ⋆ (F hp h0 ⋆ R)) m := by
          unfold ParseClauseMem
          exact sep_cast hm (by ac_rfl)
        refine ingest_loop0_wp rfl rfl rfl rfl rfl hcend hcfit hi0_le hdcur0
          (ingest_cs_init hb0 hlens0 hcv0 hcl0 htm0 hcov0 hsp0) hcvb0 hent0 hNextLit hm' ?_
        intro cnt' taut' err h' vs' m1 herrBranch hokBranch
        dsimp only
        apply hJ
        sym =>
          fsteps
          · ftactic =>
            exact parse_clause_after_loop0 hF hAct hAssign hNew (Γ := Γ) (Q := Q) (X := X)
              (hp := hp) (cnf_ptr := cnf_ptr) (R := R) rfl rfl rfl hcvb0 hent0
              (fun h => by
                obtain ⟨hp1, hb1, hl1, hcl1, htd1, hn1, hm1⟩ := herrBranch h
                exact ⟨hp1, hb1, hl1, hcl1, htd1, hn1, sep_cast hm1 (by ac_rfl)⟩)
              (fun h => by
                obtain ⟨j, cl, rest, acc', har, hd1, hm1⟩ := hokBranch h
                exact ⟨j, cl, rest, acc', har, hd1, sep_cast hm1 (by ac_rfl)⟩)
              (by
                cases hpc_0 : parseClause h0.d.mv.toNat (List.drop i0 cnfBytes) with
                | none =>
                  rw [hpc_0] at hPost
                  exact fun h'' vs'' m'' hbh hth hb'' hl'' hm'' =>
                    hPost h'' vs'' m'' ⟨hbh, hth⟩ hb'' hl'' hm''
                | some p =>
                  rcases p with ⟨cl, rest⟩
                  rw [hpc_0] at hPost
                  exact fun r h'' vs'' j m'' h1 h2 h3 h4 hbh hth =>
                    hPost r h'' vs'' j m'' h1 h2 h3 h4 ⟨hbh, hth⟩)
      }

public theorem kissat_parse_clause_strict_framed
    {F : ParseExtraFrame} (hF : ParseExtraFrameOk F) (strict : Bool) (Γ : Env)
    (hNextLit : Γ.Has "kissat_next_lit" Dimacs.kissatNextLitSpec)
    (hAct : Γ.Has "kissat_activate_literal" (activateLiteralCallSpecWith F strict))
    (hAssign : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hNew : Γ.Has "kissat_new_clause" (newClauseSpecWith F)) :
    ∀ a m Q X,
      parseClauseStrictSpecWith F strict a m Q X →
      Func.wp Γ Src.Parse.kissat_parse_clause_body a m Q X :=
  kissat_parse_clause_wp_aux hF Γ hNextLit hAct hAssign hNew

public theorem kissat_parse_clause_framed
    {F : ParseExtraFrame} (hF : ParseExtraFrameOk F) (Γ : Env)
    (hNextLit : Γ.Has "kissat_next_lit" Dimacs.kissatNextLitSpec)
    (hAct : Γ.Has "kissat_activate_literal" activateLiteralSpec)
    (hAssign : Γ.Has "kissat_assign_at_level" (assignAtLevelSpecWith F))
    (hNew : Γ.Has "kissat_new_clause" (newClauseSpecWith F)) :
    ∀ a m Q X,
      parseClauseSpecWith F a m Q X →
      Func.wp Γ Src.Parse.kissat_parse_clause_body a m Q X :=
  fun a m Q X hPre =>
    kissat_parse_clause_strict_framed hF true Γ hNextLit
      (fun a m Q X ha => hAct a m Q X (activateLiteralCallSpec_of_unframed hF true a m Q X ha))
      hAssign hNew a m Q X (parseClauseSpecWith_to_strict a m Q X hPre)

/-- Canonical FrameCalc WP proof for `kissat_parse_clause`. -/
public theorem kissat_parse_clause_wp (Γ : Env)
    (hNextLit : Γ.Has "kissat_next_lit" Dimacs.kissatNextLitSpec)
    (hAct : Γ.Has "kissat_activate_literal" activateLiteralSpec)
    (hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec)
    (hNew : Γ.Has "kissat_new_clause" newClauseSpec) :
    ∀ a m Q X,
      parseClauseSpec a m Q X →
      Func.wp Γ Src.Parse.kissat_parse_clause_body a m Q X := by
  intro a m Q X hPre
  exact kissat_parse_clause_framed parseEmpFrame_ok Γ hNextLit hAct hAssign hNew a m Q X
    (parseClauseSpec_to_emp a m Q X hPre)

end LeanQbe.T.Examples.Kissat.Proofs.Parse
