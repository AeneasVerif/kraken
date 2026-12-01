/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.M7bDefPost
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.ControlComb

/-!
# Post-Scan AST Slices & WP Proofs for `kissat_find_definition_fallback`
(`Proofs.Definition.M7bDefCore`)

Zero `Src.*`, zero `Proof.*`, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Spec.Definition

@[expose] public def m7bK6RunAst {V : Ty → Type} {L : List Ty → Type}
    (hp : V i64) (v np nn : V i32) (scr k : V i64) (nc pl nl : V i32) : Expr V L [] :=
  Expr.group (sig := [[i32]]) (fun J189 => Blocks.cons (fun q190 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32) (Arg.var q190.1, Arg.var nc, ())) fun p191 =>
  Expr.jnz (Arg.var p191.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 2144, Arg.var q190.1, ())) fun p192 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p192.1, ())) fun p193 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p193.1, Arg.imm 4, ())) fun p194 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p194.1, ())) fun p195 =>
  Expr.load i32 (Arg.var p195.1) fun ld196 =>
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld196, Arg.imm 65535, ())) fun p197 =>
  Expr.group (sig := [[]]) (fun J198 => Blocks.cons (fun q199 =>
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q190.1, Arg.imm 1, ())) fun p200 =>
  Expr.jump (J189).1 (Arg.var p200.1, ())) (Blocks.nil)) fun J201 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i32) (Arg.var p197.1, Arg.imm 2, ())) fun p202 =>
  Expr.jnz (Arg.var p202.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 1888, Arg.var q190.1, ())) fun p203 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p203.1, ())) fun p204 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p204.1, Arg.imm 4, ())) fun p205 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p205.1, ())) fun p206 =>
  Expr.load i32 (Arg.var p206.1) fun ld207 =>
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 2912, Arg.var ld207, ())) fun p208 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p208.1, ())) fun p209 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p209.1, Arg.imm 4, ())) fun p210 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p210.1, ())) fun p211 =>
  Expr.load i32 (Arg.var p211.1) fun ld212 =>
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 2912, Arg.var ld207, ())) fun p213 =>
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p213.1, Arg.imm 1, ())) fun p214 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p214.1, ())) fun p215 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p215.1, Arg.imm 4, ())) fun p216 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p216.1, ())) fun p217 =>
  Expr.load i32 (Arg.var p217.1) fun ld218 =>
  Expr.call (as := [i64, i32, i32, i32, i32]) (bs := []) "kissat_def_kitten_watch_fallback"
    (Arg.var k, Arg.var q190.1, Arg.var ld212, Arg.var ld218, Arg.var p197.1, ()) fun c219 =>
  Expr.jump (J201).1 ()) (
  Expr.jump (J201).1 ())) (
  Expr.call (as := [i64, i64, i32]) (bs := [i64]) "kissat_def_kitten_solve_fallback" (Arg.var
    hp, Arg.var k, Arg.imm 512, ()) fun c220 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64) (Arg.var c220.1, Arg.imm 20, ())) fun p221 =>
  Expr.jnz (Arg.var p221.1) (
  Expr.ret ()) (
  Expr.call (as := [i64]) (bs := []) "kissat_def_kitten_core_fallback" (Arg.var k, ()) fun c222 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.imm 2, ())) fun p223 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p223.1, Arg.imm 4, ())) fun p224 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p224.1, ())) fun p225 =>
  Expr.load i32 (Arg.var p225.1) fun ld226 =>
  Expr.group (sig := [[i32, .bool, .bool, .bool]]) (fun J227 => Blocks.cons (fun q228 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32) (Arg.var q228.1, Arg.var ld226, ())) fun p229 =>
  Expr.jnz (Arg.var p229.1) (
  Expr.group (sig := [[.bool, .bool, .bool]]) (fun J230 => Blocks.cons (fun q231 =>
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q228.1, Arg.imm 1, ())) fun p232 =>
  Expr.jump (J227).1 (Arg.var p232.1, Arg.var q231.1, Arg.var ((q231).2).1,
    Arg.var (((q231).2).2).1, ())) (Blocks.nil)) fun J233 =>
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 2144, Arg.var q228.1, ())) fun p234 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p234.1, ())) fun p235 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p235.1, Arg.imm 4, ())) fun p236 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p236.1, ())) fun p237 =>
  Expr.load i32 (Arg.var p237.1) fun ld238 =>
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld238, Arg.imm 2147483648, ())) fun p239 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32) (Arg.var p239.1, Arg.imm 0, ())) fun p240 =>
  Expr.jnz (Arg.var p240.1) (
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 2400, Arg.var q228.1, ())) fun p241 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p241.1, ())) fun p242 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p242.1, Arg.imm 4, ())) fun p243 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p243.1, ())) fun p244 =>
  Expr.load i32 (Arg.var p244.1) fun ld245 =>
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld245, Arg.imm 1023, ())) fun p246 =>
  Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var ld245, Arg.imm 10, ())) fun p247 =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32) (Arg.var p247.1, Arg.imm 0, ())) fun p248 =>
  Expr.group (sig := [[i32]]) (fun J249 => Blocks.cons (fun q250 =>
  Expr.group (sig := [[.bool, .bool]]) (fun J251 => Blocks.cons (fun q252 =>
  Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var p246.1, Arg.imm 5, ())) fun p253 =>
  Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q250.1, Arg.var p253.1, ())) fun p254 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p254.1, ())) fun p255 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p255.1, Arg.imm 4, ())) fun p256 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p256.1, ())) fun p257 =>
  Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p254.1, ())) fun p258 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p258.1, Arg.imm 4, ())) fun p259 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p259.1, ())) fun p260 =>
  Expr.load i32 (Arg.var p260.1) fun ld261 =>
  Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p246.1, Arg.imm 31, ())) fun p262 =>
  Expr.let_ (Op.mk (OpCode.shl i32) (Arg.imm 1, Arg.var p262.1, ())) fun p263 =>
  Expr.let_ (Op.mk (OpCode.or i32) (Arg.var ld261, Arg.var p263.1, ())) fun p264 =>
  Expr.store (t := i32) (Arg.var p264.1) (Arg.var p257.1) (
  Expr.jump (J233).1 (Arg.imm true, Arg.var q252.1,
    Arg.var ((q252).2).1, ()))) (Blocks.nil)) fun J265 =>
  Expr.jnz (Arg.var p248.1) (
  Expr.jump (J265).1 (Arg.imm true, Arg.var ((((q228).2).2).2).1, ())) (
  Expr.jump (J265).1 (Arg.var (((q228).2).2).1, Arg.imm true, ()))) (Blocks.nil)) fun J266 =>
  Expr.jnz (Arg.var p248.1) (
  Expr.jump (J266).1 (Arg.imm 1024, ())) (
  Expr.jump (J266).1 (Arg.imm 1040, ()))) (
  Expr.jump (J233).1 (Arg.var ((q228).2).1, Arg.var (((q228).2).2).1,
    Arg.var ((((q228).2).2).2).1, ()))) (
  Expr.group (sig := [[]]) (fun J267 => Blocks.cons (fun q268 =>
  Expr.ret ()) (Blocks.nil)) fun J269 =>
  Expr.jnz (Arg.var ((q228).2).1) (
  Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p270 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p270.1, Arg.imm 4, ())) fun p271 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p271.1, ())) fun p272 =>
  Expr.store (t := i32) (Arg.imm 1) (Arg.var p272.1) (
  Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p273 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p273.1, Arg.imm 4, ())) fun p274 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p274.1, ())) fun p275 =>
  Expr.store (t := i32) (Arg.imm 1) (Arg.var p275.1) (
  Expr.group (sig := [[]]) (fun J276 => Blocks.cons (fun q277 =>
  Expr.jump (J269).1 ()) (Blocks.nil)) fun J278 =>
  Expr.group (sig := [[]]) (fun J279 => Blocks.cons (fun q280 =>
  Expr.group (sig := [[]]) (fun J281 => Blocks.cons (fun q282 =>
  Expr.jump (J278).1 ()) (Blocks.nil)) fun J283 =>
  Expr.jnz (Arg.var (((q228).2).2).1) (
  Expr.jnz (Arg.var ((((q228).2).2).2).1) (
  Expr.jump (J283).1 ()) (
  Expr.group (sig := [[]]) (fun J284 => Blocks.cons (fun q285 =>
  Expr.jump (J283).1 ()) (Blocks.nil)) fun J286 =>
  Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [.bool]) "kissat_def_certify_unit"
    (Arg.var hp, Arg.var v, Arg.var pl, Arg.imm 0, Arg.var np, Arg.imm 1024, ()) fun c287 =>
  Expr.jnz (Arg.var c287.1) (
  Expr.jump (J286).1 ()) (
  Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p288 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p288.1, Arg.imm 4, ())) fun p289 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p289.1, ())) fun p290 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p290.1) (
  Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p291 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p291.1, Arg.imm 4, ())) fun p292 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p292.1, ())) fun p293 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p293.1) (
  Expr.jump (J286).1 ()))))) (
  Expr.jump (J283).1 ())) (Blocks.nil)) fun J294 =>
  Expr.jnz (Arg.var (((q228).2).2).1) (
  Expr.jump (J294).1 ()) (
  Expr.jnz (Arg.var ((((q228).2).2).2).1) (
  Expr.group (sig := [[]]) (fun J295 => Blocks.cons (fun q296 =>
  Expr.jump (J278).1 ()) (Blocks.nil)) fun J297 =>
  Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [.bool]) "kissat_def_certify_unit"
    (Arg.var hp, Arg.var v, Arg.var nl, Arg.imm 512, Arg.var nn, Arg.imm 1040, ()) fun c298 =>
  Expr.jnz (Arg.var c298.1) (
  Expr.jump (J297).1 ()) (
  Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p299 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p299.1, Arg.imm 4, ())) fun p300 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p300.1, ())) fun p301 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p301.1) (
  Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p302 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p302.1, Arg.imm 4, ())) fun p303 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p303.1, ())) fun p304 =>
  Expr.store (t := i32) (Arg.imm 0) (Arg.var p304.1) (
  Expr.jump (J297).1 ())))) (
  Expr.jump (J294).1 ()))))) (
  Expr.jump (J269).1 ()))) (Blocks.nil)) fun J305 =>
  Expr.jump (J305).1 (Arg.imm 0, Arg.imm false, Arg.imm false,
    Arg.imm false, ())))) (Blocks.nil)) fun J306 =>
  Expr.jump (J306).1 (Arg.imm 0, ())

public theorem du_core_zext_mul4_mod0 (x : BitVec 32) :
    (BitVec.setWidth 64 x * 4#64).toNat % 4 = 0 := by
  have hx := du_bv32_setWidth64_toNat x
  have hlt := x.isLt
  have hmul : (BitVec.setWidth 64 x).toNat * 4 < 2 ^ 64 := by omega
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hmul]
  omega

public theorem du_core_add_const_ptr (c : Nat) (x : BitVec 32) (hc : c + x.toNat < 2 ^ 32) :
    BitVec.ofNat 64 (4 * (c + x.toNat)) = BitVec.setWidth 64 (BitVec.ofNat 32 c + x) * 4#64 := by
  apply BitVec.eq_of_toNat_eq
  have hc0 : (BitVec.ofNat 32 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsum : (BitVec.ofNat 32 c + x).toNat = c + x.toNat := by
    rw [BitVec.toNat_add, hc0, Nat.mod_eq_of_lt hc]
  have hsw := du_bv32_setWidth64_toNat (BitVec.ofNat 32 c + x)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_mul, hsw, hsum,
    show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

public theorem du_core_zext_ptr (x : BitVec 32) :
    BitVec.ofNat 64 (4 * x.toNat) = BitVec.setWidth 64 x * 4#64 := by
  apply BitVec.eq_of_toNat_eq
  have hsw := du_bv32_setWidth64_toNat x
  have hlt := x.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_mul, hsw,
    show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

public theorem m7b_frame_step_slab {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    {hp : BitVec 64} {h h' : FullHdr} {vs vs' : ArrVals}
    {scrPre slab : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h.CfgEq h') (hsb : h'.scratch_buf = h.scratch_buf)
    (hF : ∀ m1, F hp h vs m1 → F hp h' vs' m1)
    (hm : (Eq (h'.At hp) ⋆ array (t := i32) h.scratch_buf scrPre ⋆
      array (t := i32) (h.scratch_buf + 4384#64) slab ⋆
      ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vs' ⋆ F hp h vs ⋆ R) m) :
    (Eq (h'.At hp) ⋆ array (t := i32) h'.scratch_buf scrPre ⋆
      array (t := i32) (h'.scratch_buf + 4384#64) slab ⋆
      ArrSet h' (defUnitArrs.filter (· ≠ .scratch_buf)) vs' ⋆ F hp h' vs' ⋆ R) m := by
  rw [hsb, ← ArrSet.congr_hdr hcfg]
  let P := Eq (h'.At hp) ⋆ array (t := i32) h.scratch_buf scrPre ⋆
    array (t := i32) (h.scratch_buf + 4384#64) slab ⋆
    ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vs'
  change (P ⋆ F hp h vs ⋆ R) m at hm
  change (P ⋆ F hp h' vs' ⋆ R) m
  rw [sep_iff] at hm ⊢
  rcases hm with ⟨m1, m2, hu1, hd1, hmPF, hR⟩
  rw [sep_iff] at hmPF
  rcases hmPF with ⟨m3, m4, hu2, hd2, hmP, hmF⟩
  refine ⟨m1, m2, hu1, hd1, ?_, hR⟩
  rw [sep_iff]
  exact ⟨m3, m4, hu2, hd2, hmP, hF _ hmF⟩

private theorem m7bSlabInv_set_1056_1057
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hF : DefUnitFrameOps F)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {fuel : BitVec 64} {tmp exp tmk scrPre slab : List (BitVec 32)}
    {m0 m2 : Mem 64}
    (hl : DefArrLensOk h0 defUnitArrs vs0)
    (hs : M7bSlabInv Post F F_cur hp h0 vs0 R fuel tmp exp tmk scrPre slab m0)
    (hm2 :
      let h := h0.set_fuel fuel
      let vsOld :=
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                   scratch_buf := scrPre ++ slab }
      (Eq (h.At hp) ⋆ array (t := i32) h0.scratch_buf ((scrPre.set 1056 1#32).set 1057 1#32) ⋆
        array (t := i32) (h0.scratch_buf + 4384#64) slab ⋆
        ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vsOld ⋆ F hp h vsOld ⋆ R) m2) :
    M7bSlabInv Post F F_cur hp h0 vs0 R fuel tmp exp tmk
      ((scrPre.set 1056 1#32).set 1057 1#32) slab m2 := by
  rcases hs with ⟨hfuel_le, hk6, hpre_len, hfull_len, htmp_len, hexp_len, htmk_len,
    htmk_z, _, hpres, _⟩
  let scrPre' := (scrPre.set 1056 1#32).set 1057 1#32
  let h := h0.set_fuel fuel
  have hpre_len' : scrPre'.length = k6Base := by simp [scrPre', hpre_len]
  have hfull_len' : (scrPre' ++ slab).length = h0.scratch_cap.toNat := by
    rw [List.length_append, hpre_len', ← hpre_len, ← List.length_append, hfull_len]
  have hpres' : ∀ i < 1024, (scrPre' ++ slab)[i]? = vs0.scratch_buf[i]? := fun i hi => by
    have hlt1 : i < scrPre'.length := by rw [hpre_len']; unfold k6Base; omega
    have hlt0 : i < scrPre.length := by rw [hpre_len]; unfold k6Base; omega
    rw [List.getElem?_append_left hlt1]
    dsimp only [scrPre']
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      ← List.getElem?_append_left hlt0]
    exact hpres i hi
  let vsNew : ArrVals :=
    { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scrPre' ++ slab }
  have hhdr : h.set_fuel fuel = h := by cases h0; rfl
  have hfuel_h : h.fuel = fuel := by cases h0; rfl
  have hmv_h : h.max_vars = h0.max_vars := by cases h0; rfl
  have hcap_h : h.scratch_cap = h0.scratch_cap := by cases h0; rfl
  have hpost' := hPost.of_workScr (F := F_cur) (h := h0) (vs := vs0)
    (fuel' := fuel) (tmp' := tmp) (wsort' := exp) (tmk' := tmk)
    (gu' := vs0.glue_used) (scr' := scrPre' ++ slab)
    hfuel_le htmp_len hexp_len htmk_len (hl .glue_used (by decide)) hfull_len'
  have hF1 : ∀ m1,
      F hp h { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                        scratch_buf := scrPre ++ slab } m1 →
      F hp h vsNew m1 := fun m1 hm1 => by
    have h1 := hF.pres_workScr (hp := hp) (h := h)
      (vs := { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                        scratch_buf := scrPre ++ slab })
      (fuel' := fuel) (tmp' := tmp) (wsort' := exp) (tmk' := tmk)
      (gu' := vs0.glue_used) (scr' := scrPre' ++ slab)
      (by rw [hfuel_h]; exact Nat.le_refl _) (by rw [hmv_h]; exact htmp_len)
      (by rw [hmv_h]; exact hexp_len) (by rw [hmv_h]; exact htmk_len)
      (hl .glue_used (by decide)) (by rw [hcap_h]; exact hfull_len') hm1
    rwa [hhdr] at h1
  have hcongr : ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf))
      { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                 scratch_buf := scrPre ++ slab } =
      ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vsNew :=
    ArrSet.congr_vals (fun a ha => by
      have hna : a ≠ .scratch_buf := by
        simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
      cases a <;> first | exact absurd rfl hna | rfl)
  refine ⟨hfuel_le, hk6, hpre_len', hfull_len', htmp_len, hexp_len, htmk_len, htmk_z,
    hpost', hpres', ?_⟩
  have hm'' := hm2
  dsimp only at hm''
  rw [hcongr] at hm''
  have hsb_h : h.scratch_buf = h0.scratch_buf := by cases h0; rfl
  rw [← hsb_h] at hm'' ⊢
  exact m7b_frame_step_slab rfl rfl hF1 hm''

public theorem du_core_reassemble_1056_1057 (p : BitVec 64) (xs pk : List (BitVec 32))
    (val : BitVec 32) (hlen : 1058 ≤ xs.length) (hpk : pk = (xs.drop (1056 + 1)).set 0 val) :
    array (t := i32) p ((xs.set 1056 val).set 1057 val) =
      (bytes (p + BitVec.ofNat 64 (4 * 1056)) (Int.toBytes 4 val.toInt) ⋆
        (array (t := i32) p (xs.take 1056) ⋆
          array (t := i32) (p + BitVec.ofNat 64 (4 * 1056 + 4)) pk)) := by
  let xs' := (xs.set 1056 val).set 1057 val
  have hset_idem : xs'.set 1056 val = xs' := by
    apply List.ext_getElem?; intro i; dsimp only [xs']
    by_cases h1 : i = 1056
    · subst h1
      have hlt : 1056 < ((xs.set 1056 val).set 1057 val).length := by
        simp only [List.length_set]; omega
      rw [List.getElem?_set_self hlt, List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by omega)]
    · rw [List.getElem?_set_ne (Ne.symm h1)]
  have htake : xs'.take 1056 = xs.take 1056 := by
    dsimp only [xs']
    rw [list_take_set_ge _ (by omega), list_take_set_ge _ (by omega)]
  have hdrop : xs'.drop 1057 = pk := by
    rw [hpk]; dsimp only [xs']
    rw [list_drop_set_ge _ (by omega : 1057 ≤ 1057), Nat.sub_self]
    congr 1
    apply List.ext_getElem?; intro i
    rw [List.getElem?_drop, List.getElem?_drop, List.getElem?_set_ne (by omega)]
  have hsplit := (FC.array_isArray i32 4 rfl).split_replace_mul
    p xs' val 1056 (by simp only [xs', List.length_set]; omega)
  rwa [hset_idem, htake, hdrop, cell_i32_eq_bytes] at hsplit

private theorem du_core_eid_and_lt (eid : BitVec 32) : (eid &&& 1023#32).toNat < 1024 := by
  rw [BitVec.toNat_and, show (1023#32 : BitVec 32).toNat = 2 ^ 10 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem du_core_mark_widx (eid mbase : BitVec 32)
    (hm : mbase = 1024#32 ∨ mbase = 1040#32) :
    let widx := mbase + ((eid &&& 1023#32) >>> 5)
    1024 ≤ widx.toNat ∧ widx.toNat < k6Base := by
  intro widx
  have hand : (eid &&& 1023#32).toNat < 1024 := du_core_eid_and_lt eid
  have hsh : ((eid &&& 1023#32) >>> 5).toNat < 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have hm_bd : mbase.toNat = 1024 ∨ mbase.toNat = 1040 := by
    rcases hm with rfl | rfl <;> simp
  have hk : k6Base = 1096 := rfl
  have hsum : widx.toNat = mbase.toNat + ((eid &&& 1023#32) >>> 5).toNat := by
    dsimp only [widx]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

public theorem du_core_exit_scan
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    {tmp exp tmk scr : List (BitVec 32)} {np nn : BitVec 32}
    (hl : DefArrLensOk h defUnitArrs vs0)
    (htmp_len : tmp.length = h.max_vars.toNat)
    (hexp_len : exp.length = 2 * h.max_vars.toNat)
    (htmk_len : tmk.length = 2 * h.max_vars.toNat)
    (hscr_len : scr.length = h.scratch_cap.toNat)
    (hpres : ∀ i < 1024, scr[i]? = vs0.scratch_buf[i]?)
    (htmk_z : TmkZeroArr tmk h.cur_vars.toNat)
    (hnp : np.toNat ≤ m7NegOff) (hnn : nn.toNat ≤ m7NegOff)
    (hm :
      let vsOld :=
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs0.values ⋆
        array (t := i32) h.tmp_lits tmp ⋆ array (t := i32) h.arena vs0.arena ⋆
        array (t := i32) h.wsort exp ⋆ array (t := i32) h.tarjan_mark tmk ⋆
        array (t := i32) h.scratch_buf scr ⋆
        ArrSet h (defUnitArrs.filter (· ∉ defExtractArrs)) vsOld ⋆ F hp h vsOld ⋆ R) m) :
    let vs1 := { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scr }
    Post F_cur (h, vs0) (h, vs1) ∧
    TmkZeroArr vs1.tarjan_mark h.cur_vars.toNat ∧
    (∀ i < np.toNat, vs1.scratch_buf[i]? = vs0.scratch_buf[i]?) ∧
    (∀ j < nn.toNat, vs1.scratch_buf[m7NegOff + j]? = vs0.scratch_buf[m7NegOff + j]?) ∧
    (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs1 ⋆ F hp h vs1 ⋆ R) m := by
  intro vs1
  have hm7neg : m7NegOff = 512 := rfl
  have hhdr : h.set_fuel h.fuel = h := by cases h; rfl
  have hpost : Post F_cur (h, vs0) (h, vs1) := by
    have h1 := hPost.of_workScr (F := F_cur) (h := h) (vs := vs0)
      (fuel' := h.fuel) (tmp' := tmp) (wsort' := exp)
      (tmk' := tmk) (gu' := vs0.glue_used) (scr' := scr)
      (Nat.le_refl _) htmp_len hexp_len htmk_len (hl .glue_used (by decide)) hscr_len
    rwa [hhdr] at h1
  refine ⟨hpost, htmk_z, fun i hi => hpres i (by omega),
    fun j hj => hpres (m7NegOff + j) (by omega), du_mem_uncarve_scan hm⟩

private theorem m7b_mark_core_step
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    (hPost : DefUnitPostOps Post)
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hF : DefUnitFrameOps F)
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {fuel : BitVec 64} {tmp exp tmk scrPre slab : List (BitVec 32)}
    {eid mbase : BitVec 32} {m' : Mem 64}
    (hl : DefArrLensOk h0 defUnitArrs vs0)
    (hs : ∃ m0, M7bSlabInv Post F F_cur hp h0 vs0 R fuel tmp exp tmk scrPre slab m0)
    (hmbase : mbase = 1024#32 ∨ mbase = 1040#32)
    (hm' :
      let widx := mbase + ((eid &&& 1023#32) >>> 5)
      let oldv := scrPre[widx.toNat]?.getD 0#32
      let bit := 1#32 <<< (eid &&& 1023#32 &&& 31#32)
      let h := h0.set_fuel fuel
      let vsOld :=
        { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                   scratch_buf := scrPre ++ slab }
      (Eq (h.At hp) ⋆ array (t := i32) h0.scratch_buf (scrPre.set widx.toNat (oldv ||| bit)) ⋆
        array (t := i32) (h0.scratch_buf + 4384#64) slab ⋆
        ArrSet h (defUnitArrs.filter (· ≠ .scratch_buf)) vsOld ⋆ F hp h vsOld ⋆ R) m') :
    let widx := mbase + ((eid &&& 1023#32) >>> 5)
    let oldv := scrPre[widx.toNat]?.getD 0#32
    let bit := 1#32 <<< (eid &&& 1023#32 &&& 31#32)
    M7bSlabInv Post F F_cur hp h0 vs0 R fuel tmp exp tmk
      (scrPre.set widx.toNat (oldv ||| bit)) slab m' :=
  m7bSlabInv_mark_core hPost hF hl hs (du_core_mark_widx eid mbase hmbase) hm'

private theorem m7b_cert_call_branch
    {Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop}
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hE : DefEntryOps Entry) (hPost : DefUnitPostOps Post) (hF : DefUnitFrameOps F)
    {Γ : Env}
    (hΓ_cu : Γ.Has "kissat_def_certify_unit" (defCertifyUnitSpecWith Entry Post F))
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {Q : LeanQbe.T.Post []} {X : XPost}
    {v np nn unit_lit side_off side_cnt side_mask : BitVec 32}
    {fuel : BitVec 64} {tmp exp tmk scrPre slab : List (BitVec 32)} {m : Mem 64}
    (retExpr : Expr Val Cont [])
    (hb : DefHdrBounds h0) (hl : DefArrLensOk h0 defUnitArrs vs0)
    (hv : DefValsOk F_cur h0.cur_vars.toNat h0.trail_end.toNat vs0.values)
    (hcap : m7DefMinCap ≤ h0.scratch_cap.toNat)
    (hunit_lt : unit_lit.toNat < 2 * h0.cur_vars.toNat)
    (hnp : np.toNat ≤ m7NegOff) (hnn : nn.toNat ≤ m7NegOff)
    (hsc_le : side_cnt.toNat ≤ m7NegOff)
    (hsum : side_off.toNat + side_cnt.toNat ≤ 1024)
    (hmask : side_mask = 1024#32 ∨ side_mask = 1040#32)
    (hent_side : ∀ i < side_cnt.toNat,
      Entry F_cur h0 vs0 unit_lit.toNat (vs0.scratch_buf[side_off.toNat + i]?.getD 0#32))
    (hs : M7bSlabInv Post F F_cur hp h0 vs0 R fuel tmp exp tmk scrPre slab m)
    (hRet : ∀ m',
      (∃ h' vs', Post F_cur (h0, vs0) (h', vs') ∧ TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat ∧
        (∀ i < np.toNat, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) ∧
        (∀ j < nn.toNat, vs'.scratch_buf[m7NegOff + j]? = vs0.scratch_buf[m7NegOff + j]?) ∧
        (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m') →
      wp Γ Q X retExpr m') :
    let scr := h0.scratch_buf
    wp Γ Q X
      (Expr.group (sig := [[]]) (fun _J_out => Blocks.cons (fun _ =>
        retExpr) (Blocks.nil)) fun J_ok =>
      Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [.bool]) "kissat_def_certify_unit"
        (Arg.var hp, Arg.var v, Arg.var unit_lit, Arg.var side_off, Arg.var side_cnt,
          Arg.var side_mask, ()) fun c_ret =>
      Expr.jnz (Arg.var c_ret.1) (
        Expr.jump (J_ok).1 ()) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p1 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p1.1, Arg.imm 4, ())) fun p2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p2.1, ())) fun p3 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p3.1) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p4 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p4.1, Arg.imm 4, ())) fun p5 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p5.1, ())) fun p6 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p6.1) (
      Expr.jump (J_ok).1 ())))) m := by
  intro scr
  have h1 := hs
  rcases hs with ⟨hfuel_le, _, hpre_len, hfull_len, htmp_len, hexp_len, htmk_len,
    htmk_z, hpost1, hpres1, _⟩
  let h1hdr := h0.set_fuel fuel
  let vs1 : ArrVals :=
    { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk, scratch_buf := scrPre ++ slab }
  have hcfg1 : h0.CfgEq h1hdr := by cases h0; rfl
  have hb1 : DefHdrBounds h1hdr :=
    ⟨by cases h0; exact hb.max_vars_lt, by cases h0; exact hb.arena_cap_lt,
     by cases h0; exact hb.scratch_cap_lt, by cases h0; exact hb.cur_vars_le,
     by cases h0; exact hb.arena_len_le, by cases h0; exact hb.trail_end_le,
     by cases h0; exact hb.cur_level_zero, by cases h0; exact hb.dense_mode_nz⟩
  have hl1 : DefArrLensOk h1hdr defUnitArrs vs1 := fun a ha => by
    have hla := hl a ha
    rw [defArrLen_congr_hdr hcfg1]
    cases a <;> first
      | exact hla
      | exact htmp_len
      | exact hexp_len
      | exact htmk_len
      | exact hfull_len
  have hv1 : DefValsOk F_cur h1hdr.cur_vars.toNat h1hdr.trail_end.toNat vs1.values := hv
  have htmk1 : TmkZeroArr vs1.tarjan_mark h1hdr.cur_vars.toNat := htmk_z
  have hcap1 : m7DefMinCap ≤ h1hdr.scratch_cap.toNat := hcap
  have hm7neg : m7NegOff = 512 := rfl
  have hm8neg : m8NegOff = 2001 := rfl
  have hm_cu := m7bSlabInv_to_defUnit h1
  change (Eq (h1hdr.At hp) ⋆ ArrSet h1hdr defUnitArrs vs1 ⋆ F hp h1hdr vs1 ⋆ R) m at hm_cu
  refine wp_join0 (fun m' =>
    ∃ h' vs', Post F_cur (h0, vs0) (h', vs') ∧ TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat ∧
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) ∧
      (∀ j < nn.toNat, vs'.scratch_buf[m7NegOff + j]? = vs0.scratch_buf[m7NegOff + j]?) ∧
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m') ?_ ?_
  · intro _ m' h_all
    exact hRet m' h_all
  · intro J_ok hJ_ok
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_call_of_spec _ _
          (hΓ_cu (hp, v, unit_lit, side_off, side_cnt, side_mask, ()) _ _ X ?_)
        refine ⟨h1hdr, F_cur, vs1, R, hb1, hl1, hv1, htmk1, hcap1, hunit_lt,
          by omega, by have hm8 : m8PosMask = 4002 := rfl; omega,
          by rcases hmask with rfl | rfl <;> simp,
          fun _ => hsc_le, fun i hi => ?_, hm_cu, ?_⟩
        · have hpres_i : vs1.scratch_buf[side_off.toNat + i]?.getD 0#32 =
              vs0.scratch_buf[side_off.toNat + i]?.getD 0#32 := by
            dsimp only [vs1]; rw [hpres1 (side_off.toNat + i) (by omega)]
          rw [hpres_i]
          exact hE.pres_core (h := h0) (h' := h1hdr) (vs := vs0) (vs' := vs1)
            (by cases h0; rfl) (by cases h0; rfl) rfl (hent_side i hi)
        · intro ok h2 vs2 m2 hpost2 htmk2 hpres2 hcfg2 hl2 hm2
          have hpost_02 := hPost.trans hpost1 hpost2
          have hpres_all : ∀ i < 1024, vs2.scratch_buf[i]? = vs0.scratch_buf[i]? := fun i hi =>
            (hpres2 i (by unfold fidK6Base; omega)).trans (hpres1 i hi)
          have htmk2' : TmkZeroArr vs2.tarjan_mark h0.cur_vars.toNat := by
            change TmkZeroArr vs2.tarjan_mark h1hdr.cur_vars.toNat; exact htmk2
          by_cases hok : ok = true
          · subst hok
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ⟨h2, vs2, hpost_02, htmk2',
                  fun i hi => hpres_all i (by omega),
                  fun j hj => hpres_all (m7NegOff + j) (by omega), hm2⟩
          · have hok_f : ok = false := Bool.eq_false_iff.mpr hok
            subst hok_f
            have hsb1 : h1hdr.scratch_buf = h0.scratch_buf := by cases h0; rfl
            have hsb2 : h2.scratch_buf = h0.scratch_buf :=
              (congrArg FullHdrCfg.scratch_buf hcfg2).trans hsb1
            have hscr2_len : vs2.scratch_buf.length = h2.scratch_cap.toNat :=
              hl2 .scratch_buf (by decide)
            have hm7c : m7DefMinCap = 8192 := rfl
            have hcap2 : 8192 ≤ h2.scratch_cap.toNat := by
              have hsc2 : h2.scratch_cap = h1hdr.scratch_cap :=
                congrArg FullHdrCfg.scratch_cap hcfg2
              rw [hsc2]; exact hcap
            rw [du_def_carve_scr, hsb2] at hm2
            rw [(FC.array_isArray i32 4 rfl).split_mul h0.scratch_buf vs2.scratch_buf 1056
              (by omega), cell_i32_eq_bytes] at hm2
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i m_r pk_r pk_eq _ hm_raw
                let scr_r := (vs2.scratch_buf.set 1056 0#32).set 1057 0#32
                have hm_r :
                    (Eq (h2.At hp) ⋆ array (t := i32) h2.scratch_buf scr_r ⋆
                      ArrSet h2 (defUnitArrs.filter (· ≠ .scratch_buf)) vs2 ⋆ F hp h2 vs2 ⋆ R)
                      m_r := by
                  have hpk_r : pk_r = (vs2.scratch_buf.drop (1056 + 1)).set 0 0#32 := by
                    simpa only [show (0 : Nat) / 4 = 0 by decide] using pk_eq
                  rw [hsb2, du_core_reassemble_1056_1057 h0.scratch_buf vs2.scratch_buf pk_r 0#32
                    (by omega) hpk_r]
                  framecalc
                have hpres_12 : ∀ i < 1024, vs1.scratch_buf[i]? = vs0.scratch_buf[i]? := hpres1
                have hpres_23 : ∀ i < fidK6Base, vs2.scratch_buf[i]? = vs1.scratch_buf[i]? := hpres2
                have htmk2_0 : TmkZeroArr vs2.tarjan_mark h0.cur_vars.toNat := htmk2'
                obtain ⟨hp_r, ht_r, hpi_r, hnj_r, hm'_r⟩ :=
                  m7b_cert_fail_reset hPost hF hl2 hpost1 hpost2 hpres_12 hpres_23 htmk2_0 hm_r
                exact ⟨h2, { vs2 with scratch_buf := scr_r }, hp_r, ht_r,
                  fun i hi => hpi_r i hi hnp, fun j hj => hnj_r j hj hnn, hm'_r⟩

private theorem m7b_cert_tail_wp
    {Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop}
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hE : DefEntryOps Entry) (hPost : DefUnitPostOps Post) (hF : DefUnitFrameOps F)
    {Γ : Env}
    (hΓ_cu : Γ.Has "kissat_def_certify_unit" (defCertifyUnitSpecWith Entry Post F))
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {Q : LeanQbe.T.Post []} {X : XPost}
    {v np nn pl nl : BitVec 32} {any_m hp_m hn_m : Bool}
    {fuel' : BitVec 64} {tmp exp tmk scrPre slab : List (BitVec 32)} {m : Mem 64}
    (hb : DefHdrBounds h0) (hl : DefArrLensOk h0 defUnitArrs vs0)
    (hv : DefValsOk F_cur h0.cur_vars.toNat h0.trail_end.toNat vs0.values)
    (hcap : m7DefMinCap ≤ h0.scratch_cap.toNat)
    (hpl_lt : pl.toNat < 2 * h0.cur_vars.toNat) (hnl_lt : nl.toNat < 2 * h0.cur_vars.toNat)
    (hnp : np.toNat ≤ m7NegOff) (hnn : nn.toNat ≤ m7NegOff)
    (hent_p : ∀ i < np.toNat, Entry F_cur h0 vs0 pl.toNat (vs0.scratch_buf[0 + i]?.getD 0#32))
    (hent_n : ∀ j < nn.toNat,
      Entry F_cur h0 vs0 nl.toNat (vs0.scratch_buf[512 + j]?.getD 0#32))
    (hs : M7bSlabInv Post F F_cur hp h0 vs0 R fuel' tmp exp tmk scrPre slab m)
    (hQ : ∀ h' vs' m',
      Post F_cur (h0, vs0) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m7NegOff + j]? = vs0.scratch_buf[m7NegOff + j]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
      Q () m') :
    let scr := h0.scratch_buf
    wp Γ Q X
      (Expr.group (sig := [[]]) (fun _J267 => Blocks.cons (fun _ =>
        Expr.ret ()) (Blocks.nil)) fun J269 =>
      Expr.jnz (Arg.var any_m) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p270 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p270.1, Arg.imm 4, ())) fun p271 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p271.1, ())) fun p272 =>
      Expr.store (t := i32) (Arg.imm 1) (Arg.var p272.1) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p273 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p273.1, Arg.imm 4, ())) fun p274 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p274.1, ())) fun p275 =>
      Expr.store (t := i32) (Arg.imm 1) (Arg.var p275.1) (
      Expr.group (sig := [[]]) (fun _J276 => Blocks.cons (fun _ =>
        Expr.jump (J269).1 ()) (Blocks.nil)) fun J278 =>
      Expr.group (sig := [[]]) (fun _J279 => Blocks.cons (fun _ =>
        Expr.group (sig := [[]]) (fun _J281 => Blocks.cons (fun _ =>
          Expr.jump (J278).1 ()) (Blocks.nil)) fun J283 =>
        Expr.jnz (Arg.var hp_m) (
        Expr.jnz (Arg.var hn_m) (
        Expr.jump (J283).1 ()) (
        Expr.group (sig := [[]]) (fun _J284 => Blocks.cons (fun _ =>
          Expr.jump (J283).1 ()) (Blocks.nil)) fun J286 =>
        Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [.bool]) "kissat_def_certify_unit"
          (Arg.var hp, Arg.var v, Arg.var pl, Arg.imm 0, Arg.var np, Arg.imm 1024, ())
          fun c287 =>
        Expr.jnz (Arg.var c287.1) (
        Expr.jump (J286).1 ()) (
        Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p288 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p288.1, Arg.imm 4, ())) fun p289 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p289.1, ())) fun p290 =>
        Expr.store (t := i32) (Arg.imm 0) (Arg.var p290.1) (
        Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p291 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p291.1, Arg.imm 4, ())) fun p292 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p292.1, ())) fun p293 =>
        Expr.store (t := i32) (Arg.imm 0) (Arg.var p293.1) (
        Expr.jump (J286).1 ()))))) (
        Expr.jump (J283).1 ())) (Blocks.nil)) fun J294 =>
      Expr.jnz (Arg.var hp_m) (
      Expr.jump (J294).1 ()) (
      Expr.jnz (Arg.var hn_m) (
      Expr.group (sig := [[]]) (fun _J295 => Blocks.cons (fun _ =>
        Expr.jump (J278).1 ()) (Blocks.nil)) fun J297 =>
      Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [.bool]) "kissat_def_certify_unit"
        (Arg.var hp, Arg.var v, Arg.var nl, Arg.imm 512, Arg.var nn, Arg.imm 1040, ()) fun c298 =>
      Expr.jnz (Arg.var c298.1) (
      Expr.jump (J297).1 ()) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p299 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p299.1, Arg.imm 4, ())) fun p300 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p300.1, ())) fun p301 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p301.1) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p302 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p302.1, Arg.imm 4, ())) fun p303 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p303.1, ())) fun p304 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p304.1) (
      Expr.jump (J297).1 ())))) (
      Expr.jump (J294).1 ()))))) (
      Expr.jump (J269).1 ())) m := by
  intro scr
  have hs0 := hs
  rcases hs with ⟨_, _, hpre_len, _, _, _, _, htmk_z, hpost_m, hpres_m, hm_m⟩
  have hm7neg : m7NegOff = 512 := rfl
  let OutCond : Mem 64 → Prop := fun m' =>
    ∃ h' vs', Post F_cur (h0, vs0) (h', vs') ∧ TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat ∧
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) ∧
      (∀ j < nn.toNat, vs'.scratch_buf[m7NegOff + j]? = vs0.scratch_buf[m7NegOff + j]?) ∧
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m'
  refine wp_join0 OutCond ?_ ?_
  · intro _ m' ⟨h', vs', hp', ht', hpi', hnj', hm'⟩
    sym =>
      fsteps_nogrp
      ftactic => exact hQ h' vs' m' hp' ht' hpi' hnj' hm'
  · intro J_out hJ_out
    sym =>
      fsteps_nogrp
      · ftactic =>
          have h1056_lt : 1056 < scrPre.length := by rw [hpre_len]; unfold k6Base; omega
          have h1057_lt : 1057 < (scrPre.set 1056 1#32).length := by
            rw [List.length_set, hpre_len]; unfold k6Base; omega
          rw [(FC.array_isArray i32 4 rfl).split_mul h0.scratch_buf scrPre 1056 (by omega),
            cell_i32_eq_bytes] at hm_m
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m_2 pk_2 pk2_eq _ hm_2
              have hpk_2 : pk_2 = (scrPre.drop (1056 + 1)).set 0 1#32 := by
                simpa only [show (0 : Nat) / 4 = 0 by decide] using pk2_eq
              have hm_2' :
                  (Eq ((h0.set_fuel fuel').At hp) ⋆
                    array (t := i32) h0.scratch_buf ((scrPre.set 1056 1#32).set 1057 1#32) ⋆
                    array (t := i32) (h0.scratch_buf + 4384#64) slab ⋆
                    ArrSet (h0.set_fuel fuel') (defUnitArrs.filter (· ≠ .scratch_buf))
                      { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                                 scratch_buf := scrPre ++ slab } ⋆
                    F hp (h0.set_fuel fuel')
                      { vs0 with tmp_lits := tmp, wsort := exp, tarjan_mark := tmk,
                                 scratch_buf := scrPre ++ slab } ⋆ R) m_2 := by
                dsimp only [FullHdr.At]
                rw [du_core_reassemble_1056_1057 h0.scratch_buf scrPre pk_2 1#32
                  (by rw [hpre_len]; unfold k6Base; omega) hpk_2]
                framecalc
              have hs2 : M7bSlabInv Post F F_cur hp h0 vs0 R fuel'
                  tmp exp tmk ((scrPre.set 1056 1#32).set 1057 1#32) slab m_2 :=
                m7bSlabInv_set_1056_1057 hPost hF hl hs0 hm_2'
              have hs2_out : OutCond m_2 := by
                have hs2' := hs2
                rcases hs2' with ⟨_, _, _, _, _, _, _, ht2, hpost2, hpres2, _⟩
                exact ⟨_, _, hpost2, ht2,
                  fun i hi => hpres2 i (by omega),
                  fun j hj => hpres2 (m7NegOff + j) (by omega),
                  m7bSlabInv_to_defUnit hs2⟩
              refine wp_join0 OutCond ?_ ?_
              · intro _ m' h_ret
                sym =>
                  fsteps_nogrp
                  ftactic => exact h_ret
              · intro J_278 hJ_278
                refine wp_join0 (fun m' => m' = m_2) ?_ ?_
                · intro _ m' hm'
                  rcases hm' with rfl
                  rw [Blocks.get_here]; dsimp only
                  refine wp_join0 OutCond ?_ ?_
                  · intro _ m'' h_ret''
                    sym =>
                      fsteps_nogrp
                      ftactic => exact h_ret''
                  · intro J_283 hJ_283
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have h0_sum : (0#32 : BitVec 32).toNat + np.toNat ≤ 1024 := by
                          rw [show (0#32 : BitVec 32).toNat = 0 from rfl]; omega
                        refine m7b_cert_call_branch hE hPost hF hΓ_cu
                          (Expr.jump (L := Cont) (ts := []) J_283 PUnit.unit) hb hl hv hcap
                          hpl_lt hnp hnn hnp h0_sum (Or.inl rfl) hent_p hs2 ?_
                        intro m' h_all
                        sym =>
                          fsteps_nogrp
                          ftactic => exact h_all
                · intro J_294 hJ_294
                  sym =>
                    fsteps_nogrp
                    · ftactic => rfl
                    · ftactic =>
                        have h512_sum : (512#32 : BitVec 32).toNat + nn.toNat ≤ 1024 := by
                          rw [show (512#32 : BitVec 32).toNat = 512 from rfl]
                          have : m7NegOff = 512 := rfl; omega
                        refine m7b_cert_call_branch hE hPost hF hΓ_cu
                          (Expr.jump (L := Cont) (ts := []) J_278 PUnit.unit) hb hl hv hcap
                          hnl_lt hnp hnn
                          hnn h512_sum (Or.inr rfl) hent_n hs2 ?_
                        intro m' h_all
                        sym =>
                          fsteps_nogrp
                          ftactic => exact h_all
                    · ftactic => rfl
      · ftactic =>
          exact ⟨_, _, hpost_m, htmk_z,
            fun i hi => hpres_m i (by omega),
            fun j hj => hpres_m (m7NegOff + j) (by omega), m7bSlabInv_to_defUnit hs0⟩

public theorem m7b_mark_core_loop_wp
    {Entry : List (List Nat) → FullHdr → ArrVals → Nat → BitVec 32 → Prop}
    {Post : List (List Nat) → (FullHdr × ArrVals) → (FullHdr × ArrVals) → Prop}
    {F : BitVec 64 → FullHdr → ArrVals → Mem 64 → Prop}
    (hE : DefEntryOps Entry) (hPost : DefUnitPostOps Post) (hF : DefUnitFrameOps F)
    {Γ : Env}
    (hΓ_cu : Γ.Has "kissat_def_certify_unit" (defCertifyUnitSpecWith Entry Post F))
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {Q : LeanQbe.T.Post []} {X : XPost}
    {v np nn pl nl nc : BitVec 32} {fuel' : BitVec 64}
    {tmp exp tmk scrPre sl_c : List (BitVec 32)} {m_c : Mem 64}
    (hb : DefHdrBounds h0) (hl : DefArrLensOk h0 defUnitArrs vs0)
    (hv : DefValsOk F_cur h0.cur_vars.toNat h0.trail_end.toNat vs0.values)
    (hcap : m7DefMinCap ≤ h0.scratch_cap.toNat)
    (hpl_lt : pl.toNat < 2 * h0.cur_vars.toNat) (hnl_lt : nl.toNat < 2 * h0.cur_vars.toNat)
    (hnp : np.toNat ≤ m7NegOff) (hnn : nn.toNat ≤ m7NegOff)
    (hent_p : ∀ i < np.toNat, Entry F_cur h0 vs0 pl.toNat (vs0.scratch_buf[0 + i]?.getD 0#32))
    (hent_n : ∀ j < nn.toNat,
      Entry F_cur h0 vs0 nl.toNat (vs0.scratch_buf[512 + j]?.getD 0#32))
    (hnc : nc.toNat ≤ 128) (_hsl_c2 : sl_c[khOrigNc]? = some nc)
    (hpre_len0 : scrPre.length = k6Base)
    (hs_c : M7bSlabInv Post F F_cur hp h0 vs0 R fuel' tmp exp tmk scrPre sl_c m_c)
    (hQ : ∀ h' vs' m',
      Post F_cur (h0, vs0) (h', vs') →
      TmkZeroArr vs'.tarjan_mark h0.cur_vars.toNat →
      (∀ i < np.toNat, vs'.scratch_buf[i]? = vs0.scratch_buf[i]?) →
      (∀ j < nn.toNat, vs'.scratch_buf[m7NegOff + j]? = vs0.scratch_buf[m7NegOff + j]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ F hp h' vs' ⋆ R) m' →
      Q () m') :
    let scr := h0.scratch_buf
    let k := scr + 4384#64
    wp Γ Q X
      (Expr.group (sig := [[i32, .bool, .bool, .bool]]) (fun J227 => Blocks.cons (fun q228 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i32) (Arg.var q228.1, Arg.var nc, ())) fun p229 =>
      Expr.jnz (Arg.var p229.1) (
      Expr.group (sig := [[.bool, .bool, .bool]]) (fun _J230 => Blocks.cons (fun q231 =>
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q228.1, Arg.imm 1, ())) fun p232 =>
      Expr.jump (J227).1 (Arg.var p232.1, Arg.var q231.1, Arg.var ((q231).2).1,
        Arg.var (((q231).2).2).1, ())) (Blocks.nil)) fun J233 =>
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 2144, Arg.var q228.1, ())) fun p234 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p234.1, ())) fun p235 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p235.1, Arg.imm 4, ())) fun p236 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p236.1, ())) fun p237 =>
      Expr.load i32 (Arg.var p237.1) fun ld238 =>
      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld238, Arg.imm 2147483648, ())) fun p239 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32) (Arg.var p239.1, Arg.imm 0, ())) fun p240 =>
      Expr.jnz (Arg.var p240.1) (
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 2400, Arg.var q228.1, ())) fun p241 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p241.1, ())) fun p242 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p242.1, Arg.imm 4, ())) fun p243 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var k, Arg.var p243.1, ())) fun p244 =>
      Expr.load i32 (Arg.var p244.1) fun ld245 =>
      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var ld245, Arg.imm 1023, ())) fun p246 =>
      Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var ld245, Arg.imm 10, ())) fun p247 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32) (Arg.var p247.1, Arg.imm 0, ())) fun p248 =>
      Expr.group (sig := [[i32]]) (fun _J249 => Blocks.cons (fun q250 =>
      Expr.group (sig := [[.bool, .bool]]) (fun _J251 => Blocks.cons (fun q252 =>
      Expr.let_ (Op.mk (OpCode.lshr i32) (Arg.var p246.1, Arg.imm 5, ())) fun p253 =>
      Expr.let_ (Op.mk (OpCode.add i32) (Arg.var q250.1, Arg.var p253.1, ())) fun p254 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p254.1, ())) fun p255 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p255.1, Arg.imm 4, ())) fun p256 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p256.1, ())) fun p257 =>
      Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p254.1, ())) fun p258 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p258.1, Arg.imm 4, ())) fun p259 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p259.1, ())) fun p260 =>
      Expr.load i32 (Arg.var p260.1) fun ld261 =>
      Expr.let_ (Op.mk (OpCode.and i32) (Arg.var p246.1, Arg.imm 31, ())) fun p262 =>
      Expr.let_ (Op.mk (OpCode.shl i32) (Arg.imm 1, Arg.var p262.1, ())) fun p263 =>
      Expr.let_ (Op.mk (OpCode.or i32) (Arg.var ld261, Arg.var p263.1, ())) fun p264 =>
      Expr.store (t := i32) (Arg.var p264.1) (Arg.var p257.1) (
      Expr.jump (J233).1 (Arg.imm true, Arg.var q252.1,
        Arg.var ((q252).2).1, ()))) (Blocks.nil)) fun J265 =>
      Expr.jnz (Arg.var p248.1) (
      Expr.jump (J265).1 (Arg.imm true, Arg.var ((((q228).2).2).2).1, ())) (
      Expr.jump (J265).1 (Arg.var (((q228).2).2).1, Arg.imm true, ()))) (Blocks.nil)) fun J266 =>
      Expr.jnz (Arg.var p248.1) (
      Expr.jump (J266).1 (Arg.imm 1024, ())) (
      Expr.jump (J266).1 (Arg.imm 1040, ()))) (
      Expr.jump (J233).1 (Arg.var ((q228).2).1, Arg.var (((q228).2).2).1,
        Arg.var ((((q228).2).2).2).1, ()))) (
      Expr.group (sig := [[]]) (fun _J267 => Blocks.cons (fun _ =>
        Expr.ret ()) (Blocks.nil)) fun J269 =>
      Expr.jnz (Arg.var ((q228).2).1) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p270 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p270.1, Arg.imm 4, ())) fun p271 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p271.1, ())) fun p272 =>
      Expr.store (t := i32) (Arg.imm 1) (Arg.var p272.1) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p273 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p273.1, Arg.imm 4, ())) fun p274 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p274.1, ())) fun p275 =>
      Expr.store (t := i32) (Arg.imm 1) (Arg.var p275.1) (
      Expr.group (sig := [[]]) (fun _J276 => Blocks.cons (fun _ =>
        Expr.jump (J269).1 ()) (Blocks.nil)) fun J278 =>
      Expr.group (sig := [[]]) (fun _J279 => Blocks.cons (fun _ =>
        Expr.group (sig := [[]]) (fun _J281 => Blocks.cons (fun _ =>
          Expr.jump (J278).1 ()) (Blocks.nil)) fun J283 =>
        Expr.jnz (Arg.var (((q228).2).2).1) (
        Expr.jnz (Arg.var ((((q228).2).2).2).1) (
        Expr.jump (J283).1 ()) (
        Expr.group (sig := [[]]) (fun _J284 => Blocks.cons (fun _ =>
          Expr.jump (J283).1 ()) (Blocks.nil)) fun J286 =>
        Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [.bool]) "kissat_def_certify_unit"
          (Arg.var hp, Arg.var v, Arg.var pl, Arg.imm 0, Arg.var np, Arg.imm 1024, ())
          fun c287 =>
        Expr.jnz (Arg.var c287.1) (
        Expr.jump (J286).1 ()) (
        Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p288 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p288.1, Arg.imm 4, ())) fun p289 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p289.1, ())) fun p290 =>
        Expr.store (t := i32) (Arg.imm 0) (Arg.var p290.1) (
        Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p291 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p291.1, Arg.imm 4, ())) fun p292 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p292.1, ())) fun p293 =>
        Expr.store (t := i32) (Arg.imm 0) (Arg.var p293.1) (
        Expr.jump (J286).1 ()))))) (
        Expr.jump (J283).1 ())) (Blocks.nil)) fun J294 =>
      Expr.jnz (Arg.var (((q228).2).2).1) (
      Expr.jump (J294).1 ()) (
      Expr.jnz (Arg.var ((((q228).2).2).2).1) (
      Expr.group (sig := [[]]) (fun _J295 => Blocks.cons (fun _ =>
        Expr.jump (J278).1 ()) (Blocks.nil)) fun J297 =>
      Expr.call (as := [i64, i32, i32, i32, i32, i32]) (bs := [.bool]) "kissat_def_certify_unit"
        (Arg.var hp, Arg.var v, Arg.var nl, Arg.imm 512, Arg.var nn, Arg.imm 1040, ()) fun c298 =>
      Expr.jnz (Arg.var c298.1) (
      Expr.jump (J297).1 ()) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1056, ())) fun p299 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p299.1, Arg.imm 4, ())) fun p300 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p300.1, ())) fun p301 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p301.1) (
      Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 1057, ())) fun p302 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p302.1, Arg.imm 4, ())) fun p303 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var scr, Arg.var p303.1, ())) fun p304 =>
      Expr.store (t := i32) (Arg.imm 0) (Arg.var p304.1) (
      Expr.jump (J297).1 ())))) (
      Expr.jump (J294).1 ()))))) (
      Expr.jump (J269).1 ()))) (Blocks.nil)) fun J305 =>
      Expr.jump (J305).1 (Arg.imm 0, Arg.imm false, Arg.imm false, Arg.imm false, ())) m_c := by
  intro scr k
  let McSt := BitVec 32 × Bool × Bool × Bool × List (BitVec 32)
  let McInv : McSt → Mem 64 → Prop := fun (ci, _, _, _, sp) m' =>
    ci.toNat ≤ nc.toNat ∧ sp.length = k6Base ∧
    M7bSlabInv Post F F_cur hp h0 vs0 R fuel' tmp exp tmk sp sl_c m'
  refine wp_while_state (α := McSt) (ts := [i32, .bool, .bool, .bool])
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, PUnit.unit))
    (fun st => nc.toNat - st.1.toNat) McInv ?_ ?_
  · intro J_mc hJ_mc
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJ_mc (0#32, false, false, false, scrPre) m_c
          ⟨Nat.zero_le _, hpre_len0, hs_c⟩
  · rintro J_mc ⟨ci_m, any_m, hp_m, hn_m, sp_m⟩ m_m ⟨hci_m, hsp_len, hs_m⟩ hLoop_m
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hci_m_lt : ci_m.toNat < nc.toNat := by bv_omega
          refine wp_join_state (α := Bool × Bool × Bool × List (BitVec 32))
            (ts := [.bool, .bool, .bool])
            (fun st => (st.1, st.2.1, st.2.2.1, PUnit.unit))
            (fun st m1 => st.2.2.2.length = k6Base ∧
              M7bSlabInv Post F F_cur hp h0 vs0 R fuel' tmp exp tmk st.2.2.2 sl_c m1) ?_ ?_
          · rintro J_step ⟨a1, p1, n1, sp1⟩ m1 ⟨hsp1, hs1⟩
            rw [Blocks.get_here]; dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hLoop_m (ci_m + 1#32, a1, p1, n1, sp1) m1 (by bv_omega)
                  ⟨by bv_omega, hsp1, hs1⟩
          · intro J_step hJ_step
            have hs_m' := hs_m
            rcases hs_m' with ⟨_, hk6_c', hsp_len', _, _, _, _, _, _, _, hm_m⟩
            have h2144_lt : 2144 + ci_m.toNat < sl_c.length := by have := hk6_c'.1; omega
            have h2400_lt : 2400 + ci_m.toNat < sl_c.length := by have := hk6_c'.1; omega
            have hsl_c_lt : sl_c.length < 2 ^ 28 := hk6_c'.2.1
            rw [(FC.array_isArray i32 4 rfl).split_mul k sl_c (2144 + ci_m.toNat) h2144_lt,
              du_core_add_const_ptr 2144 ci_m (by omega), cell_i32_eq_bytes] at hm_m
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rw [← cell_i32_eq_bytes, ← du_core_add_const_ptr 2144 ci_m (by omega),
                    ← (FC.array_isArray i32 4 rfl).split_mul k sl_c (2144 + ci_m.toNat)
                      h2144_lt] at hm_m
                  have hdrop2400_idx :
                      (4 * (2400#32 + ci_m).toNat - (4 * (2144 + ci_m.toNat) + 4)) / 4 =
                        255 := by
                    have hsum2400 : (2400#32 + ci_m).toNat = 2400 + ci_m.toNat := by
                      rw [BitVec.toNat_add, show (2400#32 : BitVec 32).toNat = 2400 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    rw [hsum2400]; omega
                  have hdrop2400_lt : 255 < (sl_c.drop (2144 + ci_m.toNat + 1)).length := by
                    rw [List.length_drop]; omega
                  have hdrop2400_eq :
                      (sl_c.drop (2144 + ci_m.toNat + 1))[(4 * (2400#32 + ci_m).toNat -
                        (4 * (2144 + ci_m.toNat) + 4)) / 4] =
                        sl_c[2400 + ci_m.toNat]?.getD 0#32 := by
                    simp only [hdrop2400_idx, List.getElem_drop,
                      show 2144 + ci_m.toNat + 1 + 255 = 2400 + ci_m.toNat by omega]
                    rw [List.getElem?_eq_getElem h2400_lt, Option.getD_some]
                  rw [hdrop2400_eq]
                  let eid := sl_c[2400 + ci_m.toNat]?.getD 0#32
                  refine wp_join_state1 (α := BitVec 32) id
                    (fun mb m1 => (mb = 1024#32 ∨ mb = 1040#32) ∧
                      M7bSlabInv Post F F_cur hp h0 vs0 R fuel' tmp exp tmk sp_m sl_c m1) ?_ ?_
                  · intro J_mb mb m1 ⟨hmb, hs_1⟩
                    rw [Blocks.get_here]; dsimp only
                    refine wp_join_state (α := Bool × Bool) (ts := [.bool, .bool])
                      (fun st => (st.1, st.2, PUnit.unit))
                      (fun _ m2 =>
                        M7bSlabInv Post F F_cur hp h0 vs0 R fuel' tmp exp tmk sp_m sl_c m2) ?_ ?_
                    · rintro J_pn ⟨hp', hn'⟩ m2 hs_2
                      rw [Blocks.get_here]; dsimp only
                      have hs_2' := hs_2
                      rcases hs_2 with ⟨_, _, _, _, _, _, _, _, _, _, hm_2⟩
                      have hwidx := du_core_mark_widx eid mb hmb
                      let widx := mb + ((eid &&& 1023#32) >>> 5)
                      have hw_len : widx.toNat < sp_m.length := by
                        rw [hsp_len]; exact hwidx.2
                      dsimp only [id]
                      rw [(FC.array_isArray i32 4 rfl).split_mul h0.scratch_buf sp_m widx.toNat
                        hw_len, du_core_zext_ptr widx, cell_i32_eq_bytes] at hm_2
                      dsimp only [widx, eid] at hm_2
                      dsimp only [scr]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          let oldv := sp_m[widx.toNat]?.getD 0#32
                          let bit := 1#32 <<< (eid &&& 1023#32 &&& 31#32)
                          have holdv : sp_m[widx.toNat] = sp_m[widx.toNat]?.getD 0#32 := by
                            rw [List.getElem?_eq_getElem hw_len, Option.getD_some]
                          have hsh_lt : (eid &&& 1023#32 &&& 31#32).toNat < 32 := by
                            rw [BitVec.toNat_and,
                              show (31#32 : BitVec 32).toNat = 2 ^ 5 - 1 by decide,
                              Nat.and_two_pow_sub_one_eq_mod]
                            exact Nat.mod_lt _ (by decide)
                          have hsh_eq :
                              (1#32 : BitVec 32) <<< (eid &&& 1023#32 &&& 31#32) =
                                1#32 <<< ((eid &&& 1023#32 &&& 31#32).toNat % 32) := by
                            rw [Nat.mod_eq_of_lt hsh_lt]; rfl
                          dsimp only [widx, eid] at holdv hsh_eq
                          refine hJ_step (true, hp', hn', sp_m.set widx.toNat (oldv ||| bit)) _
                            ⟨by rw [List.length_set]; exact hsp_len,
                             m7b_mark_core_step hPost hF hl ⟨m2, hs_2'⟩ hmb (by
                              dsimp only
                              rw [(FC.array_isArray i32 4 rfl).split_replace_mul h0.scratch_buf
                                sp_m _ widx.toNat hw_len, du_core_zext_ptr widx,
                                cell_i32_eq_bytes]
                              dsimp only [widx, eid]
                              rw [← holdv, hsh_eq]
                              framecalc)⟩
                    · intro J_pn hJ_pn
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact hJ_pn (true, hn_m) _ hs_1
                        · ftactic => exact hJ_pn (hp_m, true) _ hs_1
                  · intro J_mb hJ_mb
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact ⟨Or.inl rfl, hs_m⟩
                      · ftactic => exact ⟨Or.inr rfl, hs_m⟩
              · ftactic =>
                  rw [← cell_i32_eq_bytes, ← du_core_add_const_ptr 2144 ci_m (by omega),
                    ← (FC.array_isArray i32 4 rfl).split_mul k sl_c (2144 + ci_m.toNat)
                      h2144_lt] at hm_m
                  sym =>
                    fsteps_nogrp
                    ftactic => exact hJ_step (any_m, hp_m, hn_m, sp_m) _ ⟨hsp_len, hs_m⟩
      · ftactic =>
          exact m7b_cert_tail_wp hE hPost hF hΓ_cu hb hl hv hcap
            hpl_lt hnl_lt hnp hnn hent_p hent_n hs_m hQ

end LeanQbe.T.Examples.Kissat.Proofs.Definition
