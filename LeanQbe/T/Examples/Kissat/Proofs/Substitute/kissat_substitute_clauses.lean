/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Examples.Kissat.Spec.Substitute
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteArHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.RewriteArLoops
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas

/-! # Canonical WP Soundness Proof for `kissat_substitute_clauses` -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Src.Substitute
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 0. Separation, `RaScanMem0` Projections & BitVec Micro-Kit -/

section Sep
variable {A A' B B' C R : Mem 64 → Prop} {m : Mem 64} {G : Prop} {P : Mem 64 → Prop}
private theorem sep_ar (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rw [← sep_assoc]; exact h
private theorem sep_al (h : (A ⋆ (B ⋆ C)) m) : ((A ⋆ B) ⋆ C) m := by rw [sep_assoc]; exact h
private theorem sep_rot2 (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem ex_l (h : ∃ R, ((A ⋆ B) ⋆ R) m) : ∃ R, (A ⋆ R) m :=
  let ⟨R, h⟩ := h; ⟨B ⋆ R, sep_ar h⟩
private theorem ex_l2 (h : ∃ R, (((A ⋆ B) ⋆ C) ⋆ R) m) : ∃ R, (A ⋆ R) m := ex_l (ex_l h)
private theorem ex_r (h : ∃ R, ((A ⋆ B) ⋆ R) m) : ∃ R, (B ⋆ R) m :=
  let ⟨R, h⟩ := h; ⟨A ⋆ R, sep_ar (sep_comm A B ▸ h)⟩
private theorem sep_l_upd (f : ∀ {R}, (A ⋆ R) m → (∀ m', (A' ⋆ R) m' → P m') → G)
    (h : ((A ⋆ B) ⋆ R) m) (hk : ∀ m', ((A' ⋆ B) ⋆ R) m' → P m') : G :=
  f (sep_ar h) fun m' hm' => hk m' (sep_al hm')
private theorem sep_r_upd (f : ∀ {R}, (B ⋆ R) m → (∀ m', (B' ⋆ R) m' → P m') → G)
    (h : ((A ⋆ B) ⋆ R) m) (hk : ∀ m', ((A ⋆ B') ⋆ R) m' → P m') : G :=
  f (sep_ar (sep_comm A B ▸ h)) fun m' hm' => hk m' (sep_comm B' A ▸ sep_al hm')
end Sep

section MemProj
variable {F : SubstExtraFrame} {hp : BitVec 64} {h h0 h_out h1 : FullHdr}
variable {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
private def updTmk (vs : ArrVals) (x : List (BitVec 32)) : ArrVals := { vs with tarjan_mark := x }
private def updSb (vs : ArrVals) (x : List (BitVec 32)) : ArrVals := { vs with scratch_buf := x }
private theorem updTmk_self : updTmk vs vs.tarjan_mark = vs := by cases vs; rfl
private theorem updSb_self : updSb vs vs.scratch_buf = vs := by cases vs; rfl
private def RaSubMem (F : SubstExtraFrame) (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (SubstMem hp h substClausesArrs vs ⋆ F hp h ⋆ (array64 (hp - 2304#64) ext ⋆ R)) m
private def RaMem0 (F : SubstExtraFrame) (hp : BitVec 64) (h0 h_out h1 : FullHdr)
    (vs : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  RaScanMem0 F hp h0 h_out h1 vs R m
private theorem ra0_open (hF : SubstExtraFrameOk F) (hfr : DenseHdrFrame h0 h_out)
    (hm : RaSubMem F hp h_out ext vs R m) :
    RaMem0 F hp h0 h_out h_out vs (array64 (hp - 2304#64) ext ⋆ R) m :=
  ra_open_mem0 hF hfr (raHdrEq_refl h_out) hm
private theorem ra0_close (hF : SubstExtraFrameOk F) (hfr : DenseHdrFrame h0 h_out)
    (hm : RaMem0 F hp h0 h_out h_out vs (array64 (hp - 2304#64) ext ⋆ R) m) :
    RaSubMem F hp h_out ext vs R m :=
  ra_close_mem0 hF hfr (raHdrEq_refl h_out) hm
private theorem ra0_hdr (hm : RaMem0 F hp h0 h_out h1 vs R m) :
    ∃ R', (Eq (h1.At hp) ⋆ R') m := ex_l2 (ex_l2 (ex_l2 (ex_l2 (ex_l2 ⟨R, hm⟩))))
private theorem ra0_ar (hm : RaMem0 F hp h0 h_out h1 vs R m) :
    ∃ R', (array (t := i32) h0.arena vs.arena ⋆ R') m :=
  ex_r (ex_l (ex_l2 (ex_l2 (ex_l2 (ex_l2 ⟨R, hm⟩)))))
private theorem ra0_rp (hm : RaMem0 F hp h0 h_out h1 vs R m) :
    ∃ R', (array (t := i32) h0.repr vs.repr ⋆ R') m := ex_r (ex_l2 (ex_l2 (ex_l2 (ex_l2 ⟨R, hm⟩))))
private theorem ra0_va (hm : RaMem0 F hp h0 h_out h1 vs R m) :
    ∃ R', (array (t := i8) h0.values vs.values ⋆ R') m := ex_r (ex_l2 (ex_l2 (ex_l2 ⟨R, hm⟩)))
private theorem ra0_ws1 (hm : RaMem0 F hp h0 h_out h1 vs R m) :
    ∃ R', (array (t := i32) h0.work_stk1 vs.work_stk1 ⋆ R') m := ex_r (ex_l (ex_l2 (ex_l2 ⟨R, hm⟩)))
private theorem ra0_upd_tmk {tmk' : List (BitVec 32)} {G : Prop} {P : Mem 64 → Prop}
    (hm : RaMem0 F hp h0 h_out h1 vs R m)
    (step : ∀ {R'}, (array (t := i32) h0.tarjan_mark vs.tarjan_mark ⋆ R') m →
      (∀ m', (array (t := i32) h0.tarjan_mark tmk' ⋆ R') m' → P m') → G)
    (hk : ∀ m', RaMem0 F hp h0 h_out h1 (updTmk vs tmk') R m' → P m') : G :=
  sep_l_upd (sep_l_upd (sep_l_upd (sep_l_upd (sep_r_upd step)))) hm fun m' hm' =>
    hk m' (by dsimp only [RaMem0, RaScanMem0, updTmk] at hm' ⊢; rw [ra_scanRest_eq]; exact hm')
private theorem ra0_upd_sb {sb' : List (BitVec 32)} {G : Prop} {P : Mem 64 → Prop}
    (hm : RaMem0 F hp h0 h_out h1 vs R m)
    (step : ∀ {R'}, (array (t := i32) h0.scratch_buf vs.scratch_buf ⋆ R') m →
      (∀ m', (array (t := i32) h0.scratch_buf sb' ⋆ R') m' → P m') → G)
    (hk : ∀ m', RaMem0 F hp h0 h_out h1 (updSb vs sb') R m' → P m') : G :=
  sep_l_upd (sep_l_upd (sep_r_upd step)) hm fun m' hm' =>
    hk m' (by dsimp only [RaMem0, RaScanMem0, updSb] at hm' ⊢; rw [ra_scanRest_eq]; exact hm')
private theorem ra_m6_hdr (hm : (SubstM6Mem hp h ext substClausesArrs vs ⋆ F hp h ⋆ R) m) :
    ∃ R', (Eq (h.At hp) ⋆ R') m := ex_l (ex_l2 ⟨R, hm⟩)
private theorem ra_m6_focus (hm : (SubstM6Mem hp h ext substClausesArrs vs ⋆ F hp h ⋆ R) m) :
    RaSubMem F hp h ext vs R m :=
  sep_al (sep_al (sep_mono_r (fun _ => sep_mono_r (fun _ => sep_rot2))
    (sep_mono_r (fun _ => sep_rot2) (sep_ar (sep_ar (sep_ar hm))))))
private theorem ra_m6_unfocus (hm : RaSubMem F hp h ext vs R m) :
    (SubstM6Mem hp h ext substClausesArrs vs ⋆ F hp h ⋆ R) m :=
  sep_al (sep_al (sep_al (sep_mono_r (fun _ => sep_rot2)
    (sep_mono_r (fun _ => sep_mono_r (fun _ => sep_rot2)) (sep_ar (sep_ar hm))))))
end MemProj

private theorem ra_add1_u32_lt {x y : BitVec 32} (h : x.toNat < y.toNat) :
    (x + 1#32).toNat = x.toNat + 1 :=
  Common.bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) y.isLt)
private theorem ra_sub_succ_lt {n a : Nat} (h : a < n) : n - (a + 1) < n - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem ra_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (4 * n) := by rw [← hn, Common.bv64_mul4_eq]
private theorem ra_addr1_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (1 * idx.toNat) := by
  rw [Nat.one_mul]; congr 1
  exact BitVec.eq_of_toNat_eq (by
    rw [bv32_setWidth64_toNat, bv64_ofNat_toNat (Nat.lt_trans idx.isLt (by decide))])

/-! ## 1. AST Abbreviations & `FC.Head` Micro-Kit -/

private abbrev let1 {t u : Ty} (c : OpCode [t] [u]) (a : Arg Val t)
    (k : Val u → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (raOp1 c a) fun r => k r.fst
private abbrev let2 {t u : Ty} (c : OpCode [t, t] [u]) (a b : Arg Val t)
    (k : Val u → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  .let_ (raOp2 c a b) fun r => k r.fst
private abbrev grp {s : List Ty} (b : Tup Cont [s] → Tup Val s → Expr Val Cont [.bool])
    (e : Tup Cont [s] → Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [s]) (fun Js => Blocks.cons (b Js) Blocks.nil) e
private abbrev ld64 (hp : BitVec 64) (off : Nat) (k : BitVec 64 → Expr Val Cont [.bool]) :=
  let2 (.add i64) (.var hp) (.imm (BitVec.ofNat 64 off)) fun p => .load i64 (.var p) k
private abbrev st64 (hp : BitVec 64) (off : Nat) (v : Arg Val i64) (k : Expr Val Cont [.bool]) :=
  let2 (.add i64) (.var hp) (.imm (BitVec.ofNat 64 off)) fun p => .store (t := i64) v (.var p) k
private abbrev ldAr32 (base idx : BitVec 64) (k : BitVec 32 → Expr Val Cont [.bool]) :=
  let2 (.mul i64) (.var idx) (.imm 4#64) fun o =>
  let2 (.add i64) (.var base) (.var o) fun p => .load i32 (.var p) k
private abbrev ldAr32Off3 (base p : BitVec 64) (k : BitVec 32)
    (cont : BitVec 32 → Expr Val Cont [.bool]) :=
  let2 (.add i64) (.var p) (.imm 3#64) fun p1 =>
  let1 (.zext 32 64) (.var k) fun p2 =>
  let2 (.add i64) (.var p1) (.var p2) fun p3 => ldAr32 base p3 cont
private abbrev ldAr8u (base : BitVec 64) (idx : BitVec 32) (k : BitVec 8 → Expr Val Cont [.bool]) :=
  let1 (.zext 32 64) (.var idx) fun z =>
  let2 (.add i64) (.var base) (.var z) fun p => .load i8 (.var p) k
private abbrev cmpJnz {n : Nat} (op : CmpOp) (a b : Arg Val (.bits n))
    (e₁ e₂ : Expr Val Cont [.bool]) :=
  let2 (.cmp op (.bits n) .bool rfl) a b fun c => .jnz (.var c) e₁ e₂
private abbrev i8Cmp0 (op : CmpOp) (x : BitVec 8) (e₁ e₂ : Expr Val Cont [.bool]) :=
  let1 (.trunc 32 8) (.imm 0#32) fun z => let1 (.sext 8 32) (.var x) fun sx =>
  let1 (.sext 8 32) (.var z) fun sz => cmpJnz op (.var sx) (.var sz) e₁ e₂
private abbrev sextShl1 (x : BitVec 64) (k : Tup Val [i64] → Expr Val Cont [.bool]) :=
  let1 (.sext 32 64) (.imm 1#32) fun s => .let_ (raOp2 (.shl i64) (.var x) (.var s)) k
private abbrev chgScanAst (ar rp va p nlits : BitVec 64) (sz : BitVec 32) (J : Cont [.bool, i32]) :=
  grp (s := [i32]) (fun Js pk => cmpJnz .ult (.var pk.fst) (.var sz)
    (ldAr32Off3 ar p pk.fst fun ld =>
      grp (s := []) (fun _ _ => let2 (.add i32) (.var pk.fst) (.imm 1#32) fun p1 =>
        .jump Js.fst (.var p1, ()))
      (fun Js2 => let1 (.zext 32 64) (.var ld) fun z => cmpJnz .ult (.var z) (.var nlits)
        (let1 (.zext 32 64) (.var ld) fun z2 => ldAr32 rp z2 fun ld1 =>
          cmpJnz .ne (.var ld1) (.var ld) (.jump J (.imm true, .var pk.fst, ()))
            (ldAr8u va ld fun lv => i8Cmp0 .ne lv
              (.jump J (.imm true, .var pk.fst, ())) (.jump Js2.fst ())))
        (.jump Js2.fst ())))
    (.jump J (.imm false, .var pk.fst, ()))) (fun Js => .jump Js.fst (.imm 0#32, ()))
private abbrev saveOrigAst (ar sb sc p : BitVec 64) (hdr sz k_init : BitVec 32)
    (k_after : Tup Val [.bool] → Expr Val Cont [.bool]) :=
  grp (s := [.bool]) (fun _ p35 =>
    grp (s := [i32]) (fun _ _ => k_after p35) (fun Js3 => .jnz (.var p35.fst)
      (grp (s := [i32]) (fun Js4 kc => cmpJnz .ult (.var kc.fst) (.var sz)
        (let1 (.zext 32 64) (.var kc.fst) fun z => let2 (.mul i64) (.var z) (.imm 4#64) fun o =>
         let2 (.add i64) (.var sb) (.var o) fun dst => ldAr32Off3 ar p kc.fst fun ld =>
         .store (t := i32) (.var ld) (.var dst)
           (let2 (.add i32) (.var kc.fst) (.imm 1#32) fun k1 => .jump Js4.fst (.var k1, ())))
        (.jump Js3.fst (.var kc.fst, ()))) (fun Js => .jump Js.fst (.imm 0#32, ())))
      (.jump Js3.fst (.var k_init, ()))))
  (fun Js => let2 (.and i32) (.var hdr) (.imm 4194304#32) fun p1 => cmpJnz .eq (.var p1) (.imm 0#32)
    (let1 (.zext 32 64) (.var sz) fun p3 => cmpJnz .ule (.var p3) (.var sc)
      (.jump Js.fst (.imm true, ())) (.jump Js.fst (.imm false, ())))
    (.jump Js.fst (.imm false, ())))

section HeadKit
variable {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}

private theorem ra_wp_call {ps rets : List Ty} {f : String} {args : Tup (Arg Val) ps}
    {vs : Tup Val ps} {k : Tup Val rets → Expr Val Cont [.bool]} {S : Spec ps rets}
    (hf : Γ.Has f S) (hvs : vals args = vs)
    (hcall : S vs m (fun r m' => wp Γ Q X (k r) m') X) : wp Γ Q X (.call f args k) m :=
  head_wp_call hvs (hf vs m _ X hcall)

private theorem ra_ld_hdr {h : FullHdr} {hp : BitVec 64} {off : Nat} {val : BitVec 64}
    {k : BitVec 64 → Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : ∃ R, (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) : wp Γ Q X (ld64 hp off k) m := by
  rcases hm with ⟨R, hm⟩; refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk

private theorem ra_st_hdr {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') : wp Γ Q X (st64 hp off v k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem ra_ld_ar32 {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {k : BitVec 32 → Expr Val Cont [.bool]} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : ∃ R, (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (ldAr32 base idx k) m :=
  Exists.elim hm fun _ h => head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ra_addr4 hn) hlt h hk
private theorem ra_ld_ar32_off3 {base p : BitVec 64} {idx : BitVec 32} {xs : List (BitVec 32)}
    {k : BitVec 32 → Expr Val Cont [.bool]} (hlt : p.toNat + 3 + idx.toNat < xs.length)
    (h64 : xs.length < 2 ^ 64) (hm : ∃ R, (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[p.toNat + 3 + idx.toNat]'hlt)) m) :
    wp Γ Q X (ldAr32Off3 base p idx k) m :=
  head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    ra_ld_ar32 (bv64_add3_zext_toNat (Nat.lt_trans hlt h64)) hlt hm hk
private theorem ra_ld_ar8_cmp0 {op : CmpOp} {base : BitVec 64} {idx : BitVec 32}
    {xs : List (BitVec 8)} {e₁ e₂ : Expr Val Cont [.bool]} (hlt : idx.toNat < xs.length)
    (hm : ∃ R, (array (t := i8) base xs ⋆ R) m)
    (hT : op.evalBits (BitVec.signExtend 32 (xs[idx.toNat]'hlt)) 0#32 = true → wp Γ Q X e₁ m)
    (hF : op.evalBits (BitVec.signExtend 32 (xs[idx.toNat]'hlt)) 0#32 = false → wp Γ Q X e₂ m) :
    wp Γ Q X (ldAr8u base idx fun v => i8Cmp0 op v e₁ e₂) m :=
  Exists.elim hm fun _ h => head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    wp_load_array (t := i8) (by decide) (ra_addr1_u32 base idx) hlt h <|
    head_wp_trunc_lit (by decide) rfl <| head_wp_sext rfl (by decide) <|
    head_wp_sext_lit (by decide) rfl <| head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl hT hF
private theorem ra_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (cmpJnz .ult a b e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem ra_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (cmpJnz .ne a b e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem ra_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [.bool]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (cmpJnz .eq a b e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem ra_ld_hdr_ult {h : FullHdr} {hp lhs : BitVec 64} {off : Nat} {val : BitVec 64}
    {e₁ e₂ : Expr Val Cont [.bool]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : ∃ R, (Eq (h.At hp) ⋆ R) m)
    (hT : lhs.toNat < val.toNat → wp Γ Q X e₁ m) (hF : val.toNat ≤ lhs.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (ld64 hp off fun v => cmpJnz .ult (.var lhs) (.var v) e₁ e₂) m :=
  ra_ld_hdr hoff hslice hm (ra_jnz_ult rfl rfl hT hF)
end HeadKit

/-! ## 2. Unified Postcondition, Final & Emit-Units Pure Invariants -/

private def RaPost (F : SubstExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (ext : List (BitVec 64)) (vs0 : ArrVals)
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
    M6Geom hp ext' → M6ExtW2aRel ext ext' → DenseHdrFrame h0 h' → SubstHdrBounds h' →
    ArrLensOk h' substClausesArrs vs' → SubstRewriteInvW F0 F_cur h' vs' →
    DenseWatchLargeOk (h'.set_oom 1#64) vs' → h'.fuel.toNat ≤ h0.fuel.toNat →
    h'.arena_len = h0.arena_len → h'.first_reducible = h0.first_reducible →
    arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
    ReprEquiv F_cur h'.cur_vars.toNat vs'.repr → (ok = false → F0.Unsat) →
    RaNoLargePres h0 h' vs0 vs' → vs'.glue_used[23]? = vs0.glue_used[23]? →
    (SubstM6Mem hp h' ext' substClausesArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m'

private def RaFinalPure (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 h' : FullHdr) (ext ext' : List (BitVec 64)) (vs0 vs' : ArrVals) : Prop :=
  M6Geom hp ext' ∧ M6ExtW2aRel ext ext' ∧ DenseHdrFrame h0 h' ∧ SubstHdrBounds h' ∧
  ArrLensOk h' substClausesArrs vs' ∧ SubstRewriteInvW F0 F_cur h' vs' ∧
  DenseWatchLargeOk (h'.set_oom 1#64) vs' ∧ h'.fuel.toNat ≤ h0.fuel.toNat ∧
  h'.arena_len = h0.arena_len ∧ h'.first_reducible = h0.first_reducible ∧
  arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
  vs'.repr = vs0.repr ∧ RaNoLargePres h0 h' vs0 vs' ∧ vs'.glue_used[23]? = vs0.glue_used[23]?

private def RaEmitPure (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 h : FullHdr) (ext : List (BitVec 64)) (vs0 vs : ArrVals) (un : Nat) : Prop :=
  RaFinalPure F0 F_cur hp h0 h ext ext vs0 vs ∧
  un ≤ 2 * h.max_vars.toNat ∧ UnitsSoundInv F_cur h.cur_vars.toNat vs.work_stk1 un

section PureInv
variable {F : SubstExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
variable {h0 h' h7 h8 : FullHdr} {ext ext' : List (BitVec 64)} {vs0 vs' vs7 vs8 : ArrVals}
variable {R : Mem 64 → Prop} {Q : Post [.bool]}

private theorem ra_q_of_final {ok : Bool} {m' : Mem 64}
    (hf : RaFinalPure F0 F_cur hp h0 h' ext ext' vs0 vs')
    (hrepr0 : ReprEquiv F_cur h0.cur_vars.toNat vs0.repr) (hfail : ok = false → F0.Unsat)
    (hm' : (SubstM6Mem hp h' ext' substClausesArrs vs' ⋆ F hp h' ⋆ R) m')
    (hQ : RaPost F F0 F_cur hp h0 ext vs0 R Q) : Q (ok, ()) m' := by
  rcases hf with ⟨hg, hr, hfr, hb, hlen, hinv, hwat, hfl, hal, hfrd, hrefs, hrp, hnol, hgu⟩
  exact hQ ok h' ext' vs' m' hg hr hfr hb hlen hinv hwat hfl hal hfrd hrefs
    (by rw [hfr.cur_vars, hrp]; exact hrepr0) hfail hnol hgu hm'

private theorem ra_emit_after_unit {un : Nat}
    (he : RaEmitPure F0 F_cur hp h0 h7 ext vs0 vs7 un)
    (hfr8 : DenseHdrFrame h7 h8) (hb8 : SubstHdrBounds h8)
    (hlen8 : ArrLensOk h8 substClausesArrs vs8) (hw8 : CoreWitnessInv F0 F_cur h8 vs8)
    (hwat_o8 : DenseWatchLargeOk (h8.set_oom 1#64) vs8)
    (hl08 : h8.cur_level = 0#64) (hdm8 : h8.dense_mode = 0#64) (hfl8 : h8.fuel = h7.fuel)
    (hal8 : h8.arena_len = h7.arena_len) (hfrd8 : h8.first_reducible = h7.first_reducible)
    (har8 : vs8.arena = vs7.arena)
    (hpres8 : ∀ a ∈ substClausesArrs, a ∉ Spec.Clause.assignUnitArrs → vs8 a = vs7 a) :
    RaEmitPure F0 F_cur hp h0 h8 ext vs0 vs8 un := by
  rcases he with ⟨⟨hg, hr, hfr7, _, _, hinv7, _, hfl7, hal7, hfrd7, hrefs7, hrp7, hnol7, hgu7⟩,
    hun7, hustk7⟩
  have hcv78 : h8.cur_vars = h7.cur_vars := hfr8.cur_vars
  have hmv78 : h8.max_vars = h7.max_vars := congrArg FullHdrCfg.max_vars hfr8.cfg
  have hws1_8 : vs8.work_stk1 = vs7.work_stk1 := hpres8 .work_stk1 (by decide) (by decide)
  have hlm8 : vs8.lit_mark = vs7.lit_mark := hpres8 .lit_mark (by decide) (by decide)
  have hinv8 : SubstRewriteInvW F0 F_cur h8 vs8 :=
    ⟨⟨hw8, hl08, by rw [hal8, har8]; exact hinv7.core.arena_nodup, hdm8⟩,
     fun x hx => by rw [hlm8]; exact hinv7.lit_mark_zero x (hmv78 ▸ hx)⟩
  have hnol78 := raNoLargePres_congr_wv_ws (raNoLargePres_refl h7 vs7) hcv78
    (hpres8 .watch_vec (by decide) (by decide)) (hpres8 .watch_stk (by decide) (by decide))
  exact ⟨⟨hg, hr, DenseHdrFrame.trans hfr7 hfr8, hb8, hlen8, hinv8, hwat_o8,
    hfl8.symm ▸ hfl7, hal8.trans hal7, hfrd8.trans hfrd7, by rw [hal8, har8]; exact hrefs7,
    (hpres8 .repr (by decide) (by decide)).trans hrp7, raNoLargePres_trans hnol7 hnol78,
    (congrArg (·[23]?) (hpres8 .glue_used (by decide) (by decide))).trans hgu7⟩,
    hmv78.symm ▸ hun7, hws1_8.symm ▸ hcv78.symm ▸ hustk7⟩

private theorem ra_emit_neg_unsat {u : BitVec 32}
    (hf : RaFinalPure F0 F_cur hp h0 h7 ext ext vs0 vs7)
    (hu_lt7 : u.toNat < 2 * h7.cur_vars.toNat) (hu_va : u.toNat < vs7.values.length)
    (hu_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [u.toNat]))
    (hneg_bv : BitVec.slt (BitVec.signExtend 32 (vs7.values[u.toNat]'hu_va)) 0#32 = true) :
    F0.Unsat ∧ RaFinalPure F0 F_cur hp h0 (h7.set_inconsistent 1#64) ext ext vs0 vs7 := by
  rcases hf with ⟨hg, hr, hfr7, hb7, hlen7, hinv7, hwat7, hfl7, hal7, hfrd7, hrefs7, hrp7, hnol7,
    hgu7⟩
  have hdom := hinv7.core.witness.vals_domain u.toNat hu_lt7
  rw [List.getElem?_eq_getElem hu_va, Option.getD_some] at hdom
  have hv_ff : vs7.values[u.toNat]?.getD 0#8 = 0xFF#8 := by
    rw [List.getElem?_eq_getElem hu_va, Option.getD_some]
    rcases hdom with h | h | h
    · rw [h] at hneg_bv; cases hneg_bv
    · rw [h] at hneg_bv; cases hneg_bv
    · exact h
  have hnl_lt := litNeg_lt_two_mul hu_lt7
  have hnl_pos := (hinv7.core.witness.vals_neg_iff u.toNat hu_lt7).mp hv_ff
  have hnl_lvl : (vs7.level[litNeg u.toNat / 2]?.getD 0#32).toNat = 0 := by
    have hle := hinv7.core.witness.vals_lvl_le (litNeg u.toNat) hnl_lt hnl_pos
    rw [hinv7.core.cur_level_zero] at hle; exact Nat.le_zero.mp hle
  have hnl_ent := hinv7.core.witness.vals_level0_sound (litNeg u.toNat) hnl_lt hnl_pos hnl_lvl
  have hunsat_cur : (cnfOfClauses F_cur).Unsat := by
    rw [CNF.unsat_iff_not_sat]; intro σ hσ
    have h1 := (sat_cnfClause_singleton σ u.toNat).mp (CNF.entails_clause_def.mp hu_ent σ hσ)
    have h2 := (sat_cnfClause_singleton σ (litNeg u.toNat)).mp
      (CNF.entails_clause_def.mp hnl_ent σ hσ)
    rw [litVar_litNeg, litSign_litNeg, ← h1] at h2
    cases h : σ (litVar u.toNat) <;> rw [h] at h2 <;> cases h2
  have hfr_i : DenseHdrFrame h7 (h7.set_inconsistent 1#64) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hinv7.core.witness.ext_sound.2 hunsat_cur,
    ⟨hg, hr, DenseHdrFrame.trans hfr7 hfr_i, substHdrBounds_of_denseFrame hfr_i { hb7.dense with }
      hb7, fun a ha => (expectedArrLen_congr_hdr (h := h7) (h' := h7.set_inconsistent 1#64)
        rfl a).symm ▸ hlen7 a ha,
     { core := ⟨{ hinv7.core.witness with inconsistent_sound := fun _ => hunsat_cur },
         hinv7.core.cur_level_zero, hinv7.core.arena_nodup, hinv7.core.dense_zero⟩
       lit_mark_zero := hinv7.lit_mark_zero },
     denseWatchLargeOk_set_oom_congr hwat7 rfl rfl rfl rfl rfl, hfl7, hal7, hfrd7, hrefs7, hrp7,
     raNoLargePres_trans hnol7 (raNoLargePres_congr_wv_ws (raNoLargePres_refl h7 vs7) rfl rfl rfl),
     hgu7⟩⟩
end PureInv

/-! ## 3. Loop, Epilogue, Prologue & Outer-Loop WP Helpers -/

section Loops
variable {F : SubstExtraFrame} {Γ : Env} {Q : Post [.bool]} {X : XPost}
variable {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
variable {h0 h_out : FullHdr} {ext : List (BitVec 64)} {vs0 vs_out : ArrVals} {R : Mem 64 → Prop}

private theorem ra_clear_tmk_loop (hF : SubstExtraFrameOk F) {un : BitVec 64} {p : Nat}
    {ml : Mem 64} {k_cont : Expr Val Cont [.bool]}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p un.toNat)
    (hml : RaSubMem F hp h_out ext vs_out R ml)
    (hCont : ∀ tmk' mk, tmk'.length = 2 * h_out.max_vars.toNat →
      RaSubMem F hp h_out ext (updTmk vs_out tmk') R mk → wp Γ Q X k_cont mk) :
    wp Γ Q X (grp (s := [i64]) (fun Js pk => cmpJnz .ult (.var pk.fst) (.var un)
      (ldAr32 h0.work_stk1 pk.fst fun ld => let2 (.lshr i32) (.var ld) (.imm 1#32) fun p3 =>
        let1 (.zext 32 64) (.var p3) fun p4 => let2 (.mul i64) (.var p4) (.imm 4#64) fun o =>
        let2 (.add i64) (.var h0.tarjan_mark) (.var o) fun dst =>
        .store (t := i32) (.imm 0#32) (.var dst)
          (let2 (.add i64) (.var pk.fst) (.imm 1#64) fun p7 => .jump Js.fst (.var p7, ())))
      k_cont) (fun Js => .jump Js.fst (.imm 0#64, ()))) ml := by
  have hml0 := ra0_open hF ho.fr hml
  refine wp_while_state1 (α := BitVec 64 × List (BitVec 32)) (t := i64)
    (fun st => st.1) (fun st => un.toNat - st.1.toNat)
    (fun st mk => st.2.length = 2 * h_out.max_vars.toNat ∧ st.1.toNat ≤ un.toNat ∧
      RaMem0 F hp h0 h_out h_out (updTmk vs_out st.2) (array64 (hp - 2304#64) ext ⋆ R) mk) ?_ ?_
  · intro _ hJt; exact head_wp_jump rfl rfl (hJt (0#64, vs_out.tarjan_mark) ml
      ⟨ho.len .tarjan_mark (by decide), Nat.zero_le _, updTmk_self.symm ▸ hml0⟩)
  · rintro _ ⟨k1, tmk'⟩ mk ⟨htmk'_len, _, hmk⟩ hJt; dsimp only [Blocks.get]
    refine ra_jnz_ult rfl rfl (fun hk1_lt => ?_) (fun _ =>
      hCont tmk' mk htmk'_len (ra0_close hF ho.fr hmk))
    have hk1_ws1 : k1.toNat < vs_out.work_stk1.length :=
      (ho.len .work_stk1 (by decide)).symm ▸ Nat.lt_of_lt_of_le hk1_lt ho.un_le
    let u := vs_out.work_stk1[k1.toNat]'hk1_ws1
    have hu_lt : u.toNat < 2 * h_out.cur_vars.toNat := by
      have h1 := (ho.ustk_ok k1.toNat hk1_lt).1
      rwa [List.getElem?_eq_getElem hk1_ws1, Option.getD_some] at h1
    have hu_tmk : u.toNat / 2 < tmk'.length := htmk'_len.symm ▸
      Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul hu_lt)
        (Nat.le_trans ho.hb.dense.cur_vars_le (Nat.le_mul_of_pos_left _ (by decide)))
    have hk1_1 : (k1 + 1#64).toNat = k1.toNat + 1 := bv64_add1_toNat_lt hk1_lt
    have hmk_ws1 := ra0_ws1 hmk
    exact ra_ld_ar32 rfl hk1_ws1 hmk_ws1 <|
      head_wp_lshr_imm (c := 1) rfl (by decide) <| head_wp_zext rfl (by decide) <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
      ra0_upd_tmk hmk (fun hm' hk => wp_store_array (t := i32) (by decide)
        (ra_addr4 (by dsimp only [Arg.val]; rw [bv32_setWidth64_toNat, bv32_shr1_toNat]))
        hu_tmk hm' hk) fun mk' hmk' =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hJt (k1 + 1#64, tmk'.set (u.toNat / 2) 0#32) mk' (hk1_1 ▸ ra_sub_succ_lt hk1_lt)
          ⟨List.length_set.trans htmk'_len, hk1_1 ▸ Nat.succ_le_of_lt hk1_lt, hmk'⟩

private theorem ra_emit_units_loop (hF : SubstExtraFrameOk F)
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substClausesArrs F))
    {un : BitVec 64} {p : Nat} {tmk' : List (BitVec 32)} {mk : Mem 64}
    {k_cont : Expr Val Cont [.bool]}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p un.toNat)
    (hrepr0 : ReprEquiv F_cur h0.cur_vars.toNat vs0.repr)
    (htmk'_len : tmk'.length = 2 * h_out.max_vars.toNat) (hm_ext : M6Geom hp ext)
    (hmk : RaSubMem F hp h_out ext (updTmk vs_out tmk') R mk)
    (hQ : RaPost F F0 F_cur hp h0 ext vs0 R Q)
    (hCont : ∀ h7 vs7 me, RaFinalPure F0 F_cur hp h0 h7 ext ext vs0 vs7 →
      RaSubMem F hp h7 ext vs7 R me → wp Γ Q X k_cont me) :
    wp Γ Q X (grp (s := [i64]) (fun Js pk => cmpJnz .ult (.var pk.fst) (.var un)
      (ldAr32 h0.work_stk1 pk.fst fun ld => ldAr8u h0.values ld fun lv => i8Cmp0 .slt lv
        (st64 hp 1024 (.imm 1#64) (.ret (.imm false, ())))
        (grp (s := []) (fun _ _ => let2 (.add i64) (.var pk.fst) (.imm 1#64) fun p1 =>
          .jump Js.fst (.var p1, ()))
        (fun Js1 => ldAr8u h0.values ld fun lv2 => i8Cmp0 .eq lv2
          (.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit" (.var hp, .var ld, ())
            fun p1 => .jnz (.var p1.fst) (.jump Js1.fst ()) (.ret (.imm false, ())))
          (.jump Js1.fst ()))))
      k_cont) (fun Js => .jump Js.fst (.imm 0#64, ()))) mk := by
  let vs_t := updTmk vs_out tmk'
  have hlen_t : ArrLensOk h_out substClausesArrs vs_t := fun a ha => by
    cases a with | tarjan_mark => exact htmk'_len | _ => exact ho.len _ ha
  have he0 : RaEmitPure F0 F_cur hp h0 h_out ext vs0 vs_t un.toNat :=
    ⟨⟨hm_ext, m6ExtW2aRel_refl ext, ho.fr, ho.hb, hlen_t,
      ⟨⟨{ ho.inv.core.witness with }, ho.inv.core.cur_level_zero, ho.inv.core.arena_nodup,
        ho.inv.core.dense_zero⟩, ho.inv.lit_mark_zero⟩,
      denseWatchLargeOk_set_oom_congr ho.wat rfl rfl rfl rfl rfl,
      ho.fuel_eq ▸ Nat.le_refl _, ho.alen_eq, ho.fred_eq, ho.refs_eq, ho.repr_eq,
      raNoLargePres_trans ho.nol (raNoLargePres_congr_wv_ws
        (raNoLargePres_refl h_out vs_out) rfl rfl rfl), ho.gu_eq⟩, ho.un_le, ho.ustk_ok⟩
  refine wp_while_state1 (α := BitVec 64 × FullHdr × ArrVals) (t := i64)
    (fun st => st.1) (fun st => un.toNat - st.1.toNat)
    (fun st me => st.1.toNat ≤ un.toNat ∧
      RaEmitPure F0 F_cur hp h0 st.2.1 ext vs0 st.2.2 un.toNat ∧
      RaSubMem F hp st.2.1 ext st.2.2 R me) ?_ ?_
  · intro _ hJe; exact head_wp_jump rfl rfl (hJe (0#64, h_out, vs_t) mk ⟨Nat.zero_le _, he0, hmk⟩)
  · rintro _ ⟨k2, h7, vs7⟩ me ⟨_, he7, hme⟩ hJe; dsimp only [Blocks.get]
    refine ra_jnz_ult rfl rfl (fun hk2_lt => ?_) (fun _ => hCont h7 vs7 me he7.1 hme)
    rcases he7.1 with ⟨_, _, hfr7, hb7, hlen7, hinv7, hwat7, _, _, _, _, _, _, _⟩
    have hk2_ws1 : k2.toNat < vs7.work_stk1.length :=
      (hlen7 .work_stk1 (by decide)).symm ▸ Nat.lt_of_lt_of_le hk2_lt he7.2.1
    obtain ⟨hu_lt, hu_ent⟩ := he7.2.2 k2.toNat hk2_lt
    let u := vs7.work_stk1[k2.toNat]'hk2_ws1
    have hu_eq : vs7.work_stk1[k2.toNat]?.getD 0#32 = u := by
      dsimp only [u]; rw [List.getElem?_eq_getElem hk2_ws1, Option.getD_some]
    have hu_lt7 : u.toNat < 2 * h7.cur_vars.toNat := hu_eq ▸ hu_lt
    have hu_ent' : (cnfOfClauses F_cur).EntailsClause (cnfClause [u.toNat]) := hu_eq ▸ hu_ent
    have hu_va : u.toNat < vs7.values.length := (hlen7 .values (by decide)).symm ▸
      Nat.lt_of_lt_of_le hu_lt7 (Nat.mul_le_mul_left 2 hb7.dense.cur_vars_le)
    have hk2_1 : (k2 + 1#64).toNat = k2.toNat + 1 := bv64_add1_toNat_lt hk2_lt
    have hme0 := ra0_open hF hfr7 hme
    refine ra_ld_ar32 rfl hk2_ws1 (ra0_ws1 hme0) <|
      ra_ld_ar8_cmp0 hu_va (ra0_va hme0) (fun hneg_bv => ?_) (fun _ => ?_)
    · refine ra_st_hdr (off := 1024) (by decide) (FullHdr.slice_inconsistent h7)
        (FullHdr.set_inconsistent_toBytes h7 1#64) (sep_ar (sep_ar hme)) fun m_ret hm_ret =>
        head_wp_ret rfl ?_
      obtain ⟨hunsat0, hf_inc⟩ := ra_emit_neg_unsat he7.1 hu_lt7 hu_va hu_ent' hneg_bv
      have hfr_i : DenseHdrFrame h7 (h7.set_inconsistent 1#64) :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [ArrSet.congr_hdr (h := h7) (h' := h7.set_inconsistent 1#64) rfl,
        hF hp h7 (h7.set_inconsistent 1#64) hfr_i] at hm_ret
      exact ra_q_of_final hf_inc hrepr0 (fun _ => hunsat0)
        (ra_m6_unfocus (sep_al (sep_al hm_ret))) hQ
    · refine wp_join_state0 (α := FullHdr × ArrVals)
        (fun st me2 => RaEmitPure F0 F_cur hp h0 st.1 ext vs0 st.2 un.toNat ∧
          RaSubMem F hp st.1 ext st.2 R me2) ?_ ?_
      · rintro _ ⟨h8, vs8⟩ me2 ⟨he8, hme2⟩; dsimp only [Blocks.get]
        exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
          hJe (k2 + 1#64, h8, vs8) me2 (hk2_1 ▸ ra_sub_succ_lt hk2_lt)
            ⟨hk2_1 ▸ Nat.succ_le_of_lt hk2_lt, he8, hme2⟩
      · intro _ hJn
        refine ra_ld_ar8_cmp0 hu_va (ra0_va hme0) (fun _ => ?_)
          (fun _ => head_wp_jump rfl rfl (hJn (h7, vs7) me ⟨he7, hme⟩))
        refine ra_wp_call hAddUnit rfl
          ⟨F0, F_cur, h7, vs7, array64 (hp - 2304#64) ext ⋆ R, hb7, hlen7, hinv7.core.witness,
            hwat7, hinv7.core.cur_level_zero, hinv7.core.dense_zero, fun _ => hu_ent', hme, ?_⟩
        intro ok1 h8 vs8 m8 hfr8 hb8 hlen8 hw8 _ hwat_o8 hl08 hdm8 hfl8 hal8 hfrd8 har8 hpres8
          hfail8 hm8
        have he8 := ra_emit_after_unit he7 hfr8 hb8 hlen8 hw8 (hwat_o8 hwat7) hl08 hdm8
          hfl8 hal8 hfrd8 har8 hpres8
        exact head_wp_jnz rfl (fun _ => head_wp_jump rfl rfl (hJn (h8, vs8) m8 ⟨he8, hm8⟩))
          (fun hok_f => head_wp_ret rfl <|
            ra_q_of_final he8.1 hrepr0 (fun _ => (hfail8 hu_lt7 hok_f).1) (ra_m6_unfocus hm8) hQ)

private theorem ra_epilogue_wp
    (hProp : Γ.Has "kissat_search_propagate" (propSearchSpecWith substClausesArrs F))
    {h7 : FullHdr} {vs7 : ArrVals} {me : Mem 64}
    (hrepr0 : ReprEquiv F_cur h0.cur_vars.toNat vs0.repr)
    (hnol0_act : ∀ l < 2 * h0.cur_vars.toNat,
      arenaWatchLargePairs vs0.watch_stk
        (watchOff vs0.watch_vec l) (watchSize vs0.watch_vec l) = [])
    (hf7 : RaFinalPure F0 F_cur hp h0 h7 ext ext vs0 vs7)
    (hme : RaSubMem F hp h7 ext vs7 R me)
    (hQ : RaPost F F0 F_cur hp h0 ext vs0 R Q) :
    wp Γ Q X (grp (s := []) (fun _ _ => ld64 hp 1024 fun ld =>
      let2 (.cmp .eq i64 .bool rfl) (.var ld) (.imm 0#64) fun p2 => .ret (.var p2, ()))
    (fun Js => ld64 hp 152 fun ld => ld64 hp 144 fun ld1 => cmpJnz .ult (.var ld) (.var ld1)
      (.call (as := [i64]) (bs := [i64]) "kissat_search_propagate" (.var hp, ()) fun p4 =>
        cmpJnz .eq (.var p4.fst) (.imm 1#64) (.ret (.imm false, ())) (.jump Js.fst ()))
      (.jump Js.fst ()))) me := by
  have hme_m6 := ra_m6_unfocus hme
  refine wp_join_state0 (α := FullHdr × List (BitVec 64) × ArrVals)
    (fun st mf => RaFinalPure F0 F_cur hp h0 st.1 ext st.2.1 vs0 st.2.2 ∧
      (SubstM6Mem hp st.1 st.2.1 substClausesArrs st.2.2 ⋆ F hp st.1 ⋆ R) mf) ?_ ?_
  · rintro _ ⟨h8, ext8, vs8⟩ mf ⟨hf8, hm8⟩
    refine ra_ld_hdr (off := 1024) (by decide) (FullHdr.slice_inconsistent h8) (ra_m6_hdr hm8) <|
      head_wp_cmp_eq rfl rfl <| head_wp_ret rfl <|
      ra_q_of_final hf8 hrepr0 (fun hret => hf8.2.2.2.2.2.1.core.witness.ext_sound.2
        (hf8.2.2.2.2.2.1.core.witness.inconsistent_sound
          (fun hz => by rw [hz] at hret; cases hret))) hm8 hQ
  · intro _ hPr; have hf7' := hf7
    rcases hf7' with ⟨hm_ext, _, hfr7, hb7, hlen7, hinv7, _, hfl7, hal7, hfrd7, hrefs7, hrp7,
      hnol7, hgu7⟩
    have hme_h := ra_m6_hdr hme_m6
    refine ra_ld_hdr (off := 152) (by decide) (FullHdr.slice_propagated h7) hme_h <|
      ra_ld_hdr_ult (off := 144) (by decide) (FullHdr.slice_trail_end h7) hme_h (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hPr (h7, ext, vs7) me ⟨hf7, hme_m6⟩))
    refine ra_wp_call hProp rfl
      ⟨F0, F_cur, h7, ext, vs7, R, hm_ext, hb7, hlen7, hinv7.core.witness,
        Proofs.Dense.denseWatchLargeOk_of_no_large (fun _ => hnol7 hnol0_act),
        hinv7.core.arena_nodup, hinv7.core.cur_level_zero, hinv7.core.dense_zero, hme_m6, ?_⟩
    intro r h8 ext8 vs8 m8 hm8_g hm8_r hfr8 hb8 hlen8 hw8 hwat8 hl08 hdm8 hal8 hfrd8 hperm8
      hrp8 hlm8 _ hgu8 hfl8 _ hr1 hnol8 hm8
    have hmv7' : h8.max_vars = h7.max_vars := congrArg FullHdrCfg.max_vars hfr8.cfg
    have hinv8 : SubstRewriteInvW F0 F_cur h8 vs8 :=
      ⟨⟨hw8, hl08, hal8.symm ▸ arenaPermEq_pres_nodup hperm8 hinv7.core.arena_nodup, hdm8⟩,
       fun x hx => by rw [hlm8 (by decide)]; exact hinv7.lit_mark_zero x (hmv7' ▸ hx)⟩
    have hf8 : RaFinalPure F0 F_cur hp h0 h8 ext ext8 vs0 vs8 :=
      ⟨hm8_g, hm8_r, DenseHdrFrame.trans hfr7 hfr8, hb8, hlen8, hinv8,
       denseWatchLargeOk_set_oom hwat8, Nat.le_trans hfl8 hfl7, hal8.trans hal7,
       hfrd8.trans hfrd7, by rw [hal8, hperm8.1]; exact hrefs7, (hrp8 (by decide)).trans hrp7,
       fun h => hnol8 (hnol7 h), (hgu8 (by decide)).trans hgu7⟩
    exact ra_jnz_eq rfl rfl
      (fun hr => head_wp_ret rfl <| ra_q_of_final hf8 hrepr0 (fun _ => hr1 hr) hm8 hQ)
      (fun _ => head_wp_jump rfl rfl <| hPr (h8, ext8, vs8) m8 ⟨hf8, hm8⟩)

private theorem ra_chg_scan_loop {p nlits : BitVec 64} {sz : BitVec 32} {ml : Mem 64}
    {J : Cont [.bool, i32]} (hnlits : nlits.toNat = 2 * h0.cur_vars.toNat)
    (hp_blk : p.toNat + 3 + sz.toNat ≤ vs_out.arena.length)
    (har_lt64 : vs_out.arena.length < 2 ^ 64)
    (hrpl_o : 2 * h0.cur_vars.toNat ≤ vs_out.repr.length)
    (hvall_o : 2 * h0.cur_vars.toNat ≤ vs_out.values.length)
    (hml0 : RaMem0 F hp h0 h_out h_out vs_out R ml)
    (hJ : ∀ (chg : Bool) (k : BitVec 32), J (chg, k, ()) ml) :
    wp Γ Q X (chgScanAst h0.arena h0.repr h0.values p nlits sz J) ml := by
  refine wp_while_state_pure (ts := [i32]) (α := BitVec 32)
    (fun k => (k, ())) (fun k => sz.toNat - k.toNat) (fun k => k.toNat ≤ sz.toNat) ?_ ?_
  · intro _ hL1; exact head_wp_jump rfl rfl (hL1 0#32 (Nat.zero_le _))
  · intro _ k1 _ hL1; dsimp only [Blocks.get]
    refine ra_jnz_ult rfl rfl (fun hk1_lt => ?_) (fun _ => head_wp_jump rfl rfl (hJ false k1))
    have hoff3_lt : p.toNat + 3 + k1.toNat < vs_out.arena.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk1_lt (p.toNat + 3)) hp_blk
    have hk1_1 := ra_add1_u32_lt hk1_lt
    refine ra_ld_ar32_off3 hoff3_lt har_lt64 (ra0_ar hml0) <|
      wp_join_state_pure (ts := []) (α := Unit) (fun _ => ()) (fun _ => True) ?_ ?_
    · intro _ _ _; dsimp only [Blocks.get]
      exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
        hL1 (k1 + 1#32) (hk1_1 ▸ ra_sub_succ_lt hk1_lt) (hk1_1 ▸ Nat.succ_le_of_lt hk1_lt)
    · intro _ hCont
      refine head_wp_zext rfl (by decide) <|
        ra_jnz_ult rfl rfl (fun hl_lt_raw => ?_) (fun _ => head_wp_jump rfl rfl (hCont () trivial))
      have hl_lt : (vs_out.arena[p.toNat + 3 + k1.toNat]'hoff3_lt).toNat < 2 * h0.cur_vars.toNat :=
        by dsimp only [Arg.val] at hl_lt_raw; rwa [bv32_setWidth64_toNat, hnlits] at hl_lt_raw
      exact head_wp_zext rfl (by decide) <|
        ra_ld_ar32 (bv32_setWidth64_toNat _) (Nat.lt_of_lt_of_le hl_lt hrpl_o) (ra0_rp hml0) <|
        ra_jnz_ne rfl rfl (fun _ => head_wp_jump rfl rfl (hJ true k1)) (fun _ =>
          ra_ld_ar8_cmp0 (Nat.lt_of_lt_of_le hl_lt hvall_o) (ra0_va hml0)
            (fun _ => head_wp_jump rfl rfl (hJ true k1))
            (fun _ => head_wp_jump rfl rfl (hCont () trivial)))

private theorem ra_save_orig_wp {p : BitVec 64} {hdr sz k_init : BitVec 32} {ml : Mem 64}
    {k_after : Tup Val [.bool] → Expr Val Cont [.bool]}
    (hsc_out : h_out.scratch_cap = h0.scratch_cap)
    (hsbl_o : vs_out.scratch_buf.length = h_out.scratch_cap.toNat)
    (hp_blk : p.toNat + 3 + sz.toNat ≤ vs_out.arena.length)
    (har_lt64 : vs_out.arena.length < 2 ^ 64)
    (hml0 : RaMem0 F hp h0 h_out h_out vs_out R ml)
    (hCont : ∀ (saved : Bool) (sb' : List (BitVec 32)) (m_s : Mem 64),
      (saved = true → sz.toNat ≤ h_out.scratch_cap.toNat) →
      sb'.length = vs_out.scratch_buf.length →
      RaMem0 F hp h0 h_out h_out (updSb vs_out sb') R m_s →
      wp Γ Q X (k_after (saved, ())) m_s) :
    wp Γ Q X (saveOrigAst h0.arena h0.scratch_buf h0.scratch_cap p hdr sz k_init k_after) ml := by
  refine wp_join_state_pure (ts := [.bool]) (α := Bool) (fun b => (b, ()))
    (fun b => b = true → sz.toNat ≤ h_out.scratch_cap.toNat) ?_ ?_
  · intro _ saved hsaved
    refine wp_join_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
      (fun st m_s => st.2.length = vs_out.scratch_buf.length ∧
        RaMem0 F hp h0 h_out h_out (updSb vs_out st.2) R m_s) ?_ ?_
    · rintro _ ⟨_, sb'⟩ m_s ⟨hsb'_len, hm_s⟩; exact hCont saved sb' m_s hsaved hsb'_len hm_s
    · intro _ hJs3
      refine head_wp_jnz rfl (fun hs => ?_) (fun _ => head_wp_jump rfl rfl
        (hJs3 (k_init, vs_out.scratch_buf) ml ⟨rfl, updSb_self.symm ▸ hml0⟩))
      have hsz_sc : sz.toNat ≤ vs_out.scratch_buf.length := hsbl_o.symm ▸ hsaved hs
      refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
        (fun st => st.1) (fun st => sz.toNat - st.1.toNat)
        (fun st mC => st.1.toNat ≤ sz.toNat ∧ st.2.length = vs_out.scratch_buf.length ∧
          RaMem0 F hp h0 h_out h_out (updSb vs_out st.2) R mC) ?_ ?_
      · intro _ hCLoop; exact head_wp_jump rfl rfl
          (hCLoop (0#32, vs_out.scratch_buf) ml ⟨Nat.zero_le _, rfl, updSb_self.symm ▸ hml0⟩)
      · rintro _ ⟨kc, sbC⟩ mC ⟨_, hsbC_len, hmC⟩ hCLoop; dsimp only [Blocks.get]
        refine ra_jnz_ult rfl rfl (fun hkc_lt => ?_) (fun _ =>
          head_wp_jump rfl rfl (hJs3 (kc, sbC) mC ⟨hsbC_len, hmC⟩))
        have hkc_sb : kc.toNat < sbC.length := hsbC_len.symm ▸ Nat.lt_of_lt_of_le hkc_lt hsz_sc
        have hkc_ar : p.toNat + 3 + kc.toNat < vs_out.arena.length :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkc_lt (p.toNat + 3)) hp_blk
        have hkc1 := ra_add1_u32_lt hkc_lt; have hmC_ar := ra0_ar hmC
        exact head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          ra_ld_ar32_off3 hkc_ar har_lt64 hmC_ar <|
          ra0_upd_sb hmC (fun hm' hk => wp_store_array (t := i32) (by decide)
            (ra_addr4 (bv32_setWidth64_toNat kc)) hkc_sb hm' hk) fun mC' hmC' =>
          head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            hCLoop (kc + 1#32, sbC.set kc.toNat (vs_out.arena[p.toNat + 3 + kc.toNat]'hkc_ar)) mC'
              (hkc1 ▸ ra_sub_succ_lt hkc_lt)
              ⟨hkc1 ▸ Nat.succ_le_of_lt hkc_lt, List.length_set.trans hsbC_len, hmC'⟩
  · intro _ hJs
    exact head_wp_and rfl rfl <| ra_jnz_eq rfl rfl (fun _ =>
      head_wp_zext rfl (by decide) <| head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
        (fun hle => head_wp_jump rfl rfl (hJs true (fun _ => by
          have h1 := of_decide_eq_true hle
          dsimp only [Arg.val] at h1; rw [bv32_setWidth64_toNat, ← hsc_out] at h1; exact h1)))
        (fun _ => head_wp_jump rfl rfl (hJs false Bool.noConfusion)))
      (fun _ => head_wp_jump rfl rfl (hJs false Bool.noConfusion))

private theorem ra_outer_loop_wp (hF : SubstExtraFrameOk F)
    (hArenaNext : Γ.Has "kissat_arena_next" (arenaNextSpecWith substClausesArrs F))
    {nlits : BitVec 64} {m : Mem 64} {k_done : Tup Val [i64, i64] → Expr Val Cont [.bool]}
    {k_after : Tup Cont [[i64, i64]] → Tup Val [i64, i64] → BitVec 32 → BitVec 32 →
      Tup Val [i64] → Tup Val [.bool] → Expr Val Cont [.bool]}
    (hb0 : SubstHdrBounds h0) (hlen0 : ArrLensOk h0 substClausesArrs vs0)
    (hinv0 : SubstRewriteInvW F0 F_cur h0 vs0) (hwat0 : DenseWatchLargeOk (h0.set_oom 1#64) vs0)
    (hnlits : nlits.toNat = 2 * h0.cur_vars.toNat)
    (hm0 : (SubstM6Mem hp h0 ext substClausesArrs vs0 ⋆ F hp h0 ⋆ R) m)
    (hDone : ∀ un p h_out vs_out ml,
      RaOuterPure F0 F_cur h0 h_out vs0 vs_out p.toNat un.toNat →
      RaSubMem F hp h_out ext vs_out R ml → wp Γ Q X (k_done (un, p, ())) ml)
    (hRewrite : ∀ (Js : Tup Cont [[i64, i64]]) (un p np : BitVec 64)
      (hdr sz : BitVec 32) (saved : Bool) (h_out : FullHdr) (vs_s : ArrVals) (m_s : Mem 64),
      RaOuterPure F0 F_cur h0 h_out vs0 vs_s p.toNat un.toNat → h_out.max_vars = h0.max_vars →
      p.toNat ∈ arenaClauseRefs vs_s.arena h_out.arena_len.toNat →
      arenaClauseGarb vs_s.arena p.toNat = false → arenaHdr vs_s.arena p.toNat = hdr →
      sz.toNat = arenaClauseSize vs_s.arena p.toNat → vs_s.arena[p.toNat + 2]? = some sz →
      (saved = true → sz.toNat ≤ h_out.scratch_cap.toNat) →
      RaMem0 F hp h0 h_out h_out vs_s (array64 (hp - 2304#64) ext ⋆ R) m_s →
      (∀ (un' : BitVec 64) (h5 : FullHdr) (vs5 : ArrVals) (m5 : Mem 64),
        RaDonePure F0 F_cur h0 h_out h5 vs0 vs_s vs5 un'.toNat →
        RaSubMem F hp h5 ext vs5 R m5 → Js.fst (un', np, ()) m5) →
      wp Γ Q X (k_after Js (un, p, ()) hdr sz (np, ()) (saved, ())) m_s) :
    wp Γ Q X (grp (s := [i64, i64]) (fun Js pk =>
      ld64 hp 48 fun alen => cmpJnz .ult (.var pk.snd.fst) (.var alen)
        (ldAr32 h0.arena pk.snd.fst fun hdr =>
         let2 (.add i64) (.var pk.snd.fst) (.imm 2#64) fun p2 =>
         ldAr32 h0.arena p2 fun sz => let1 (.trunc 64 32) (.var pk.snd.fst) fun p32 =>
         .call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next" (.var hp, .var p32, ()) fun r =>
         .let_ (raOp1 (.zext 32 64) (.var r.fst)) fun np =>
         let2 (.and i32) (.var hdr) (.imm 524288#32) fun g =>
         cmpJnz .ne (.var g) (.imm 0#32) (.jump Js.fst (.var pk.fst, .var np.fst, ()))
           (cmpJnz .ult (.var sz) (.imm 3#32) (.jump Js.fst (.var pk.fst, .var np.fst, ()))
             (grp (s := [.bool, i32]) (fun _ pc => .jnz (.var pc.fst)
               (saveOrigAst h0.arena h0.scratch_buf h0.scratch_cap pk.snd.fst hdr sz pc.snd.fst
                 (k_after Js pk hdr sz np))
               (.jump Js.fst (.var pk.fst, .var np.fst, ())))
             (fun Jc => chgScanAst h0.arena h0.repr h0.values pk.snd.fst nlits sz Jc.fst))))
        (k_done pk)) (fun Js => .jump Js.fst (.imm 0#64, .imm 0#64, ()))) m := by
  have hp0_pos : 0 = h0.arena_len.toNat ∨ 0 ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat :=
    if h0z : h0.arena_len.toNat = 0 then Or.inl h0z.symm
    else Or.inr (arenaClauseRefs_zero_mem hinv0.core.witness.arena (Nat.pos_of_ne_zero h0z))
  refine wp_while_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × FullHdr × ArrVals)
    (fun st => (st.1, st.2.1, ())) (fun st => h0.arena_len.toNat - st.2.1.toNat)
    (fun st ml => RaOuterPure F0 F_cur h0 st.2.2.1 vs0 st.2.2.2 st.2.1.toNat st.1.toNat ∧
      RaSubMem F hp st.2.2.1 ext st.2.2.2 R ml) ?_ ?_
  · intro _ hJ; exact head_wp_jump rfl rfl (hJ (0#64, 0#64, h0, vs0) m
      ⟨⟨DenseHdrFrame.refl h0, hb0, hlen0, hinv0, hwat0, raNoLargePres_refl h0 vs0,
        rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _),
        hp0_pos, rfl⟩, ra_m6_focus hm0⟩)
  · rintro J ⟨un, p, h_out, vs_out⟩ ml ⟨ho, hml⟩ hJ; dsimp only [Blocks.get]
    have hml0 := ra0_open hF ho.fr hml
    refine ra_ld_hdr_ult (off := 48) (by decide) (FullHdr.slice_arena_len h_out) (ra0_hdr hml0)
      (fun hc_lt => ?_) (fun _ => hDone un p h_out vs_out ml ho hml)
    have hmv_out : h_out.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars ho.fr.cfg
    have hsc_out : h_out.scratch_cap = h0.scratch_cap := congrArg FullHdrCfg.scratch_cap ho.fr.cfg
    have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
    have hp_ref : p.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat :=
      ho.p_pos.elim (fun heq => absurd hc_lt (Nat.not_lt.mpr (Nat.le_of_eq heq.symm))) id
    have hwf := ho.inv.core.witness.arena.refs_wf p.toNat hp_ref
    have hale_o := ho.hb.dense.arena_len_le
    have hac_lt32 : h_out.arena_cap.toNat < 2 ^ 32 :=
      Nat.lt_trans ho.hb.dense.arena_cap_lt (by decide)
    have h3 : p.toNat + 3 ≤ h_out.arena_cap.toNat := Nat.le_trans hwf.1 hale_o
    have hp_lt_ar : p.toNat < vs_out.arena.length :=
      harl_o.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) h3
    have hp2_lt_ar : p.toNat + 2 < vs_out.arena.length :=
      harl_o.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) p.toNat) h3
    have hp2_toNat : (p + 2#64).toNat = p.toNat + 2 := bv64_add2_toNat
      (Nat.lt_trans (harl_o ▸ hp2_lt_ar) (Nat.lt_trans hac_lt32 (by decide)))
    refine ra_ld_ar32 rfl hp_lt_ar (ra0_ar hml0) <| head_wp_add rfl rfl <|
      ra_ld_ar32 hp2_toNat hp2_lt_ar (ra0_ar hml0) <| head_wp_trunc rfl (by decide) <|
      ra_wp_call hArenaNext rfl
        ⟨h_out, vs_out, array64 (hp - 2304#64) ext ⋆ R, ho.hb.dense, ho.len, hml, ?_⟩
    let hdr := vs_out.arena[p.toNat]'hp_lt_ar; let sz := vs_out.arena[p.toNat + 2]'hp2_lt_ar
    have hhdr_eq : arenaHdr vs_out.arena p.toNat = hdr := by
      unfold arenaHdr; rw [List.getElem?_eq_getElem hp_lt_ar, Option.getD_some]
    have hsz_eq : sz.toNat = arenaClauseSize vs_out.arena p.toNat := by
      unfold arenaClauseSize; rw [List.getElem?_eq_getElem hp2_lt_ar, Option.getD_some]
    let np_nat := arenaNextOff vs_out.arena h_out.arena_len.toNat p.toNat
    let np := BitVec.setWidth 64 (BitVec.ofNat 32
      (arenaNextOff vs_out.arena h_out.arena_len.toNat (p.setWidth 32).toNat))
    have hnp_bv : np.toNat = np_nat := by
      rw [bv32_setWidth64_toNat, bv64_setWidth32_toNat (Nat.lt_trans (harl_o ▸ hp_lt_ar) hac_lt32),
        bv32_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.le_trans hwf.2.2.2.1 hale_o) hac_lt32)]
    have hnp_pos : np.toNat = h_out.arena_len.toNat ∨
        np.toNat ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat :=
      hnp_bv.symm ▸ arenaClauseRefs_next_or_end ho.inv.core.witness.arena hp_ref
    have hp_lt_np : p.toNat < np_nat := Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) (Nat.le_add_right _ _))
      hwf.2.2.1
    have hdec : h0.arena_len.toNat - np.toNat < h0.arena_len.toNat - p.toNat :=
      hnp_bv.symm ▸ ho.alen_eq ▸
        Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hp_lt_np hwf.2.2.2.1) hp_lt_np
    have hskip : RaOuterPure F0 F_cur h0 h_out vs0 vs_out np.toNat un.toNat :=
      ⟨ho.fr, ho.hb, ho.len, ho.inv, ho.wat, ho.nol, ho.fuel_eq, ho.alen_eq, ho.fred_eq,
       ho.repr_eq, ho.refs_eq, ho.un_le, ho.ustk_ok, hnp_pos, ho.gu_eq⟩
    refine head_wp_zext rfl (by decide) <| head_wp_and rfl rfl <|
      ra_jnz_ne rfl rfl (fun _ => head_wp_jump rfl rfl (hJ (un, np, h_out, vs_out) ml hdec
        ⟨hskip, hml⟩)) (fun hng_bv =>
      ra_jnz_ult rfl rfl (fun hsz_lt => absurd hsz_lt (Nat.not_lt.mpr (hsz_eq.symm ▸ hwf.2.1)))
        (fun _ => ?_))
    have hng : arenaClauseGarb vs_out.arena p.toNat = false := by
      unfold arenaClauseGarb; rw [hhdr_eq, bne_eq_false_iff_eq]; exact hng_bv
    have hp_blk : p.toNat + 3 + sz.toNat ≤ vs_out.arena.length := harl_o.symm ▸ hsz_eq.symm ▸
      Nat.le_trans (Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hale_o
    have har_lt64 : vs_out.arena.length < 2 ^ 64 := harl_o.symm ▸ Nat.lt_trans hac_lt32 (by decide)
    refine wp_join_state_pure (ts := [.bool, i32]) (α := Bool × BitVec 32)
      (fun st => (st.1, st.2, ())) (fun _ => True) ?_ ?_
    · rintro _ ⟨chg, k1⟩ _; dsimp only [Blocks.get]
      refine head_wp_jnz rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJ (un, np, h_out, vs_out) ml hdec ⟨hskip, hml⟩))
      exact ra_save_orig_wp (k_init := k1) hsc_out (ho.len .scratch_buf (by decide)) hp_blk
        har_lt64 hml0 fun saved sb' m_s hsaved hsb'_len hm_s =>
        have ho_s := ra_outer_set_scratch ho hsb'_len
        hRewrite (J, ()) un p np hdr sz saved h_out (updSb vs_out sb') m_s ho_s
          hmv_out hp_ref hng hhdr_eq hsz_eq (List.getElem?_eq_getElem hp2_lt_ar) hsaved hm_s
          fun un' h5 vs5 m5 hd5 hm5 => hJ (un', np, h5, vs5) m5 hdec
            ⟨⟨hd5.fr, hd5.hb, hd5.len, hd5.inv, hd5.wat, hd5.nol, hd5.fuel_eq, hd5.alen_eq,
              hd5.fred_eq, hd5.repr_eq, hd5.refs_eq.trans ho_s.refs_eq, hd5.un_le, hd5.ustk_ok,
              by rw [hd5.refs_eq, hd5.alen_eq, ← ho.alen_eq]; exact hnp_pos,
              hd5.gu_eq.trans ho_s.gu_eq⟩, hm5⟩
    · intro _ hB1
      have hcv2 := hmv_out.symm ▸ Nat.mul_le_mul_left 2 hb0.dense.cur_vars_le
      exact ra_chg_scan_loop hnlits hp_blk har_lt64
        ((ho.len .repr (by decide)).symm ▸ hcv2) ((ho.len .values (by decide)).symm ▸ hcv2)
        hml0 (fun chg k => hB1 (chg, k) trivial)

private theorem ra_prologue_wp {m : Mem 64}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → Tup Val [i64] → BitVec 64 → Tup Val [i64] → BitVec 64 →
      Expr Val Cont [.bool]}
    (hm : ∃ R, (Eq (h0.At hp) ⋆ R) m) (hOom : h0.oom ≠ 0#64 → Q (true, ()) m)
    (hk : h0.oom = 0#64 → wp Γ Q X (k h0.arena h0.repr h0.values h0.flags h0.level h0.cur_vars
      h0.scratch_buf h0.scratch_cap h0.lit_mark (h0.cur_vars <<< (1 : Nat), ())
      h0.work_stk1 (h0.max_vars <<< (1 : Nat), ()) h0.tarjan_mark) m) :
    wp Γ Q X (ld64 hp 760 fun oom => cmpJnz .ne (.var oom) (.imm 0#64) (.ret (.imm true, ()))
      (ld64 hp 112 fun ar => ld64 hp 816 fun rp => ld64 hp 64 fun va => ld64 hp 800 fun fl =>
       ld64 hp 80 fun lv => ld64 hp 776 fun cv => ld64 hp 920 fun sb => ld64 hp 928 fun sc =>
       ld64 hp 808 fun lm => ld64 hp 776 fun cv2 => sextShl1 cv2 fun nl =>
       ld64 hp 848 fun ws => ld64 hp 768 fun mv => sextShl1 mv fun uc =>
       ld64 hp 864 fun tm => k ar rp va fl lv cv sb sc lm nl ws uc tm)) m :=
  ra_ld_hdr (off := 760) (by decide) (FullHdr.slice_oom h0) hm <|
  ra_jnz_ne rfl rfl (fun h => head_wp_ret rfl (hOom h)) fun h0o =>
  ra_ld_hdr (off := 112) (by decide) (FullHdr.slice_arena h0) hm <|
  ra_ld_hdr (off := 816) (by decide) (FullHdr.slice_repr h0) hm <|
  ra_ld_hdr (off := 64) (by decide) (FullHdr.slice_values h0) hm <|
  ra_ld_hdr (off := 800) (by decide) (FullHdr.slice_flags h0) hm <|
  ra_ld_hdr (off := 80) (by decide) (FullHdr.slice_level h0) hm <|
  ra_ld_hdr (off := 776) (by decide) (FullHdr.slice_cur_vars h0) hm <|
  ra_ld_hdr (off := 920) (by decide) (FullHdr.slice_scratch_buf h0) hm <|
  ra_ld_hdr (off := 928) (by decide) (FullHdr.slice_scratch_cap h0) hm <|
  ra_ld_hdr (off := 808) (by decide) (FullHdr.slice_lit_mark h0) hm <|
  ra_ld_hdr (off := 776) (by decide) (FullHdr.slice_cur_vars h0) hm <|
  head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
  ra_ld_hdr (off := 848) (by decide) (FullHdr.slice_work_stk1 h0) hm <|
  ra_ld_hdr (off := 768) (by decide) (FullHdr.slice_max_vars h0) hm <|
  head_wp_sext rfl (by decide) <| head_wp_shl_imm (c := 1) rfl (by decide) <|
  ra_ld_hdr (off := 864) (by decide) (FullHdr.slice_tarjan_mark h0) hm (hk h0o)
end Loops

/-! ## 4. Main Framed & Standalone WP Soundness Theorems -/

/-- Framed `substClausesArrs` + `M6HdrExt` WP proof for `kissat_substitute_clauses`. -/
public theorem kissat_substitute_clauses_wp_framed (F : SubstExtraFrame)
    (hF : SubstExtraFrameOk F) (Γ : Env)
    (hArenaNext : Γ.Has "kissat_arena_next" (arenaNextSpecWith substClausesArrs F))
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substClausesArrs F))
    (hAddBin : Γ.Has "kissat_new_binary_clause_raw" (addBinRawSpecWith substClausesArrs F))
    (hProp : Γ.Has "kissat_search_propagate" (propSearchSpecWith substClausesArrs F)) :
    ∀ args m Q X, (substClausesSpecWith F) args m Q X →
      Func.wp Γ kissat_substitute_clauses_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, ext, vs0, R, hm_ext, hb0, hlen0, hinv0, hwat0, hnol0, hrepr0, hm0, hQ⟩
  dsimp only [Func.wp, kissat_substitute_clauses_body]
  refine ra_prologue_wp (ra_m6_hdr hm0) (fun _ =>
    hQ true h0 ext vs0 m hm_ext (m6ExtW2aRel_refl ext) (DenseHdrFrame.refl h0) hb0 hlen0 hinv0 hwat0
      (Nat.le_refl _) rfl rfl rfl hrepr0 Bool.noConfusion (fun h l hl => h l hl) rfl hm0)
    fun hoom0 => ?_
  have hnlits := ra_u64_shl1_toNat h0.cur_vars (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_of_le_of_lt hb0.dense.cur_vars_le hb0.dense.max_vars_lt) (by decide)) (by decide))
  have hucap := ra_u64_shl1_toNat h0.max_vars
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hb0.dense.max_vars_lt (by decide)) (by decide))
  refine ra_outer_loop_wp hF hArenaNext hb0 hlen0 hinv0 hwat0 hnlits hm0 ?_ ?_
  · intro _ _ _ _ _ ho hml
    exact ra_clear_tmk_loop hF ho hml fun _ _ htmk'_len hmk =>
      ra_emit_units_loop hF hAddUnit ho hrepr0 htmk'_len hm_ext hmk hQ fun _ _ _ hf7 hme =>
      ra_epilogue_wp hProp hrepr0 (hnol0 hoom0) hf7 hme hQ
  · intro _ _ _ _ _ _ _ _ _ _ ho_s hmv_out hp_ref hng hhdr_eq hsz_eq hp2_some hsaved hm_s hDone
    exact ra_rewrite_clause hF hAddBin ho_s (by rw [hmv_out]; exact hucap) hrepr0
      hp_ref hng hhdr_eq hsz_eq hp2_some hsaved hm_s
      (fun ok h' vs' m' hfr' hb' hlen' hinv' hwat' hnol' hfl' hal' hfrd' hrefs' hrp' hfail hgu'
          hm' => ra_q_of_final ⟨hm_ext, m6ExtW2aRel_refl ext, hfr', hb', hlen', hinv', hwat',
            hfl' ▸ Nat.le_refl _, hal', hfrd', hrefs', hrp', hnol', hgu'⟩
            hrepr0 hfail (ra_m6_unfocus hm') hQ)
      hDone

/-- Canonical standalone WP soundness theorem for `kissat_substitute_clauses` against
`Spec.Substitute.substClausesSpec`. -/
public theorem kissat_substitute_clauses_wp (Γ : Env)
    (hArenaNext : Γ.Has "kissat_arena_next" (arenaNextSpecWith substClausesArrs substEmpFrame))
    (hAddUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith substClausesArrs substEmpFrame))
    (hAddBin : Γ.Has "kissat_new_binary_clause_raw"
      (addBinRawSpecWith substClausesArrs substEmpFrame))
    (hProp : Γ.Has "kissat_search_propagate"
      (propSearchSpecWith substClausesArrs substEmpFrame)) :
    ∀ args m Q X, substClausesSpec args m Q X →
      Func.wp Γ kissat_substitute_clauses_body args m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, ext, vs0, R, hm_ext, hb0, hlen0, hinv0, hwat0, hnol0, hrepr0, hm0, hQ⟩
  exact kissat_substitute_clauses_wp_framed substEmpFrame substEmpFrame_ok Γ hArenaNext hAddUnit
    hAddBin hProp (hp, ()) m Q X ⟨F0, F_cur, h0, ext, vs0, R, hm_ext, hb0, hlen0, hinv0, hwat0,
      hnol0, hrepr0, by rwa [substEmpFrame, sep_emp],
      fun ok h' ext' vs' m' hm_g hm_r hfr hb' hlen' hinv' hwat' hfl hal hfred har hrp hfail hnol
          hgu hm' =>
        hQ ok h' ext' vs' m' hm_g hm_r hfr hb' hlen' hinv' hwat' hfl hal hfred har hrp hfail hnol
          hgu (by rwa [substEmpFrame, sep_emp] at hm')⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
