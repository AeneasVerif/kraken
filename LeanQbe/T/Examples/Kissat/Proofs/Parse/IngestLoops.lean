module

public import LeanQbe.T.Examples.Kissat.Proofs.Parse.IngestFiltHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Kissat Parse `kissat_parse_clause` Inner Loop WPs

Loop WP lemmas (Loops 0, 1, 2, 3) for `Src.Parse.kissat_parse_clause_body`.
-/

set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Parse

open LeanQbe
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec.Parse

public theorem ingest_loop1_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hp tmpPtr markPtr : BitVec 64} {cnt : BitVec 32} {after : Expr Val Cont [i64]}
    {h : Spec.FullHdr} {vs_tmp : List (BitVec 32)} {mrk0 : List (BitVec 8)}
    {Rest : Mem 64 → Prop}
    (htmp_ptr : tmpPtr = h.tmp_lits)
    (hmark_ptr : markPtr = h.mark)
    (hcnt_le : cnt.toNat ≤ h.d.mv.toNat)
    (hmax_le : h.d.mv.toNat ≤ h.max_vars.toNat)
    (hlt32 : h.max_vars.toNat < 2 ^ 32)
    (htmp_len : vs_tmp.length = h.max_vars.toNat)
    (hmrk0_len : mrk0.length = h.max_vars.toNat)
    (htmp_lt : ∀ k, k < cnt.toNat → (vs_tmp[k]?.getD 0#32).toNat / 2 < h.d.mv.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) tmpPtr vs_tmp ⋆
      array (t := i8) markPtr mrk0 ⋆ Rest) m)
    (hafter : ∀ m' mrk',
      ClearMarksInv cnt.toNat cnt.toNat h.max_vars.toNat vs_tmp mrk0 mrk' →
      mrk'.length = h.max_vars.toNat →
      (Eq (h.At hp) ⋆ array (t := i32) tmpPtr vs_tmp ⋆
        array (t := i8) markPtr mrk' ⋆ Rest) m' →
      wp Γ Q X after m') :
    wp Γ Q X
      (Expr.group
        (fun Js : Tup Cont [[i32]] =>
          Blocks.cons
            (fun p_8 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  args := (Arg.var p_8.fst, Arg.var cnt, ()) }
                fun p_9 =>
                Expr.jnz (Arg.var p_9.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p_8.fst, ()) }
                    fun p_10 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_10.fst, Arg.imm 4, ()) }
                      fun p_11 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var tmpPtr, Arg.var p_11.fst, ()) }
                        fun p_12 =>
                        Expr.load i32 (Arg.var p_12.fst) fun ld =>
                          Expr.let_
                            { sig := [i32, i32], code := OpCode.lshr i32,
                              args := (Arg.var ld, Arg.imm 1, ()) }
                            fun p_13 =>
                            Expr.group
                              (fun _ : Tup Cont [[]] =>
                                Blocks.cons
                                  (fun _ =>
                                    Expr.let_
                                      { sig := [i32, i32], code := OpCode.add i32,
                                        args := (Arg.var p_8.fst, Arg.imm 1, ()) }
                                      fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
                                  Blocks.nil)
                              fun Js =>
                              Expr.let_
                                { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var p_13.fst, ()) }
                                fun p_14 =>
                                Expr.load i64 (Arg.var hp) fun ld =>
                                  Expr.let_
                                    { sig := [i64, i64],
                                      code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                                      args := (Arg.var p_14.fst, Arg.var ld, ()) }
                                    fun p =>
                                    Expr.jnz (Arg.var p.fst)
                                      (Expr.let_
                                        { sig := [i32], code := OpCode.zext 32 64,
                                          args := (Arg.var p_13.fst, ()) }
                                        fun p =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var markPtr, Arg.var p.fst, ()) }
                                          fun p =>
                                          Expr.let_
                                            { sig := [i32], code := OpCode.trunc 32 8,
                                              args := (Arg.imm 0, ()) }
                                            fun p_15 =>
                                            Expr.store (Arg.var p_15.fst) (Arg.var p.fst)
                                              (Expr.jump Js.fst ()))
                                      (Expr.jump Js.fst ()))
                  after)
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm (t := i32) 0, ()))) m := by
  subst htmp_ptr hmark_ptr
  refine wp_while_state1 (t := i32)
    (fun st : Nat × List (BitVec 8) => BitVec.ofNat 32 st.1) (fun st => cnt.toNat - st.1)
    (fun st m' => ClearMarksInv cnt.toNat st.1 h.max_vars.toNat vs_tmp mrk0 st.2 ∧
      st.2.length = h.max_vars.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs_tmp ⋆
        array (t := i8) h.mark st.2 ⋆ Rest) m') ?_ ?_
  · intro J hJ
    refine hJ (0, mrk0) m ⟨ingest_clear_init hmrk0_len, hmrk0_len, hm⟩
  · intro J st m' ⟨hinv, hlen, hm'⟩ hrec
    sym =>
      fsteps
      · ftactic => {
          next hc m1 pk hpkeq hpklen hm1 =>
          have hk_lt : st.1 < cnt.toNat := by
            have := hinv.hi
            omega
          have hv_lt : (vs_tmp[st.1]?.getD 0#32).toNat / 2 < h.d.mv.toNat := htmp_lt st.1 hk_lt
          have hidx_eq : (BitVec.ofNat 32 st.1).toNat = st.1 := by
            rw [BitVec.toNat_ofNat]
            omega
          have hlit_get : vs_tmp[(BitVec.ofNat 32 st.1).toNat] = vs_tmp[st.1]?.getD 0#32 := by
            simp only [hidx_eq]
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hshift : (vs_tmp[(BitVec.ofNat 32 st.1).toNat] >>> 1).toNat =
              (vs_tmp[st.1]?.getD 0#32).toNat / 2 := by
            rw [hlit_get, BitVec.toNat_ushiftRight]
            simp [Nat.shiftRight_eq_div_pow]
          have hbv_add : BitVec.ofNat 32 st.1 + 1 = BitVec.ofNat 32 (st.1 + 1) := by
            simp [BitVec.ofNat_add]
          rw [hbv_add]
          refine hrec (st.1 + 1, pk) m1 (by omega) ⟨?_, ?_, ?_⟩
          · rw [hpkeq, hshift]
            exact ingest_clear_step hinv hk_lt (by omega)
          · rw [hpklen, hlen]
          · framecalc using hm1
        }
      · ftactic => {
          exfalso
          have hk_lt : st.1 < cnt.toNat := by
            have := hinv.hi
            omega
          have hv_lt : (vs_tmp[st.1]?.getD 0#32).toNat / 2 < h.d.mv.toNat := htmp_lt st.1 hk_lt
          have hlit_get : vs_tmp[st.1 % 2 ^ 32] = vs_tmp[st.1]?.getD 0#32 := by
            simp only [Nat.mod_eq_of_lt (show st.1 < 2 ^ 32 by omega)]
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [hlit_get, BitVec.toNat_ushiftRight] at hc
          simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one] at hc
          have hmod : (vs_tmp[st.1]?.getD 0#32).toNat / 2 % 2 ^ 64 =
              (vs_tmp[st.1]?.getD 0#32).toNat / 2 :=
            Nat.mod_eq_of_lt (by have := hmax_le; omega)
          omega
        }
      · ftactic => {
          have hst_eq : st.1 = cnt.toNat := by
            have := hinv.hi
            omega
          exact hafter m' st.2 (hst_eq ▸ hinv) hlen hm'
        }

/-- Loop 2 of `kissat_parse_clause`: filter false literals from `tmp_lits` and return `1` early
if any literal evaluates to true (`values[lit] > 0`). -/
public theorem ingest_loop2_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {tmpPtr valsPtr : BitVec 64} {cnt : BitVec 32} {after : Val i32 → Expr Val Cont [i64]}
    {h : Spec.FullHdr} {vs0 : Spec.ArrVals} {Rest : Mem 64 → Prop}
    (htmp_ptr : tmpPtr = h.tmp_lits)
    (hvals_ptr : valsPtr = h.values)
    (hbounds : ParseHdrBounds h)
    (hlens : Spec.Dense.ArrLensOk h parseClauseArrs vs0)
    (hcl0 : h.cur_level = 0#64)
    (hdm0 : h.dense_mode = 0#64)
    (hcnt_le : cnt.toNat ≤ h.cur_vars.toNat)
    (hwf : ∀ j, j < cnt.toNat → (vs0.tmp_lits[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hnd : (List.map (fun x => x.toNat / 2) (List.take cnt.toNat vs0.tmp_lits)).Nodup)
    (hvals_dom : ∀ l, l < 2 * h.cur_vars.toNat →
      vs0.values[l]?.getD 0#8 = 0#8 ∨
      vs0.values[l]?.getD 0#8 = 1#8 ∨
      vs0.values[l]?.getD 0#8 = 255#8)
    (hm : (array (t := i32) tmpPtr vs0.tmp_lits ⋆
      array (t := i8) valsPtr vs0.values ⋆ Rest) m)
    (hsat : ∀ (kept i : Nat) (tmp' : List (BitVec 32)) (m' : Mem 64),
      i < cnt.toNat →
      IngestFiltState h vs0.tmp_lits cnt.toNat kept i { vs0 with tmp_lits := tmp' } →
      vs0.values[(vs0.tmp_lits[i]?.getD 0#32).toNat]?.getD 0#8 = 1#8 →
      (array (t := i32) tmpPtr tmp' ⋆
        array (t := i8) valsPtr vs0.values ⋆ Rest) m' →
      Q (1#64, ()) m')
    (hafter : ∀ (kept : Nat) (tmp' : List (BitVec 32)) (m' : Mem 64),
      kept ≤ cnt.toNat →
      IngestFiltState h vs0.tmp_lits cnt.toNat kept cnt.toNat { vs0 with tmp_lits := tmp' } →
      (array (t := i32) tmpPtr tmp' ⋆
        array (t := i8) valsPtr vs0.values ⋆ Rest) m' →
      wp Γ Q X (after (BitVec.ofNat 32 kept)) m') :
    wp Γ Q X
      (Expr.group
        (fun Js : Tup Cont [[i32, i32]] =>
          Blocks.cons
            (fun p_10 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  args := (Arg.var p_10.snd.fst, Arg.var cnt, ()) }
                fun p_11 =>
                Expr.jnz (Arg.var p_11.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p_10.snd.fst, ()) }
                    fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, ()) }
                      fun p =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var tmpPtr, Arg.var p.fst, ()) }
                        fun p =>
                        Expr.load i32 (Arg.var p.fst) fun ld_6 =>
                          Expr.let_
                            { sig := [i32], code := OpCode.zext 32 64,
                              args := (Arg.var ld_6, ()) }
                            fun p =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var valsPtr, Arg.var p.fst, ()) }
                              fun p =>
                              Expr.load i8 (Arg.var p.fst) fun ld_7 =>
                                Expr.let_
                                  { sig := [i32], code := OpCode.trunc 32 8,
                                    args := (Arg.imm 0, ()) }
                                  fun p =>
                                  Expr.let_
                                    { sig := [i8], code := OpCode.sext 8 32,
                                      args := (Arg.var ld_7, ()) }
                                    fun p_12 =>
                                    Expr.let_
                                      { sig := [i8], code := OpCode.sext 8 32,
                                        args := (Arg.var p.fst, ()) }
                                      fun p =>
                                      Expr.let_
                                        { sig := [i32, i32],
                                          code := OpCode.cmp CmpOp.sgt i32 Ty.bool rfl,
                                          args := (Arg.var p_12.fst, Arg.var p.fst, ()) }
                                        fun p =>
                                        Expr.jnz (Arg.var p.fst)
                                          (Expr.ret (Arg.imm (t := i64) 1, ()))
                                          (Expr.group
                                            (fun _ : Tup Cont [[i32]] =>
                                              Blocks.cons
                                                (fun p =>
                                                  Expr.let_
                                                    { sig := [i32, i32],
                                                      code := OpCode.add i32,
                                                      args :=
                                                        (Arg.var p_10.snd.fst, Arg.imm 1, ()) }
                                                    fun p_13 =>
                                                    Expr.jump Js.fst
                                                      (Arg.var p.fst, Arg.var p_13.fst, ()))
                                                Blocks.nil)
                                            fun Js =>
                                            Expr.let_
                                              { sig := [i32], code := OpCode.trunc 32 8,
                                                args := (Arg.imm 0, ()) }
                                              fun p =>
                                              Expr.let_
                                                { sig := [i8], code := OpCode.sext 8 32,
                                                  args := (Arg.var ld_7, ()) }
                                                fun p_13 =>
                                                Expr.let_
                                                  { sig := [i8], code := OpCode.sext 8 32,
                                                    args := (Arg.var p.fst, ()) }
                                                  fun p =>
                                                  Expr.let_
                                                    { sig := [i32, i32],
                                                      code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                                      args :=
                                                        (Arg.var p_13.fst, Arg.var p.fst, ()) }
                                                    fun p =>
                                                    Expr.jnz (Arg.var p.fst)
                                                      (Expr.let_
                                                        { sig := [i32], code := OpCode.zext 32 64,
                                                          args := (Arg.var p_10.fst, ()) }
                                                        fun p =>
                                                        Expr.let_
                                                          { sig := [i64, i64],
                                                            code := OpCode.mul i64,
                                                            args := (Arg.var p.fst, Arg.imm 4, ()) }
                                                          fun p =>
                                                          Expr.let_
                                                            { sig := [i64, i64],
                                                              code := OpCode.add i64,
                                                              args := (Arg.var tmpPtr,
                                                                Arg.var p.fst, ()) }
                                                            fun p =>
                                                            Expr.store (Arg.var ld_6)
                                                              (Arg.var p.fst)
                                                              (Expr.let_
                                                                { sig := [i32, i32],
                                                                  code := OpCode.add i32,
                                                                  args :=
                                                                    (Arg.var p_10.fst, Arg.imm 1,
                                                                      ()) }
                                                                fun p =>
                                                                Expr.jump Js.fst
                                                                  (Arg.var p.fst, ())))
                                                      (Expr.jump Js.fst
                                                        (Arg.var p_10.fst, ()))))
                  (after p_10.fst))
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm (t := i32) 0, Arg.imm (t := i32) 0, ()))) m := by
  subst htmp_ptr hvals_ptr
  have hlt32 := parseHdrBounds_max_vars_lt32 hbounds
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hbounds.dense.cur_vars_le
  have hinit : IngestFiltState h vs0.tmp_lits cnt.toNat 0 0 vs0 :=
    ingest_filt_init hbounds hlens hcl0 hdm0 hcnt_le hwf hnd
  refine wp_while_state (ts := [i32, i32])
    (fun st : Nat × Nat × List (BitVec 32) => (BitVec.ofNat 32 st.1, BitVec.ofNat 32 st.2.1, ()))
    (fun st => cnt.toNat - st.2.1)
    (fun st m' =>
      st.2.2.length = h.max_vars.toNat ∧
      st.1 ≤ st.2.1 ∧
      st.2.1 ≤ cnt.toNat ∧
      IngestFiltState h vs0.tmp_lits cnt.toNat st.1 st.2.1 { vs0 with tmp_lits := st.2.2 } ∧
      (array (t := i32) h.tmp_lits st.2.2 ⋆
        array (t := i8) h.values vs0.values ⋆ Rest) m') ?_ ?_
  · intro J hJ
    exact hJ (0, 0, vs0.tmp_lits) m
      ⟨hlens .tmp_lits (by decide), Nat.le_refl 0, Nat.zero_le _, hinit, hm⟩
  · intro J ⟨kept, i, tmp⟩ m' ⟨hlen_tmp, hkept_le, hi_le, hinv, hm'⟩ hrec
    dsimp only at hlen_tmp hkept_le hi_le hinv hm' ⊢
    have h0_len : vs0.tmp_lits.length = h.max_vars.toNat := hlens .tmp_lits (by decide)
    have hvals_len : vs0.values.length = 2 * h.max_vars.toNat :=
      hinv.lens .values (by decide)
    sym =>
      fsteps
      · ftactic => {
          have hi_lt : i < cnt.toNat := by
            have : i < 2 ^ 32 := by omega
            rwa [Nat.mod_eq_of_lt this] at hc
          have hidx_mod : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
          have hidx_i : (BitVec.setWidth 64 (BitVec.ofNat 32 i)).toNat = i := by
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hidx_mod]
            exact Nat.mod_eq_of_lt (by omega)
          have htmp_i : tmp[i]?.getD 0#32 = vs0.tmp_lits[i]?.getD 0#32 :=
            hinv.hsuffix i (Nat.le_refl i) hi_lt
          have hi_lt_len : i < tmp.length := by rw [hlen_tmp]; omega
          have hlit_eq : tmp[(BitVec.setWidth 64 (BitVec.ofNat 32 i)).toNat] =
              vs0.tmp_lits[i]?.getD 0#32 := by
            simp only [hidx_i]
            have hget := List.getElem?_eq_getElem (l := tmp) (i := i) hi_lt_len
            rw [← Option.getD_some (a := tmp[i]) (b := 0#32), ← hget]
            exact htmp_i
          have hlit_eq_mod : tmp[i % 2 ^ 32] = vs0.tmp_lits[i]?.getD 0#32 := by
            simp only [hidx_mod]
            have hget := List.getElem?_eq_getElem (l := tmp) (i := i) hi_lt_len
            rw [← Option.getD_some (a := tmp[i]) (b := 0#32), ← hget]
            exact htmp_i
          have hlit_lt : (vs0.tmp_lits[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
            hwf i hi_lt
          have hlit_vlen : (BitVec.setWidth 64 (tmp[(BitVec.setWidth 64
              (BitVec.ofNat 32 i)).toNat])).toNat < vs0.values.length := by
            rw [hlit_eq, BitVec.toNat_setWidth, hvals_len]
            have h32 : (vs0.tmp_lits[i]?.getD 0#32).toNat < 2 ^ 32 := BitVec.isLt _
            rw [Nat.mod_eq_of_lt (by have := hcv_le; omega)]
            omega
          have hlt_v : (vs0.tmp_lits[i]?.getD 0#32).toNat < vs0.values.length := by
            rw [hvals_len]; omega
          have hval_get : vs0.values[tmp[i % 2 ^ 32].toNat] =
              vs0.values[(vs0.tmp_lits[i]?.getD 0#32).toNat]?.getD 0#8 := by
            simp only [hlit_eq_mod]
            have hget := List.getElem?_eq_getElem (l := vs0.values)
              (i := (vs0.tmp_lits[i]?.getD 0#32).toNat) hlt_v
            rw [← Option.getD_some
              (a := vs0.values[(vs0.tmp_lits[i]?.getD 0#32).toNat]) (b := 0#8), ← hget]
          have h_s0 : (0#32).slt (BitVec.signExtend 32 0#8) = false := by decide
          have h_s1 : (0#32).slt (BitVec.signExtend 32 1#8) = true := by decide
          have h_s255 : (0#32).slt (BitVec.signExtend 32 255#8) = false := by decide
          have h_e0 : (BitVec.signExtend 32 0#8 ==
            BitVec.signExtend 32 (BitVec.setWidth 8 0#32)) = true := by decide
          have h_e255 : (BitVec.signExtend 32 255#8 ==
            BitVec.signExtend 32 (BitVec.setWidth 8 0#32)) = false := by decide
          sym =>
            fsteps
            · ftactic => {
                rcases hvals_dom (vs0.tmp_lits[i]?.getD 0#32).toNat hlit_lt with hv | hv | hv
                · exfalso; simp only [hval_get, hv, h_s0] at *; contradiction
                · exact hsat kept i tmp m' hi_lt hinv hv hm'
                · exfalso; simp only [hval_get, hv, h_s255] at *; contradiction
              }
            · ftactic => {
                rename_i m1 pk hpkeq hpklen hm1
                rcases hvals_dom (vs0.tmp_lits[i]?.getD 0#32).toNat hlit_lt with hv | hv | hv
                · have hstep := ingest_filt_step_keep hinv hi_lt htmp_i.symm hv
                  have hkept_mod : (BitVec.ofNat 32 kept).toNat = kept := by
                    rw [BitVec.toNat_ofNat]
                    exact Nat.mod_eq_of_lt (by omega)
                  have hbi : (BitVec.ofNat 32 i).toNat = i := by
                    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                  have hlt_bi : (BitVec.ofNat 32 i).toNat < tmp.length := by
                    rw [hbi]; exact hi_lt_len
                  have hlit_bv : tmp[(BitVec.ofNat 32 i).toNat] = tmp[i]?.getD 0#32 := by
                    simp only [hbi]
                    have hget := List.getElem?_eq_getElem (l := tmp) (i := i) hi_lt_len
                    rw [← Option.getD_some (a := tmp[i]) (b := 0#32), ← hget]
                  have hpk' : pk = tmp.set kept (tmp[i]?.getD 0#32) := by
                    rw [hpkeq, hkept_mod, hlit_bv]
                  have hvs' : ({ vs0 with tmp_lits := tmp.set kept (vs0.tmp_lits[i]?.getD 0#32) } :
                      Spec.ArrVals) = { vs0 with tmp_lits := pk } := by
                    rw [hpk', htmp_i]
                  have hbv1 : BitVec.ofNat 32 kept + 1 = BitVec.ofNat 32 (kept + 1) := by
                    simp [BitVec.ofNat_add]
                  have hbv2 : BitVec.ofNat 32 i + 1 = BitVec.ofNat 32 (i + 1) := by
                    simp [BitVec.ofNat_add]
                  rw [hbv1, hbv2]
                  refine hrec (kept + 1, i + 1, pk) m1
                    (Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self i))
                    ⟨hpklen.trans hlen_tmp, Nat.succ_le_succ hkept_le, hi_lt, ?_, ?_⟩
                  · exact hvs' ▸ hstep
                  · framecalc using hm1
                · exfalso; simp only [hval_get, hv, h_s1] at *; contradiction
                · exfalso; simp only [hval_get, hv, h_e255] at *; contradiction
              }
            · ftactic => {
                rcases hvals_dom (vs0.tmp_lits[i]?.getD 0#32).toNat hlit_lt with hv | hv | hv
                · exfalso; simp only [hval_get, hv, h_e0] at *; contradiction
                · exfalso; simp only [hval_get, hv, h_s1] at *; contradiction
                · have hstep := ingest_filt_step_skip hinv hi_lt
                    (by dsimp only; rw [htmp_i]; exact hv)
                  have hbv2 : BitVec.ofNat 32 i + 1 = BitVec.ofNat 32 (i + 1) := by
                    simp [BitVec.ofNat_add]
                  rw [hbv2]
                  refine hrec (kept, i + 1, tmp) m'
                    (Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self i))
                    ⟨hlen_tmp, Nat.le_succ_of_le hkept_le, hi_lt, hstep, hm'⟩
              }
        }
      · ftactic => {
          have hst_eq : i = cnt.toNat := by
            have : i < 2 ^ 32 := by omega
            rw [Nat.mod_eq_of_lt this] at hc
            omega
          exact hafter kept tmp m' (hst_eq ▸ hkept_le) (hst_eq ▸ hinv) hm'
        }

/-- Loop 3 of `kissat_parse_clause`: activate every variable in `tmp_lits[0 .. kept-1]`. -/
public theorem ingest_loop3_wp {F : ParseExtraFrame} {strict : Bool} {Γ : Env}
    {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hp tmpPtr : BitVec 64} {kept : BitVec 32} {after : Expr Val Cont [i64]}
    {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 : Spec.FullHdr} {vs0 : Spec.ArrVals} {Rest : Mem 64 → Prop}
    (htmp_ptr : tmpPtr = h0.tmp_lits)
    (hact : Spec.Le (activateLiteralCallSpecWith F strict)
      (Γ "kissat_activate_literal" [i64, i32] []))
    (hbounds0 : ParseHdrBounds h0)
    (hlens0 : Spec.Dense.ArrLensOk h0 parseClauseArrs vs0)
    (hsp0 : ParseSparseInvW F0 F_cur h0 vs0)
    (hkept_le : kept.toNat ≤ h0.cur_vars.toNat)
    (hm : (ParseClauseMem hp h0 vs0 ⋆ F hp h0 ⋆ Rest) m)
    (hafter : ∀ (h' : Spec.FullHdr) (vs' : Spec.ArrVals) (m' : Mem 64),
      h0.CfgEq h' →
      ParseClauseBodyHdrPres h0 h' →
      (strict = true → ParseClauseTailPres h0 h') →
      ParseHdrBounds h' →
      Spec.Dense.ArrLensOk h' parseClauseArrs vs' →
      ParseSparseInvW F0 F_cur h' vs' →
      vs'.tmp_lits = vs0.tmp_lits →
      vs'.values = vs0.values →
      vs'.frame_dec = vs0.frame_dec →
      h'.tmp_lits = h0.tmp_lits →
      h'.cur_vars = h0.cur_vars →
      h'.d = h0.d →
      h'.extend_len = h0.extend_len →
      h'.trail_end = h0.trail_end →
      (ParseClauseMem hp h' vs' ⋆ F hp h' ⋆ Rest) m' →
      wp Γ Q X after m') :
    wp Γ Q X
      (Expr.group
        (fun Js : Tup Cont [[i32]] =>
          Blocks.cons
            (fun p_12 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                  args := (Arg.var p_12.fst, Arg.var kept, ()) }
                fun p_13 =>
                Expr.jnz (Arg.var p_13.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p_12.fst, ()) }
                    fun p_14 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_14.fst, Arg.imm 4, ()) }
                      fun p_15 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var tmpPtr, Arg.var p_15.fst, ()) }
                        fun p_16 =>
                        Expr.load i32 (Arg.var p_16.fst) fun ld =>
                          Expr.let_
                            { sig := [i32, i32], code := OpCode.lshr i32,
                              args := (Arg.var ld, Arg.imm 1, ()) }
                            fun p_17 =>
                            Expr.call (as := [i64, i32]) (bs := []) "kissat_activate_literal"
                              (Arg.var (V := Val) (t := i64) hp, Arg.var p_17.fst, ())
                              fun _ =>
                              Expr.let_
                                { sig := [i32, i32], code := OpCode.add i32,
                                  args := (Arg.var p_12.fst, Arg.imm 1, ()) }
                                fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
                  after)
            Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm (t := i32) 0, ()))) m := by
  subst htmp_ptr
  have hlt32_0 := parseHdrBounds_max_vars_lt32 hbounds0
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hbounds0.dense.cur_vars_le
  refine wp_while_state1 (t := i32)
    (fun st : Nat × Spec.FullHdr × Spec.ArrVals => BitVec.ofNat 32 st.1)
    (fun st => kept.toNat - st.1)
    (fun st m' =>
      st.1 ≤ kept.toNat ∧
      h0.CfgEq st.2.1 ∧
      ParseClauseBodyHdrPres h0 st.2.1 ∧
      (strict = true → ParseClauseTailPres h0 st.2.1) ∧
      ParseHdrBounds st.2.1 ∧
      Spec.Dense.ArrLensOk st.2.1 parseClauseArrs st.2.2 ∧
      ParseSparseInvW F0 F_cur st.2.1 st.2.2 ∧
      st.2.2.tmp_lits = vs0.tmp_lits ∧
      st.2.2.values = vs0.values ∧
      st.2.2.frame_dec = vs0.frame_dec ∧
      st.2.1.tmp_lits = h0.tmp_lits ∧
      st.2.1.cur_vars = h0.cur_vars ∧
      st.2.1.d = h0.d ∧
      st.2.1.extend_len = h0.extend_len ∧
      st.2.1.trail_end = h0.trail_end ∧
      (ParseClauseMem hp st.2.1 st.2.2 ⋆ F hp st.2.1 ⋆ Rest) m') ?_ ?_
  · intro J hJ
    exact hJ (0, h0, vs0) m
      ⟨Nat.zero_le _, rfl, parseClauseBodyHdrPres_refl h0, fun _ => parseClauseTailPres_refl h0,
       hbounds0, hlens0, hsp0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩
  · intro J ⟨k, h, vs⟩ m'
      ⟨hk_le, hcfg, hpres, htail, hbounds, hlens, hsp,
        htmp_eq, hvals_eq, hfd_eq, hptr_eq, hcv_eq, hd_eq, helen_eq, hte_eq, hm'⟩ hrec
    dsimp only at *
    sym =>
      fsteps
      · ftactic => {
          have hk_lt : k < kept.toNat := by
            have : k < 2 ^ 32 := by omega
            rwa [Nat.mod_eq_of_lt this] at hc
          have htmp_len : vs.tmp_lits.length = h.max_vars.toNat := hlens .tmp_lits (by decide)
          have hcv_le' : h0.cur_vars.toNat ≤ h.max_vars.toNat := hcv_eq ▸ hbounds.dense.cur_vars_le
          have hlt32 := parseHdrBounds_max_vars_lt32 hbounds
          have hk_lt_len : k < vs.tmp_lits.length := by rw [htmp_len]; omega
          have hm_tmp := parseClauseMem_carve_sub [.tmp_lits]
            (by decide) (by decide) hp h vs (F hp h ⋆ Rest) m' (sep_cast hm' (by ac_rfl))
          rw [Spec.ArrSet.cons, Spec.ArrSet.nil, Spec.arrAtom_eq_array,
            Std.ExtHashMap.sep_emp] at hm_tmp
          dsimp only [Spec.ArrayFieldTag.ptr, Spec.ArrVals.get] at hm_tmp
          rw [hptr_eq] at hm_tmp
          have hm_tmp' : (array (t := i32) h0.tmp_lits vs.tmp_lits ⋆
              (Eq (h.toBytes.At hp) ⋆ Spec.ArrSet h (List.filter
                (fun x => decide ¬x ∈ [Spec.ArrayFieldTag.tmp_lits]) parseClauseArrs) vs ⋆
                F hp h ⋆ Rest)) m' := sep_cast hm_tmp (by ac_rfl)
          have haddr : h0.tmp_lits + BitVec.setWidth 64 (BitVec.ofNat 32 k) * 4#64 =
              h0.tmp_lits + BitVec.ofNat 64 (i32.bytes * k) := by
            congr 1
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
              Ty.bytes, Ty.size]
            rw [Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega),
              Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt (show 4 < 2 ^ 64 by decide),
              Nat.mod_eq_of_lt (show (32 + 7) / 8 * k < 2 ^ 64 by omega)]
            omega
          have hload := loadVal_array (t := i32) (i := k) (by decide) hk_lt_len hm_tmp'
          rw [← haddr] at hload
          dsimp only
          refine FC.C0Stepper.wp_load_of _ _ _ _ _ _ m' vs.tmp_lits[k] hload ?_
          sym =>
            fsteps
            · ftactic => {
                refine wp_call_of_spec _ _ (hact _ m' _ _ ?_)
                refine ⟨h, vs, Rest, hbounds, hlens, hm', ?_⟩
                dsimp only
                intro h1 vs1 m1 hbh1 hth1 hd1 hcv1 hal1 hwl1 hte1 hel1 hlens1 hnact hm1
                have hpres' := ingest_activateCall_pres hbh1 hd1 hcv1 hal1 hwl1 hte1 hel1
                  hbounds hlens hsp hlens1 hnact
                obtain ⟨hcfg1, _, hbounds1, _, hsp1, htmp1, hvals1, hfd1⟩ := hpres'
                sym =>
                  fsteps
                  · ftactic => {
                      have hbv : BitVec.ofNat 32 k + 1 = BitVec.ofNat 32 (k + 1) := by
                        simp [BitVec.ofNat_add]
                      rw [hbv]
                      refine hrec (k + 1, h1, vs1) m1
                        (Nat.sub_lt_sub_left hk_lt (Nat.lt_succ_self k))
                        ⟨hk_lt, hpres.cfg.trans hcfg1,
                         parseClauseBodyHdrPres_trans hpres hbh1,
                         fun hs => parseClauseTailPres_trans (htail hs) (hth1 hs),
                         hbounds1, hlens1, hsp1,
                         htmp1.trans htmp_eq, hvals1.trans hvals_eq, hfd1.trans hfd_eq,
                         (congrArg Spec.FullHdrCfg.tmp_lits hcfg1).trans hptr_eq,
                         hcv1.trans hcv_eq, hd1.trans hd_eq, hel1.trans helen_eq,
                         hte1.trans hte_eq, hm1⟩
                    }
              }
        }
      · ftactic => {
          exact hafter h vs m' hcfg hpres htail hbounds hlens hsp
            htmp_eq hvals_eq hfd_eq hptr_eq hcv_eq hd_eq helen_eq hte_eq hm'
        }

/-- Five-array carved footprint used across Loop 0 of `kissat_parse_clause`. -/
@[expose] public def loop0Arrs : List Spec.ArrayFieldTag :=
  [.values, .mark, .tmp_lits, .frame_dec, .watch_vec]

public theorem loop0Arrs_sub_parseClause : loop0Arrs ⊆ parseClauseArrs := by decide
public theorem loop0Arrs_nodup : loop0Arrs.Nodup := by decide

/-- Tumble/identity mapping step for a single parsed literal `l < 2 * h0.d.mv.toNat` in Loop 0,
entering join point `Js_2 (false, ilit, ivar)`. -/
public theorem ingest_loop0_tumble_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {Js_2 : Tup Cont [[Ty.bool, i32, i32]]} {Js_out : Tup Cont [[i32, Ty.bool, Ty.bool]]}
    {hp valsPtr frameDecPtr : BitVec 64} {cnt : BitVec 32} {taut tumFlag : Bool}
    {e_lit e_var : BitVec 32}
    {accCnf : Std.Sat.CNF Nat} {F_cur : List (List Nat)}
    {h0 h : Spec.FullHdr} {vs0 vs : Spec.ArrVals} {acc : List Nat} {l : Nat}
    {Rest : Mem 64 → Prop}
    (hvals_ptr : valsPtr = h0.values)
    (hfd_ptr : frameDecPtr = h0.frame_dec)
    (htum_flag : tumFlag = decide (h0.d.mv.toNat < h0.extend_cap.toNat))
    (helit_eq : e_lit = BitVec.setWidth 32 (BitVec.ofNat 64 l))
    (hevar_eq : e_var = e_lit >>> 1)
    (hl_lt : l < 2 * h0.d.mv.toNat)
    (hcs : IngestClauseState accCnf F_cur h0 vs0 acc cnt taut h vs)
    (hcfg : h0.CfgEq h)
    (hptrs : h.values = h0.values ∧ h.frame_dec = h0.frame_dec ∧ h.watch_vec = h0.watch_vec)
    (hm : (Eq (h.At hp) ⋆ array (t := i8) h0.values vs.values ⋆
      array (t := i32) h0.frame_dec vs.frame_dec ⋆
      array (t := i32) h0.watch_vec vs.watch_vec ⋆ Rest) m)
    (hJs2 : ∀ (h' : Spec.FullHdr) (vs' : Spec.ArrVals) (ilit ivar : BitVec 32) (m' : Mem 64),
      IngestClauseState accCnf F_cur h0 vs0 acc cnt taut h' vs' →
      h0.CfgEq h' →
      h'.d = h.d ∧ h'.values = h0.values ∧ h'.frame_dec = h0.frame_dec ∧
        h'.watch_vec = h0.watch_vec ∧ h'.mark = h.mark ∧ h'.tmp_lits = h.tmp_lits →
      vs'.mark = vs.mark →
      vs'.tmp_lits = vs.tmp_lits →
      (∀ a, a ∉ loop0Arrs → vs'.get a = vs.get a) →
      (decide (h0.d.mv.toNat < h0.extend_cap.toNat) = true →
        vs'.frame_dec[l / 2]?.getD 4294967295#32 ≠ 4294967295#32) →
      ilit.toNat = tumbleLit (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs'.frame_dec l →
      ivar.toNat = ilit.toNat / 2 →
      (Eq (h'.At hp) ⋆ array (t := i8) h0.values vs'.values ⋆
        array (t := i32) h0.frame_dec vs'.frame_dec ⋆
        array (t := i32) h0.watch_vec vs'.watch_vec ⋆ Rest) m' →
      Js_2.fst (false, ilit, ivar, ()) m') :
    wp Γ Q X
      (Expr.jnz (Arg.var tumFlag)
        (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var e_var, ()) }
          fun p_16 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_16.fst, Arg.imm 4, ()) } fun p_17 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var frameDecPtr, Arg.var p_17.fst, ()) } fun p_18 =>
          Expr.load i32 (Arg.var p_18.fst) fun ld =>
          Expr.group
            (fun _Js : Tup Cont [[Ty.bool, i32]] =>
              Blocks.cons
                (fun p =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                              args := (Arg.var p.snd.fst, Arg.imm 1, ()) } fun p_19 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                              args := (Arg.var e_lit, Arg.imm 1, ()) } fun p_20 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                              args := (Arg.var p_19.fst, Arg.var p_20.fst, ()) } fun p_21 =>
                  Expr.jump Js_2.fst (Arg.var p.fst, Arg.var p_21.fst, Arg.var p.snd.fst, ()))
                Blocks.nil)
            fun Js_3 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                        args := (Arg.var ld, Arg.imm 4294967295, ()) } fun p_19 =>
            Expr.jnz (Arg.var p_19.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var hp, Arg.imm 912, ()) } fun p_20 =>
               Expr.load i64 (Arg.var p_20.fst) fun ld =>
               Expr.load i64 (Arg.var hp) fun ld_8 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                           args := (Arg.var ld, Arg.var ld_8, ()) } fun p_21 =>
               Expr.jnz (Arg.var p_21.fst)
                 (Expr.jump Js_out.fst (Arg.var cnt, Arg.var taut, Arg.imm true, ()))
                 (Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var ld, ()) }
                    fun p_22 =>
                  Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                              args := (Arg.var e_var, ()) } fun p_23 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p_23.fst, Arg.imm 4, ()) } fun p_24 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var frameDecPtr, Arg.var p_24.fst, ()) } fun p_25 =>
                  Expr.store (Arg.var p_22.fst) (Arg.var p_25.fst)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var ld, Arg.imm 1, ()) } fun p_26 =>
                     Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var hp, Arg.imm 912, ()) } fun p_27 =>
                     Expr.store (Arg.var p_26.fst) (Arg.var p_27.fst)
                       (Expr.group
                          (fun _ : Tup Cont [[]] =>
                            Blocks.cons
                              (fun _ => Expr.jump Js_3.fst (Arg.imm false, Arg.var p_22.fst, ()))
                              Blocks.nil)
                          fun Js =>
                          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                        args := (Arg.var hp, Arg.imm 776, ()) } fun p_28 =>
                          Expr.load i64 (Arg.var p_28.fst) fun ld_9 =>
                          Expr.let_ { sig := [i64, i64],
                                        code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl,
                                        args := (Arg.var ld_9, Arg.var ld, ()) } fun p_29 =>
                          Expr.jnz (Arg.var p_29.fst)
                            (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                                           args := (Arg.imm 1, ()) } fun p_30 =>
                             Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                                           args := (Arg.var ld, Arg.var p_30.fst, ()) } fun p_31 =>
                             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                           args := (Arg.var valsPtr, Arg.var p_31.fst, ()) }
                               fun p_32 =>
                             Expr.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                           args := (Arg.imm 0, ()) } fun p_33 =>
                             Expr.store (Arg.var p_33.fst) (Arg.var p_32.fst)
                               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                             args := (Arg.var p_31.fst, Arg.imm 1, ()) } fun p_34 =>
                                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                              args := (Arg.var valsPtr, Arg.var p_34.fst, ()) }
                                  fun p_35 =>
                                Expr.let_ { sig := [i32], code := OpCode.trunc 32 8,
                                              args := (Arg.imm 0, ()) } fun p_36 =>
                                Expr.store (Arg.var p_36.fst) (Arg.var p_35.fst)
                                  (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                args := (Arg.var hp, Arg.imm 104, ()) } fun p_37 =>
                                   Expr.load i64 (Arg.var p_37.fst) fun ld_10 =>
                                   Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                                                 args := (Arg.imm 1, ()) } fun p_38 =>
                                   Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                                                 args := (Arg.var p_31.fst, Arg.var p_38.fst, ()) }
                                     fun p_39 =>
                                   Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                                 args := (Arg.var p_39.fst, Arg.imm 4, ()) }
                                     fun p_40 =>
                                   Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                 args := (Arg.var ld_10, Arg.var p_40.fst, ()) }
                                     fun p_41 =>
                                   Expr.store (Arg.imm (t := i32) 0) (Arg.var p_41.fst)
                                     (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                                                   args := (Arg.imm 1, ()) } fun p_42 =>
                                      Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                                                    args :=
                                                      (Arg.var p_31.fst, Arg.var p_42.fst, ()) }
                                        fun p_43 =>
                                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                    args := (Arg.var p_43.fst, Arg.imm 1, ()) }
                                        fun p_44 =>
                                      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                                    args := (Arg.var p_44.fst, Arg.imm 4, ()) }
                                        fun p_45 =>
                                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                    args := (Arg.var ld_10, Arg.var p_45.fst, ()) }
                                        fun p_46 =>
                                      Expr.store (Arg.imm (t := i32) 0) (Arg.var p_46.fst)
                                        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                      args := (Arg.var p_31.fst, Arg.imm 1, ()) }
                                          fun p_47 =>
                                         Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                                                       args := (Arg.imm 1, ()) } fun p_48 =>
                                         Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                                                       args :=
                                                         (Arg.var p_47.fst, Arg.var p_48.fst, ()) }
                                           fun p_49 =>
                                         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                                       args := (Arg.var p_49.fst, Arg.imm 4, ()) }
                                           fun p_50 =>
                                         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                       args := (Arg.var ld_10,
  Arg.var p_50.fst, ()) }
                                           fun p_51 =>
                                         Expr.store (Arg.imm (t := i32) 0) (Arg.var p_51.fst)
                                           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                         args := (Arg.var p_31.fst, Arg.imm 1, ()) }
                                             fun p_52 =>
                                            Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                                                          args := (Arg.imm 1, ()) } fun p_53 =>
                                            Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                                                          args :=
                                                            (Arg.var p_52.fst,
  Arg.var p_53.fst, ()) }
                                              fun p_54 =>
                                            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                          args := (Arg.var p_54.fst,
  Arg.imm 1, ()) }
                                              fun p_55 =>
                                            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                                          args := (Arg.var p_55.fst,
  Arg.imm 4, ()) }
                                              fun p_56 =>
                                            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                          args :=
                                                            (Arg.var ld_10, Arg.var p_56.fst, ()) }
                                              fun p_57 =>
                                            Expr.store (Arg.imm (t := i32) 0) (Arg.var p_57.fst)
                                              (Expr.let_ { sig := [i64, i64],
                                                            code := OpCode.add i64,
                                                            args := (Arg.var ld, Arg.imm 1, ()) }
                                                fun p_58 =>
                                               Expr.let_ { sig := [i64, i64],
                                                             code := OpCode.add i64,
                                                             args := (Arg.var hp, Arg.imm 776, ()) }
                                                 fun p =>
                                                 Expr.store (Arg.var p_58.fst) (Arg.var p.fst)
                                                   (Expr.jump Js.fst ()))))))))
                            (Expr.jump Js.fst ())))))
              (Expr.jump Js_3.fst (Arg.imm false, Arg.var ld, ())))
        (Expr.jump Js_2.fst (Arg.imm false, Arg.var e_lit, Arg.var e_var, ()))) m := by
  subst hvals_ptr hfd_ptr htum_flag helit_eq hevar_eq
  rcases hptrs with ⟨hvp, hfdp, hwvp⟩
  have hbounds := hcs.bounds
  have hlens := hcs.lens
  have hmv_eq : h.d.mv = h0.d.mv := hcs.hd_mv
  have hmv_lt_dim : h0.d.mv.toNat < Ref.dimacsBound := hmv_eq ▸ hbounds.mv_lt
  have hdim_eq : Ref.dimacsBound = 2 ^ 28 := rfl
  have hmv_28 : h0.d.mv.toNat < 2 ^ 28 := hdim_eq ▸ hmv_lt_dim
  have hmv_max : h0.d.mv.toNat ≤ h.max_vars.toNat := hmv_eq ▸ hbounds.mv_le_max
  have hlt32 := parseHdrBounds_max_vars_lt32 hbounds
  have hbv := ing_tumble_bv_aux (n := h.extend_len.toNat) (l := l)
    (by have := hcs.hext_le; have := hbounds.extend_cap_lt; rw [hdim_eq] at *; omega)
    (by omega)
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlens .values (by decide)
  have hfd_len : vs.frame_dec.length = h.max_vars.toNat + 1 := hlens .frame_dec (by decide)
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlens .watch_vec (by decide)
  by_cases htum : decide (h0.d.mv.toNat < h0.extend_cap.toNat) = true
  · refine wp_jnz_bool true htum (fun _ => ?_) (fun hno => absurd hno (by simp))
    have hevar_lt : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 l) >>> 1)).toNat <
        vs.frame_dec.length := by
      rw [hbv.2.2.2.2.2, hfd_len]; omega
    have hfd_get32 : vs.frame_dec[(BitVec.setWidth 32 (BitVec.ofNat 64 l) >>> 1).toNat] =
        vs.frame_dec[l / 2]?.getD 4294967295#32 := by
      simp only [hbv.2.2.2.2.1]
      rw [← Option.getD_some (a := vs.frame_dec[l / 2]) (b := 4294967295#32),
        ← List.getElem?_eq_getElem (by rw [hfd_len]; omega)]
    sym =>
      fsteps
      · ftactic => {
          exfalso
          have hc_eq : vs.frame_dec[(BitVec.setWidth 32 (BitVec.ofNat 64 l) >>> 1).toNat] =
              4294967295#32 := by assumption
          have hc_le : h.d.mv.toNat ≤ h.extend_len.toNat := by assumption
          rw [hfd_get32] at hc_eq
          obtain ⟨hnxt_lt, -⟩ := ingest_cs_tumble_map hcs htum (by omega) hc_eq
          rw [hmv_eq] at hc_le
          omega
        }
      · ftactic => {
          rename_i hc_eq _ _ fd1 hfd1 _ _ _ _ _ v1 hv1 _ _ _ v2 hv2 _ _ _
            w1 hw1 _ _ _ w2 hw2 _ _ _ w3 hw3 _ _ _ w4 hw4 _ _ m9 hm9
          have hfd_unm : vs.frame_dec[l / 2]?.getD 4294967295#32 = 4294967295#32 := by
            rw [← hfd_get32]; exact hc_eq
          obtain ⟨hnxt_lt, hfd_new, hfd_ne, hcs'⟩ :=
            ingest_cs_tumble_map hcs htum (by omega) hfd_unm
          have h64 : BitVec.ofNat 64 h.extend_len.toNat = h.extend_len :=
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          have h32 : BitVec.setWidth 32 h.extend_len = BitVec.ofNat 32 h.extend_len.toNat :=
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
          have hfd_eq : fd1 = vs.frame_dec.set (l / 2) (BitVec.ofNat 32 h.extend_len.toNat) := by
            rw [hfd1, hbv.2.2.2.2.1, h32]
          have hv1_idx : (h.extend_len <<< 1).toNat / 1 = 2 * h.extend_len.toNat := by
            simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
          have hv2_idx : (h.extend_len <<< 1 + 1#64).toNat / 1 = 2 * h.extend_len.toNat + 1 := by
            simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
          have hv_eq : v2 = (vs.values.set (2 * h.extend_len.toNat) 0#8).set
              (2 * h.extend_len.toNat + 1) 0#8 := by
            rw [hv2, hv1, hv1_idx, hv2_idx]
          have hw1_idx : (h.extend_len <<< 1 <<< 1 * 4#64).toNat / 4 =
              4 * h.extend_len.toNat := by
            simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
          have hw2_idx : ((h.extend_len <<< 1 <<< 1 + 1#64) * 4#64).toNat / 4 =
              4 * h.extend_len.toNat + 1 := by
            simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
              Nat.shiftLeft_eq]; omega
          have hw3_idx : ((h.extend_len <<< 1 + 1#64) <<< 1 * 4#64).toNat / 4 =
              4 * h.extend_len.toNat + 2 := by
            simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
              Nat.shiftLeft_eq]; omega
          have hw4_idx : (((h.extend_len <<< 1 + 1#64) <<< 1 + 1#64) * 4#64).toNat / 4 =
              4 * h.extend_len.toNat + 3 := by
            simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
              Nat.shiftLeft_eq]; omega
          have hw_eq : w4 = (((vs.watch_vec.set (4 * h.extend_len.toNat) 0#32).set
              (4 * h.extend_len.toNat + 1) 0#32).set
              (4 * h.extend_len.toNat + 2) 0#32).set
              (4 * h.extend_len.toNat + 3) 0#32 := by
            rw [hw4, hw3, hw2, hw1, hw1_idx, hw2_idx, hw3_idx, hw4_idx]
          have hext1 : h.extend_len + 1#64 = BitVec.ofNat 64 (h.extend_len.toNat + 1) := by
            apply BitVec.eq_of_toNat_eq
            have hmod : h.extend_len.toNat + 1 < 2 ^ 64 := by omega
            simp [BitVec.toNat_add, Nat.mod_eq_of_lt hmod]
          rw [hext1, hv_eq, hfd_eq, hw_eq] at hm9
          have hfd_lt : (vs.frame_dec.set (l / 2)
              (BitVec.ofNat 32 h.extend_len.toNat))[l / 2]?.getD 4294967295#32 =
              BitVec.ofNat 32 h.extend_len.toNat := hfd_new
          have hnxt32 : (BitVec.ofNat 32 h.extend_len.toNat).toNat < h0.d.mv.toNat := by
            have hmod32 : h.extend_len.toNat < 2 ^ 32 := by omega
            simpa [Nat.mod_eq_of_lt hmod32] using hnxt_lt
          have hilit := ing_tumble_ilit_eq htum (by rw [hfd_lt]; exact hnxt32)
            rfl hbv.2.2.2.1 (by omega)
          have hilit' : (BitVec.setWidth 32 h.extend_len <<< 1 |||
              BitVec.setWidth 32 (BitVec.ofNat 64 l) &&& 1).toNat =
              tumbleLit (decide (h0.d.mv.toNat < h0.extend_cap.toNat))
                (vs.frame_dec.set (l / 2) (BitVec.ofNat 32 h.extend_len.toNat)) l := by
            simpa only [h32, hfd_lt] using hilit.1
          have hiv_eq : (BitVec.setWidth 32 h.extend_len).toNat =
              (BitVec.setWidth 32 h.extend_len <<< 1 |||
              BitVec.setWidth 32 (BitVec.ofNat 64 l) &&& 1).toNat / 2 := by
            rw [h32]
            simpa only [hfd_lt] using hilit.2.symm
          have hoth_t : ∀ a, a ∉ loop0Arrs →
              ({ vs with
                values := (vs.values.set (2 * h.extend_len.toNat) 0#8).set
                  (2 * h.extend_len.toNat + 1) 0#8,
                frame_dec := vs.frame_dec.set (l / 2) (BitVec.ofNat 32 h.extend_len.toNat),
                watch_vec :=
                  (((vs.watch_vec.set (4 * h.extend_len.toNat) 0#32).set
                    (4 * h.extend_len.toNat + 1) 0#32).set
                    (4 * h.extend_len.toNat + 2) 0#32).set
                    (4 * h.extend_len.toNat + 3) 0#32 } : Spec.ArrVals).get a =
              vs.get a := by
            intro a ha
            have hnv : a ≠ .values := fun e => ha (by simp [loop0Arrs, e])
            have hnf : a ≠ .frame_dec := fun e => ha (by simp [loop0Arrs, e])
            have hnw : a ≠ .watch_vec := fun e => ha (by simp [loop0Arrs, e])
            cases a <;> simp only [Spec.ArrVals.get] <;>
              first | rfl | exact absurd rfl hnv | exact absurd rfl hnf | exact absurd rfl hnw
          refine hJs2 _ _ _ _ m9 hcs' hcfg
            ⟨rfl, hvp, hfdp, hwvp, rfl, rfl⟩ rfl rfl hoth_t (fun _ => hfd_ne) hilit' hiv_eq ?_
          framecalc
        }
      · ftactic => {
          exfalso
          have hc_nle : ¬ h.cur_vars.toNat ≤ h.extend_len.toNat := by assumption
          have hcv_eq : h.cur_vars.toNat = h.extend_len.toNat := by
            have := hcs.hcv; simp [of_decide_eq_true htum] at this; exact this
          exact hc_nle (Nat.le_of_eq hcv_eq)
        }
      · ftactic => {
          have hc_neq : ¬ vs.frame_dec[(BitVec.setWidth 32 (BitVec.ofNat 64 l) >>> 1).toNat] =
              4294967295#32 := by assumption
          have hfd_get : vs.frame_dec[(BitVec.setWidth 64
              (BitVec.setWidth 32 (BitVec.ofNat 64 l) >>> 1)).toNat] =
              vs.frame_dec[l / 2]?.getD 4294967295#32 := by
            simp only [hbv.2.2.2.2.2]
            have hget := List.getElem?_eq_getElem (l := vs.frame_dec) (i := l / 2)
              (by rw [hfd_len]; omega)
            rw [← Option.getD_some (a := vs.frame_dec[l / 2]) (b := 4294967295#32), ← hget]
          have hfd_ne : vs.frame_dec[l / 2]?.getD 4294967295#32 ≠ 4294967295#32 := by
            rw [← hfd_get32]; exact hc_neq
          have hlt_mv : (vs.frame_dec[l / 2]?.getD 4294967295#32).toNat < h0.d.mv.toNat :=
            ing_tumble_mapped_lt (htum ▸ hcs.htm) (by omega) hfd_ne
          have hilit := ing_tumble_ilit_eq htum hlt_mv rfl hbv.2.2.2.1 (by omega)
          have heq_lit : (vs.frame_dec[(BitVec.setWidth 64
              (BitVec.setWidth 32 (BitVec.ofNat 64 l) >>> 1)).toNat] <<< 1 |||
              BitVec.setWidth 32 (BitVec.ofNat 64 l) &&& 1).toNat =
              tumbleLit (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs.frame_dec l := by
            rw [hfd_get]; exact hilit.1
          have heq_var : (vs.frame_dec[(BitVec.setWidth 64
              (BitVec.setWidth 32 (BitVec.ofNat 64 l) >>> 1)).toNat]).toNat =
              (vs.frame_dec[(BitVec.setWidth 64
              (BitVec.setWidth 32 (BitVec.ofNat 64 l) >>> 1)).toNat] <<< 1 |||
              BitVec.setWidth 32 (BitVec.ofNat 64 l) &&& 1).toNat / 2 := by
            rw [hfd_get]; exact hilit.2.symm
          exact hJs2 h vs _ _ m hcs hcfg
            ⟨rfl, hvp, hfdp, hwvp, rfl, rfl⟩ rfl rfl (fun _ _ => rfl)
            (fun _ => hfd_ne) heq_lit heq_var hm
        }
  · have htum_f : decide (h0.d.mv.toNat < h0.extend_cap.toNat) = false :=
      Bool.eq_false_iff.mpr htum
    refine wp_jnz_bool false htum_f (fun h1 => absurd h1 (by simp)) (fun _ => ?_)
    sym =>
      fsteps
      · ftactic => {
          have hl_eq : (BitVec.setWidth 32 (BitVec.ofNat 64 l)).toNat =
              tumbleLit (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs.frame_dec l := by
            rw [hbv.2.2.2.1, htum_f, tumbleLit_false]
          have hv_eq : (BitVec.setWidth 32 (BitVec.ofNat 64 l) >>> 1).toNat =
              (BitVec.setWidth 32 (BitVec.ofNat 64 l)).toNat / 2 := by
            rw [hbv.2.2.2.2.1, hbv.2.2.2.1]
          exact hJs2 h vs _ _ m hcs hcfg
            ⟨rfl, hvp, hfdp, hwvp, rfl, rfl⟩ rfl rfl (fun _ _ => rfl)
            (fun h => absurd h htum) hl_eq hv_eq hm
        }

end LeanQbe.T.Examples.Kissat.Proofs.Parse
