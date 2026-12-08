/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Xor.Proofs2
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `Vibesat.Xor.ProofsComb`: FrameCalc WP Proof for `vxg2_step_xor_comb`

Proves `Func.wp` (`set_option framecalc.check true`, `<= std3`, `0` sorry) for sparse
$\mathbb{F}_2$ Gauss-Jordan linear combination and derived-clause (`k ∈ 1..4`) materialization.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Xor

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Vibesat.Ref

/-! ## 1. Shared Mark-Zero Verification & Truth-Table Literal Helpers -/

@[simp] private theorem bv32_toNat_mod_2pow64 (x : BitVec 32) :
    x.toNat % 18446744073709551616 = x.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

public theorem mrk_all_zero_of_tq_checked {mrk tq : List (BitVec 32)} {nv tcnt : Nat}
    (hcov : ∀ v < nv, mrk.getD v 0#32 ≠ 0#32 → ∃ q < tcnt, (tq.getD q 0#32).toNat = v)
    (hchk : ∀ q < tcnt, mrk.getD (tq.getD q 0#32).toNat 0#32 = 0#32) :
    ∀ v < nv, mrk.getD v 0#32 = 0#32 := by
  intro v hv
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨q, hq, hqv⟩ := hcov v hv hne
  exact hne (hqv ▸ hchk q hq)

private theorem bv32_mask_bit_lit (vu m : BitVec 32) (u : BitVec 64)
    (hvu : vu.toNat < 8192) (hu : u.toNat < 6) :
    ((vu <<< (1 : Val i32)) ||| ((m >>> ((BitVec.setWidth 32 u).toNat % 32)) &&& 1#32)).toNat =
      mkLit vu.toNat (!((m.toNat >>> u.toNat) % 2 == 1)) := by
  have hshU : (BitVec.setWidth 32 u).toNat % 32 = u.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hb : ((m >>> ((BitVec.setWidth 32 u).toNat % 32)) &&& 1#32).toNat =
      (m.toNat >>> u.toNat) % 2 := by
    rw [hshU, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      show (1#32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  change ((vu <<< (1 : BitVec 32)) |||
    ((m >>> ((BitVec.setWidth 32 u).toNat % 32)) &&& 1#32)).toNat = _
  rw [bv32_lit_mkLit_neg vu _ hvu (by rw [hb]; omega)]
  congr 2
  by_cases h1 : (m.toNat >>> u.toNat) % 2 = 1
  · have hbv : (m >>> ((BitVec.setWidth 32 u).toNat % 32)) &&& 1#32 = 1#32 :=
      BitVec.eq_of_toNat_eq (by rw [hb, h1]; rfl)
    rw [hbv, h1]; rfl
  · have h0 : (m.toNat >>> u.toNat) % 2 = 0 := by omega
    have hbv : (m >>> ((BitVec.setWidth 32 u).toNat % 32)) &&& 1#32 = 0#32 :=
      BitVec.eq_of_toNat_eq (by rw [hb, h0]; rfl)
    rw [hbv, h0]; rfl

private theorem xorMaskClause_prefix_snoc (vs : List Nat) (mask u : Nat) (hu : u < vs.length) :
    ((List.range (u + 1)).map fun i => mkLit (vs[i]?.getD 0) (!((mask >>> i) % 2 == 1))) =
      ((List.range u).map fun i => mkLit (vs[i]?.getD 0) (!((mask >>> i) % 2 == 1))) ++
        [mkLit (vs[u]'hu) (!((mask >>> u) % 2 == 1))] := by
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.getElem?_eq_getElem hu, Option.getD_some]

/-! ## 2. `vxg2_step_xor_comb` WP Proof -/

private structure Vxg2CombCtx (Γ : Env) (cert work nXors nv : BitVec 64)
    (certs offsWs poolWs : List (BitVec 32))
    (F0 : List (List Nat)) (R : Mem 64 → Prop) (Q : Post [i64]) (X : XPost) : Prop where
  hTog : Γ.Has "vxg2_toggle_sources" vxg2ToggleSourcesSpec
  hClear : Γ.Has "vxg2_clear_marks" vxg2ClearMarksSpec
  hPop : Γ.Has "vxg2_popcnt32" vxg2Popcnt32Spec
  hApp : Γ.Has "vxg2_append_clause" vxg2AppendClauseSpec
  hoffsL : offsWs.length = 16384
  hpoolL : poolWs.length = 16384
  hpool : PoolRowsOk F0 nv.toNat nXors.toNat poolWs
  hQ : ∀ (r : BitVec 64) (outWs' valsWs' poolWs' mrkWs' tqWs' tmpWs' : List (BitVec 32))
    (mem' : Mem 64),
    Vxg2SliceLens outWs' offsWs valsWs' poolWs' mrkWs' tqWs' tmpWs' →
    (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
    (∀ v < nv.toNat, mrkWs'.getD v 0#32 = 0#32) →
    ValsSound F0 (2 * nv.toNat) valsWs' →
    (∃ Facc', Cnf1Decoded outWs' nv.toNat Facc' ∧ Vxg2StreamInv nv.toNat F0 Facc') →
    (r = 1#64 → PoolRowsOk F0 nv.toNat (nXors.toNat + 1) poolWs') →
    (r = 2#64 → ¬SatExists F0) →
    (array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outWs' offsWs valsWs' poolWs' mrkWs' tqWs' tmpWs' ⋆ R) mem' →
    Q (r, ()) mem'

private def vxg2CombK34Expr (cert ovPos work : BitVec 64) (outK32 rhsBv : BitVec 32)
    (Jexit : Cont []) : Expr Val Cont [i64] :=
  .let_ { sig := [i64], code := OpCode.trunc 64 32,
          args := (Arg.var (BitVec.setWidth 64 outK32), ()) } fun p =>
    .let_ { sig := [i32, i32], code := OpCode.shl i32,
            args := (Arg.imm 1, Arg.var p.fst, ()) } fun p_lim =>
      .group
        (fun Js =>
          Blocks.cons
            (fun (p_1 : Tup Val [i32]) =>
              .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 .bool (by decide),
                      args := (Arg.var p_1.fst, Arg.var p_lim.fst, ()) } fun p =>
                .jnz (Arg.var p.fst)
                  (.group
                    (fun _ =>
                      Blocks.cons
                        (fun (_ : Tup Val []) =>
                          .let_ { sig := [i32, i32], code := OpCode.add i32,
                                  args := (Arg.var p_1.fst, Arg.imm 1, ()) } fun p =>
                            .jump Js.fst (Arg.var p.fst, ()))
                        Blocks.nil)
                    fun Js_m =>
                      .call (as := [i32]) (bs := [i32]) "vxg2_popcnt32"
                        (Arg.var p_1.fst, ()) fun p =>
                      .let_
                        { sig := [i32, i32], code := OpCode.and i32,
                          args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                      .let_
                        { sig := [i32, i32], code := OpCode.xor i32,
                          args := (Arg.var rhsBv, Arg.imm 1, ()) } fun p_2 =>
                      .let_
                        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 .bool (by decide),
                          args := (Arg.var p.fst, Arg.var p_2.fst, ()) } fun p =>
                        .jnz (Arg.var p.fst)
                          (.group
                            (fun Js_1 =>
                              Blocks.cons
                                (fun (p_u : Tup Val [i64]) =>
                                  .let_
                                    { sig := [i64, i64],
                                      code := OpCode.cmp CmpOp.ult i64 .bool (by decide),
                                      args := (Arg.var p_u.fst,
                                        Arg.var (BitVec.setWidth 64 outK32), ()) } fun p_3 =>
                                    .jnz (Arg.var p_3.fst)
                                      (.let_
                                        { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var ovPos, Arg.var p_u.fst, ()) } fun p_4 =>
                                      .let_
                                        { sig := [i64, i64], code := OpCode.mul i64,
                                          args := (Arg.var p_4.fst, Arg.imm 4, ()) } fun p_5 =>
                                      .let_
                                        { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var cert, Arg.var p_5.fst, ()) } fun p_6 =>
                                      .load i32 (Arg.var p_6.fst) fun ld =>
                                      .let_
                                        { sig := [i64, i64], code := OpCode.mul i64,
                                          args := (Arg.var p_u.fst, Arg.imm 4, ()) } fun p_7 =>
                                      .let_
                                        { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var (work + 393216#64),
                                            Arg.var p_7.fst, ()) } fun p_8 =>
                                      .let_
                                        { sig := [i32, i32], code := OpCode.shl i32,
                                          args := (Arg.var ld, Arg.imm 1, ()) } fun p_9 =>
                                      .let_
                                        { sig := [i64], code := OpCode.trunc 64 32,
                                          args := (Arg.var p_u.fst, ()) } fun p_10 =>
                                      .let_
                                        { sig := [i32, i32], code := OpCode.lshr i32,
                                          args := (Arg.var p_1.fst, Arg.var p_10.fst, ()) }
                                        fun p_11 =>
                                      .let_
                                        { sig := [i32, i32], code := OpCode.and i32,
                                          args := (Arg.var p_11.fst, Arg.imm 1, ()) } fun p_12 =>
                                      .let_
                                        { sig := [i32, i32], code := OpCode.or i32,
                                          args := (Arg.var p_9.fst, Arg.var p_12.fst, ()) }
                                        fun p_13 =>
                                      .store (Arg.var p_13.fst) (Arg.var p_8.fst)
                                        (.let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var p_u.fst, Arg.imm 1, ()) } fun p_un =>
                                          .jump Js_1.fst (Arg.var p_un.fst, ())))
                                      (.call (as := [i64, i64, i64]) (bs := [i64])
                                        "vxg2_append_clause"
                                        (Arg.var work, Arg.var (work + 393216#64),
                                          Arg.var (BitVec.setWidth 64 outK32), ())
                                        fun _ => .jump Js_m.fst ()))
                                Blocks.nil)
                            fun Js_u => .jump Js_u.fst (Arg.imm 0, ()))
                          (.jump Js_m.fst ()))
                  (.jump Jexit ()))
            Blocks.nil)
        fun Js_0 => .jump Js_0.fst (Arg.imm 0, ())

private theorem vxg2_comb_emit_k34_wp {Γ : Env}
    {cert ovPos work nXors nv : BitVec 64} {outK32 rhsBv : BitVec 32}
    {certs outWs offsWs valsWs poolWs poolW mrkJ tq1 tmpWs : List (BitVec 32)}
    {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {mlW : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jexit : Cont []}
    (hctx : Vxg2CombCtx Γ cert work nXors nv certs offsWs poolWs F0 R Q X)
    (hnv8192 : nv.toNat ≤ 8192) (hcert60 : certs.length < 2 ^ 60)
    (hkLe4 : outK32.toNat ≤ 4) (hrhsBvLe1 : rhsBv.toNat ≤ 1)
    (hovFit : ovPos.toNat + outK32.toNat ≤ certs.length)
    (hovBndJ : ∀ i < outK32.toNat, (certs.getD (ovPos.toNat + i) 0#32).toNat < nv.toNat)
    (hrowEnt : XorRowEntailed F0
      ⟨(slice32 certs ovPos.toNat outK32.toNat).map BitVec.toNat, rhsBv != 0#32⟩)
    (houtL : outWs.length = 16384) (htmpL : tmpWs.length = 16384)
    (hdecOut : Cnf1Decoded outWs nv.toNat Facc)
    (hinv : Vxg2StreamInv nv.toNat F0 Facc)
    (hmlFull : (array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outWs offsWs valsWs poolW mrkJ tq1 tmpWs ⋆ R) mlW)
    (hJexit : ∀ (outM tmpM : List (BitVec 32)) (FaccM : List (List Nat)) (m' : Mem 64),
      outM.length = 16384 → tmpM.length = 16384 →
      Cnf1Decoded outM nv.toNat FaccM → Vxg2StreamInv nv.toNat F0 FaccM →
      (array (t := i32) cert certs ⋆
        Vxg2WorkSlices work outM offsWs valsWs poolW mrkJ tq1 tmpM ⋆ R) m' →
      Jexit () m') :
    wp Γ Q X (vxg2CombK34Expr cert ovPos work outK32 rhsBv Jexit) mlW := by
  unfold vxg2CombK34Expr
  let outKBv := BitVec.setWidth 64 outK32
  have houtKBvNat : outKBv.toNat = outK32.toNat := bv_setWidth64_toNat_x outK32
  let outSlice := slice32 certs ovPos.toNat outK32.toNat
  have houtSliceL : outSlice.length = outK32.toNat := by
    dsimp only [outSlice, slice32]
    rw [List.length_take, List.length_drop]; omega
  have houtSliceGet : ∀ t < outK32.toNat,
      outSlice.getD t 0#32 = certs.getD (ovPos.toNat + t) 0#32 := by
    intro t ht
    have hltS : t < outSlice.length := by rw [houtSliceL]; exact ht
    rw [← getElem_eq_getD_u32_x outSlice t hltS,
      slice32_getElem_x certs ovPos.toNat outK32.toNat t hltS,
      getElem_eq_getD_u32_x certs _ (by omega)]
  have houtVarsBnd : ∀ v ∈ outSlice.map BitVec.toNat, v < nv.toNat := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
    rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
    rw [getElem_eq_getD_u32_x outSlice t ht, houtSliceGet t (by rw [← houtSliceL]; exact ht)]
    exact hovBndJ t (by rw [← houtSliceL]; exact ht)
  have h2kLe16 : 2 ^ outK32.toNat ≤ 16 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hkLe4
  have hlim34 : ((1#32 : BitVec 32) <<< (outK32.toNat % 32)).toNat = 2 ^ outK32.toNat := by
    rw [Nat.mod_eq_of_lt (by omega : outK32.toNat < 32),
      BitVec.toNat_shiftLeft, show (1#32).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  unfold Vxg2WorkSlices at hmlFull
  have hm34Pre : (array (t := i32) cert certs ⋆
      array (t := i32) work outWs ⋆
      array (t := i32) (work + 393216#64) tmpWs ⋆
      (array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 131072#64) valsWs ⋆
        array (t := i32) (work + 196608#64) poolW ⋆
        array (t := i32) (work + 262144#64) mrkJ ⋆
        array (t := i32) (work + 327680#64) tq1 ⋆ R)) mlW := by
    framecalc using hmlFull
  clear hmlFull
  generalize hRu34 :
    (array (t := i32) (work + 65536#64) offsWs ⋆
      array (t := i32) (work + 131072#64) valsWs ⋆
      array (t := i32) (work + 196608#64) poolW ⋆
      array (t := i32) (work + 262144#64) mrkJ ⋆
      array (t := i32) (work + 327680#64) tq1 ⋆ R) = R_u34 at hm34Pre
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i32])
        (fun (m, ()) mlM =>
          ∃ (outM tmpM : List (BitVec 32)) (FaccM : List (List Nat)),
            outM.length = 16384 ∧ tmpM.length = 16384 ∧
            m.toNat ≤ 2 ^ outK32.toNat ∧
            Cnf1Decoded outM nv.toNat FaccM ∧
            Vxg2StreamInv nv.toNat F0 FaccM ∧
            (array (t := i32) cert certs ⋆
              array (t := i32) work outM ⋆
              array (t := i32) (work + 393216#64) tmpM ⋆ R_u34) mlM)
        (fun (m, ()) _ => 2 ^ outK32.toNat - m.toNat)
        (fun Jm hJm => ?_) (fun Jm (m, ()) mlM hMinv ihM => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨outWs, tmpWs, Facc, houtL, htmpL, Nat.zero_le _, hdecOut, hinv, hm34Pre⟩
      · clear hm34Pre
        rcases hMinv with ⟨outM, tmpM, FaccM, houtML, htmpML, hmLe, hdecM, hinvM, hmlM⟩
        dsimp only [Blocks.get]
        sym =>
          fsteps
          · ftactic =>
              have hmLt : m.toNat < 2 ^ outK32.toNat := by
                have hlt : m.toNat < ((1#32 : BitVec 32) <<< (outK32.toNat % 32)).toNat := by
                  simpa [show outK32.toNat % 2 ^ 64 % 2 ^ 32 = outK32.toNat from by omega]
                    using hc
                rwa [hlim34] at hlt
              have hm1 : (m + 1 : BitVec 32).toNat = m.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hmOf : BitVec.ofNat 32 m.toNat = m := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m.isLt]
              refine wp_call_of_spec _ _ (hctx.hPop (m, ()) mlM _ X ?_)
              unfold vxg2Popcnt32Spec; dsimp only
              have hpopIff : (vxg2Popcnt32 m &&& 1#32) = (rhsBv ^^^ 1#32) ↔
                  maskParity outK32.toNat m.toNat = !(rhsBv != 0#32) := by
                simpa only [hmOf] using popcnt_and1_eq_rhs_xor1_iff (by omega) hmLt hrhsBvLe1
              generalize hvpop : vxg2Popcnt32 m = popVal at hpopIff ⊢
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hpar : (popVal &&& 1#32) = (rhsBv ^^^ 1#32) := ‹_›
                    have hmp : maskParity outK32.toNat m.toNat = !(rhsBv != 0#32) :=
                      hpopIff.mp hpar
                    have hmaskEnt : ∀ α : Nat → Bool, ClausesSat α F0 →
                        ClauseSat α (xorMaskClause (outSlice.map BitVec.toNat) m.toNat) :=
                      maskClause_entailed_of_xorRow hrowEnt
                        (by rw [List.length_map, houtSliceL]; exact hmp)
                    refine wp_loop_inv (ts := [i64])
                      (fun (u, ()) mlU =>
                        ∃ tmpU : List (BitVec 32),
                          tmpU.length = 16384 ∧ u.toNat ≤ outK32.toNat ∧
                          (tmpU.take u.toNat).map BitVec.toNat =
                            ((List.range u.toNat).map fun i =>
                              mkLit ((outSlice.map BitVec.toNat)[i]?.getD 0)
                                (!((m.toNat >>> i) % 2 == 1))) ∧
                          (array (t := i32) cert certs ⋆
                            array (t := i32) work outM ⋆
                            array (t := i32) (work + 393216#64) tmpU ⋆ R_u34) mlU)
                      (fun (u, ()) _ => outK32.toNat - u.toNat)
                      (fun Ju hJu => ?_) (fun Ju (u, ()) mlU hUinv ihU => ?_)
                    · sym =>
                        fsteps
                        tactic => exact ⟨tmpM, htmpML, Nat.zero_le _, rfl, hmlM⟩
                    · clear hmlM
                      rcases hUinv with ⟨tmpU, htmpUL, huLe, htkU, hmlU⟩
                      dsimp only [Blocks.get]
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have huLt : u.toNat < outK32.toNat := by
                              have hlt : u.toNat < outK32.toNat % 2 ^ 64 := hc; omega
                            have hu1 : (u + 1 : BitVec 64).toNat = u.toNat + 1 :=
                              bv64_add_x u 1 (by show u.toNat + 1 < 2 ^ 64; omega)
                            omega
                        · tactic =>
                            have huLt : u.toNat < outK32.toNat := by
                              have hlt : u.toNat < outK32.toNat % 2 ^ 64 := hc; omega
                            have hidxCu : ((ovPos + u) * 4#64).toNat / 4 =
                                ovPos.toNat + u.toNat :=
                              idx32_add_bv_x ovPos u (by omega)
                            have hloadCu : ((ovPos + u) * 4#64).toNat / 4 < certs.length := by
                              rw [hidxCu]; omega
                            have hu1 : (u + 1 : BitVec 64).toNat = u.toNat + 1 :=
                              bv64_add_x u 1 (by show u.toNat + 1 < 2 ^ 64; omega)
                            rename_i _ pkT hpkTeq hpkTL hmTu
                            refine ⟨pkT, by rw [hpkTL]; omega, by rw [hu1]; omega, ?_,
                              by framecalc using hmTu⟩
                            have huIdx : (u * 4#64).toNat / 4 = u.toNat := idx32_bv_x u (by omega)
                            rw [hu1, hpkTeq, huIdx,
                              take_set_self_snoc_x tmpU u.toNat _ (by omega),
                              List.map_append, List.map_cons, List.map_nil, htkU]
                            have huMapLt : u.toNat < (outSlice.map BitVec.toNat).length := by
                              rw [List.length_map, houtSliceL]; exact huLt
                            rw [xorMaskClause_prefix_snoc (outSlice.map BitVec.toNat)
                              m.toNat u.toNat huMapLt]
                            congr 1; congr 1
                            have hvuEq :
                                certs[((ovPos + u) * 4#64).toNat / 4]'hloadCu =
                                outSlice.getD u.toNat 0#32 := by
                              rw [getElem_idx_eq_getD_x certs hloadCu (by omega) hidxCu,
                                ← houtSliceGet u.toNat huLt]
                            have hvuLt : (outSlice.getD u.toNat 0#32).toNat < 8192 := by
                              rw [houtSliceGet u.toNat huLt]
                              exact Nat.lt_of_lt_of_le (hovBndJ u.toNat huLt) hnv8192
                            rw [hvuEq, List.getElem_map,
                              getElem_eq_getD_u32_x outSlice u.toNat
                                (by rw [houtSliceL]; exact huLt)]
                            exact bv32_mask_bit_lit _ m u hvuLt (by omega)
                        · ftactic =>
                            have huGe : outK32.toNat ≤ u.toNat := by
                              have hlt : ¬ u.toNat < outK32.toNat % 2 ^ 64 := hc
                              omega
                            have huEq : u.toNat = outK32.toNat := by omega
                            have htkFull : (tmpU.take outKBv.toNat).map BitVec.toNat =
                                xorMaskClause (outSlice.map BitVec.toNat) m.toNat := by
                              rw [houtKBvNat, ← huEq, htkU]
                              unfold xorMaskClause
                              rw [List.length_map, houtSliceL, huEq]
                            have hmaskBnd : ∀ l ∈ xorMaskClause (outSlice.map BitVec.toNat)
                                m.toNat, l < 2 * nv.toNat := by
                              intro l hl
                              unfold xorMaskClause at hl
                              rcases List.mem_map.mp hl with ⟨i, hi, rfl⟩
                              rw [List.mem_range] at hi
                              rw [List.getElem?_eq_getElem hi, Option.getD_some]
                              have hvLt : (outSlice.map BitVec.toNat)[i]'hi < nv.toNat :=
                                houtVarsBnd _ (List.getElem_mem hi)
                              unfold mkLit; split <;> omega
                            refine wp_call_of_spec _ _ (hctx.hApp
                              (work, work + 393216#64, outKBv, ()) mlU _ X
                              ⟨outM, tmpU, nv.toNat, F0, FaccM,
                                array (t := i32) cert certs ⋆ R_u34,
                                by framecalc using hmlU, houtML,
                                by rw [houtKBvNat, htmpUL]; omega,
                                by rw [htmpUL]; decide,
                                hdecM, hinvM,
                                by rw [htkFull]; exact hmaskBnd,
                                by rw [htkFull]; exact hmaskEnt, ?_⟩)
                            intro _ outM' mA houtM'L _ ⟨FaccM', hdecM', hinvM'⟩ hmA
                            sym =>
                              fsteps
                              · tactic => rw [hm1]; omega
                              · tactic =>
                                  exact ⟨outM', tmpU, FaccM', houtM'L, htmpUL,
                                    by rw [hm1]; omega, hdecM', hinvM',
                                    by framecalc using hmA⟩
                · tactic => rw [hm1]; omega
                · tactic =>
                    exact ⟨outM, tmpM, FaccM, houtML, htmpML,
                      by rw [hm1]; omega, hdecM, hinvM, hmlM⟩
          · tactic =>
              subst hRu34
              exact hJexit outM tmpM FaccM mlM houtML htmpML hdecM hinvM
                (by unfold Vxg2WorkSlices; framecalc using hmlM)

private def vxg2CombEmitTailExpr (cert ovPos work : BitVec 64)
    (outK32 rhsBv emitFBv : BitVec 32) : Expr Val Cont [i64] :=
  .group
    (fun _ => Blocks.cons (fun (_ : Tup Val []) => .ret (Arg.imm 1, ())) Blocks.nil)
    fun Js_ret =>
      .let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 .bool (by decide),
          args := (Arg.var emitFBv, Arg.imm 0, ()) } fun p =>
        .jnz (Arg.var p.fst)
          (.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 .bool (by decide),
              args := (Arg.var (BitVec.setWidth 64 outK32), Arg.imm 0, ()) } fun p =>
            .jnz (Arg.var p.fst)
              (.group
                (fun _ =>
                  Blocks.cons (fun (_ : Tup Val []) => .jump Js_ret.fst ()) Blocks.nil)
                fun Js_1 =>
                  .let_
                    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
                      args := (Arg.var (BitVec.setWidth 64 outK32), Arg.imm 1, ()) } fun p =>
                    .jnz (Arg.var p.fst)
                      (.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var ovPos, Arg.imm 4, ()) } fun p =>
                      .let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var cert, Arg.var p.fst, ()) } fun p =>
                      .load i32 (Arg.var p.fst) fun ld =>
                      .let_
                        { sig := [i32, i32], code := OpCode.shl i32,
                          args := (Arg.var ld, Arg.imm 1, ()) } fun p =>
                      .let_
                        { sig := [i32, i32], code := OpCode.xor i32,
                          args := (Arg.var rhsBv, Arg.imm 1, ()) } fun p_1 =>
                      .let_
                        { sig := [i32, i32], code := OpCode.or i32,
                          args := (Arg.var p.fst, Arg.var p_1.fst, ()) } fun p_u =>
                      .let_
                        { sig := [i32, i32], code := OpCode.xor i32,
                          args := (Arg.var p_u.fst, Arg.imm 1, ()) } fun p_2 =>
                      .let_
                        { sig := [i32], code := OpCode.zext 32 64,
                          args := (Arg.var p_2.fst, ()) } fun p_3 =>
                      .let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_3.fst, Arg.imm 4, ()) } fun p_4 =>
                      .let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var (work + 131072#64), Arg.var p_4.fst, ()) } fun p_5 =>
                      .load i32 (Arg.var p_5.fst) fun ld_v =>
                      .let_
                        { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 .bool (by decide),
                          args := (Arg.var ld_v, Arg.imm 0, ()) } fun p_6 =>
                        .jnz (Arg.var p_6.fst) (.ret (Arg.imm 2, ()))
                          (.let_
                            { sig := [i32], code := OpCode.zext 32 64,
                              args := (Arg.var p_u.fst, ()) } fun p_7 =>
                          .let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p_7.fst, Arg.imm 4, ()) } fun p_8 =>
                          .let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var (work + 131072#64), Arg.var p_8.fst, ()) } fun p_9 =>
                          .store (t := i32) (Arg.imm 1) (Arg.var p_9.fst)
                            (.let_
                              { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.imm 0, Arg.imm 4, ()) } fun p_10 =>
                            .let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var (work + 393216#64), Arg.var p_10.fst, ()) }
                              fun p_11 =>
                            .store (Arg.var p_u.fst) (Arg.var p_11.fst)
                              (.call (as := [i64, i64, i64]) (bs := [i64]) "vxg2_append_clause"
                                (Arg.var work, Arg.var (work + 393216#64), Arg.imm 1, ())
                                fun _ => .jump Js_1.fst ()))))
                      (.group
                        (fun _ =>
                          Blocks.cons (fun (_ : Tup Val []) => .jump Js_1.fst ()) Blocks.nil)
                        fun Js_2 =>
                          .let_
                            { sig := [i64, i64],
                              code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
                              args := (Arg.var (BitVec.setWidth 64 outK32), Arg.imm 2, ()) }
                            fun p =>
                            .jnz (Arg.var p.fst)
                              (.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var ovPos, Arg.imm 4, ()) } fun p =>
                              .let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var cert, Arg.var p.fst, ()) } fun p =>
                              .load i32 (Arg.var p.fst) fun ld =>
                              .let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var ovPos, Arg.imm 1, ()) } fun p =>
                              .let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
                              .let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var cert, Arg.var p.fst, ()) } fun p =>
                              .load i32 (Arg.var p.fst) fun ld_1 =>
                              .let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.imm 0, Arg.imm 4, ()) } fun p =>
                              .let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var (work + 393216#64), Arg.var p.fst, ()) }
                                fun p_t0 =>
                              .let_
                                { sig := [i32, i32], code := OpCode.shl i32,
                                  args := (Arg.var ld, Arg.imm 1, ()) } fun p_1 =>
                              .let_
                                { sig := [i32, i32], code := OpCode.or i32,
                                  args := (Arg.var p_1.fst, Arg.var rhsBv, ()) } fun p_2 =>
                              .store (Arg.var p_2.fst) (Arg.var p_t0.fst)
                                (.let_
                                  { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.imm 1, Arg.imm 4, ()) } fun p =>
                                .let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var (work + 393216#64), Arg.var p.fst, ()) }
                                  fun p_t1 =>
                                .let_
                                  { sig := [i32, i32], code := OpCode.shl i32,
                                    args := (Arg.var ld_1, Arg.imm 1, ()) } fun p_3 =>
                                .let_
                                  { sig := [i32, i32], code := OpCode.or i32,
                                    args := (Arg.var p_3.fst, Arg.imm 1, ()) } fun p_4 =>
                                .store (Arg.var p_4.fst) (Arg.var p_t1.fst)
                                  (.call (as := [i64, i64, i64]) (bs := [i64])
                                    "vxg2_append_clause"
                                    (Arg.var work, Arg.var (work + 393216#64), Arg.imm 2, ())
                                    fun _ =>
                                      .let_
                                        { sig := [i64, i64], code := OpCode.mul i64,
                                          args := (Arg.imm 0, Arg.imm 4, ()) } fun p =>
                                      .let_
                                        { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var (work + 393216#64),
                                            Arg.var p.fst, ()) } fun p_t0' =>
                                      .let_
                                        { sig := [i32, i32], code := OpCode.shl i32,
                                          args := (Arg.var ld, Arg.imm 1, ()) } fun p_5 =>
                                      .let_
                                        { sig := [i32, i32], code := OpCode.xor i32,
                                          args := (Arg.var rhsBv, Arg.imm 1, ()) } fun p_6 =>
                                      .let_
                                        { sig := [i32, i32], code := OpCode.or i32,
                                          args := (Arg.var p_5.fst, Arg.var p_6.fst, ()) }
                                        fun p_7 =>
                                      .store (Arg.var p_7.fst) (Arg.var p_t0'.fst)
                                        (.let_
                                          { sig := [i64, i64], code := OpCode.mul i64,
                                            args := (Arg.imm 1, Arg.imm 4, ()) } fun p =>
                                        .let_
                                          { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var (work + 393216#64),
                                              Arg.var p.fst, ()) } fun p_t1' =>
                                        .let_
                                          { sig := [i32, i32], code := OpCode.shl i32,
                                            args := (Arg.var ld_1, Arg.imm 1, ()) } fun p_8 =>
                                        .store (Arg.var p_8.fst) (Arg.var p_t1'.fst)
                                          (.call (as := [i64, i64, i64]) (bs := [i64])
                                            "vxg2_append_clause"
                                            (Arg.var work, Arg.var (work + 393216#64),
                                              Arg.imm 2, ())
                                            fun _ => .jump Js_2.fst ())))))
                              (.group
                                (fun _ =>
                                  Blocks.cons (fun (_ : Tup Val []) => .jump Js_2.fst ())
                                    Blocks.nil)
                                fun Js_3 =>
                                  .group
                                    (fun _ =>
                                      Blocks.cons
                                        (fun (_ : Tup Val []) =>
                                          vxg2CombK34Expr cert ovPos work outK32 rhsBv Js_3.fst)
                                        Blocks.nil)
                                    fun Js_34 =>
                                      .let_
                                        { sig := [i64, i64],
                                          code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
                                          args := (Arg.var (BitVec.setWidth 64 outK32),
                                            Arg.imm 3, ()) } fun p =>
                                        .jnz (Arg.var p.fst) (.jump Js_34.fst ())
                                          (.let_
                                            { sig := [i64, i64],
                                              code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
                                              args := (Arg.var (BitVec.setWidth 64 outK32),
                                                Arg.imm 4, ()) } fun p =>
                                            .jnz (Arg.var p.fst) (.jump Js_34.fst ())
                                              (.jump Js_3.fst ())))))
              (.jump Js_ret.fst ()))
          (.jump Js_ret.fst ())

private theorem vxg2_comb_emit_tail_wp {Γ : Env}
    {cert ovPos work nXors nv : BitVec 64} {outK32 rhsBv emitFBv : BitVec 32}
    {certs outWs offsWs valsWs poolWs poolW mrkJ tq1 tmpWs : List (BitVec 32)}
    {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {mlW : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : Vxg2CombCtx Γ cert work nXors nv certs offsWs poolWs F0 R Q X)
    (hlens : Vxg2SliceLens outWs offsWs valsWs poolWs mrkJ tq1 tmpWs)
    (hpoolWL : poolW.length = 16384)
    (hnv8192 : nv.toNat ≤ 8192) (hcert60 : certs.length < 2 ^ 60)
    (hrhsBvLe1 : rhsBv.toNat ≤ 1)
    (hovFit : ovPos.toNat + outK32.toNat ≤ certs.length)
    (hovBndJ : ∀ i < outK32.toNat, (certs.getD (ovPos.toNat + i) 0#32).toNat < nv.toNat)
    (hmrkZero : ∀ v < nv.toNat, mrkJ.getD v 0#32 = 0#32)
    (hvals : ValsSound F0 (2 * nv.toNat) valsWs)
    (hdecOut : Cnf1Decoded outWs nv.toNat Facc)
    (hinv : Vxg2StreamInv nv.toNat F0 Facc)
    (hpoolOk1 : PoolRowsOk F0 nv.toNat (nXors.toNat + 1) poolW)
    (hrowEnt : XorRowEntailed F0
      ⟨(slice32 certs ovPos.toNat outK32.toNat).map BitVec.toNat, rhsBv != 0#32⟩)
    (hmlFull : (array (t := i32) cert certs ⋆
      Vxg2WorkSlices work outWs offsWs valsWs poolW mrkJ tq1 tmpWs ⋆ R) mlW) :
    wp Γ Q X (vxg2CombEmitTailExpr cert ovPos work outK32 rhsBv emitFBv) mlW := by
  unfold vxg2CombEmitTailExpr
  let outKBv := BitVec.setWidth 64 outK32
  have houtKBvNat : outKBv.toNat = outK32.toNat := bv_setWidth64_toNat_x outK32
  let outSlice := slice32 certs ovPos.toNat outK32.toNat
  have houtSliceL : outSlice.length = outK32.toNat := by
    dsimp only [outSlice, slice32]
    rw [List.length_take, List.length_drop]; omega
  have houtSliceGet : ∀ t < outK32.toNat,
      outSlice.getD t 0#32 = certs.getD (ovPos.toNat + t) 0#32 := by
    intro t ht
    have hltS : t < outSlice.length := by rw [houtSliceL]; exact ht
    rw [← getElem_eq_getD_u32_x outSlice t hltS,
      slice32_getElem_x certs ovPos.toNat outK32.toNat t hltS,
      getElem_eq_getD_u32_x certs _ (by omega)]
  sym =>
    fstep
    fsteps_nogrp
    · ftactic =>
              sym =>
                fstep
                fsteps_nogrp
                · ftactic =>
                    -- Case `out_k == 1`
                    have hk1 : outK32.toNat = 1 := by
                      have heq1 : outKBv = 1#64 := ‹_›
                      have := congrArg BitVec.toNat heq1; rwa [houtKBvNat] at this
                    have hv0In : ovPos.toNat < certs.length := by omega
                    have hv0Load : (ovPos * 4#64).toNat / 4 < certs.length := by
                      rw [idx32_bv_x ovPos (by omega)]; exact hv0In
                    have hv0LtNv : (certs.getD ovPos.toNat 0#32).toNat < nv.toNat := by
                      simpa using hovBndJ 0 (by omega)
                    have houtVars1 : outSlice.map BitVec.toNat =
                        [(certs.getD ovPos.toNat 0#32).toNat] := by
                      have hlen1 : outSlice.length = 1 := houtSliceL.trans hk1
                      have h0 := houtSliceGet 0 (by omega)
                      cases hs : outSlice with
                      | nil => simp [hs] at hlen1
                      | cons x xs =>
                        have hxs : xs = [] := by simpa [hs] using hlen1
                        subst hxs; simp [hs] at h0; simp [h0]
                    rw [houtVars1] at hrowEnt
                    have huEnt := unit_entailed_of_xorRow hrowEnt
                    let v0 := certs[(ovPos * 4#64).toNat / 4]'hv0Load
                    have hv0Eq : v0 = certs.getD ovPos.toNat 0#32 :=
                      getElem_idx_eq_getD_x certs hv0Load hv0In (idx32_bv_x ovPos (by omega))
                    let ulitBv := (v0 <<< (1 : BitVec 32)) ||| (rhsBv ^^^ 1#32)
                    have hulitNat :
                        ulitBv.toNat = mkLit (certs.getD ovPos.toNat 0#32).toNat
                          (rhsBv != 0#32) := by
                      dsimp only [ulitBv]; rw [hv0Eq]
                      exact bv32_lit_mkLit _ rhsBv (by omega) hrhsBvLe1
                    have hulitLt : ulitBv.toNat < 2 * nv.toNat := by
                      rw [hulitNat]; unfold mkLit; split <;> omega
                    have hulitNegLt : (ulitBv ^^^ 1#32).toNat < 2 * nv.toNat := by
                      rw [bv32_xor1_toNat_x]; exact xor1_lt_even hulitLt (by omega)
                    have hulitNegLoad :
                        (BitVec.setWidth 64 (ulitBv ^^^ 1#32) * 4#64).toNat / 4 <
                          valsWs.length := by
                      rw [idx32_bv_x _ (by rw [bv_setWidth64_toNat_x]; omega),
                        bv_setWidth64_toNat_x, hlens.2.2.1]; omega
                    have hulitLoad :
                        (BitVec.setWidth 64 ulitBv * 4#64).toNat / 4 < valsWs.length := by
                      rw [idx32_bv_x _ (by rw [bv_setWidth64_toNat_x]; omega),
                        bv_setWidth64_toNat_x, hlens.2.2.1]; omega
                    have htmp0Load : (0 * 4#64).toNat / 4 < tmpWs.length := by
                      rw [hlens.2.2.2.2.2.2]; decide
                    unfold Vxg2WorkSlices at hmlFull
                    have hmU1Pre : (array (t := i32) cert certs ⋆
                        array (t := i32) (work + 131072#64) valsWs ⋆
                        array (t := i32) (work + 393216#64) tmpWs ⋆
                        (array (t := i32) work outWs ⋆
                          array (t := i32) (work + 65536#64) offsWs ⋆
                          array (t := i32) (work + 196608#64) poolW ⋆
                          array (t := i32) (work + 262144#64) mrkJ ⋆
                          array (t := i32) (work + 327680#64) tq1 ⋆ R)) mlW := by
                      framecalc using hmlFull
                    clear hmlFull
                    generalize hRu1 :
                      (array (t := i32) work outWs ⋆
                        array (t := i32) (work + 65536#64) offsWs ⋆
                        array (t := i32) (work + 196608#64) poolW ⋆
                        array (t := i32) (work + 262144#64) mrkJ ⋆
                        array (t := i32) (work + 327680#64) tq1 ⋆ R) = R_u1 at hmU1Pre
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          subst hRu1
                          have hnegNz : valsWs.getD (ulitBv.toNat ^^^ 1) 0#32 ≠ 0#32 := by
                            have h1 := hc
                            simp only [getElem_eq_getD_u32_x, bv32_xor1_toNat_x,
                              show ovPos.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                ovPos.toNat by omega] at h1
                            dsimp only [ulitBv]; rw [hv0Eq]; exact h1
                          exact hctx.hQ 2#64 outWs valsWs poolW mrkJ tq1 tmpWs mlW
                            ⟨hlens.1, hlens.2.1, hlens.2.2.1, hpoolWL,
                              hlens.2.2.2.2.1, hlens.2.2.2.2.2.1, hlens.2.2.2.2.2.2⟩
                            (Or.inr (Or.inr rfl)) hmrkZero hvals ⟨Facc, hdecOut, hinv⟩
                            (fun h => absurd h (by decide))
                            (fun _ => unsat_of_conflicting_vals hvals hulitLt
                              (by rw [hulitNat]; exact huEnt) hnegNz)
                            (by unfold Vxg2WorkSlices; framecalc using hmU1Pre)
                      · ftactic =>
                          rename_i _ vals1 hvals1Eq hvals1L _ _ tmp1 htmp1Eq htmp1L hmU
                          subst hRu1
                          have hvals1L16 : vals1.length = 16384 := by rw [hvals1L, hlens.2.2.1]
                          have htmp1L16 : tmp1.length = 16384 := by
                            rw [htmp1L, hlens.2.2.2.2.2.2]
                          have hv0IdxEq : certs[(ovPos * 4#64).toNat / 4]'hv0Load = v0 := rfl
                          have hvals1Snd : ValsSound F0 (2 * nv.toNat) vals1 := by
                            rw [hvals1Eq]
                            refine valsSound_set hvals fun α hα => ?_
                            change litEval α ulitBv.toNat = true
                            rw [hulitNat]; exact huEnt α hα
                          have htmp1Tk : (tmp1.take 1).map BitVec.toNat = [ulitBv.toNat] := by
                            have h0 : (tmpWs.set 0 ulitBv).take 1 = [ulitBv] := by
                              cases htw : tmpWs with
                              | nil => have := hlens.2.2.2.2.2.2; simp [htw] at this
                              | cons _ _ => simp
                            rw [htmp1Eq, show (0 : Nat) / 4 = 0 from rfl]
                            change ((tmpWs.set 0 ulitBv).take 1).map BitVec.toNat =
                              [ulitBv.toNat]
                            rw [h0]; rfl
                          refine wp_call_of_spec _ _ (hctx.hApp
                            (work, work + 393216#64, 1#64, ())
                            _ _ X ⟨outWs, tmp1, nv.toNat, F0, Facc,
                              array (t := i32) cert certs ⋆
                                array (t := i32) (work + 65536#64) offsWs ⋆
                                array (t := i32) (work + 131072#64) vals1 ⋆
                                array (t := i32) (work + 196608#64) poolW ⋆
                                array (t := i32) (work + 262144#64) mrkJ ⋆
                                array (t := i32) (work + 327680#64) tq1 ⋆ R,
                              by framecalc using hmU, hlens.1,
                              by rw [htmp1L16]; decide, by rw [htmp1L16]; decide,
                              hdecOut, hinv,
                              by rw [show (1#64).toNat = 1 from rfl, htmp1Tk]; simp [hulitLt],
                              by intro α hα; rw [show (1#64).toNat = 1 from rfl, htmp1Tk]
                                 exact ⟨ulitBv.toNat, List.mem_singleton_self _,
                                   by rw [hulitNat]; exact huEnt α hα⟩, ?_⟩)
                          intro _ out1 mE hout1L _ hinvE hmE
                          sym =>
                            fsteps
                            tactic =>
                              exact hctx.hQ 1#64 out1 vals1 poolW mrkJ tq1 tmp1 mE
                                ⟨hout1L, hlens.2.1, hvals1L16, hpoolWL,
                                  hlens.2.2.2.2.1, hlens.2.2.2.2.2.1, htmp1L16⟩
                                (Or.inr (Or.inl rfl)) hmrkZero hvals1Snd hinvE
                                (fun _ => hpoolOk1) (fun h => absurd h (by decide))
                                (by unfold Vxg2WorkSlices; framecalc using hmE)
                · ftactic =>
                    sym =>
                      fstep
                      fsteps_nogrp
                      · ftactic =>
                          -- Case `out_k == 2`
                          have hk2 : outK32.toNat = 2 := by
                            have heq2 : outKBv = 2#64 := ‹_›
                            have := congrArg BitVec.toNat heq2; rwa [houtKBvNat] at this
                          have hv0Load : (ovPos * 4#64).toNat / 4 < certs.length := by
                            rw [idx32_bv_x ovPos (by omega)]; omega
                          have hv1Load : ((ovPos + 1#64) * 4#64).toNat / 4 < certs.length := by
                            rw [idx32_add_bv_x ovPos 1#64 (by show ovPos.toNat + 1 < 2 ^ 60; omega)]
                            show ovPos.toNat + 1 < certs.length; omega
                          let v0 := certs[(ovPos * 4#64).toNat / 4]'hv0Load
                          let v1 := certs[((ovPos + 1#64) * 4#64).toNat / 4]'hv1Load
                          have hv0Eq : v0 = certs.getD ovPos.toNat 0#32 :=
                            getElem_idx_eq_getD_x certs hv0Load (by omega)
                              (idx32_bv_x ovPos (by omega))
                          have hv1Eq : v1 = certs.getD (ovPos.toNat + 1) 0#32 :=
                            getElem_idx_eq_getD_x certs hv1Load (by omega)
                              (idx32_add_bv_x ovPos 1#64 (by show ovPos.toNat + 1 < 2 ^ 60; omega))
                          have hv0Lt : v0.toNat < nv.toNat := by
                            rw [hv0Eq]; simpa using hovBndJ 0 (by omega)
                          have hv1Lt : v1.toNat < nv.toNat := by
                            rw [hv1Eq]; exact hovBndJ 1 (by omega)
                          have houtVars2 : outSlice.map BitVec.toNat = [v0.toNat, v1.toNat] := by
                            have hlen2 : outSlice.length = 2 := houtSliceL.trans hk2
                            have h0 := houtSliceGet 0 (by omega)
                            have h1 := houtSliceGet 1 (by omega)
                            rcases hs : outSlice with _ | ⟨x0, _ | ⟨x1, xs⟩⟩ <;>
                              simp [hs] at hlen2
                            subst hlen2; simp [hs] at h0 h1; simp [hv0Eq, hv1Eq, h0, h1]
                          rw [houtVars2] at hrowEnt
                          obtain ⟨hbin1, hbin2⟩ := bins_entailed_of_xorRow hrowEnt
                          have ht0Load : (0 * 4#64).toNat / 4 < tmpWs.length := by
                            rw [hlens.2.2.2.2.2.2]; decide
                          have ht1Load : (1 * 4#64).toNat / 4 < tmpWs.length := by
                            rw [hlens.2.2.2.2.2.2]; decide
                          unfold Vxg2WorkSlices at hmlFull
                          have hmU2Pre : (array (t := i32) cert certs ⋆
                              array (t := i32) work outWs ⋆
                              array (t := i32) (work + 393216#64) tmpWs ⋆
                              (array (t := i32) (work + 65536#64) offsWs ⋆
                                array (t := i32) (work + 131072#64) valsWs ⋆
                                array (t := i32) (work + 196608#64) poolW ⋆
                                array (t := i32) (work + 262144#64) mrkJ ⋆
                                array (t := i32) (work + 327680#64) tq1 ⋆ R)) mlW := by
                            framecalc using hmlFull
                          clear hmlFull
                          generalize hRu2 :
                            (array (t := i32) (work + 65536#64) offsWs ⋆
                              array (t := i32) (work + 131072#64) valsWs ⋆
                              array (t := i32) (work + 196608#64) poolW ⋆
                              array (t := i32) (work + 262144#64) mrkJ ⋆
                              array (t := i32) (work + 327680#64) tq1 ⋆ R) = R_u2 at hmU2Pre
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rename_i _ tmpA htmpAEq htmpAL hmA _
                                tmpB htmpBEq htmpBL hmB
                              have htmpBL16 : tmpB.length = 16384 := by
                                rw [htmpBL, htmpAL, hlens.2.2.2.2.2.2]
                              have htkB2 : (tmpB.take 2).map BitVec.toNat =
                                  [mkLit v0.toNat (!(rhsBv != 0#32)), mkLit v1.toNat false] := by
                                have htake : tmpB.take 2 =
                                    [(v0 <<< (1 : BitVec 32)) ||| rhsBv,
                                      (v1 <<< (1 : BitVec 32)) ||| 1#32] := by
                                  rw [htmpBEq, htmpAEq,
                                    show (0 : Nat) / 4 = 0 from rfl,
                                    show (4 : Nat) / 4 = 1 from rfl]
                                  rcases htw : tmpWs with _ | ⟨_, _ | ⟨_, _⟩⟩
                                  · have := hlens.2.2.2.2.2.2; simp [htw] at this
                                  · have := hlens.2.2.2.2.2.2; simp [htw] at this
                                  · rfl
                                rw [htake]; simp only [List.map_cons, List.map_nil]
                                rw [bv32_lit_mkLit_neg v0 rhsBv (by omega) hrhsBvLe1,
                                  bv32_lit_pol v1 (by omega) 1#32 (by decide)]
                                rfl
                              clear hmA htmpAEq htmpAL htmpBEq hmU2Pre
                              refine wp_call_of_spec _ _ (hctx.hApp
                                (work, work + 393216#64, 2#64, ())
                                _ _ X ⟨outWs, tmpB, nv.toNat, F0, Facc,
                                  array (t := i32) cert certs ⋆ R_u2,
                                  by framecalc using hmB, hlens.1,
                                  by rw [htmpBL16]; decide, by rw [htmpBL16]; decide,
                                  hdecOut, hinv,
                                  by rw [show (2#64).toNat = 2 from rfl, htkB2]
                                     unfold mkLit; intro l hl
                                     simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                                     rcases hl with rfl | rfl <;> (try split) <;> omega,
                                  by intro α hα; rw [show (2#64).toNat = 2 from rfl, htkB2]
                                     exact hbin1 α hα, ?_⟩)
                              intro _ out1 mB1 hout1L _ ⟨Facc1, hdec1, hinv1⟩ hmB1
                              clear hmB htmpBL
                              have ht0BLoad : (0 * 4#64).toNat / 4 < tmpB.length := by
                                rw [htmpBL16]; decide
                              have ht1BLoad : (1 * 4#64).toNat / 4 < tmpB.length := by
                                rw [htmpBL16]; decide
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i _ tmpC htmpCEq htmpCL hmC _
                                    tmpD htmpDEq htmpDL hmD
                                  have htmpDL16 : tmpD.length = 16384 := by
                                    rw [htmpDL, htmpCL, htmpBL16]
                                  have htkD2 : (tmpD.take 2).map BitVec.toNat =
                                      [mkLit v0.toNat (rhsBv != 0#32), mkLit v1.toNat true] := by
                                    have htake : tmpD.take 2 =
                                        [(v0 <<< (1 : BitVec 32)) ||| (rhsBv ^^^ 1#32),
                                          v1 <<< (1 : BitVec 32)] := by
                                      rw [htmpDEq, htmpCEq,
                                        show (0 : Nat) / 4 = 0 from rfl,
                                        show (4 : Nat) / 4 = 1 from rfl]
                                      rcases htw : tmpB with _ | ⟨_, _ | ⟨_, _⟩⟩
                                      · simp [htw] at htmpBL16
                                      · simp [htw] at htmpBL16
                                      · rfl
                                    rw [htake]; simp only [List.map_cons, List.map_nil]
                                    have hsh1 : (v1 <<< (1 : BitVec 32)).toNat = 2 * v1.toNat := by
                                      have hp := bv32_lit_pol v1 (by omega) 0#32 (by decide)
                                      simpa using hp
                                    rw [bv32_lit_mkLit v0 rhsBv (by omega) hrhsBvLe1, hsh1]
                                    rfl
                                  clear hmC htmpCEq htmpCL htmpDEq hmB1
                                  refine wp_call_of_spec _ _ (hctx.hApp
                                    (work, work + 393216#64, 2#64, ())
                                    _ _ X ⟨out1, tmpD, nv.toNat, F0, Facc1,
                                      array (t := i32) cert certs ⋆ R_u2,
                                      by framecalc using hmD, hout1L,
                                      by rw [htmpDL16]; decide, by rw [htmpDL16]; decide,
                                      hdec1, hinv1,
                                      by rw [show (2#64).toNat = 2 from rfl, htkD2]
                                         unfold mkLit; intro l hl
                                         simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                                         rcases hl with rfl | rfl <;> (try split) <;> omega,
                                      by intro α hα; rw [show (2#64).toNat = 2 from rfl, htkD2]
                                         exact hbin2 α hα, ?_⟩)
                                  intro _ out2 mB2 hout2L _ hinv2 hmB2
                                  subst hRu2
                                  sym =>
                                    fsteps
                                    tactic =>
                                      exact hctx.hQ 1#64 out2 valsWs poolW mrkJ tq1 tmpD mB2
                                        ⟨hout2L, hlens.2.1, hlens.2.2.1, hpoolWL,
                                          hlens.2.2.2.2.1, hlens.2.2.2.2.2.1, htmpDL16⟩
                                        (Or.inr (Or.inl rfl)) hmrkZero hvals hinv2
                                        (fun _ => hpoolOk1) (fun h => absurd h (by decide))
                                        (by unfold Vxg2WorkSlices; framecalc using hmB2)
                      · ftactic =>
                          sym =>
                            fstep
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_state0 (fun (_ : Unit) m' => mlW = m' ∧
                                  outK32.toNat ≤ 4)
                                (fun _ () _ ⟨hmEq34, hkLe4⟩ => ?_) (fun J34 hJ34 => ?_)
                              rotate_left
                              · sym =>
                                  fsteps_nogrp
                                  · tactic =>
                                      have h3 : outK32.toNat = 3 := by
                                        have heq3 : outKBv = 3#64 := ‹_›
                                        have := congrArg BitVec.toNat heq3
                                        rwa [houtKBvNat] at this
                                      exact hJ34 () mlW ⟨rfl, by omega⟩
                                  · tactic =>
                                      have h4 : outK32.toNat = 4 := by
                                        have heq4 : outKBv = 4#64 := ‹_›
                                        have := congrArg BitVec.toNat heq4
                                        rwa [houtKBvNat] at this
                                      exact hJ34 () mlW ⟨rfl, by omega⟩
                                  · tactic =>
                                      sym =>
                                        fsteps
                                        tactic =>
                                          exact hctx.hQ 1#64 outWs valsWs poolW mrkJ tq1 tmpWs mlW
                                            ⟨hlens.1, hlens.2.1, hlens.2.2.1, hpoolWL,
                                              hlens.2.2.2.2.1, hlens.2.2.2.2.2.1,
                                              hlens.2.2.2.2.2.2⟩
                                            (Or.inr (Or.inl rfl)) hmrkZero hvals
                                            ⟨Facc, hdecOut, hinv⟩ (fun _ => hpoolOk1)
                                            (fun h => absurd h (by decide)) hmlFull
                              · subst hmEq34
                                simp only [Blocks.get_here]
                                refine vxg2_comb_emit_k34_wp hctx hnv8192 hcert60 hkLe4
                                  hrhsBvLe1 hovFit hovBndJ hrowEnt hlens.1 hlens.2.2.2.2.2.2
                                  hdecOut hinv hmlFull
                                  fun outM tmpM FaccM m' houtML htmpML hdecM hinvM hmM => ?_
                                apply hJ () m'
                                sym =>
                                  fsteps
                                  tactic =>
                                    exact hctx.hQ 1#64 outM valsWs poolW mrkJ tq1 tmpM m'
                                      ⟨houtML, hlens.2.1, hlens.2.2.1, hpoolWL,
                                        hlens.2.2.2.2.1, hlens.2.2.2.2.2.1, htmpML⟩
                                      (Or.inr (Or.inl rfl)) hmrkZero hvals ⟨FaccM, hdecM, hinvM⟩
                                      (fun _ => hpoolOk1) (fun h => absurd h (by decide)) hmM
    · tactic =>
        sym =>
          fsteps
          tactic =>
            exact hctx.hQ 1#64 outWs valsWs poolW mrkJ tq1 tmpWs mlW
              ⟨hlens.1, hlens.2.1, hlens.2.2.1, hpoolWL,
                hlens.2.2.2.2.1, hlens.2.2.2.2.2.1, hlens.2.2.2.2.2.2⟩
              (Or.inr (Or.inl rfl)) hmrkZero hvals ⟨Facc, hdecOut, hinv⟩
              (fun _ => hpoolOk1) (fun h => absurd h (by decide)) hmlFull
    · tactic =>
        sym =>
          fsteps
          tactic =>
            exact hctx.hQ 1#64 outWs valsWs poolW mrkJ tq1 tmpWs mlW
              ⟨hlens.1, hlens.2.1, hlens.2.2.1, hpoolWL,
                hlens.2.2.2.2.1, hlens.2.2.2.2.2.1, hlens.2.2.2.2.2.2⟩
              (Or.inr (Or.inl rfl)) hmrkZero hvals ⟨Facc, hdecOut, hinv⟩
              (fun _ => hpoolOk1) (fun h => absurd h (by decide)) hmlFull

private theorem comb_j_inv_step {F0 : List (List Nat)} {certs mrkJ tq1 : List (BitVec 32)}
    {ovPos j tcnt nv : BitVec 64} {ov32 rhsBv : BitVec 32}
    (hmrkJL : mrkJ.length = 16384) (hnv8192 : nv.toNat ≤ 8192)
    (hovLtMrk : ov32.toNat < mrkJ.length)
    (hovFit : ovPos.toNat + j.toNat < certs.length)
    (hov32Eq : ov32 = certs.getD (ovPos.toNat + j.toNat) 0#32)
    (hovLtNv : ov32.toNat < nv.toNat)
    (hmrkOv1 : mrkJ.getD ov32.toNat 0#32 = 1#32)
    (hj1 : (j + 1 : BitVec 64).toNat = j.toNat + 1)
    (hovBndJ : ∀ i < j.toNat, (certs.getD (ovPos.toNat + i) 0#32).toNat < nv.toNat)
    (hmrkJ01 : ∀ v < nv.toNat, mrkJ.getD v 0#32 = 0#32 ∨ mrkJ.getD v 0#32 = 1#32)
    (hcovJ : ∀ v < nv.toNat, mrkJ.getD v 0#32 ≠ 0#32 →
      ∃ q < tcnt.toNat, (tq1.getD q 0#32).toNat = v)
    (hsumJ : ∀ α : Nat → Bool, ClausesSat α F0 →
      (xorMrk32Sum mrkJ α nv.toNat !=
        xorEvalVars α ((slice32 certs ovPos.toNat j.toNat).map BitVec.toNat)) =
        (rhsBv != 0#32)) :
    let pkM := mrkJ.set ov32.toNat 0#32
    (∀ i < (j + 1 : BitVec 64).toNat, (certs.getD (ovPos.toNat + i) 0#32).toNat < nv.toNat) ∧
    (∀ v < nv.toNat, pkM.getD v 0#32 = 0#32 ∨ pkM.getD v 0#32 = 1#32) ∧
    (∀ v < nv.toNat, pkM.getD v 0#32 ≠ 0#32 →
      ∃ q < tcnt.toNat, (tq1.getD q 0#32).toNat = v) ∧
    (∀ α : Nat → Bool, ClausesSat α F0 →
      (xorMrk32Sum pkM α nv.toNat !=
        xorEvalVars α ((slice32 certs ovPos.toNat (j + 1 : BitVec 64).toNat).map BitVec.toNat)) =
        (rhsBv != 0#32)) := by
  refine ⟨fun i hi => by
      rw [hj1] at hi
      by_cases hij : i = j.toNat
      · subst hij; rw [← hov32Eq]; exact hovLtNv
      · exact hovBndJ i (by omega),
    fun v hv => by
      by_cases hvo : v = ov32.toNat
      · subst hvo; rw [getD_set_self_x _ _ _ _ hovLtMrk]; exact Or.inl rfl
      · rw [getD_set_ne_x _ _ _ (Ne.symm hvo)]; exact hmrkJ01 v hv,
    fun v hv hne => by
      by_cases hvo : v = ov32.toNat
      · subst hvo; rw [getD_set_self_x _ _ _ _ hovLtMrk] at hne; exact absurd rfl hne
      · rw [getD_set_ne_x _ _ _ (Ne.symm hvo)] at hne; exact hcovJ v hv hne,
    fun α hα => by
      rw [xorMrk32Sum_clear_one α hovLtNv (by omega) hmrkOv1,
        hj1, slice32_snoc_x certs ovPos.toNat j.toNat hovFit,
        List.map_append, List.map_cons, List.map_nil, xorEvalVars_snoc,
        getElem_eq_getD_u32_x certs _ hovFit, ← hov32Eq, ← hsumJ α hα]
      cases xorMrk32Sum mrkJ α nv.toNat <;>
        cases xorEvalVars α _ <;> cases α ov32.toNat <;> rfl⟩

private theorem comb_outSlice_props {F0 : List (List Nat)} {certs mrkJ : List (BitVec 32)}
    {ovPos nv : Nat} {outK32 rhsBv : BitVec 32}
    (hovFit : ovPos + outK32.toNat ≤ certs.length)
    (hovBndJ : ∀ i < outK32.toNat, (certs.getD (ovPos + i) 0#32).toNat < nv)
    (hmrkZero : ∀ v < nv, mrkJ.getD v 0#32 = 0#32)
    (hsumJ : ∀ α : Nat → Bool, ClausesSat α F0 →
      (xorMrk32Sum mrkJ α nv !=
        xorEvalVars α ((slice32 certs ovPos outK32.toNat).map BitVec.toNat)) =
        (rhsBv != 0#32)) :
    let outSlice := slice32 certs ovPos outK32.toNat
    outSlice.length = outK32.toNat ∧
    (∀ t < outK32.toNat, outSlice.getD t 0#32 = certs.getD (ovPos + t) 0#32) ∧
    (∀ v ∈ outSlice.map BitVec.toNat, v < nv) ∧
    XorRowEntailed F0 ⟨outSlice.map BitVec.toNat, rhsBv != 0#32⟩ := by
  let outSlice := slice32 certs ovPos outK32.toNat
  have hL : outSlice.length = outK32.toNat := by
    dsimp only [outSlice, slice32]; rw [List.length_take, List.length_drop]; omega
  have hGet : ∀ t < outK32.toNat, outSlice.getD t 0#32 = certs.getD (ovPos + t) 0#32 := by
    intro t ht; have hltS : t < outSlice.length := by rw [hL]; exact ht
    rw [← getElem_eq_getD_u32_x outSlice t hltS,
      slice32_getElem_x certs ovPos outK32.toNat t hltS,
      getElem_eq_getD_u32_x certs _ (by omega)]
  refine ⟨hL, hGet, fun v hv => ?_, fun α hα => ?_⟩
  · rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
    rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
    rw [getElem_eq_getD_u32_x outSlice t ht, hGet t (by rw [← hL]; exact ht)]
    exact hovBndJ t (by rw [← hL]; exact ht)
  · have hs := hsumJ α hα
    rw [xorMrk32Sum_zero α hmrkZero, Bool.false_bne] at hs; exact hs

private theorem setWidth32_and1_eq (packed : BitVec 64) :
    BitVec.setWidth 32 (packed &&& 1#64) = BitVec.setWidth 32 packed &&& 1#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_setWidth,
    show (1#64).toNat = 2 ^ 1 - 1 from rfl, show (1#32).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by omega : packed.toNat % 2 < 2 ^ 32)]
  exact (Nat.mod_mod_of_dvd packed.toNat ⟨2 ^ 31, by decide⟩).symm

private theorem comb_pool_w_step {poolWs poolW certs : List (BitVec 32)}
    {nXors ovPos w outK : Nat} {outK32 rhsBv valW : BitVec 32}
    (hpoolWL : poolW.length = 16384) (hnxLt : nXors < 2048) (hwLt : w < 6)
    (hpreW : ∀ i < 8 * nXors, poolW.getD i 0#32 = poolWs.getD i 0#32)
    (h0W : poolW.getD (8 * nXors) 0#32 = outK32)
    (h1W : poolW.getD (8 * nXors + 1) 0#32 = rhsBv)
    (hvsW : ∀ t < min w outK, poolW.getD (8 * nXors + 2 + t) 0#32 = certs.getD (ovPos + t) 0#32)
    (hval : w < outK → valW = certs.getD (ovPos + w) 0#32) :
    let pkP := poolW.set (8 * nXors + 2 + w) valW
    (∀ i < 8 * nXors, pkP.getD i 0#32 = poolWs.getD i 0#32) ∧
    pkP.getD (8 * nXors) 0#32 = outK32 ∧
    pkP.getD (8 * nXors + 1) 0#32 = rhsBv ∧
    (∀ t < min (w + 1) outK, pkP.getD (8 * nXors + 2 + t) 0#32 = certs.getD (ovPos + t) 0#32) := by
  refine ⟨fun i hi => by rw [getD_set_ne_x _ _ _ (by omega)]; exact hpreW i hi,
    by rw [getD_set_ne_x _ _ _ (by omega)]; exact h0W,
    by rw [getD_set_ne_x _ _ _ (by omega)]; exact h1W,
    fun t ht => ?_⟩
  by_cases htw : t = w
  · subst htw; rw [getD_set_self_x _ _ _ _ (by omega)]; exact hval (by omega)
  · rw [getD_set_ne_x _ _ _ (by omega)]; exact hvsW t (by omega)

private def vxg2CombPoolTailExpr (cert ovPos work rbase : BitVec 64)
    (outK32 rhsBv emitFBv : BitVec 32) : Expr Val Cont [i64] :=
  .group
    (fun Js =>
      Blocks.cons
        (fun (p : Tup Val [i64]) =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 .bool (by decide),
                  args := (Arg.var p.fst, Arg.imm 6, ()) } fun p_1 =>
            .jnz (Arg.var p_1.fst)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var rbase, Arg.imm 2, ()) } fun p_2 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p_2.fst, Arg.var p.fst, ()) } fun p_3 =>
                  .let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_3.fst, Arg.imm 4, ()) } fun p_4 =>
                    .let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (work + 196608#64), Arg.var p_4.fst, ()) } fun p_5 =>
                      .group
                        (fun _ =>
                          Blocks.cons
                            (fun (p_6 : Tup Val [i32]) =>
                              .store (Arg.var p_6.fst) (Arg.var p_5.fst)
                                (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_7 =>
                                  .jump Js.fst (Arg.var p_7.fst, ())))
                            Blocks.nil)
                        fun Js_1 =>
                          .let_ { sig := [i64, i64],
                                  code := OpCode.cmp CmpOp.ult i64 .bool (by decide),
                                  args := (Arg.var p.fst, Arg.var (BitVec.setWidth 64 outK32), ()) }
                            fun p_6 =>
                            .jnz (Arg.var p_6.fst)
                              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (Arg.var ovPos, Arg.var p.fst, ()) } fun p_7 =>
                                .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                        args := (Arg.var p_7.fst, Arg.imm 4, ()) } fun p_8 =>
                                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var cert, Arg.var p_8.fst, ()) } fun p_9 =>
                                    .load i32 (Arg.var p_9.fst) fun ld =>
                                      .jump Js_1.fst (Arg.var ld, ()))
                              (.jump Js_1.fst (Arg.imm 0, ())))
              (.group
                (fun _ =>
                  Blocks.cons
                    (fun (_ : Tup Val []) =>
                      vxg2CombEmitTailExpr cert ovPos work outK32 rhsBv emitFBv)
                    Blocks.nil)
                fun Js_0 =>
                  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 .bool (by decide),
                          args := (Arg.var (BitVec.setWidth 64 outK32), Arg.imm 0, ()) } fun p_2 =>
                    .jnz (Arg.var p_2.fst)
                      (.let_ { sig := [i32, i32],
                               code := OpCode.cmp CmpOp.eq i32 .bool (by decide),
                               args := (Arg.var rhsBv, Arg.imm 1, ()) } fun p_3 =>
                        .jnz (Arg.var p_3.fst) (.ret (Arg.imm 2, ())) (.jump Js_0.fst ()))
                      (.jump Js_0.fst ())))
        Blocks.nil)
    fun Js => .jump Js.fst (Arg.imm 0, ())

private theorem vxg2_comb_pool_tail_wp {Γ : Env}
    {cert ovPos work nXors nv : BitVec 64} {outK32 rhsBv emitFBv : BitVec 32}
    {certs outWs offsWs valsWs poolWs pool1 mrkJ tq1 tmpWs : List (BitVec 32)}
    {F0 Facc : List (List Nat)} {R : Mem 64 → Prop} {mlP : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : Vxg2CombCtx Γ cert work nXors nv certs offsWs poolWs F0 R Q X)
    (hlens : Vxg2SliceLens outWs offsWs valsWs poolWs mrkJ tq1 tmpWs)
    (hmrkJL : mrkJ.length = 16384) (htq1L : tq1.length = 16384)
    (hnv8192 : nv.toNat ≤ 8192) (hcert60 : certs.length < 2 ^ 60)
    (hnxLt : nXors.toNat < 2048) (houtK6 : outK32.toNat ≤ 6) (hrhsBvLe1 : rhsBv.toNat ≤ 1)
    (hovPosNat : ovPos.toNat + outK32.toNat ≤ certs.length)
    (hovBndJ : ∀ i < outK32.toNat, (certs.getD (ovPos.toNat + i) 0#32).toNat < nv.toNat)
    (hmrkZero : ∀ v < nv.toNat, mrkJ.getD v 0#32 = 0#32)
    (hvals : ValsSound F0 (2 * nv.toNat) valsWs)
    (hdecOut : Cnf1Decoded outWs nv.toNat Facc)
    (hinv : Vxg2StreamInv nv.toNat F0 Facc)
    (houtSliceL : (slice32 certs ovPos.toNat outK32.toNat).length = outK32.toNat)
    (houtSliceGet : ∀ t < outK32.toNat,
      (slice32 certs ovPos.toNat outK32.toNat).getD t 0#32 = certs.getD (ovPos.toNat + t) 0#32)
    (houtVarsBnd : ∀ v ∈ (slice32 certs ovPos.toNat outK32.toNat).map BitVec.toNat, v < nv.toNat)
    (hrowEnt : XorRowEntailed F0
      ⟨(slice32 certs ovPos.toNat outK32.toNat).map BitVec.toNat, rhsBv != 0#32⟩)
    (hrbaseNat : (nXors * 8#64).toNat = 8 * nXors.toNat)
    (hpool1L16 : pool1.length = 16384)
    (hpool1Pre : ∀ i < 8 * nXors.toNat, pool1.getD i 0#32 = poolWs.getD i 0#32)
    (hpool1_0 : pool1.getD (8 * nXors.toNat) 0#32 = outK32)
    (hpool1_1 : pool1.getD (8 * nXors.toNat + 1) 0#32 = rhsBv)
    (hmP1 : (array (t := i32) cert certs ⋆
      array (t := i32) (work + 196608#64) pool1 ⋆
      (array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
        array (t := i32) (work + 131072#64) valsWs ⋆
        array (t := i32) (work + 262144#64) mrkJ ⋆
        array (t := i32) (work + 327680#64) tq1 ⋆
        array (t := i32) (work + 393216#64) tmpWs ⋆ R)) mlP) :
    wp Γ Q X
      (vxg2CombPoolTailExpr cert ovPos work (nXors * 8#64) outK32 rhsBv emitFBv) mlP := by
  unfold vxg2CombPoolTailExpr
  let outKBv := BitVec.setWidth 64 outK32
  have houtKBvNat : outKBv.toNat = outK32.toNat := bv_setWidth64_toNat_x outK32
  generalize hRpool : (array (t := i32) work outWs ⋆
    array (t := i32) (work + 65536#64) offsWs ⋆
    array (t := i32) (work + 131072#64) valsWs ⋆
    array (t := i32) (work + 262144#64) mrkJ ⋆
    array (t := i32) (work + 327680#64) tq1 ⋆
    array (t := i32) (work + 393216#64) tmpWs ⋆ R) = R_pool at hmP1
  refine wp_loop_inv (ts := [i64])
    (fun (w, ()) mlW => ∃ poolW : List (BitVec 32),
      poolW.length = 16384 ∧ w.toNat ≤ 6 ∧
      (∀ i < 8 * nXors.toNat, poolW.getD i 0#32 = poolWs.getD i 0#32) ∧
      poolW.getD (8 * nXors.toNat) 0#32 = outK32 ∧
      poolW.getD (8 * nXors.toNat + 1) 0#32 = rhsBv ∧
      (∀ t < min w.toNat outK32.toNat,
        poolW.getD (8 * nXors.toNat + 2 + t) 0#32 = certs.getD (ovPos.toNat + t) 0#32) ∧
      (array (t := i32) cert certs ⋆
        array (t := i32) (work + 196608#64) poolW ⋆ R_pool) mlW)
    (fun (w, ()) _ => 6 - w.toNat)
    (fun J3 hJ3 => ?_) (fun J3 (w, ()) mlW hW ih3 => ?_)
  · sym =>
      fsteps
      tactic =>
        exact ⟨pool1, hpool1L16, Nat.zero_le _, hpool1Pre, hpool1_0,
          hpool1_1, fun _ h => by simp at h, hmP1⟩
  · clear pool1 hpool1L16 hpool1Pre hpool1_0 hpool1_1 hmP1
    rcases hW with ⟨poolW, hpoolWL, hwLe, hpreW, h0W, h1W, hvsW, hmlW⟩
    dsimp only [Blocks.get]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hwLt : w.toNat < 6 := ‹_›
          have hidxPw : ((nXors * 8#64 + 2#64 + w) * 4#64).toNat / 4 =
              8 * nXors.toNat + 2 + w.toNat := by
            rw [idx32_add3_bv_x _ 2#64 w
              (by rw [hrbaseNat]; change 8 * nXors.toNat + 2 + w.toNat < 2 ^ 60; omega),
              hrbaseNat]; rfl
          have hstW : ((nXors * 8#64 + 2#64 + w) * 4#64).toNat / 4 < poolW.length := by omega
          have hw1 : (w + 1 : BitVec 64).toNat = w.toNat + 1 :=
            bv64_add_x w 1 (by show w.toNat + 1 < 2 ^ 64; omega)
          by_cases hwk : w.toNat < outK32.toNat
          · have hwkCond : w.toNat < (BitVec.setWidth 64 outK32).toNat := by
              rwa [bv_setWidth64_toNat_x]
            have hidxCw : ((ovPos + w) * 4#64).toNat / 4 = ovPos.toNat + w.toNat :=
              idx32_add_bv_x ovPos w (by omega)
            have hloadCw : ((ovPos + w) * 4#64).toNat / 4 < certs.length := by
              rw [hidxCw]; omega
            sym =>
              fsteps
              · tactic => omega
              · tactic =>
                  rename_i _ pkP hpkPeq hpkPL hmPw
                  obtain ⟨hp1, hp2, hp3, hp4⟩ := comb_pool_w_step hpoolWL hnxLt hwLt hpreW h0W
                    h1W hvsW (fun _ => getElem_idx_eq_getD_x certs hloadCw (by omega) hidxCw)
                  rw [← hidxPw, ← hpkPeq] at hp1 hp2 hp3 hp4
                  rw [← hw1] at hp4
                  exact ⟨pkP, by omega, by omega, hp1, hp2, hp3, hp4, by framecalc using hmPw⟩
          · have hwkNotCond : ¬ w.toNat < (BitVec.setWidth 64 outK32).toNat := by
              rwa [bv_setWidth64_toNat_x]
            sym =>
              fsteps
              · tactic => omega
              · tactic =>
                  rename_i _ pkP hpkPeq hpkPL hmPw
                  obtain ⟨hp1, hp2, hp3, hp4⟩ := comb_pool_w_step hpoolWL hnxLt hwLt hpreW h0W
                    h1W hvsW (fun hlt => absurd hlt hwk)
                  rw [← hidxPw, ← hpkPeq] at hp1 hp2 hp3 hp4
                  rw [← hw1] at hp4
                  exact ⟨pkP, by omega, by omega, hp1, hp2, hp3, hp4, by framecalc using hmPw⟩
      · tactic =>
          have hwLt : ¬ w.toNat < 6 := ‹_›
          have hwEq6 : w.toNat = 6 := by omega
          have hpoolOk1 : PoolRowsOk F0 nv.toNat (nXors.toNat + 1) poolW :=
            poolRowsOk_snoc hctx.hpool hnxLt houtK6 hrhsBvLe1 houtSliceL hctx.hpoolL hpoolWL
              hpreW (by rw [h0W]; apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt outK32.isLt])
              h1W (fun t ht => by rw [hvsW t (by omega), houtSliceGet t ht])
              houtVarsBnd hrowEnt
          subst hRpool
          clear hpreW h0W h1W hvsW ih3 J3 hwLe hwLt hwEq6 hrbaseNat
          have hmlFull : (array (t := i32) cert certs ⋆
              Vxg2WorkSlices work outWs offsWs valsWs poolW mrkJ tq1 tmpWs ⋆ R) mlW := by
            unfold Vxg2WorkSlices; framecalc using hmlW
          clear hmlW
          refine wp_join_state0 (fun (_ : Unit) m' => mlW = m')
            (fun _ () _ hmEq0 => ?_) (fun J0 hJ0 => ?_)
          rotate_left
          · sym =>
              fsteps
              · tactic =>
                  have hk0 : outK32.toNat = 0 := by
                    have heq0 : outKBv = 0#64 := ‹_›
                    have := congrArg BitVec.toNat heq0; rwa [houtKBvNat] at this
                  have hr1 : rhsBv = 1#32 := ‹_›
                  have hnil : (slice32 certs ovPos.toNat outK32.toNat).map BitVec.toNat = [] := by
                    apply List.eq_nil_of_length_eq_zero
                    rw [List.length_map, houtSliceL, hk0]
                  rw [hnil, hr1] at hrowEnt
                  exact hctx.hQ 2#64 outWs valsWs poolW mrkJ tq1 tmpWs mlW
                    ⟨hlens.1, hlens.2.1, hlens.2.2.1, hpoolWL, hmrkJL, htq1L, hlens.2.2.2.2.2.2⟩
                    (Or.inr (Or.inr rfl)) hmrkZero hvals ⟨Facc, hdecOut, hinv⟩
                    (fun h => absurd h (by decide))
                    (fun _ => unsat_of_xorRow_nil hrowEnt) hmlFull
              · tactic => exact hJ0 () mlW rfl
              · tactic => exact hJ0 () mlW rfl
          · subst hmEq0; simp only [Blocks.get_here]
            exact vxg2_comb_emit_tail_wp hctx
              ⟨hlens.1, hlens.2.1, hlens.2.2.1, hlens.2.2.2.1, hmrkJL, htq1L, hlens.2.2.2.2.2.2⟩
              hpoolWL hnv8192 hcert60 hrhsBvLe1 hovPosNat hovBndJ hmrkZero hvals hdecOut hinv
              hpoolOk1 hrowEnt hmlFull

public theorem vxg2_step_xor_comb_wp (Γ : Env)
    (hTog : Γ.Has "vxg2_toggle_sources" vxg2ToggleSourcesSpec)
    (hClear : Γ.Has "vxg2_clear_marks" vxg2ClearMarksSpec)
    (hPop : Γ.Has "vxg2_popcnt32" vxg2Popcnt32Spec)
    (hApp : Γ.Has "vxg2_append_clause" vxg2AppendClauseSpec) :
    ∀ xs m Q X, vxg2StepXorCombSpec xs m Q X →
      Func.wp Γ vxg2_step_xor_comb_body xs m Q X := by
  rintro ⟨cert, cpos, work, nXors, nv, ⟨⟩⟩ mem Q X
    ⟨certs, outWs, offsWs, valsWs, poolWs, mrkWs, tqWs, tmpWs, F0, Facc, R,
      hm, hlens, hnv8192, hcpos5, hcert60, hcertFit, hdecOut, hinv, hvals, hpool, hmrkZ, hQ⟩
  have hret0 : Q (0#64, ()) mem :=
    hQ 0#64 outWs valsWs poolWs mrkWs tqWs tmpWs mem hlens (Or.inl rfl) hmrkZ hvals
      ⟨Facc, hdecOut, hinv⟩ (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm
  have hctx : Vxg2CombCtx Γ cert work nXors nv certs offsWs poolWs F0 R Q X :=
    ⟨hTog, hClear, hPop, hApp, hlens.2.1, hlens.2.2.2.1, hpool, hQ⟩
  clear hTog hClear hPop hApp hpool hQ
  have hidx1 : ((cpos + 1#64) * 4#64).toNat / 4 = cpos.toNat + 1 :=
    idx32_add_bv_x cpos 1#64 (by show cpos.toNat + 1 < 2 ^ 60; omega)
  have hidx2 : ((cpos + 2#64) * 4#64).toNat / 4 = cpos.toNat + 2 :=
    idx32_add_bv_x cpos 2#64 (by show cpos.toNat + 2 < 2 ^ 60; omega)
  have hidx3 : ((cpos + 3#64) * 4#64).toNat / 4 = cpos.toNat + 3 :=
    idx32_add_bv_x cpos 3#64 (by show cpos.toNat + 3 < 2 ^ 60; omega)
  have hidx4 : ((cpos + 4#64) * 4#64).toNat / 4 = cpos.toNat + 4 :=
    idx32_add_bv_x cpos 4#64 (by show cpos.toNat + 4 < 2 ^ 60; omega)
  have hload1 : ((cpos + 1#64) * 4#64).toNat / 4 < certs.length := by rw [hidx1]; omega
  have hload2 : ((cpos + 2#64) * 4#64).toNat / 4 < certs.length := by rw [hidx2]; omega
  have hload3 : ((cpos + 3#64) * 4#64).toNat / 4 < certs.length := by rw [hidx3]; omega
  have hload4 : ((cpos + 4#64) * 4#64).toNat / 4 < certs.length := by rw [hidx4]; omega
  have hget1 := getElem_idx_eq_getD_x certs hload1 (by omega) hidx1
  have hget2 := getElem_idx_eq_getD_x certs hload2 (by omega) hidx2
  have hget3 := getElem_idx_eq_getD_x certs hload3 (by omega) hidx3
  unfold Func.wp vxg2_step_xor_comb_body
  sym =>
    fsteps
    ftactic =>
      have houtKLe6 : (certs.getD (cpos.toNat + 2) 0#32).toNat ≤ 6 := by
        have h1 : ¬ (6 : BitVec 64).toNat <
            (certs[(cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'_).toNat % 2 ^ 64 := ‹_›
        have h2N : (cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cpos.toNat + 2 := by
          omega
        simp only [getElem_eq_getD_u32_x, bv32_toNat_mod64_x, h2N,
          show (6 : BitVec 64).toNat = 6 from rfl] at h1; omega
      have hrhsLe1 : (certs.getD (cpos.toNat + 3) 0#32).toNat ≤ 1 := by
        have h1 : ¬ (1 : BitVec 32).toNat <
            (certs[(cpos.toNat + 3) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'_).toNat := ‹_›
        have h3N : (cpos.toNat + 3) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cpos.toNat + 3 := by
          omega
        simp only [getElem_eq_getD_u32_x, h3N, show (1 : BitVec 32).toNat = 1 from rfl] at h1
        omega
      have hnxLt : nXors.toNat < 2048 := by
        have h1 : ¬ (2048 : BitVec 64).toNat ≤ nXors.toNat := hc
        change ¬ 2048 ≤ nXors.toNat at h1; omega
      clear hc hret0
      generalize certs[((cpos + 1#64) * 4#64).toNat / 4]'hload1 = nSrcs32 at hget1 ⊢
      generalize certs[((cpos + 2#64) * 4#64).toNat / 4]'hload2 = outK32 at hget2 ⊢
      generalize certs[((cpos + 3#64) * 4#64).toNat / 4]'hload3 = rhsBv at hget3 ⊢
      generalize certs[((cpos + 4#64) * 4#64).toNat / 4]'hload4 = emitFBv at ⊢
      have hnSrcsNat : nSrcs32.toNat = (certs.getD (cpos.toNat + 1) 0#32).toNat := by rw [hget1]
      have houtKNat : outK32.toNat = (certs.getD (cpos.toNat + 2) 0#32).toNat := by rw [hget2]
      have hrhsBvLe1 : rhsBv.toNat ≤ 1 := by rw [hget3]; exact hrhsLe1
      have houtK6 : outK32.toNat ≤ 6 := by rw [houtKNat]; exact houtKLe6
      have hfitK : cpos.toNat + 5 + nSrcs32.toNat + outK32.toNat ≤ certs.length := by
        rw [hnSrcsNat, houtKNat]; exact hcertFit
      have hcpos5Nat : (cpos + 5#64).toNat = cpos.toNat + 5 :=
        bv64_add_x cpos 5#64 (by show cpos.toNat + 5 < 2 ^ 64; omega)
      let nSrcsBv := BitVec.setWidth 64 nSrcs32; let outKBv := BitVec.setWidth 64 outK32
      have hnSrcsBvNat := bv_setWidth64_toNat_x nSrcs32
      have houtKBvNat := bv_setWidth64_toNat_x outK32
      refine wp_call_of_spec _ _ (hctx.hTog (cert, cpos + 5#64, nSrcsBv, work, nXors, ()) mem _ X
        ⟨certs, outWs, offsWs, valsWs, poolWs, mrkWs, tqWs, tmpWs, nv.toNat, F0, R, hm, hlens,
          hnv8192, by rw [hcpos5Nat, hnSrcsBvNat]; omega, hcert60, hctx.hpool, hmrkZ, ?_⟩)
      intro packed mrk1 tq1 m1 hmrk1L htq1L hm1 hpackFail hpackOk; clear hm hmrkZ
      sym =>
        fsteps_nogrp
        · tactic =>
            have hfailEq : packed = 0xFFFFFFFFFFFFFFFF#64 := ‹_›
            exact hctx.hQ 0#64 outWs valsWs poolWs mrk1 tq1 tmpWs m1
              ⟨hlens.1, hlens.2.1, hlens.2.2.1, hlens.2.2.2.1, hmrk1L, htq1L, hlens.2.2.2.2.2.2⟩
              (Or.inl rfl) (hpackFail hfailEq) hvals ⟨Facc, hdecOut, hinv⟩
              (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm1
        · ftactic =>
            have hokNe : packed ≠ 0xFFFFFFFFFFFFFFFF#64 := ‹_›
            obtain ⟨htcntLe, hmrk1_01, htq1Bnd, hcov1, hsum1⟩ := hpackOk hokNe
            exact vxg2_clear_marks_ret_wp hctx.hClear hmrk1L htq1L hnv8192
              htcntLe htq1Bnd hcov1 (by unfold Vxg2WorkSlices at hm1; framecalc using hm1)
              fun mrk' m' hL hZ hm' => hctx.hQ 0#64 outWs valsWs poolWs mrk' tq1 tmpWs m'
                ⟨hlens.1, hlens.2.1, hlens.2.2.1, hlens.2.2.2.1, hL, htq1L, hlens.2.2.2.2.2.2⟩
                (Or.inl rfl) hZ hvals ⟨Facc, hdecOut, hinv⟩
                (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                (by unfold Vxg2WorkSlices; framecalc using hm')
        · ftactic =>
            have hokNe : packed ≠ 0xFFFFFFFFFFFFFFFF#64 := ‹_›
            obtain ⟨htcntLe, hmrk1_01, htq1Bnd, hcov1, hsum1⟩ := hpackOk hokNe
            have ⟨hxorRhsBne, hxorRhs01⟩ := unpack_tcnt_rhs_x packed
            have hxorEq : BitVec.setWidth 32 (packed &&& 1#64) = rhsBv := hc
            have hsumRhs : ∀ α : Nat → Bool, ClausesSat α F0 →
                xorMrk32Sum mrk1 α nv.toNat = (rhsBv != 0#32) := by
              intro α hα; rw [hsum1 α hα, ← hxorRhsBne, hxorEq]
            generalize packed >>> (1 : Nat) = tcnt at htcntLe htq1Bnd hcov1 ⊢
            clear hxorEq hxorRhsBne hxorRhs01 hokNe hpackFail hpackOk hsum1
            have hovPosNat : (cpos + 5#64 + BitVec.setWidth 64 nSrcs32).toNat =
                cpos.toNat + 5 + nSrcs32.toNat := by
              change (cpos + 5#64 + nSrcsBv).toNat = _
              rw [bv64_add_x _ _ (by rw [hcpos5Nat, hnSrcsBvNat]; omega), hcpos5Nat, hnSrcsBvNat]
            generalize cpos + 5#64 + BitVec.setWidth 64 nSrcs32 = ovPos at hovPosNat ⊢
            clear nSrcsBv hnSrcsBvNat hcpos5Nat hnSrcsNat houtKNat hget1 hget2 hget3
              houtKLe6 hrhsLe1
            refine wp_loop_inv (ts := [i32, i64])
              (fun (_, j, ()) mlJ => ∃ mrkJ : List (BitVec 32),
                mrkJ.length = 16384 ∧ j.toNat ≤ outK32.toNat ∧
                (∀ i < j.toNat, (certs.getD (ovPos.toNat + i) 0#32).toNat < nv.toNat) ∧
                (∀ v < nv.toNat, mrkJ.getD v 0#32 = 0#32 ∨ mrkJ.getD v 0#32 = 1#32) ∧
                (∀ v < nv.toNat, mrkJ.getD v 0#32 ≠ 0#32 →
                  ∃ q < tcnt.toNat, (tq1.getD q 0#32).toNat = v) ∧
                (∀ α : Nat → Bool, ClausesSat α F0 →
                  (xorMrk32Sum mrkJ α nv.toNat !=
                    xorEvalVars α ((slice32 certs ovPos.toNat j.toNat).map BitVec.toNat)) =
                    (rhsBv != 0#32)) ∧
                (array (t := i32) cert certs ⋆
                  Vxg2WorkSlices work outWs offsWs valsWs poolWs mrkJ tq1 tmpWs ⋆ R) mlJ)
              (fun (_, j, ()) _ => outK32.toNat - j.toNat)
              (fun J1 hJ1 => ?_) (fun J1 (prevOv, j, ()) mlJ hJinv ih1 => ?_)
            · sym =>
                fsteps
                tactic =>
                  exact ⟨mrk1, hmrk1L, Nat.zero_le _, fun _ h => by simp at h, hmrk1_01, hcov1,
                    fun α hα => by simp [slice32, hsumRhs α hα], hm1⟩
            · clear hm1 hsumRhs hcov1 hmrk1_01
              rcases hJinv with ⟨mrkJ, hmrkJL, hjLe, hovBndJ, hmrkJ01, hcovJ, hsumJ, hmlJ⟩
              dsimp only [Blocks.get]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hjLt : j.toNat < outK32.toNat := by
                      have hlt : j.toNat < outK32.toNat % 2 ^ 64 := hc; omega
                    have hidxOv := idx32_add_bv_x ovPos j (by rw [hovPosNat]; omega)
                    have hloadOv : ((ovPos + j) * 4#64).toNat / 4 < certs.length := by
                      rw [hidxOv, hovPosNat]; omega
                    have hj1 : (j + 1 : BitVec 64).toNat = j.toNat + 1 :=
                      bv64_add_x j 1 (by show j.toNat + 1 < 2 ^ 64; omega)
                    unfold Vxg2WorkSlices at hmlJ
                    have hmJPre : (array (t := i32) cert certs ⋆
                        array (t := i32) (work + 262144#64) mrkJ ⋆
                        (array (t := i32) (work + 327680#64) tq1 ⋆ array (t := i32) work outWs ⋆
                          array (t := i32) (work + 65536#64) offsWs ⋆
                          array (t := i32) (work + 131072#64) valsWs ⋆
                          array (t := i32) (work + 196608#64) poolWs ⋆
                          array (t := i32) (work + 393216#64) tmpWs ⋆ R)) mlJ := by
                      framecalc using hmlJ
                    clear hmlJ
                    generalize hRj : (array (t := i32) (work + 327680#64) tq1 ⋆
                      array (t := i32) work outWs ⋆ array (t := i32) (work + 65536#64) offsWs ⋆
                      array (t := i32) (work + 131072#64) valsWs ⋆
                      array (t := i32) (work + 196608#64) poolWs ⋆
                      array (t := i32) (work + 393216#64) tmpWs ⋆ R) = R_j at hmJPre
                    have hov32Eq :=
                      getElem_idx_eq_getD_x certs hloadOv (by rw [hovPosNat]; omega) hidxOv
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        generalize certs[((ovPos + j) * 4#64).toNat / 4]'hloadOv = ov32 at hov32Eq ⊢
                        refine wp_join_state0 (fun (_ : Unit) m' => mlJ = m')
                          (fun _ () _ hmEqF => by
                            subst hmEqF; simp only [Blocks.get_here]; subst hRj
                            exact vxg2_clear_marks_ret_wp hctx.hClear hmrkJL htq1L hnv8192
                              htcntLe htq1Bnd hcovJ (by framecalc using hmJPre)
                              fun mrk' m' hL hZ hm' =>
                                hctx.hQ 0#64 outWs valsWs poolWs mrk' tq1 tmpWs m'
                                  ⟨hlens.1, hlens.2.1, hlens.2.2.1, hlens.2.2.2.1, hL, htq1L,
                                    hlens.2.2.2.2.2.2⟩
                                  (Or.inl rfl) hZ hvals ⟨Facc, hdecOut, hinv⟩
                                  (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                                  (by unfold Vxg2WorkSlices; framecalc using hm'))
                          (fun Jfail hJfail => ?_)
                        sym =>
                          fsteps_nogrp
                          · tactic => exact hJfail () mlJ rfl
                          · ftactic =>
                              have hovLtNv : ov32.toNat < nv.toNat := by
                                have hlt : ¬ nv.toNat ≤ ov32.toNat % 2 ^ 64 := hc
                                omega
                              have hovLtMrk : ov32.toNat < mrkJ.length := by rw [hmrkJL]; omega
                              have hloadMrkOv :
                                  (BitVec.setWidth 64 ov32 * 4#64).toNat / 4 < mrkJ.length := by
                                rw [idx32_bv_x _ (by rw [bv_setWidth64_toNat_x]; omega),
                                  bv_setWidth64_toNat_x]; exact hovLtMrk
                              refine wp_join_state0 (fun (_ : Unit) m' => mlJ = m')
                                (fun _ () _ hmEq1 => ?_) (fun J1ok hJ1ok => ?_)
                              rotate_left
                              · sym =>
                                  fsteps_nogrp
                                  · tactic => exact hJfail () mlJ rfl
                                  · tactic => exact hJ1ok () mlJ rfl
                                  · tactic => exact hJ1ok () mlJ rfl
                              · subst hmEq1; simp only [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  · tactic => exact hJfail () mlJ rfl
                                  · tactic =>
                                      change outK32.toNat - (j + 1 : BitVec 64).toNat < _; omega
                                  · tactic =>
                                      rename_i _ pkM hpkMeq hpkML hmJ1
                                      subst hRj
                                      have hmrkEq1 :
                                          mrkJ[ov32.toNat]'hovLtMrk = (1 : Val i32) := ‹_›
                                      have hmrkOv1 : mrkJ.getD ov32.toNat 0#32 = 1#32 := by
                                        rw [← getElem_eq_getD_u32_x mrkJ ov32.toNat hovLtMrk]
                                        exact hmrkEq1
                                      obtain ⟨h1, h2, h3, h4⟩ := comb_j_inv_step hmrkJL hnv8192
                                        hovLtMrk (by rw [hovPosNat]; omega) hov32Eq hovLtNv hmrkOv1
                                        hj1 hovBndJ hmrkJ01 hcovJ hsumJ
                                      rw [← hpkMeq] at h2 h3 h4
                                      exact ⟨pkM, by omega, by rw [hj1]; omega, h1, h2, h3, h4,
                                        by unfold Vxg2WorkSlices; framecalc using hmJ1⟩
                · ftactic =>
                    have hjGe : outK32.toNat ≤ j.toNat := by
                      have hlt : ¬ j.toNat < outK32.toNat % 2 ^ 64 := hc
                      omega
                    have hjEq : j.toNat = outK32.toNat := by omega
                    rw [hjEq] at hovBndJ hsumJ
                    clear ih1 J1 hjGe hjLe hjEq
                    refine wp_loop_inv (ts := [i64])
                      (fun (q, ()) mlQ =>
                        mlQ = mlJ ∧ q.toNat ≤ tcnt.toNat ∧
                        ∀ q' < q.toNat, mrkJ.getD (tq1.getD q' 0#32).toNat 0#32 = 0#32)
                      (fun (q, ()) _ => tcnt.toNat - q.toNat)
                      (fun J2 hJ2 => ?_) (fun J2 (q, ()) mlQ hQinv ih2 => ?_)
                    · sym =>
                        fsteps
                        tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h⟩
                    · rcases hQinv with ⟨rfl, hqLe, hqChk⟩
                      dsimp only [Blocks.get]
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hqLt : q.toNat < tcnt.toNat := ‹_›
                            have hloadTq : (q * 4#64).toNat / 4 < tq1.length := by
                              rw [idx32_bv_x q (by omega), htq1L]; omega
                            have htqQvLt :
                                (tq1[(q * 4#64).toNat / 4]'hloadTq).toNat < mrkJ.length := by
                              rw [getElem_idx_eq_getD_x tq1 hloadTq (by rw [htq1L]; omega)
                                (idx32_bv_x q (by omega)), hmrkJL]
                              have := htq1Bnd q.toNat hqLt; omega
                            have hloadMrkQ :
                                (BitVec.setWidth 64 (tq1[(q * 4#64).toNat / 4]'hloadTq) *
                                  4#64).toNat / 4 < mrkJ.length := by
                              rw [idx32_bv_x _ (by rw [bv_setWidth64_toNat_x]; omega),
                                bv_setWidth64_toNat_x]
                              exact htqQvLt
                            have hq1 : (q + 1 : BitVec 64).toNat = q.toNat + 1 :=
                              bv64_add_x q 1 (by show q.toNat + 1 < 2 ^ 64; omega)
                            unfold Vxg2WorkSlices at hmlJ
                            have hmQPre : (array (t := i32) (work + 262144#64) mrkJ ⋆
                                array (t := i32) (work + 327680#64) tq1 ⋆
                                (array (t := i32) cert certs ⋆ array (t := i32) work outWs ⋆
                                  array (t := i32) (work + 65536#64) offsWs ⋆
                                  array (t := i32) (work + 131072#64) valsWs ⋆
                                  array (t := i32) (work + 196608#64) poolWs ⋆
                                  array (t := i32) (work + 393216#64) tmpWs ⋆ R)) mlQ := by
                              framecalc using hmlJ
                            clear hmlJ
                            generalize hRq : (array (t := i32) cert certs ⋆
                              array (t := i32) work outWs ⋆
                              array (t := i32) (work + 65536#64) offsWs ⋆
                              array (t := i32) (work + 131072#64) valsWs ⋆
                              array (t := i32) (work + 196608#64) poolWs ⋆
                              array (t := i32) (work + 393216#64) tmpWs ⋆ R) = R_q at hmQPre
                            sym =>
                              fsteps
                              · ftactic =>
                                  subst hRq
                                  exact vxg2_clear_marks_ret_wp hctx.hClear hmrkJL htq1L hnv8192
                                    htcntLe htq1Bnd hcovJ hmQPre fun mrk' m' hL hZ hm' =>
                                      hctx.hQ 0#64 outWs valsWs poolWs mrk' tq1 tmpWs m'
                                        ⟨hlens.1, hlens.2.1, hlens.2.2.1, hlens.2.2.2.1, hL,
                                          htq1L, hlens.2.2.2.2.2.2⟩
                                        (Or.inl rfl) hZ hvals ⟨Facc, hdecOut, hinv⟩
                                        (fun h => absurd h (by decide))
                                        (fun h => absurd h (by decide))
                                        (by unfold Vxg2WorkSlices; framecalc using hm')
                              · tactic => omega
                              · tactic =>
                                  have hmrkQ0 :
                                      mrkJ.getD (tq1.getD q.toNat 0#32).toNat 0#32 = 0#32 := by
                                    have h1 := hc
                                    have hqIdx : q.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = q.toNat :=
                                      by omega
                                    simp only [getElem_eq_getD_u32_x, hqIdx] at h1; exact h1
                                  refine ⟨rfl, by rw [hq1]; omega, fun q' hq' => ?_⟩
                                  rw [hq1] at hq'
                                  by_cases hqq : q' = q.toNat
                                  · subst hqq; exact hmrkQ0
                                  · exact hqChk q' (by omega)
                        · ftactic =>
                            have hqGe : tcnt.toNat ≤ q.toNat := by
                              have hlt : ¬ q.toNat < tcnt.toNat := hc; omega
                            have hqEq : q.toNat = tcnt.toNat := by omega
                            rw [hqEq] at hqChk
                            have hmrkZero : ∀ v < nv.toNat, mrkJ.getD v 0#32 = 0#32 :=
                              mrk_all_zero_of_tq_checked hcovJ hqChk
                            obtain ⟨houtSliceL, houtSliceGet, houtVarsBnd, hrowEnt⟩ :=
                              comb_outSlice_props (by rw [hovPosNat]; omega) hovBndJ hmrkZero hsumJ
                            clear ih2 J2 hqGe hqLe hqEq hqChk hcovJ hmrkJ01 htq1Bnd htcntLe hsumJ
                            have hrbaseNat : (nXors * 8#64).toNat = 8 * nXors.toNat :=
                              bv64_mul8_x nXors (by omega)
                            have hidxP0 : ((nXors * 8#64 + 0#64) * 4#64).toNat / 4 =
                                8 * nXors.toNat := by
                              rw [idx32_add_bv_x _ 0#64
                                (by rw [hrbaseNat]; change 8 * nXors.toNat + 0 < 2 ^ 60; omega),
                                hrbaseNat]; change 8 * nXors.toNat + 0 = _; omega
                            have hidxP1 : ((nXors * 8#64 + 1#64) * 4#64).toNat / 4 =
                                8 * nXors.toNat + 1 := by
                              rw [idx32_add_bv_x _ 1#64
                                (by rw [hrbaseNat]; change 8 * nXors.toNat + 1 < 2 ^ 60; omega),
                                hrbaseNat]; rfl
                            have hpoolL := hctx.hpoolL
                            have hst0 : ((nXors * 8#64 + 0#64) * 4#64).toNat / 4 <
                                poolWs.length := by omega
                            have hst1 : ((nXors * 8#64 + 1#64) * 4#64).toNat / 4 <
                                poolWs.length := by omega
                            unfold Vxg2WorkSlices at hmlJ
                            have hmPoolPre : (array (t := i32) cert certs ⋆
                                array (t := i32) (work + 196608#64) poolWs ⋆
                                (array (t := i32) work outWs ⋆
                                  array (t := i32) (work + 65536#64) offsWs ⋆
                                  array (t := i32) (work + 131072#64) valsWs ⋆
                                  array (t := i32) (work + 262144#64) mrkJ ⋆
                                  array (t := i32) (work + 327680#64) tq1 ⋆
                                  array (t := i32) (work + 393216#64) tmpWs ⋆ R)) mlQ := by
                              framecalc using hmlJ
                            clear hmlJ
                            generalize hRpool : (array (t := i32) work outWs ⋆
                              array (t := i32) (work + 65536#64) offsWs ⋆
                              array (t := i32) (work + 131072#64) valsWs ⋆
                              array (t := i32) (work + 262144#64) mrkJ ⋆
                              array (t := i32) (work + 327680#64) tq1 ⋆
                              array (t := i32) (work + 393216#64) tmpWs ⋆ R) =
                                R_pool at hmPoolPre
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i _ pool0 hpool0Eq hpool0L hm0 _ pool1 hpool1Eq hpool1L hmP1
                                have hpool1L16 : pool1.length = 16384 := by omega
                                have houtKTrunc : BitVec.setWidth 32 outKBv = outK32 := by
                                  apply BitVec.eq_of_toNat_eq
                                  rw [BitVec.toNat_setWidth, houtKBvNat,
                                    Nat.mod_eq_of_lt outK32.isLt]
                                have hpool1Pre : ∀ i < 8 * nXors.toNat,
                                    pool1.getD i 0#32 = poolWs.getD i 0#32 := by
                                  intro i hi; rw [hpool1Eq, hidxP1, getD_set_ne_x _ _ _ (by omega),
                                    hpool0Eq, hidxP0, getD_set_ne_x _ _ _ (by omega)]
                                have hpool1_0 : pool1.getD (8 * nXors.toNat) 0#32 = outK32 := by
                                  rw [hpool1Eq, hidxP1, getD_set_ne_x _ _ _ (by omega),
                                    hpool0Eq, hidxP0, getD_set_self_x _ _ _ _ (by omega),
                                    houtKTrunc]
                                have hpool1_1 : pool1.getD (8 * nXors.toNat + 1) 0#32 = rhsBv := by
                                  rw [hpool1Eq, hidxP1, getD_set_self_x _ _ _ _ (by omega)]
                                clear hm0 pool0 hpool0Eq hpool0L hpool1Eq hpool1L hmPoolPre hidxP0
                                  hidxP1 hst0 hst1 hpoolL
                                subst hRpool
                                exact vxg2_comb_pool_tail_wp hctx
                                  ⟨hlens.1, hlens.2.1, hlens.2.2.1, hlens.2.2.2.1, hmrkJL, htq1L,
                                    hlens.2.2.2.2.2.2⟩
                                  hmrkJL htq1L hnv8192 hcert60 hnxLt houtK6 hrhsBvLe1
                                  (by rw [hovPosNat]; omega) hovBndJ hmrkZero hvals hdecOut hinv
                                  houtSliceL houtSliceGet houtVarsBnd hrowEnt hrbaseNat hpool1L16
                                  hpool1Pre hpool1_0 hpool1_1 (by framecalc using hmP1)

end LeanQbe.T.Examples.Vibesat.Xor
