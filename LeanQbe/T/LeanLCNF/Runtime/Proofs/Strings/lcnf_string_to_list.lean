/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_string_to_list
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_decode_cp
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_decode_step
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_dec_obj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Cow
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_string_to_list` (`Runtime.Proofs.Strings.lcnf_string_to_list`)

Proves the `Γ`-parametric contract `lcnf_string_to_list_wp` against `lcnfStringToListSpec` over
any environment `Γ` supplying `r2b_utf8_decode_cp`, `r2b_utf8_decode_step`, `lcnf_alloc`, and
`r2_dec_obj`.

Zero `public section`, zero `public meta import`, zero legacy `LcnfC0*Proof/Spec` imports,
zero hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

local macro "r2b_steps" : tactic => `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; lc_hsteps))
local macro "r2b_call" h:ident : tactic =>
  `(tactic| (refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_); try lc_hstraight))

/-- `Γ`-parametric WP soundness proof for `lcnf_string_to_list` against `lcnfStringToListSpec`.
-/
public theorem lcnf_string_to_list_wp (Γ : Env)
    (hr2b_utf8_decode_cp : Γ.Has "r2b_utf8_decode_cp" r2bUtf8DecodeCpSpec)
    (hr2b_utf8_decode_step : Γ.Has "r2b_utf8_decode_step" r2bUtf8DecodeStepSpec)
    (hlcnf_alloc : Γ.Has "lcnf_alloc" lcnfAllocRemSpec)
    (hr2_dec_obj : Γ.Has "r2_dec_obj" r2DecObjSpec) :
    ∀ xs m Q X, lcnfStringToListSpec xs m Q X →
      Func.wp Γ lcnf_string_to_list_body xs m Q X := by
  intro ⟨rt, s, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_string_to_list_body, lcnfStringToListSpec] at hPre ⊢
  rcases hPre with ⟨st, sObj, objs, R, hsMem, hsAddr, hcan, hwfObjs, hrc1Ok, hremHav, hm, hk⟩
  let bs := strPayload sObj
  let cps := utf8DecodeFrom bs 0
  have hplenLt := str_payload_lt_max sObj hcan
  have hsz64 : bs.length < 2 ^ 64 := by
    dsimp only [bs]; unfold strMaxCap at hplenLt; omega
  have hszTo : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz64]
  obtain ⟨kS, hkS, hobjS⟩ := List.getElem_of_mem hsMem
  have hfocusS := lcnfHeap_focus_elem hkS hobjS
  have hloadSz : loadVal m i64 (s + 8#64) = some (BitVec.ofNat 64 (bs.length + 1)) := by
    have hmS : (lcnfObjMem sObj ⋆ (lcnfHeap (objs.take kS) ⋆ lcnfHeap (objs.drop (kS + 1)) ⋆
        rtC0Inv rt st ⋆ R)) m := by
      rw [hfocusS] at hm
      framecalc [-FC.cell64_eq_bytes, -FC.region_open]
    rw [← hsAddr]
    exact str_load_sz hcan hmS
  r2b_steps
  apply wp_load_of hloadSz
  r2b_steps
  rw [str_sz_sub1_eq sObj hcan]
  refine wp_loop_group
    (fun n (xs : Tup Val [i64, i64]) mL =>
      ∃ (posNat : Nat) (acc : List (BitVec 64)) (revObjs : List LcnfObj) (st1 : RtC0State),
        xs.2.1 = BitVec.ofNat 64 posNat ∧
        posNat ≤ bs.length ∧
        (utf8DecodeFrom bs posNat).length = n ∧
        st1.PreservesMeta st ∧
        st1.rem ≤ st.rem ∧
        24 * n ≤ st1.rem ∧
        ExclListMem xs.1 acc revObjs ∧
        acc.reverse ++ utf8DecodeFrom bs posNat = cps ∧
        (lcnfHeap revObjs ⋆ rtC0Inv rt st1 ⋆ lcnfHeap objs ⋆ R) mL) ?_ ?_
  · intro J1 n ⟨rev, pos, ⟨⟩⟩ mL hL1
      ⟨posNat, acc, revObjs, st1, hposEq, hposLe, hnEq, hpr1, hrem1, hremHav1, hrev, hsplit, hmL⟩
    subst hposEq
    have hpos64 : posNat < 2 ^ 64 := by omega
    have hposTo : (BitVec.ofNat 64 posNat).toNat = posNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpos64]
    by_cases hlt : posNat < bs.length
    · have hcmpT : BitVec.ofNat 64 posNat < BitVec.ofNat 64 bs.length := by
        rw [BitVec.lt_def, hposTo, hszTo]; exact hlt
      have hdecStepPos := utf8DecodeStepAt_pos hlt
      let step := utf8DecodeStepAt bs posNat
      let cp := utf8DecodeCpAt bs posNat
      have hstep64 : step < 2 ^ 64 := by dsimp only [step]; omega
      have hstepTo : (BitVec.ofNat 64 step).toNat = step := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstep64]
      have huf := utf8DecodeFrom_step hlt
      have hnPos : n = (utf8DecodeFrom bs (posNat + step)).length + 1 := by
        rw [← hnEq, huf, List.length_cons]
      have hrem24 : 24 ≤ st1.rem := by omega
      r2b_steps
      all_goals first
        | (exfalso
           exact (by assumption : ¬ BitVec.ofNat 64 posNat < BitVec.ofNat 64 bs.length) hcmpT)
        | (r2b_call hr2b_utf8_decode_cp
           dsimp only [r2bUtf8DecodeCpSpec, vals, Tup.map, Arg.val]
           refine ⟨bs, strRest sObj ⋆ lcnfHeap (objs.take kS) ⋆ lcnfHeap (objs.drop (kS + 1)) ⋆
             lcnfHeap revObjs ⋆ rtC0Inv rt st1 ⋆ R, hszTo.symm, ?_, ?_⟩
           · have hm0 : (lcnfObjMem sObj ⋆ (lcnfHeap (objs.take kS) ⋆
                 lcnfHeap (objs.drop (kS + 1)) ⋆ lcnfHeap revObjs ⋆ rtC0Inv rt st1 ⋆ R)) mL := by
               rw [hfocusS] at hmL
               framecalc [-FC.cell64_eq_bytes, -FC.region_open]
             rw [strObj_eq_bytes_rest hcan, hsAddr] at hm0
             framecalc [-FC.cell64_eq_bytes, -FC.region_open]
           · try dsimp only
             rw [hposTo]
             r2b_steps
             r2b_call hr2b_utf8_decode_step
             dsimp only [r2bUtf8DecodeStepSpec, vals, Tup.map, Arg.val]
             refine ⟨bs, strRest sObj ⋆ lcnfHeap (objs.take kS) ⋆ lcnfHeap (objs.drop (kS + 1)) ⋆
               lcnfHeap revObjs ⋆ rtC0Inv rt st1 ⋆ R, hszTo.symm, ?_, ?_⟩
             · have hm0 : (lcnfObjMem sObj ⋆ (lcnfHeap (objs.take kS) ⋆
                   lcnfHeap (objs.drop (kS + 1)) ⋆ lcnfHeap revObjs ⋆ rtC0Inv rt st1 ⋆ R)) mL := by
                 rw [hfocusS] at hmL
                 framecalc [-FC.cell64_eq_bytes, -FC.region_open]
               rw [strObj_eq_bytes_rest hcan, hsAddr] at hm0
               framecalc [-FC.cell64_eq_bytes, -FC.region_open]
             · try dsimp only
               rw [hposTo]
               r2b_steps
               r2b_call hlcnf_alloc
               dsimp only [lcnfAllocRemSpec, vals, Tup.map, Arg.val]
               have ha24 : align8 (24 : BitVec 64).toNat = 24 := by decide
               rw [ha24]
               refine ⟨st1, lcnfHeap revObjs ⋆ lcnfHeap objs ⋆ R,
                 by decide, by unfold rtMinObjBytes; decide, by unfold rtMaxObjBytes; decide,
                 Or.inr hrem24, (by framecalc [-FC.cell64_eq_bytes, -FC.region_open]),
                 fun node st2 m2 hnd0 hnd8 hpr2 hrem2Lo hrem2Hi hm2 => ?_⟩
               try dsimp only
               obtain ⟨w0, w1, w2, hm2c⟩ := region_to_3cells_rem (by decide : 24 ≤ 24)
                 (by decide : 24 ≤ 2 ^ 64)
                 (by framecalc [-FC.cell64_eq_bytes, -FC.region_open] :
                   (region node 24 ⋆ (rtC0Inv rt st2 ⋆ lcnfHeap revObjs ⋆ lcnfHeap objs ⋆ R)) m2)
               rw [show 24 - 24 = 0 by rfl, region_zero] at hm2c
               have hm2c0 : (cell64 node w0 ⋆ (cell64 (node + 8#64) w1 ⋆
                   cell64 (node + 16#64) w2 ⋆ rtC0Inv rt st2 ⋆ lcnfHeap revObjs ⋆
                   lcnfHeap objs ⋆ R)) m2 := by
                 framecalc [-FC.cell64_eq_bytes, -FC.region_open]
               apply wp_store64_imm (72620647070564353 : BitVec 64) hm2c0
               intro m3 hm3
               r2b_steps
               have hm3' : (cell64 (node + 8#64) w1 ⋆ (cell64 node listConsHeaderWord ⋆
                   cell64 (node + 16#64) w2 ⋆ rtC0Inv rt st2 ⋆ lcnfHeap revObjs ⋆
                   lcnfHeap objs ⋆ R)) m3 := by
                 rw [r2b_listConsHeaderWord_eq] at hm3
                 framecalc [-FC.cell64_eq_bytes, -FC.region_open]
               let hdVal := (cp <<< (BitVec.signExtend 64 1#32)) ||| 1#64
               have hsh : hdVal = (cp <<< 1) ||| 1#64 := by
                 dsimp only [hdVal]; rw [BitVec.shiftLeft_eq', bv64_sext1_toNat]
               apply wp_store64_var hm3'
               intro m4 hm4
               r2b_steps
               have hm4' : (cell64 (node + 16#64) w2 ⋆ (cell64 node listConsHeaderWord ⋆
                   cell64 (node + 8#64) ((cp <<< 1) ||| 1#64) ⋆ rtC0Inv rt st2 ⋆
                   lcnfHeap revObjs ⋆ lcnfHeap objs ⋆ R)) m4 := by
                 change (cell64 (node + 8#64) hdVal ⋆ _) m4 at hm4
                 rw [hsh] at hm4
                 framecalc [-FC.cell64_eq_bytes, -FC.region_open]
               apply wp_store64_var hm4'
               intro m5 hm5
               r2b_steps
               let oNew := mkListConsObj node 1#32 ((cp <<< 1) ||| 1#64) rev
               have hm5Mem : (lcnfObjMem oNew ⋆ (lcnfHeap revObjs ⋆ rtC0Inv rt st2 ⋆
                   lcnfHeap objs ⋆ R)) m5 := by
                 try rw [BitVec.or_comm 1#64] at hm5
                 exact mkListConsObj_mem hnd0 hnd8
                   (by framecalc [-FC.cell64_eq_bytes, -FC.region_open] :
                     (cell64 node listConsHeaderWord ⋆
                       cell64 (node + 8#64) ((cp <<< 1) ||| 1#64) ⋆
                       cell64 (node + 16#64) rev ⋆
                       (lcnfHeap revObjs ⋆ rtC0Inv rt st2 ⋆ lcnfHeap objs ⋆ R)) m5)
               have hm5Heap : (lcnfHeap (oNew :: revObjs) ⋆ rtC0Inv rt st2 ⋆
                   lcnfHeap objs ⋆ R) m5 := by
                 simp only [lcnfHeap]
                 framecalc [-FC.cell64_eq_bytes, -FC.region_open]
               have haddPos : BitVec.ofNat 64 posNat + BitVec.ofNat 64 step =
                   BitVec.ofNat 64 (posNat + step) :=
                 (BitVec.ofNat_add posNat step).symm
               rw [haddPos]
               refine hL1 (utf8DecodeFrom bs (posNat + step)).length (node,
                 BitVec.ofNat 64 (posNat + step), ()) m5 (by omega)
                 ⟨posNat + step, ((cp <<< 1) ||| 1#64) :: acc, oNew :: revObjs, st2, rfl,
                   hdecStepPos.2, rfl, hpr1.trans hpr2, by omega, by omega,
                   ExclListMem.cons rfl hnd0 hnd8 hrev, ?_, hm5Heap⟩
               simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
               rw [← huf, hsplit])
    · have hge : bs.length ≤ posNat := Nat.not_lt.mp hlt
      have hposEqLen : posNat = bs.length := by omega
      have hcmpF : ¬ BitVec.ofNat 64 posNat < BitVec.ofNat 64 bs.length := by
        rw [BitVec.lt_def, hposTo, hszTo]; exact hlt
      have hufEnd : utf8DecodeFrom bs posNat = [] := utf8DecodeFrom_end hlt
      rw [hufEnd, List.append_nil] at hsplit
      r2b_steps
      all_goals first
        | (exfalso; exact hcmpF (by assumption))
        | (r2b_call hr2_dec_obj
           dsimp only [r2DecObjSpec, vals, Tup.map, Arg.val]
           have hnotNull : ¬ (s = 0#64 ∨ (s &&& 1#64) ≠ 0#64) := by
             simp [hsAddr ▸ hcan.1, hsAddr ▸ bv64_and1_zero_of_mod8 hcan.2.1]
           rw [ite_eq_right hnotNull]
           refine ⟨st1, objs, lcnfHeap revObjs ⋆ R, ⟨sObj, hsMem, hsAddr, fun hrc1 => ?_⟩,
             hwfObjs, (by framecalc [-FC.cell64_eq_bytes, -FC.region_open]),
             fun st2 objs' m2 hpr2 hrem2 hdec hm2 => ?_⟩
           · rw [workCap_eq_of_preservesMeta hpr1]; exact hrc1Ok hrc1
           · try dsimp only
             refine wp_loop_group
               (fun n2 (xs : Tup Val [i64, i64]) mR =>
                 ∃ revRem resAcc revOs resOs,
                   revRem.length = n2 ∧
                   ExclListMem xs.1 revRem revOs ∧
                   ExclListMem xs.2.1 resAcc resOs ∧
                   revRem.reverse ++ resAcc = cps ∧
                   (lcnfHeap revOs ⋆ lcnfHeap resOs ⋆ rtC0Inv rt st2 ⋆
                     lcnfHeap objs' ⋆ R) mR) ?_ ?_
             · intro J2 n2 ⟨rv, rs, ⟨⟩⟩ mR hL2
                 ⟨revRem, resAcc, revOs, resOs, hn2, hrv, hrs, hcpsEq, hmR⟩
               have hand := exclListMem_and1 hrv
               by_cases hz : (rv &&& 1#64) = 0#64
               · obtain ⟨hd, tl, nxt, o, restO, hrevEq, hosEq, hoEq, hp0, hp8, htl⟩ := hand.1 hz
                 subst hrevEq; subst hosEq; subst hoEq
                 have hcl : ListConsCanon (mkListConsObj rv 1#32 hd nxt) :=
                   mkListConsObj_canon hp0 hp8 (by decide)
                 obtain ⟨hdx, nxtx, hft, hmemO⟩ := lcnfObjMem_listCons_eq hcl
                 dsimp only [mkListConsObj] at hft
                 injection hft with h1 h2; injection h2 with h3 _
                 subst h1; subst h3
                 have hmR' : (cell64 rv (mkListConsObj rv 1#32 hd nxt).header ⋆
                     cell64 (rv + 8#64) hd ⋆ cell64 (rv + 16#64) nxt ⋆
                     (lcnfHeap restO ⋆ lcnfHeap resOs ⋆ rtC0Inv rt st2 ⋆
                       lcnfHeap objs' ⋆ R)) mR := by
                   simp only [lcnfHeap] at hmR
                   rw [hmemO] at hmR
                   dsimp only [mkListConsObj] at hmR
                   framecalc [-FC.cell64_eq_bytes, -FC.region_open]
                 r2b_steps
                 all_goals first
                   | (exfalso; exact (by assumption : ¬ (rv &&& 1#64) = 0#64) hz)
                   | (apply wp_load_of (r2b_c0_load_cell64_raw16 hmR')
                      r2b_steps
                      have hmReady : (cell64 (rv + 16#64) nxt ⋆ (cell64 rv listConsHeaderWord ⋆
                        cell64 (rv + 8#64) hd ⋆ lcnfHeap restO ⋆ lcnfHeap resOs ⋆
                        rtC0Inv rt st2 ⋆ lcnfHeap objs' ⋆ R)) mR := by
                        rw [mkListConsObj_header] at hmR'
                        framecalc [-FC.cell64_eq_bytes, -FC.region_open]
                      apply wp_store64_var hmReady
                      intro mW hmW
                      r2b_steps
                      apply hL2 tl.length (nxt, rv, ()) mW (by rw [← hn2]; simp)
                      let oNew := mkListConsObj rv 1#32 hd rs
                      have hmemNew : (lcnfObjMem oNew ⋆ (lcnfHeap restO ⋆ lcnfHeap resOs ⋆
                          rtC0Inv rt st2 ⋆ lcnfHeap objs' ⋆ R)) mW :=
                        mkListConsObj_mem hp0 hp8
                          (by framecalc [-FC.cell64_eq_bytes, -FC.region_open] :
                            (cell64 rv listConsHeaderWord ⋆ cell64 (rv + 8#64) hd ⋆
                              cell64 (rv + 16#64) rs ⋆ (lcnfHeap restO ⋆ lcnfHeap resOs ⋆
                                rtC0Inv rt st2 ⋆ lcnfHeap objs' ⋆ R)) mW)
                      refine ⟨tl, hd :: resAcc, restO, oNew :: resOs, rfl, htl,
                        ExclListMem.cons rfl hp0 hp8 hrs, ?_, ?_⟩
                      · simp only [List.reverse_cons, List.append_assoc,
                          List.singleton_append] at hcpsEq ⊢
                        exact hcpsEq
                      · simp only [lcnfHeap]
                        framecalc [-FC.cell64_eq_bytes, -FC.region_open])
               · obtain ⟨_, hrNil, hoNil⟩ := hand.2 hz
                 subst hrNil; subst hoNil
                 simp only [List.reverse_nil, List.nil_append] at hcpsEq
                 subst hcpsEq
                 simp only [lcnfHeap, emp_sep] at hmR
                 r2b_steps
                 all_goals first
                   | (exfalso; exact hz (by assumption))
                   | (exact hk rs st2 resOs objs' mR (hpr1.trans hpr2) (by omega) hrs hdec
                        (by framecalc [-FC.cell64_eq_bytes, -FC.region_open]))
             · intro J2 hJ2
               exact @hJ2 acc.length (rev, 1#64, ()) m2
                 ⟨acc, [], revObjs, [], rfl, hrev, ExclListMem.nil,
                   by simpa using hsplit, (by
                     simp only [lcnfHeap, sep_emp]
                     framecalc [-FC.cell64_eq_bytes, -FC.region_open])⟩)
  · intro J1 hJ1
    exact @hJ1 (utf8DecodeFrom bs 0).length (1#64, 0#64, ()) m
      ⟨0, [], [], st, rfl, Nat.zero_le _, rfl,
        RtC0State.PreservesMeta.refl st, Nat.le_refl _, hremHav, ExclListMem.nil, rfl,
        (by simp only [lcnfHeap, emp_sep]; framecalc [-FC.cell64_eq_bytes, -FC.region_open])⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
