/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_string_mk
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_str_alloc_cap
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_write
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_dec_obj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_string_mk` (`Runtime.Proofs.Strings.lcnf_string_mk`)

Proves the `Γ`-parametric contract `lcnf_string_mk_wp` against `lcnfStringMkSpec` over any
environment `Γ` supplying `r2b_utf8_len`, `r2b_str_alloc_cap`, `r2b_utf8_write`, and
`r2_dec_obj`.

Zero `public section`, zero `public meta import`, zero legacy `LcnfC0*Proof/Spec` imports,
zero hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- `Γ`-parametric WP soundness proof for `lcnf_string_mk` against `lcnfStringMkSpec`. -/
public theorem lcnf_string_mk_wp (Γ : Env)
    (hr2b_utf8_len : Γ.Has "r2b_utf8_len" r2bUtf8LenSpec)
    (hr2b_str_alloc_cap : Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec)
    (hr2b_utf8_write : Γ.Has "r2b_utf8_write" r2bUtf8WriteSpec)
    (hr2_dec_obj : Γ.Has "r2_dec_obj" r2DecObjSpec) :
    ∀ xs m Q X, lcnfStringMkSpec xs m Q X → Func.wp Γ lcnf_string_mk_body xs m Q X := by
  intro ⟨rt, cs, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, lcnf_string_mk_body, lcnfStringMkSpec] at hPre ⊢
  rcases hPre with ⟨st, cps, objs, R, hlist, hwfObjs, hcsPre, hm, hPost⟩
  let bs := utf8EncodeList cps
  change LeanQbe.T.wp _ _ _ _ _
  refine wp_loop_group
    (fun n (xs : Tup Val [i64, i64, i64]) mL =>
      mL = m ∧
      ∃ pfx rem,
        pfx ++ rem = cps ∧
        rem.length = n ∧
        IsListInHeap objs xs.2.2.1 rem ∧
        (utf8EncodeList pfx).length < strMaxCap ∧
        xs.1 = BitVec.ofNat 64 (utf8EncodeList pfx).length ∧
        xs.2.1 = BitVec.ofNat 64 pfx.length) ?_ ?_
  · intro J1 n ⟨tb, cl, cur, ⟨⟩⟩ mL hL1 ⟨hmEq, pfx, rem, hsp, hnEq, hrem, htbLt, htbEq, hclEq⟩
    subst hmEq; subst htbEq; subst hclEq
    have htb64 : (utf8EncodeList pfx).length < 2 ^ 64 := by unfold strMaxCap at htbLt; omega
    have htbTo : (BitVec.ofNat 64 (utf8EncodeList pfx).length).toNat =
        (utf8EncodeList pfx).length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htb64]
    have hpfxLt : pfx.length < strMaxCap :=
      Nat.lt_of_le_of_lt (utf8EncodeList_len_ge pfx) htbLt
    have hpfx64 : pfx.length < 2 ^ 64 := by unfold strMaxCap at hpfxLt; omega
    have hand := isListInHeap_and1 hrem
    by_cases hcur : (cur &&& 1#64) = 0#64
    · obtain ⟨hd, tl, nxt, node, hremEq, hmemN, haN, hcN, hfN, htl⟩ := hand.1 hcur
      subst hremEq
      obtain ⟨kN, hkN, hobjN⟩ := List.getElem_of_mem hmemN
      have hmN : (lcnfObjMem node ⋆ (lcnfHeap (objs.take kN) ⋆ lcnfHeap (objs.drop (kN + 1)) ⋆
          rtC0Inv rt st ⋆ R)) mL := by
        rw [lcnfHeap_focus_elem hkN hobjN] at hm
        framecalc [-FC.cell64_eq_bytes, -FC.region_open]
      have hloadHd : loadVal mL i64 (cur + 8#64) = some hd := by
        dsimp only at haN; rw [← haN]; exact r2b_listCons_load8 hcN hfN hmN
      have hloadNxt : loadVal mL i64 (cur + 16#64) = some nxt := by
        dsimp only at haN; rw [← haN]; exact r2b_listCons_load16 hcN hfN hmN
      let cpNat := ((hd >>> 1) &&& (4294967295 : BitVec 64)).toNat
      let stepLen := utf8LenNat cpNat
      have hstepLe4 : stepLen ≤ 4 := (utf8LenNat_bounds cpNat).2
      have hstep64 : stepLen < 2 ^ 64 := by
        dsimp only [stepLen]; exact Nat.lt_of_le_of_lt hstepLe4 (by decide)
      have hstepTo : (BitVec.ofNat 64 stepLen).toNat = stepLen := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstep64]
      have hcpShift : (hd >>> BitVec.signExtend 64 1#32) = hd >>> 1 := by
        rw [BitVec.ushiftRight_eq', bv64_sext1_toNat]
      have hsumEq : BitVec.ofNat 64 (utf8EncodeList pfx).length +
          BitVec.ofNat 64 (utf8LenNat ((hd >>> 1) &&& (4294967295 : BitVec 64)).toNat) =
          BitVec.ofNat 64 ((utf8EncodeList (pfx ++ [hd])).length) := by
        rw [utf8EncodeList_append, utf8EncodeList_single, List.length_append,
          utf8EncodeBytes_length, show (0xffffffff#64 : BitVec 64) = 4294967295 from rfl]
        exact (BitVec.ofNat_add _ _).symm
      have hsum64 : (utf8EncodeList (pfx ++ [hd])).length < 2 ^ 64 := by
        rw [utf8EncodeList_append, utf8EncodeList_single, List.length_append,
          utf8EncodeBytes_length]
        have h4 : utf8LenNat ((hd >>> 1) &&& 0xffffffff#64).toNat ≤ 4 := hstepLe4
        unfold strMaxCap at htbLt; omega
      have hsumTo : (BitVec.ofNat 64 (utf8EncodeList (pfx ++ [hd])).length).toNat =
          (utf8EncodeList (pfx ++ [hd])).length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum64]
      sym =>
        fsteps
        tactic => {
          refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ hd ?_ ?_
          · simpa only [Arg.val_var, lift2,
              show (8 : BitVec 64) = 8#64 from rfl] using hloadHd
          · sym =>
              fsteps
              tactic => {
                try rw [hcpShift]
                refine wp_call_of_spec _ _ (hr2b_utf8_len _ _ _ _ ?_)
                dsimp only [r2bUtf8LenSpec, vals, Tup.map, Arg.val]
                try dsimp only
                try rw [LeanQbe.T.wp_let]; try dsimp only [LeanQbe.T.Op.wp, LeanQbe.T.OpCode.wp,
                  LeanQbe.T.lift2, LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, LeanQbe.T.vals]
                try rw [show (4294967295#64 : BitVec 64) = 4294967295 from rfl]
                rw [hsumEq]
                simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hov : 268435415 ≤ (utf8EncodeList (pfx ++ [hd])).length
                · have hcmpT : (268435415#64 : BitVec 64) ≤
                      BitVec.ofNat 64 (utf8EncodeList (pfx ++ [hd])).length := by
                    rw [BitVec.le_def, hsumTo]; exact hov
                  have hbsGe : strMaxCap ≤ bs.length := by
                    have hsp' : cps = (pfx ++ [hd]) ++ tl := by rw [← hsp]; simp
                    dsimp only [bs]; rw [hsp', utf8EncodeList_append, List.length_append]
                    unfold strMaxCap; omega
                  rw [ite_eq_left hbsGe] at hPost
                  sym =>
                    fsteps
                    all_goals tactic =>
                      first
                      | exact hPost
                      | (exfalso
                         try rw [show (4294967295#64 : BitVec 64) = 4294967295 from rfl] at *
                         try rw [hsumEq] at *
                         first
                         | exact (by bv_omega : ¬ (268435415#64 : BitVec 64) ≤ _) hcmpT
                         | exact (by bv_omega : BitVec.ofNat 64 _ < 268435415#64).not_ge hcmpT)
                · have hok : (utf8EncodeList (pfx ++ [hd])).length < strMaxCap := by
                    unfold strMaxCap; omega
                  have hcmpF : ¬ (268435415#64 : BitVec 64) ≤
                      BitVec.ofNat 64 (utf8EncodeList (pfx ++ [hd])).length := by
                    rw [BitVec.le_def, hsumTo,
                      show (268435415#64 : BitVec 64).toNat = 268435415 from rfl]
                    omega
                  sym =>
                    fsteps
                    tactic => {
                      refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ nxt ?_ ?_
                      · simpa only [Arg.val_var, lift2,
                          show (16 : BitVec 64) = 16#64 from rfl] using hloadNxt
                      · sym =>
                          fsteps
                          tactic => {
                            have haddCl : BitVec.ofNat 64 pfx.length + (1 : BitVec 64) =
                                BitVec.ofNat 64 (pfx ++ [hd]).length := by
                              simp only [List.length_append, List.length_singleton]
                              exact (BitVec.ofNat_add _ 1).symm
                            try rw [show (4294967295#64 : BitVec 64) = 4294967295 from rfl]
                            rw [hsumEq, haddCl]
                            refine hL1 tl.length
                              (BitVec.ofNat 64 (utf8EncodeList (pfx ++ [hd])).length,
                                BitVec.ofNat 64 (pfx ++ [hd]).length, nxt, ()) mL
                              (by rw [← hnEq]; simp)
                              ⟨rfl, pfx ++ [hd], tl, by rw [← hsp]; simp,
                                rfl, htl, hok, rfl, rfl⟩ } } } }
    · obtain ⟨hcsEq, hnil⟩ := hand.2 hcur
      subst hnil
      rw [List.append_nil] at hsp
      have hpfxEq : pfx = cps := hsp
      have hltMax : bs.length < strMaxCap := by
        dsimp only [bs]; rw [← hpfxEq]; exact htbLt
      rw [ite_eq_right (Nat.not_le.mpr hltMax)] at hPost
      rcases hPost with ⟨hav, hk⟩
      have hcap64 : bs.length + 1 < 2 ^ 64 := by unfold strMaxCap at hltMax; omega
      have hcapEq : BitVec.ofNat 64 bs.length + (1 : BitVec 64) =
          BitVec.ofNat 64 (bs.length + 1) :=
        (BitVec.ofNat_add bs.length 1).symm
      have hcapTo : (BitVec.ofNat 64 (bs.length + 1)).toNat = bs.length + 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64]
      sym =>
        fsteps
        tactic => {
          rw [hpfxEq] at *
          dsimp only [bs] at hcapEq hcapTo ⊢
          try rw [hcapEq]
          try rw [show BitVec.ofNat 64 (utf8EncodeList cps).length + 1#64 =
            BitVec.ofNat 64 ((utf8EncodeList cps).length + 1) from
            (BitVec.ofNat_add _ 1).symm]
          refine wp_call_of_spec _ _ (hr2b_str_alloc_cap _ _ _ _ ?_)
          dsimp only [r2bStrAllocCapSpec, vals, Tup.map, Arg.val]
          have hbsTo : (BitVec.ofNat 64 (utf8EncodeList cps).length).toNat =
              (utf8EncodeList cps).length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold strMaxCap at hltMax; omega)]
          rw [hbsTo, hcapTo, ite_eq_left ⟨hltMax, Nat.lt_succ_self _, hltMax⟩]
          refine ⟨st, lcnfHeap objs ⋆ R, hav,
            (by framecalc [-FC.cell64_eq_bytes, -FC.region_open]),
            fun dst st1 m1 hdst0 hdst8 hpr1 hrem1 _ hm1 => by {
              try dsimp only
              let rest2 := rtC0Inv rt st1 ⋆ cell64 dst strHeaderWord ⋆
                cell64 (dst + 8#64) (BitVec.ofNat 64 bs.length + 1#64) ⋆
                cell64 (dst + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
                cell64 (dst + 24#64) (BitVec.ofNat 64 cps.length) ⋆
                bytes (dst + 32#64 + BitVec.ofNat 64 bs.length) [(0 : UInt8)] ⋆
                region (dst + 32#64 + BitVec.ofNat 64 bs.length + 1#64)
                  (strAllocBytes (bs.length + 1) - (32 + bs.length + 1)) ⋆
                lcnfHeap objs ⋆ R
              refine wp_loop_group
                (fun n2 (xs : Tup Val [i64, i64]) mL2 =>
                  ∃ pfx2 rem2,
                    pfx2 ++ rem2 = cps ∧
                    rem2.length = n2 ∧
                    IsListInHeap objs xs.1 rem2 ∧
                    xs.2.1 = BitVec.ofNat 64 (utf8EncodeList pfx2).length ∧
                    (bytes (dst + 32#64) (utf8EncodeList pfx2) ⋆
                      region (dst + 32#64 + BitVec.ofNat 64 (utf8EncodeList pfx2).length)
                        (utf8EncodeList rem2).length ⋆ rest2) mL2) ?_ ?_
              · intro J2 n2 ⟨cur2, pos2, ⟨⟩⟩ mL2 hL2
                  ⟨pfx2, rem2, hsp2, hn2, hrem2, hpos2Eq, hmL2⟩
                subst hpos2Eq
                have hand2 := isListInHeap_and1 hrem2
                by_cases hcur2 : (cur2 &&& 1#64) = 0#64
                · obtain ⟨hd, tl, nxt, node, hrem2Eq, hmemN, haN, hcN, hfN, htl⟩ := hand2.1 hcur2
                  subst hrem2Eq
                  obtain ⟨kN, hkN, hobjN⟩ := List.getElem_of_mem hmemN
                  have hfocusN := lcnfHeap_focus_elem hkN hobjN
                  have hmL2N : (lcnfObjMem node ⋆ (lcnfHeap (objs.take kN) ⋆
                      lcnfHeap (objs.drop (kN + 1)) ⋆ bytes (dst + 32#64) (utf8EncodeList pfx2) ⋆
                      region (dst + 32#64 + BitVec.ofNat 64 (utf8EncodeList pfx2).length)
                        (utf8EncodeList (hd :: tl)).length ⋆
                      rtC0Inv rt st1 ⋆ cell64 dst strHeaderWord ⋆
                      cell64 (dst + 8#64) (BitVec.ofNat 64 bs.length + 1#64) ⋆
                      cell64 (dst + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
                      cell64 (dst + 24#64) (BitVec.ofNat 64 cps.length) ⋆
                      bytes (dst + 32#64 + BitVec.ofNat 64 bs.length) [(0 : UInt8)] ⋆
                      region (dst + 32#64 + BitVec.ofNat 64 bs.length + 1#64)
                        (strAllocBytes (bs.length + 1) - (32 + bs.length + 1)) ⋆ R)) mL2 := by
                    dsimp only [rest2] at hmL2; rw [hfocusN] at hmL2
                    framecalc [-FC.cell64_eq_bytes, -FC.region_open]
                  have hloadHd : loadVal mL2 i64 (cur2 + 8#64) = some hd := by
                    dsimp only at haN; rw [← haN]; exact r2b_listCons_load8 hcN hfN hmL2N
                  let cp2 := (hd >>> 1) &&& (4294967295 : BitVec 64)
                  let seg := utf8EncodeBytes cp2.toNat
                  have hremLen : (utf8EncodeList (hd :: tl)).length =
                      seg.length + (utf8EncodeList tl).length := by
                    dsimp only [seg, cp2]
                    simp only [utf8EncodeList, List.length_append, utf8EncodeBytes_length]
                    rw [show (0xffffffff#64 : BitVec 64) = 4294967295 from rfl]
                  have hbsEq : bs.length = (utf8EncodeList pfx2).length +
                      (seg.length + (utf8EncodeList tl).length) := by
                    have h0 : bs = utf8EncodeList pfx2 ++ utf8EncodeList (hd :: tl) := by
                      dsimp only [bs]; rw [← hsp2, utf8EncodeList_append]
                    rw [h0, List.length_append, hremLen]
                  have hremFit : (utf8EncodeList (hd :: tl)).length ≤ 2 ^ 64 := by
                    unfold strMaxCap at hltMax; omega
                  sym =>
                    fsteps
                    tactic => {
                      refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ hd ?_ ?_
                      · simpa only [Arg.val_var, lift2,
                          show (8 : BitVec 64) = 8#64 from rfl] using hloadHd
                      · sym =>
                          fsteps
                          tactic => {
                            try rw [show (hd >>> BitVec.signExtend 64 1#32) = hd >>> 1 by
                              rw [BitVec.ushiftRight_eq', bv64_sext1_toNat]]
                            refine wp_call_of_spec _ _ (hr2b_utf8_write _ _ _ _ ?_)
                            dsimp only [r2bUtf8WriteSpec, vals, Tup.map, Arg.val]
                            refine ⟨(utf8EncodeList (hd :: tl)).length,
                              bytes (dst + 32#64) (utf8EncodeList pfx2) ⋆ rest2,
                              (by show seg.length ≤ (utf8EncodeList (hd :: tl)).length
                                  rw [hremLen]; exact Nat.le_add_right _ _),
                              hremFit,
                              (by framecalc [-FC.cell64_eq_bytes, -FC.region_open] :
                                (region (dst + 32#64 + BitVec.ofNat 64 (utf8EncodeList pfx2).length)
                                  (utf8EncodeList (hd :: tl)).length ⋆
                                  (bytes (dst + 32#64) (utf8EncodeList pfx2) ⋆ rest2)) mL2),
                              fun mW hmW => by {
                            try dsimp only
                            sym =>
                              fsteps
                              tactic => {
                            have hmWN : (lcnfObjMem node ⋆ (lcnfHeap (objs.take kN) ⋆
                                lcnfHeap (objs.drop (kN + 1)) ⋆
                                bytes (dst + 32#64) (utf8EncodeList pfx2) ⋆
                                bytes (dst + 32#64 + BitVec.ofNat 64 (utf8EncodeList pfx2).length)
                                  (utf8EncodeBytes
                                    ((hd >>> 1) &&& (4294967295 : BitVec 64)).toNat) ⋆
                                region (dst + 32#64 + BitVec.ofNat 64 (utf8EncodeList pfx2).length +
                                    BitVec.ofNat 64
                                      (utf8EncodeBytes ((hd >>> 1) &&&
                                        (4294967295 : BitVec 64)).toNat).length)
                                  ((utf8EncodeList (hd :: tl)).length -
                                    (utf8EncodeBytes ((hd >>> 1) &&&
                                      (4294967295 : BitVec 64)).toNat).length) ⋆
                                rtC0Inv rt st1 ⋆ cell64 dst strHeaderWord ⋆
                                cell64 (dst + 8#64) (BitVec.ofNat 64 bs.length + 1#64) ⋆
                                cell64 (dst + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
                                cell64 (dst + 24#64) (BitVec.ofNat 64 cps.length) ⋆
                                bytes (dst + 32#64 + BitVec.ofNat 64 bs.length) [(0 : UInt8)] ⋆
                                region (dst + 32#64 + BitVec.ofNat 64 bs.length + 1#64)
                                  (strAllocBytes (bs.length + 1) -
                                    (32 + bs.length + 1)) ⋆ R)) mW := by
                              dsimp only [rest2] at hmW
                              rw [hfocusN, show (32 : BitVec 64) = 32#64 from rfl] at hmW
                              framecalc [-FC.cell64_eq_bytes, -FC.region_open]
                            have hloadNxt' : loadVal mW i64 (cur2 + 16#64) = some nxt := by
                              dsimp only at haN; rw [← haN]; exact r2b_listCons_load16 hcN hfN hmWN
                            refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ nxt ?_ ?_
                            · simpa only [Arg.val_var, lift2,
                                show (16 : BitVec 64) = 16#64 from rfl] using hloadNxt'
                            · sym =>
                                fsteps
                                tactic => {
                              have hsegEq :
                                  utf8EncodeBytes ((hd >>> 1) &&& (4294967295 : BitVec 64)).toNat =
                                  seg := rfl
                              have hApp := bytes_append (dst + 32#64) (utf8EncodeList pfx2) seg
                                (by unfold strMaxCap at hltMax; omega)
                              have hnewPfx : utf8EncodeList (pfx2 ++ [hd]) =
                                  utf8EncodeList pfx2 ++ seg := by
                                rw [utf8EncodeList_append, utf8EncodeList_single]
                                rw [show (0xffffffff#64 : BitVec 64) = 4294967295 from rfl]
                              have hApp' : bytes (dst + 32#64) (utf8EncodeList (pfx2 ++ [hd])) =
                                  (bytes (dst + 32#64) (utf8EncodeList pfx2) ⋆
                                    bytes (dst + 32#64 +
                                      BitVec.ofNat 64 (utf8EncodeList pfx2).length) seg) := by
                                rw [hnewPfx, hApp]
                              have hposAdd : BitVec.ofNat 64 (utf8EncodeList pfx2).length +
                                  BitVec.ofNat 64 seg.length =
                                  BitVec.ofNat 64 (utf8EncodeList (pfx2 ++ [hd])).length := by
                                rw [hnewPfx, List.length_append]
                                exact (BitVec.ofNat_add _ _).symm
                              have hptrAdd : dst + 32#64 +
                                  BitVec.ofNat 64 (utf8EncodeList pfx2).length +
                                  BitVec.ofNat 64 seg.length =
                                  dst + 32#64 +
                                    BitVec.ofNat 64 (utf8EncodeList (pfx2 ++ [hd])).length := by
                                rw [← hposAdd, BitVec.add_assoc]
                              have htlLen : (utf8EncodeList (hd :: tl)).length - seg.length =
                                  (utf8EncodeList tl).length := by omega
                              rw [show (32 : BitVec 64) = 32#64 from rfl, hsegEq, htlLen, hptrAdd]
                                at hmW
                              have hmW' : (bytes (dst + 32#64) (utf8EncodeList (pfx2 ++ [hd])) ⋆
                                  region (dst + 32#64 +
                                    BitVec.ofNat 64 (utf8EncodeList (pfx2 ++ [hd])).length)
                                    (utf8EncodeList tl).length ⋆ rest2) mW := by
                                rw [hApp']
                                framecalc [-FC.cell64_eq_bytes, -FC.region_open]
                              have hposAdd' : BitVec.ofNat 64 (utf8EncodeList pfx2).length +
                                  BitVec.ofNat 64 (utf8EncodeBytes ((hd >>> 1) &&&
                                    (4294967295 : BitVec 64)).toNat).length =
                                  BitVec.ofNat 64 (utf8EncodeList (pfx2 ++ [hd])).length := hposAdd
                              rw [hposAdd']
                              exact hL2 tl.length (nxt,
                                BitVec.ofNat 64 (utf8EncodeList (pfx2 ++ [hd])).length, ()) mW
                                (by rw [← hn2]; simp)
                                ⟨pfx2 ++ [hd], tl, by rw [← hsp2]; simp,
                                  rfl, htl, rfl, hmW'⟩ } } }⟩ } }
                · obtain ⟨_, hnil2⟩ := hand2.2 hcur2
                  subst hnil2
                  rw [List.append_nil] at hsp2
                  rw [hsp2] at hmL2
                  dsimp only [rest2] at hmL2
                  simp only [utf8EncodeList, List.length_nil, region_zero, sep_emp] at hmL2
                  let rObj := mkStrObj dst 1#32 (bs.length + 1) bs (cps.length % 2 ^ 64)
                  have hcanR : StrCanon rObj :=
                    mkStrObj_canon hdst0 hdst8 (by decide) (Nat.le_refl _) hltMax
                      (Nat.mod_lt _ (by decide))
                  have hmObj : (rtC0Inv rt st1 ⋆ lcnfHeap objs ⋆ lcnfObjMem rObj ⋆ R) mL2 := by
                    have hparts : (cell64 dst strHeaderWord ⋆
                        cell64 (dst + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
                        cell64 (dst + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
                        cell64 (dst + 24#64) (BitVec.ofNat 64 (cps.length % 2 ^ 64)) ⋆
                        bytes (dst + 32#64) bs ⋆
                        bytes (dst + 32#64 + BitVec.ofNat 64 bs.length) [(0 : UInt8)] ⋆
                        region (dst + 32#64 + BitVec.ofNat 64 bs.length + 1#64)
                          (strAllocBytes (bs.length + 1) - (32 + bs.length + 1)) ⋆
                        (rtC0Inv rt st1 ⋆ lcnfHeap objs ⋆ R)) mL2 := by
                      dsimp only [bs] at hmL2 ⊢
                      rw [show BitVec.ofNat 64 (utf8EncodeList cps).length + 1#64 =
                          BitVec.ofNat 64 ((utf8EncodeList cps).length + 1) from
                        (BitVec.ofNat_add _ 1).symm,
                        show BitVec.ofNat 64 cps.length =
                          BitVec.ofNat 64 (cps.length % 2 ^ 64) from
                          BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat])] at hmL2
                      framecalc [-FC.cell64_eq_bytes, -FC.region_open]
                    have hmP := mkStrObj_mem_of_parts hltMax (Nat.le_refl _) hparts
                    framecalc [-FC.cell64_eq_bytes, -FC.region_open]
                  sym =>
                    fsteps
                    tactic => {
                      refine wp_call_of_spec _ _ (hr2_dec_obj _ _ _ _ ?_)
                      dsimp only [r2DecObjSpec, vals, Tup.map, Arg.val]
                      by_cases hcs1 : cs = 1#64
                      · subst hcs1
                        rw [ite_eq_left (Or.inr (by decide))]
                        sym =>
                          fsteps
                          tactic =>
                            exact hk dst st1 objs mL2 hdst0 hdst8 hpr1 hrem1 hcanR
                              (by simp only [DecObjRel, ite_eq_left (Or.inr (by decide :
                                (1#64 &&& 1#64 : BitVec 64) ≠ 0#64))])
                              (by framecalc [-FC.cell64_eq_bytes, -FC.region_open])
                      · have hnull : ¬ (cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64) := by
                          obtain ⟨o, hmem, ha, hrc⟩ := hcsPre hcs1
                          have hwo := hwfObjs o hmem
                          intro hbad
                          rcases hbad with h0 | h1
                          · exact hwo.1 (ha ▸ h0)
                          · exact h1 (bv64_and1_zero_of_mod8 (ha ▸ hwo.2.1))
                        rw [ite_eq_right hnull]
                        obtain ⟨o, hmem, ha, hrc⟩ := hcsPre hcs1
                        refine ⟨st1, objs, lcnfObjMem rObj ⋆ R, ⟨o, hmem, ha, fun h1 => ?_⟩,
                          hwfObjs, (by framecalc [-FC.cell64_eq_bytes, -FC.region_open]),
                          fun st2 objs' m2 hpr2 hrem2 hdec hm2 => by {
                        sym =>
                          fsteps
                          tactic =>
                            exact hk dst st2 objs' m2 hdst0 hdst8 (hpr1.trans hpr2) (by omega)
                              hcanR hdec (by framecalc [-FC.cell64_eq_bytes, -FC.region_open]) }⟩
                        · rw [workCap_eq_of_preservesMeta hpr1]; exact hrc h1 }
              · intro J2 hJ2
                exact @hJ2 cps.length (cs, 0#64, ()) m1
                  ⟨[], cps, rfl, rfl, hlist, rfl, (by
                    dsimp only [rest2, bs]
                    simp only [utf8EncodeList, List.length_nil]
                    rw [bytes_nil_eq, emp_sep, BitVec.add_zero]
                    framecalc [-FC.cell64_eq_bytes, -FC.region_open])⟩ }⟩ }
  · intro J1 hJ1
    exact @hJ1 cps.length (0#64, 0#64, cs, ()) m
      ⟨rfl, [], cps, rfl, rfl, hlist, by unfold strMaxCap; decide, rfl, rfl⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
