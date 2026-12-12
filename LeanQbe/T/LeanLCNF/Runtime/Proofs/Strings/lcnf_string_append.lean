/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_string_append` (`Runtime.Proofs.Strings.lcnf_string_append`)

Proves the `Γ`-parametric contract `lcnf_string_append_wp` against `lcnfStringAppendSpec` over any
environment `Γ` supplying `r2b_str_alloc_cap`, `r2_mem_copy_bytes`, and `r2_dec_obj`.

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
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

local macro "l4b_lets" : tactic => `(tactic| repeat (
  rw [wp_let]
  dsimp (config := { zeta := false }) only [Op.wp, OpCode.wp, Ty.hasFloat, List.any, i64, Ty.bool,
    vals, Arg.val_var, Arg.val_imm, lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool]
  try rw [ite_eq_right (by decide)]))

private theorem append_sep_alloc_pre (A B C : Mem 64 → Prop) {m : Mem 64}
    (hm : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m :=
  sep_cast hm (by ac_rfl)

private theorem append_sep_expose (A B C : Mem 64 → Prop) {m : Mem 64}
    (hm : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m :=
  sep_cast hm (by ac_rfl)

private theorem append_sep_rot312 (A B C D : Mem 64 → Prop) {m : Mem 64}
    (hm : (A ⋆ (B ⋆ C ⋆ D)) m) : (C ⋆ (A ⋆ B) ⋆ D) m :=
  sep_cast hm (by ac_rfl)

private theorem append_sep_rot231 (A B C D : Mem 64 → Prop) {m : Mem 64}
    (hm : (A ⋆ (B ⋆ C ⋆ D)) m) : (B ⋆ C ⋆ A ⋆ D) m :=
  sep_cast hm (by ac_rfl)

private theorem append_sep_dec_pre (A B C D : Mem 64 → Prop) {m : Mem 64}
    (hm : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ B ⋆ (C ⋆ D)) m :=
  sep_cast hm (by ac_rfl)

private theorem append_sep_dec_post (A B C D : Mem 64 → Prop) {m : Mem 64}
    (hm : (A ⋆ B ⋆ (C ⋆ D)) m) : (A ⋆ (C ⋆ B) ⋆ D) m :=
  sep_cast hm (by ac_rfl)

private theorem append_sep_merge_pre (C0 C1 C2 C3 B0 B1 Reg H RT R : Mem 64 → Prop) {m : Mem 64}
    (hm : (C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ B0 ⋆ B1 ⋆ Reg ⋆ (H ⋆ RT ⋆ R)) m) :
    (B1 ⋆ Reg ⋆ (C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ B0 ⋆ H ⋆ RT ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem append_str_mem_fold {addr : BitVec 64} {cap len : Nat} {pay : List UInt8}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hcap : pay.length + 1 ≤ cap) (hmax : cap ≤ strMaxCap)
    (hm : (cell64 addr strHeaderWord ⋆
      cell64 (addr + 8#64) (BitVec.ofNat 64 (pay.length + 1)) ⋆
      cell64 (addr + 16#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (addr + 24#64) (BitVec.ofNat 64 len) ⋆
      bytes (addr + 32#64) pay ⋆
      bytes (addr + 32#64 + BitVec.ofNat 64 pay.length) [(0 : UInt8)] ⋆
      region (addr + 32#64 + BitVec.ofNat 64 pay.length + 1#64)
        (strAllocBytes cap - (32 + pay.length + 1)) ⋆ Rest) m) :
    (lcnfObjMem (mkStrObj addr 1#32 cap pay len) ⋆ Rest) m := by
  framecalc [← fc_mkStrObj, -FC.cell64_eq_bytes, -FC.region_open]

private theorem append_copy2_wp (Γ : Env)
    (hr2_mem_copy_bytes : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec)
    {rt s1 s2 : BitVec 64} {st : RtC0State} {s1Obj s2Obj : LcnfObj} {objs : List LcnfObj}
    {k1 k2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kRest : Expr Val Cont [i64]}
    (hk1 : k1 < objs.length) (hobj1 : objs[k1] = s1Obj)
    (hk2 : k2 < objs.length) (hobj2 : objs[k2] = s2Obj)
    (hnd : (objs.map LcnfObj.addr).Nodup)
    (hs1Addr : s1Obj.addr = s1) (hc1 : StrCanon s1Obj)
    (hs2Mem : s2Obj ∈ objs) (hs2Addr : s2Obj.addr = s2) (hc2 : StrCanon s2Obj)
    (hleReg : (strPayload s2Obj).length ≤
      strAllocBytes s1Obj.cap - (32 + (strPayload s1Obj).length))
    (hmMerge : (region (s1Obj.addr + 32#64 + BitVec.ofNat 64 (strPayload s1Obj).length)
          (strAllocBytes s1Obj.cap - (32 + (strPayload s1Obj).length)) ⋆
        (cell64 s1Obj.addr s1Obj.header ⋆
          cell64 (s1Obj.addr + 8#64) (BitVec.ofNat 64 ((strPayload s1Obj).length + 1)) ⋆
          cell64 (s1Obj.addr + 16#64) (BitVec.ofNat 64 s1Obj.cap) ⋆
          cell64 (s1Obj.addr + 24#64) (BitVec.ofNat 64 s1Obj.strLen) ⋆
          bytes (s1Obj.addr + 32#64) (strPayload s1Obj) ⋆
          lcnfHeap (objs.eraseIdx k1) ⋆ rtC0Inv rt st ⋆ R)) m)
    (hkCopy : ∀ m2,
      (bytes (s1Obj.addr + 32#64 + BitVec.ofNat 64 (strPayload s1Obj).length) (strPayload s2Obj) ⋆
        region (s1Obj.addr + 32#64 + BitVec.ofNat 64 (strPayload s1Obj).length +
            BitVec.ofNat 64 (strPayload s2Obj).length)
          (strAllocBytes s1Obj.cap - (32 + (strPayload s1Obj).length) -
            (strPayload s2Obj).length) ⋆
        cell64 s1Obj.addr s1Obj.header ⋆
        cell64 (s1Obj.addr + 8#64) (BitVec.ofNat 64 ((strPayload s1Obj).length + 1)) ⋆
        cell64 (s1Obj.addr + 16#64) (BitVec.ofNat 64 s1Obj.cap) ⋆
        cell64 (s1Obj.addr + 24#64) (BitVec.ofNat 64 s1Obj.strLen) ⋆
        bytes (s1Obj.addr + 32#64) (strPayload s1Obj) ⋆
        lcnfHeap (objs.eraseIdx k1) ⋆ rtC0Inv rt st ⋆ R) m2 →
      wp Γ Q X kRest m2) :
    wp Γ Q X
      (Expr.call "r2_mem_copy_bytes" (as := [i64, i64, i64]) (bs := [])
        (Arg.var (s1 + 32#64 + BitVec.ofNat 64 (strPayload s1Obj).length),
          Arg.var (s2 + 32#64), Arg.var (BitVec.ofNat 64 (strPayload s2Obj).length), ())
        (fun _ => kRest)) m := by
  let p1 := strPayload s1Obj
  let p2 := strPayload s2Obj
  have hp1Lt := str_payload_lt_max s1Obj hc1
  have hp2Lt := str_payload_lt_max s2Obj hc2
  have hcap1Le264 := strAllocBytes_le_2pow64 s1Obj.cap hc1.2.2.2.2.2.2.2.2.1
  have hp2To : (BitVec.ofNat 64 p2.length).toNat = p2.length := by
    dsimp only [p2]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold strMaxCap at hp2Lt; omega)]
  by_cases hsEq : s1 = s2
  · have hkEq : k1 = k2 := by
      apply nodup_map_getElem_eq LcnfObj.addr hnd hk1 hk2
      rw [hobj1, hobj2, hs1Addr, hs2Addr, hsEq]
    have hs2Eq1 : s2Obj = s1Obj := by subst hkEq; rw [← hobj1, ← hobj2]
    have hp12 : p2 = p1 := by dsimp only [p1, p2]; rw [hs2Eq1]
    refine LeanQbe.T.wp_call_of_spec _ _ (hr2_mem_copy_bytes _ _ _ _ ?_)
    dsimp only [r2MemCopyBytesSpec, vals, Tup.map, Arg.val]
    rw [hs1Addr] at hmMerge
    refine ⟨p1, strAllocBytes s1Obj.cap - (32 + p1.length),
      cell64 s1 s1Obj.header ⋆
        cell64 (s1 + 8#64) (BitVec.ofNat 64 (p1.length + 1)) ⋆
        cell64 (s1 + 16#64) (BitVec.ofNat 64 s1Obj.cap) ⋆
        cell64 (s1 + 24#64) (BitVec.ofNat 64 s1Obj.strLen) ⋆
        lcnfHeap (objs.eraseIdx k1) ⋆ rtC0Inv rt st ⋆ R,
      by rw [hp2To, hp12], by rw [hp2To]; exact hleReg,
      by omega,
      by rw [← hsEq]; exact sep_cast hmMerge (by ac_rfl),
      fun m2 hm2 => ?_⟩
    rw [hp2To, hp12, ← hsEq] at hm2
    dsimp only [p1] at hm2
    have h21 : strPayload s2Obj = strPayload s1Obj := hp12
    rw [h21] at hm2
    apply hkCopy m2
    rw [h21, hs1Addr]
    exact sep_cast hm2 (by ac_rfl)
  · have hne21 : s2Obj.addr ≠ s1Obj.addr := by rw [hs1Addr, hs2Addr]; exact Ne.symm hsEq
    have hs2Er : s2Obj ∈ objs.eraseIdx k1 := by
      apply l4b_mem_eraseIdx_of_addr_ne hk1 hs2Mem; rw [hobj1]; exact hne21
    obtain ⟨k2', hk2', hobj2'⟩ := List.getElem_of_mem hs2Er
    have hf2 : lcnfHeap (objs.eraseIdx k1) =
        lcnfObjMem s2Obj ⋆ lcnfHeap ((objs.eraseIdx k1).eraseIdx k2') := by
      rw [lcnfHeap_focus (objs.eraseIdx k1) hk2', hobj2', ← lcnfHeap_eraseIdx (objs.eraseIdx k1)]
    have hm2Focus : (bytes (s2Obj.addr + 32#64) p2 ⋆
        (strRest s2Obj ⋆ lcnfHeap ((objs.eraseIdx k1).eraseIdx k2') ⋆
          region (s1Obj.addr + 32#64 + BitVec.ofNat 64 p1.length)
            (strAllocBytes s1Obj.cap - (32 + p1.length)) ⋆
          cell64 s1Obj.addr s1Obj.header ⋆
          cell64 (s1Obj.addr + 8#64) (BitVec.ofNat 64 (p1.length + 1)) ⋆
          cell64 (s1Obj.addr + 16#64) (BitVec.ofNat 64 s1Obj.cap) ⋆
          cell64 (s1Obj.addr + 24#64) (BitVec.ofNat 64 s1Obj.strLen) ⋆
          bytes (s1Obj.addr + 32#64) p1 ⋆ rtC0Inv rt st ⋆ R)) m := by
      dsimp only [p2]
      rw [hf2, strObj_eq_bytes_rest hc2] at hmMerge
      exact sep_cast hmMerge (by ac_rfl)
    refine LeanQbe.T.wp_call_of_spec _ _ (hr2_mem_copy_bytes _ _ _ _ ?_)
    dsimp only [r2MemCopyBytesSpec, vals, Tup.map, Arg.val]
    rw [hs1Addr] at hmMerge
    rw [hs1Addr, hs2Addr] at hm2Focus
    refine ⟨p2, strAllocBytes s1Obj.cap - (32 + p1.length),
      strRest s2Obj ⋆ lcnfHeap ((objs.eraseIdx k1).eraseIdx k2') ⋆
        cell64 s1 s1Obj.header ⋆
        cell64 (s1 + 8#64) (BitVec.ofNat 64 (p1.length + 1)) ⋆
        cell64 (s1 + 16#64) (BitVec.ofNat 64 s1Obj.cap) ⋆
        cell64 (s1 + 24#64) (BitVec.ofNat 64 s1Obj.strLen) ⋆
        bytes (s1 + 32#64) p1 ⋆ rtC0Inv rt st ⋆ R,
      hp2To.symm, by rw [hp2To]; exact hleReg, by omega,
      sep_cast hm2Focus (by ac_rfl), fun m2 hm2 => ?_⟩
    have hmCl : (lcnfHeap (objs.eraseIdx k1) ⋆
        bytes (s1 + 32#64 + BitVec.ofNat 64 p1.length) p2 ⋆
        region (s1 + 32#64 + BitVec.ofNat 64 p1.length + BitVec.ofNat 64 p2.length)
          (strAllocBytes s1Obj.cap - (32 + p1.length) - p2.length) ⋆
        cell64 s1 s1Obj.header ⋆
        cell64 (s1 + 8#64) (BitVec.ofNat 64 (p1.length + 1)) ⋆
        cell64 (s1 + 16#64) (BitVec.ofNat 64 s1Obj.cap) ⋆
        cell64 (s1 + 24#64) (BitVec.ofNat 64 s1Obj.strLen) ⋆
        bytes (s1 + 32#64) p1 ⋆ rtC0Inv rt st ⋆ R) m2 := by
      dsimp only [p2] at *
      rw [hp2To] at hm2
      rw [hf2, strObj_eq_bytes_rest hc2, hs2Addr]
      exact sep_cast hm2 (by ac_rfl)
    rw [← hs1Addr] at hmCl
    exact hkCopy m2 (sep_cast hmCl (by ac_rfl))

private theorem append_inplace_wp (Γ : Env)
    (hr2_mem_copy_bytes : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec)
    {rt s1 s2 : BitVec 64} {st : RtC0State} {s1Obj s2Obj : LcnfObj} {objs : List LcnfObj}
    {k1 k2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hk1 : k1 < objs.length) (hobj1 : objs[k1] = s1Obj)
    (hk2 : k2 < objs.length) (hobj2 : objs[k2] = s2Obj)
    (hnd : (objs.map LcnfObj.addr).Nodup)
    (hs1Addr : s1Obj.addr = s1) (hc1 : StrCanon s1Obj)
    (hs2Mem : s2Obj ∈ objs) (hs2Addr : s2Obj.addr = s2) (hc2 : StrCanon s2Obj)
    (hrc1 : s1Obj.rc = 1#32)
    (hnewLt : (strPayload s1Obj).length + (strPayload s2Obj).length < strMaxCap)
    (hcapOk : (strPayload s1Obj).length + (strPayload s2Obj).length + 1 ≤ s1Obj.cap)
    (hm : (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m)
    (hpostK : ∀ r st' objs' m',
      r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
      (True → r = s1 ∧ st' = st ∧
        objs' = objs.map fun o =>
          if o.addr = s1 then mkStrObj s1 1#32 s1Obj.cap
            (strPayload s1Obj ++ strPayload s2Obj) ((s1Obj.strLen + s2Obj.strLen) % 2 ^ 64)
          else o) →
      (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ R) m' → Q (r, ()) m') :
    let p1 := strPayload s1Obj
    let p2 := strPayload s2Obj
    let newSz := p1.length + p2.length
    wp Γ Q X
      (Expr.call "r2_mem_copy_bytes" (as := [i64, i64, i64]) (bs := [])
        (Arg.var (s1 + 32#64 + BitVec.ofNat 64 p1.length),
          Arg.var (s2 + 32#64), Arg.var (BitVec.ofNat 64 p2.length), ())
        fun _ =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var s1, Arg.imm 32, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.var (BitVec.ofNat 64 newSz), ())⟩
              fun p =>
              Expr.let_ ⟨OpCode.trunc 64 8, (Arg.imm 0, ())⟩ fun p_1 =>
                Expr.store (t := i8) (Arg.var p_1.fst) (Arg.var p.fst)
                  (Expr.let_ ⟨OpCode.add i64, (Arg.var s1, Arg.imm 8, ())⟩ fun p =>
                    Expr.let_ ⟨OpCode.add i64, (Arg.var (BitVec.ofNat 64 newSz), Arg.imm 1, ())⟩
                      fun p_2 =>
                      Expr.store (t := i64) (Arg.var p_2.fst) (Arg.var p.fst)
                        (Expr.let_ ⟨OpCode.add i64, (Arg.var s1, Arg.imm 24, ())⟩ fun p =>
                          Expr.let_ ⟨OpCode.add i64,
                              (Arg.var (BitVec.ofNat 64 s1Obj.strLen),
                                Arg.var (BitVec.ofNat 64 s2Obj.strLen), ())⟩ fun p_3 =>
                            Expr.store (t := i64) (Arg.var p_3.fst) (Arg.var p.fst)
                              (Expr.ret (Arg.var s1, ()))))) m := by
  intro p1 p2 newSz
  have hlenApp : (p1 ++ p2).length = newSz := by simp [newSz]
  have hnew64 : newSz < 2 ^ 64 := by
    dsimp only [newSz, p1, p2] at *; unfold strMaxCap at hnewLt; omega
  have hnew164 : newSz + 1 < 2 ^ 64 := by
    dsimp only [newSz, p1, p2] at *; unfold strMaxCap at hnewLt; omega
  have hlen1Lt := str_len_lt_64 s1Obj hc1
  have hlen2Lt := str_len_lt_64 s2Obj hc2
  have hhdrWord : s1Obj.header = strHeaderWord := by
    rcases hc1 with ⟨_, _, _, hcs, ho, htag, _, _, _, _, _, _⟩
    dsimp only [LcnfObj.header, strHeaderWord]; rw [hrc1, hcs, ho, htag]; decide
  have hmS1 : (lcnfObjMem s1Obj ⋆ (lcnfHeap (objs.eraseIdx k1) ⋆ rtC0Inv rt st ⋆ R)) m := by
    have hf := lcnfHeap_focus objs hk1
    rw [hobj1, ← lcnfHeap_eraseIdx objs] at hf
    rw [hf] at hm
    exact sep_cast hm (by ac_rfl)
  have hregFit : 1 + (strAllocBytes s1Obj.cap - (32 + p1.length + 1)) ≤ 2 ^ 64 := by
    have := strAllocBytes_le_2pow64 s1Obj.cap hc1.2.2.2.2.2.2.2.2.1; omega
  have hmElim := lcnfObjMem_string_elim hc1 hmS1
  have hmMerge : (region (s1Obj.addr + 32#64 + BitVec.ofNat 64 p1.length)
        (1 + (strAllocBytes s1Obj.cap - (32 + p1.length + 1))) ⋆
      (cell64 s1Obj.addr s1Obj.header ⋆
        cell64 (s1Obj.addr + 8#64) (BitVec.ofNat 64 (p1.length + 1)) ⋆
        cell64 (s1Obj.addr + 16#64) (BitVec.ofNat 64 s1Obj.cap) ⋆
        cell64 (s1Obj.addr + 24#64) (BitVec.ofNat 64 s1Obj.strLen) ⋆
        bytes (s1Obj.addr + 32#64) p1 ⋆
        lcnfHeap (objs.eraseIdx k1) ⋆ rtC0Inv rt st ⋆ R)) m :=
    bytes1_merge_region hregFit (append_sep_merge_pre _ _ _ _ _ _ _ _ _ _ hmElim)
  have hremEq : 1 + (strAllocBytes s1Obj.cap - (32 + p1.length + 1)) =
      strAllocBytes s1Obj.cap - (32 + p1.length) := by
    have h1 := strAllocBytes_ge s1Obj.cap
    have h2 : p1.length + 1 ≤ s1Obj.cap := by
      have hplen := strPayload_length hc1; have hac := hc1.2.2.2.2.2.2.2.1
      dsimp only [p1]; omega
    dsimp only [p1] at h2 ⊢; omega
  rw [hremEq] at hmMerge
  have hallocGe := strAllocBytes_ge s1Obj.cap
  have hleReg : p2.length ≤ strAllocBytes s1Obj.cap - (32 + p1.length) := by
    dsimp only [p1, p2] at *; omega
  have h1rem : 1 ≤ strAllocBytes s1Obj.cap - (32 + p1.length) - p2.length := by
    dsimp only [p1, p2] at *; omega
  have hfit1 : strAllocBytes s1Obj.cap - (32 + p1.length) - p2.length ≤ 2 ^ 64 := by
    have := strAllocBytes_le_2pow64 s1Obj.cap hc1.2.2.2.2.2.2.2.2.1; omega
  clear hm hmS1 hmElim
  refine append_copy2_wp Γ hr2_mem_copy_bytes hk1 hobj1 hk2 hobj2 hnd hs1Addr hc1 hs2Mem hs2Addr
    hc2 hleReg hmMerge fun m2 hm2 => ?_
  have hmReg1 : (region (s1Obj.addr + 32#64 + BitVec.ofNat 64 p1.length +
        BitVec.ofNat 64 p2.length) (strAllocBytes s1Obj.cap - (32 + p1.length) - p2.length) ⋆
      (bytes (s1Obj.addr + 32#64 + BitVec.ofNat 64 p1.length) p2 ⋆
        cell64 s1Obj.addr s1Obj.header ⋆
        cell64 (s1Obj.addr + 8#64) (BitVec.ofNat 64 (p1.length + 1)) ⋆
        cell64 (s1Obj.addr + 16#64) (BitVec.ofNat 64 s1Obj.cap) ⋆
        cell64 (s1Obj.addr + 24#64) (BitVec.ofNat 64 s1Obj.strLen) ⋆
        bytes (s1Obj.addr + 32#64) p1 ⋆
        lcnfHeap (objs.eraseIdx k1) ⋆ rtC0Inv rt st ⋆ R)) m2 := by
    dsimp only [p1, p2]
    exact sep_cast hm2 (by ac_rfl)
  obtain ⟨bs1, hbs1Len, hmPop⟩ := region_pop_bytes h1rem hfit1 hmReg1
  rcases bs1 with _ | ⟨bNul, _ | _⟩ <;> simp at hbs1Len
  have hptrNew : s1Obj.addr + 32#64 + BitVec.ofNat 64 newSz =
      s1Obj.addr + 32#64 + BitVec.ofNat 64 p1.length + BitVec.ofNat 64 p2.length := by
    bv_omega
  have hmNul : (bytes (s1Obj.addr + 32#64 + BitVec.ofNat 64 newSz) [bNul] ⋆
      (region (s1Obj.addr + 32#64 + BitVec.ofNat 64 newSz + 1#64)
          (strAllocBytes s1Obj.cap - (32 + p1.length) - p2.length - 1) ⋆
        bytes (s1Obj.addr + 32#64 + BitVec.ofNat 64 p1.length) p2 ⋆
        cell64 s1Obj.addr s1Obj.header ⋆
        cell64 (s1Obj.addr + 8#64) (BitVec.ofNat 64 (p1.length + 1)) ⋆
        cell64 (s1Obj.addr + 16#64) (BitVec.ofNat 64 s1Obj.cap) ⋆
        cell64 (s1Obj.addr + 24#64) (BitVec.ofNat 64 s1Obj.strLen) ⋆
        bytes (s1Obj.addr + 32#64) p1 ⋆
        lcnfHeap (objs.eraseIdx k1) ⋆ rtC0Inv rt st ⋆ R)) m2 := by
    rw [hptrNew]; exact sep_cast hmPop (by ac_rfl)
  rw [hs1Addr] at hmNul
  clear hmMerge hm2 hmReg1 hmPop
  sym =>
    fsteps
    tactic =>
      rename_i m5 hm5
      let newPay := p1 ++ p2
      let newLen := (s1Obj.strLen + s2Obj.strLen) % 2 ^ 64
      let rObj := mkStrObj s1 1#32 s1Obj.cap newPay newLen
      let objs' := objs.map fun o => if o.addr = s1 then rObj else o
      have hm5Heap : (rtC0Inv rt st ⋆ lcnfHeap objs' ⋆ R) m5 := by
        have h0eq : Int.toBytes 1 (0#8 : BitVec 8).toInt = [(0 : UInt8)] := by decide
        have hApp := bytes_append (s1 + 32#64) p1 p2
          (by unfold strMaxCap at hnewLt; omega)
        have haddLen : BitVec.ofNat 64 s1Obj.strLen + BitVec.ofNat 64 s2Obj.strLen =
            BitVec.ofNat 64 newLen := by
          have := hlen1Lt; have := hlen2Lt; dsimp only [newLen]; bv_omega
        have hremEnd : strAllocBytes s1Obj.cap - (32 + p1.length) - p2.length - 1 =
            strAllocBytes s1Obj.cap - (32 + newSz + 1) := by dsimp only [newSz]; omega
        rw [h0eq, bv_ofNat_add1_mod64 newSz hnew64, Nat.mod_eq_of_lt hnew164,
          haddLen, hhdrWord, hremEnd] at hm5
        have hparts : (cell64 s1 strHeaderWord ⋆
            cell64 (s1 + 8#64) (BitVec.ofNat 64 (newPay.length + 1)) ⋆
            cell64 (s1 + 16#64) (BitVec.ofNat 64 s1Obj.cap) ⋆
            cell64 (s1 + 24#64) (BitVec.ofNat 64 newLen) ⋆
            bytes (s1 + 32#64) newPay ⋆
            bytes (s1 + 32#64 + BitVec.ofNat 64 newPay.length) [(0 : UInt8)] ⋆
            region (s1 + 32#64 + BitVec.ofNat 64 newPay.length + 1#64)
              (strAllocBytes s1Obj.cap - (32 + newPay.length + 1)) ⋆
            (lcnfHeap (objs.eraseIdx k1) ⋆ rtC0Inv rt st ⋆ R)) m5 := by
          rw [hlenApp, hApp]
          exact sep_cast hm5 (by ac_rfl)
        have hrep : lcnfHeap objs' = lcnfObjMem rObj ⋆ lcnfHeap (objs.eraseIdx k1) := by
          dsimp only [objs']; rw [← hs1Addr]; exact lcnfObjMem_mkStr_replace hk1 hobj1 hnd
        rw [hrep]
        exact append_sep_rot312 _ _ _ _ (append_str_mem_fold
          (by rw [hlenApp]; exact hcapOk) hc1.2.2.2.2.2.2.2.2.1 hparts)
      exact hpostK s1 st objs' m5 (hs1Addr ▸ hc1.1) (hs1Addr ▸ hc1.2.1)
        (RtC0State.PreservesMeta.refl st) (Nat.le_refl _) (fun _ => ⟨rfl, rfl, rfl⟩) hm5Heap

private theorem append_slow_wp (Γ : Env)
    (hr2_mem_copy_bytes : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec)
    (hr2_dec_obj : Γ.Has "r2_dec_obj" r2DecObjSpec)
    {rt s1 s2 : BitVec 64} {st : RtC0State}
    {s1Obj s2Obj : LcnfObj} {objs : List LcnfObj} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost}
    (hs1Mem : s1Obj ∈ objs) (hs1Addr : s1Obj.addr = s1) (hc1 : StrCanon s1Obj)
    (hs2Mem : s2Obj ∈ objs) (hs2Addr : s2Obj.addr = s2) (hc2 : StrCanon s2Obj)
    (hwfObjs : ∀ o ∈ objs, o.Wf)
    (hnotOv : ¬ strMaxCap ≤ (strPayload s1Obj).length + (strPayload s2Obj).length)
    (hrc1Ok : s1Obj.rc = 1#32 → objs.length ≤ st.workCap ∧ lcnfHeapClosed objs ∧ RcSound s1 objs)
    (hk : ∀ r st' objs' m',
      r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
      (∃ objs1, DecObjRel s1 objs objs1 ∧
        objs' = mkStrObj r 1#32
          (strGrowCap s1Obj.rc s1Obj.cap ((strPayload s1Obj ++ strPayload s2Obj).length + 1))
          (strPayload s1Obj ++ strPayload s2Obj) ((s1Obj.strLen + s2Obj.strLen) % 2 ^ 64) ::
          objs1) →
      (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ R) m' → Q (r, ()) m') :
    let newCap :=
      strGrowCap s1Obj.rc s1Obj.cap ((strPayload s1Obj ++ strPayload s2Obj).length + 1)
    let p1 := strPayload s1Obj
    let p2 := strPayload s2Obj
    let newSz := p1.length + p2.length
    ∀ dst st1 m1,
      dst ≠ 0#64 → dst.toNat % 8 = 0 → st1.PreservesMeta st → st1.rem ≤ st.rem →
      (rtC0Inv rt st1 ⋆ cell64 dst strHeaderWord ⋆
        cell64 (dst + 8#64) (BitVec.ofNat 64 newSz + 1#64) ⋆
        cell64 (dst + 16#64) (BitVec.ofNat 64 newCap) ⋆
        cell64 (dst + 24#64) (BitVec.ofNat 64 s1Obj.strLen + BitVec.ofNat 64 s2Obj.strLen) ⋆
        region (dst + 32#64) newSz ⋆
        bytes (dst + 32#64 + BitVec.ofNat 64 newSz) [(0 : UInt8)] ⋆
        region (dst + 32#64 + BitVec.ofNat 64 newSz + 1#64)
          (strAllocBytes newCap - (32 + newSz + 1)) ⋆
        lcnfHeap objs ⋆ R) m1 →
      wp Γ Q X
        (Expr.let_ ⟨OpCode.add i64, (Arg.var dst, Arg.imm 32, ())⟩ fun p_1 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var s1, Arg.imm 32, ())⟩ fun p_2 =>
            Expr.call "r2_mem_copy_bytes" (as := [i64, i64, i64]) (bs := [])
              (Arg.var p_1.fst, Arg.var p_2.fst, Arg.var (BitVec.ofNat 64 p1.length), ())
              fun _ =>
                Expr.let_ ⟨OpCode.add i64, (Arg.var dst, Arg.imm 32, ())⟩ fun p_3 =>
                  Expr.let_ ⟨OpCode.add i64,
                      (Arg.var p_3.fst, Arg.var (BitVec.ofNat 64 p1.length), ())⟩ fun p_4 =>
                    Expr.let_ ⟨OpCode.add i64, (Arg.var s2, Arg.imm 32, ())⟩ fun p_5 =>
                      Expr.call "r2_mem_copy_bytes" (as := [i64, i64, i64]) (bs := [])
                        (Arg.var p_4.fst, Arg.var p_5.fst, Arg.var (BitVec.ofNat 64 p2.length), ())
                        fun _ =>
                          Expr.call "r2_dec_obj" (as := [i64, i64]) (bs := [])
                            (Arg.var rt, Arg.var s1, ()) fun _ =>
                              Expr.ret (Arg.var dst, ())) m1 := by
  intro newCap p1 p2 newSz dst st1 m1 hdst0 hdst8 hpr1 hrem1 hm1
  have hnewLen : (p1 ++ p2).length = newSz := by simp [p1, p2, newSz]
  have hnewLt : newSz < strMaxCap := by
    dsimp only [newSz, p1, p2] at *; unfold strMaxCap at hnotOv ⊢; omega
  have hcapBnd := strGrowCap_props s1Obj.rc s1Obj.cap (newSz + 1)
    (by unfold strMaxCap at hnewLt ⊢; omega)
  have hnewCapEq : strGrowCap s1Obj.rc s1Obj.cap ((p1 ++ p2).length + 1) = newCap := rfl
  have hregSp : region (dst + 32#64) newSz =
      region (dst + 32#64) p1.length ⋆ region (dst + 32#64 + BitVec.ofNat 64 p1.length) p2.length :=
    region_split (by unfold strMaxCap at hnewLt; omega)
  have hm1Sp : (region (dst + 32#64) p1.length ⋆ lcnfHeap objs ⋆
      (region (dst + 32#64 + BitVec.ofNat 64 p1.length) p2.length ⋆
        rtC0Inv rt st1 ⋆ cell64 dst strHeaderWord ⋆
        cell64 (dst + 8#64) (BitVec.ofNat 64 newSz + 1#64) ⋆
        cell64 (dst + 16#64) (BitVec.ofNat 64 newCap) ⋆
        cell64 (dst + 24#64) (BitVec.ofNat 64 s1Obj.strLen + BitVec.ofNat 64 s2Obj.strLen) ⋆
        bytes (dst + 32#64 + BitVec.ofNat 64 newSz) [(0 : UInt8)] ⋆
        region (dst + 32#64 + BitVec.ofNat 64 newSz + 1#64)
          (strAllocBytes newCap - (32 + newSz + 1)) ⋆ R)) m1 := by
    rw [hregSp] at hm1
    exact sep_cast hm1 (by ac_rfl)
  sym =>
    fsteps
    ftactic =>
      dsimp only [p1] at hm1Sp ⊢
      refine str_copy_from_heap Γ hr2_mem_copy_bytes hs1Mem hs1Addr hc1 hm1Sp fun m2 hm2 => ?_
      have hm2Sp : (region (dst + 32#64 + BitVec.ofNat 64 (strPayload s1Obj).length) p2.length ⋆
          lcnfHeap objs ⋆
          (bytes (dst + 32#64) (strPayload s1Obj) ⋆ rtC0Inv rt st1 ⋆ cell64 dst strHeaderWord ⋆
            cell64 (dst + 8#64) (BitVec.ofNat 64 newSz + 1#64) ⋆
            cell64 (dst + 16#64) (BitVec.ofNat 64 newCap) ⋆
            cell64 (dst + 24#64) (BitVec.ofNat 64 s1Obj.strLen + BitVec.ofNat 64 s2Obj.strLen) ⋆
            bytes (dst + 32#64 + BitVec.ofNat 64 newSz) [(0 : UInt8)] ⋆
            region (dst + 32#64 + BitVec.ofNat 64 newSz + 1#64)
              (strAllocBytes newCap - (32 + newSz + 1)) ⋆ R)) m2 :=
        sep_cast hm2 (by ac_rfl)
      sym =>
        fsteps
        ftactic =>
          dsimp only [p2] at hm2Sp ⊢
          refine str_copy_from_heap Γ hr2_mem_copy_bytes hs2Mem hs2Addr hc2 hm2Sp fun m3 hm3 => ?_
          let newPay := p1 ++ p2
          let newLen := (s1Obj.strLen + s2Obj.strLen) % 2 ^ 64
          let rObj := mkStrObj dst 1#32 newCap newPay newLen
          have hmR : (rtC0Inv rt st1 ⋆ lcnfHeap objs ⋆ lcnfObjMem rObj ⋆ R) m3 := by
            have hApp := bytes_append (dst + 32#64) p1 p2
              (by unfold strMaxCap at hnewLt; omega)
            have hnew64 : newSz < 2 ^ 64 := by unfold strMaxCap at hnewLt; omega
            have hlen1 := str_len_lt_64 s1Obj hc1
            have hlen2 := str_len_lt_64 s2Obj hc2
            have haddLen : BitVec.ofNat 64 s1Obj.strLen + BitVec.ofNat 64 s2Obj.strLen =
                BitVec.ofNat 64 newLen := by
              have := hlen1; have := hlen2; dsimp only [newLen]; bv_omega
            have hnewLt' : newSz + 1 < 2 ^ 64 := by
              dsimp only [newSz, p1, p2] at hnewLt ⊢; unfold strMaxCap at hnewLt; omega
            rw [bv_ofNat_add1_mod64 newSz hnew64, Nat.mod_eq_of_lt hnewLt', haddLen] at hm3
            have hparts : (cell64 dst strHeaderWord ⋆
                cell64 (dst + 8#64) (BitVec.ofNat 64 (newPay.length + 1)) ⋆
                cell64 (dst + 16#64) (BitVec.ofNat 64 newCap) ⋆
                cell64 (dst + 24#64) (BitVec.ofNat 64 newLen) ⋆
                bytes (dst + 32#64) newPay ⋆
                bytes (dst + 32#64 + BitVec.ofNat 64 newPay.length) [(0 : UInt8)] ⋆
                region (dst + 32#64 + BitVec.ofNat 64 newPay.length + 1#64)
                  (strAllocBytes newCap - (32 + newPay.length + 1)) ⋆
                (rtC0Inv rt st1 ⋆ lcnfHeap objs ⋆ R)) m3 := by
              rw [hnewLen, hApp]
              exact sep_cast hm3 (by ac_rfl)
            exact append_sep_rot231 _ _ _ _ (append_str_mem_fold (cap := newCap)
              (by rw [hnewLen, ← hnewCapEq, hnewLen]; exact hcapBnd.1)
              (by rw [← hnewCapEq, hnewLen]; exact hcapBnd.2) hparts)
          refine LeanQbe.T.wp_call_of_spec _ _ (hr2_dec_obj _ _ _ _ ?_)
          dsimp only [r2DecObjSpec, vals, Tup.map, Arg.val]
          have hnotNull : ¬ (s1 = 0#64 ∨ (s1 &&& 1#64) ≠ 0#64) := by
            simp [hs1Addr ▸ hc1.1, hs1Addr ▸ bv64_and1_zero_of_mod8 hc1.2.1]
          rw [ite_eq_right hnotNull]
          refine ⟨st1, objs, lcnfObjMem rObj ⋆ R, ⟨s1Obj, hs1Mem, hs1Addr, fun hrc1 => ?_⟩,
            hwfObjs, append_sep_dec_pre _ _ _ _ hmR, fun st2 objs1 m4 hpr2 hrem2 hdec hm4 => ?_⟩
          · rw [workCap_eq_of_preservesMeta hpr1]; exact hrc1Ok hrc1
          · sym =>
              fsteps
              tactic =>
                refine hk dst st2 (rObj :: objs1) m4 hdst0 hdst8 (hpr1.trans hpr2) (by omega)
                  ⟨objs1, hdec, rfl⟩ ?_
                simp only [lcnfHeap]
                exact append_sep_dec_post _ _ _ _ hm4

/-- `Γ`-parametric WP soundness proof for `lcnf_string_append` against `lcnfStringAppendSpec`. -/
public theorem lcnf_string_append_wp (Γ : Env)
    (hr2b_str_alloc_cap : Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec)
    (hr2_mem_copy_bytes : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec)
    (hr2_dec_obj : Γ.Has "r2_dec_obj" r2DecObjSpec) :
    ∀ xs m Q X,
      lcnfStringAppendSpec xs m Q X → Func.wp Γ lcnf_string_append_body xs m Q X := by
  intro ⟨rt, s1, s2, ⟨⟩⟩
  revert s1 s2; dsimp only [Val]
  intro s1 s2 m Q X
    ⟨st, s1Obj, s2Obj, objs, R, hs1Mem, hs1Addr, hc1, hs2Mem, hs2Addr, hc2, hwfObjs, hm, hPost⟩
  dsimp only [Func.wp, lcnf_string_append_body]
  change LeanQbe.T.wp _ _ _ _ _
  let p1 := strPayload s1Obj
  let p2 := strPayload s2Obj
  have hp1Lt := str_payload_lt_max s1Obj hc1
  have hp2Lt := str_payload_lt_max s2Obj hc2
  have hp1_64 : p1.length < 2 ^ 64 := by
    dsimp only [p1]; unfold strMaxCap at hp1Lt; exact Nat.lt_trans hp1Lt (by decide)
  have hp2_64 : p2.length < 2 ^ 64 := by
    dsimp only [p2]; unfold strMaxCap at hp2Lt; exact Nat.lt_trans hp2Lt (by decide)
  have hcap1Lt := str_cap_lt_64 s1Obj hc1
  have hnd : (objs.map LcnfObj.addr).Nodup :=
    lcnfHeap_nodup_addrs (sep_cast hm (by ac_rfl) : (lcnfHeap objs ⋆ (rtC0Inv rt st ⋆ R)) m)
  obtain ⟨k2, hk2, hobj2⟩ := List.getElem_of_mem hs2Mem
  have hmS2 : (lcnfObjMem s2Obj ⋆ (lcnfHeap (objs.eraseIdx k2) ⋆ rtC0Inv rt st ⋆ R)) m := by
    have hf := lcnfHeap_focus objs hk2
    rw [hobj2, ← lcnfHeap_eraseIdx objs] at hf
    rw [hf] at hm
    exact sep_cast hm (by ac_rfl)
  have h1bv : (1 : BitVec 64) = 1#64 := rfl
  have h8bv : (8 : BitVec 64) = 8#64 := rfl
  have h16bv : (16 : BitVec 64) = 16#64 := rfl
  have h24bv : (24 : BitVec 64) = 24#64 := rfl
  have h32bv : (32 : BitVec 64) = 32#64 := rfl
  have hmaxBv : (268435415 : BitVec 64) = 268435415#64 := rfl
  have hmaskBv : (4294967295 : BitVec 64) = 4294967295#64 := rfl
  have hsz2Sub1 : BitVec.ofNat 64 ((strPayload s2Obj).length + 1) - 1#64 =
      BitVec.ofNat 64 (strPayload s2Obj).length := by
    rw [← h1bv]; exact str_sz_sub1_eq s2Obj hc2
  have hsz1Sub1 : BitVec.ofNat 64 ((strPayload s1Obj).length + 1) - 1#64 =
      BitVec.ofNat 64 (strPayload s1Obj).length := by
    rw [← h1bv]; exact str_sz_sub1_eq s1Obj hc1
  have hloadSz2 := str_load_sz hc2 hmS2
  rw [hs2Addr] at hloadSz2
  refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _
      (BitVec.ofNat 64 ((strPayload s2Obj).length + 1)) ?_ ?_
  · simpa only [Arg.val_var, Arg.val_imm, lift2, h8bv] using hloadSz2
  · l4b_lets
    try simp only [h1bv, hsz2Sub1]
    dsimp only at hPost
    rw [wp_jnz]; dsimp only [Arg.val_var]
    by_cases hp2Zero : p2.length = 0
    · rw [ite_eq_left hp2Zero] at hPost
      have hzero : BitVec.ofNat 64 (strPayload s2Obj).length = 0#64 := by
        dsimp only [p2] at hp2Zero; rw [hp2Zero]
      refine ⟨fun _ => ?_, fun hF => False.elim (by
        simp only [decide_eq_false_iff_not] at hF
        exact hF hzero)⟩
      rw [wp_ret]
      dsimp only [vals, Arg.val_var]
      exact hPost
    · rw [ite_eq_right hp2Zero] at hPost
      have hnz : BitVec.ofNat 64 (strPayload s2Obj).length ≠ 0#64 := by
        dsimp only [p2] at hp2Zero hp2Lt
        unfold strMaxCap at hp2Lt; bv_omega
      obtain ⟨k1, hk1, hobj1⟩ := List.getElem_of_mem hs1Mem
      have hmS1 : (lcnfObjMem s1Obj ⋆ (lcnfHeap (objs.eraseIdx k1) ⋆ rtC0Inv rt st ⋆ R)) m := by
        have hf := lcnfHeap_focus objs hk1
        rw [hobj1, ← lcnfHeap_eraseIdx objs] at hf
        rw [hf] at hm
        exact sep_cast hm (by ac_rfl)
      have hloadSz1 := str_load_sz hc1 hmS1
      have hloadCap1 := str_load_cap hc1 hmS1
      have hloadLen1 := str_load_len hc1 hmS1
      have hloadHdr1 := str_load_hdr hc1 hmS1
      have hloadLen2 := str_load_len hc2 hmS2
      rw [hs1Addr] at hloadSz1 hloadCap1 hloadLen1 hloadHdr1
      rw [hs2Addr] at hloadLen2
      refine ⟨fun hT => False.elim (by
        simp only [decide_eq_true_eq] at hT
        exact hnz hT), fun _ => ?_⟩
      refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _
          (BitVec.ofNat 64 ((strPayload s1Obj).length + 1)) ?_ ?_
      · simpa only [Arg.val_var, Arg.val_imm, lift2, h8bv] using hloadSz1
      · l4b_lets
        try simp only [hsz1Sub1]
        refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ (BitVec.ofNat 64 s1Obj.cap) ?_ ?_
        · simpa only [Arg.val_var, Arg.val_imm, lift2, h16bv] using hloadCap1
        · l4b_lets
          refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ (BitVec.ofNat 64 s1Obj.strLen) ?_ ?_
          · simpa only [Arg.val_var, Arg.val_imm, lift2, h24bv] using hloadLen1
          · l4b_lets
            refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ (BitVec.ofNat 64 s2Obj.strLen) ?_ ?_
            · simpa only [Arg.val_var, Arg.val_imm, lift2, h24bv] using hloadLen2
            · l4b_lets
              have hp2LeMax : p2.length ≤ 268435415 := by
                dsimp only [p2] at hp2Lt ⊢; exact Nat.le_of_lt hp2Lt
              rw [wp_jnz]; dsimp only [Arg.val_var]
              refine ⟨fun hge2 => False.elim (by
                dsimp only [p2] at hp2Lt hp2_64
                simp only [BitVec.ule, decide_eq_true_eq] at hge2
                rw [show (268435415 : BitVec 64).toNat = 268435415 from rfl,
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp2_64] at hge2
                exact Nat.not_le_of_lt hp2Lt hge2), fun _ => ?_⟩
              l4b_lets
              by_cases hov : strMaxCap ≤ p1.length + p2.length
              · rw [ite_eq_left hov] at hPost
                have hge : 268435415 - p2.length ≤ p1.length := by
                  dsimp only [p1, p2] at hov ⊢; unfold strMaxCap at hov; omega
                have hcond :
                    ((268435415 - BitVec.ofNat 64 (strPayload s2Obj).length).ule
                      (BitVec.ofNat 64 (strPayload s1Obj).length)) = true := by
                  rw [show (268435415 : BitVec 64) = BitVec.ofNat 64 268435415 from rfl]
                  exact bv64_sub_ule_true (by decide) hp2LeMax hp1_64 hge
                rw [wp_jnz]; dsimp only [Arg.val_var]
                rw [show (268435415 : BitVec 64) = 268435415#64 from rfl]
                have hcond' : ((268435415#64 - BitVec.ofNat 64 (strPayload s2Obj).length).ule
                    (BitVec.ofNat 64 (strPayload s1Obj).length)) = true := hcond
                rw [hcond']
                refine ⟨fun _ => ?_, fun hF => False.elim (Bool.false_ne_true hF.symm)⟩
                rw [wp_exit]
                dsimp only [vals, Arg.val_var, Arg.val_imm]
                exact hPost
              · rw [ite_eq_right hov] at hPost
                have hnotGe : ¬ 268435415 - p2.length ≤ p1.length := by
                  dsimp only [p1, p2] at hov ⊢; unfold strMaxCap at hov; omega
                let newSz := p1.length + p2.length
                have hnewLt : newSz < strMaxCap := by
                  dsimp only [newSz, p1, p2] at hov ⊢; unfold strMaxCap at hov ⊢; omega
                have hnew64 : newSz < 2 ^ 64 := by
                  unfold strMaxCap at hnewLt; exact Nat.lt_trans hnewLt (by decide)
                have hnew1LeMax : newSz + 1 ≤ strMaxCap := Nat.succ_le_of_lt hnewLt
                have hnew164 : newSz + 1 < 2 ^ 64 :=
                  Nat.lt_of_le_of_lt hnew1LeMax (by unfold strMaxCap; decide)
                have hnewSzEq : BitVec.ofNat 64 (strPayload s1Obj).length +
                    BitVec.ofNat 64 (strPayload s2Obj).length = BitVec.ofNat 64 newSz :=
                  (BitVec.ofNat_add (strPayload s1Obj).length (strPayload s2Obj).length).symm
                have hnewTo : (BitVec.ofNat 64 newSz).toNat = newSz := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnew64]
                have hnew1To : (BitVec.ofNat 64 newSz + 1#64).toNat = newSz + 1 := by
                  rw [bv_ofNat_add1_mod64 newSz hnew64, BitVec.toNat_ofNat, Nat.mod_mod,
                    Nat.mod_eq_of_lt hnew164]
                have hcapTo : (BitVec.ofNat 64 s1Obj.cap).toNat = s1Obj.cap := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap1Lt]
                have hcond :
                    ((268435415 - BitVec.ofNat 64 (strPayload s2Obj).length).ule
                      (BitVec.ofNat 64 (strPayload s1Obj).length)) = false := by
                  rw [show (268435415 : BitVec 64) = BitVec.ofNat 64 268435415 from rfl]
                  exact bv64_sub_ule_false (by decide) hp2LeMax hp1_64 hnotGe
                rw [wp_jnz]; dsimp only [Arg.val_var]
                have hcond' : ((268435415#64 - BitVec.ofNat 64 (strPayload s2Obj).length).ule
                    (BitVec.ofNat 64 (strPayload s1Obj).length)) = false := hcond
                rw [show (268435415 : BitVec 64) = 268435415#64 from rfl, hcond']
                refine ⟨fun hT => False.elim (Bool.false_ne_true hT), fun _ => ?_⟩
                l4b_lets
                refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ s1Obj.header ?_ ?_
                · simpa only [Arg.val_var, lift2] using hloadHdr1
                · l4b_lets
                  have hwf1 := hc1.wf
                  have hrc1Eq := header_and_mask_eq_rc s1Obj hwf1
                  by_cases hinp : s1Obj.rc = 1#32 ∧ newSz + 1 ≤ s1Obj.cap
                  · have hlenApp : (p1 ++ p2).length = newSz := by simp [newSz]
                    have hinp' : s1Obj.rc = 1#32 ∧ (p1 ++ p2).length + 1 ≤ s1Obj.cap := by
                      rw [hlenApp]; exact hinp
                    rw [ite_eq_left hinp'] at hPost
                    rcases hPost with ⟨_, hpostK⟩
                    have hrc1 : s1Obj.rc = 1#32 := hinp.1
                    have hcapOk : newSz + 1 ≤ s1Obj.cap := hinp.2
                    have hmask1 : (s1Obj.header &&& 4294967295#64) = 1#64 := by
                      rw [hrc1Eq, hrc1]; rfl
                    refine LeanQbe.T.wp_unroll_group fun J hJ => ?_
                    l4b_lets
                    try simp only [hnewSzEq]
                    rw [wp_jnz]; dsimp only [Arg.val_var]
                    refine ⟨fun _ => ?_, fun hF => False.elim (by
                      simp only [decide_eq_false_iff_not] at hF
                      exact hF hmask1)⟩
                    l4b_lets
                    try simp only [h1bv, hnewSzEq]
                    rw [wp_jnz]; dsimp only [Arg.val_var]
                    have hleT : ((BitVec.ofNat 64 newSz + 1#64).ule (BitVec.ofNat 64 s1Obj.cap)) =
                        true := by
                      rw [BitVec.ule, hnew1To, hcapTo, decide_eq_true_eq]; exact hcapOk
                    refine ⟨fun _ => ?_, fun hF => False.elim (by
                      rw [hleT] at hF; exact Bool.false_ne_true hF.symm)⟩
                    l4b_lets
                    try simp only [h32bv]
                    refine append_inplace_wp Γ hr2_mem_copy_bytes hk1 hobj1 hk2 hobj2 hnd hs1Addr
                      hc1 hs2Mem hs2Addr hc2 hrc1 hnewLt hcapOk hm ?_
                    intro r st' objs' m' hr0 hr8 hpr hrem htr hm'
                    exact hpostK r st' objs' m' hr0 hr8 hpr hrem (fun _ => htr True.intro)
                      (fun hnot => absurd hinp' hnot) hm'
                  · have hlenApp : (p1 ++ p2).length = newSz := by simp [newSz]
                    have hnotIn' : ¬ (s1Obj.rc = 1#32 ∧ (p1 ++ p2).length + 1 ≤ s1Obj.cap) := by
                      rw [hlenApp]; exact hinp
                    rw [ite_eq_right hnotIn'] at hPost
                    rcases hPost with ⟨hneg, hpostK⟩
                    obtain ⟨hav, hrc1Ok⟩ := hneg hnotIn'
                    let newCap := strGrowCap s1Obj.rc s1Obj.cap (newSz + 1)
                    have hcapBnd := strGrowCap_props s1Obj.rc s1Obj.cap (newSz + 1)
                      (by unfold strMaxCap at hnewLt ⊢; omega)
                    have hnewCapLt64 : newCap < 2 ^ 64 :=
                      Nat.lt_of_le_of_lt hcapBnd.2 (by unfold strMaxCap; decide)
                    have hnewCapTo : (BitVec.ofNat 64 newCap).toNat = newCap := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnewCapLt64]
                    refine LeanQbe.T.wp_join_group
                      (P := fun (_ : Tup Val []) m1 => m1 = m) ?_ ?_
                    · intro _ _ m1 hm1
                      subst m1
                      change LeanQbe.T.wp _ _ _ _ _
                      l4b_lets
                      refine LeanQbe.T.wp_join_group
                        (P := fun (xs : Tup Val [i64]) m2 => match xs with
                          | (nc, PUnit.unit) => m2 = m ∧ nc = BitVec.ofNat 64 newCap) ?_ ?_
                      · intro _ ⟨nc, ⟨⟩⟩ m2 ⟨hm2, hnc⟩
                        subst m2
                        subst hnc
                        change LeanQbe.T.wp _ _ _ _ _
                        l4b_lets
                        try rw [hnewSzEq]
                        refine LeanQbe.T.wp_call_of_spec _ _ (hr2b_str_alloc_cap _ _ _ _ ?_)
                        dsimp only [r2bStrAllocCapSpec, vals, Tup.map, Arg.val]
                        have hvalid : newSz < strMaxCap ∧ newSz < newCap ∧ newCap ≤ strMaxCap :=
                          ⟨hnewLt, hcapBnd.1, hcapBnd.2⟩
                        rw [hnewTo, hnewCapTo, ite_eq_left hvalid]
                        refine ⟨st, lcnfHeap objs ⋆ R,
                          (by dsimp only [newCap]; rw [← hlenApp]; exact hav),
                          append_sep_alloc_pre _ _ _ hm,
                          fun dst st1 m1 hdst0 hdst8 hpr1 hrem1 _ hm1 => ?_⟩
                        have hnewCapEq : newCap =
                            strGrowCap s1Obj.rc s1Obj.cap
                              ((strPayload s1Obj ++ strPayload s2Obj).length + 1) := by
                          dsimp only [newCap]; rw [hlenApp]
                        rw [hnewCapEq] at hm1
                        dsimp only [newSz, p1, p2] at hm1
                        exact append_slow_wp Γ hr2_mem_copy_bytes hr2_dec_obj hs1Mem hs1Addr hc1
                          hs2Mem hs2Addr hc2 hwfObjs hov hrc1Ok
                          (fun r st' objs' m' hr0 hr8 hpr hrem hneg =>
                            hpostK r st' objs' m' hr0 hr8 hpr hrem (fun h => absurd h hnotIn')
                              (fun _ => hneg))
                          dst st1 m1 hdst0 hdst8 hpr1 hrem1 (sep_cast hm1 (by ac_rfl))
                      · intro Jcap hJcap
                        clear hm hnd hwfObjs hloadSz1 hloadCap1 hloadLen1 hloadHdr1 hloadSz2
                          hloadLen2 hpostK hav hrc1Ok
                        by_cases hrc1 : s1Obj.rc = 1#32
                        · have hmask1 : (s1Obj.header &&& 4294967295#64) = 1#64 := by
                            rw [hrc1Eq, hrc1]; rfl
                          have hltDouble : s1Obj.cap * 2 < 2 ^ 64 := by
                            have := hc1.2.2.2.2.2.2.2.2.1; unfold strMaxCap at *; omega
                          have hcapMax : s1Obj.cap ≤ 268435415 := hc1.2.2.2.2.2.2.2.2.1
                          dsimp only [Arg.val_var, Arg.val_imm, lift2]
                          rw [hnewSzEq]
                          sym =>
                            fsteps <;>
                              (tactic =>
                                first
                                | (exfalso; rename_i hne; exact hne hmask1)
                                | (exfalso; rename_i hgt; rw [hnew1To] at hgt
                                   exact absurd hnew1LeMax (Nat.not_le_of_lt hgt))
                                | (try dsimp only [lift2]
                                   try simp only [hnewSzEq] at *
                                   refine ⟨by first | exact trivial | exact rfl, ?_⟩
                                   dsimp only [newCap]
                                   first
                                   | (have hd : newSz + 1 < s1Obj.cap * 2 := by bv_omega
                                      have hgtCap : 268435415 < s1Obj.cap * 2 := by bv_omega
                                      rw [hrc1, strGrowCap_case_dbl_cap hd hgtCap]; rfl)
                                   | (have hd : newSz + 1 < s1Obj.cap * 2 := by bv_omega
                                      have hnc : ¬ 268435415 < s1Obj.cap * 2 := by bv_omega
                                      rw [hrc1, strGrowCap_case_dbl hd (Nat.not_lt.mp hnc)]
                                      rw [show (2 : BitVec 64) = 2#64 from rfl]; bv_omega)
                                   | (have hnd : ¬ newSz + 1 < s1Obj.cap * 2 := by bv_omega
                                      rw [hrc1, strGrowCap_case_new (Nat.not_lt.mp hnd) hnew1LeMax]
                                      bv_omega)))
                        · have hmaskNe : (s1Obj.header &&& 4294967295#64) ≠ 1#64 :=
                            fun h1 => hrc1 (obj_rc_of_mask_eq1 hwf1 h1)
                          dsimp only [Arg.val_var, Arg.val_imm, lift2]
                          rw [hnewSzEq]
                          sym =>
                            fsteps
                            tactic =>
                              refine ⟨by first | exact trivial | exact rfl, ?_⟩
                              dsimp only [newCap, strGrowCap]
                              rw [ite_eq_right hrc1]
                              bv_omega
                    · intro J hJ
                      clear hm hnd hwfObjs hloadSz1 hloadCap1 hloadLen1 hloadHdr1 hloadSz2
                        hloadLen2 hpostK hav hrc1Ok
                      by_cases hrc1 : s1Obj.rc = 1#32
                      · have hnotLe : ¬ newSz + 1 ≤ s1Obj.cap := fun hle => hinp ⟨hrc1, hle⟩
                        have hmask1 : (s1Obj.header &&& 4294967295#64) = 1#64 := by
                          rw [hrc1Eq, hrc1]; rfl
                        dsimp only [Arg.val_var, Arg.val_imm, lift2]
                        rw [hnewSzEq]
                        sym =>
                          fsteps
                          tactic => first | exact rfl | exact hJ () m rfl
                      · have hmaskNe : (s1Obj.header &&& 4294967295#64) ≠ 1#64 :=
                          fun h1 => hrc1 (obj_rc_of_mask_eq1 hwf1 h1)
                        sym =>
                          fsteps
                          tactic => first | exact rfl | exact hJ () m rfl

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
