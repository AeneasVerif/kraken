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
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_string_push` (`Runtime.Proofs.Strings.lcnf_string_push`)

Proves the `Γ`-parametric contract `lcnf_string_push_wp` against `lcnfStringPushSpec` over any
environment `Γ` supplying `r2b_utf8_len`, `r2b_utf8_write`, `r2b_str_alloc_cap`,
`r2_mem_copy_bytes`, and `r2_dec_obj`.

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

private theorem push_sep_expose (A B C : Mem 64 → Prop) {m : Mem 64}
    (hm : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m :=
  sep_cast hm (by sep_perm)

private theorem push_sep_rot_emp (A B C : Mem 64 → Prop) {m : Mem 64}
    (hm : (A ⋆ (B ⋆ C)) m) : (B ⋆ A ⋆ emp ⋆ C) m :=
  sep_cast hm (by sep_perm)

private theorem push_sep_merge_pre (A B C D E F G H I : Mem 64 → Prop) {m : Mem 64}
    (hm : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ (H ⋆ I)) m) :
    (F ⋆ G ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ H ⋆ I)) m :=
  sep_cast hm (by sep_perm)

private theorem push_sep_reg1 (B A C1 C2 C3 C4 B0 RT R : Mem 64 → Prop) {m : Mem 64}
    (hm : (B ⋆ A ⋆ (C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ B0 ⋆ RT ⋆ R)) m) :
    (A ⋆ (B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ B0 ⋆ RT ⋆ R)) m :=
  sep_cast hm (by sep_perm)

private theorem push_sep_nul (N A B C1 C2 C3 C4 B0 RT R : Mem 64 → Prop) {m : Mem 64}
    (hm : (N ⋆ A ⋆ (B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ B0 ⋆ RT ⋆ R)) m) :
    (N ⋆ (A ⋆ B ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ B0 ⋆ RT ⋆ R)) m :=
  sep_cast hm (by sep_perm)

private theorem push_str_mem_fold {addr : BitVec 64} {cap len : Nat} {pay : List UInt8}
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

private theorem push_inplace_wp (Γ : Env)
    (hr2b_utf8_write : Γ.Has "r2b_utf8_write" r2bUtf8WriteSpec)
    {rt c : BitVec 64} {st : RtC0State} {sObj : LcnfObj} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcanon : StrCanon sObj)
    (hrc1 : sObj.rc = 1#32)
    (hnewLt : (strPayload sObj).length + utf8LenNat (c &&& 0xffffffff#64).toNat < strMaxCap)
    (hcapOk : (strPayload sObj).length + utf8LenNat (c &&& 0xffffffff#64).toNat + 1 ≤ sObj.cap)
    (hm : (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ R) m)
    (hpostK : ∀ r st' m', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
      (True → r = sObj.addr ∧ st' = st) →
      let bs := strPayload sObj ++ utf8EncodeBytes (c &&& 0xffffffff#64).toNat
      let rObj := mkStrObj r 1#32 sObj.cap bs ((sObj.strLen + 1) % 2 ^ 64)
      StrCanon rObj →
      (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ emp ⋆ R) m' → Q (r, ()) m') :
    let bs0 := strPayload sObj
    let cp := (c &&& 0xffffffff#64).toNat
    let clen := utf8LenNat cp
    let newSz := bs0.length + clen
    wp Γ Q X
      (Expr.call "r2b_utf8_write" (as := [i64, i64]) (bs := [i64])
        (Arg.var (sObj.addr + 32 + BitVec.ofNat 64 bs0.length),
          Arg.var (c &&& 0xffffffff#64), ())
        fun _ =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var sObj.addr, Arg.imm 32, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.var (BitVec.ofNat 64 newSz), ())⟩
              fun p =>
              Expr.let_ ⟨OpCode.trunc 64 8, (Arg.imm 0, ())⟩ fun p_1 =>
                Expr.store (t := i8) (Arg.var p_1.fst) (Arg.var p.fst)
                  (Expr.let_ ⟨OpCode.add i64, (Arg.var sObj.addr, Arg.imm 8, ())⟩ fun p =>
                    Expr.let_ ⟨OpCode.add i64,
                        (Arg.var (BitVec.ofNat 64 newSz), Arg.imm 1, ())⟩ fun p_2 =>
                      Expr.store (t := i64) (Arg.var p_2.fst) (Arg.var p.fst)
                        (Expr.let_ ⟨OpCode.add i64, (Arg.var sObj.addr, Arg.imm 24, ())⟩ fun p =>
                          Expr.let_ ⟨OpCode.add i64,
                              (Arg.var (BitVec.ofNat 64 sObj.strLen), Arg.imm 1, ())⟩ fun p_3 =>
                            Expr.store (t := i64) (Arg.var p_3.fst) (Arg.var p.fst)
                              (Expr.ret (Arg.var sObj.addr, ()))))) m := by
  intro bs0 cp clen newSz
  let encBs := utf8EncodeBytes cp
  have hencLen : encBs.length = clen := utf8EncodeBytes_length cp
  have hlenLt := str_len_lt_64 sObj hcanon
  have hnew64 : newSz < 2 ^ 64 := by
    unfold strMaxCap at hnewLt; exact Nat.lt_trans hnewLt (by decide)
  have hnewLenBs : (bs0 ++ encBs).length = newSz := by simp [newSz, hencLen]
  have hhdrWord : sObj.header = strHeaderWord := by
    rcases hcanon with ⟨_, _, _, hcs, ho, htag, _, _, _, _, _, _⟩
    dsimp only [LcnfObj.header, strHeaderWord]
    rw [hrc1, hcs, ho, htag]; decide
  have hmS : (lcnfObjMem sObj ⋆ (rtC0Inv rt st ⋆ R)) m := push_sep_expose _ _ _ hm
  have hmElim := lcnfObjMem_string_elim hcanon hmS
  have hregFit : 1 + (strAllocBytes sObj.cap - (32 + bs0.length + 1)) ≤ 2 ^ 64 := by
    have := strAllocBytes_le_2pow64 sObj.cap hcanon.2.2.2.2.2.2.2.2.1; omega
  have hmMerge : (region (sObj.addr + 32#64 + BitVec.ofNat 64 bs0.length)
        (1 + (strAllocBytes sObj.cap - (32 + bs0.length + 1))) ⋆
      (cell64 sObj.addr sObj.header ⋆
        cell64 (sObj.addr + 8#64) (BitVec.ofNat 64 (bs0.length + 1)) ⋆
        cell64 (sObj.addr + 16#64) (BitVec.ofNat 64 sObj.cap) ⋆
        cell64 (sObj.addr + 24#64) (BitVec.ofNat 64 sObj.strLen) ⋆
        bytes (sObj.addr + 32#64) bs0 ⋆ rtC0Inv rt st ⋆ R)) m :=
    bytes1_merge_region hregFit (push_sep_merge_pre _ _ _ _ _ _ _ _ _ hmElim)
  have hremEq : 1 + (strAllocBytes sObj.cap - (32 + bs0.length + 1)) =
      strAllocBytes sObj.cap - (32 + bs0.length) := by
    have h1 := strAllocBytes_ge sObj.cap
    have h2 : bs0.length + 1 ≤ sObj.cap := by
      have hplen := strPayload_length hcanon
      have hac := hcanon.2.2.2.2.2.2.2.1
      dsimp only [bs0]; omega
    dsimp only [bs0] at h2 ⊢; omega
  rw [hremEq] at hmMerge
  have hallocGe := strAllocBytes_ge sObj.cap
  have hleReg : encBs.length ≤ strAllocBytes sObj.cap - (32 + bs0.length) := by
    rw [hencLen]
    dsimp only [bs0, clen, cp]
    omega
  have hfitReg : strAllocBytes sObj.cap - (32 + bs0.length) ≤ 2 ^ 64 := by
    have := strAllocBytes_le_2pow64 sObj.cap hcanon.2.2.2.2.2.2.2.2.1; omega
  have h1rem : 1 ≤ strAllocBytes sObj.cap - (32 + bs0.length) - clen := by
    dsimp only [bs0, clen, cp]
    omega
  have hfit1 : strAllocBytes sObj.cap - (32 + bs0.length) - clen ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.sub_le _ _) hfitReg
  refine LeanQbe.T.wp_call_of_spec _ _ (hr2b_utf8_write _ _ _ _ ?_)
  dsimp only [r2bUtf8WriteSpec, vals, Tup.map, Arg.val]
  refine ⟨strAllocBytes sObj.cap - (32 + bs0.length), _, hleReg, hfitReg,
    by rw [show (32 : BitVec 64) = 32#64 from rfl]; exact hmMerge,
    fun m1 hm1 => ?_⟩
  rw [hencLen, show (32 : BitVec 64) = 32#64 from rfl] at hm1
  have hmReg1 : (region (sObj.addr + 32#64 + BitVec.ofNat 64 bs0.length + BitVec.ofNat 64 clen)
        (strAllocBytes sObj.cap - (32 + bs0.length) - clen) ⋆
      (bytes (sObj.addr + 32#64 + BitVec.ofNat 64 bs0.length) encBs ⋆
        cell64 sObj.addr sObj.header ⋆
        cell64 (sObj.addr + 8#64) (BitVec.ofNat 64 (bs0.length + 1)) ⋆
        cell64 (sObj.addr + 16#64) (BitVec.ofNat 64 sObj.cap) ⋆
        cell64 (sObj.addr + 24#64) (BitVec.ofNat 64 sObj.strLen) ⋆
        bytes (sObj.addr + 32#64) bs0 ⋆ rtC0Inv rt st ⋆ R)) m1 := by
    dsimp only [encBs, clen, bs0, cp] at hm1 ⊢
    exact push_sep_reg1 _ _ _ _ _ _ _ _ _ hm1
  obtain ⟨bs1, hbs1Len, hmPop⟩ := region_pop_bytes h1rem hfit1 hmReg1
  rcases bs1 with _ | ⟨bNul, _ | _⟩ <;> simp at hbs1Len
  have hptrNew : sObj.addr + 32#64 + BitVec.ofNat 64 newSz =
      sObj.addr + 32#64 + BitVec.ofNat 64 bs0.length + BitVec.ofNat 64 clen :=
    (ptr_add_nat_r2b (sObj.addr + 32#64) bs0.length clen).symm
  have hmNul : (bytes (sObj.addr + 32#64 + BitVec.ofNat 64 newSz) [bNul] ⋆
      (region (sObj.addr + 32#64 + BitVec.ofNat 64 newSz + 1#64)
          (strAllocBytes sObj.cap - (32 + bs0.length) - clen - 1) ⋆
        bytes (sObj.addr + 32#64 + BitVec.ofNat 64 bs0.length) encBs ⋆
        cell64 sObj.addr sObj.header ⋆
        cell64 (sObj.addr + 8#64) (BitVec.ofNat 64 (bs0.length + 1)) ⋆
        cell64 (sObj.addr + 16#64) (BitVec.ofNat 64 sObj.cap) ⋆
        cell64 (sObj.addr + 24#64) (BitVec.ofNat 64 sObj.strLen) ⋆
        bytes (sObj.addr + 32#64) bs0 ⋆ rtC0Inv rt st ⋆ R)) m1 := by
    rw [hptrNew]; exact push_sep_nul _ _ _ _ _ _ _ _ _ _ hmPop
  clear hm hmS hmElim hmMerge hm1 hmReg1 hmPop
  sym =>
    fsteps
    tactic =>
      rename_i m4 hm4
      let newPay := bs0 ++ encBs
      let newLen := (sObj.strLen + 1) % 2 ^ 64
      let rObj := mkStrObj sObj.addr 1#32 sObj.cap newPay newLen
      have hcanR : StrCanon rObj :=
        mkStrObj_canon hcanon.1 hcanon.2.1 (by decide)
          (by rw [hnewLenBs]; exact hcapOk) hcanon.2.2.2.2.2.2.2.2.1 (Nat.mod_lt _ (by decide))
      have hnew164 : newSz + 1 < 2 ^ 64 := by
        dsimp only [newSz, bs0, clen, cp]; unfold strMaxCap at hnewLt; omega
      have hmR : (rtC0Inv rt st ⋆ lcnfObjMem rObj ⋆ emp ⋆ R) m4 := by
        have h0eq : Int.toBytes 1 (0#8 : BitVec 8).toInt = [(0 : UInt8)] := by decide
        have hApp := bytes_append (sObj.addr + 32#64) bs0 encBs (by
          rw [hencLen]; dsimp only [bs0, clen, cp] at hnewLt ⊢; unfold strMaxCap at hnewLt; omega)
        have hremEnd : strAllocBytes sObj.cap - (32 + bs0.length) - clen - 1 =
            strAllocBytes sObj.cap - (32 + newSz + 1) := by dsimp only [newSz]; omega
        rw [h0eq, bv_ofNat_add1_mod64 newSz hnew64, Nat.mod_eq_of_lt hnew164,
          bv_ofNat_add1_mod64 sObj.strLen hlenLt, hhdrWord, hremEnd] at hm4
        have hm4a : (cell64 sObj.addr strHeaderWord ⋆
            cell64 (sObj.addr + 8#64) (BitVec.ofNat 64 (newPay.length + 1)) ⋆
            cell64 (sObj.addr + 16#64) (BitVec.ofNat 64 sObj.cap) ⋆
            cell64 (sObj.addr + 24#64) (BitVec.ofNat 64 newLen) ⋆
            bytes (sObj.addr + 32#64) newPay ⋆
            bytes (sObj.addr + 32#64 + BitVec.ofNat 64 newPay.length) [(0 : UInt8)] ⋆
            region (sObj.addr + 32#64 + BitVec.ofNat 64 newPay.length + 1#64)
              (strAllocBytes sObj.cap - (32 + newPay.length + 1)) ⋆
            (rtC0Inv rt st ⋆ R)) m4 := by
          rw [hnewLenBs, hApp]
          fperm hm4
        have hmFold := push_str_mem_fold (by rw [hnewLenBs]; exact hcapOk)
          hcanon.2.2.2.2.2.2.2.2.1 hm4a
        exact push_sep_rot_emp _ _ _ hmFold
      exact hpostK sObj.addr st m4 hcanon.1 hcanon.2.1
        (RtC0State.PreservesMeta.refl st) (Nat.le_refl _) (fun _ => ⟨rfl, rfl⟩) hcanR hmR

private theorem push_slow_wp (Γ : Env)
    (hr2b_utf8_write : Γ.Has "r2b_utf8_write" r2bUtf8WriteSpec)
    (hr2b_str_alloc_cap : Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec)
    (hr2_mem_copy_bytes : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec)
    (hr2_dec_obj : Γ.Has "r2_dec_obj" r2DecObjSpec)
    {rt c : BitVec 64} {st : RtC0State} {sObj : LcnfObj} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcanon : StrCanon sObj)
    (hnewLt : (strPayload sObj).length + utf8LenNat (c &&& 0xffffffff#64).toNat < strMaxCap)
    (hinp : ¬ (sObj.rc = 1#32 ∧
      (strPayload sObj).length + utf8LenNat (c &&& 0xffffffff#64).toNat + 1 ≤ sObj.cap))
    (hav : st.hasFree (strAllocBytes (strGrowCap sObj.rc sObj.cap
        ((strPayload sObj).length + utf8LenNat (c &&& 0xffffffff#64).toNat + 1))) ∨
      strAllocBytes (strGrowCap sObj.rc sObj.cap
        ((strPayload sObj).length + utf8LenNat (c &&& 0xffffffff#64).toNat + 1)) ≤ st.rem)
    (hrc1Cap : sObj.rc = 1#32 → 1 ≤ st.workCap)
    (hm : (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ R) m)
    (hpostK : ∀ r st' m', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
      (sObj.rc = 1#32 ∧
        (strPayload sObj ++ utf8EncodeBytes (c &&& 0xffffffff#64).toNat).length + 1 ≤ sObj.cap →
        r = sObj.addr ∧ st' = st) →
      let bs := strPayload sObj ++ utf8EncodeBytes (c &&& 0xffffffff#64).toNat
      let rObj := mkStrObj r 1#32 (strGrowCap sObj.rc sObj.cap (bs.length + 1)) bs
        ((sObj.strLen + 1) % 2 ^ 64)
      let oldKeep :=
        if sObj.rc = 1#32 then emp else lcnfObjMem (sObj.withRc (decNonExclRc sObj.rc))
      StrCanon rObj →
      (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ oldKeep ⋆ R) m' → Q (r, ()) m') :
    let bs0 := strPayload sObj
    let cp := (c &&& 0xffffffff#64).toNat
    let clen := utf8LenNat cp
    let newSz := bs0.length + clen
    let newCap := strGrowCap sObj.rc sObj.cap (newSz + 1)
    wp Γ Q X
      (Expr.call "r2b_str_alloc_cap" (as := [i64, i64, i64, i64]) (bs := [i64])
        (Arg.var rt, Arg.var (BitVec.ofNat 64 newCap), Arg.var (BitVec.ofNat 64 newSz),
          Arg.var (BitVec.ofNat 64 sObj.strLen + 1#64), ())
        fun (dst, ()) =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var sObj.addr, Arg.imm 32, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var dst, Arg.imm 32, ())⟩ fun p_1 =>
              Expr.call "r2_mem_copy_bytes" (as := [i64, i64, i64]) (bs := [])
                (Arg.var p_1.fst, Arg.var p.fst, Arg.var (BitVec.ofNat 64 bs0.length), ())
                fun _ =>
                  Expr.let_ ⟨OpCode.add i64, (Arg.var dst, Arg.imm 32, ())⟩ fun p =>
                    Expr.let_ ⟨OpCode.add i64,
                        (Arg.var p.fst, Arg.var (BitVec.ofNat 64 bs0.length), ())⟩ fun p =>
                      Expr.call "r2b_utf8_write" (as := [i64, i64]) (bs := [i64])
                        (Arg.var p.fst, Arg.var (c &&& 0xffffffff#64), ())
                        fun _ =>
                          Expr.call "r2_dec_obj" (as := [i64, i64]) (bs := [])
                            (Arg.var rt, Arg.var sObj.addr, ()) fun _ =>
                              Expr.ret (Arg.var dst, ())) m := by
  intro bs0 cp clen newSz newCap
  let encBs := utf8EncodeBytes cp
  have hencLen : encBs.length = clen := utf8EncodeBytes_length cp
  have hszLt := str_payload_lt_max sObj hcanon
  have hlenLt := str_len_lt_64 sObj hcanon
  have hwf := hcanon.wf
  have hnewLenBs : (bs0 ++ encBs).length = newSz := by simp [newSz, hencLen]
  have hcapBnd := strGrowCap_props sObj.rc sObj.cap (newSz + 1)
    (by dsimp only [newSz, bs0, clen, cp]; unfold strMaxCap at hnewLt ⊢; omega)
  have hnew64 : newSz < 2 ^ 64 := by
    unfold strMaxCap at hnewLt; exact Nat.lt_trans hnewLt (by decide)
  have hnewCapLt64 : newCap < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hcapBnd.2 (by unfold strMaxCap; decide)
  have hszTo : (BitVec.ofNat 64 bs0.length).toNat = bs0.length := by
    dsimp only [bs0]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold strMaxCap at hszLt; omega)]
  have hnewTo : (BitVec.ofNat 64 newSz).toNat = newSz := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnew64]
  have hnewCapTo : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnewCapLt64]
  refine LeanQbe.T.wp_call_of_spec _ _ (hr2b_str_alloc_cap _ _ _ _ ?_)
  dsimp only [r2bStrAllocCapSpec, vals, Tup.map, Arg.val]
  have hvalid : newSz < strMaxCap ∧ newSz < newCap ∧ newCap ≤ strMaxCap :=
    ⟨hnewLt, hcapBnd.1, hcapBnd.2⟩
  rw [hnewTo, hnewCapTo, ite_eq_left hvalid]
  refine ⟨st, lcnfObjMem sObj ⋆ R, hav, sep_cast hm (by sep_perm),
    fun dst st1 m1 hdst0 hdst8 hpr1 hrem1 _ hm1 => ?_⟩
  have hregSp : region (dst + 32#64) newSz =
      region (dst + 32#64) bs0.length ⋆ region (dst + 32#64 + BitVec.ofNat 64 bs0.length) clen :=
    region_split (by unfold strMaxCap at hnewLt; omega)
  have hm1Sp : (lcnfObjMem sObj ⋆
      (region (dst + 32#64) bs0.length ⋆
        region (dst + 32#64 + BitVec.ofNat 64 bs0.length) clen ⋆
        rtC0Inv rt st1 ⋆ cell64 dst strHeaderWord ⋆
        cell64 (dst + 8#64) (BitVec.ofNat 64 newSz + 1#64) ⋆
        cell64 (dst + 16#64) (BitVec.ofNat 64 newCap) ⋆
        cell64 (dst + 24#64) (BitVec.ofNat 64 sObj.strLen + 1#64) ⋆
        bytes (dst + 32#64 + BitVec.ofNat 64 newSz) [(0 : UInt8)] ⋆
        region (dst + 32#64 + BitVec.ofNat 64 newSz + 1#64)
          (strAllocBytes newCap - (32 + newSz + 1)) ⋆ R)) m1 := by
    rw [hregSp] at hm1
    fperm hm1
  rw [strObj_eq_bytes_rest hcanon] at hm1Sp
  sym =>
    fsteps
    ftactic =>
      refine LeanQbe.T.wp_call_of_spec _ _ (hr2_mem_copy_bytes _ _ _ _ ?_)
      dsimp only [r2MemCopyBytesSpec, vals, Tup.map, Arg.val]
      refine ⟨bs0, bs0.length,
        strRest sObj ⋆ region (dst + 32#64 + BitVec.ofNat 64 bs0.length) clen ⋆
          rtC0Inv rt st1 ⋆ cell64 dst strHeaderWord ⋆
          cell64 (dst + 8#64) (BitVec.ofNat 64 newSz + 1#64) ⋆
          cell64 (dst + 16#64) (BitVec.ofNat 64 newCap) ⋆
          cell64 (dst + 24#64) (BitVec.ofNat 64 sObj.strLen + 1#64) ⋆
          bytes (dst + 32#64 + BitVec.ofNat 64 newSz) [(0 : UInt8)] ⋆
          region (dst + 32#64 + BitVec.ofNat 64 newSz + 1#64)
            (strAllocBytes newCap - (32 + newSz + 1)) ⋆ R,
        hszTo.symm, Nat.le_of_eq hszTo,
        by dsimp only [bs0]; unfold strMaxCap at hszLt; omega,
        sep_cast hm1Sp (by dsimp only [bs0]; sep_perm), fun m2 hm2 => ?_⟩
      rw [hszTo, Nat.sub_self, region_zero, sep_emp] at hm2
      have hmSClose : (lcnfObjMem sObj ⋆
          (bytes (dst + 32#64) bs0 ⋆
            region (dst + 32#64 + BitVec.ofNat 64 bs0.length) clen ⋆
            rtC0Inv rt st1 ⋆ cell64 dst strHeaderWord ⋆
            cell64 (dst + 8#64) (BitVec.ofNat 64 newSz + 1#64) ⋆
            cell64 (dst + 16#64) (BitVec.ofNat 64 newCap) ⋆
            cell64 (dst + 24#64) (BitVec.ofNat 64 sObj.strLen + 1#64) ⋆
            bytes (dst + 32#64 + BitVec.ofNat 64 newSz) [(0 : UInt8)] ⋆
            region (dst + 32#64 + BitVec.ofNat 64 newSz + 1#64)
              (strAllocBytes newCap - (32 + newSz + 1)) ⋆ R)) m2 := by
        rw [strObj_eq_bytes_rest hcanon]
        exact sep_cast hm2 (by dsimp only [bs0]; sep_perm)
      sym =>
        fsteps
        ftactic =>
          refine LeanQbe.T.wp_call_of_spec _ _ (hr2b_utf8_write _ _ _ _ ?_)
          dsimp only [r2bUtf8WriteSpec, vals, Tup.map, Arg.val]
          refine ⟨clen,
            lcnfObjMem sObj ⋆ bytes (dst + 32#64) bs0 ⋆ rtC0Inv rt st1 ⋆
              cell64 dst strHeaderWord ⋆
              cell64 (dst + 8#64) (BitVec.ofNat 64 newSz + 1#64) ⋆
              cell64 (dst + 16#64) (BitVec.ofNat 64 newCap) ⋆
              cell64 (dst + 24#64) (BitVec.ofNat 64 sObj.strLen + 1#64) ⋆
              bytes (dst + 32#64 + BitVec.ofNat 64 newSz) [(0 : UInt8)] ⋆
              region (dst + 32#64 + BitVec.ofNat 64 newSz + 1#64)
                (strAllocBytes newCap - (32 + newSz + 1)) ⋆ R,
            by rw [hencLen]; exact Nat.le_refl _, by omega,
            sep_cast hmSClose (by dsimp only [bs0, clen, cp]; sep_perm), fun m3 hm3 => ?_⟩
          rw [hencLen, Nat.sub_self, region_zero, sep_emp] at hm3
          let newPay := bs0 ++ encBs
          let newLen := (sObj.strLen + 1) % 2 ^ 64
          let rObj := mkStrObj dst 1#32 newCap newPay newLen
          have hcanR : StrCanon rObj :=
            mkStrObj_canon hdst0 hdst8 (by decide)
              (by rw [hnewLenBs]; exact hcapBnd.1) hcapBnd.2 (Nat.mod_lt _ (by decide))
          have hmR : (rtC0Inv rt st1 ⋆ lcnfHeap [sObj] ⋆ lcnfObjMem rObj ⋆ R) m3 := by
            have hApp := bytes_append (dst + 32#64) bs0 encBs
              (by rw [hencLen]; unfold strMaxCap at hnewLt; omega)
            rw [bv_ofNat_add1_mod64 newSz hnew64, Nat.mod_eq_of_lt (by omega),
              bv_ofNat_add1_mod64 sObj.strLen hlenLt] at hm3
            have hm3a : (cell64 dst strHeaderWord ⋆
                cell64 (dst + 8#64) (BitVec.ofNat 64 (newPay.length + 1)) ⋆
                cell64 (dst + 16#64) (BitVec.ofNat 64 newCap) ⋆
                cell64 (dst + 24#64) (BitVec.ofNat 64 newLen) ⋆
                bytes (dst + 32#64) newPay ⋆
                bytes (dst + 32#64 + BitVec.ofNat 64 newPay.length) [(0 : UInt8)] ⋆
                region (dst + 32#64 + BitVec.ofNat 64 newPay.length + 1#64)
                  (strAllocBytes newCap - (32 + newPay.length + 1)) ⋆
                (rtC0Inv rt st1 ⋆ lcnfObjMem sObj ⋆ R)) m3 := by
              rw [hnewLenBs, hApp]
              fperm hm3
            have hmFold := push_str_mem_fold (by rw [hnewLenBs]; exact hcapBnd.1) hcapBnd.2 hm3a
            simp only [lcnfHeap, sep_emp]
            fperm hmFold
          refine LeanQbe.T.wp_call_of_spec _ _ (hr2_dec_obj _ _ _ _ ?_)
          dsimp only [r2DecObjSpec, vals, Tup.map, Arg.val]
          have hnotNull : ¬ (sObj.addr = 0#64 ∨ (sObj.addr &&& 1#64) ≠ 0#64) :=
            by simp [hcanon.1, bv64_and1_zero_of_mod8 hcanon.2.1]
          rw [ite_eq_right hnotNull]
          refine ⟨st1, [sObj], lcnfObjMem rObj ⋆ R, ⟨sObj, by simp, rfl, fun hrc1 => ?_⟩,
            fun o ho => by simp at ho; subst ho; exact hwf, sep_cast hmR (by sep_perm),
            fun st2 objs' m4 hpr2 hrem2 hdec hm4 => ?_⟩
          · rw [workCap_eq_of_preservesMeta hpr1]
            exact ⟨hrc1Cap hrc1, lcnfHeapClosed_singleton_str hcanon,
              rcSound_singleton_str hcanon rfl⟩
          · rw [decObjRel_singleton_heap hcanon rfl hdec] at hm4
            sym =>
              fsteps
              tactic =>
                have hcanR' : StrCanon (mkStrObj dst 1#32
                    (strGrowCap sObj.rc sObj.cap ((bs0 ++ encBs).length + 1))
                    (bs0 ++ encBs) ((sObj.strLen + 1) % 2 ^ 64)) := by
                  simpa only [hnewLenBs] using hcanR
                have hm4' : (rtC0Inv rt st2 ⋆
                    lcnfObjMem (mkStrObj dst 1#32
                      (strGrowCap sObj.rc sObj.cap ((bs0 ++ encBs).length + 1))
                      (bs0 ++ encBs) ((sObj.strLen + 1) % 2 ^ 64)) ⋆
                    (if sObj.rc = 1#32 then emp
                      else lcnfObjMem (sObj.withRc (decNonExclRc sObj.rc))) ⋆ R) m4 := by
                  simpa only [hnewLenBs] using sep_cast hm4 (by sep_perm)
                refine hpostK dst st2 m4 hdst0 hdst8 (hpr1.trans hpr2) (by omega)
                  (fun h => absurd h ?_) hcanR' hm4'
                intro ⟨h1, h2⟩; apply hinp; rw [List.length_append, hencLen] at h2; exact ⟨h1, h2⟩

local macro "l4b_lets" : tactic => `(tactic| repeat (
  rw [wp_let]
  dsimp (config := { zeta := false }) only [Op.wp, OpCode.wp, Ty.hasFloat, List.any, i64, Ty.bool,
    vals, Arg.val_var, Arg.val_imm, lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool]
  try rw [ite_eq_right (by decide)]))

/-- `Γ`-parametric WP soundness proof for `lcnf_string_push` against `lcnfStringPushSpec`. -/
public theorem lcnf_string_push_wp (Γ : Env)
    (hr2b_utf8_len : Γ.Has "r2b_utf8_len" r2bUtf8LenSpec)
    (hr2b_utf8_write : Γ.Has "r2b_utf8_write" r2bUtf8WriteSpec)
    (hr2b_str_alloc_cap : Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec)
    (hr2_mem_copy_bytes : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec)
    (hr2_dec_obj : Γ.Has "r2_dec_obj" r2DecObjSpec) :
    ∀ xs m Q X, lcnfStringPushSpec xs m Q X → Func.wp Γ lcnf_string_push_body xs m Q X := by
  intro ⟨rt, s, c, ⟨⟩⟩
  revert c; dsimp only [Val]; intro c m Q X ⟨st, sObj, R, haddr, hcanon, hm, hPost⟩
  subst haddr
  dsimp only [Func.wp, lcnf_string_push_body]
  let bs0 := strPayload sObj
  let cp := (c &&& 0xffffffff#64).toNat
  let encBs := utf8EncodeBytes cp
  let clen := utf8LenNat cp
  let newSz := bs0.length + clen
  have hencLen : encBs.length = clen := utf8EncodeBytes_length cp
  have hclenBnd := utf8LenNat_bounds cp
  have hszLt := str_payload_lt_max sObj hcanon
  have hnewLenBs : (bs0 ++ encBs).length = newSz := by simp [newSz, hencLen]
  have hwf := hcanon.wf
  have hrcEq := header_and_mask_eq_rc sObj hwf
  have hmS : (lcnfObjMem sObj ⋆ (rtC0Inv rt st ⋆ R)) m := push_sep_expose _ _ _ hm
  change LeanQbe.T.wp _ _ _ _ _
  refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _
      (BitVec.ofNat 64 ((strPayload sObj).length + 1)) ?_ ?_
  · simpa only [Arg.val_var, Arg.val_imm, lift2,
      show (8 : BitVec 64) = 8#64 from rfl] using str_load_sz hcanon hmS
  · l4b_lets
    refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ (BitVec.ofNat 64 sObj.cap) ?_ ?_
    · simpa only [Arg.val_var, lift2,
        show (16 : BitVec 64) = 16#64 from rfl] using str_load_cap hcanon hmS
    · l4b_lets
      refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ (BitVec.ofNat 64 sObj.strLen) ?_ ?_
      · simpa only [Arg.val_var, lift2,
          show (24 : BitVec 64) = 24#64 from rfl] using str_load_len hcanon hmS
      · l4b_lets
        refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ sObj.header ?_ ?_
        · simpa only [Arg.val_var, lift2] using str_load_hdr hcanon hmS
        · l4b_lets
          refine LeanQbe.T.wp_call_of_spec _ _ (hr2b_utf8_len _ _ _ _ ?_)
          dsimp only [r2bUtf8LenSpec, vals, Tup.map, Arg.val]
          l4b_lets
          have h1bv : (1 : BitVec 64) = 1#64 := rfl
          have hmaxBv : (268435415 : BitVec 64) = 268435415#64 := rfl
          have hmaskBv : (4294967295 : BitVec 64) = 4294967295#64 := rfl
          have hszSub1 : BitVec.ofNat 64 ((strPayload sObj).length + 1) - 1#64 =
              BitVec.ofNat 64 (strPayload sObj).length := by
            rw [← h1bv]; exact str_sz_sub1_eq sObj hcanon
          try simp only [h1bv, hmaxBv, hmaskBv]
          try simp only [hszSub1]
          have hclenLe : clen ≤ 268435415 := Nat.le_trans hclenBnd.2 (by decide)
          have hsz64 : (strPayload sObj).length < 2 ^ 64 := by
            unfold strMaxCap at hszLt; exact Nat.lt_trans hszLt (by decide)
          have hnewSzEq :
              BitVec.ofNat 64 (strPayload sObj).length + BitVec.ofNat 64 clen =
                BitVec.ofNat 64 newSz :=
            (BitVec.ofNat_add (strPayload sObj).length clen).symm
          have hcapTo : (BitVec.ofNat 64 sObj.cap).toNat = sObj.cap := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (str_cap_lt_64 sObj hcanon)]
          dsimp only at hPost
          rw [wp_jnz]; dsimp only [Arg.val_var]
          by_cases hov : strMaxCap ≤ newSz
          · rw [hnewLenBs, ite_eq_left hov] at hPost
            have hge : 268435415 - clen ≤ bs0.length := by
              dsimp only [newSz, bs0, clen] at hov ⊢
              unfold strMaxCap at hov; omega
            refine ⟨fun _ => ?_, fun hF => False.elim (by
              dsimp only [bs0, clen, cp] at hge hclenLe
              simp only [BitVec.ule, decide_eq_false_iff_not] at hF
              wnf_omega)⟩
            rw [wp_exit]
            dsimp only [vals, Arg.val_var, Arg.val_imm]
            exact hPost
          · rw [hnewLenBs, ite_eq_right hov] at hPost
            have hnotGe : ¬ 268435415 - clen ≤ bs0.length := by
              dsimp only [newSz, bs0, clen] at hov ⊢
              unfold strMaxCap at hov; omega
            have hnewLt : newSz < strMaxCap := by
              dsimp only [newSz, bs0, clen] at hov ⊢
              unfold strMaxCap at hov ⊢; omega
            have hnew64 : newSz < 2 ^ 64 := by
              unfold strMaxCap at hnewLt; exact Nat.lt_trans hnewLt (by decide)
            have hnew1LeMax : newSz + 1 ≤ strMaxCap := Nat.succ_le_of_lt hnewLt
            have hnew164 : newSz + 1 < 2 ^ 64 :=
              Nat.lt_of_le_of_lt hnew1LeMax (by unfold strMaxCap; decide)
            refine ⟨fun hT => False.elim (by
              dsimp only [bs0, clen, cp] at hnotGe hclenLe
              simp only [BitVec.ule, decide_eq_true_eq] at hT
              wnf_omega), fun _ => ?_⟩
            l4b_lets
            dsimp only [clen, cp] at hnewSzEq
            have hnewSzEq' : BitVec.ofNat 64 (strPayload sObj).length +
                BitVec.ofNat 64 (utf8LenNat (c &&& 4294967295#64).toNat) =
                BitVec.ofNat 64 newSz :=
              (BitVec.ofNat_add (strPayload sObj).length _).symm
            try simp only [show (4294967295 : BitVec 64) = 4294967295#64 from rfl] at *
            by_cases hinp : sObj.rc = 1#32 ∧ newSz + 1 ≤ sObj.cap
            · rw [ite_eq_left hinp] at hPost
              rcases hPost with ⟨_, hpostK⟩
              have hrc1 : sObj.rc = 1#32 := hinp.1
              have hcapOk : newSz + 1 ≤ sObj.cap := hinp.2
              have hmask1 : (sObj.header &&& 4294967295#64) = 1#64 := by
                rw [hrcEq, hrc1]; rfl
              sym =>
                fsteps
                tactic =>
                  try simp only [hnewSzEq']
                  refine push_inplace_wp Γ hr2b_utf8_write hcanon hrc1 hnewLt
                    hcapOk hm (fun r st' m' hr0 hr8 hpr hrem htr hcanR hmR => by
                    have hinp' : sObj.rc = 1#32 ∧
                        (strPayload sObj ++
                          utf8EncodeBytes (c &&& 0xffffffff#64).toNat).length + 1 ≤
                          sObj.cap := by
                      rw [hnewLenBs]; exact hinp
                    exact hpostK r st' m' hr0 hr8 hpr hrem (fun _ => htr True.intro)
                      hcanR (by rw [ite_eq_left hrc1]; exact sep_cast hmR (by sep_perm)))
            · rw [ite_eq_right hinp] at hPost
              rcases hPost with ⟨hneg, hpostK⟩
              obtain ⟨hav, hrc1Cap⟩ := hneg hinp
              let newCap := strGrowCap sObj.rc sObj.cap (newSz + 1)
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
                  try simp only [hnewSzEq']
                  have hav' : st.hasFree (strAllocBytes
                      (strGrowCap sObj.rc sObj.cap (newSz + 1))) ∨
                      strAllocBytes (strGrowCap sObj.rc sObj.cap (newSz + 1)) ≤ st.rem := by
                    simpa only [newSz, bs0, clen, cp, ← hencLen] using hav
                  exact push_slow_wp Γ hr2b_utf8_write hr2b_str_alloc_cap
                    hr2_mem_copy_bytes hr2_dec_obj hcanon hnewLt hinp hav' hrc1Cap hm
                    (fun r st' m' hr0 hr8 hpr hrem htr hcanR hmR =>
                      hpostK r st' m' hr0 hr8 hpr hrem
                        (fun h => htr ⟨h.1, by simpa only [← hnewLenBs] using h.2⟩)
                        (by simpa only [← hnewLenBs] using hcanR)
                        (by simpa only [← hnewLenBs] using hmR))
                · intro Jcap hJcap
                  clear hm hmS hpostK hav hrc1Cap hneg
                  by_cases hrc1 : sObj.rc = 1#32
                  · have hmask1 : (sObj.header &&& 4294967295#64) = 1#64 := by
                      rw [hrcEq, hrc1]; rfl
                    have hltDouble : sObj.cap * 2 < 2 ^ 64 := by
                      have := hcanon.2.2.2.2.2.2.2.2.1
                      unfold strMaxCap at *; omega
                    have hcapLt := str_cap_lt_64 sObj hcanon
                    have hnew1To : (BitVec.ofNat 64 newSz + 1#64).toNat = newSz + 1 := by
                      rw [bv_ofNat_add1_mod64 newSz hnew64, BitVec.toNat_ofNat,
                        Nat.mod_mod, Nat.mod_eq_of_lt hnew164]
                    dsimp only [Arg.val_var, Arg.val_imm, lift2]
                    rw [hnewSzEq']
                    sym =>
                      fsteps <;>
                        (tactic =>
                          first
                          | (exfalso; rename_i hne; exact hne hmask1)
                          | (exfalso; rename_i hgt
                             rw [hnew1To] at hgt
                             exact absurd hnew1LeMax (Nat.not_le_of_lt hgt))
                          | (try dsimp only [lift2]
                             try simp only [hnewSzEq'] at *
                             refine ⟨by first | exact trivial | exact rfl, ?_⟩
                             dsimp only [newCap]
                             first
                             | (have hd : newSz + 1 < sObj.cap * 2 := by wnf_omega
                                have hgtCap : 268435415 < sObj.cap * 2 := by wnf_omega
                                rw [hrc1, strGrowCap_case_dbl_cap hd hgtCap]
                                rfl)
                             | (have hd : newSz + 1 < sObj.cap * 2 := by wnf_omega
                                have hnc : ¬ 268435415 < sObj.cap * 2 := by wnf_omega
                                rw [hrc1, strGrowCap_case_dbl hd (Nat.not_lt.mp hnc)]
                                rw [show (2 : BitVec 64) = 2#64 from rfl]
                                wnf_omega)
                             | (have hnd : ¬ newSz + 1 < sObj.cap * 2 := by wnf_omega
                                rw [hrc1, strGrowCap_case_new (Nat.not_lt.mp hnd) hnew1LeMax]
                                wnf_omega)))
                  · have hmaskNe : (sObj.header &&& 4294967295#64) ≠ 1#64 :=
                      fun h1 => hrc1 (obj_rc_of_mask_eq1 hwf h1)
                    dsimp only [Arg.val_var, Arg.val_imm, lift2]
                    rw [hnewSzEq']
                    sym =>
                      fsteps
                      tactic =>
                        refine ⟨by first | exact trivial | exact rfl, ?_⟩
                        dsimp only [newCap, strGrowCap]
                        rw [ite_eq_right hrc1]
                        wnf_omega
              · intro J hJ
                clear hm hmS hpostK hav hrc1Cap hneg
                by_cases hrc1 : sObj.rc = 1#32
                · have hnotLe : ¬ newSz + 1 ≤ sObj.cap := fun hle => hinp ⟨hrc1, hle⟩
                  have hmask1 : (sObj.header &&& 4294967295#64) = 1#64 := by
                    rw [hrcEq, hrc1]; rfl
                  sym =>
                    fsteps
                    tactic => first | exact rfl | exact hJ () m rfl
                · have hmaskNe : (sObj.header &&& 4294967295#64) ≠ 1#64 :=
                    fun h1 => hrc1 (obj_rc_of_mask_eq1 hwf h1)
                  sym =>
                    fsteps
                    tactic => first | exact rfl | exact hJ () m rfl

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
