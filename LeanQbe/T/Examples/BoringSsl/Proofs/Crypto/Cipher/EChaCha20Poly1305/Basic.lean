/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Cipher.EChaCha20Poly1305
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared FrameCalc V2.9 Helpers for `EChaCha20Poly1305`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Cipher.EChaCha20Poly1305

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Cipher.EChaCha20Poly1305
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes
open scoped LeanQbe.T.FC

public theorem chacha_pk_ro_disj {p : BitVec 64} {bs pk : List UInt8} {m m2 ro : Mem 64}
    (_hm2 : (Eq m ⋆ bytes p pk) m2) (hdisj : (bs.At p).inter ro = ∅)
    (hlen : bs.length = pk.length) : (pk.At p).inter ro = ∅ :=
  same_len_At_inter_empty hlen hdisj

public theorem chacha_sep_eqM_sub {P : Mem 64 → Prop} {cfgPtr : BitVec 64} {cfgBs : List UInt8}
    {m m3 : Mem 64} (hm : P m) (hm3 : (Eq (cfgBs.At cfgPtr) ⋆ Eq m) m3) :
    (Eq (cfgBs.At cfgPtr) ⋆ P) m3 :=
  Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => h ▸ hm) hm3

public theorem chacha_fill_eqM {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hint : InlineHint}
    (hFill : Γ.Has "fill_cfg_words" (fillCfgWordsSpec ro))
    {cfgPtr rawCtx noncePtr maxOutBv : BitVec 64} {key nonce pk : List UInt8}
    {m m2 : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hkl : key.length = 32) (hnl : nonce.length = 12) (hpkL : pk.length = 60)
    (hm2 : (Eq m ⋆ bytes cfgPtr pk) m2)
    (hreadK : AeadFrameBytesReadable ro m2 (Eq m) rawCtx key)
    (hreadN : AeadFrameBytesReadable ro m2 (Eq m) noncePtr nonce)
    (hk : ∀ m3,
      (Eq ((ChaChaPoly.chachaBsslCfg key nonce 12 maxOutBv.toNat).At cfgPtr) ⋆ Eq m) m3 →
      wpRoInd ro Γ Ψ Q X (k ()) m3) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64, i64, i64, i64, i32]) (bs := []) "fill_cfg_words"
      (hint := hint) (Arg.var cfgPtr, Arg.var rawCtx, Arg.imm 32#64,
        Arg.var noncePtr, Arg.var maxOutBv, Arg.imm 0#32, ()) k) m2 := by
  have hm2r : (region cfgPtr 60 ⋆ Eq m) m2 := by
    rw [bytes_eq_eq_At] at hm2; exact eq_At_to_region_sep hpkL (by fperm hm2)
  refine wpRoInd_call_m hFill ⟨key, nonce, Eq m, by dsimp only [Arg.val]; simpa using hkl, hnl,
    by dsimp only [Arg.val]; simp [hkl], by dsimp only [Arg.val]; simpa [hkl] using hm2r,
    hreadK, hreadN, fun m3 hm3 => ?_⟩
  dsimp only [Arg.val] at hm3
  change (Eq ((aeadCfgBytes key nonce false maxOutBv.toNat).At cfgPtr) ⋆ Eq m) m3 at hm3
  rw [aeadCfgBytes_eq_chacha] at hm3
  exact hk m3 hm3

public theorem chacha_post_fill_loads {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {cfgPtr iovs ad outPtr inPtr inLen aadPtr aadLen : BitVec 64}
    {cfgBs : List UInt8} {m m3 : Mem 64} {fn : Sym}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hm3 : (Eq (cfgBs.At cfgPtr) ⋆ Eq m) m3)
    (hiov : ∃ R0, (IovecMem iovs outPtr inPtr inLen ⋆ R0) m)
    (had : ∃ R1, (IvecMem ad aadPtr aadLen ⋆ R1) m)
    (hcont : wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) fn
        (Arg.var outPtr, Arg.var cfgPtr, Arg.var aadPtr, Arg.var aadLen,
         Arg.var inPtr, Arg.var inLen, ()) k) m3) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z0 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z0.1, .imm 24#64, ()) } fun m0 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var iovs, .var m0.1, ()) } fun p0 =>
       .load i64 (.var p0.1) fun v_out =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z1 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z1.1, .imm 16#64, ()) } fun m1 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var ad, .var m1.1, ()) } fun p1 =>
       .load i64 (.var p1.1) fun v_aad =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z2 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z2.1, .imm 16#64, ()) } fun m2 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var ad, .var m2.1, ()) } fun p2 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p2.1, .imm 8#64, ()) } fun p2' =>
       .load i64 (.var p2'.1) fun v_alen =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z3 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z3.1, .imm 24#64, ()) } fun m3' =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var iovs, .var m3'.1, ()) } fun p3 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p3.1, .imm 8#64, ()) } fun p3' =>
       .load i64 (.var p3'.1) fun v_in =>
       .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z4 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z4.1, .imm 24#64, ()) } fun m4 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var iovs, .var m4.1, ()) } fun p4 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p4.1, .imm 16#64, ()) } fun p4' =>
       .load i64 (.var p4'.1) fun v_ilen =>
       .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) fn
         (Arg.var v_out, Arg.var cfgPtr, Arg.var v_aad, Arg.var v_alen,
          Arg.var v_in, Arg.var v_ilen, ()) k) m3 := by
  obtain ⟨R0, hR0⟩ := hiov; obtain ⟨R1, hR1⟩ := had
  obtain ⟨hlo, hli, hll⟩ := iovec_loads_mem hR0
  obtain ⟨hla, hlal⟩ := ivec_loads_mem hR1
  have ho3 := loadVal_of_sep_eqM (ro := ro) hm3 (loadVal_roLoadMem_of_mem hlo) hlo
  have hi3 := loadVal_of_sep_eqM (ro := ro) hm3 (loadVal_roLoadMem_of_mem hli) hli
  have hl3 := loadVal_of_sep_eqM (ro := ro) hm3 (loadVal_roLoadMem_of_mem hll) hll
  have ha3 := loadVal_of_sep_eqM (ro := ro) hm3 (loadVal_roLoadMem_of_mem hla) hla
  have hal3 := loadVal_of_sep_eqM (ro := ro) hm3 (loadVal_roLoadMem_of_mem hlal) hlal
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i64, i32]
  have hz : ∀ (a c : BitVec 64), a + BitVec.signExtend 64 0#32 * c = a := by intro a c; simp
  simp only [hz]
  exact ⟨outPtr, ho3, aadPtr, ha3, aadLen, hal3, inPtr, hi3, inLen, hl3, hcont⟩

public theorem chacha_load_len_add {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {iovs len : BitVec 64} {m2 : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hld : loadVal (roLoadMem ro.mem m2) i64 (iovs + 16#64) = some len)
    (hk : wpRoInd ro Γ Ψ Q X (k (len + 16#64, ())) m2) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z0 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z0.1, .imm 24#64, ()) } fun m0 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var iovs, .var m0.1, ()) } fun p0 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p0.1, .imm 16#64, ()) } fun p1 =>
       .load i64 (.var p1.1) fun v =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var v, .imm 16#64, ()) } k) m2 := by
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i64, i32]
  exact ⟨len, by simpa using hld, hk⟩

public theorem chacha_load_len_sub {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {iovs len : BitVec 64} {m2 : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hld : loadVal (roLoadMem ro.mem m2) i64 (iovs + 16#64) = some len)
    (hk : wpRoInd ro Γ Ψ Q X (k (len - 16#64, ())) m2) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 0#32, ()) } fun z0 =>
       .let_ { sig := [i64, i64], code := .mul i64, args := (.var z0.1, .imm 24#64, ()) } fun m0 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var iovs, .var m0.1, ()) } fun p0 =>
       .let_ { sig := [i64, i64], code := .add i64, args := (.var p0.1, .imm 16#64, ()) } fun p1 =>
       .load i64 (.var p1.1) fun v =>
       .let_ { sig := [i64, i64], code := .sub i64, args := (.var v, .imm 16#64, ()) } k) m2 := by
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i64, i32]
  exact ⟨len, by simpa using hld, hk⟩

public theorem chacha_ret_done {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {p : BitVec 64} {done : Cont [i32]} {r : BitVec 32}
    {m5 m6 : Mem 64}
    (hdone : ∀ (res : Tup Val [i32]) (m_out : Mem 64),
      (∃ m', (Eq m' ⋆ region p 60) m_out ∧
        wpRoInd ro Γ Ψ Q X ((fun p => Expr.ret (Arg.var p.1, ())) res) m') → done res m_out)
    (hs : (Eq m6 ⋆ region p 60) m5) (hq : Q (r, ()) m6) : done (r, ()) m5 :=
  hdone (r, ()) m5 ⟨m6, hs, hq⟩

#assert_std3 chacha_pk_ro_disj
#assert_std3 chacha_sep_eqM_sub
#assert_std3 chacha_fill_eqM
#assert_std3 chacha_post_fill_loads
#assert_std3 chacha_load_len_add
#assert_std3 chacha_load_len_sub
#assert_std3 chacha_ret_done

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Cipher.EChaCha20Poly1305
