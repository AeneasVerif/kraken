/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.WP
public import LeanQbe.T.WPGen
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.WPGenLemmas
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.CT.SmoothCTAlloc
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.Asymmetric
public import LeanQbe.T.Examples.BoringSsl.Handshake
public import LeanQbe.T.Examples.BoringSsl.WireTransport
public import LeanQbe.T.Examples.BoringSsl.ServerHandshake
public import LeanQbe.T.Examples.BoringSsl.FullMod
public import LeanQbe.T.Examples.BoringSsl.ProofsCore
public import LeanQbe.T.Examples.BoringSsl.ProofsHandshake
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Server State Machine, Wire Transport, SmoothCTAlloc & Non-Vacuous Proofs (`ProofsServer`)

Formal verification of BoringSSL TLS 1.3 server-side FSM, record-layer wire fail-closed
guards, and multi-`stackalloc` SmoothCT side-channel noninterference (`<= std3`, `0` sorry):
1. `bssl_tls13_server_protocol_method` `.data.rel.ro` vtable resolution (`Func.wpRoInd` & `IsCTRo`).
2. Absorbing dead-state `BSSL_STATE_DEAD` / `BSSL_SRV_DEAD` proofs for
   `bssl_tls13_server_fin_step`, `bssl_tls13_server_step`, and `bssl_tls13_app_send_record`.
3. `Func.IsSmoothCTAlloc` (`allocCount = 3 + calCount`) on 3-`stackalloc` `bssl_hs_expand_empty`
   via `wpCtAlloc_call_alloc` and `wpCtAlloc_join`, isolating secret key pointers.
4. Concrete non-vacuous witnesses (`bssl_srv_method_nonvacuous`, `bssl_srv_wire_dead_nonvacuous`,
   `bssl_hs_expand_empty_smooth_ct_nonvacuous`), `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BoringSsl.ProofsServer

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.SemExt
open LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.KeySchedule
open LeanQbe.T.Examples.BoringSsl.Asymmetric
open LeanQbe.T.Examples.BoringSsl.Handshake
open LeanQbe.T.Examples.BoringSsl.WireTransport
open LeanQbe.T.Examples.BoringSsl.ServerHandshake
open LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.ProofsCore
open LeanQbe.T.Examples.BoringSsl.ProofsHandshake

public section

private theorem bv8_zext32_eq_zero (b : BitVec 8) :
    (BitVec.setWidth 32 b == 0#32) = (b == 0#8) := by
  by_cases h : b = 0#8
  · subst h; decide
  · have hne : BitVec.setWidth 32 b ≠ 0#32 := by
      intro heq
      apply h; apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
      have hlt : b.toNat < 256 := b.isLt
      rwa [Nat.mod_eq_of_lt (by omega)] at h1
    have hfalse1 : (BitVec.setWidth 32 b == 0#32) = false := beq_false_of_ne hne
    have hfalse2 : (b == 0#8) = false := beq_false_of_ne h
    rw [hfalse1, hfalse2]

/-! ## 1. Server Method Table & Fail-Closed Absorbing Dead-State WPs -/

/-- `bssl_tls13_server_protocol_method()` resolves `"k_bssl_tls13_server_method__ro_bytes"` (`40` B
`.data.rel.ro` `SSL_PROTOCOL_METHOD`) from `RoState` (`Func.wpRoInd`). -/
public theorem bssl_tls13_server_protocol_method_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (p : BitVec 64) (hp : ro.addr "k_bssl_tls13_server_method__ro_bytes" = some p)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) (hQ : Q (p, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_protocol_method_body () m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_protocol_method_body, wpRoInd]
  exact ⟨p, hp, hQ⟩

/-- `bssl_tls13_server_protocol_method()` has deterministic DOIT `ObsSem.ct` leakage (`[]`)
independent of secrets (`Func.IsCTRo`). -/
public theorem bssl_tls13_server_protocol_method_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) (p : BitVec 64)
    (hp : ro.addr "k_bssl_tls13_server_method__ro_bytes" = some p) :
    Func.IsCTRo (Pub := Unit) (Sec := BitVec 64) ro Γ Ψ bssl_tls13_server_protocol_method_body
      (fun _ _ => ()) (fun _ _ => ∅) (fun _ _ => True) (fun _ => []) := by
  intro _ _ tr₀ _
  dsimp only [Func.wpGenRo, bssl_tls13_server_protocol_method_body, wpGenRo, ObsSem.ct]
  exact ⟨p, hp, by simp⟩

/-- `bssl_tls13_app_send_record` fails closed (`-80#32`, zeroing `*out_len`) whenever
`hs->dead ≠ 0#8` (`Func.wpRoInd`). -/
public theorem bssl_tls13_app_send_record_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr inPtr inLen outPtr outLenPtr oldLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 outLenPtr oldLen ⋆ (Eq (hs.At hsPtr) ⋆ R)) m)
    (hdead : hs.dead ≠ 0#8) (Q : Post [i32]) (X : XPost)
    (hQ : Q (-BitVec.ofInt 32 80, ()) (storeMem m i64 outLenPtr 0#64)) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_send_record_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  obtain ⟨hstOut, hm1⟩ := store_cell64 0#64 hm
  have hm1' : (Eq (hs.At hsPtr) ⋆ (cell64 outLenPtr 0#64 ⋆ R))
      (storeMem m i64 outLenPtr 0#64) := by fperm hm1
  have hld : loadVal (roLoadMem ro.mem (storeMem m i64 outLenPtr 0#64)) i8
      (hsPtr + BitVec.ofInt 64 23) = some hs.dead :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2448 23 8 hs.dead (cell64 outLenPtr 0#64 ⋆ R)
      (storeMem m i64 outLenPtr 0#64) (by decide) (by decide)
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_dead hs) hm1'
  dsimp only [Func.wpRoInd, bssl_tls13_app_send_record_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
  refine ⟨by simpa [i64] using hstOut, ?_⟩
  intro ⟨J, ⟨⟩⟩ hc
  have hJ : J () (storeMem m i64 outLenPtr 0#64) :=
    hc.1 () (storeMem m i64 outLenPtr 0#64) (by
      dsimp only [wpRoInd, op1, Op.wp, OpCode.wp, vals, Arg.val, lift1, i32]
      simpa using hQ)
  refine ⟨hs.dead, by simpa using hld, ?_⟩
  constructor
  · intro _; exact hJ
  · intro hfalse
    change (!(BitVec.setWidth 32 hs.dead == 0#32)) = false at hfalse
    simp only [Bool.not_eq_false', bv8_zext32_eq_zero, beq_iff_eq] at hfalse
    exact absurd hfalse hdead

/-- `bssl_tls13_server_fin_step` fails closed (`-80#32`, zeroing `*out_len` and clearing
`hs->wait`) whenever `hs->dead ≠ 0#8` (`Func.wpRoInd`). -/
public theorem bssl_tls13_server_fin_step_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr inPtr inLen outPtr outLenPtr oldLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 outLenPtr oldLen ⋆ (Eq (hs.At hsPtr) ⋆ R)) m)
    (hdead : hs.dead ≠ 0#8) (Q : Post [i32]) (X : XPost)
    (hQ : let m1 := storeMem m i64 outLenPtr 0#64
          Q (-BitVec.ofInt 32 80, ()) (storeMem m1 i32 (hsPtr + BitVec.ofInt 64 4) 0#32)) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_fin_step_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  obtain ⟨hstOut, hm1⟩ := store_cell64 0#64 hm
  let m1 := storeMem m i64 outLenPtr 0#64
  have hm1' : (Eq (hs.At hsPtr) ⋆ (cell64 outLenPtr 0#64 ⋆ R)) m1 := by fperm hm1
  have hld : loadVal (roLoadMem ro.mem m1) i8 (hsPtr + BitVec.ofInt 64 23) = some hs.dead :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2448 23 8 hs.dead (cell64 outLenPtr 0#64 ⋆ R) m1
      (by decide) (by decide) (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_dead hs) hm1'
  have hstW : storeOk m1 i32 (hsPtr + BitVec.ofInt 64 4) :=
    storeOk_u32_mem_off hsPtr hs.toBytes 2448 4 hs.wait (cell64 outLenPtr 0#64 ⋆ R) m1
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (SSL_HANDSHAKE.slice_wait hs) hm1'
  dsimp only [Func.wpRoInd, bssl_tls13_server_fin_step_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
  refine ⟨by simpa [i64] using hstOut, ?_⟩
  intro ⟨J, ⟨⟩⟩ hc
  have hJ : J () m1 := hc.1 () m1 ⟨by dsimp only [lift2, i64]; simpa [m1, i32] using hstW, by
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
    simpa [m1, i64, i32] using hQ⟩
  refine ⟨hs.dead, by simpa [m1, i64] using hld, ?_⟩
  constructor
  · intro _; exact hJ
  · intro hfalse
    change (!(BitVec.setWidth 32 hs.dead == 0#32)) = false at hfalse
    simp only [Bool.not_eq_false', bv8_zext32_eq_zero, beq_iff_eq] at hfalse
    exact absurd hfalse hdead

/-- `bssl_tls13_server_step` fails closed (`-80#32`, zeroing `*out_len` and clearing `hs->wait`)
whenever the embedded `SSL_HANDSHAKE` has `dead ≠ 0#8` (`Func.wpRoInd`). -/
public theorem bssl_tls13_server_step_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (ctxPtr inPtr inLen outPtr outLenPtr oldLen : BitVec 64)
    (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell64 outLenPtr oldLen ⋆ (Eq (hs.At ctxPtr) ⋆ R)) m)
    (hdead : hs.dead ≠ 0#8) (Q : Post [i32]) (X : XPost)
    (hQ : let m1 := storeMem m i64 outLenPtr 0#64
          Q (-BitVec.ofInt 32 80, ()) (storeMem m1 i32 (ctxPtr + BitVec.ofInt 64 4) 0#32)) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_step_body
      (ctxPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  obtain ⟨hstOut, hm1⟩ := store_cell64 0#64 hm
  let m1 := storeMem m i64 outLenPtr 0#64
  have hm1' : (Eq (hs.At ctxPtr) ⋆ (cell64 outLenPtr 0#64 ⋆ R)) m1 := by fperm hm1
  have hld : loadVal (roLoadMem ro.mem m1) i8 (ctxPtr + BitVec.ofInt 64 23) = some hs.dead :=
    loadVal_bits_mem_off ro ctxPtr hs.toBytes 2448 23 8 hs.dead (cell64 outLenPtr 0#64 ⋆ R) m1
      (by decide) (by decide) (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_dead hs) hm1'
  have hstW : storeOk m1 i32 (ctxPtr + BitVec.ofInt 64 4) :=
    storeOk_u32_mem_off ctxPtr hs.toBytes 2448 4 hs.wait (cell64 outLenPtr 0#64 ⋆ R) m1
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide) (SSL_HANDSHAKE.slice_wait hs) hm1'
  dsimp only [Func.wpRoInd, bssl_tls13_server_step_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
  refine ⟨by simpa [i64] using hstOut, ?_⟩
  intro ⟨J, ⟨⟩⟩ hc
  have hJ : J () m1 := hc.1 () m1 ⟨by dsimp only [lift2, i64]; simpa [m1, i32] using hstW, by
    dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
    simpa [m1, i64, i32] using hQ⟩
  refine ⟨hs.dead, by simpa [m1, i64] using hld, ?_⟩
  constructor
  · intro _; exact hJ
  · intro hfalse
    change (!(BitVec.setWidth 32 hs.dead == 0#32)) = false at hfalse
    simp only [Bool.not_eq_false', bv8_zext32_eq_zero, beq_iff_eq] at hfalse
    exact absurd hfalse hdead

/-! ## 2. `SmoothCTAlloc` (`Func.IsSmoothCTAlloc`) Over Multi-`stackalloc` TLS 1.3 Key Derivation -/

private theorem bytes16_to_cells {b : BitVec 64} {seg : List UInt8}
    (hlen : seg.length = 16) {m_pre m : Mem 64}
    (hm : (Eq m_pre ⋆ bytes b seg) m) :
    ∃ v0 v1 : BitVec 64,
      (cell64 b v0 ⋆ (cell64 (b + 8#64) v1 ⋆ Eq m_pre)) m := by
  have hm' : (bytes b seg ⋆ Eq m_pre) m := by fperm hm
  have h1 : (region b 16 ⋆ Eq m_pre) m :=
    sep_mono (fun _ h => hlen ▸ bytes_to_region h) hm'
  rw [show (16 : Nat) = 8 + 8 from rfl, region_split (a := b) (by decide)] at h1
  have h2 : (region b 8 ⋆ (region (b + 8#64) 8 ⋆ Eq m_pre)) m := by fperm h1
  obtain ⟨v0, hv0⟩ := sep_ex_l.mp (sep_mono (fun _ hm' => region_to_cell_bits (b := 8) hm') h2)
  have hv0' : (cell64 b v0 ⋆ (region (b + 8#64) 8 ⋆ Eq m_pre)) m := hv0
  have h3 : (region (b + 8#64) 8 ⋆ (cell64 b v0 ⋆ Eq m_pre)) m := by fperm hv0'
  obtain ⟨v1, hv1⟩ := sep_ex_l.mp (sep_mono (fun _ hm' => region_to_cell_bits (b := 8) hm') h3)
  have hv1' : (cell64 (b + 8#64) v1 ⋆ (cell64 b v0 ⋆ Eq m_pre)) m := hv1
  exact ⟨v0, v1, by fperm hv1'⟩

private theorem cells2_to_region16 {b : BitVec 64} {v0 v1 : BitVec 64} {m : Mem 64}
    (hm : (cell64 b v0 ⋆ cell64 (b + 8#64) v1) m) :
    region b 16 m := by
  rw [show (16 : Nat) = 8 + 8 from rfl, region_split (a := b) (by decide)]
  exact sep_mono_r (fun _ h => cell_to_region (b := 8) h)
    (sep_mono (fun _ h => cell_to_region (b := 8) h) hm)

private theorem cells2_in_sep {b v0 v1 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 b v0 ⋆ (cell64 (b + 8#64) v1 ⋆ R)) m) :
    (region b 16 ⋆ R) m := by
  have hm' : ((cell64 b v0 ⋆ cell64 (b + 8#64) v1) ⋆ R) m := by fperm hm
  exact sep_mono (fun _ h => cells2_to_region16 h) hm'

private theorem sep_subst_eq {A B : Mem 64 → Prop} {m0 m1 : Mem 64}
    (h1 : (A ⋆ Eq m0) m1) (h2 : B m0) : (A ⋆ B) m1 := by
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp h1
  exact sep_iff.mpr ⟨ml, mr, hu, hd, hml, hmr ▸ h2⟩

private theorem wpCtAlloc_store2 {prof : CT.DoitProfile} {Γ : WpEnvG CT.AllocWorld}
    {rs : List Ty} {Q : PostG CT.AllocWorld rs} {X : XPostG CT.AllocWorld}
    {b x0 x1 v0 v1 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {tr : CT.LeakTrace}
    {bs : List (BitVec 64)}
    (hm : (cell64 b x0 ⋆ (cell64 (b + 8#64) x1 ⋆ R)) m)
    {body : Expr Val (ContG CT.AllocWorld) rs}
    (hstep : ∀ m', (cell64 b v0 ⋆ (cell64 (b + 8#64) v1 ⋆ R)) m' →
      wpGen (ObsSem.ctAlloc prof) Γ Q X body m'
        (tr ++ [.store i64 b, .store i64 (b + 8#64), .store i64 b, .store i64 (b + 8#64)], bs)) :
    wpGen (ObsSem.ctAlloc prof) Γ Q X
      (.store (t := i64) (Arg.imm 0#64) (Arg.var b)
        (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var b, Arg.imm 8#64, ()) }
          fun p1 => .store (t := i64) (Arg.imm 0#64) (Arg.var p1.1)
            (.store (t := i64) (Arg.var v0) (Arg.var b)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var b, Arg.imm 8#64, ()) }
                fun p2 => .store (t := i64) (Arg.var v1) (Arg.var p2.1) body))))
      m (tr, bs) := by
  let m1 := storeMem m i64 b 0#64
  let m2 := storeMem m1 i64 (b + 8#64) 0#64
  let m3 := storeMem m2 i64 b v0
  let m4 := storeMem m3 i64 (b + 8#64) v1
  obtain ⟨hs1, hm1⟩ := store_cell64 0#64 hm
  have hm1' : (cell64 (b + 8#64) x1 ⋆ (cell64 b 0#64 ⋆ R)) m1 := by fperm hm1
  obtain ⟨hs2, hm2⟩ := store_cell64 0#64 hm1'
  have hm2' : (cell64 b 0#64 ⋆ (cell64 (b + 8#64) 0#64 ⋆ R)) m2 := by fperm hm2
  obtain ⟨hs3, hm3⟩ := store_cell64 v0 hm2'
  have hm3' : (cell64 (b + 8#64) 0#64 ⋆ (cell64 b v0 ⋆ R)) m3 := by fperm hm3
  obtain ⟨hs4, hm4⟩ := store_cell64 v1 hm3'
  have hm4' : (cell64 b v0 ⋆ (cell64 (b + 8#64) v1 ⋆ R)) m4 := by fperm hm4
  have h1 := hstep m4 hm4'
  dsimp only [wpGen, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64,
    ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases,
    OpCode.leakEvents] at h1 ⊢
  refine ⟨hs1, hs2, hs3, hs4, ?_⟩
  simpa [List.append_assoc, List.append_nil] using h1

/-- Exact public leakage trace for `bssl_hs_expand_empty` (`cipher_id = 0x1301`) with `3`
stack-allocated `CRYPTO_IVEC` buffers `[b0, b1, b2]` and `bssl_tls13_hkdf_expand_label` callee
leakage `calLeak`, strictly independent of secret pointer `sec`. -/
@[expose] public noncomputable def hsExpandEmptyLeak
    (calLeak : BitVec 64 → BitVec 64 → List (BitVec 64) → CT.LeakTrace)
    (pub : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
    (bs : List (BitVec 64)) : CT.LeakTrace :=
  match bs with
  | b0 :: b1 :: b2 :: Δcal =>
      [ CT.LeakEvent.call "ks_valid_cipher", CT.LeakEvent.branch true,
        CT.LeakEvent.branch false, CT.LeakEvent.call "bssl_evp_sha256",
        CT.LeakEvent.branch false,
        CT.LeakEvent.store i64 b0, CT.LeakEvent.store i64 (b0 + 8#64),
        CT.LeakEvent.store i64 b0, CT.LeakEvent.store i64 (b0 + 8#64),
        CT.LeakEvent.store i64 b1, CT.LeakEvent.store i64 (b1 + 8#64),
        CT.LeakEvent.store i64 b1, CT.LeakEvent.store i64 (b1 + 8#64),
        CT.LeakEvent.store i64 b2, CT.LeakEvent.store i64 (b2 + 8#64),
        CT.LeakEvent.store i64 b2, CT.LeakEvent.store i64 (b2 + 8#64),
        CT.LeakEvent.call "bssl_tls13_hkdf_expand_label" ] ++
      calLeak pub.1 pub.2.1 Δcal ++ [CT.LeakEvent.retFn]
  | _ => []

/-- `Func.IsSmoothCTAlloc` proof for 3-`stackalloc` `bssl_hs_expand_empty` (`cipher_id = 0x1301`):
for any valid public inputs `(out, outLen, lbl, lblLen)` and secret pointer `sec`, execution
allocates `3 + calCount` stack regions with deterministic address-smooth leakage
`hsExpandEmptyLeak`, independent of secret `sec`. -/
public theorem bssl_hs_expand_empty_smooth_ct_alloc
    (Γ : WpEnvG CT.AllocWorld) (mdPtr : BitVec 64)
    (calCount : Nat) (calLeak : BitVec 64 → BitVec 64 → List (BitVec 64) → CT.LeakTrace)
    (calPost : BitVec 32 → Mem 64 → Prop)
    (hValid : ∀ tr bs m,
      Γ.call "ks_valid_cipher" [i16] [i32] (0x1301#16, ()) m (tr, bs)
        (fun r m' w' => r.1 = 1#32 ∧ m' = m ∧ w' = (tr, bs))
        (fun _ _ _ _ _ => False))
    (hMd : ∀ tr bs m,
      Γ.call "bssl_evp_sha256" [] [i64] () m (tr, bs)
        (fun r m' w' => r.1 = mdPtr ∧ m' = m ∧ w' = (tr, bs))
        (fun _ _ _ _ _ => False))
    (hExp : ∀ out outLen (_sec : BitVec 64) b0 b1 b2 tr bs m,
      (region b0 16 ⋆ (region b1 16 ⋆ region b2 16)) m →
      Γ.call "bssl_tls13_hkdf_expand_label" [i64, i64, i64, i64, i64, i64] [i32]
        (out, outLen, mdPtr, b0, b1, b2, ()) m (tr, bs)
        (fun r m' w' =>
          (∃ m_out, (Eq m_out ⋆ (region b0 16 ⋆ (region b1 16 ⋆ region b2 16))) m' ∧
            calPost r.1 m_out) ∧
          ∃ Δcal : List (BitVec 64), w'.2 = bs ++ Δcal ∧ Δcal.length = calCount ∧
            w'.1 = tr ++ calLeak out outLen Δcal)
        (fun _ _ _ _ _ => False)) :
    Func.IsSmoothCTAlloc .portable Γ bssl_hs_expand_empty_body
      (fun (pub : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (sec : BitVec 64) =>
        (0x1301#16, pub.1, pub.2.1, sec, pub.2.2.1, pub.2.2.2, ()))
      (fun _ _ => ∅)
      (fun _ _ => True)
      (fun _ _ res m' => calPost res.1 m')
      (fun _ => 3 + calCount)
      (hsExpandEmptyLeak calLeak) := by
  intro ⟨out, outLen, lbl, lblLen⟩ sec tr₀ bs₀ _
  dsimp only [Func.wpCtAlloc, Func.wpGen, bssl_hs_expand_empty_body]
  dsimp only [wpGen, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32,
    ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases, OpCode.leakEvents]
  refine ⟨_, _, by simpa using hValid _ bs₀ ∅, ?_, fun _ _ _ _ _ h => False.elim h⟩
  rintro ⟨rv, ⟨⟩⟩ m0 ⟨tr0, bs0⟩ ⟨hrv, hm0, hw0⟩
  dsimp only at hrv
  subst hrv; subst hm0
  obtain ⟨htr0, hbs0⟩ := Prod.mk.inj hw0
  subst tr0; subst bs0
  refine ⟨fun ht0 => ?_, fun hf => absurd hf (by decide)⟩
  rw [ht0]
  simp only [List.append_assoc]
  intro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  dsimp only [wpGen, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32,
    ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases, OpCode.leakEvents]
  refine ⟨fun ht1 => absurd ht1 (by decide), fun ht1 => ?_⟩
  rw [ht1]
  refine ⟨_, _, by simpa using hMd _ bs₀ ∅, ?_, fun _ _ _ _ _ h => False.elim h⟩
  rintro mdV m1 ⟨tr1, bs1⟩ ⟨hmd, hm1, hw1⟩
  subst hm1
  obtain ⟨htr1, hbs1⟩ := Prod.mk.inj hw1
  subst htr1; subst hbs1
  apply hJ
  dsimp only [wpGen]
  intro ⟨J2, ⟨⟩⟩ ⟨hJ2, _⟩
  dsimp only [wpGen, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32,
    ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases, OpCode.leakEvents]
  refine ⟨fun ht2 => absurd ht2 (by decide), fun ht2 => ?_⟩
  rw [ht2]
  simp only [List.append_nil, List.append_assoc]
  apply hJ2
  refine wpCtAlloc_stackalloc (prof := .portable) ⟨by omega, ⟨2, rfl⟩, by omega⟩ ?_
  intro b0 seg0 _ hlen0 m0 hm0 done0 hdone0
  obtain ⟨x00, x01, hm0c⟩ := bytes16_to_cells hlen0 hm0
  refine wpCtAlloc_store2 hm0c fun m0' hm0s => ?_
  refine wpCtAlloc_stackalloc (prof := .portable) ⟨by omega, ⟨2, rfl⟩, by omega⟩ ?_
  intro b1 seg1 _ hlen1 m1 hm1 done1 hdone1
  obtain ⟨x10, x11, hm1c⟩ := bytes16_to_cells hlen1 hm1
  refine wpCtAlloc_store2 hm1c fun m1' hm1s => ?_
  refine wpCtAlloc_stackalloc (prof := .portable) ⟨by omega, ⟨2, rfl⟩, by omega⟩ ?_
  intro b2 seg2 _ hlen2 m2 hm2 done2 hdone2
  obtain ⟨x20, x21, hm2c⟩ := bytes16_to_cells hlen2 hm2
  refine wpCtAlloc_store2 hm2c fun m2' hm2s => ?_
  have hr2 : (region b0 16 ⋆ (region b1 16 ⋆ region b2 16)) m2' := by
    have hreg0 : (region b0 16 ⋆ Eq ∅) m0' := cells2_in_sep hm0s
    have hreg1 : (region b1 16 ⋆ Eq m0') m1' := cells2_in_sep hm1s
    have hreg2 : (region b2 16 ⋆ Eq m1') m2' := cells2_in_sep hm2s
    have h0' : region b0 16 m0' := by
      rwa [eq_empty_eq_emp, sep_emp] at hreg0
    have hfin := sep_subst_eq hreg2 (sep_subst_eq hreg1 h0')
    fperm hfin
  have hmd1 : mdV.1 = mdPtr := hmd
  exact wpCtAlloc_call_alloc (prof := .portable)
    (calCount := calCount)
    (calLeak := fun Δcal => calLeak out outLen Δcal)
    (calPost := fun r m_in =>
      ∃ m_out, (Eq m_out ⋆ (region b0 16 ⋆ (region b1 16 ⋆ region b2 16))) m_in ∧
        calPost r.1 m_out)
    (by
      rw [hmd1]
      have hcal' := hExp out outLen sec b0 b1 b2
        (tr₀ ++ [.call "ks_valid_cipher", .branch true,
          .branch false, .call "bssl_evp_sha256", .branch false,
          .store i64 b0, .store i64 (b0 + 8#64), .store i64 b0, .store i64 (b0 + 8#64),
          .store i64 b1, .store i64 (b1 + 8#64), .store i64 b1, .store i64 (b1 + 8#64),
          .store i64 b2, .store i64 (b2 + 8#64), .store i64 b2, .store i64 (b2 + 8#64),
          .call "bssl_tls13_hkdf_expand_label"])
        (bs1 ++ [b0, b1, b2]) m2' hr2
      simp only [List.append_assoc] at hcal' ⊢
      simp only [List.cons_append, List.nil_append] at hcal' ⊢
      exact hcal')
    fun rets m_res Δcal ⟨m_out, hm_res, hcal⟩ hΔlen => by
      apply hdone2 rets m_res _
      have hm_split2 : ∃ m1_sub, (Eq m1_sub ⋆ region b2 16) m_res ∧
          (Eq m_out ⋆ (region b0 16 ⋆ region b1 16)) m1_sub := by
        have hcast : ((Eq m_out ⋆ (region b0 16 ⋆ region b1 16)) ⋆ region b2 16) m_res := by
          fperm hm_res
        obtain ⟨m_l, m_r, hu, hd, hl, hr⟩ := sep_iff.mp hcast
        exact ⟨m_l, sep_iff.mpr ⟨m_l, m_r, hu, hd, rfl, hr⟩, hl⟩
      obtain ⟨m1_sub, hm1_top, hm1_sub⟩ := hm_split2
      refine ⟨m1_sub, hm1_top, ?_⟩
      dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases]
      apply hdone1 rets m1_sub _
      have hm_split1 : ∃ m0_sub, (Eq m0_sub ⋆ region b1 16) m1_sub ∧
          (Eq m_out ⋆ region b0 16) m0_sub := by
        have hcast : ((Eq m_out ⋆ region b0 16) ⋆ region b1 16) m1_sub := by
          fperm hm1_sub
        obtain ⟨m_l, m_r, hu, hd, hl, hr⟩ := sep_iff.mp hcast
        exact ⟨m_l, sep_iff.mpr ⟨m_l, m_r, hu, hd, rfl, hr⟩, hl⟩
      obtain ⟨m0_sub, hm0_top, hm0_sub⟩ := hm_split1
      refine ⟨m0_sub, hm0_top, ?_⟩
      dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases]
      apply hdone0 rets m0_sub _
      refine ⟨m_out, hm0_sub, ?_⟩
      dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases]
      refine ⟨hcal, b0 :: b1 :: b2 :: Δcal, by simp [List.append_assoc],
        by simp [hΔlen]; omega, by simp [hsExpandEmptyLeak, List.append_assoc]⟩

/-! ## 3. Concrete Non-Vacuous Witnesses & `#assert_std3` Audits -/

/-- Non-vacuous witness: `bssl_tls13_server_protocol_method` resolves
`"k_bssl_tls13_server_method__ro_bytes"` (`40` B) at `0x92000#64` cleanly. -/
public theorem bssl_srv_method_nonvacuous :
    let ro : RoState :=
      { addr := fun s =>
          if s = "k_bssl_tls13_server_method__ro_bytes" then some 0x92000#64 else none
        mem := ∅
        codeAddr := fun _ => none }
    Func.wpRoInd ro (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ => False)
      bssl_tls13_server_protocol_method_body () ∅ (fun r m' => r.1 = 0x92000#64 ∧ m' = ∅)
      (fun _ _ _ _ => False) := by
  intro ro
  exact bssl_tls13_server_protocol_method_wp ro _ _ 0x92000#64 rfl ∅ _ _ ⟨rfl, rfl⟩

/-- Non-vacuous witness: `bssl_tls13_server_fin_step` and `bssl_tls13_app_send_record` fail
closed with `-80#32` (`-BSSL_AD_INTERNAL_ERROR`) on dead state (`dead = 1#8`) and zero `*out_len`.
-/
public theorem bssl_srv_wire_dead_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hs : SSL_HANDSHAKE) (hdead : hs.dead = 1#8)
    (m : Mem 64) (hm : (cell64 0x74000#64 99#64 ⋆ (Eq (hs.At 0x70000#64) ⋆ emp)) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_fin_step_body
      (0x70000#64, 0x71000#64, 16#64, 0x72000#64, 0x74000#64, ()) m
      (fun r _ => r.1 = -BitVec.ofInt 32 80) (fun _ _ _ _ => False) ∧
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_send_record_body
      (0x70000#64, 0x71000#64, 16#64, 0x72000#64, 0x74000#64, ()) m
      (fun r m' => r.1 = -BitVec.ofInt 32 80 ∧
        (cell64 0x74000#64 0#64 ⋆ (Eq (hs.At 0x70000#64) ⋆ emp)) m')
      (fun _ _ _ _ => False) := by
  have hm_send := (store_cell64 0#64 hm).2
  exact ⟨bssl_tls13_server_fin_step_dead_wp ro Γ Ψ 0x70000#64 0x71000#64 16#64 0x72000#64
      0x74000#64 99#64 hs emp m hm (by simp [hdead]) _ _ rfl,
    bssl_tls13_app_send_record_dead_wp ro Γ Ψ 0x70000#64 0x71000#64 16#64 0x72000#64
      0x74000#64 99#64 hs emp m hm (by simp [hdead]) _ _ ⟨rfl, hm_send⟩⟩

/-- Non-vacuous `SmoothCTAlloc` noninterference witness: two distinct secret pointers
`sec₁ = 0x1111#64` vs `sec₂ = 0x2222#64` yield identical `3`-slot stack allocation count (`3`) and
identical deterministic public leakage trace under `bssl_hs_expand_empty` (`cipher_id = 0x1301`). -/
public theorem bssl_hs_expand_empty_smooth_ct_nonvacuous :
    let mdPtr : BitVec 64 := 0x90000#64
    let Γ : WpEnvG CT.AllocWorld :=
      { call := fun f as bs _ m w Q _ =>
          if h0 : f = "ks_valid_cipher" ∧ as = [i16] ∧ bs = [i32] then
            Q (h0.2.2 ▸ (1#32, ())) m w
          else if h1 : f = "bssl_evp_sha256" ∧ as = [] ∧ bs = [i64] then
            Q (h1.2.2 ▸ (mdPtr, ())) m w
          else if h2 : f = "bssl_tls13_hkdf_expand_label" ∧
              as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
            Q (h2.2.2 ▸ (1#32, ())) m (w.1 ++ [.branch true], w.2)
          else False }
    ∃ (k : Nat) (L : List (BitVec 64) → CT.LeakTrace),
      k = 3 ∧
      bssl_hs_expand_empty_body.wpCtAlloc .portable Γ
        (0x1301#16, 0x50000#64, 32#64, 0x1111#64, 0x60000#64, 11#64, ()) ∅ ([], [])
        (fun rets _ w' => rets.1 = 1#32 ∧ ∃ Δbs, w'.2 = Δbs ∧ Δbs.length = k ∧ w'.1 = L Δbs)
        (fun _ _ _ _ _ => False) ∧
      bssl_hs_expand_empty_body.wpCtAlloc .portable Γ
        (0x1301#16, 0x50000#64, 32#64, 0x2222#64, 0x60000#64, 11#64, ()) ∅ ([], [])
        (fun rets _ w' => rets.1 = 1#32 ∧ ∃ Δbs, w'.2 = Δbs ∧ Δbs.length = k ∧ w'.1 = L Δbs)
        (fun _ _ _ _ _ => False) := by
  intro mdPtr Γ
  let calLeak : BitVec 64 → BitVec 64 → List (BitVec 64) → CT.LeakTrace :=
    fun _ _ _ => [.branch true]
  have hct := bssl_hs_expand_empty_smooth_ct_alloc Γ mdPtr 0 calLeak (fun r _ => r = 1#32)
    (fun tr bs m => by simp [Γ])
    (fun tr bs m => by simp [Γ])
    (fun out outLen sec b0 b1 b2 tr bs m hm => by
      simp only [Γ, ↓reduceDIte, and_self]
      refine ⟨⟨∅, ?_, trivial⟩, [], (List.append_nil bs).symm, rfl, rfl⟩
      rw [eq_empty_eq_emp, emp_sep]
      exact hm)
  refine ⟨3, hsExpandEmptyLeak calLeak (0x50000#64, 32#64, 0x60000#64, 11#64), rfl, ?_, ?_⟩
  · simpa [List.nil_append] using
      hct (0x50000#64, 32#64, 0x60000#64, 11#64) 0x1111#64 [] [] trivial
  · simpa [List.nil_append] using
      hct (0x50000#64, 32#64, 0x60000#64, 11#64) 0x2222#64 [] [] trivial

#assert_std3 bssl_tls13_server_protocol_method_wp
#assert_std3 bssl_tls13_server_protocol_method_ct
#assert_std3 bssl_tls13_app_send_record_dead_wp
#assert_std3 bssl_tls13_server_fin_step_dead_wp
#assert_std3 bssl_tls13_server_step_dead_wp
#assert_std3 bssl_hs_expand_empty_smooth_ct_alloc
#assert_std3 bssl_srv_method_nonvacuous
#assert_std3 bssl_srv_wire_dead_nonvacuous
#assert_std3 bssl_hs_expand_empty_smooth_ct_nonvacuous

end

end LeanQbe.T.Examples.BoringSsl.ProofsServer